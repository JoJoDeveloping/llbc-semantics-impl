import LeanDev.LLBCSharp.IrisWP.Stage1bSound

/-!
# Function Body, Whole-Program Fixpoint, and Closed Entry-Point Soundness (`FnSound`)

Thin Stage 1a restoration layer over `Stage1bSound` (`stage1b_fn_body_sound_sym_flat`),
restoring all 10 original theorem names (`fn_body_sound_sym`, `fn_body_sound`,
`prog_fnSpecs_quant_sound`, `prog_fnSpecs_sound`, `itree_wpWith_to_pl_wp`,
`itree_wpWith_to_pl_wp_plain`, `itree_wp_to_pl_wp_plain`, `itree_wpPure_to_pl_wp_plain`,
`pl_safe_of_borrowChecksSem_wp_plain`, `pl_safe_of_borrowChecksSem_wpPure_plain`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

theorem fn_body_sound_sym {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog_sym : Prog} {fnEnv : FnEnv Eff}
    (hregions : ∀ fn fd_s, prog_sym.findFun? fn = some fd_s → fd_s.regions.Nodup)
    {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog_sym}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hfind_sem : fnEnv i.fnName = some f_sem)
    (hbc : BorrowChecksSem prog_sym fnEnv (toSymbolicFunDecl fd) f_sem)
    (hflat_prog : ∀ fn fd_s, prog_sym.findFun? fn = some fd_s →
      fd_s.nestedInnerRegions = [] ∧
      fd_s.regionsStaticWF = Bool.true ∧
      hasSelfNestedMut fd_s.params fd_s.retTy = Bool.false ∧
      fd_s.outlives = []) :
    ⊢@{IProp GF}
      □ ProgFnSpecs γt st E prog_sym fnEnv -∗
      funSpecPreBody γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
          localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              ((PL.compileFunDecl fd).params.zip paramBlocks ++
                ((PL.compileFunDecl fd).retVar, retBlock) ::
                  ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz fd.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body)) st E (funSpecPost γt E i) :=
  stage1b_fn_body_sound_sym_flat (γt := γt) (st := st) hsub hregions hi_fd hfind_sem hbc hflat_prog

theorem fn_body_sound {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hregions : ∀ fn fd_s, (toSymbolicProg prog).findFun? fn = some fd_s → fd_s.regions.Nodup)
    {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) (toSymbolicProg prog)}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hfind_sem : fnEnv i.fnName = some f_sem)
    (hbc : BorrowChecksSem (toSymbolicProg prog) fnEnv (toSymbolicFunDecl fd) f_sem)
    (hflat_prog : ∀ fn fd_s, (toSymbolicProg prog).findFun? fn = some fd_s →
      fd_s.nestedInnerRegions = [] ∧
      fd_s.regionsStaticWF = Bool.true ∧
      hasSelfNestedMut fd_s.params fd_s.retTy = Bool.false ∧
      fd_s.outlives = []) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      □ ProgFnSpecs γt st E (toSymbolicProg prog) fnEnv -∗
      funSpecPreBody γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
          localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              ((PL.compileFunDecl fd).params.zip paramBlocks ++
                ((PL.compileFunDecl fd).retVar, retBlock) ::
                  ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz fd.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
            (LLBC.Iris.toRuntimeStmt calleeEnv fd.body)) st E (funSpecPost γt E i) := by
  iintro _ #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock Hlens Hret_sz Hret_sl Hblocks
  rw [show LLBC.Iris.toRuntimeStmt calleeEnv fd.body =
      PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body from rfl]
  iapply (fn_body_sound_sym (γt := γt) (st := st) hsub hregions hi_fd hfind_sem hbc hflat_prog) $$
    Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock Hlens Hret_sz Hret_sl Hblocks

private theorem findFun?_toSymbolicProg_inv {prog : LLBC.Prog} {fn : FunName} {fd_sym : FunDecl}
    (hfind : (toSymbolicProg prog).findFun? fn = some fd_sym) :
    ∃ fd : LLBC.FunDecl, prog.findFun? fn = some fd ∧ fd_sym = toSymbolicFunDecl fd := by
  induction prog with
  | nil => simp [toSymbolicProg, Prog.findFun?] at hfind
  | cons d ds ih =>
    have hname : (toSymbolicFunDecl d).name = d.name := rfl
    simp only [toSymbolicProg, List.map_cons, Prog.findFun?, List.find?_cons, hname] at hfind
    simp only [LLBC.Prog.findFun?, List.find?_cons]
    cases heq : d.name == fn
    · rw [heq] at hfind; exact ih hfind
    · rw [heq] at hfind; cases hfind; exact ⟨d, rfl, rfl⟩

/-- Thread- and mask-quantified mutual verification of all functions in `prog`. -/
theorem prog_fnSpecs_quant_sound {hlc : HasLC} {st : Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      □ (∀ (γt : LLBC.ThreadId) (E : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E⌝ -∗
        @ProgFnSpecs hlc γt st E GF _ Eff { mspecs := MSpecs γt } (toSymbolicProg prog) fnEnv) := by
  have hregions : ∀ fn fd_s, (toSymbolicProg prog).findFun? fn = some fd_s → fd_s.regions.Nodup := by
    intro fn fd_s hf
    obtain ⟨f_sem, _, absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, _⟩ :=
      hbc fd_s (List.mem_of_find?_eq_some hf)
    exact InitSym.nodup_regions hinit
  have hflat_prog : ∀ fn fd_s, (toSymbolicProg prog).findFun? fn = some fd_s →
      fd_s.nestedInnerRegions = [] ∧
      fd_s.regionsStaticWF = Bool.true ∧
      hasSelfNestedMut fd_s.params fd_s.retTy = Bool.false ∧
      fd_s.outlives = [] := by
    intro fn fd_s hf
    obtain ⟨f_sem, _, absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body,
      hinit, _, _, hwf, _, _, hflat⟩ :=
      hbc fd_s (List.mem_of_find?_eq_some hf)
    exact ⟨hflat, hwf, hinit.hasSelfNestedMut_false, InitSym.outlives_eq_nil hinit⟩
  iintro #Hprog
  iloeb as IH
  iintro !> %γt %E %hsub
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  unfold ProgFnSpecs LLBC.Iris.LAllFnSpecs
  iintro %i Hpre
  obtain ⟨fd, hfind_llbc, hi_fd⟩ := findFun?_toSymbolicProg_inv i.hfd
  obtain ⟨f_sem, hfn_eq, hbc_i⟩ := hbc (toSymbolicFunDecl fd) (hi_fd ▸ List.mem_of_find?_eq_some i.hfd)
  have hname_eq : fd.name = i.fnName :=
    beq_iff_eq.mp (List.find?_some (p := fun d : LLBC.FunDecl => d.name == i.fnName) hfind_llbc)
  have hfind_sem : fnEnv i.fnName = some f_sem := by
    change fnEnv fd.name = some f_sem at hfn_eq
    rwa [hname_eq] at hfn_eq
  rcases hbc_i with ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
  have hbc_i' : BorrowChecksSem (toSymbolicProg prog) fnEnv (toSymbolicFunDecl fd) f_sem :=
    ⟨absIds, A_ext, paramVals, Ω₀, S_out, K_out, e_body, hinit, rest⟩
  have hp_len : (PL.compileFunDecl fd).params.length = i.arg_pls.length := by
    have h1 : (PL.compileFunDecl fd).params.length = (toSymbolicFunDecl fd).params.length := by
      simp [PL.compileFunDecl, toSymbolicFunDecl]
    exact h1.trans (hi_fd ▸ i.hlen_pls.symm)
  have hnodup := (InitSym.nodup_plCompileFunDecl hinit).2.2
  ihave #Hfn := LLBC.Iris.ownLLBCProg_lookup hfind_llbc $$ Hprog
  unfold funSpecPre
  icases Hpre with ⟨%f_sem', %hpure_pre, Hargs, Hraw, Hwp⟩
  dsimp only [funSpecFn, funSpecArgs]
  iapply (LLBC.Iris.lwp_call_invoke hp_len hnodup) $$ Hfn
  iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hbvs
  ihave #IH_γt : □ ProgFnSpecs γt st E (toSymbolicProg prog) fnEnv $$ []
  · iintro !>
    unfold ProgFnSpecs LLBC.Iris.LAllFnSpecs
    iintro %j Hpre_j
    dsimp only [funSpecFn, funSpecArgs]
    iapply IH $$ %γt %E [//] %j
    irevert Hpre_j; unfold funSpecPre; iintro $
  ihave Hpre_body : funSpecPreBody γt E fnEnv i $$ [Hargs Hraw Hwp]
  · unfold funSpecPreBody; iexists f_sem'; isplitl []; · ipureintro; exact hpure_pre
    iframe Hargs Hraw Hwp
  have hsound := fn_body_sound (γt := γt) (st := st) hsub hregions hi_fd hfind_sem hbc_i' hflat_prog
  iapply hsound $$
    Hprog IH_γt Hpre_body %calleeEnv %paramBlocks %localBlocks' %retBlock [//] Hret_sz Hret_sl Hbvs

theorem prog_fnSpecs_sound {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [instM : LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      □ ProgFnSpecs γt st E (toSymbolicProg prog) fnEnv := by
  iintro #Hprog
  ihave #Hq := prog_fnSpecs_quant_sound (st := st) (fun _ => instM.mspecs) hbc $$ Hprog
  iintro !>
  rw [progFnSpecs_congr_mspecs instM { mspecs := instM.mspecs } rfl]
  iapply Hq $$ %γt %E %hsub

private theorem findFun?_toSymbolicProg_eq {prog : LLBC.Prog} {fn : FunName} {fd : LLBC.FunDecl}
    (hfind : prog.findFun? fn = some fd) :
    (toSymbolicProg prog).findFun? fn = some (toSymbolicFunDecl fd) := by
  induction prog with
  | nil => simp [LLBC.Prog.findFun?] at hfind
  | cons d ds ih =>
    have hname : (toSymbolicFunDecl d).name = d.name := rfl
    simp only [LLBC.Prog.findFun?, List.find?_cons] at hfind
    simp only [toSymbolicProg, List.map_cons, Prog.findFun?, List.find?_cons, hname]
    cases heq : d.name == fn
    · rw [heq] at hfind; exact ih hfind
    · rw [heq] at hfind; cases hfind; rfl

theorem itree_wpWithFail_to_pl_wp {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    {f_sem : FnSem Eff} (hfn : fnEnv fd.name = some f_sem)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (φ_abort : Prop) (habort : Φ_fail.onAbort ⊢ ⌜φ_abort⌝)
    (φ_panic : FnPanicData Eff → Prop)
    (φ : FnRetData Eff → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail (f_sem [])
        (fun | .inl r => iprop(⌜φ r⌝) | .inr p => iprop(⌜φ_panic p⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) st E (fun w => iprop(
        ⌜w = .eff .abort ∧ φ_abort⌝ ∨
        (∃ panicBacks : List (BackClosure Eff),
          ⌜w = .eff .panic ∧
            panicBacks.length =
              (if (toSymbolicFunDecl fd).hasNonStaticMutSignature then fd.regions.length else 0) ∧
            φ_panic (if (toSymbolicFunDecl fd).hasNonStaticMutSignature then panicBacks else [])⌝) ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal) (backHVs : List (BackClosure Eff)),
          ⌜w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
            TyMatchesLLBC (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
            φ (hv_ret, if (toSymbolicFunDecl fd).hasNonStaticMutSignature then backHVs else [])⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret))) := by
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs }
  have hps_sym : (toSymbolicFunDecl fd).params = [] := by simp [toSymbolicFunDecl, hparams]
  have hret_sz : (toSymbolicFunDecl fd).retTy.sizeof = fd.retTy.sizeof := by
    have := sizeof_toLLBCTy (toSymbolicFunDecl fd).retTy
    dsimp only [toSymbolicFunDecl] at this; rw [toLLBCTy_toSymbolicTy_eq fd.retTy] at this; exact this.symm
  let idx : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) (toSymbolicProg prog) :=
    { fnName := fd.name
      fd := toSymbolicFunDecl fd
      hfd := findFun?_toSymbolicProg_eq hfind
      arg_pls := []
      arg_llbcs := []
      arg_hvs := []
      shrArgs := []
      hlen_pls := by simp [hps_sym]
      Φ_fail := Φ_fail
      Ψ_itree := fun | .inl r => iprop(⌜φ r⌝) | .inr p => iprop(⌜φ_panic p⌝) }
  iintro #Hprog Hwp
  ihave #Hall := prog_fnSpecs_sound (γt := γt) (st := st) hsub hbc $$ Hprog
  ihave Hpre : funSpecPre γt E fnEnv idx $$ [Hwp]
  · unfold funSpecPre; iexists f_sem
    isplitl []
    · ipureintro; dsimp only [idx]; rw [hps_sym]; exact ⟨hfn, rfl, rfl, .nil, .nil⟩
    isplitl []
    · dsimp only [idx]; simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, LeanDev.ITree.Iris.wpMWithFail]
      iapply BI.later_intro; iexact Hwp
  iapply LLBC.Iris.lwp_fupd
  iapply (LLBC.Iris.lwp_mono (Φ := funSpecPost γt E idx))
  · intro w; cases w with
    | val vs_ret =>
      unfold funSpecPost; dsimp only [idx]
      iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %_, ⟨%hlen_vs, %_, %_, %_, %htm, %_, %_⟩, Hown, _, Hfupd, _⟩
      imod Hfupd with %hφ
      imodintro; iright; iright
      iexists vs_ret, v_ret_llbc, hv_ret, backHVs
      isplitl []
      · ipureintro; exact ⟨rfl, hlen_vs.trans hret_sz, htm, hφ⟩
      · unfold LLBC.Iris.ownVal; icases Hown with ⟨Hvc, _⟩; iexact Hvc
    | eff eff =>
      cases eff with
      | panic =>
        unfold funSpecPost; dsimp only [idx]
        iintro ⟨%panicBacks, %hlen_p, Hfupd, _⟩
        imod Hfupd with %hφ_p
        imodintro; iright; ileft
        iexists panicBacks
        ipureintro; exact ⟨rfl, hlen_p, hφ_p⟩
      | abort =>
        unfold funSpecPost; dsimp only [idx]
        iintro Hfupd; imod Hfupd with Habort
        icases habort $$ Habort with %hφ_a
        imodintro; ileft; ipureintro; exact ⟨rfl, hφ_a⟩
      | ret | brk _ | cont _ =>
        unfold funSpecPost; iintro Hfalse; icases Hfalse with ⟨⟩
  · rw [show (PL.Iris.Expr.call fd.name []) =
        PL.Iris.Expr.call (funSpecFn idx) (PL.Iris.EctxItem.valExprs (funSpecArgs idx)) from rfl]
    irevert Hall; unfold ProgFnSpecs LLBC.Iris.LAllFnSpecs; iintro #Hall
    iapply Hall $$ %idx Hpre

theorem itree_wpWith_to_pl_wp {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    {f_sem : FnSem Eff} (hfn : fnEnv fd.name = some f_sem)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (φ_abort : Prop) (habort : Φ_fail.onAbort ⊢ ⌜φ_abort⌝)
    (φ_panic : FnPanicData Eff → Prop)
    (φ : FnRetData Eff → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail (f_sem [])
        (fun | .inl r => iprop(⌜φ r⌝) | .inr p => iprop(⌜φ_panic p⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) st E (fun w => iprop(
        ⌜w = .eff .abort ∧ φ_abort⌝ ∨
        (∃ panicBacks : List (BackClosure Eff),
          ⌜w = .eff .panic ∧
            panicBacks.length =
              (if (toSymbolicFunDecl fd).hasNonStaticMutSignature then fd.regions.length else 0) ∧
            φ_panic (if (toSymbolicFunDecl fd).hasNonStaticMutSignature then panicBacks else [])⌝) ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal) (backHVs : List (BackClosure Eff)),
          ⌜w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
            TyMatchesLLBC (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
            φ (hv_ret, if (toSymbolicFunDecl fd).hasNonStaticMutSignature then backHVs else [])⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret))) :=
  itree_wpWithFail_to_pl_wp (γt := γt) (st := st) hsub hbc hfind hparams hfn
    Φ_fail φ_abort habort φ_panic φ

theorem itree_wpWithFail_to_pl_wp_plain {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (eraseTy (toSymbolicTy fd.retTy))}
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (toDataVal (toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (φ_unwind φ_abort : Prop)
    (hunwind : Φ_fail.onUnwind ⊢ ⌜φ_unwind⌝)
    (habort : Φ_fail.onAbort ⊢ ⌜φ_abort⌝)
    (φ : eraseTy (toSymbolicTy fd.retTy) → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail t_main (fun x => iprop(⌜φ x⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) st E (fun w => iprop(
        ⌜(w = .eff .abort ∧ φ_abort) ∨
          (w = .eff .panic ∧ φ_unwind) ∨
          ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
              (x : eraseTy (toSymbolicTy fd.retTy)),
            w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
            OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
            LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
            hv_ret = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x⌝)) := by
  obtain ⟨f_sem, hfn, hbind⟩ := hsem
  iintro #Hprog Hwp
  have hwp_sem :
      ⊢@{IProp GF}
        LeanDev.ITree.Iris.wpWithFail MSpecs E Φ_fail t_main (fun x => iprop(⌜φ x⌝)) -∗
        LeanDev.ITree.Iris.wpWithFail MSpecs E ⟨iprop(False), Φ_fail.onAbort⟩ (f_sem [])
          (fun
            | .inl r => iprop(⌜∃ x : eraseTy (toSymbolicTy fd.retTy),
                r.1 = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x⌝)
            | .inr _ => iprop(⌜φ_unwind⌝)) := by
    iintro Hmain
    dsimp only [LeanDev.ITree.Iris.wpWithFail]
    rw [hbind, LeanDev.ITree.Iris.wpWithAbort_bind_eq, LeanDev.ITree.Iris.wpWithAbort_catchUnwind_eq]
    simp only [LeanDev.ITree.Iris.wpWithAbort_ret]
    iapply (LeanDev.ITree.Iris.wpWithAbort_wand_fupd (MSpecs := MSpecs) (M := E)) $$ [] [] [] Hmain
    · iintro Hu; imodintro; icases hunwind $$ Hu with %hu; ipureintro; exact hu
    · iintro Ha; imodintro; iexact Ha
    · iintro %x %hx; imodintro; ipureintro; exact ⟨x, rfl, hx⟩
  ihave Hsem := hwp_sem $$ Hwp
  ihave Hwp_e := itree_wpWithFail_to_pl_wp (γt := γt) (st := st) hsub hbc hfind hparams hfn
    ⟨iprop(False), Φ_fail.onAbort⟩ φ_abort habort (fun _ => φ_unwind)
    (fun r => ∃ x : eraseTy (toSymbolicTy fd.retTy), r.1 = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x)
    $$ Hprog Hsem
  iapply (LLBC.Iris.lwp_mono (fun w => by
    iintro (%ha | ⟨%_, %hp⟩ | ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, %x, %hval, %hφ⟩, Hvc⟩)
    · ipureintro; exact .inl ha
    · ipureintro; exact .inr (.inl ⟨hp.1, hp.2.2⟩)
    · have hp := htm.inv_plain hnb
      icases (LLBC.Iris.hasValConcretizes_iff_plain (OwnPlainValTy.to_llbc.mp hp)).mp $$ Hvc with %hvc
      ipureintro; exact .inr (.inr ⟨vs_ret, v_ret_llbc, hv_ret, x, hw, hlen, hp, hvc, hval, hφ⟩))) $$ Hwp_e

theorem itree_wpWith_to_pl_wp_plain {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (eraseTy (toSymbolicTy fd.retTy))}
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (toDataVal (toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (φ : eraseTy (toSymbolicTy fd.retTy) → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      LeanDev.ITree.Iris.wpWith MSpecs E iprop(False) t_main (fun x => iprop(⌜φ x⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) st E (fun w => iprop(
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (x : eraseTy (toSymbolicTy fd.retTy)),
          w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
          OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
          LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
          hv_ret = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x⌝)) := by
  iintro #Hprog Hwp
  ihave Hwp_e := itree_wpWithFail_to_pl_wp_plain (γt := γt) (st := st) (MSpecs := MSpecs)
    hsub hbc hfind hparams hnb hsem
    ⟨iprop(False), iprop(False)⟩ False False
    (by iintro H; icases H with ⟨⟩) (by iintro H; icases H with ⟨⟩) φ $$ Hprog Hwp
  iapply (LLBC.Iris.lwp_mono (fun w => by
    iintro %((⟨_, hfalse⟩ | ⟨_, hfalse⟩ | hok))
    · exact False.elim hfalse
    · exact False.elim hfalse
    · ipureintro; exact hok)) $$ Hwp_e

theorem itree_wp_to_pl_wp_plain {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (eraseTy (toSymbolicTy fd.retTy))}
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (toDataVal (toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (φ : eraseTy (toSymbolicTy fd.retTy) → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      LeanDev.ITree.Iris.wp MSpecs E t_main (fun x => iprop(⌜φ x⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) st E (fun w => iprop(
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (x : eraseTy (toSymbolicTy fd.retTy)),
          w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
          OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
          LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
          hv_ret = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x⌝)) :=
  itree_wpWith_to_pl_wp_plain (γt := γt) (st := st) hsub hbc hfind hparams hnb hsem φ

theorem itree_wpPure_to_pl_wp_plain {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : LLBC.Prog} {fnEnv : FnEnv LeanDev.ITree.EmptyE}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) (eraseTy (toSymbolicTy fd.retTy))}
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (toDataVal (toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (φ : eraseTy (toSymbolicTy fd.retTy) → Prop) :
    ⊢@{IProp GF}
      LLBC.Iris.ownLLBCProg prog -∗
      LeanDev.ITree.Iris.wpPure E t_main (fun x => iprop(⌜φ x⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) st E (fun w => iprop(
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (x : eraseTy (toSymbolicTy fd.retTy)),
          w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
          OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
          LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
          hv_ret = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x⌝)) :=
  itree_wpWith_to_pl_wp_plain (γt := γt) (st := st) (MSpecs := LeanDev.ITree.Iris.MagicSpecs.empty)
    hsub hbc hfind hparams hnb hsem φ

theorem pl_safe_of_borrowChecksSem_wpWithFail_plain
    {Eff : LeanDev.ITree.Effect}
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (eraseTy (toSymbolicTy fd.retTy))}
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (toDataVal (toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (allowUnwind allowAbort : Prop)
    (φ : eraseTy (toSymbolicTy fd.retTy) → Prop)
    (hwp : ∀ [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpWithAbort (@MSpecs inst) ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
          t_main (fun x => iprop(⌜φ x⌝))) :
    let postPlain : PL.Iris.RtVal → Prop := fun w =>
      (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
          (x : eraseTy (toSymbolicTy fd.retTy)),
        w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
        OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
        LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
        hv_ret = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x) ∨
      (allowUnwind ∧ w = .eff .panic) ∨
      (allowAbort ∧ w = .eff .abort)
    let σ₀ : PL.Iris.RtState :=
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name []) σ₀ (fun v _ => postPlain v) := by
  intro postPlain σ₀
  have Hwp_pl : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      ⊢@{IProp LLBC.Iris.LLBCS}
        LLBC.Iris.ownLLBCProg prog -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) .NotStuck ⊤ (fun v => iprop(⌜postPlain v⌝)) := by
    intro inst γt
    iintro #Hprog
    ihave Hwp_h := @hwp inferInstance
    ihave Hwp_e := itree_wpWithFail_to_pl_wp_plain (γt := γt) (st := .NotStuck) (E := ⊤)
      (MSpecs := @MSpecs inferInstance) CoPset.subseteq_top hbc hfind hparams hnb hsem
      ⟨iprop(⌜allowUnwind⌝), iprop(⌜allowAbort⌝)⟩ allowUnwind allowAbort
      (by iintro %h; ipureintro; exact h) (by iintro %h; ipureintro; exact h) φ $$ Hprog Hwp_h
    iapply (LLBC.Iris.lwp_mono (fun w => by
      iintro %((⟨hw, ha⟩ | ⟨hw, hu⟩ | hok))
      · ipureintro; exact .inr (.inr ⟨ha, hw⟩)
      · ipureintro; exact .inr (.inl ⟨hu, hw⟩)
      · ipureintro; exact .inl hok)) $$ Hwp_e
  exact LLBC.Iris.llbc_adequacy_prog prog (.call fd.name []) postPlain Hwp_pl

theorem pl_safe_of_borrowChecksSem_wp_plain
    {Eff : LeanDev.ITree.Effect}
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    {prog : LLBC.Prog} {fnEnv : FnEnv Eff}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (eraseTy (toSymbolicTy fd.retTy))}
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (toDataVal (toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (φ : eraseTy (toSymbolicTy fd.retTy) → Prop)
    (hwp : ∀ [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp (@MSpecs inst) ⊤ t_main (fun x => iprop(⌜φ x⌝))) :
    let postPlain : PL.Iris.RtVal → Prop := fun w =>
      ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
          (x : eraseTy (toSymbolicTy fd.retTy)),
        w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
        OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
        LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
        hv_ret = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x
    let σ₀ : PL.Iris.RtState :=
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name []) σ₀ (fun v _ => postPlain v) := by
  intro postPlain σ₀
  have Hwp_pl : ∀ [LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      ⊢@{IProp LLBC.Iris.LLBCS}
        LLBC.Iris.ownLLBCProg prog -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.call fd.name []) .NotStuck ⊤ (fun v => iprop(⌜postPlain v⌝)) := by
    intro inst γt
    iintro #Hprog
    ihave Hwp_h := @hwp inferInstance
    iapply itree_wp_to_pl_wp_plain (γt := γt) (st := .NotStuck) (E := ⊤) (MSpecs := @MSpecs inferInstance)
      CoPset.subseteq_top hbc hfind hparams hnb hsem φ $$ Hprog Hwp_h
  exact LLBC.Iris.llbc_adequacy_prog prog (.call fd.name []) postPlain Hwp_pl

theorem pl_safe_of_borrowChecksSem_wpPure_plain
    {prog : LLBC.Prog} {fnEnv : FnEnv LeanDev.ITree.EmptyE}
    (hbc : ∀ fd_sym ∈ toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧ BorrowChecksSem (toSymbolicProg prog) fnEnv fd_sym f_sem)
    {fd : LLBC.FunDecl} (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hnb : (toSymbolicTy fd.retTy).hasBorrows = Bool.false)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) (eraseTy (toSymbolicTy fd.retTy))}
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (toDataVal (toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (φ : eraseTy (toSymbolicTy fd.retTy) → Prop)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ t_main (fun x => iprop(⌜φ x⌝))) :
    let postPlain : PL.Iris.RtVal → Prop := fun w =>
      ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
          (x : eraseTy (toSymbolicTy fd.retTy)),
        w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
        OwnPlainValTy (toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
        LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
        hv_ret = toDataVal (toSymbolicTy fd.retTy) x ∧ φ x
    let σ₀ : PL.Iris.RtState :=
      { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name []) σ₀ (fun v _ => postPlain v) :=
  pl_safe_of_borrowChecksSem_wp_plain (fun [_] => LeanDev.ITree.Iris.MagicSpecs.empty)
    hbc hfind hparams hnb hsem φ hwp

end LeanDev.LLBCSharp.IrisWP
