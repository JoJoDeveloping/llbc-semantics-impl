/-
  Adequacy of `LLBC#` Borrow-Checking & `HLLC` Verification with Respect to `PL.Iris`
  (Option A Iris Stack).
-/
import LeanDev.LLBCSharp.IrisWP.FnSound
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.HLLC.Simplifier.Semantics
import LeanDev.HLLC.Iris.Adequacy
import LeanDev.HLLC.Iris.Tactics
import LeanDev.PL.Compilation
import LeanDev.PL.Iris.Equivalence

namespace LeanDev

/-! ## 1. Pure List & Compilation Glue Helpers -/

theorem findFun?_of_mem_of_nodup {prog : LLBC.Prog} {fd : LLBC.FunDecl}
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup)
    (hmem : fd ∈ prog) :
    prog.findFun? fd.name = some fd := by
  induction prog with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [LLBC.Prog.findFun?, List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : (hd.name == fd.name) = false := by
        apply beq_false_of_ne
        intro heq
        exact hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [hne]
      exact ih hnodup.2 htl

theorem compileRval_compileToHLPLRval (rv : LLBC.Rval) :
    PL.compileRval (LLBC.compileToHLPLRval rv) = PL.compileRval rv := by
  cases rv <;> rfl

theorem compileStmt_compileToHLPLStmt (s : LLBC.Stmt) :
    PL.compileStmt (LLBC.compileToHLPLStmt s) = PL.compileStmt s := by
  induction s with
  | assign p rv => simp [LLBC.compileToHLPLStmt, PL.compileStmt, compileRval_compileToHLPLRval]
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp [LLBC.compileToHLPLStmt, PL.compileStmt, ih₀, ih₁]
  | loop _ ih => simp [LLBC.compileToHLPLStmt, PL.compileStmt, ih]
  | skip | output _ | ret | panic | brk _ | cont _ | call _ _ _ => rfl

theorem compileLLBCToPLStmt_eq_compileStmt (s : LLBC.Stmt) :
    PL.compileLLBCToPLStmt s = PL.compileStmt s :=
  compileStmt_compileToHLPLStmt s

theorem compileLLBCToPLFunDecl_eq_compileFunDecl (fd : LLBC.FunDecl) :
    PL.compileLLBCToPLFunDecl fd = PL.compileFunDecl fd := by
  simp [PL.compileLLBCToPLFunDecl, LLBC.compileToHLPLFunDecl, PL.compileFunDecl,
    compileStmt_compileToHLPLStmt]

theorem compileLLBCToPLProg_eq_compileProg (prog : LLBC.Prog) :
    PL.compileLLBCToPLProg prog = PL.compileProg prog := by
  simp only [PL.compileLLBCToPLProg, PL.compileProg, LLBC.compileToHLPLProg,
    Function.comp_def, List.map_map]
  exact List.map_congr_left fun fd _ => compileLLBCToPLFunDecl_eq_compileFunDecl fd

theorem pl_stepEvalStmt_call_not_panic_of_pl_safe
    {prog : LLBC.Prog} {fd : LLBC.FunDecl}
    (hfind : prog.findFun? fd.name = some fd)
    (hparams : fd.params = [])
    (hsteps_np : ∀ {k : Nat} {e' : PL.Iris.Expr} {σ' : PL.Iris.RtState},
      PL.Iris.Steps k (PL.Iris.Expr.call fd.name [])
        { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) } e' σ' →
        e' ≠ .val (.eff .panic))
    (dest : PL.Place) (n : Nat) (Ω'_pl : PL.State)
    (hpanic : PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n PL.State.empty
      (.call dest fd.name []) (.done .panic Ω'_pl)) :
    False := by
  rw [compileLLBCToPLProg_eq_compileProg] at hpanic
  cases hpanic with
  | @callPanic n' _ Ω₁ Ω₂ _ _ _ _ fd_pl hfd hargs hinit hbody =>
    have hfd_eq : fd_pl = PL.compileFunDecl fd := by
      have := PL.compileProg_findFun? prog fd.name
      rw [hfind, hfd] at this
      simpa using this
    subst hfd_eq
    have hp_nil : (PL.compileFunDecl fd).params = [] := by
      simp [PL.compileFunDecl, hparams]
    have hargs' : PL.PassArgs PL.State.empty (PL.compileFunDecl fd).params [] Ω₁ := hargs
    rw [hp_nil] at hargs
    cases hargs
    obtain ⟨argVals, localBlocks, retBlock, hforall, hinitFrame, hneg₂, _, _, _, _⟩ :=
      PL.Iris.passArgs_initVars_to_initCallFrame PL.Iris.State.NoNegFrames.empty hargs' hinit
    cases hforall
    have hstep_call : PL.Iris.Step (.call fd.name [])
        { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }
        (.callWrap localBlocks retBlock (PL.compileFunDecl fd).retSz
          (PL.Iris.toRuntimeStmt Ω₂.getEnv? (PL.compileFunDecl fd).body))
        (PL.Iris.RtState.ofProgState (PL.compileProg prog) Ω₂) :=
      PL.Iris.Step.of_headStep (.callS rfl (by simpa [PL.Iris.RtState.findFun?] using hfd) hinitFrame)
    obtain ⟨k_body, hk_body⟩ := PL.Iris.stepEvalStmt_done_to_steps hbody hneg₂ rfl
    have hfill_body := hk_body.fillItem (.callWrap localBlocks retBlock (PL.compileFunDecl fd).retSz)
    have hstep_panic : PL.Iris.Step
        (.callWrap localBlocks retBlock (PL.compileFunDecl fd).retSz (.val (.eff .panic)))
        (PL.Iris.RtState.ofProgState (PL.compileProg prog) Ω'_pl)
        (.val (.eff .panic))
        (PL.Iris.RtState.ofProgState (PL.compileProg prog) Ω'_pl) :=
      PL.Iris.Step.of_headStep .callWrapPanicS
    have hk_all := ((PL.Iris.Steps.one hstep_call).trans hfill_body).trans (PL.Iris.Steps.one hstep_panic)
    exact hsteps_np hk_all rfl

private theorem forall₂_of_all_mem_names_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hname_of_R : ∀ {a b}, R a b → g b = f a)
    {xs : List α} {ys : List β}
    (hall : ∀ a ∈ xs, ∃ b ∈ ys, R a b)
    (hnodup : (xs.map f).Nodup)
    (hnames : ys.map g = xs.map f) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp at hnames
  | cons a xs ih =>
    cases ys with
    | nil => simp at hnames
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq] at hnames
      simp only [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨b', hb'_mem, hR⟩ := hall a List.mem_cons_self
      have hgb' : g b' = f a := hname_of_R hR
      rcases List.mem_cons.mp hb'_mem with rfl | hb'_tl
      · refine .cons hR (ih (fun a' ha' => ?_) hnodup.2 hnames.2)
        obtain ⟨b₂, hb₂_mem, hR₂⟩ := hall a' (List.mem_cons_of_mem _ ha')
        rcases List.mem_cons.mp hb₂_mem with rfl | hb₂_tl
        · exfalso
          have hfa' : f a' ∈ xs.map f := List.mem_map_of_mem ha'
          rw [← hname_of_R hR₂, hnames.1] at hfa'
          exact hnodup.1 hfa'
        · exact ⟨b₂, hb₂_tl, hR₂⟩
      · exfalso
        have hgb'_tl : g b' ∈ ys.map g := List.mem_map_of_mem hb'_tl
        rw [hgb', hnames.2] at hgb'_tl
        exact hnodup.1 hgb'_tl

private theorem toSymbolicProg_map_name (prog : LLBC.Prog) :
    (LLBCSharp.toSymbolicProg prog).map LLBCSharp.FunDecl.name = prog.map LLBC.FunDecl.name := by
  induction prog with
  | nil => rfl
  | cons hd tl _ => simp [LLBCSharp.toSymbolicProg, LLBCSharp.toSymbolicFunDecl]

private theorem forall₂_borrowChecksHLLC {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name) :
    List.Forall₂ (LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw)
      (LLBCSharp.toSymbolicProg prog) prog_hllc_raw :=
  forall₂_of_all_mem_names_eq
    (fun hR => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hname, _⟩ := hR; exact hname)
    hbc (by rwa [toSymbolicProg_map_name]) (by rwa [toSymbolicProg_map_name])

/-! ## 2. Program Adequacy (`ProgSafe`, `ProgAdequate`, `ProgAdequateHLLC`) -/

def ProgSafe (prog : LLBC.Prog) : Prop :=
  (prog.map LLBC.FunDecl.name).Nodup ∧
  ∃ prog_hllc_raw : HLLC.Prog,
    List.Forall₂ (LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw)
      (LLBCSharp.toSymbolicProg prog) prog_hllc_raw ∧
    ∀ {hlc : _root_.Iris.HasLC} {st : _root_.Iris.Stuckness} {E : CoPset}
      {GF : _root_.Iris.BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF],
      ↑LLBC.Iris.llbcN ⊆ E →
      ⊢@{_root_.Iris.IProp GF}
        LLBC.Iris.LLBCInv -∗
        LLBC.Iris.ownLLBCProg prog -∗
        □ LLBCSharp.IrisWP.ProgFnSpecs st E (LLBCSharp.toSymbolicProg prog) prog_hllc_raw

abbrev ProgAdequate (prog : LLBC.Prog) : Prop := ProgSafe prog

def ProgAdequateHLLC (prog : LLBC.Prog) (prog_hllc : HLLC.Prog) : Prop :=
  ProgAdequate prog ∧
  ∃ prog_hllc_raw : HLLC.Prog,
    (prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw) ∧
    List.Forall₂ (LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw)
      (LLBCSharp.toSymbolicProg prog) prog_hllc_raw

theorem progAdequate_of_borrowChecksHLLC
    {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide) :
    ProgAdequate prog := by
  have hfa := forall₂_borrowChecksHLLC hbc hnodup hnames
  exact ⟨hnodup, prog_hllc_raw, hfa, fun hsub => LLBCSharp.IrisWP.prog_fnSpecs_sound hsub hfa⟩

theorem progAdequateHLLC_of_borrowChecksHLLC
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide) :
    ProgAdequateHLLC prog prog_hllc :=
  ⟨progAdequate_of_borrowChecksHLLC hbc hnodup hnames, prog_hllc_raw, hprog,
    forall₂_borrowChecksHLLC hbc hnodup hnames⟩

/-! ## 3. Closed Entry-Point Safety & Panic-Freedom Transfer -/

abbrev initPLRtState (prog : LLBC.Prog) : PL.Iris.RtState :=
  { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }

abbrev PLCallPostPlain (fd : LLBC.FunDecl) (φ : HLLC.Iris.RtVal → Prop) : PL.Iris.RtVal → Prop := fun w =>
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val),
    w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
    LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
    LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
    φ (.val hv_ret)

abbrev PLSafeCall (prog : LLBC.Prog) (fd : LLBC.FunDecl) (φ : HLLC.Iris.RtVal → Prop) : Prop :=
  _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name []) (initPLRtState prog)
    (fun v _ => PLCallPostPlain fd φ v) ∧
  (∀ {k : Nat} {e' : PL.Iris.Expr} {σ' : PL.Iris.RtState},
    PL.Iris.Steps k (PL.Iris.Expr.call fd.name []) (initPLRtState prog) e' σ' →
      (∀ v, e' = .val v → PLCallPostPlain fd φ v) ∧
      e' ≠ .val (.eff .panic) ∧
      ((∃ v, e' = .val v) ∨ ∃ e'' σ'', PL.Iris.Step e' σ' e'' σ''))

theorem pl_not_panic_of_hllc_wp
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {φ : HLLC.Iris.RtVal → Prop}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic := by nofun)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    PLSafeCall prog fd φ := by
  obtain ⟨⟨hnodup, _⟩, prog_hllc_raw, hprog, hfa⟩ := hadeq
  exact LLBCSharp.IrisWP.pl_safe_of_borrowChecksHLLC_wp_plain
    hfa hprog (findFun?_of_mem_of_nodup hnodup hmem) hparams hnb φ hnot_panic hwp

theorem end_to_end_hllc_wp_to_pl_safety
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {φ : HLLC.Iris.RtVal → Prop}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (hparams : fd.params = [] := by rfl)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic := by nofun)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    ProgSafe prog ∧ PLSafeCall prog fd φ :=
  ⟨hadeq.1, pl_not_panic_of_hllc_wp hadeq hmem hwp hnot_panic hparams hnb⟩

theorem pl_stepEvalStmt_not_panic_of_hllc_wp
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {φ : HLLC.Iris.RtVal → Prop}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)))
    (hnot_panic : ¬ φ .panic := by nofun)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl)
    (dest : PL.Place := .var fd.retVar) :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n PL.State.empty
      (.call dest fd.name []) (.done .panic Ω'_pl) := by
  have hsteps_np : ∀ {k : Nat} {e' : PL.Iris.Expr} {σ' : PL.Iris.RtState},
      PL.Iris.Steps k (PL.Iris.Expr.call fd.name []) (initPLRtState prog) e' σ' →
        e' ≠ .val (.eff .panic) :=
    fun hs => ((pl_not_panic_of_hllc_wp hadeq hmem hwp hnot_panic hparams hnb).2 hs).2.1
  exact fun n Ω'_pl hpanic =>
    pl_stepEvalStmt_call_not_panic_of_pl_safe
      (findFun?_of_mem_of_nodup hadeq.1.1 hmem) hparams hsteps_np dest n Ω'_pl hpanic

end LeanDev