/-
  End-to-End Iris Adequacy of `LLBC#` Borrow-Checking & `HLLC` Verification with Respect to `PL.Iris`.

  Connects `LLBCSharp.BorrowChecksHLLC` and `HLLC.Iris.wp` directly to upstream
  `_root_.Iris.ProgramLogic.adequate .NotStuck` on the compiled `PL` program (`PL.compileProg prog`),
  without intermediate program-level wrappers.
-/
import LeanDev.LLBCSharp.IrisWP.FnSound
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.HLLC.Simplifier.Semantics
import LeanDev.HLLC.Iris.Tactics
import LeanDev.PL.Compilation

namespace LeanDev

/-! ## 1. Pure List & Lookup Glue Helpers -/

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

theorem forall₂_borrowChecksHLLC {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name) :
    List.Forall₂ (LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw)
      (LLBCSharp.toSymbolicProg prog) prog_hllc_raw :=
  forall₂_of_all_mem_names_eq
    (fun hR => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hname, _⟩ := hR; exact hname)
    hbc (by rwa [toSymbolicProg_map_name]) (by rwa [toSymbolicProg_map_name])

/-! ## 2. Direct Iris Adequacy for Closed `PL` Entry Points -/

/-- Initial `PL.Iris` runtime state for a compiled `LLBC` program (empty heap). -/
abbrev initPLRtState (prog : LLBC.Prog) : PL.Iris.RtState :=
  { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Mem) }

/-- Plain return-value postcondition on `PL.Iris.RtVal` induced by an `HLLC` postcondition `φ`. -/
abbrev PLCallPostPlain (fd : LLBC.FunDecl) (φ : HLLC.Iris.RtVal → Prop) : PL.Iris.RtVal → Prop := fun w =>
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : HLLC.Val),
    w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
    LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
    LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret ∧
    φ (.val hv_ret)

abbrev PLSafeCall (prog : LLBC.Prog) (fd : LLBC.FunDecl) (φ : HLLC.Iris.RtVal → Prop) : Prop :=
  _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name []) (initPLRtState prog)
    (fun v _ => PLCallPostPlain fd φ v)

theorem adequate_mono {s : _root_.Iris.Stuckness}
    {e₁ : PL.Iris.Expr} {σ₁ : PL.Iris.RtState} {φ ψ : PL.Iris.RtVal → PL.Iris.RtState → Prop}
    (had : _root_.Iris.ProgramLogic.adequate s e₁ σ₁ φ)
    (himp : ∀ v σ, φ v σ → ψ v σ) :
    _root_.Iris.ProgramLogic.adequate s e₁ σ₁ ψ where
  adequate_result t₂ σ₂ v₂ hs := himp v₂ σ₂ (had.adequate_result t₂ σ₂ v₂ hs)
  adequate_not_stuck := had.adequate_not_stuck

theorem plCallPostPlain_eq_lit {τ : LLBC.Ty} {l : LLBC.Lit} {w : PL.Iris.RtVal}
    {vs_ret : PL.PLVal} {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val}
    (hw : w = .val vs_ret)
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_ret_llbc hv_ret)
    (hvc : LLBC.Iris.ValConcretizes (fun _ => default) v_ret_llbc vs_ret)
    (hlit : hv_ret = .lit l) :
    w = .val [.lit (PL.compileLit l)] := by
  subst hw hlit
  have hpv := hp.to_ownPlainVal
  cases hpv with
  | lit _ =>
    cases hvc
    rfl

/-- Direct end-to-end Iris `.NotStuck` adequacy for any 0-parameter plain-returning function `fd`
    in a borrow-checked `LLBC` program `prog`. -/
theorem pl_adequate_of_hllc_wp
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    {fd : LLBC.FunDecl} {φ : HLLC.Iris.RtVal → Prop}
    (hbc : ∀ fd' ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd' fd_hllc)
    (hmem : fd ∈ prog)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜φ r⌝)))
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide)
    (hnot_panic : ¬ φ .panic := by nofun)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => PLCallPostPlain fd φ v) :=
  LLBCSharp.IrisWP.pl_safe_of_borrowChecksHLLC_wp_plain
    (forall₂_borrowChecksHLLC hbc hnodup hnames)
    hprog (findFun?_of_mem_of_nodup hnodup hmem) hparams hnb φ hnot_panic hwp

/-- Direct concrete-literal Iris `.NotStuck` adequacy: concludes `v = .val [.lit (PL.compileLit l)]`
    with zero `LLBCSharp` or `HLLC` definitions in the theorem statement. -/
theorem pl_adequate_lit_of_hllc_wp
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    {fd : LLBC.FunDecl} (l : LLBC.Lit)
    (hbc : ∀ fd' ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd' fd_hllc)
    (hmem : fd ∈ prog)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜r = .val (.lit l)⌝)))
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  have had := pl_adequate_of_hllc_wp hbc hmem hwp hprog hnodup hnames (by nofun) hparams hnb
  exact adequate_mono had fun v _ ⟨vs_ret, v_ret_llbc, hv_ret, hw, _, hp, hvc, hφ⟩ =>
    plCallPostPlain_eq_lit hw hp hvc (HLLC.Iris.RtVal.val.inj hφ)

/-- Direct Iris `.NotStuck` adequacy for a `()`-returning entry point (such as `fn main()`). -/
theorem pl_adequate_unit_of_hllc_wp
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    {fd : LLBC.FunDecl}
    (hbc : ∀ fd' ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd' fd_hllc)
    (hmem : fd ∈ prog)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜r = .unit⌝)))
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_lit_of_hllc_wp .unit hbc hmem hwp hprog hnodup hnames hparams hnb

/-- Direct Iris `.NotStuck` adequacy for an `int`-returning entry point. -/
theorem pl_adequate_int_of_hllc_wp
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    {fd : LLBC.FunDecl} (n : Int)
    (hbc : ∀ fd' ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd' fd_hllc)
    (hmem : fd ∈ prog)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        HLLC.Iris.wp ⊤ prog_hllc (.call fd.name []) (fun r => iprop(⌜r = .int n⌝)))
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit (.int n)]) :=
  pl_adequate_lit_of_hllc_wp (.int n) hbc hmem hwp hprog hnodup hnames hparams hnb

end LeanDev
