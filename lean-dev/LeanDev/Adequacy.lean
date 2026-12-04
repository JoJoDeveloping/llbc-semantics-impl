/-
  End-to-End Iris Adequacy of `LLBC#` Borrow-Checking & `ITree` Verification with Respect to `PL.Iris`.

  Connects `LLBCSharp.BorrowChecksSem` and `ITree.Iris.wp` / `wpPure` directly to upstream
  `_root_.Iris.ProgramLogic.adequate .NotStuck` on the compiled `PL` program (`PL.compileProg prog`),
  without intermediate program-level wrappers.
-/
import LeanDev.LLBCSharp.IrisWP.FnSound
import LeanDev.PL.Compilation

namespace LeanDev

section

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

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

/-! ## 2. Direct Iris Adequacy for Closed `PL` Entry Points -/

/-- Initial `PL.Iris` runtime state for a compiled `LLBC` program (empty heap). -/
abbrev initPLRtState (prog : LLBC.Prog) : PL.Iris.RtState :=
  { fns := PL.Iris.Prog.toFnEnv (PL.compileProg prog), heap := (∅ : PL.Iris.RtMem) }

/-- Plain return-value postcondition on `PL.Iris.RtVal` induced by a native Lean postcondition `φ`. -/
abbrev PLCallPostPlain (fd : LLBC.FunDecl)
    (φ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy) → Prop) :
    PL.Iris.RtVal → Prop := fun w =>
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
      (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy)),
    w = .val vs_ret ∧ vs_ret.length = fd.retTy.sizeof ∧
    LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy fd.retTy) v_ret_llbc hv_ret ∧
    LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
    hv_ret = LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x ∧ φ x

theorem adequate_mono {s : _root_.Iris.Stuckness}
    {e₁ : PL.Iris.Expr} {σ₁ : PL.Iris.RtState} {φ ψ : PL.Iris.RtVal → PL.Iris.RtState → Prop}
    (had : _root_.Iris.ProgramLogic.adequate s e₁ σ₁ φ)
    (himp : ∀ v σ, φ v σ → ψ v σ) :
    _root_.Iris.ProgramLogic.adequate s e₁ σ₁ ψ where
  adequate_result t₂ σ₂ v₂ hs := himp v₂ σ₂ (had.adequate_result t₂ σ₂ v₂ hs)
  adequate_not_stuck := had.adequate_not_stuck

theorem plCallPostPlain_eq_lit {τ : LLBC.Ty} {l : LLBC.Lit} {w : PL.Iris.RtVal}
    {vs_ret : PL.PLVal} {v_ret_llbc : LLBC.Val} {hv_ret : LLBCSharp.DataVal}
    (hw : w = .val vs_ret)
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_ret_llbc hv_ret)
    (hvc : LLBC.PlainValConcretizes v_ret_llbc vs_ret)
    (hlit : hv_ret = .lit l) :
    w = .val [.lit (PL.compileLit l)] := by
  subst hw hlit
  have hpv := hp.to_ownPlainVal
  cases hpv with
  | lit _ =>
    dsimp only [LLBC.PlainValConcretizes] at hvc
    subst hvc
    rfl

/-- Direct end-to-end Iris `.NotStuck` adequacy for any 0-parameter plain-returning function `fd`
    in a borrow-checked `LLBC` program `prog` under custom effects `Eff` and `MSpecs`. -/
theorem pl_adequate_of_itree_wpWith
    {Eff : LeanDev.ITree.Effect}
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {fd : LLBC.FunDecl}
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff)
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy))}
    {φ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy) → Prop}
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main (fun x =>
        .ret (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, [])))
    (hwp : ∀ [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp (@MSpecs inst) ⊤ t_main (fun x => iprop(⌜φ x⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => PLCallPostPlain fd φ v) :=
  LLBCSharp.IrisWP.pl_safe_of_borrowChecksSem_wp_plain MSpecs
    hbc (findFun?_of_mem_of_nodup hnodup hmem) hparams hnb hsem φ hwp

/-- Direct end-to-end Iris `.NotStuck` adequacy for any 0-parameter plain-returning function `fd`
    in a borrow-checked `LLBC` program `prog` verified via `ITree.Iris.wpPure`. -/
theorem pl_adequate_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl}
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy))}
    {φ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy) → Prop}
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main (fun x =>
        .ret (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ t_main (fun x => iprop(⌜φ x⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => PLCallPostPlain fd φ v) :=
  LLBCSharp.IrisWP.pl_safe_of_borrowChecksSem_wpPure_plain
    hbc (findFun?_of_mem_of_nodup hnodup hmem) hparams hnb hsem φ hwp

/-- Direct concrete-literal Iris `.NotStuck` adequacy via `ITree.Iris.wpPure`: concludes
    `v = .val [.lit (PL.compileLit l)]` with zero `LLBCSharp` definitions in the postcondition. -/
theorem pl_adequate_lit_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl} (l : LLBC.Lit)
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy))}
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main (fun x =>
        .ret (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ t_main (fun x =>
          iprop(⌜LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x = .lit l⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  have had := pl_adequate_of_itree_wp hbc hmem hsem hwp hnodup hparams hnb
  exact adequate_mono had fun v _ ⟨vs_ret, v_ret_llbc, hv_ret, _, hw, _, hp, hvc, hval, hφ⟩ =>
    plCallPostPlain_eq_lit hw hp hvc (hval.trans hφ)

/-- Direct Iris `.NotStuck` adequacy for a `()`-returning entry point (such as `fn main()`). -/
theorem pl_adequate_unit_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl}
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Unit)
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()) (fun () => .ret (.lit .unit, [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hret : fd.retTy = .unit := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hparams hret
  subst hret
  have hsem' : ∃ f_sem, fnEnv name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()) (fun x =>
        .ret (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy .unit) x, [])) := by
    rcases hsem with ⟨f_sem, hfn, hbind⟩
    refine ⟨f_sem, hfn, hbind.trans ?_⟩
    congr 1
  exact pl_adequate_lit_of_itree_wp (t_main := f_main ()) .unit hbc hmem hsem'
    (by
      intro inst
      exact (@hwp inst).trans (LeanDev.ITree.Iris.wp_mono fun _ => by
        dsimp only; iintro %hx; subst hx; ipureintro; rfl))
    (hnodup := hnodup) (hparams := hparams) (hnb := rfl)

/-- Direct Iris `.NotStuck` adequacy for an `int`-returning entry point. -/
theorem pl_adequate_int_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl} (n : Int)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Int)
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()) (fun m => .ret (.lit (.int m), [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hret : fd.retTy = .int := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit (.int n)]) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hparams hret
  subst hret
  exact pl_adequate_lit_of_itree_wp (t_main := f_main ()) (.int n) hbc hmem hsem
    (by
      intro inst
      exact (@hwp inst).trans (LeanDev.ITree.Iris.wp_mono fun _ => by
        dsimp only; iintro %hx; subst hx; ipureintro; rfl))
    (hnodup := hnodup) (hparams := hparams) (hnb := rfl)

end

end LeanDev
