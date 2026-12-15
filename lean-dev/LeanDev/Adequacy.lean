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
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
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

/-- Unwind- and abort-tolerant end-to-end Iris `.NotStuck` adequacy for a 0-parameter
    plain-returning function `fd` in a borrow-checked `LLBC` program `prog`. -/
theorem pl_safe_allow_unwind_abort_of_itree_wp
    {Eff : LeanDev.ITree.Effect}
    (MSpecs : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {fd : LLBC.FunDecl}
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff)
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy))}
    (allowUnwind allowAbort : Prop)
    {φ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy) → Prop}
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (hwp : ∀ [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpWithAbort (@MSpecs inst) ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
          t_main (fun x => iprop(⌜φ x⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => PLCallPostPlain fd φ v ∨ (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) :=
  LLBCSharp.IrisWP.pl_safe_of_borrowChecksSem_wpWithFail_plain MSpecs
    hbc (findFun?_of_mem_of_nodup hnodup hmem) hparams hnb hsem allowUnwind allowAbort φ hwp

/-- Specialization of `pl_safe_allow_unwind_abort_of_itree_wp` proving termination at `.eff .abort`
    (`allowUnwind = False`, `allowAbort = True`, `φ := fun _ => False`). -/
theorem pl_adequate_abort_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl}
    {t_main : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
      (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy fd.retTy))}
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPureWithAbort ⊤ iprop(False) iprop(True)
          t_main (fun _ => iprop(False)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .eff .abort) := by
  have had := pl_safe_allow_unwind_abort_of_itree_wp
    (fun [_] => LeanDev.ITree.Iris.MagicSpecs.empty)
    False True (φ := fun _ => False) hbc hmem hsem
    (by
      intro inst
      have h := @hwp inst
      dsimp only [LeanDev.ITree.Iris.wpPureWithAbort] at h
      exact h)
    hnodup hparams hnb
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, hf⟩ | ⟨hf, _⟩ | ⟨_, hv⟩
    · exact False.elim hf
    · exact False.elim hf
    · exact hv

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
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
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
      f_sem [] = LeanDev.ITree.ITree.bind t_main.catchUnwind (fun
        | .inl x  => .ret (.inl (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy fd.retTy) x, []))
        | .inr () => .ret (.inr [])))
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
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun s =>
        LLBCSharp.wrapFnToSem.match_1 (E := LeanDev.ITree.EmptyE)
          { LLBCSharp.toSymbolicFunDecl fd with params := [], retTy := .unit }
          (fun _ => LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
            (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE))
          s
          (fun _ => .ret (.inl (.lit .unit, [])))
          (fun _ => .ret (.inr []))))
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
  rcases hsem with ⟨f_sem, hfn, hbind⟩
  exact pl_adequate_lit_of_itree_wp (t_main := f_main ()) .unit hbc hmem
    ⟨f_sem, hfn, hbind.trans (by congr 1; funext z; cases z <;> rfl)⟩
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
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun s =>
        LLBCSharp.wrapFnToSem.match_1 (E := LeanDev.ITree.EmptyE)
          { LLBCSharp.toSymbolicFunDecl fd with params := [], retTy := .int }
          (fun _ => LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
            (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE))
          s
          (fun m => .ret (.inl (.lit (.int m), [])))
          (fun _ => .ret (.inr []))))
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
  rcases hsem with ⟨f_sem, hfn, hbind⟩
  exact pl_adequate_lit_of_itree_wp (t_main := f_main ()) (.int n) hbc hmem
    ⟨f_sem, hfn, hbind.trans (by congr 1; funext z; cases z <;> rfl)⟩
    (by
      intro inst
      exact (@hwp inst).trans (LeanDev.ITree.Iris.wp_mono fun _ => by
        dsimp only; iintro %hx; subst hx; ipureintro; rfl))
    (hnodup := hnodup) (hparams := hparams) (hnb := rfl)

/-- Unwind- and abort-tolerant Iris `.NotStuck` adequacy for a `()`-returning entry point
    (works directly with `⟨_, prog_fnEnv_main, rfl⟩`). -/
theorem pl_safe_allow_unwind_abort_unit_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl}
    (allowUnwind allowAbort : Prop)
    (φ : Unit → Prop)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Unit)
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun s =>
        LLBCSharp.wrapFnToSem.match_1 (E := LeanDev.ITree.EmptyE)
          { LLBCSharp.toSymbolicFunDecl fd with params := [], retTy := .unit }
          (fun _ => LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
            (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE))
          s
          (fun _ => .ret (.inl (.lit .unit, [])))
          (fun _ => .ret (.inr []))))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPureWithAbort ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
          (f_main ()) (fun r => iprop(⌜φ r⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hret : fd.retTy = .unit := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => (φ () ∧ v = .val [.lit .unit]) ∨ (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hparams hret
  subst hret
  rcases hsem with ⟨f_sem, hfn, hbind⟩
  have had := pl_safe_allow_unwind_abort_of_itree_wp
    (fun [_] => LeanDev.ITree.Iris.MagicSpecs.empty)
    (t_main := f_main ()) allowUnwind allowAbort (φ := φ)
    hbc hmem
    ⟨f_sem, hfn, hbind.trans (by congr 1; funext z; cases z <;> rfl)⟩
    (by
      intro inst
      have h := @hwp inst
      dsimp only [LeanDev.ITree.Iris.wpPureWithAbort] at h
      exact h)
    hnodup hparams rfl
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨vs_ret, v_ret_llbc, hv_ret, u, hw, _, hp, hvc, hval, hφ⟩ | hp | ha
    · cases u
      exact .inl ⟨hφ, plCallPostPlain_eq_lit (τ := .unit) hw hp hvc hval⟩
    · exact .inr (.inl hp)
    · exact .inr (.inr ha)

/-- Unwind- and abort-tolerant Iris `.NotStuck` adequacy for an `int`-returning entry point
    (works directly with `⟨_, prog_fnEnv_main, rfl⟩`). -/
theorem pl_safe_allow_unwind_abort_int_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl}
    (allowUnwind allowAbort : Prop)
    (φ : Int → Prop)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Int)
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun s =>
        LLBCSharp.wrapFnToSem.match_1 (E := LeanDev.ITree.EmptyE)
          { LLBCSharp.toSymbolicFunDecl fd with params := [], retTy := .int }
          (fun _ => LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
            (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE))
          s
          (fun m => .ret (.inl (.lit (.int m), [])))
          (fun _ => .ret (.inr []))))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPureWithAbort ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
          (f_main ()) (fun r => iprop(⌜φ r⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hret : fd.retTy = .int := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => (∃ m, φ m ∧ v = .val [.lit (.int m)]) ∨ (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) := by
  rcases fd with ⟨name, regions, params, locals, retVar, retTy, body, outlives⟩
  simp only at hparams hret
  subst hret
  rcases hsem with ⟨f_sem, hfn, hbind⟩
  have had := pl_safe_allow_unwind_abort_of_itree_wp
    (fun [_] => LeanDev.ITree.Iris.MagicSpecs.empty)
    (t_main := f_main ()) allowUnwind allowAbort (φ := φ)
    hbc hmem
    ⟨f_sem, hfn, hbind.trans (by congr 1; funext z; cases z <;> rfl)⟩
    (by
      intro inst
      have h := @hwp inst
      dsimp only [LeanDev.ITree.Iris.wpPureWithAbort] at h
      exact h)
    hnodup hparams rfl
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨vs_ret, v_ret_llbc, hv_ret, m, hw, _, hp, hvc, hval, hφ⟩ | hp | ha
    · exact .inl ⟨m, hφ, plCallPostPlain_eq_lit (τ := .int) hw hp hvc hval⟩
    · exact .inr (.inl hp)
    · exact .inr (.inr ha)

/-- Specialization proving `.eff .abort` termination for a `()`-returning entry point
    (works directly with `⟨_, prog_fnEnv_main, rfl⟩`). -/
theorem pl_adequate_abort_unit_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl}
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Unit)
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun s =>
        LLBCSharp.wrapFnToSem.match_1 (E := LeanDev.ITree.EmptyE)
          { LLBCSharp.toSymbolicFunDecl fd with params := [], retTy := .unit }
          (fun _ => LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
            (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE))
          s
          (fun _ => .ret (.inl (.lit .unit, [])))
          (fun _ => .ret (.inr []))))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPureWithAbort ⊤ iprop(False) iprop(True)
          (f_main ()) (fun _ => iprop(False)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hret : fd.retTy = .unit := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .eff .abort) := by
  have had := pl_safe_allow_unwind_abort_unit_of_itree_wp
    False True (fun _ => False) f_main hbc hmem hsem hwp hnodup hparams hret
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hv⟩
    · exact False.elim hf
    · exact False.elim hf
    · exact hv

/-- Specialization proving `.eff .abort` termination for an `int`-returning entry point
    (works directly with `⟨_, prog_fnEnv_main, rfl⟩`). -/
theorem pl_adequate_abort_int_of_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBC.FunDecl}
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Int)
    (hbc : ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv fd_sym.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv fd_sym f_sem)
    (hmem : fd ∈ prog)
    (hsem : ∃ f_sem, fnEnv fd.name = some f_sem ∧
      f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind (fun s =>
        LLBCSharp.wrapFnToSem.match_1 (E := LeanDev.ITree.EmptyE)
          { LLBCSharp.toSymbolicFunDecl fd with params := [], retTy := .int }
          (fun _ => LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
            (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE))
          s
          (fun m => .ret (.inl (.lit (.int m), [])))
          (fun _ => .ret (.inr []))))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{_root_.Iris.IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wpPureWithAbort ⊤ iprop(False) iprop(True)
          (f_main ()) (fun _ => iprop(False)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl)
    (hret : fd.retTy = .int := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [])
      (initPLRtState prog)
      (fun v _ => v = .eff .abort) := by
  have had := pl_safe_allow_unwind_abort_int_of_itree_wp
    False True (fun _ => False) f_main hbc hmem hsem hwp hnodup hparams hret
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨_, hf, _⟩ | ⟨hf, _⟩ | ⟨_, hv⟩
    · exact False.elim hf
    · exact False.elim hf
    · exact hv

end

end LeanDev
