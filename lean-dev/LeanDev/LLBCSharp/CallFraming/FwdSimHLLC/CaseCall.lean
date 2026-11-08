/-
  The `callSymbolic` case of the HLLC-tracking call-framed forward simulation:
  framing `callSymbolic_hllc_preserves` under a call-frame substitution.
-/
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.Core

namespace LeanDev.LLBCSharp

theorem fwdSimHLLC_callSymbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k_e : HLLC.Expr}
    (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true)
    (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty)
    (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTySharp (stateValTy Ω_abs v_p) = eraseTySharp dest.ty)
    (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty)
    (ih_fuel : FwdSimHLLCFuelIH prog prog_hllc k) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω₀ (.call dest fnName args)
      [(.unit, Ω'.set (.unnamed u) v_p)] [k_e] (applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k_e) := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hdom_n : ∀ x : Var, Ω_n (.var x) = none ↔ Ω_init (.var x) = none :=
    fun x => (hargs.var_none_iff x).trans (hctx.dom x)
  have hinv_n : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω_n := fun ℓ hnf => by
    obtain ⟨S_cl, hS_not, hcl₀⟩ := (hctx.inv ℓ hnf).2.2.2
    exact (ExtBorrowInv.of_evalArgs_closed hargs (hctx.inv ℓ hnf) hS_not hcl₀).1
  have hargs_u : EvalArgs .llbcSharp S_fr.Ω args (argVals.map (Val.applySubst sub)) (Ω_f.union (Ω_n.applySubst sub)) := by
    rw [hctx.Ω_eq]; exact hargs.frame_applySubst_of_callFrame hcall hctx.dom hctx.inv
  have habs_u : Ω_f.union (Ω_abs.applySubst sub) =
      (Ω_f.union (Ω_n.applySubst sub)).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
    subst habs
    exact State.ext (fun _ => rfl) (by simp [State.pushAbsList, State.union, State.applySubst, List.map_append, List.append_assoc])
  have hdisj_abs := hcall.disjoint (show ∀ x : Var, Ω_abs (.var x) = none ↔ Ω_init (.var x) = none by subst habs; exact hdom_n)
  have hlook_sub := State.lookup_applySubst_of_eq hcall.inj hlook
  have hfresh_u : (Ω_f.union (Ω'.applySubst sub)) (.unnamed (sub.unnamed u)) = none :=
    (State.union_apply_of_left_none (hcall.freshUnnamed u)).trans
      ((State.applySubst_apply hcall.inj Ω' (.unnamed u)).trans (by rw [hfresh]; rfl))
  have hΩ_fin : (Ω_f.union (Ω'.applySubst sub)).set (.unnamed (sub.unnamed u)) (v_p.applySubst sub) =
      Ω_f.union ((Ω'.set (.unnamed u) v_p).applySubst sub) :=
    (State.union_set_right _ _ _ _).symm.trans (congrArg Ω_f.union (State.applySubst_set hcall.inj Ω' (.unnamed u) v_p).symm)
  have hexpr : (applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k_e).applySubst sub =
      applyCallSymbolicHLLC (Ω₀.applySubst sub) dest fnName args fd (As.map (RegionAbs.applySubst sub))
        (v_out.applySubst sub) (v_p.applySubst sub) (sub.unnamed u) (k_e.applySubst sub) := by
    have hp : dest.renameVars id = dest := Place.renameVars_id dest
    have hops : args.map (Operand.renameVars id) = args :=
      (List.map_congr_left fun op _ => (Operand.renameVars_id op : Operand.renameVars id op = op)).trans (List.map_id' args)
    rw [applyCallSymbolicHLLC_applySubst_of_orderPreserving hcall.inj hord, hcall.var_eq, hp, hops]
  have hk_wt : ContWellTyped prog_hllc ((Ω_f.union (Ω'.applySubst sub)).set (.unnamed (sub.unnamed u)) (v_p.applySubst sub))
      (k_e.applySubst sub) τ_out := by
    rw [hΩ_fin]; exact hK.head'.frame_applySubst hcall.inj Ω_f
  have hty_p' : ((v_p.applySubst sub).isBot = Bool.false ∨ ∀ id, h.applySubst sub ≠ .id id) →
      eraseTySharp (stateValTy (Ω_f.union (Ω_abs.applySubst sub)) (v_p.applySubst sub)) = eraseTySharp dest.ty := by
    intro hc
    have hc' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id := hc.imp (by simpa using ·)
      (fun hall id hid => hall (sub.applyIdent id) (by rw [hid]; rfl))
    simpa [stateValTy_eq, Val.applySubst_ty] using hty_p hc'
  rcases callSymbolic_hllc_preserves hbc
      (fun hS_b hS_b_wf hcall_b hord_b hΩ_b hsem_b hrel_b hev_b hK_b hsynth_b _ =>
        ih_fuel hcall_b hord_b hev_b _ _ _ ⟨hS_b, hS_b_wf, fun _ => Iff.rfl, hcall_b.extBorrow, hΩ_b, hsem_b, hrel_b⟩ hK_b hsynth_b)
      hctx.conc hctx.wf hctx.rel hctx.sem (SymProjConsistent.of_callFrame hcall hctx.dom hctx.Ω_eq hctx.sem.wf) hfd hargs_u
      (fun hΩ' hρ => envWT_of_framed_envTypesPreserved hctx.sem.env_wt hρ hctx.Ω_eq hΩ' hcall.inj htys_args hargs.isSome_and_notBot)
      (hinst.frame_applySubst_of_callFrame hcall hdom_n hinv_n) habs_u
      ((hres.applySubst_idVar hcall.inj hcall.var_eq).frame_left hdisj_abs)
      (State.lookup_union_right hdisj_abs hlook_sub) (by simpa using hoverwrite)
      (State.update_union_right hdisj_abs hlook_sub (State.update_applySubst hcall.inj hupd)) hfresh_u
      (by simpa using hsize_p) (by simpa using hsize_v) (by simpa [stateValTy_eq, Val.applySubst_ty] using hty_out) hty_p'
      (fun hb => by simpa [Val.applySubst_ty] using hty_bor (by simpa using hb)) hk_wt
      ((hsynth k_e List.mem_cons_self).applySubst hcall.inj) with
    hdiv | ⟨hpanic, m, hm⟩ | ⟨S₅_l, S₅_fr, heval_l, hΩ₅, hsem₅, hrel₅, hb₅, hteq⟩
  · exact Or.inl hdiv
  · exact Or.inr (Or.inl ⟨hpanic, m, by rw [hexpr]; exact hm⟩)
  · refine Or.inr (Or.inr ⟨.unit, S₅_l, 0, by simp, by simp, S₅_fr, by decide, rfl, heval_l, ?_, hsem₅, hrel₅, ?_, ?_⟩)
    · show S₅_fr.Ω = Ω_f.union ((Ω'.set (.unnamed u) v_p).applySubst sub)
      rw [hΩ₅, hΩ_fin]
    · intro B hB
      exact hb₅ B (by rw [hctx.Ω_eq]; exact List.mem_append_left _ hB)
    · show TypedEvalEquiv prog_hllc τ_out
        (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k_e).applySubst sub).substMany S_fr.ρ)
        ((k_e.applySubst sub).substMany S₅_fr.ρ)
      rw [hexpr]; exact hteq

end LeanDev.LLBCSharp
