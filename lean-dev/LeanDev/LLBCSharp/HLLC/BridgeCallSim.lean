import LeanDev.LLBCSharp.HLLC.BridgeAlpha
import LeanDev.LLBCSharp.HLLC.BridgeFrameRel
import LeanDev.LLBCSharp.HLLC.BridgeStmt
import LeanDev.LLBCSharp.HLLC.BridgeLoop
import LeanDev.LLBCSharp.HLLC.BridgeCall
import LeanDev.LLBCSharp.HLLC.BridgeReorg
import LeanDev.LLBCSharp.HLLC.BridgeTypedEquiv
import LeanDev.LLBCSharp.Reorg.EndAbstraction.StripLoans
import LeanDev.LLBCSharp.CallFraming.CallSymbolic

namespace LeanDev.LLBCSharp

set_option autoImplicit false

/-! ## 1. Call-Framed `SymProjConsistent` and Statement `ExactStepEquiv` Wrappers -/

private theorem place_renameVars_id : ∀ (p : Place), p.renameVars id = p
  | .var _ _ => rfl
  | .deref p => congrArg Place.deref (place_renameVars_id p)
  | .proj p f => congrArg (Place.proj · f) (place_renameVars_id p)

private theorem operand_renameVars_id : ∀ (op : Operand), op.renameVars id = op
  | .move p => congrArg Operand.move (place_renameVars_id p)
  | .copy p => congrArg Operand.copy (place_renameVars_id p)
  | .lit _ => rfl
  | .left op τ => congrArg (Operand.left · τ) (operand_renameVars_id op)
  | .right op τ => congrArg (Operand.right · τ) (operand_renameVars_id op)
  | .pair op₀ op₁ => by simp [Operand.renameVars, operand_renameVars_id op₀, operand_renameVars_id op₁]

private theorem rval_renameVars_id : ∀ (rv : Rval), rv.renameVars id = rv
  | .op op => congrArg Rval.op (operand_renameVars_id op)
  | .unop u op => congrArg (Rval.unop u) (operand_renameVars_id op)
  | .binop b op₀ op₁ => by simp [Rval.renameVars, operand_renameVars_id op₀, operand_renameVars_id op₁]
  | .mutBorrow p => congrArg Rval.mutBorrow (place_renameVars_id p)
  | .sharedBorrow p => congrArg Rval.sharedBorrow (place_renameVars_id p)
  | .reservedBorrow p => congrArg Rval.reservedBorrow (place_renameVars_id p)
  | .rawPtr p => congrArg Rval.rawPtr (place_renameVars_id p)

theorem SymProjConsistent.of_callFrame {sub : IdSubst} {Ω_init Ω_f Ω₀ : State} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_init (.var x) = none)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub))
    (hS_fr : S_fr.WF) :
    SymProjConsistent (Ω₀.applySubst sub) S_fr.Ω :=
  SymProjConsistent.of_read_sub hS_fr.wf_Ω.allUniqueAbs hS_fr.uniqueLoanShr
    (fun _ _ hr => hΩ ▸ hr.frame_left (hcall.disjoint hdom))

theorem ifSymbolic_framed_stepEquiv (prog_hllc : HLLC.Prog) {m : SymMode}
    {sub : IdSubst} {Ω_init Ω_f Ω₀ : State} {S_fr S'_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_init (.var x) = none)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub)) (hS_fr : S_fr.WF)
    {op : Operand} {v : Val} {σ : SymId} (b : Bool) {e₀ e₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hcond : EvalOpEnv m S_fr op (v.applySubst sub) S'_fr)
    (hsym : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool)
    (hlk_b : S'_fr.ρ.lookup? (symVar (sub.sym σ)) = some (.lit (.bool b)))
    (hS_post : (S'_fr.substSymEnv (sub.sym σ) (if b then .true else .false)).WF)
    (hk : ContWellTyped prog_hllc (S'_fr.substSymEnv (sub.sym σ) (if b then .true else .false)).Ω
      ((if b then e₀ else e₁).applySubst sub) τ_out) :
    ExactStepEquiv prog_hllc
      (((HLLC.Expr.ite (translateOperand Ω₀ op) e₀ e₁).applySubst sub).substMany S_fr.ρ)
      (((if b then e₀ else e₁).applySubst sub).substMany
        (S'_fr.substSymEnv (sub.sym σ) (if b then .true else .false)).ρ) := by
  have hop : (translateOperand Ω₀ op).applySubst sub = translateOperand (Ω₀.applySubst sub) op := by
    rw [← translateOperand_applySubst_of_orderPreserving hcall.inj hord Ω₀ op, hcall.var_eq, operand_renameVars_id]
  have hite : ((HLLC.Expr.ite (translateOperand Ω₀ op) e₀ e₁).applySubst sub) =
      .ite (translateOperand (Ω₀.applySubst sub) op) (e₀.applySubst sub) (e₁.applySubst sub) := by
    change HLLC.Expr.ite ((translateOperand Ω₀ op).applySubst sub) (e₀.applySubst sub) (e₁.applySubst sub) = _
    rw [hop]
  have hbr : (if b then e₀ else e₁).applySubst sub = if b then e₀.applySubst sub else e₁.applySubst sub := by
    cases b <;> rfl
  rw [hite, hbr]
  exact ifSymbolic_stepEquiv prog_hllc hS_fr (.of_callFrame hcall hdom hΩ hS_fr)
    b hcond hsym hlk_b hS_post (hbr ▸ hk)

theorem matchSymbolic_left_framed_stepEquiv (prog_hllc : HLLC.Prog)
    {sub : IdSubst} {Ω_init Ω_f Ω₀ : State} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_init (.var x) = none)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub)) (hS_fr : S_fr.WF)
    {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ : HLLC.Val}
    {e₀ e₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hread : ReadPlace S_fr.Ω .imm p (v.applySubst sub))
    (hsym : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁))
    (hlk : S_fr.ρ.lookup? (symVar (sub.sym σ)) = some (.inl hv₀))
    (hS_post : (S_fr.substSymBindEnv (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) (sub.sym σ₀) hv₀).WF)
    (hk₀ : ContWellTyped prog_hllc
      (S_fr.substSymBindEnv (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) (sub.sym σ₀) hv₀).Ω
      (e₀.applySubst sub) τ_out) :
    ExactStepEquiv prog_hllc
      (((HLLC.Expr.matchSum (translatePlace Ω₀ p) (symVar σ₀) e₀ (symVar σ₁) e₁).applySubst sub).substMany S_fr.ρ)
      ((e₀.applySubst sub).substMany
        (S_fr.substSymBindEnv (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) (sub.sym σ₀) hv₀).ρ) := by
  have hp : (translatePlace Ω₀ p).applySubst sub = translatePlace (Ω₀.applySubst sub) p := by
    rw [← translatePlace_applySubst_of_orderPreserving hcall.inj hord Ω₀ p, hcall.var_eq, place_renameVars_id]
  have hm : ((HLLC.Expr.matchSum (translatePlace Ω₀ p) (symVar σ₀) e₀ (symVar σ₁) e₁).applySubst sub) =
      .matchSum (translatePlace (Ω₀.applySubst sub) p) (symVar (sub.sym σ₀)) (e₀.applySubst sub)
        (symVar (sub.sym σ₁)) (e₁.applySubst sub) := by
    change HLLC.Expr.matchSum ((translatePlace Ω₀ p).applySubst sub) (sub.applyHLLCVar (symVar σ₀))
      (e₀.applySubst sub) (sub.applyHLLCVar (symVar σ₁)) (e₁.applySubst sub) = _
    rw [hp, IdSubst.applyHLLCVar_symVar, IdSubst.applyHLLCVar_symVar]
  rw [hm]
  exact matchSymbolic_left_stepEquiv prog_hllc hS_fr (.of_callFrame hcall hdom hΩ hS_fr)
    hread hsym hlk hS_post hk₀

theorem matchSymbolic_right_framed_stepEquiv (prog_hllc : HLLC.Prog)
    {sub : IdSubst} {Ω_init Ω_f Ω₀ : State} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_init (.var x) = none)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub)) (hS_fr : S_fr.WF)
    {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₁ : HLLC.Val}
    {e₀ e₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hread : ReadPlace S_fr.Ω .imm p (v.applySubst sub))
    (hsym : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁))
    (hlk : S_fr.ρ.lookup? (symVar (sub.sym σ)) = some (.inr hv₁))
    (hS_post : (S_fr.substSymBindEnv (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) (sub.sym σ₁) hv₁).WF)
    (hk₁ : ContWellTyped prog_hllc
      (S_fr.substSymBindEnv (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) (sub.sym σ₁) hv₁).Ω
      (e₁.applySubst sub) τ_out) :
    ExactStepEquiv prog_hllc
      (((HLLC.Expr.matchSum (translatePlace Ω₀ p) (symVar σ₀) e₀ (symVar σ₁) e₁).applySubst sub).substMany S_fr.ρ)
      ((e₁.applySubst sub).substMany
        (S_fr.substSymBindEnv (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) (sub.sym σ₁) hv₁).ρ) := by
  have hp : (translatePlace Ω₀ p).applySubst sub = translatePlace (Ω₀.applySubst sub) p := by
    rw [← translatePlace_applySubst_of_orderPreserving hcall.inj hord Ω₀ p, hcall.var_eq, place_renameVars_id]
  have hm : ((HLLC.Expr.matchSum (translatePlace Ω₀ p) (symVar σ₀) e₀ (symVar σ₁) e₁).applySubst sub) =
      .matchSum (translatePlace (Ω₀.applySubst sub) p) (symVar (sub.sym σ₀)) (e₀.applySubst sub)
        (symVar (sub.sym σ₁)) (e₁.applySubst sub) := by
    change HLLC.Expr.matchSum ((translatePlace Ω₀ p).applySubst sub) (sub.applyHLLCVar (symVar σ₀))
      (e₀.applySubst sub) (sub.applyHLLCVar (symVar σ₁)) (e₁.applySubst sub) = _
    rw [hp, IdSubst.applyHLLCVar_symVar, IdSubst.applyHLLCVar_symVar]
  rw [hm]
  exact matchSymbolic_right_stepEquiv prog_hllc hS_fr (.of_callFrame hcall hdom hΩ hS_fr)
    hread hsym hlk hS_post hk₁

theorem applyAssignHLLC_framed_stepEquiv (prog_hllc : HLLC.Prog) {m : SymMode}
    {sub : IdSubst} {Ω_init Ω_f Ω₀ Ω''_u : State} {S_fr S'_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hdom : ∀ x : Var, Ω₀ (.var x) = none ↔ Ω_init (.var x) = none)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub)) (hS_fr : S_fr.SemWF prog_hllc)
    {p : Place} {rv : Rval} {h_u : Hole} {v v_p : Val} {u : Unnamed} {ρ'_out : HLLCEnv}
    {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hrv : EvalRvalEnv m S_fr rv (v.applySubst sub) S'_fr)
    (hres : ResolvePlace S'_fr.Ω .mut p h_u) (hlook : S'_fr.Ω.lookup h_u = some (v_p.applySubst sub))
    (hoverwrite : (v_p.applySubst sub).canOverwriteInAssign = Bool.true)
    (hupd : S'_fr.Ω.update h_u (v.applySubst sub) = some Ω''_u)
    (hfresh : Ω''_u (.unnamed (sub.unnamed u)) = none)
    (hwrite : ApplyAssignWriteEnv S'_fr.Ω Ω''_u p h_u (v_p.applySubst sub) (sub.unnamed u) S'_fr.ρ ρ'_out)
    (hS_fin : (S'_fr.stepTo (Ω''_u.set (.unnamed (sub.unnamed u)) (v_p.applySubst sub)) ρ'_out).WF)
    (hk : ContWellTyped prog_hllc (Ω''_u.set (.unnamed (sub.unnamed u)) (v_p.applySubst sub))
      (k.applySubst sub) τ_out) :
    ExactStepEquiv prog_hllc
      (((applyAssignHLLC Ω₀ p rv v v_p u k).applySubst sub).substMany S_fr.ρ)
      ((k.applySubst sub).substMany ρ'_out) := by
  rw [applyAssignHLLC_applySubst_of_orderPreserving hcall.inj hord Ω₀ p rv v v_p u k,
    hcall.var_eq, place_renameVars_id, rval_renameVars_id]
  exact applyAssignHLLC_stepEquiv prog_hllc hS_fr (.of_callFrame hcall hdom hΩ hS_fr.wf)
    hrv hres hlook hoverwrite hupd hfresh hwrite hS_fin hk

/-! ## 2. `FunDecl.shiftVars` & `AlphaVal` Bridge for Callee Body Evaluation -/

theorem hllcValHasNoLam_of_valHasType_hasNoFn {prog : HLLC.Prog} {v : HLLC.Val} {τ : HLLC.Ty}
    (hv : HLLC.ValHasType prog v τ) (hnf : hllcTyHasNoFn τ = Bool.true) :
    hllcValHasNoLam v = Bool.true := by
  induction τ generalizing v with
  | bool | int | unit => cases hv; rfl
  | pair _ _ ih₀ ih₁ =>
    cases hv with | pair h₀ h₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    simp [hllcValHasNoLam, ih₀ h₀ hnf.1, ih₁ h₁ hnf.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    cases hv with
    | inl h₀ => dsimp [hllcValHasNoLam]; exact ih₀ h₀ hnf.1
    | inr h₁ => dsimp [hllcValHasNoLam]; exact ih₁ h₁ hnf.2
  | fn _ _ => simp [hllcTyHasNoFn] at hnf

theorem AlphaVal.eq_of_hasNoLam :
    ∀ {v₀ v₁ : HLLC.Val}, AlphaVal v₀ v₁ → hllcValHasNoLam v₀ = Bool.true → v₀ = v₁
  | _, _, .lit _, _ => rfl
  | _, _, .pair ha hb, h => by
    simp only [hllcValHasNoLam, Bool.and_eq_true] at h
    rw [ha.eq_of_hasNoLam h.1, hb.eq_of_hasNoLam h.2]
  | _, _, .inl ha, h => congrArg HLLC.Val.inl (ha.eq_of_hasNoLam h)
  | _, _, .inr ha, h => congrArg HLLC.Val.inr (ha.eq_of_hasNoLam h)
  | _, _, .lam _, h => by cases h

theorem substMany_shiftVars_initSymWrapHLLC_eq {prog : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {k_sh : Nat} {sub : IdSubst}
    {absIds₀ : List AbsId} {paramVals₀ : List Val} {As₀ : List RegionAbs} {e_body : HLLC.Expr}
    {hvs : List HLLC.Val}
    (hinj : sub.Injective) (hvar : sub.var = id)
    (hparams_fd : fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hbody_sh : (fd_hllc.shiftVars k_sh).body =
      initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body)
    (hparams_sh : (fd_hllc.shiftVars k_sh).params =
      (fd.shiftVars k_sh).params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs (fd_hllc.params.map Prod.snd)) :
    (((initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body).applySubst sub).substMany
      (((fd.shiftVars k_sh).params.map (fun p => progVar p.1)).zip hvs)) =
    (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)).applySubst
      (sub.comp (IdSubst.ofShiftVar k_sh)) := by
  have hvs_nl : ∀ v ∈ hvs, hllcValHasNoLam v = Bool.true := by
    have hnf_tys : ∀ τ ∈ fd_hllc.params.map Prod.snd, hllcTyHasNoFn τ = Bool.true := by
      rw [hparams_fd, List.map_map]
      intro τ hτ; obtain ⟨⟨_, t⟩, _, rfl⟩ := List.mem_map.mp hτ
      exact eraseTySharp_hasNoFn t
    have haux : ∀ {vs tys}, List.Forall₂ (HLLC.ValHasType prog) vs tys →
        (∀ τ ∈ tys, hllcTyHasNoFn τ = Bool.true) → ∀ v ∈ vs, hllcValHasNoLam v = Bool.true := by
      intro vs tys hrel hnf
      induction hrel with
      | nil => nofun
      | cons hv _ ih =>
        intro v hm; rcases List.mem_cons.mp hm with rfl | htl
        · exact hllcValHasNoLam_of_valHasType_hasNoFn hv (hnf _ List.mem_cons_self)
        · exact ih (fun τ hτ => hnf τ (.tail _ hτ)) v htl
    exact haux hvs_wt hnf_tys
  have hp_sub : ((fd_hllc.shiftVars k_sh).applySubst sub).params.map Prod.fst =
      (fd.shiftVars k_sh).params.map (fun p => progVar p.1) := by
    rw [HLLC.FunDecl.applySubst_params, hparams_sh, List.map_map, List.map_map]
    refine List.map_congr_left fun ⟨x, _⟩ _ => ?_
    dsimp only [Function.comp_apply]
    rw [IdSubst.applyHLLCVar_progVar, hvar]; rfl
  have h1 := HLLC.FunDecl.applySubst_body_substMany_of_fixed hinj (fd_hllc.shiftVars k_sh) hvs
    (fun v hv => HLLC.Val.applySubst_eq_self_of_hasNoLam sub (hvs_nl v hv))
  have h2 := HLLC.FunDecl.applySubst_body_substMany_of_fixed (IdSubst.Injective.ofShiftVar k_sh) fd_hllc hvs
    (fun v hv => HLLC.Val.applySubst_eq_self_of_hasNoLam _ (hvs_nl v hv))
  rw [HLLC.FunDecl.applySubst_body, hp_sub] at h1
  rw [← hbody_sh, h1, show fd_hllc.shiftVars k_sh = fd_hllc.applySubst (IdSubst.ofShiftVar k_sh) from rfl,
    h2, ← HLLC.Expr.applySubst_comp]

private theorem listForall₂_to_hllc {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β} :
    List.Forall₂ R xs ys → HLLC.List.Forall₂ R xs ys
  | .nil => .nil
  | .cons h hs => .cons h (listForall₂_to_hllc hs)

theorem stepEval_shiftVars_initSymWrapHLLC_fwd {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    {k_sh n : Nat} {sub : IdSubst} {absIds₀ : List AbsId} {paramVals₀ : List Val}
    {As₀ : List RegionAbs} {e_body : HLLC.Expr} {hvs : List HLLC.Val} {res₀ : HLLC.Result}
    (hfd_wt : HLLC.FunWellTyped prog fd_hllc)
    (hinj : sub.Injective) (hvar : sub.var = id)
    (hparams_fd : fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hbody_sh : (fd_hllc.shiftVars k_sh).body =
      initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body)
    (hparams_sh : (fd_hllc.shiftVars k_sh).params =
      (fd.shiftVars k_sh).params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs (fd_hllc.params.map Prod.snd))
    (heval : HLLC.StepEval prog n (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) res₀) :
    ∃ res₁, HLLC.StepEval prog n
      (((initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body).applySubst sub).substMany
        (((fd.shiftVars k_sh).params.map (fun p => progVar p.1)).zip hvs)) res₁ ∧
      AlphaRes res₀ res₁ := by
  rw [substMany_shiftVars_initSymWrapHLLC_eq hinj hvar hparams_fd hbody_sh hparams_sh hvs_wt]
  have hty : HLLC.HasType prog [] (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) fd_hllc.retTy :=
    HLLC.HasType.substMany ((List.append_nil fd_hllc.params).symm ▸ hfd_wt) (listForall₂_to_hllc hvs_wt)
  exact AlphaExpr.stepEval_of_closed_hasType_applySubst_fwd hprog
    (hinj.comp (IdSubst.Injective.ofShiftVar k_sh)) hty heval

theorem stepEval_shiftVars_initSymWrapHLLC_bwd {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    {k_sh n : Nat} {sub : IdSubst} {absIds₀ : List AbsId} {paramVals₀ : List Val}
    {As₀ : List RegionAbs} {e_body : HLLC.Expr} {hvs : List HLLC.Val} {res₁ : HLLC.Result}
    (hfd_wt : HLLC.FunWellTyped prog fd_hllc)
    (hinj : sub.Injective) (hvar : sub.var = id)
    (hparams_fd : fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hbody_sh : (fd_hllc.shiftVars k_sh).body =
      initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body)
    (hparams_sh : (fd_hllc.shiftVars k_sh).params =
      (fd.shiftVars k_sh).params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs (fd_hllc.params.map Prod.snd))
    (heval : HLLC.StepEval prog n
      (((initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body).applySubst sub).substMany
        (((fd.shiftVars k_sh).params.map (fun p => progVar p.1)).zip hvs)) res₁) :
    ∃ res₀, HLLC.StepEval prog n (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) res₀ ∧
      AlphaRes res₀ res₁ := by
  rw [substMany_shiftVars_initSymWrapHLLC_eq hinj hvar hparams_fd hbody_sh hparams_sh hvs_wt] at heval
  have hty : HLLC.HasType prog [] (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) fd_hllc.retTy :=
    HLLC.HasType.substMany ((List.append_nil fd_hllc.params).symm ▸ hfd_wt) (listForall₂_to_hllc hvs_wt)
  exact AlphaExpr.stepEval_of_closed_hasType_applySubst_bwd hprog
    (hinj.comp (IdSubst.Injective.ofShiftVar k_sh)) hty heval

/-! ## 3. Identity-Closure Tracking Across `AbsDelta.absorb` & Post-Call Region Merging -/

private theorem map_lookupLoanVal_zip_self :
    ∀ (ps : List (Loan × HLLC.Ty)) (vs : List HLLC.Val),
      (ps.map Prod.fst).Nodup → vs.length = ps.length →
      ps.map (lookupLoanVal (ps.zip vs)) = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | p :: ps', v :: vs', hnd, hlen => by
    obtain ⟨hp_not, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.zip_cons_cons, List.map_cons, lookupLoanVal_cons_eq]
    exact congrArg (v :: ·) ((List.map_congr_left (fun q hq => by
      rw [lookupLoanVal_cons_ne (fun (e : p = q) => hp_not (congrArg Prod.fst e ▸ List.mem_map_of_mem hq))])).trans
      (map_lookupLoanVal_zip_self ps' vs' hnd' (Nat.succ.inj hlen)))

private theorem evalPureHLLC_substMany_letTuple_val {xs : List Var} {lvs : List HLLC.Val}
    {e_tup body : HLLC.Expr} {ρ : HLLCEnv} {tmpBase : Nat} {out : HLLC.Val}
    (hnolam : hllcValHasNoLam out = Bool.true)
    (hlen : xs.length = lvs.length)
    (hxs : ∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j)
    (hbody_tmp : ∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false)
    (htup : EvalPureHLLC (e_tup.substMany ρ) (some (mkTupleVal lvs)))
    (hbody : EvalPureHLLC (body.substMany (ρ.setList (xs.zip lvs))) (some out)) :
    EvalPureHLLC ((letTuple xs e_tup body tmpBase).substMany ρ) (some out) := by
  cases htup with | val hs_tup =>
  exact ((EvalEquiv.substMany_letTuple (prog := []) xs lvs hs_tup hlen hxs hbody_tmp).evalPureHLLC_some_iff_of_hasNoLam hnolam).mpr hbody

private theorem substMany_mkTupleExpr_lookupLoanVarExpr {ρ : HLLCEnv} (hno : ρ.NoTmpVars)
    (ps : List (Loan × HLLC.Ty)) (tbl : List ((Loan × HLLC.Ty) × Var))
    (htmp : ∀ q x, (q, x) ∈ tbl → ∃ j, x = tmpVar j) :
    (mkTupleExpr (ps.map (lookupLoanVarExpr tbl))).substMany ρ =
      mkTupleExpr (ps.map (lookupLoanVarExpr tbl)) := by
  rw [substMany_mkTupleExpr, List.map_map]
  exact congrArg mkTupleExpr (List.map_congr_left (fun p _ =>
    substMany_lookupLoanVarExpr_of_noTmpVars hno htmp p))

private theorem absPerm_idClosure_hllc {A : RegionAbs} {vals' : List Val} {ρ : HLLCEnv} {f_A : HLLC.Val}
    (hno : ρ.NoTmpVars) (hlook : ρ.lookup? (backVar A.absId) = some f_A)
    (hi : IsIdentityClosureFor A f_A)
    (hlmt : ({ A with vals := vals' } : RegionAbs).loansMutTyped = A.loansMutTyped)
    (hbmt : ({ A with vals := vals' } : RegionAbs).borrowsMutTyped = A.borrowsMutTyped)
    (hnd_l : (A.loansMutTyped.map Prod.fst).Nodup)
    (hnd_b : (A.borrowsMutTyped.map Prod.fst).Nodup) :
    ∃ f', (applyAbsPermHLLC A vals' ρ).lookup? (backVar A.absId) = some f' ∧
      IsIdentityClosureFor { A with vals := vals' } f' := by
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A.borrowsMutTyped.zip outVars
  let argsForA := A.loansMutTyped.map (lookupLoanVarExpr inTable')
  let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
  let tmpScratch := 1 + m' + n + 1
  let body := letTuple inVars' (.var (tmpVar 0))
    (letTuple outVars (.app (.var (backVar A.absId)) (mkTupleExpr argsForA))
      (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
  refine ⟨.lam (tmpVar 0) (body.substMany ρ),
    by dsimp only [applyAbsPermHLLC]; rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
  have hin_tmp : ∀ x ∈ inVars', ∃ j, x = tmpVar j := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + i, rfl⟩
  have hout_tmp : ∀ x ∈ outVars, ∃ j, x = tmpVar j := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m' + i, rfl⟩
  have hin_ne : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → ∀ q x, (q, x) ∈ inTable' → x ≠ tmpVar idx := fun idx hidx _ x hxz hE => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega
  have hout_ne : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → ∀ q x, (q, x) ∈ outTable → x ≠ tmpVar idx := fun idx hidx _ x hxz hE => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega
  have hsub : body.substMany ρ = letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars (.app (.val f_A) (mkTupleExpr argsForA))
        (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch := by
    dsimp only [body, argsForA, outExprs']
    rw [substMany_letTuple_of_noTmpVars hno inVars' _ _ tmpScratch hin_tmp, Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars _ _ _ hout_tmp, Expr.substMany_app, Expr.substMany_var, hlook,
        substMany_mkTupleExpr_lookupLoanVarExpr hno _ inTable' (fun _ x hxz => hin_tmp x (List.of_mem_zip hxz).2),
        substMany_mkTupleExpr_lookupLoanVarExpr hno _ outTable (fun _ x hxz => hout_tmp x (List.of_mem_zip hxz).2)]
  rw [hsub]
  have heq_tys : A'.borrowMutTys = A'.loanMutTys := by
    simp only [A', RegionAbs.borrowMutTys, RegionAbs.loanMutTys, hbmt, hlmt]; exact hi.1
  refine IsIdentityClosureFor.of_letTuple_lam heq_tys (tmpVar 0) inVars' _ tmpScratch
    (by simp [inVars', m', RegionAbs.loanMutTys])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (hasVar_letTuple_false _ _ _ _ (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hin_ne 0 (.inl rfl)) p))
      (hasVar_mkTupleExpr_false (fun e he => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hout_ne 0 (.inl rfl)) p)))
    (fun j hj => hasVar_letTuple_false _ _ _ _ (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hin_ne j (.inr hj)) p))
      (hasVar_mkTupleExpr_false (fun e he => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hout_ne j (.inr hj)) p)))
    (fun lvs hlvs => ?_)
  have hlvs_len : lvs.length = A.loansMutTyped.length := by
    have := hlvs.length_eq; simpa [A', RegionAbs.loanMutTys, hlmt] using this
  have hnolam := valHasType_hasNoLam_of_hasNoFn (valHasType_mkTupleVal hlvs) (heq_tys ▸ borrowMutTys_hasNoFn A')
  have hvt_in := VarValTableAgree.of_setList_zip (loans := A'.loansMutTyped) (xs := inVars') (vs := lvs) []
    (nodup_map_tmpVar_range 1 m') (by simp [inVars', m']) (by simp [A', hlmt, hlvs_len])
  have hs_arg := mkTupleExpr_stepEval_map A.loansMutTyped (lookupLoanVarExpr inTable')
    (lookupLoanVal (A'.loansMutTyped.zip lvs)) (fun p _ => hvt_in.stepEval p)
  rw [show A'.loansMutTyped = A.loansMutTyped from hlmt, map_lookupLoanVal_zip_self _ _ hnd_l hlvs_len] at hs_arg
  have hlvs_A : List.Forall₂ (HLLC.ValHasType []) lvs A.loanMutTys := by simpa [A', RegionAbs.loanMutTys, hlmt] using hlvs
  obtain ⟨m_app, hs_app⟩ : ∃ m_app, HLLC.StepEval [] m_app
      ((HLLC.Expr.app (.val f_A) (mkTupleExpr argsForA)).substMany (HLLCEnv.setList [] (inVars'.zip lvs)))
      (.val (mkTupleVal lvs)) := by
    obtain ⟨x_A, b_A, hlam_A⟩ := hi.2.1
    cases hi.2.2 _ (valHasType_mkTupleVal hlvs_A) with | val hs_f =>
    rw [hlam_A] at hs_f ⊢
    have ⟨m_b, hs_b⟩ : ∃ m_b, HLLC.StepEval [] m_b (b_A.subst x_A (mkTupleVal lvs)) (.val (mkTupleVal lvs)) := by
      cases hs_f with
      | appVal hs_fn hs_v hs_b => cases hs_fn; cases hs_v; exact ⟨_, hs_b⟩
      | appAbortFn _ h => cases h
      | appAbortArg _ _ h => cases h
    rw [Expr.substMany_app, Expr.substMany_val]
    exact ⟨(m_b + 1) + 1, .appVal (.val (m_b + 1) _)
      (hs_arg.mono_fuel (by omega) nofun) (hs_b.mono_fuel (by omega) nofun)⟩
  have hn_len : outVars.length = lvs.length := by
    have := congrArg List.length hi.1
    simp only [RegionAbs.borrowMutTys, RegionAbs.loanMutTys, List.length_map] at this
    simp [outVars, n, this, hlvs_len]
  refine evalPureHLLC_substMany_letTuple_val hnolam hn_len
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (fun j hj => hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hout_ne j (.inr (by omega))) p))
    (.val hs_app) ?_
  have hvt_out := VarValTableAgree.of_setList_zip (loans := A.borrowsMutTyped) (xs := outVars) (vs := lvs) (HLLCEnv.setList [] (inVars'.zip lvs))
    (nodup_map_tmpVar_range (1 + m') n) (by simp [outVars, n]) (by simpa [outVars, n] using hn_len.symm)
  have hs_out := mkTupleExpr_stepEval_map A'.borrowsMutTyped (lookupLoanVarExpr outTable)
    (lookupLoanVal (A.borrowsMutTyped.zip lvs)) (fun p _ => hvt_out.stepEval p)
  have hout_val : A'.borrowsMutTyped.map (lookupLoanVal (A.borrowsMutTyped.zip lvs)) = lvs := by
    rw [show A'.borrowsMutTyped = A.borrowsMutTyped from hbmt]
    exact map_lookupLoanVal_zip_self _ _ hnd_b (by simpa [outVars, n] using hn_len.symm)
  rw [hout_val] at hs_out
  exact .val hs_out

private theorem lookupLoanVal_append_of_forall_ne :
    ∀ (wt₀ wt₁ : List ((Loan × HLLC.Ty) × HLLC.Val)) {p : Loan × HLLC.Ty},
      (∀ q ∈ wt₀.map Prod.fst, q ≠ p) → lookupLoanVal (wt₀ ++ wt₁) p = lookupLoanVal wt₁ p
  | [], _, _, _ => rfl
  | (q, _) :: wt₀', wt₁, _, hne => by
    rw [List.cons_append, lookupLoanVal_cons_ne (hne q List.mem_cons_self)]
    exact lookupLoanVal_append_of_forall_ne wt₀' wt₁ (fun q' hq' => hne q' (.tail _ hq'))

private theorem map_lookupLoanVal_zip_append_left (ps₀ : List (Loan × HLLC.Ty)) (vs₀ : List HLLC.Val)
    (wt₁ : List ((Loan × HLLC.Ty) × HLLC.Val))
    (hnd : (ps₀.map Prod.fst).Nodup) (hlen : vs₀.length = ps₀.length) :
    ps₀.map (lookupLoanVal ((ps₀.zip vs₀) ++ wt₁)) = vs₀ := by
  have hfst : (ps₀.zip vs₀).map Prod.fst = ps₀ := List.map_fst_zip (Nat.le_of_eq hlen.symm)
  exact (List.map_congr_left (fun p hp => lookupLoanVal_append_of_mem (hfst.symm ▸ hp))).trans
    (map_lookupLoanVal_zip_self ps₀ vs₀ hnd hlen)

private theorem letTuple_eq_letIn :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      ∃ y rest, letTuple xs e_tup body tmpBase = .letIn y e_tup rest
  | [], _, body, tmpBase => ⟨tmpVar tmpBase, body, rfl⟩
  | [x], _, body, _ => ⟨x, body, rfl⟩
  | _ :: _ :: _, _, _, tmpBase => ⟨tmpVar tmpBase, _, rfl⟩

private theorem stepEval_letTuple_panic {prog : HLLC.Prog} {m₀ : Nat} {xs : List Var}
    {e_tup body : HLLC.Expr} {ρ : HLLCEnv} {tmpBase : Nat}
    (hp : HLLC.StepEval prog m₀ (e_tup.substMany ρ) .panic) :
    HLLC.StepEval prog (m₀ + 1) ((letTuple xs e_tup body tmpBase).substMany ρ) .panic := by
  obtain ⟨y, rest, heq⟩ := letTuple_eq_letIn xs e_tup body tmpBase
  rw [heq, Expr.substMany_letIn]
  exact .letAbort (hp.mono_fuel (Nat.le_add_right m₀ 1) nofun) trivial

private theorem stepEval_letTuple_head_nondiv {prog : HLLC.Prog} {m : Nat} {xs : List Var}
    {e_tup body : HLLC.Expr} {ρ : HLLCEnv} {tmpBase : Nat} {res : HLLC.Result}
    (hne : res ≠ .div) (hev : HLLC.StepEval prog m ((letTuple xs e_tup body tmpBase).substMany ρ) res) :
    ∃ m₁ res₁, res₁ ≠ .div ∧ HLLC.StepEval prog m₁ (e_tup.substMany ρ) res₁ := by
  obtain ⟨y, rest, heq⟩ := letTuple_eq_letIn xs e_tup body tmpBase
  rw [heq, Expr.substMany_letIn] at hev
  cases hev with
  | zero => exact False.elim (hne rfl)
  | letVal he₁ _ => exact ⟨_, .val _, nofun, he₁⟩
  | letAbort he₁ _ => exact ⟨_, _, hne, he₁⟩

private theorem StepEquiv.app_lam_val (prog : HLLC.Prog) (x : Var) (b : HLLC.Expr) (va : HLLC.Val) :
    StepEquiv prog (.app (.val (.lam x b)) (.val va)) (b.substMany (HLLCEnv.set [] x va)) := by
  have hsub : b.subst x va = b.substMany (HLLCEnv.set [] x va) := by
    rw [← Expr.subst_substMany_erase, show HLLCEnv.erase [] x = [] from rfl, Expr.substMany_nil]
  rw [← hsub]
  refine ⟨fun m res hne hev => ?_, fun m _ _ hev => ⟨m + 1, .appVal (.val m _) (.val m _) hev⟩⟩
  cases hev with
  | zero => exact False.elim (hne rfl)
  | appVal hfn harg hb => cases hfn; cases harg; exact ⟨_, hb⟩
  | appAbortFn hfn hab => cases hfn; cases hab
  | appAbortArg _ harg hab => cases harg; cases hab

private theorem StepEquiv.app_val_of_stepEval_arg {prog : HLLC.Prog} {m₀ : Nat}
    (f : HLLC.Val) {e_arg : HLLC.Expr} {va : HLLC.Val}
    (he_arg : HLLC.StepEval prog m₀ e_arg (.val va)) :
    StepEquiv prog (.app (.val f) e_arg) (.app (.val f) (.val va)) := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | appVal hfn harg hb =>
      cases hfn; cases stepEval_det_nondiv harg he_arg nofun nofun
      exact ⟨_ + 1, .appVal (.val _ _) (.val _ _) hb⟩
    | appAbortFn hfn hab => cases hfn; cases hab
    | appAbortArg _ harg hab => cases stepEval_det_nondiv harg he_arg hne nofun; cases hab
  · obtain ⟨m₁, x', body', rfl, hb⟩ : ∃ m₁ x' body', f = .lam x' body' ∧
        HLLC.StepEval prog m₁ (body'.subst x' va) res := by
      cases hev with
      | zero => exact False.elim (hne rfl)
      | appVal hfn harg hb => cases hfn; cases harg; exact ⟨_, _, _, rfl, hb⟩
      | appAbortFn hfn hab => cases hfn; cases hab
      | appAbortArg _ harg hab => cases harg; cases hab
    exact ⟨max m₀ m₁ + 1, .appVal (.val _ _)
      (he_arg.mono_fuel (by omega) nofun) (hb.mono_fuel (by omega) hne)⟩

private def mergeAbsInnerExpr (A₀ A₁ A : RegionAbs) (f₀ f₁ : HLLC.Val) : HLLC.Expr :=
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let inTable := A.loansMutTyped.zip inVars
  let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
  let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  letTuple outVars₁ (.app (.val f₁) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr inTable))))
    (letTuple outVars₀ (.app (.val f₀) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable)))))
      (mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))))
      (tmpScratch + inVars.length + outVars₁.length))
    (tmpScratch + inVars.length)

private theorem applyMergeAbsHLLC_lookup_self {A₀ A₁ A : RegionAbs} {ρ : HLLCEnv} {f₀ f₁ : HLLC.Val}
    (hno : ρ.NoTmpVars) (hlk₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlk₁ : ρ.lookup? (backVar A₁.absId) = some f₁) :
    let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
    let inVars := (List.range m).map (fun i => tmpVar (1 + i))
    let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
    (applyMergeAbsHLLC A₀ A₁ A ρ).lookup? (backVar A.absId) =
      some (.lam (tmpVar 0) (letTuple inVars (.var (tmpVar 0)) (mergeAbsInnerExpr A₀ A₁ A f₀ f₁) tmpScratch)) ∧
    ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → (mergeAbsInnerExpr A₀ A₁ A f₀ f₁).hasVar (tmpVar idx) = Bool.false := by
  intro m m₁ n₀ n₁ inVars tmpScratch
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  have hin_t : ∀ x ∈ inVars, ∃ j, x = tmpVar j := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + i, rfl⟩
  have ho₁_t : ∀ x ∈ outVars₁, ∃ j, x = tmpVar j := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + i, rfl⟩
  have ho₀_t : ∀ x ∈ outVars₀, ∃ j, x = tmpVar j := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + n₁ + i, rfl⟩
  have htbl_t : ∀ {ps : List (Loan × HLLC.Ty)} {xs : List Var},
      (∀ x ∈ xs, ∃ j, x = tmpVar j) → ∀ q x, (q, x) ∈ List.zip ps xs → ∃ j, x = tmpVar j :=
    fun ht _ x hxz => ht x (List.of_mem_zip hxz).2
  have hne_in : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → ∀ q x, (q, x) ∈ A.loansMutTyped.zip inVars → x ≠ tmpVar idx := fun idx hi _ x hxz hE => by
    obtain ⟨i, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega
  have hne_o₁ : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → ∀ q x, (q, x) ∈ A₁.borrowsMutTyped.zip outVars₁ → x ≠ tmpVar idx := fun idx hi _ x hxz hE => by
    obtain ⟨i, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega
  have hne_o₀ : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → ∀ q x, (q, x) ∈ A₀.borrowsMutTyped.zip outVars₀ → x ≠ tmpVar idx := fun idx hi _ x hxz hE => by
    obtain ⟨i, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega
  refine ⟨?_, fun idx hidx => ?_⟩
  · unfold applyMergeAbsHLLC mergeAbsInnerExpr
    rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte, Option.some.injEq]
    congr 1
    rw [substMany_letTuple_of_noTmpVars hno inVars _ _ tmpScratch hin_t, Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars₁ _ _ _ ho₁_t, Expr.substMany_app, Expr.substMany_var, hlk₁,
        substMany_mkTupleExpr_lookupLoanVarExpr hno _ _ (htbl_t hin_t),
        substMany_letTuple_of_noTmpVars hno outVars₀ _ _ _ ho₀_t, Expr.substMany_app, Expr.substMany_var, hlk₀,
        substMany_mkTupleExpr_lookupLoanVarExpr hno _ _ (fun q x hm => (List.mem_append.mp hm).elim (htbl_t ho₁_t q x) (htbl_t hin_t q x)),
        substMany_mkTupleExpr_lookupLoanVarExpr hno _ _ (fun q x hm => (List.mem_append.mp hm).elim (htbl_t ho₀_t q x) (htbl_t ho₁_t q x))]
  · unfold mergeAbsInnerExpr
    refine hasVar_letTuple_false _ _ _ _
      (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hne_in idx hidx) p))
      (hasVar_letTuple_false _ _ _ _
        (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact hasVar_lookupLoanVarExpr_false (fun q x hm => (List.mem_append.mp hm).elim (hne_o₁ idx hidx q x) (hne_in idx hidx q x)) p))
        (hasVar_mkTupleExpr_false (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact hasVar_lookupLoanVarExpr_false (fun q x hm => (List.mem_append.mp hm).elim (hne_o₀ idx hidx q x) (hne_o₁ idx hidx q x)) p)))

private theorem forall₂_map_lookupLoanVal_hasType {ps : List (Loan × HLLC.Ty)} {vs : List HLLC.Val}
    (hvt : List.Forall₂ (HLLC.ValHasType []) vs (ps.map Prod.snd)) :
    ∀ qs : List (Loan × HLLC.Ty),
      List.Forall₂ (HLLC.ValHasType []) (qs.map (lookupLoanVal (ps.zip vs))) (qs.map Prod.snd)
  | [] => .nil
  | q :: qs => .cons (lookupLoanVal_hasType hvt q) (forall₂_map_lookupLoanVal_hasType hvt qs)

private theorem applyMergeAbsHLLC_core (prog : HLLC.Prog) {A₀ A₁ A : RegionAbs} {ρ : HLLCEnv} {f₀ f₁ : HLLC.Val}
    (hno : ρ.NoTmpVars) (hlk₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlk₁ : ρ.lookup? (backVar A₁.absId) = some f₁) (hi₀ : IsIdentityClosureFor A₀ f₀) :
    ∃ f_m, (applyMergeAbsHLLC A₀ A₁ A ρ).lookup? (backVar A.absId) = some f_m ∧
      (∃ b_m, f_m = .lam (tmpVar 0) b_m) ∧
      ∀ (lvs : List HLLC.Val), List.Forall₂ (HLLC.ValHasType []) lvs A.loanMutTys →
        let arg₁ := A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip lvs))
        (∀ m₁, HLLC.StepEval prog m₁ (.app (.val f₁) (.val (mkTupleVal arg₁))) .panic →
          ∃ m', HLLC.StepEval prog m' (.app (.val f_m) (.val (mkTupleVal lvs))) .panic) ∧
        (∀ m₁ ws₁, List.Forall₂ (HLLC.ValHasType []) ws₁ A₁.borrowMutTys →
          HLLC.StepEval prog m₁ (.app (.val f₁) (.val (mkTupleVal arg₁))) (.val (mkTupleVal ws₁)) →
          ∃ m', HLLC.StepEval prog m' (.app (.val f_m) (.val (mkTupleVal lvs)))
            (.val (mkTupleVal (let arg₀ := A₀.loansMutTyped.map (lookupLoanVal ((A₁.borrowsMutTyped.zip ws₁) ++ (A.loansMutTyped.zip lvs)))
              A.borrowsMutTyped.map (lookupLoanVal ((A₀.borrowsMutTyped.zip arg₀) ++ (A₁.borrowsMutTyped.zip ws₁))))))) ∧
        (∀ m_m res, res ≠ .div → HLLC.StepEval prog m_m (.app (.val f_m) (.val (mkTupleVal lvs))) res →
          ∃ m₁ res₁, res₁ ≠ .div ∧ HLLC.StepEval prog m₁ (.app (.val f₁) (.val (mkTupleVal arg₁))) res₁) := by
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut; let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  obtain ⟨hlk_m, hnv_inner⟩ := applyMergeAbsHLLC_lookup_self hno hlk₀ hlk₁
  refine ⟨_, hlk_m, ⟨_, rfl⟩, fun lvs hlvs => ?_⟩
  intro arg₁
  have hlvs_len : lvs.length = A.loansMutTyped.length := by simpa [RegionAbs.loanMutTys] using hlvs.length_eq
  let ρ_in := HLLCEnv.setList [] (inVars.zip lvs)
  have heq_in : StepEquiv prog (.app (.val (.lam (tmpVar 0) (letTuple inVars (.var (tmpVar 0)) (mergeAbsInnerExpr A₀ A₁ A f₀ f₁) tmpScratch))) (.val (mkTupleVal lvs)))
      ((mergeAbsInnerExpr A₀ A₁ A f₀ f₁).substMany ρ_in) := by
    have hv0 : HLLC.StepEval prog 1 (((HLLC.Expr.var (tmpVar 0)).substMany (HLLCEnv.set [] (tmpVar 0) (mkTupleVal lvs)))) (.val (mkTupleVal lvs)) := by
      rw [Expr.substMany_var_of_lookup?_some (hv := mkTupleVal lvs) (by simp)]; exact .val 0 _
    have h₁ := (StepEquiv.app_lam_val prog (tmpVar 0) _ (mkTupleVal lvs)).trans
      (StepEquiv.substMany_letTuple inVars lvs (body := mergeAbsInnerExpr A₀ A₁ A f₀ f₁) (tmpBase := tmpScratch) hv0
        (by simp [inVars, m, RegionAbs.numLoansMut, hlvs_len])
        (fun x hx j hj hE => by obtain ⟨i, hr, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega)
        (fun j hj => hnv_inner j (.inr hj)))
    exact h₁.trans (.of_eq (Expr.substMany_congr_lookup fun y hy => HLLCEnv.lookup?_setList_congr (by
      have hy0 : y ≠ tmpVar 0 := fun h => by subst h; rw [hnv_inner 0 (.inl rfl)] at hy; cases hy
      simp [hy0])))
  have hvt_in := VarValTableAgree.of_setList_zip (loans := A.loansMutTyped) (xs := inVars) (vs := lvs) []
    (nodup_map_tmpVar_range 1 m) (by simp [inVars, m, RegionAbs.numLoansMut]) hlvs_len
  have hs_arg₁ := mkTupleExpr_stepEval_map A₁.loansMutTyped (lookupLoanVarExpr (A.loansMutTyped.zip inVars))
    (lookupLoanVal (A.loansMutTyped.zip lvs)) (fun p _ => hvt_in.stepEval p)
  have heq_c₁ : StepEquiv prog (((HLLC.Expr.app (.val f₁) (mkTupleExpr (A₁.loansMutTyped.map (lookupLoanVarExpr (A.loansMutTyped.zip inVars))))).substMany ρ_in))
      (.app (.val f₁) (.val (mkTupleVal arg₁))) := by
    rw [Expr.substMany_app, Expr.substMany_val]; exact .app_val_of_stepEval_arg f₁ hs_arg₁.prog_weaken_empty
  refine ⟨fun k₁ hp₁ => let ⟨mc, hc⟩ := heq_c₁.2 k₁ .panic nofun hp₁; heq_in.2 _ .panic nofun (stepEval_letTuple_panic hc),
    fun k₁ ws₁ hws₁ hs₁ => ?_,
    fun km res hne hev => let ⟨mr, hr⟩ := heq_in.1 km res hne hev
      let ⟨mc, r₁, hne₁, hc⟩ := stepEval_letTuple_head_nondiv hne hr
      let ⟨k₁, hs₁⟩ := heq_c₁.1 mc r₁ hne₁ hc; ⟨k₁, r₁, hne₁, hs₁⟩⟩
  have hws₁_len : ws₁.length = A₁.borrowsMutTyped.length := by simpa [RegionAbs.borrowMutTys] using hws₁.length_eq
  obtain ⟨mc₁, hc₁⟩ := heq_c₁.2 k₁ (.val (mkTupleVal ws₁)) nofun hs₁
  let outE := mkTupleExpr (A.borrowsMutTyped.map (lookupLoanVarExpr ((A₀.borrowsMutTyped.zip outVars₀) ++ (A₁.borrowsMutTyped.zip outVars₁))))
  let rest₀ := letTuple outVars₀ (.app (.val f₀) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr ((A₁.borrowsMutTyped.zip outVars₁) ++ (A.loansMutTyped.zip inVars)))))) outE (tmpScratch + inVars.length + outVars₁.length)
  have houtE_nv : ∀ j, tmpScratch ≤ j → outE.hasVar (tmpVar j) = Bool.false := fun j hj =>
    hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (fun _ x hm hE => by
        rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨i, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip h1).2; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega
        · obtain ⟨i, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip h2).2; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega) p)
  have heq_w₁ := StepEquiv.substMany_letTuple outVars₁ ws₁ (body := rest₀) (tmpBase := tmpScratch + inVars.length) hc₁
    (by simp [outVars₁, n₁, RegionAbs.numBorrowsMut, hws₁_len])
    (fun x hx j hj hE => by obtain ⟨i, hr, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega)
    (fun j hj => hasVar_letTuple_false _ _ _ _
      (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (fun _ x hm hE => by
          rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨i, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip h1).2; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega
          · obtain ⟨i, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip h2).2; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega) p))
      (houtE_nv j (by omega)))
  let ρ₁ := ρ_in.setList (outVars₁.zip ws₁)
  have hvt_o₁ := VarValTableAgree.of_setList_zip (loans := A₁.borrowsMutTyped) (xs := outVars₁) (vs := ws₁) ρ_in
    (nodup_map_tmpVar_range (1 + m) n₁) (by simp [outVars₁, n₁, RegionAbs.numBorrowsMut]) hws₁_len
  have hvt_0 := hvt_o₁.append (hvt_in.setList_disjoint ws₁ fun _ x hxz hmem => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; obtain ⟨j, hj, hE⟩ := List.mem_map.mp hmem
    have := List.mem_range.mp hi; have := List.mem_range.mp hj; have := tmpVar_inj.mp hE; omega)
  let arg₀ := A₀.loansMutTyped.map (lookupLoanVal ((A₁.borrowsMutTyped.zip ws₁) ++ (A.loansMutTyped.zip lvs)))
  have hs_arg₀ := mkTupleExpr_stepEval_map A₀.loansMutTyped _ _ (fun p _ => VarValTableAgree.stepEval hvt_0 p)
  have harg₀_wt : List.Forall₂ (HLLC.ValHasType []) arg₀ A₀.loanMutTys := by
    have hzip : (A₁.borrowsMutTyped ++ A.loansMutTyped).zip (ws₁ ++ lvs) =
        (A₁.borrowsMutTyped.zip ws₁) ++ (A.loansMutTyped.zip lvs) := List.zip_append hws₁_len.symm
    have hvt_all : List.Forall₂ (HLLC.ValHasType []) (ws₁ ++ lvs) ((A₁.borrowsMutTyped ++ A.loansMutTyped).map Prod.snd) := by
      rw [List.map_append]; exact hws₁.append hlvs
    simpa [arg₀, hzip, RegionAbs.loanMutTys] using forall₂_map_lookupLoanVal_hasType hvt_all A₀.loansMutTyped
  have hc₀ : ∃ mc₀, HLLC.StepEval prog mc₀ (((HLLC.Expr.app (.val f₀) (mkTupleExpr (A₀.loansMutTyped.map (lookupLoanVarExpr ((A₁.borrowsMutTyped.zip outVars₁) ++ (A.loansMutTyped.zip inVars)))))).substMany ρ₁)) (.val (mkTupleVal arg₀)) := by
    cases hi₀.2.2 _ (valHasType_mkTupleVal harg₀_wt) with | val hs_f₀ =>
    rw [Expr.substMany_app, Expr.substMany_val]
    exact (StepEquiv.app_val_of_stepEval_arg f₀ hs_arg₀.prog_weaken_empty).2 _ (.val _) nofun hs_f₀.prog_weaken_empty
  obtain ⟨mc₀, hc₀⟩ := hc₀
  have hn₀_len : arg₀.length = A₀.borrowsMutTyped.length := by
    have := congrArg List.length hi₀.1; simp only [RegionAbs.borrowMutTys, RegionAbs.loanMutTys, List.length_map] at this; simp [arg₀, this]
  have heq_w₀ := StepEquiv.substMany_letTuple outVars₀ arg₀ (body := outE) (tmpBase := tmpScratch + inVars.length + outVars₁.length) hc₀
    (by simp [outVars₀, n₀, RegionAbs.numBorrowsMut, hn₀_len])
    (fun x hx j hj hE => by obtain ⟨i, hr, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hr; have := tmpVar_inj.mp hE; omega)
    (fun j hj => houtE_nv j (by omega))
  have hvt_o₀ := VarValTableAgree.of_setList_zip (loans := A₀.borrowsMutTyped) (xs := outVars₀) (vs := arg₀) ρ₁
    (nodup_map_tmpVar_range (1 + m + n₁) n₀) (by simp [outVars₀, n₀, RegionAbs.numBorrowsMut]) hn₀_len
  have hvt_m := hvt_o₀.append (hvt_o₁.setList_disjoint arg₀ fun _ x hxz hmem => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; obtain ⟨j, hj, hE⟩ := List.mem_map.mp hmem
    have := List.mem_range.mp hi; have := List.mem_range.mp hj; have := tmpVar_inj.mp hE; omega)
  have hs_out := mkTupleExpr_stepEval_map A.borrowsMutTyped _ _ (fun p _ => VarValTableAgree.stepEval hvt_m p)
  exact (heq_in.trans (heq_w₁.trans heq_w₀)).2 _ (.val _) nofun hs_out.prog_weaken_empty

private theorem exists_mkTupleVal_of_valHasType_mkTupleTy {prog : HLLC.Prog} :
    ∀ (tys : List HLLC.Ty) {v : HLLC.Val},
      HLLC.ValHasType prog v (mkTupleTy tys) →
      ∃ vs, v = mkTupleVal vs ∧ List.Forall₂ (HLLC.ValHasType prog) vs tys
  | [], _, hv => by cases hv; exact ⟨[], rfl, .nil⟩
  | [_], v, hv => ⟨[v], rfl, .cons hv .nil⟩
  | _ :: _ :: _, _, .pair h₀ hr => by
    obtain ⟨vs', rfl, hvs'⟩ := exists_mkTupleVal_of_valHasType_mkTupleTy _ hr
    cases hvs' with | cons h₁ htl => exact ⟨_ :: _ :: _, rfl, .cons h₀ (.cons h₁ htl)⟩

private theorem forall₂_append_inv {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys₀ ys₁ : List β},
      List.Forall₂ R xs (ys₀ ++ ys₁) →
      ∃ xs₀ xs₁, xs = xs₀ ++ xs₁ ∧ List.Forall₂ R xs₀ ys₀ ∧ List.Forall₂ R xs₁ ys₁
  | xs, [], _, h => ⟨[], xs, rfl, .nil, h⟩
  | _ :: _, _ :: _, _, .cons hr htl => by
    obtain ⟨xs₀, xs₁, rfl, h₀, h₁⟩ := forall₂_append_inv htl
    exact ⟨_ :: xs₀, xs₁, rfl, .cons hr h₀, h₁⟩

private theorem merge_union_idClosure_hllc {A₀ A₁ : RegionAbs} (absId : AbsId) {ρ : HLLCEnv} {f₀ f₁ : HLLC.Val}
    (hno : ρ.NoTmpVars) (hlk₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlk₁ : ρ.lookup? (backVar A₁.absId) = some f₁)
    (hi₀ : IsIdentityClosureFor A₀ f₀) (hi₁ : IsIdentityClosureFor A₁ f₁)
    (hnd_l : (((A₀.vals ++ A₁.vals).flatMap Val.activeLoansMutTyped).map Prod.fst).Nodup)
    (hnd_b : (((A₀.vals ++ A₁.vals).flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup)
    (hdisj_l₀_b₁ : ∀ p ∈ A₀.loansMutTyped, p.1 ∉ A₁.borrowsMutTyped.map Prod.fst) :
    let A : RegionAbs := { absId := absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals }
    ∃ f_m, (applyMergeAbsHLLC A₀ A₁ A ρ).lookup? (backVar A.absId) = some f_m ∧
      IsIdentityClosureFor A f_m := by
  intro A
  have hlmt : A.loansMutTyped = A₀.loansMutTyped ++ A₁.loansMutTyped := by simp [A, RegionAbs.loansMutTyped, List.flatMap_append]
  have hbmt : A.borrowsMutTyped = A₀.borrowsMutTyped ++ A₁.borrowsMutTyped := by simp [A, RegionAbs.borrowsMutTyped, List.flatMap_append]
  have hlty : A.loanMutTys = A₀.loanMutTys ++ A₁.loanMutTys := by simp [RegionAbs.loanMutTys, hlmt]
  have hbty : A.borrowMutTys = A₀.borrowMutTys ++ A₁.borrowMutTys := by simp [RegionAbs.borrowMutTys, hbmt]
  have hnd_l' : ((A₀.loansMutTyped ++ A₁.loansMutTyped).map Prod.fst).Nodup := by
    simpa [RegionAbs.loansMutTyped, List.flatMap_append] using hnd_l
  have hnd_b' : ((A₀.borrowsMutTyped ++ A₁.borrowsMutTyped).map Prod.fst).Nodup := by
    simpa [RegionAbs.borrowsMutTyped, List.flatMap_append] using hnd_b
  obtain ⟨hnd_l₀, hnd_l₁, hne_l⟩ := List.nodup_append.mp (List.map_append.symm ▸ hnd_l')
  obtain ⟨hnd_b₀, hnd_b₁, hne_b⟩ := List.nodup_append.mp (List.map_append.symm ▸ hnd_b')
  obtain ⟨f_m, hlk_m, ⟨b_m, hlam_m⟩, hcore⟩ := applyMergeAbsHLLC_core [] hno hlk₀ hlk₁ hi₀
  refine ⟨f_m, hlk_m, by rw [hbty, hi₀.1, hi₁.1, ← hlty], ⟨_, b_m, hlam_m⟩, fun arg harg => ?_⟩
  obtain ⟨lvs, rfl, hlvs⟩ := exists_mkTupleVal_of_valHasType_mkTupleTy _ harg
  obtain ⟨lvs₀, lvs₁, rfl, hlvs₀, hlvs₁⟩ := forall₂_append_inv (hlty ▸ hlvs)
  have hl₀ : lvs₀.length = A₀.loansMutTyped.length := by simpa [RegionAbs.loanMutTys] using hlvs₀.length_eq
  have hl₁ : lvs₁.length = A₁.loansMutTyped.length := by simpa [RegionAbs.loanMutTys] using hlvs₁.length_eq
  have hb₀ : lvs₀.length = A₀.borrowsMutTyped.length := by
    have := congrArg List.length hi₀.1; simp only [RegionAbs.borrowMutTys, RegionAbs.loanMutTys, List.length_map] at this; omega
  have hb₁ : lvs₁.length = A₁.borrowsMutTyped.length := by
    have := congrArg List.length hi₁.1; simp only [RegionAbs.borrowMutTys, RegionAbs.loanMutTys, List.length_map] at this; omega
  have hzip_l : A.loansMutTyped.zip (lvs₀ ++ lvs₁) = (A₀.loansMutTyped.zip lvs₀) ++ (A₁.loansMutTyped.zip lvs₁) := by
    rw [hlmt, List.zip_append hl₀.symm]
  have harg₁_eq : A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip (lvs₀ ++ lvs₁))) = lvs₁ := by
    rw [hzip_l]
    have hfst : (A₀.loansMutTyped.zip lvs₀).map Prod.fst = A₀.loansMutTyped := List.map_fst_zip (Nat.le_of_eq hl₀.symm)
    exact (List.map_congr_left fun p hp => lookupLoanVal_append_of_forall_ne _ _ (fun q hq e =>
      hne_l q.1 (List.mem_map_of_mem (hfst ▸ hq)) p.1 (List.mem_map_of_mem hp) (congrArg Prod.fst e))).trans
      (map_lookupLoanVal_zip_self _ _ hnd_l₁ hl₁)
  have ⟨k₁, hs₁⟩ : ∃ k₁, HLLC.StepEval [] k₁ (.app (.val f₁) (.val (mkTupleVal lvs₁))) (.val (mkTupleVal lvs₁)) := by
    cases hi₁.2.2 _ (valHasType_mkTupleVal hlvs₁) with | val hs => exact ⟨_, hs⟩
  have hws₁ : List.Forall₂ (HLLC.ValHasType []) lvs₁ A₁.borrowMutTys := hi₁.1 ▸ hlvs₁
  have hs₁' : HLLC.StepEval [] k₁ (.app (.val f₁) (.val (mkTupleVal (A₁.loansMutTyped.map (lookupLoanVal (A.loansMutTyped.zip (lvs₀ ++ lvs₁))))))) (.val (mkTupleVal lvs₁)) := by
    rw [harg₁_eq]; exact hs₁
  obtain ⟨_, hs_m⟩ := (hcore (lvs₀ ++ lvs₁) hlvs).2.1 k₁ lvs₁ hws₁ hs₁'
  have harg₀_eq : A₀.loansMutTyped.map (lookupLoanVal ((A₁.borrowsMutTyped.zip lvs₁) ++ (A.loansMutTyped.zip (lvs₀ ++ lvs₁)))) = lvs₀ := by
    rw [hzip_l, ← List.append_assoc]
    have hfst : (A₁.borrowsMutTyped.zip lvs₁).map Prod.fst = A₁.borrowsMutTyped := List.map_fst_zip (Nat.le_of_eq hb₁.symm)
    exact (List.map_congr_left fun p hp => by
      rw [List.append_assoc]; exact lookupLoanVal_append_of_forall_ne _ _ (fun q hq e =>
        hdisj_l₀_b₁ p hp (congrArg Prod.fst e ▸ List.mem_map_of_mem (hfst ▸ hq)))).trans
      (map_lookupLoanVal_zip_append_left _ _ _ hnd_l₀ hl₀)
  have hout_eq : A.borrowsMutTyped.map (lookupLoanVal ((A₀.borrowsMutTyped.zip lvs₀) ++ (A₁.borrowsMutTyped.zip lvs₁))) = lvs₀ ++ lvs₁ := by
    rw [hbmt, List.map_append, map_lookupLoanVal_zip_append_left _ _ _ hnd_b₀ hb₀]
    have hfst : (A₀.borrowsMutTyped.zip lvs₀).map Prod.fst = A₀.borrowsMutTyped := List.map_fst_zip (Nat.le_of_eq hb₀.symm)
    exact congrArg (lvs₀ ++ ·) ((List.map_congr_left fun p hp => lookupLoanVal_append_of_forall_ne _ _ (fun q hq e =>
      hne_b q.1 (List.mem_map_of_mem (hfst ▸ hq)) p.1 (List.mem_map_of_mem hp) (congrArg Prod.fst e))).trans
      (map_lookupLoanVal_zip_self _ _ hnd_b₁ hb₁))
  dsimp only at hs_m; rw [harg₀_eq, hout_eq] at hs_m
  exact .val hs_m

private theorem ReborrowExtSpec.loans_borrows_eq {vals_reb vals_ext vals_rem vals_in : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in) :
    vals_reb.flatMap Val.activeLoansMutTyped = vals_ext.flatMap Val.activeBorrowsMutTyped ∧
    vals_reb.flatMap Val.activeBorrowsMutTyped = vals_in.flatMap Val.activeBorrowsMutTyped ∧
    vals_rem.flatMap Val.activeBorrowsMutTyped = vals_in.flatMap Val.activeBorrowsMutTyped ∧
    vals_ext.flatMap Val.activeLoansMutTyped = [] ∧
    vals_rem.flatMap Val.activeLoansMutTyped = [] ∧
    vals_in.flatMap Val.activeLoansMutTyped = [] := by
  induction hspec with
  | empty | mutBorrow _ _ _ | sharedBorrow _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | append _ _ ih₀ ih₁ =>
    simp [List.flatMap_append, ih₀.1, ih₀.2.1, ih₀.2.2.1, ih₀.2.2.2.1, ih₀.2.2.2.2.1, ih₀.2.2.2.2.2,
      ih₁.1, ih₁.2.1, ih₁.2.2.1, ih₁.2.2.2.1, ih₁.2.2.2.2.1, ih₁.2.2.2.2.2]

theorem mergeAndClearToSig_typedProgValRel {prog : HLLC.Prog}
    {vals_reb vals_ext vals_rem vals_in vals_out : List Val}
    (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in)
    {A_reb A_final : RegionAbs} (absId_sig : AbsId) {ρ : HLLCEnv} {f_reb f_fin g : HLLC.Val}
    (hvals_reb : A_reb.vals = vals_reb) (hvals_final : A_final.vals = vals_out ++ vals_ext)
    (hout_nobor : vals_out.flatMap Val.activeBorrowsMutTyped = [])
    (hnd_l : ((vals_out.flatMap Val.activeLoansMutTyped).map Prod.fst).Nodup)
    (hnd_b₁ : ((vals_ext.flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup)
    (hnd_b₀ : ((vals_in.flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup)
    (hno : ρ.NoTmpVars) (hlk_reb : ρ.lookup? (backVar A_reb.absId) = some f_reb)
    (hi_reb : IsIdentityClosureFor A_reb f_reb)
    (hlk_fin : ρ.lookup? (backVar A_final.absId) = some f_fin)
    (hrel_fin : TypedProgValRel prog A_final.backFnTy f_fin g) :
    let A_merged : RegionAbs := { absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_rem ++ vals_out }
    let A_sig : RegionAbs := { absId := absId_sig, regions := A_reb.regions ++ A_final.regions, vals := vals_in ++ vals_out }
    ∃ f_m, (applyMergeAbsHLLC A_reb A_final A_merged ρ).lookup? (backVar absId_sig) = some f_m ∧
      TypedProgValRel prog A_sig.backFnTy f_m g := by
  intro A_merged A_sig
  obtain ⟨heq_rl_eb, heq_rb_ib, heq_mb_ib, heq_el, heq_ml, heq_il⟩ := hspec.loans_borrows_eq
  have hl_fin : A_final.loansMutTyped = vals_out.flatMap Val.activeLoansMutTyped := by
    simp [RegionAbs.loansMutTyped, hvals_final, List.flatMap_append, heq_el]
  have hl_m : A_merged.loansMutTyped = A_final.loansMutTyped := by
    rw [hl_fin]; simp [A_merged, RegionAbs.loansMutTyped, List.flatMap_append, heq_ml]
  have hl_sig : A_sig.loansMutTyped = A_final.loansMutTyped := by
    rw [hl_fin]; simp [A_sig, RegionAbs.loansMutTyped, List.flatMap_append, heq_il]
  have hb_fin : A_final.borrowsMutTyped = vals_ext.flatMap Val.activeBorrowsMutTyped := by
    simp [RegionAbs.borrowsMutTyped, hvals_final, List.flatMap_append, hout_nobor]
  have hl_reb : A_reb.loansMutTyped = A_final.borrowsMutTyped := by
    simp [RegionAbs.loansMutTyped, hvals_reb, heq_rl_eb, hb_fin]
  have hb_reb : A_reb.borrowsMutTyped = vals_in.flatMap Val.activeBorrowsMutTyped := by
    simp [RegionAbs.borrowsMutTyped, hvals_reb, heq_rb_ib]
  have hb_m : A_merged.borrowsMutTyped = A_reb.borrowsMutTyped := by
    rw [hb_reb]; simp [A_merged, RegionAbs.borrowsMutTyped, List.flatMap_append, heq_mb_ib, hout_nobor]
  have hb_sig : A_sig.borrowsMutTyped = A_reb.borrowsMutTyped := by
    rw [hb_reb]; simp [A_sig, RegionAbs.borrowsMutTyped, List.flatMap_append, hout_nobor]
  have hfn_eq : A_sig.backFnTy = A_final.backFnTy := by
    simp only [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.borrowMutTys, hl_sig, hb_sig]
    rw [show List.map Prod.snd A_reb.borrowsMutTyped = A_reb.borrowMutTys from rfl, hi_reb.1,
      show A_reb.loanMutTys = List.map Prod.snd A_reb.loansMutTyped from rfl, hl_reb]
  obtain ⟨f_m, hlk_m, ⟨b_m, hlam_m⟩, hcore⟩ := applyMergeAbsHLLC_core prog hno hlk_reb hlk_fin hi_reb
  refine ⟨f_m, hlk_m, hfn_eq ▸ TypedProgValRel.trans ?_ hrel_fin⟩
  obtain ⟨hlam_fin, _, hf_fwd, _⟩ := hrel_fin
  suffices hfwd_eq : ∀ va m₁ res₁, TypedProgValRel prog (mkTupleTy A_final.loanMutTys) va va → res₁ ≠ .div →
      HLLC.StepEval prog m₁ (.app (.val f_fin) (.val va)) res₁ →
      ∃ m', HLLC.StepEval prog m' (.app (.val f_m) (.val va)) res₁ ∧
        (∀ o, res₁ = .val o → TypedProgValRel prog (mkTupleTy A_final.borrowMutTys) o o) by
    refine ⟨⟨_, b_m, hlam_m⟩, hlam_fin, fun va m₀ res₀ hva hne₀ hev₀ => ?_, hfwd_eq⟩
    obtain ⟨lvs, rfl, hlvs⟩ := exists_mkTupleVal_of_valHasType_mkTupleTy (v := va) _
      (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A_final)).2.1
    have hl_len : lvs.length = A_final.loansMutTyped.length := by simpa [RegionAbs.loanMutTys] using hlvs.length_eq
    have harg₁_eq : A_final.loansMutTyped.map (lookupLoanVal (A_merged.loansMutTyped.zip lvs)) = lvs := by
      rw [hl_m]; exact map_lookupLoanVal_zip_self _ _ (hl_fin ▸ hnd_l) hl_len
    obtain ⟨m₁, res₁, hne₁, hs₁⟩ := (hcore lvs (by simpa [RegionAbs.loanMutTys, hl_m] using hlvs)).2.2 m₀ res₀ hne₀ hev₀
    rw [harg₁_eq] at hs₁
    obtain ⟨m', hs_m', ho⟩ := hfwd_eq _ m₁ res₁ hva hne₁ hs₁
    cases stepEval_det_nondiv hev₀ hs_m' hne₀ hne₁
    exact ⟨m₁, hs₁, ho⟩
  intro va m₁ res₁ hva hne₁ hs₁
  obtain ⟨_, _, ho⟩ := hf_fwd va m₁ res₁ hva hne₁ hs₁
  obtain ⟨lvs, rfl, hlvs⟩ := exists_mkTupleVal_of_valHasType_mkTupleTy (v := va) _
    (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A_final)).2.1
  have hl_len : lvs.length = A_final.loansMutTyped.length := by simpa [RegionAbs.loanMutTys] using hlvs.length_eq
  have harg₁_eq : A_final.loansMutTyped.map (lookupLoanVal (A_merged.loansMutTyped.zip lvs)) = lvs := by
    rw [hl_m]; exact map_lookupLoanVal_zip_self _ _ (hl_fin ▸ hnd_l) hl_len
  have hc := hcore lvs (by simpa [RegionAbs.loanMutTys, hl_m] using hlvs)
  cases res₁ with
  | div => exact False.elim (hne₁ rfl)
  | panic =>
    have hs₁' : HLLC.StepEval prog m₁ (.app (.val f_fin) (.val (mkTupleVal (A_final.loansMutTyped.map (lookupLoanVal (A_merged.loansMutTyped.zip lvs)))))) .panic := by
      rw [harg₁_eq]; exact hs₁
    obtain ⟨m', hm'⟩ := hc.1 m₁ hs₁'
    exact ⟨m', hm', nofun⟩
  | val o =>
    obtain ⟨ws₁, rfl, hws₁⟩ := exists_mkTupleVal_of_valHasType_mkTupleTy (v := o) _
      ((ho o rfl).eq_and_hasType_of_hasNoFn (borrowMutTys_hasNoFn A_final)).2.1
    have hws_len : ws₁.length = A_final.borrowsMutTyped.length := by simpa [RegionAbs.borrowMutTys] using hws₁.length_eq
    have hs₁' : HLLC.StepEval prog m₁ (.app (.val f_fin) (.val (mkTupleVal (A_final.loansMutTyped.map (lookupLoanVal (A_merged.loansMutTyped.zip lvs)))))) (.val (mkTupleVal ws₁)) := by
      rw [harg₁_eq]; exact hs₁
    obtain ⟨m', hm'⟩ := hc.2.1 m₁ ws₁ hws₁ hs₁'
    have harg₀_eq : A_reb.loansMutTyped.map (lookupLoanVal ((A_final.borrowsMutTyped.zip ws₁) ++ (A_merged.loansMutTyped.zip lvs))) = ws₁ := by
      rw [hl_reb]; exact map_lookupLoanVal_zip_append_left _ _ _ (hb_fin ▸ hnd_b₁) hws_len
    have hb_len : ws₁.length = A_reb.borrowsMutTyped.length := by
      have := congrArg List.length hi_reb.1; simp only [RegionAbs.borrowMutTys, RegionAbs.loanMutTys, List.length_map, hl_reb] at this; omega
    have hout_eq : A_merged.borrowsMutTyped.map (lookupLoanVal ((A_reb.borrowsMutTyped.zip ws₁) ++ (A_final.borrowsMutTyped.zip ws₁))) = ws₁ := by
      rw [hb_m]; exact map_lookupLoanVal_zip_append_left _ _ _ (hb_reb ▸ hnd_b₀) hb_len
    dsimp only at hm'; rw [harg₀_eq, hout_eq] at hm'
    exact ⟨m', hm', ho⟩

theorem typedProgValRel_defaultBackClosure {prog : HLLC.Prog} {A : RegionAbs} {f : HLLC.Val}
    (hb : A.borrowMutTys = [])
    (hwf : ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f) :
    TypedProgValRel prog A.backFnTy f (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))) := by
  dsimp only [RegionAbs.backFnTy]
  rw [hb] at hwf ⊢; dsimp only [mkTupleTy, defaultValOfHLLCTy] at hwf ⊢
  have hg : ∀ va, HLLC.StepEval prog 2 (.app (.val (.lam (tmpVar 0) (.val (.lit .unit)))) (.val va)) (.val (.lit .unit)) :=
    fun _ => .appVal (.val 1 _) (.val 1 _) (.val 0 _)
  refine ⟨hwf.1, ⟨_, _, rfl⟩, fun va m₀ res₀ hva hne₀ hev₀ => ?_, fun va m₁ res₁ hva hne₁ hev₁ => ?_⟩
  · obtain ⟨out, hp, hout⟩ := hwf.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1
    cases hout; cases hp with | val hs₀ =>
    cases stepEval_det_nondiv hev₀ hs₀.prog_weaken_empty hne₀ nofun
    exact ⟨2, hg va, fun _ h => by cases h; exact ⟨rfl, .litUnit⟩⟩
  · obtain ⟨out, hp, hout⟩ := hwf.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1
    cases hout; cases hp with | val hs₀ =>
    cases stepEval_det_nondiv hev₁ (hg va) hne₁ nofun
    exact ⟨_, hs₀.prog_weaken_empty, fun _ h => by cases h; exact ⟨rfl, .litUnit⟩⟩

/-! ### 3D. `AbsDelta.absorb_env`: Environment-Lifted Region-Abstraction Absorption -/

theorem State.WF.nodup_loansMutTyped_append {Ω : State} {A₀ A₁ : RegionAbs}
    (hWF : Ω.WF) (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ((A₀.loansMutTyped ++ A₁.loansMutTyped).map Prod.fst).Nodup := by
  rw [List.nodup_iff_count]; intro ℓ
  simp only [List.map_append, List.count_append]
  have hle₀ := list_count_flatMap_le_sum A₀.vals Val.activeLoansMutTyped (Val.countLoanMut ℓ) ℓ
    (fun v => Nat.le_of_eq (Val.count_activeLoansMutTyped_fst v ℓ))
  have hle₁ := list_count_flatMap_le_sum A₁.vals Val.activeLoansMutTyped (Val.countLoanMut ℓ) ℓ
    (fun v => Nat.le_of_eq (Val.count_activeLoansMutTyped_fst v ℓ))
  have hle₂ := abs_sum_two_le (RegionAbs.countLoanMut ℓ) hA₀ hA₁ hne
  have hle₃ := (hWF.uniqueLoanMut ℓ).2.2.1
  change (Ω.abs.map (RegionAbs.countLoanMut ℓ)).sum ≤ 1 at hle₃
  dsimp only [RegionAbs.loansMutTyped, RegionAbs.countLoanMut] at hle₂ ⊢; omega

private theorem StateRelEnv.pushEmptyAbs_hllc (S : EnvState) (absId : AbsId) (regions : List RegionVar)
    (hfresh : S.Ω.FreshAbsId absId) :
    let B : RegionAbs := { absId := absId, regions := regions, vals := [] }
    ∃ ρ' : HLLCEnv,
      StateRelEnv S { Ω := S.Ω.pushAbs B, ρ := ρ' } ∧
      (∀ id, S.Ω id ≠ none → ρ'.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id)) ∧
      (∀ x, ρ'.lookup? (progVar x) = S.ρ.lookup? (progVar x)) ∧
      (∀ σ, ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
      (∀ b, b ≠ absId → ρ'.lookup? (backVar b) = S.ρ.lookup? (backVar b)) ∧
      (∃ f, ρ'.lookup? (backVar absId) = some f ∧ IsIdentityClosureFor B f) := by
  intro B
  obtain ⟨u, hu⟩ := exists_freshUnnamed S.Ω
  have hs₁ : StateRelEnv S (S.stepTo (S.Ω.set (.unnamed u) (.lit .unit)) (S.ρ.set (anonVar u) (.lit .unit))) :=
    StateRelEnv.anonValue hu rfl (.lit .unit)
  let S₁ := S.stepTo (S.Ω.set (.unnamed u) (.lit .unit)) (S.ρ.set (anonVar u) (.lit .unit))
  let A₁ : RegionAbs := { absId := absId, regions := regions, vals := [.lit .unit] }
  have hs₂ := StateRelEnv.toAbs (S_l := S₁) (u := u) (State.set_self S.Ω (.unnamed u) (.lit .unit))
    (.bound (hv := .lit .unit) (by simp [S₁])) (ToAbsEnv.plain absId regions rfl) (by simp)
    (by intro A hA; simp at hA; subst hA; exact hfresh.set (.unnamed u) _)
  dsimp only [S₁, EnvState.stepTo] at hs₂
  rw [State.erase_set_of_none hu] at hs₂
  have hs₃ := StateRelEnv.absClearValue
    (S_l := { Ω := S.Ω.pushAbs A₁, ρ := ((S.ρ.set (anonVar u) (.lit .unit)).erase (anonVar u)).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))) })
    (A := A₁) (v := .lit .unit) (pre := []) (suf := [])
    (State.findAbs?_pushAbs_self hfresh) rfl rfl (State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh)
  dsimp only [EnvState.stepTo, List.nil_append] at hs₃
  rw [State.updateAbsVals_pushAbs_self A₁ [] hfresh] at hs₃
  refine ⟨_, (hs₁.trans hs₂).trans hs₃, fun id hid => ?_, fun x => ?_, fun σ => ?_, fun b hb => ?_,
    ⟨_, by simp, IsIdentityClosureFor.unit_lam (tmpVar 0) rfl rfl⟩⟩
  · have hne : identToHLLC id ≠ anonVar u := by
      cases id with
      | var _ => exact progVar_ne_anonVar _ _
      | unnamed u' => exact fun hc => hid (anonVar_inj.mp hc ▸ hu)
    simp [identToHLLC_ne_backVar id absId, hne]
  · simp [progVar_ne_backVar, progVar_ne_anonVar]
  · simp [symVar_ne_backVar, (anonVar_ne_symVar u σ).symm]
  · simp [mt backVar_inj.mp hb, (anonVar_ne_backVar u b).symm]

private def AbsRelStep (keep : List RegionAbs) (S S' : EnvState) : Prop :=
  StateRelEnv S S' ∧
  (∀ id, S'.Ω id = S.Ω id) ∧
  (∀ id, S.Ω id ≠ none → S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id)) ∧
  (∀ x, S'.ρ.lookup? (progVar x) = S.ρ.lookup? (progVar x)) ∧
  (∀ σ, S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
  (∀ B ∈ keep, S'.ρ.lookup? (backVar B.absId) = S.ρ.lookup? (backVar B.absId))

private def HasIdClosures (As : List RegionAbs) (ρ : HLLCEnv) : Prop :=
  ∀ A ∈ As, ∃ f, ρ.lookup? (backVar A.absId) = some f ∧ IsIdentityClosureFor A f

private theorem AbsRelStep.refl (keep : List RegionAbs) (S : EnvState) : AbsRelStep keep S S :=
  ⟨.refl S, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem AbsRelStep.trans {keep : List RegionAbs} {S₀ S₁ S₂ : EnvState}
    (h₁ : AbsRelStep keep S₀ S₁) (h₂ : AbsRelStep keep S₁ S₂) : AbsRelStep keep S₀ S₂ :=
  ⟨h₁.1.trans h₂.1, fun id => (h₂.2.1 id).trans (h₁.2.1 id),
   fun id hid => (h₂.2.2.1 id (by rwa [h₁.2.1 id])).trans (h₁.2.2.1 id hid),
   fun x => (h₂.2.2.2.1 x).trans (h₁.2.2.2.1 x),
   fun σ => (h₂.2.2.2.2.1 σ).trans (h₁.2.2.2.2.1 σ),
   fun B hB => (h₂.2.2.2.2.2 B hB).trans (h₁.2.2.2.2.2 B hB)⟩

private theorem AbsRelStep.mono_keep {keep keep' : List RegionAbs} {S S' : EnvState}
    (hsub : ∀ B ∈ keep', B ∈ keep) (h : AbsRelStep keep S S') : AbsRelStep keep' S S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun B hB => h.2.2.2.2.2 B (hsub B hB)⟩

private theorem AbsRelStep.preserves_typedSemWF {prog_hllc : HLLC.Prog} {keep : List RegionAbs}
    {S S' : EnvState} (h : AbsRelStep keep S S') (hS : S.TypedSemWF prog_hllc) :
    S'.TypedSemWF prog_hllc :=
  ⟨h.1.preserves_semWF hS.toSemWF, fun id w hg' hnb' => by
    rw [h.2.1 id] at hg'
    rw [h.2.2.1 id (by simp [hg'])]
    exact hS.env_wt id w hg' hnb'⟩

private theorem StateRelEnv.pushEmptyAbsList_hllc (S : EnvState) (ps : List (AbsId × RegionVar))
    (regs : RegionVar → List RegionVar)
    (huniq : (S.Ω.pushAbsList (mkRegionAbsList ps regs (fun _ => []))).AllUniqueAbs) :
    ∃ ρ' : HLLCEnv,
      AbsRelStep S.Ω.abs S { Ω := S.Ω.pushAbsList (mkRegionAbsList ps regs (fun _ => [])), ρ := ρ' } ∧
      HasIdClosures (mkRegionAbsList ps regs (fun _ => [])) ρ' := by
  induction ps generalizing S with
  | nil =>
    simp only [mkRegionAbsList, List.map_nil, State.pushAbsList_nil]
    exact ⟨S.ρ, .refl _ _, fun _ h => nomatch h⟩
  | cons p ps ih =>
    let A₀ : RegionAbs := { absId := p.1, regions := regs p.2, vals := [] }
    have hpush_eq : S.Ω.pushAbsList (mkRegionAbsList (p :: ps) regs (fun _ => [])) =
        (S.Ω.pushAbs A₀).pushAbsList (mkRegionAbsList ps regs (fun _ => [])) := by
      simp [State.pushAbsList, State.pushAbs, mkRegionAbsList, A₀, List.append_assoc]
    rw [hpush_eq] at huniq ⊢
    have hfresh : S.Ω.FreshAbsId p.1 := by
      have huniq₀ : (S.Ω.pushAbs A₀).AllUniqueAbs := by
        simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq; exact huniq.1
      exact huniq₀.of_pushAbs.2
    obtain ⟨ρ₁, hr₁, hid₁, hp₁, hs₁, hb₁, hi₁⟩ := StateRelEnv.pushEmptyAbs_hllc S p.1 (regs p.2) hfresh
    have hstep₁ : AbsRelStep S.Ω.abs S { Ω := S.Ω.pushAbs A₀, ρ := ρ₁ } :=
      ⟨hr₁, fun _ => rfl, hid₁, hp₁, hs₁, fun B hB => hb₁ B.absId (fun hE => hfresh ⟨B, hB, hE⟩)⟩
    obtain ⟨ρ₂, hstep₂, hi₂⟩ := ih { Ω := S.Ω.pushAbs A₀, ρ := ρ₁ } huniq
    refine ⟨ρ₂, hstep₁.trans (hstep₂.mono_keep fun B hB => List.mem_append_left _ hB), fun A hA => ?_⟩
    rcases List.mem_cons.mp hA with rfl | htl
    · obtain ⟨f, hf, hif⟩ := hi₁
      exact ⟨f, (hstep₂.2.2.2.2.2 A₀ (List.mem_append_right _ List.mem_cons_self)).trans hf, hif⟩
    · exact hi₂ A htl

private theorem StateRelEnv.merge_pushed_to_back_hllc {Ω : State} {A₀ A₁ : RegionAbs} {ρ : HLLCEnv}
    {f₀ f₁ : HLLC.Val}
    (hS : ({ Ω := Ω.pushAbs A₁, ρ := ρ } : EnvState).WF)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀) (huniq₀ : Ω.UniqueAbsAt A₀.absId)
    (hfresh₁ : Ω.FreshAbsId A₁.absId) (hreg₁ : A₁.regions = [])
    (hlk₀ : ρ.lookup? (backVar A₀.absId) = some f₀) (hi₀ : IsIdentityClosureFor A₀ f₀)
    (hlk₁ : ρ.lookup? (backVar A₁.absId) = some f₁) (hi₁ : IsIdentityClosureFor A₁ f₁)
    (hdisj : ∀ p ∈ A₀.loansMutTyped, p.1 ∉ A₁.borrowsMutTyped.map Prod.fst) :
    let A' : RegionAbs := { A₀ with vals := A₀.vals ++ A₁.vals }
    ∃ ρ' : HLLCEnv,
      AbsRelStep (Ω.removeAbs A₀.absId).abs
        { Ω := Ω.pushAbs A₁, ρ := ρ }
        { Ω := (Ω.removeAbs A₀.absId).pushAbs A', ρ := ρ' } ∧
      (∃ f_m, ρ'.lookup? (backVar A'.absId) = some f_m ∧ IsIdentityClosureFor A' f_m) := by
  intro A'
  have hne : A₀.absId ≠ A₁.absId := fun hEq => hfresh₁ ⟨A₀, List.mem_of_find?_eq_some hA₀, hEq⟩
  have hmem₀ : A₀ ∈ (Ω.pushAbs A₁).abs := List.mem_append_left _ (List.mem_of_find?_eq_some hA₀)
  have hmem₁ : A₁ ∈ (Ω.pushAbs A₁).abs := List.mem_append_right _ List.mem_cons_self
  have hnd_l : (((A₀.vals ++ A₁.vals).flatMap Val.activeLoansMutTyped).map Prod.fst).Nodup := by
    simpa [RegionAbs.loansMutTyped, List.flatMap_append] using hS.wf_Ω.nodup_loansMutTyped_append hmem₀ hmem₁ hne
  have hnd_b : (((A₀.vals ++ A₁.vals).flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup := by
    simpa [RegionAbs.borrowsMutTyped, List.flatMap_append] using hS.wf_Ω.nodup_borrowsMutTyped_append hmem₀ hmem₁ hne
  obtain ⟨f_m, hlk_m, hi_m⟩ := merge_union_idClosure_hllc A₀.absId hS.no_tmp hlk₀ hlk₁ hi₀ hi₁ hnd_l hnd_b hdisj
  have hrem_eq : ((Ω.pushAbs A₁).removeAbs A₀.absId).removeAbs A₁.absId = Ω.removeAbs A₀.absId := by
    rw [State.removeAbs_comm, State.removeAbs_pushAbs_self hfresh₁]
  have hA_eq : ({ absId := A₀.absId, regions := A₀.regions ++ A₁.regions, vals := A₀.vals ++ A₁.vals } : RegionAbs) = A' := by
    cases A₀; simp [A', hreg₁]
  have hstep := StateRelEnv.mergeAbs (S_l := { Ω := Ω.pushAbs A₁, ρ := ρ })
    (State.findAbs?_pushAbs_of_some hA₀ A₁) (State.findAbs?_pushAbs_self hfresh₁) hne
    (.mk (MergeAbs.union A₀ A₁ A₀.absId))
    (huniq₀.pushAbs_ne hne.symm) (State.UniqueAbsAt.pushAbs_of_freshAbsId hfresh₁)
    (by rw [hrem_eq]; exact State.FreshAbsId.removeAbs_self Ω A₀.absId)
    (by intro _ h₁ h₂; simp only [RegionAbs.containsBorrowShrRes, List.any_append] at h₁ h₂; rw [h₁, Bool.or_true] at h₂; cases h₂)
    (by intro _ h₁ h₂; simp only [RegionAbs.containsLoanMut, List.any_append] at h₁ h₂; rw [h₁, Bool.true_or] at h₂; cases h₂)
  dsimp only [EnvState.stepTo] at hstep; rw [hrem_eq, hA_eq] at hstep; rw [hA_eq] at hlk_m hi_m
  refine ⟨_, ⟨hstep, fun _ => rfl, ?_, ?_, ?_, ?_⟩, ⟨f_m, hlk_m, hi_m⟩⟩
  · intro id _; dsimp [applyMergeAbsHLLC]; simp [identToHLLC_ne_backVar id]
  · intro x; dsimp [applyMergeAbsHLLC]; simp [progVar_ne_backVar]
  · intro σ; dsimp [applyMergeAbsHLLC]; simp [symVar_ne_backVar]
  · intro B hB
    simp only [State.removeAbs, List.mem_filter] at hB
    have hne₀ : B.absId ≠ A₀.absId := bne_iff_ne.mp hB.2
    have hne₁ : B.absId ≠ A₁.absId := fun hE => hfresh₁ ⟨B, hB.1, hE⟩
    dsimp [applyMergeAbsHLLC]
    rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
    simp [mt backVar_inj.mp hne₀, mt backVar_inj.mp hne₁, show backVar B.absId ≠ backVar A'.absId from mt backVar_inj.mp hne₀]

private theorem StateRelEnv.moveAbs_at_hllc {S : EnvState} {pre suf : List RegionAbs}
    {A : RegionAbs} {f_A : HLLC.Val}
    (hS : S.WF) (habs : S.Ω.abs = pre ++ A :: suf)
    (hlk_A : S.ρ.lookup? (backVar A.absId) = some f_A) (hi_A : IsIdentityClosureFor A f_A) :
    ∃ ρ' : HLLCEnv,
      AbsRelStep (pre ++ suf) S { Ω := { S.Ω with abs := pre ++ suf ++ [A] }, ρ := ρ' } ∧
      (∃ f'_A, ρ'.lookup? (backVar A.absId) = some f'_A ∧ IsIdentityClosureFor A f'_A) := by
  obtain ⟨hfind, hrem⟩ := State.findAbs?_of_nodup_split hS.wf_Ω.allUniqueAbs habs
  obtain ⟨b, hb⟩ := exists_freshAbsId S.Ω
  let B : RegionAbs := { absId := b, regions := [], vals := [] }
  obtain ⟨ρ₁, hr₁, hid₁, hp₁, hs₁, hb₁, ⟨f_B, hlk_B, hi_B⟩⟩ := StateRelEnv.pushEmptyAbs_hllc S b [] hb
  have hstep₁ : AbsRelStep (pre ++ suf) S { Ω := S.Ω.pushAbs B, ρ := ρ₁ } :=
    ⟨hr₁, fun _ => rfl, hid₁, hp₁, hs₁, fun C hC => hb₁ C.absId (fun hE => hb ⟨C, by rw [habs]; simp at hC; rcases hC with h | h <;> simp [h], hE⟩)⟩
  have hne_Ab : A.absId ≠ b := fun hE => hb ⟨A, List.mem_of_find?_eq_some hfind, hE⟩
  obtain ⟨ρ₂, hstep₂, hf_m⟩ := StateRelEnv.merge_pushed_to_back_hllc (A₁ := B) (hr₁.preserves_wf hS)
    hfind (hS.wf_Ω.allUniqueAbs.uniqueAbsAt A.absId) hb rfl ((hb₁ A.absId hne_Ab).trans hlk_A) hi_A hlk_B hi_B
    (fun _ _ hm => nomatch hm)
  have hA_eq : { A with vals := A.vals ++ B.vals } = A := by cases A; simp [B]
  have hΩ_eq : (S.Ω.removeAbs A.absId).pushAbs { A with vals := A.vals ++ B.vals } = { S.Ω with abs := pre ++ suf ++ [A] } :=
    State.ext (fun _ => rfl) (by simp [State.pushAbs, hrem, hA_eq])
  rw [hΩ_eq] at hstep₂; rw [hA_eq] at hf_m
  exact ⟨ρ₂, hstep₁.trans (hstep₂.mono_keep fun C hC => hrem ▸ hC), hf_m⟩

private theorem StateRelEnv.abs_perm_keep_prefix {todo : List RegionAbs} {S : EnvState}
    {keep post done : List RegionAbs}
    (hS : S.WF) (habs : S.Ω.abs = keep ++ post ++ done)
    (hperm : post.Perm todo) (hid_post : HasIdClosures post S.ρ) :
    ∃ ρ' : HLLCEnv,
      AbsRelStep (keep ++ done) S { Ω := { S.Ω with abs := keep ++ done ++ todo }, ρ := ρ' } ∧
      HasIdClosures todo ρ' := by
  induction todo generalizing S post done with
  | nil =>
    rw [List.perm_nil] at hperm; subst hperm
    have heq : { S.Ω with abs := keep ++ done ++ [] } = S.Ω :=
      State.ext (fun _ => rfl) (by simpa [List.append_assoc] using habs.symm)
    rw [heq]; exact ⟨S.ρ, .refl _ _, fun _ h => nomatch h⟩
  | cons A todo' ih =>
    obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem (hperm.mem_iff.mpr List.mem_cons_self)
    obtain ⟨f_A, hlk_A, hi_A⟩ := hid_post A (by simp)
    have habs' : S.Ω.abs = (keep ++ p₁) ++ A :: (p₂ ++ done) := by simpa [List.append_assoc] using habs
    obtain ⟨ρ₁, hstep₁, ⟨f'_A, hlk'_A, hi'_A⟩⟩ := StateRelEnv.moveAbs_at_hllc hS habs' hlk_A hi_A
    let Ω₁ : State := { S.Ω with abs := keep ++ (p₁ ++ p₂) ++ (done ++ [A]) }
    have hΩ₁_eq : { S.Ω with abs := (keep ++ p₁) ++ (p₂ ++ done) ++ [A] } = Ω₁ :=
      State.ext (fun _ => rfl) (by simp [Ω₁, List.append_assoc])
    rw [hΩ₁_eq] at hstep₁
    obtain ⟨ρ₂, hstep₂, hi_tl⟩ := ih (S := { Ω := Ω₁, ρ := ρ₁ }) (hstep₁.1.preserves_wf hS) rfl
      (((List.perm_middle.symm).trans hperm).cons_inv)
      (fun C hC => by
        obtain ⟨f, hf, hif⟩ := hid_post C (by rcases List.mem_append.mp hC with h | h <;> simp [h])
        exact ⟨f, (hstep₁.2.2.2.2.2 C (by rcases List.mem_append.mp hC with h | h <;> simp [h])).trans hf, hif⟩)
    have hfin : { Ω₁ with abs := keep ++ (done ++ [A]) ++ todo' } = { S.Ω with abs := keep ++ done ++ (A :: todo') } :=
      State.ext (fun _ => rfl) (by simp [List.append_assoc])
    rw [hfin] at hstep₂
    refine ⟨ρ₂, (hstep₁.mono_keep fun C hC => by rcases List.mem_append.mp hC with h | h <;> simp [h]).trans
        (hstep₂.mono_keep fun C hC => by rcases List.mem_append.mp hC with h | h <;> simp [h]),
      fun C hC => ?_⟩
    rcases List.mem_cons.mp hC with rfl | htl
    · exact ⟨f'_A, (hstep₂.2.2.2.2.2 C (by simp)).trans hlk'_A, hi'_A⟩
    · exact hi_tl C htl

private theorem StateRelEnv.pushAbs_to_updateAbsVals_hllc {Ω : State} {keep post : List RegionAbs}
    {A₀ A₁ : RegionAbs} {ρ : HLLCEnv} {f₁ : HLLC.Val}
    (hS : ({ Ω := Ω.pushAbs A₁, ρ := ρ } : EnvState).WF)
    (habs₀ : Ω.abs = keep ++ post) (hA₀_post : A₀ ∈ post)
    (hfresh₁ : Ω.FreshAbsId A₁.absId) (hreg₁ : A₁.regions = [])
    (hid_post : HasIdClosures post ρ)
    (hlk₁ : ρ.lookup? (backVar A₁.absId) = some f₁) (hi₁ : IsIdentityClosureFor A₁ f₁)
    (hdisj : ∀ p ∈ A₀.loansMutTyped, p.1 ∉ A₁.borrowsMutTyped.map Prod.fst) :
    ∃ (ρ' : HLLCEnv) (post' : List RegionAbs),
      (Ω.updateAbsVals A₀.absId (A₀.vals ++ A₁.vals)).abs = keep ++ post' ∧
      AbsRelStep keep { Ω := Ω.pushAbs A₁, ρ := ρ }
        { Ω := Ω.updateAbsVals A₀.absId (A₀.vals ++ A₁.vals), ρ := ρ' } ∧
      HasIdClosures post' ρ' := by
  have huniq₀ : Ω.AllUniqueAbs := hS.wf_Ω.allUniqueAbs.of_pushAbs.1
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hA₀_post
  have habs : Ω.abs = (keep ++ p₁) ++ A₀ :: p₂ := by simpa [List.append_assoc] using habs₀
  obtain ⟨hfind₀, hrem⟩ := State.findAbs?_of_nodup_split huniq₀ habs
  obtain ⟨f₀, hlk₀, hi₀⟩ := hid_post A₀ (by simp)
  let A₀' : RegionAbs := { A₀ with vals := A₀.vals ++ A₁.vals }
  obtain ⟨ρ₁, hstep₁, ⟨f_m, hlk_m, hi_m⟩⟩ := StateRelEnv.merge_pushed_to_back_hllc hS hfind₀
    (huniq₀.uniqueAbsAt A₀.absId) hfresh₁ hreg₁ hlk₀ hi₀ hlk₁ hi₁ hdisj
  let Ω_back := (Ω.removeAbs A₀.absId).pushAbs A₀'
  have habs_back : Ω_back.abs = (keep ++ p₁) ++ (p₂ ++ [A₀']) ++ [] := by
    simp [Ω_back, State.pushAbs, hrem, List.append_assoc]
  obtain ⟨ρ₂, hstep₂, hi₂⟩ := StateRelEnv.abs_perm_keep_prefix (S := { Ω := Ω_back, ρ := ρ₁ })
    (todo := A₀' :: p₂) (hstep₁.1.preserves_wf hS) habs_back (List.perm_append_singleton A₀' p₂)
    (fun C hC => by
      rcases List.mem_append.mp hC with hp₂ | hA'
      · obtain ⟨f, hf, hif⟩ := hid_post C (by simp [hp₂])
        exact ⟨f, (hstep₁.2.2.2.2.2 C (by rw [hrem]; simp [hp₂])).trans hf, hif⟩
      · obtain rfl := List.mem_singleton.mp hA'; exact ⟨f_m, hlk_m, hi_m⟩)
  have hupd_abs := State.updateAbsVals_of_nodup_split (A₀.vals ++ A₁.vals) huniq₀ habs
  have hΩ_eq : { Ω_back with abs := (keep ++ p₁) ++ [] ++ (A₀' :: p₂) } = Ω.updateAbsVals A₀.absId (A₀.vals ++ A₁.vals) :=
    State.ext (fun _ => rfl) (by simp [hupd_abs, A₀', List.append_assoc])
  rw [hΩ_eq] at hstep₂
  refine ⟨ρ₂, p₁ ++ A₀' :: p₂, by simpa [A₀', List.append_assoc] using hupd_abs,
    (hstep₁.mono_keep fun C hC => by rw [hrem]; simp [hC]).trans
      (hstep₂.mono_keep fun C hC => by simp [hC]),
    fun C hC => ?_⟩
  rcases List.mem_append.mp hC with hp₁ | htl
  · obtain ⟨f, hf, hif⟩ := hid_post C (by simp [hp₁])
    exact ⟨f, (hstep₂.2.2.2.2.2 C (by simp [hp₁])).trans ((hstep₁.2.2.2.2.2 C (by rw [hrem]; simp [hp₁])).trans hf), hif⟩
  · exact hi₂ C htl

private theorem abs_eq_of_nodup_absId {As : List RegionAbs} {A₁ A₂ : RegionAbs}
    (hnd : (As.map RegionAbs.absId).Nodup) (h₁ : A₁ ∈ As) (h₂ : A₂ ∈ As)
    (heq : A₁.absId = A₂.absId) : A₁ = A₂ := by
  induction As with
  | nil => cases h₁
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnd.1 ⟨A₂, h₂', heq.symm⟩)
    · exact False.elim (hnd.1 ⟨A₁, h₁', heq⟩)
    · exact ih hnd.2 h₁' h₂'

private theorem StateRelEnv.absorb_head_abs_hllc {Ω : State} {keep post : List RegionAbs}
    {A₀ A₁ : RegionAbs} {As_todo : List RegionAbs} {vals' : List Val} {ρ : HLLCEnv}
    (hS : ({ Ω := Ω.pushAbsList (A₁ :: As_todo), ρ := ρ } : EnvState).WF)
    (habs₀ : Ω.abs = keep ++ post) (hA₀_post : A₀ ∈ post)
    (hreg₁ : A₁.regions = []) (hperm : (A₀.vals ++ A₁.vals).Perm vals')
    (hid : HasIdClosures (post ++ A₁ :: As_todo) ρ)
    (hlmt : ({ A₀ with vals := vals' } : RegionAbs).loansMutTyped = ({ A₀ with vals := A₀.vals ++ A₁.vals } : RegionAbs).loansMutTyped)
    (hbmt : ({ A₀ with vals := vals' } : RegionAbs).borrowsMutTyped = ({ A₀ with vals := A₀.vals ++ A₁.vals } : RegionAbs).borrowsMutTyped)
    (hdisj : ∀ p ∈ A₀.loansMutTyped, p.1 ∉ A₁.borrowsMutTyped.map Prod.fst) :
    ∃ (ρ' : HLLCEnv) (post' : List RegionAbs),
      ((Ω.updateAbsVals A₀.absId vals').pushAbsList As_todo).abs = keep ++ post' ∧
      AbsRelStep keep { Ω := Ω.pushAbsList (A₁ :: As_todo), ρ := ρ }
        { Ω := (Ω.updateAbsVals A₀.absId vals').pushAbsList As_todo, ρ := ρ' } ∧
      HasIdClosures post' ρ' := by
  have huniq : (Ω.pushAbsList (A₁ :: As_todo)).AllUniqueAbs := hS.wf_Ω.allUniqueAbs
  have huniq₀ : Ω.AllUniqueAbs := by
    simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq; exact huniq.1
  obtain ⟨p₁, p₂, hp_eq⟩ := List.append_of_mem hA₀_post
  obtain ⟨hA₀, _⟩ := State.findAbs?_of_nodup_split (pre := keep ++ p₁) (suf := p₂) (A := A₀) huniq₀
    (by rw [habs₀, hp_eq, List.append_assoc])
  obtain ⟨f₁, hlk₁, hi₁⟩ := hid A₁ (by simp)
  obtain ⟨ρ₁, hstep₁, ⟨f'₁, hlk'₁, hi'₁⟩⟩ := StateRelEnv.moveAbs_at_hllc
    (S := { Ω := Ω.pushAbsList (A₁ :: As_todo), ρ := ρ }) (pre := Ω.abs) (suf := As_todo) hS rfl hlk₁ hi₁
  have hΩ₁_eq : { (Ω.pushAbsList (A₁ :: As_todo)) with abs := Ω.abs ++ As_todo ++ [A₁] } = (Ω.pushAbsList As_todo).pushAbs A₁ :=
    State.ext (fun _ => rfl) (by simp [State.pushAbsList, State.pushAbs, List.append_assoc])
  rw [hΩ₁_eq] at hstep₁
  have hS₁ := hstep₁.1.preserves_wf hS
  obtain ⟨huniq_todo, hfresh₁⟩ := hS₁.wf_Ω.allUniqueAbs.of_pushAbs
  obtain ⟨ρ₂, post₂, habs₂, hstep₂, hi₂⟩ := StateRelEnv.pushAbs_to_updateAbsVals_hllc hS₁
    (keep := keep) (post := post ++ As_todo) (by simp [State.pushAbsList, habs₀, List.append_assoc])
    (List.mem_append_left _ hA₀_post) hfresh₁ hreg₁
    (fun C hC => by
      obtain ⟨f, hf, hif⟩ := hid C (by rcases List.mem_append.mp hC with h | h <;> simp [h])
      exact ⟨f, (hstep₁.2.2.2.2.2 C (by rw [habs₀]; rcases List.mem_append.mp hC with h | h <;> simp [h])).trans hf, hif⟩)
    hlk'₁ hi'₁ hdisj
  let A₀_m : RegionAbs := { A₀ with vals := A₀.vals ++ A₁.vals }
  let Ω_upd := (Ω.pushAbsList As_todo).updateAbsVals A₀.absId (A₀.vals ++ A₁.vals)
  have hS₂ := hstep₂.1.preserves_wf hS₁
  have hfind_m : Ω_upd.findAbs? A₀_m.absId = some A₀_m :=
    State.findAbs?_updateAbsVals_self (State.findAbs?_pushAbsList_of_some hA₀ As_todo) _
  have hnot_keep : A₀.absId ∉ keep.map RegionAbs.absId := by
    have hnd : ((keep ++ post).map RegionAbs.absId).Nodup := habs₀ ▸ huniq₀
    rw [List.map_append, List.nodup_append] at hnd
    exact fun hm => hnd.2.2 _ hm _ (List.mem_map_of_mem hA₀_post) rfl
  have hA₀_m_post₂ : A₀_m ∈ post₂ := by
    rcases List.mem_append.mp (habs₂ ▸ List.mem_of_find?_eq_some hfind_m) with hk | hp
    · exact False.elim (hnot_keep (List.mem_map.mpr ⟨A₀_m, hk, rfl⟩))
    · exact hp
  obtain ⟨f_m, hlk_m, hi_m⟩ := hi₂ A₀_m hA₀_m_post₂
  obtain ⟨f'_m, hlk'_m, hi'_m⟩ := absPerm_idClosure_hllc hS₂.no_tmp hlk_m hi_m hlmt hbmt
    (hS₂.wf_Ω.nodup_loansMutTyped (List.mem_of_find?_eq_some hfind_m))
    (hS₂.wf_Ω.nodup_borrowsMutTyped (List.mem_of_find?_eq_some hfind_m))
  have hs₃ := StateRelEnv.absPerm (S_l := { Ω := Ω_upd, ρ := ρ₂ }) hfind_m hperm
    (hS₂.wf_Ω.allUniqueAbs.uniqueAbsAt A₀_m.absId)
  dsimp only [EnvState.permAbsVals, EnvState.stepTo, Ω_upd, A₀_m] at hs₃
  rw [State.updateAbsVals_updateAbsVals, State.updateAbsVals_pushAbsList_of_some vals' hA₀ huniq_todo] at hs₃
  have hkeep_map : keep.map (fun (B : RegionAbs) => if B.absId == A₀.absId then { B with vals := vals' } else B) = keep :=
    (List.map_congr_left (g := id) fun B hB => by
      simp [beq_false_of_ne (fun hE => hnot_keep (List.mem_map.mpr ⟨B, hB, hE⟩))]).trans (List.map_id keep)
  have habs₃ : ((Ω.updateAbsVals A₀.absId vals').pushAbsList As_todo).abs =
      keep ++ post₂.map (fun (B : RegionAbs) => if B.absId == A₀.absId then { B with vals := vals' } else B) := by
    have hu : Ω_upd.updateAbsVals A₀.absId vals' = (Ω.updateAbsVals A₀.absId vals').pushAbsList As_todo := by
      dsimp [Ω_upd]; rw [State.updateAbsVals_updateAbsVals, State.updateAbsVals_pushAbsList_of_some vals' hA₀ huniq_todo]
    rw [← hu]; dsimp only [State.updateAbsVals]; rw [habs₂, List.map_append, hkeep_map]
  refine ⟨_, _, habs₃,
    ((hstep₁.mono_keep fun C hC => by simp [habs₀, hC]).trans hstep₂).trans
      ⟨hs₃, fun _ => rfl, fun id _ => by dsimp [applyAbsPermHLLC]; simp [identToHLLC_ne_backVar id],
       fun _ => by dsimp [applyAbsPermHLLC]; simp [progVar_ne_backVar],
       fun _ => by dsimp [applyAbsPermHLLC]; simp [symVar_ne_backVar],
       fun B hB => by
         dsimp [applyAbsPermHLLC]
         simp [mt backVar_inj.mp (fun hE => hnot_keep (List.mem_map.mpr ⟨B, hB, hE⟩))]⟩,
    fun C' hC' => ?_⟩
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
  by_cases hE : C.absId == A₀.absId
  · have hCA : C = A₀_m := abs_eq_of_nodup_absId (habs₂ ▸ hS₂.wf_Ω.allUniqueAbs)
      (List.mem_append_right _ hC) (habs₂ ▸ List.mem_of_find?_eq_some hfind_m) (eq_of_beq hE)
    subst hCA; simp only [hE, ↓reduceIte]
    exact ⟨f'_m, hlk'_m, by simpa [A₀_m] using hi'_m⟩
  · simp only [Bool.not_eq_true] at hE
    simp only [hE, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, hf, hif⟩ := hi₂ C hC
    have hne : backVar C.absId ≠ backVar A₀.absId :=
      mt backVar_inj.mp (fun hc => by rw [hc, beq_self_eq_true] at hE; cases hE)
    exact ⟨f, by dsimp [applyAbsPermHLLC]; simp [hne, hf], hif⟩

private theorem StateRelEnv.absorb_head_into_mkRegionAbsList_hllc {Ω : State}
    {keep mid_pre mid_suf : List RegionAbs} {ps : List (AbsId × RegionVar)}
    {regs : RegionVar → List RegionVar} {f : RegionVar → List Val} {ρ₀ : RegionVar}
    {A₁ : RegionAbs} {As_todo : List RegionAbs} {vals' : List Val} {ρ : HLLCEnv}
    (hS : ({ Ω := Ω.pushAbsList (A₁ :: As_todo), ρ := ρ } : EnvState).WF)
    (habs : Ω.abs = keep ++ (mid_pre ++ mkRegionAbsList ps regs f ++ mid_suf))
    (hnodup_reg : (ps.map Prod.snd).Nodup) (hρ : ρ₀ ∈ ps.map Prod.snd)
    (hreg₁ : A₁.regions = []) (hperm : (f ρ₀ ++ A₁.vals).Perm vals')
    (hid : HasIdClosures ((mid_pre ++ mkRegionAbsList ps regs f ++ mid_suf) ++ A₁ :: As_todo) ρ)
    (hlmt : vals'.flatMap Val.activeLoansMutTyped = (f ρ₀ ++ A₁.vals).flatMap Val.activeLoansMutTyped)
    (hbmt : vals'.flatMap Val.activeBorrowsMutTyped = (f ρ₀ ++ A₁.vals).flatMap Val.activeBorrowsMutTyped)
    (hdisj : ∀ p ∈ (f ρ₀).flatMap Val.activeLoansMutTyped, p.1 ∉ (A₁.vals.flatMap Val.activeBorrowsMutTyped).map Prod.fst) :
    let mid' := mid_pre ++ mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ₀ then vals' else f ρ') ++ mid_suf
    ∃ ρ' : HLLCEnv,
      AbsRelStep keep { Ω := Ω.pushAbsList (A₁ :: As_todo), ρ := ρ }
        { Ω := { Ω with abs := keep ++ mid' }.pushAbsList As_todo, ρ := ρ' } ∧
      HasIdClosures (mid' ++ As_todo) ρ' := by
  have huniq : (Ω.pushAbsList (A₁ :: As_todo)).AllUniqueAbs := hS.wf_Ω.allUniqueAbs
  have huniq₀ : Ω.AllUniqueAbs := by
    simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq; exact huniq.1
  have huniq_abs : (((keep ++ mid_pre) ++ mkRegionAbsList ps regs f ++ mid_suf).map RegionAbs.absId).Nodup := by
    simpa [State.AllUniqueAbs, habs, List.append_assoc] using huniq₀
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at huniq_abs
  have huniq_mid : ((mkRegionAbsList ps regs f).map RegionAbs.absId).Nodup := huniq_abs.1.2.1
  have hnodup_id : (ps.map Prod.fst).Nodup := by simpa [mkRegionAbsList, List.map_map, Function.comp_def] using huniq_mid
  obtain ⟨id_ρ, hmem, hmap⟩ := mkRegionAbsList_mem_and_map (regs := regs) (f := f) vals' hnodup_id hnodup_reg hρ
  let A₀ : RegionAbs := { absId := id_ρ, regions := regs ρ₀, vals := f ρ₀ }
  obtain ⟨m₁, m₂, hm⟩ := List.append_of_mem hmem
  have hupd_split := State.updateAbsVals_of_nodup_split (A := A₀) vals' huniq₀
    (pre := keep ++ mid_pre ++ m₁) (suf := m₂ ++ mid_suf) (by simp [habs, hm, A₀, List.append_assoc])
  have hm_eq : m₁ ++ { A₀ with vals := vals' } :: m₂ = mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ₀ then vals' else f ρ') :=
    (State.updateAbsVals_of_nodup_split (Ω := { Ω with abs := mkRegionAbsList ps regs f }) vals' huniq_mid hm).symm.trans hmap
  have hΩ_eq : Ω.updateAbsVals id_ρ vals' =
      { Ω with abs := keep ++ (mid_pre ++ mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ₀ then vals' else f ρ') ++ mid_suf) } :=
    State.ext (fun _ => rfl) (by
      rw [hupd_split]
      have ha : (keep ++ mid_pre ++ m₁) ++ { A₀ with vals := vals' } :: (m₂ ++ mid_suf) =
          keep ++ (mid_pre ++ (m₁ ++ { A₀ with vals := vals' } :: m₂) ++ mid_suf) := by simp [List.append_assoc]
      rw [ha, hm_eq])
  obtain ⟨ρ', post', habs₃, hstep, hi'⟩ := StateRelEnv.absorb_head_abs_hllc (A₀ := A₀) hS habs
    (List.mem_append_left _ (List.mem_append_right _ hmem)) hreg₁ hperm hid
    (by simpa [RegionAbs.loansMutTyped] using hlmt) (by simpa [RegionAbs.borrowsMutTyped] using hbmt)
    (by simpa [RegionAbs.loansMutTyped, RegionAbs.borrowsMutTyped] using hdisj)
  rw [hΩ_eq] at habs₃ hstep
  have hpost_eq : post' = (mid_pre ++ mkRegionAbsList ps regs (fun ρ' => if ρ' == ρ₀ then vals' else f ρ') ++ mid_suf) ++ As_todo :=
    List.append_cancel_left (habs₃.symm.trans (by simp [State.pushAbsList, List.append_assoc]))
  exact ⟨ρ', hstep, hpost_eq ▸ hi'⟩

private theorem AbsDelta.no_loans_borrows {regions : List RegionVar}
    {r e o : RegionVar → List Val} {As_all : List RegionAbs} (d : AbsDelta regions r e o As_all) :
    ∀ ρ, (e ρ).flatMap Val.activeLoansMutTyped = [] ∧ (o ρ).flatMap Val.activeBorrowsMutTyped = [] := by
  induction d with
  | empty => intro _; exact ⟨rfl, rfl⟩
  | @single ρ₀ _ _ _ _ _ _ _ _ hv_ext hv_out => intro ρ; by_cases h : ρ == ρ₀ <;> simp [h, hv_ext, hv_out]
  | append _ _ ih₀ ih₁ => intro ρ; simp [List.flatMap_append, (ih₀ ρ).1, (ih₁ ρ).1, (ih₀ ρ).2, (ih₁ ρ).2]

private theorem AbsDelta.absorb_aux_hllc {regions : List RegionVar}
    {r e o : RegionVar → List Val} {As_all : List RegionAbs} (d : AbsDelta regions r e o As_all)
    {Ω_base : State} {rebPs inPs : List (AbsId × RegionVar)}
    (hreb_reg : rebPs.map Prod.snd = regions) (hin_reg : inPs.map Prod.snd = regions) (hnodup_reg : regions.Nodup)
    (r_pre e_pre o_pre : RegionVar → List Val) (As_todo : List RegionAbs) {ρ : HLLCEnv}
    (hS : ({ Ω := (((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_pre)).pushAbsList
      (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ'))).pushAbsList (As_all ++ As_todo)), ρ := ρ } : EnvState).WF)
    (hid : HasIdClosures ((mkRegionAbsList rebPs (fun _ => []) r_pre ++
      mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ')) ++ (As_all ++ As_todo)) ρ)
    (he_pre : ∀ ρ', (e_pre ρ').flatMap Val.activeLoansMutTyped = [])
    (ho_pre : ∀ ρ', (o_pre ρ').flatMap Val.activeBorrowsMutTyped = [])
    (hdisj_r : ∀ ρ' p, p ∈ (r_pre ρ' ++ r ρ').flatMap Val.activeLoansMutTyped →
      p.1 ∉ ((r_pre ρ' ++ r ρ').flatMap Val.activeBorrowsMutTyped).map Prod.fst)
    (hdisj_eo : ∀ ρ' p, p ∈ (o_pre ρ' ++ o ρ').flatMap Val.activeLoansMutTyped →
      p.1 ∉ ((e_pre ρ' ++ e ρ').flatMap Val.activeBorrowsMutTyped).map Prod.fst) :
    ∃ ρ' : HLLCEnv,
      AbsRelStep Ω_base.abs
        { Ω := (((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_pre)).pushAbsList
            (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ'))).pushAbsList (As_all ++ As_todo)), ρ := ρ }
        { Ω := (((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) (fun ρ' => r_pre ρ' ++ r ρ'))).pushAbsList
            (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => (e_pre ρ' ++ e ρ') ++ (o_pre ρ' ++ o ρ')))).pushAbsList As_todo), ρ := ρ' } ∧
      HasIdClosures ((mkRegionAbsList rebPs (fun _ => []) (fun ρ' => r_pre ρ' ++ r ρ') ++
        mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => (e_pre ρ' ++ e ρ') ++ (o_pre ρ' ++ o ρ'))) ++ As_todo) ρ' := by
  induction d generalizing r_pre e_pre o_pre As_todo ρ with
  | empty => simp only [List.append_nil, List.nil_append] at hS hid ⊢; exact ⟨ρ, .refl _ _, hid⟩
  | @single ρ₀ hρ₀ A_r A_io v_ext v_out hr hio hvals_io hv_ext hv_out =>
    let r_next : RegionVar → List Val := fun ρ' => r_pre ρ' ++ if ρ' == ρ₀ then A_r.vals else []
    obtain ⟨ρ₁, hstep₁, hi₁⟩ := StateRelEnv.absorb_head_into_mkRegionAbsList_hllc
      (keep := Ω_base.abs) (mid_pre := [])
      (mid_suf := mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ'))
      (ps := rebPs) (regs := fun _ => []) (f := r_pre) (vals' := r_pre ρ₀ ++ A_r.vals)
      (As_todo := A_io :: As_todo) hS (by simp [State.pushAbsList, List.append_assoc])
      (hreb_reg.symm ▸ hnodup_reg) (hreb_reg.symm ▸ hρ₀) hr (List.Perm.refl _)
      (by simpa [List.append_assoc] using hid) rfl rfl
      (fun p hp hm => hdisj_r ρ₀ p (by simp [List.flatMap_append, hp]) (by simp [List.flatMap_append, hm]))
    have hr_eq : (fun ρ' => if ρ' == ρ₀ then r_pre ρ₀ ++ A_r.vals else r_pre ρ') = r_next := by
      funext ρ'; by_cases h : ρ' = ρ₀ <;> simp [h, r_next]
    let Ω₁ := (Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_next)).pushAbsList
      (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ'))
    have hΩ₁_eq : { ((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_pre)).pushAbsList
        (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ'))) with
        abs := Ω_base.abs ++ ([] ++ mkRegionAbsList rebPs (fun _ => [])
          (fun ρ' => if ρ' == ρ₀ then r_pre ρ₀ ++ A_r.vals else r_pre ρ') ++
          mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e_pre ρ' ++ o_pre ρ')) } = Ω₁ :=
      State.ext (fun _ => rfl) (by rw [hr_eq]; simp [Ω₁, State.pushAbsList, List.append_assoc])
    rw [hΩ₁_eq] at hstep₁; rw [hr_eq] at hi₁
    obtain ⟨ρ₂, hstep₂, hi₂⟩ := StateRelEnv.absorb_head_into_mkRegionAbsList_hllc
      (keep := Ω_base.abs) (mid_pre := mkRegionAbsList rebPs (fun _ => []) r_next) (mid_suf := [])
      (ps := inPs) (regs := fun ρ' => [ρ']) (f := fun ρ' => e_pre ρ' ++ o_pre ρ')
      (As_todo := As_todo) (vals' := (e_pre ρ₀ ++ v_ext) ++ (o_pre ρ₀ ++ v_out))
      (hstep₁.1.preserves_wf hS) (by simp [Ω₁, State.pushAbsList, List.append_assoc])
      (hin_reg.symm ▸ hnodup_reg) (hin_reg.symm ▸ hρ₀) hio
      (hvals_io ▸ List.perm_interleave (e_pre ρ₀) (o_pre ρ₀) v_ext v_out)
      (by simpa [List.append_assoc] using hi₁)
      (by simp [hvals_io, List.flatMap_append, he_pre ρ₀, hv_ext])
      (by simp [hvals_io, List.flatMap_append, ho_pre ρ₀, hv_out])
      (fun p hp hm => by
        simp [List.flatMap_append, he_pre ρ₀] at hp; simp [hvals_io, List.flatMap_append, hv_out] at hm
        exact hdisj_eo ρ₀ p (by simp [List.flatMap_append, hp]) (by simp [List.flatMap_append, hm]))
    have hio_eq : (fun ρ' => if ρ' == ρ₀ then (e_pre ρ₀ ++ v_ext) ++ (o_pre ρ₀ ++ v_out) else e_pre ρ' ++ o_pre ρ') =
        (fun ρ' => (e_pre ρ' ++ if ρ' == ρ₀ then v_ext else []) ++ (o_pre ρ' ++ if ρ' == ρ₀ then v_out else [])) := by
      funext ρ'; by_cases h : ρ' = ρ₀ <;> simp [h]
    have hΩ₂_eq : { Ω₁ with abs := Ω_base.abs ++ (mkRegionAbsList rebPs (fun _ => []) r_next ++
        mkRegionAbsList inPs (fun ρ' => [ρ'])
          (fun ρ' => if ρ' == ρ₀ then (e_pre ρ₀ ++ v_ext) ++ (o_pre ρ₀ ++ v_out) else e_pre ρ' ++ o_pre ρ') ++ []) } =
        (Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r_next)).pushAbsList
          (mkRegionAbsList inPs (fun ρ' => [ρ'])
            (fun ρ' => (e_pre ρ' ++ if ρ' == ρ₀ then v_ext else []) ++ (o_pre ρ' ++ if ρ' == ρ₀ then v_out else []))) :=
      State.ext (fun _ => rfl) (by rw [hio_eq]; simp [State.pushAbsList, List.append_assoc])
    rw [hΩ₂_eq] at hstep₂; rw [hio_eq] at hi₂
    exact ⟨ρ₂, hstep₁.trans hstep₂, by simpa [r_next, List.append_assoc] using hi₂⟩
  | @append r₀ r₁ e₀ e₁ o₀ o₁ As₀ As₁ d₀ d₁ ih₀ ih₁ =>
    rw [List.append_assoc As₀ As₁ As_todo] at hS hid ⊢
    obtain ⟨ρ₁, hstep₀, hi₀⟩ := ih₀ r_pre e_pre o_pre (As₁ ++ As_todo) hS hid he_pre ho_pre
      (fun ρ' p hp hm => hdisj_r ρ' p (by simp only [List.flatMap_append, List.mem_append] at hp ⊢; rcases hp with h | h <;> simp [h])
        (by simp only [List.flatMap_append, List.map_append, List.mem_append] at hm ⊢; rcases hm with h | h <;> simp [h]))
      (fun ρ' p hp hm => hdisj_eo ρ' p (by simp only [List.flatMap_append, List.mem_append] at hp ⊢; rcases hp with h | h <;> simp [h])
        (by simp only [List.flatMap_append, List.map_append, List.mem_append] at hm ⊢; rcases hm with h | h <;> simp [h]))
    obtain ⟨ρ₂, hstep₁, hi₁⟩ := ih₁ (fun ρ' => r_pre ρ' ++ r₀ ρ') (fun ρ' => e_pre ρ' ++ e₀ ρ') (fun ρ' => o_pre ρ' ++ o₀ ρ')
      As_todo (hstep₀.1.preserves_wf hS) hi₀
      (fun ρ' => by simp [List.flatMap_append, he_pre ρ', (d₀.no_loans_borrows ρ').1])
      (fun ρ' => by simp [List.flatMap_append, ho_pre ρ', (d₀.no_loans_borrows ρ').2])
      (fun ρ' p hp hm => hdisj_r ρ' p (by simpa [List.append_assoc] using hp) (by simpa [List.append_assoc] using hm))
      (fun ρ' p hp hm => hdisj_eo ρ' p (by simpa [List.append_assoc] using hp) (by simpa [List.append_assoc] using hm))
    simp only [List.append_assoc] at hstep₀ hstep₁ hi₁ ⊢
    exact ⟨ρ₂, hstep₀.trans hstep₁, hi₁⟩

theorem AbsDelta.absorb_env {regions : List RegionVar}
    {r e o : RegionVar → List Val} {As_all : List RegionAbs} (d : AbsDelta regions r e o As_all)
    {Ω_base : State} {rebPs inPs : List (AbsId × RegionVar)} {ρ : HLLCEnv}
    (hreb_reg : rebPs.map Prod.snd = regions) (hin_reg : inPs.map Prod.snd = regions) (hnodup_reg : regions.Nodup)
    (hS : ({ Ω := Ω_base.pushAbsList As_all, ρ := ρ } : EnvState).WF)
    (huniq : (((Ω_base.pushAbsList As_all).pushAbsList
      (mkRegionAbsList rebPs (fun _ => []) (fun _ => []))).pushAbsList
      (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun _ => []))).AllUniqueAbs)
    (hid_all : HasIdClosures As_all ρ)
    (hdisj_r : ∀ ρ' p, p ∈ (r ρ').flatMap Val.activeLoansMutTyped →
      p.1 ∉ ((r ρ').flatMap Val.activeBorrowsMutTyped).map Prod.fst)
    (hdisj_eo : ∀ ρ' p, p ∈ (o ρ').flatMap Val.activeLoansMutTyped →
      p.1 ∉ ((e ρ').flatMap Val.activeBorrowsMutTyped).map Prod.fst) :
    ∃ ρ' : HLLCEnv,
      AbsRelStep Ω_base.abs { Ω := Ω_base.pushAbsList As_all, ρ := ρ }
        { Ω := (Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) r)).pushAbsList
            (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e ρ' ++ o ρ')), ρ := ρ' } ∧
      HasIdClosures (mkRegionAbsList rebPs (fun _ => []) r ++
        mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => e ρ' ++ o ρ')) ρ' := by
  let As_reb₀ := mkRegionAbsList rebPs (fun _ => []) (fun _ => [])
  let As_in₀ := mkRegionAbsList inPs (fun ρ' => [ρ']) (fun _ => [])
  have huniq_reb : ((Ω_base.pushAbsList As_all).pushAbsList As_reb₀).AllUniqueAbs := by
    simp only [State.AllUniqueAbs, State.pushAbsList, List.map_append, List.nodup_append] at huniq ⊢; exact huniq.1
  obtain ⟨ρ₁, hs₁, hi₁⟩ := StateRelEnv.pushEmptyAbsList_hllc { Ω := Ω_base.pushAbsList As_all, ρ := ρ }
    rebPs (fun _ => []) huniq_reb
  obtain ⟨ρ₂, hs₂, hi₂⟩ := StateRelEnv.pushEmptyAbsList_hllc
    { Ω := (Ω_base.pushAbsList As_all).pushAbsList As_reb₀, ρ := ρ₁ } inPs (fun ρ' => [ρ']) huniq
  dsimp only at hs₁ hs₂
  have hi_pushed : HasIdClosures ((As_all ++ As_reb₀) ++ As_in₀) ρ₂ := fun C hC => by
    rcases List.mem_append.mp hC with h₁ | h₂
    · rcases List.mem_append.mp h₁ with h₀ | hr₀
      · obtain ⟨f, hf, hif⟩ := hid_all C h₀
        exact ⟨f, (hs₂.2.2.2.2.2 C (by simp [State.pushAbsList, h₀])).trans
          ((hs₁.2.2.2.2.2 C (by simp [State.pushAbsList, h₀])).trans hf), hif⟩
      · obtain ⟨f, hf, hif⟩ := hi₁ C hr₀
        exact ⟨f, (hs₂.2.2.2.2.2 C (by simp [State.pushAbsList, hr₀])).trans hf, hif⟩
    · exact hi₂ C h₂
  obtain ⟨ρ₃, hs₃, hi₃⟩ := StateRelEnv.abs_perm_keep_prefix
    (S := { Ω := ((Ω_base.pushAbsList As_all).pushAbsList As_reb₀).pushAbsList As_in₀, ρ := ρ₂ })
    (keep := Ω_base.abs) (post := (As_all ++ As_reb₀) ++ As_in₀) (done := []) (todo := (As_reb₀ ++ As_in₀) ++ As_all)
    (hs₂.1.preserves_wf (hs₁.1.preserves_wf hS)) (by simp [State.pushAbsList, List.append_assoc])
    (by rw [List.append_assoc]; exact List.perm_append_comm) hi_pushed
  have hΩ₃_eq : { (((Ω_base.pushAbsList As_all).pushAbsList As_reb₀).pushAbsList As_in₀) with
      abs := Ω_base.abs ++ [] ++ ((As_reb₀ ++ As_in₀) ++ As_all) } =
      (((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) (fun _ => []))).pushAbsList
        (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun ρ' => [] ++ []))).pushAbsList (As_all ++ [])) :=
    State.ext (fun _ => rfl) (by simp [State.pushAbsList, As_reb₀, As_in₀, List.append_assoc])
  rw [hΩ₃_eq] at hs₃
  obtain ⟨ρ₄, hs₄, hi₄⟩ := d.absorb_aux_hllc (Ω_base := Ω_base) (rebPs := rebPs) (inPs := inPs)
    hreb_reg hin_reg hnodup_reg
    (fun _ => []) (fun _ => []) (fun _ => []) [] (hs₃.1.preserves_wf (hs₂.1.preserves_wf (hs₁.1.preserves_wf hS)))
    (by simpa [As_reb₀, As_in₀, List.append_assoc] using hi₃) (fun _ => rfl) (fun _ => rfl)
    (by simpa using hdisj_r) (by simpa using hdisj_eo)
  have hs₃' : AbsRelStep Ω_base.abs { Ω := ((Ω_base.pushAbsList As_all).pushAbsList As_reb₀).pushAbsList As_in₀, ρ := ρ₂ }
      { Ω := ((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) (fun _ => []))).pushAbsList
        (mkRegionAbsList inPs (fun ρ' => [ρ']) (fun _ => []))).pushAbsList As_all, ρ := ρ₃ } := by
    simpa [List.nil_append, List.append_nil, State.pushAbsList_nil] using hs₃
  simp only [List.nil_append, List.append_nil, State.pushAbsList_nil] at hs₄ hi₄
  exact ⟨ρ₄, (((hs₁.mono_keep fun C hC => List.mem_append_left _ hC).trans
    (hs₂.mono_keep fun C hC => List.mem_append_left _ (List.mem_append_left _ hC))).trans hs₃').trans hs₄, hi₄⟩

/-! ## Section 4A: `progFirstOrder_of_borrowChecksHLLC` & Frame `backVar` Preservation -/

theorem progFirstOrder_of_forall₂_borrowChecksHLLC {prog₀ : Prog} {prog_hllc₀ : HLLC.Prog}
    {fds : Prog} {fds_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog₀ prog_hllc₀) fds fds_hllc) :
    ∀ fd_hllc ∈ fds_hllc,
      (∀ p ∈ fd_hllc.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd_hllc.retTy = Bool.true := by
  induction hbc with
  | nil => nofun
  | cons hhd _ ih =>
    intro fd_hllc hmem; rcases List.mem_cons.mp hmem with rfl | htl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hparams, hret, _⟩ := hhd
      refine ⟨fun p hp => ?_, hret ▸ eraseReturnTy_firstOrder _⟩
      rw [hparams] at hp; obtain ⟨⟨_, τ⟩, _, rfl⟩ := List.mem_map.mp hp; exact eraseTySharp_hasNoFn τ
    · exact ih fd_hllc htl

private theorem flatMap_set_length {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (idx : Nat) (v₀ w : α), xs[idx]? = some v₀ →
      ((xs.set idx w).flatMap f).length + (f v₀).length = (xs.flatMap f).length + (f w).length
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, v₀, w, h => by simp at h; subst h; simp [List.flatMap_cons]; omega
  | x :: xs, idx + 1, v₀, w, h => by
    have ih := flatMap_set_length f xs idx v₀ w (by simpa using h)
    simp only [List.set_cons_succ, List.flatMap_cons, List.length_append]; omega

private theorem findAbs?_loansMutTyped_of_update {Ω Ω' : State} {h : Hole} {v₀ w : Val} {a : AbsId} {A' : RegionAbs}
    (hlook : Ω.lookup h = some v₀) (hupd : Ω.update h w = some Ω') (hfind' : Ω'.findAbs? a = some A') :
    ∃ A, Ω.findAbs? a = some A ∧
      ((h.absId? ≠ some a ∧ A' = A) ∨
       (h.absId? = some a ∧ A'.loansMutTyped.length + v₀.activeLoansMutTyped.length =
         A.loansMutTyped.length + w.activeLoansMutTyped.length)) := by
  induction h generalizing v₀ w Ω' with
  | id i => simp only [State.update, Option.some.injEq] at hupd; subst hupd; exact ⟨A', hfind', .inl ⟨nofun, rfl⟩⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hfa : Ω.findAbs? absId <;> simp only [hfa, reduceCtorEq] at hlook hupd; rename_i A₀
    split at hupd <;> simp only [Option.some.injEq, reduceCtorEq] at hupd; subst hupd
    by_cases heq : a = absId
    · subst heq; rw [findAbs?_updateAbsVals_eq hfa] at hfind'; injection hfind' with hAA; subst hAA
      exact ⟨A₀, hfa, .inr ⟨rfl, flatMap_set_length Val.activeLoansMutTyped A₀.vals idx v₀ w hlook⟩⟩
    · have hne : (Ω.updateAbsVals absId (A₀.vals.set idx w)).findAbs? a = Ω.findAbs? a := by
        simp only [State.findAbs?, State.updateAbsVals]
        induction Ω.abs with
        | nil => rfl
        | cons B Bs ih =>
          simp only [List.map_cons]
          by_cases hBa : B.absId == a
          · have hBi : (B.absId == absId) = Bool.false := beq_false_of_ne fun hE => heq ((beq_iff_eq.mp hBa).symm.trans hE)
            simp only [hBi, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hBa]
          · simp only [Bool.not_eq_true] at hBa
            by_cases hBi : B.absId == absId <;>
              simp only [hBi, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hBa] <;> exact ih
      rw [hne] at hfind'; exact ⟨A', hfind', .inl ⟨fun hE => heq (Option.some.inj hE).symm, rfl⟩⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, State.update, Hole.absId?] at hlook hupd ⊢ <;>
      (split at hlook <;> try contradiction) <;> rename_i hl <;> simp only [hl] at hupd <;>
      simp only [Option.some.injEq] at hlook <;> subst hlook <;>
      obtain ⟨A, hf, hcase⟩ := ih hl hupd hfind' <;> refine ⟨A, hf, hcase.imp id fun ⟨ha, hlen⟩ => ⟨ha, ?_⟩⟩ <;>
      simp only [Val.activeLoansMutTyped, List.length_append] at hlen <;> omega

private theorem activeLoansMutTyped_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) :
    v.activeLoansMutTyped = [] := by
  induction v <;> simp_all [Val.canEndMutBor, Val.activeLoansMutTyped]

private theorem lookup_of_abs_eq {Ω₀ Ω₁ : State} (hab : Ω₁.abs = Ω₀.abs) {h : Hole} {a : AbsId}
    (ha : h.absId? = some a) : Ω₁.lookup h = Ω₀.lookup h := by
  induction h with
  | id _ => cases ha
  | abs absId idx => simp [State.lookup, State.findAbs?, hab]
  | step h δ ih => cases δ <;> dsimp only [State.lookup] <;> rw [ih ha]

private theorem absId?_of_insideAbs {h : Hole} (hin : h.insideAbs = Bool.true) : ∃ a, h.absId? = some a := by
  induction h with | id _ => cases hin | abs b _ => exact ⟨b, rfl⟩ | step _ _ ih => exact ih hin

private theorem absId?_of_root_abs {h : Hole} {a : AbsId} {idx : Nat} (hr : h.root = .abs a idx) : h.absId? = some a := by
  induction h with
  | id _ => cases hr
  | abs _ _ => injection hr with he _; exact congrArg some he
  | step _ _ ih => exact ih hr

theorem ReorgEnv.findAbs?_loans_and_backVar {m : SymMode} {S S' : EnvState} (h : ReorgEnv m S S')
    {a : AbsId} {A' : RegionAbs} (hfind' : S'.Ω.findAbs? a = some A') :
    ∃ A, S.Ω.findAbs? a = some A ∧ A'.loansMutTyped.length ≤ A.loansMutTyped.length ∧
      (A'.loansMutTyped.length = A.loansMutTyped.length → S'.ρ.lookup? (backVar a) = S.ρ.lookup? (backVar a)) := by
  induction h generalizing A' with
  | none => exact ⟨A', hfind', Nat.le_refl _, fun _ => rfl⟩
  | seq h₁ h₂ ih₁ ih₂ =>
    obtain ⟨A₁, hf₁, hle₂, heq₂⟩ := ih₂ hfind'; obtain ⟨A₀, hf₀, hle₁, heq₁⟩ := ih₁ hf₁
    exact ⟨A₀, hf₀, Nat.le_trans hle₂ hle₁, fun he => (heq₂ (by omega)).trans (heq₁ (by omega))⟩
  | endSharedReservedBorrow _ _ _ hnotInAbs _ hupd =>
    have hab := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
    exact ⟨A', by simpa [EnvState.stepTo, State.findAbs?, hab] using hfind', Nat.le_refl _, fun _ => rfl⟩
  | activateReserved _ _ hloanNotAbs hborNotAbs _ _ _ _ _ hupd₁ hupd₂ href _ _ =>
    have hab := (State.update_abs_eq_of_not_insideAbs hloanNotAbs hupd₂).trans
      (State.update_abs_eq_of_not_insideAbs hborNotAbs hupd₁)
    exact ⟨A', by simpa [EnvState.stepTo, State.findAbs?, hab] using hfind', Nat.le_refl _,
      fun _ => href.lookup?_backVar a⟩
  | endSharedLoan hlook _ hupd _ _ =>
    obtain ⟨A, hf, hcase⟩ := findAbs?_loansMutTyped_of_update hlook hupd hfind'
    exact ⟨A, hf, by rcases hcase with ⟨_, rfl⟩ | ⟨_, hl⟩; (exact Nat.le_refl _); (simp only [Val.activeLoansMutTyped] at hl; omega), fun _ => rfl⟩
  | @expandPair _ _ _ _ σ₀ σ₁ _ _ _ _ _ hlook _ _ _ _ hupd _ =>
    obtain ⟨A, hf, hcase⟩ := findAbs?_loansMutTyped_of_update hlook hupd hfind'
    exact ⟨A, hf, by rcases hcase with ⟨_, rfl⟩ | ⟨_, hl⟩; (exact Nat.le_refl _); (simp only [Val.activeLoansMutTyped, List.length_nil, List.length_append] at hl; omega),
      fun _ => by dsimp [EnvState.stepTo]; simp [(symVar_ne_backVar σ₁ a).symm, (symVar_ne_backVar σ₀ a).symm]⟩
  | @endAbstraction S₀ Ω' A₀ _ _ _ _ _ hrel happly huniq =>
    cases happly with | mk _ hshr =>
    dsimp only [EnvState.stepTo] at hfind' ⊢
    have hf_rem : (S₀.Ω.removeAbs A₀.absId).findAbs? a = some A' := by simpa [State.findAbs?, hrel.abs_eq] using hfind'
    have hne : a ≠ A₀.absId := fun heq => by
      subst heq; rw [State.findAbs?, State.removeAbs, List.find?_filter] at hf_rem
      have hc := List.find?_some hf_rem; simp at hc
    have hf₀ : S₀.Ω.findAbs? a = some A' := by
      simp only [State.findAbs?, State.removeAbs] at hf_rem ⊢
      revert hf_rem; generalize S₀.Ω.abs = As; intro hf_rem
      induction As with
      | nil => simp at hf_rem
      | cons B Bs ih =>
        simp only [List.filter_cons] at hf_rem; simp only [List.find?_cons]
        by_cases hBa : B.absId == a
        · have hB₀ : (B.absId != A₀.absId) = Bool.true :=
            bne_iff_ne.mpr fun hE => hne ((beq_iff_eq.mp hBa).symm.trans hE)
          simpa [hB₀, List.find?_cons, hBa] using hf_rem
        · simp only [Bool.not_eq_true] at hBa; simp only [hBa]
          by_cases hB₀ : B.absId != A₀.absId
          · simp only [hB₀, ↓reduceIte, List.find?_cons, hBa] at hf_rem; exact ih hf_rem
          · simp only [Bool.not_eq_true] at hB₀; simp only [hB₀, Bool.false_eq_true, ↓reduceIte] at hf_rem; exact ih hf_rem
    refine ⟨A', hf₀, Nat.le_refl _, fun _ => ?_⟩
    rw [hshr.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv, HLLCEnv.lookup?_erase]
    simp [mt backVar_inj.mp hne]
  | @endMutBorrow S₀ Ω₁ Ω' h_loan h_borrow ℓ τ v ρ' hloan _ _ hnotInAbs hvalid hupd₁ hupd₂ happly _ _ _ _ =>
    dsimp only [EnvState.stepTo] at hfind' ⊢
    have hab₁ := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
    by_cases hja : h_loan.absId? = some a
    · have hl₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := (lookup_of_abs_eq hab₁ hja).trans hloan
      obtain ⟨A₁, hf₁, ⟨hbad, _⟩ | ⟨_, hlen⟩⟩ := findAbs?_loansMutTyped_of_update hl₁ hupd₂ hfind'
      · exact False.elim (hbad hja)
      · simp only [Val.activeLoansMutTyped, activeLoansMutTyped_of_canEndMutBor hvalid, List.length_singleton, List.length_nil] at hlen
        exact ⟨A₁, by simpa [State.findAbs?, hab₁] using hf₁, by omega, fun he => by omega⟩
    · have hf₁ : Ω₁.findAbs? a = some A' := by
        by_cases hin : h_loan.insideAbs = Bool.true
        · obtain ⟨a₀, ha₀⟩ := absId?_of_insideAbs hin
          have hl₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := (lookup_of_abs_eq hab₁ ha₀).trans hloan
          obtain ⟨A₁, hf₁', ⟨_, rfl⟩ | ⟨hbad, _⟩⟩ := findAbs?_loansMutTyped_of_update hl₁ hupd₂ hfind'
          · exact hf₁'
          · exact False.elim (hja hbad)
        · simp only [Bool.not_eq_true] at hin
          simpa [State.findAbs?, State.update_abs_eq_of_not_insideAbs hin hupd₂] using hfind'
      refine ⟨A', by simpa [State.findAbs?, hab₁] using hf₁, Nat.le_refl _, fun _ => ?_⟩
      cases happly with
      | absNone _ _ => rfl
      | envRoot _ _ => exact applyHoleUpdateEnv_lookup?_backVar _ _ _ a
      | @absSome absId _ _ _ _ _ hroot _ _ _ _ =>
        have hne : a ≠ absId := fun he => hja (he ▸ absId?_of_root_abs hroot)
        rw [HLLCEnv.lookup?_set]; simp [mt backVar_inj.mp hne]

theorem ReorgEnv.lookup?_backVar_of_union {m : SymMode} {S S' : EnvState} {Ω_f Ω₀ Ω₁ : State}
    (h : ReorgEnv m S S') (hΩ : S.Ω = Ω_f.union Ω₀) (hΩ' : S'.Ω = Ω_f.union Ω₁)
    (huniq : S.Ω.AllUniqueAbs) {B : RegionAbs} (hB : B ∈ Ω_f.abs) :
    S'.ρ.lookup? (backVar B.absId) = S.ρ.lookup? (backVar B.absId) := by
  have hf_nodup : (Ω_f.abs.map RegionAbs.absId).Nodup := by
    have hu := hΩ ▸ huniq; simp only [State.AllUniqueAbs, State.union, List.map_append, List.nodup_append] at hu; exact hu.1
  have hfind_u : ∀ Ω_r, (Ω_f.union Ω_r).findAbs? B.absId = some B := fun Ω_r => by
    simp only [State.findAbs?, State.union]
    generalize Ω_f.abs = fs at hf_nodup hB
    induction fs with
    | nil => cases hB
    | cons C Cs ih =>
      simp only [List.map_cons, List.nodup_cons] at hf_nodup
      rcases List.mem_cons.mp hB with rfl | htl
      · simp [List.cons_append]
      · have hne : (C.absId == B.absId) = Bool.false := beq_false_of_ne fun he => hf_nodup.1 (he ▸ List.mem_map_of_mem htl)
        simp [List.cons_append, hne, ih hf_nodup.2 htl]
  obtain ⟨A, hfA, _, heq⟩ := h.findAbs?_loans_and_backVar (hΩ' ▸ hfind_u Ω₁)
  rw [hΩ, hfind_u Ω₀] at hfA; injection hfA with hBA; subst hBA; exact heq rfl

private inductive CleanLetCtx (avoid : Var → Prop) : (HLLC.Expr → HLLC.Expr) → Prop where
  | id : CleanLetCtx avoid id
  | cons (x : Var) (e : HLLC.Expr) {C : HLLC.Expr → HLLC.Expr} :
      ¬ avoid x → CleanLetCtx avoid C → CleanLetCtx avoid (fun k => .letIn x e (C k))

private theorem CleanLetCtx.comp {avoid : Var → Prop} {C₁ C₂ : HLLC.Expr → HLLC.Expr}
    (h₁ : CleanLetCtx avoid C₁) (h₂ : CleanLetCtx avoid C₂) : CleanLetCtx avoid (fun k => C₁ (C₂ k)) := by
  induction h₁ with
  | id => exact h₂
  | cons x e hx _ ih => exact .cons x e hx ih

private theorem CleanLetCtx.letIn {avoid : Var → Prop} (x : Var) (e : HLLC.Expr) (hx : ¬ avoid x) :
    CleanLetCtx avoid (HLLC.Expr.letIn x e) := .cons x e hx .id

private theorem CleanLetCtx.eval_pair_inv {prog : HLLC.Prog} {avoid : Var → Prop} {C : HLLC.Expr → HLLC.Expr}
    {k e_f : HLLC.Expr} (hk0 : k.hasVar (tmpVar 0) = Bool.false)
    (he_f : ∀ x, e_f.hasVar x = Bool.true → avoid x)
    (hC : CleanLetCtx avoid C) {ρ : HLLCEnv} {m : Nat} {v_l v_f : HLLC.Val}
    (hev : HLLC.StepEval prog m ((C (.pair (.lam (tmpVar 0) k) e_f)).substMany ρ) (.val (.pair v_l v_f))) :
    ∃ (ρ_end : HLLCEnv) (m_f : Nat),
      (∀ z, avoid z → ρ_end.lookup? z = ρ.lookup? z) ∧
      v_l = .lam (tmpVar 0) (k.substMany ρ_end) ∧
      HLLC.StepEval prog m_f (e_f.substMany ρ) (.val v_f) ∧
      StepEquiv prog ((C k).substMany ρ) (k.substMany ρ_end) := by
  induction hC generalizing ρ m with
  | id =>
    change HLLC.StepEval prog m ((HLLC.Expr.pair (.lam (tmpVar 0) k) e_f).substMany ρ) _ at hev
    rw [Expr.substMany_pair, Expr.substMany_lam] at hev
    have hk_er : k.substMany (ρ.erase (tmpVar 0)) = k.substMany ρ :=
      Expr.substMany_congr_lookup fun y hy => by
        rw [HLLCEnv.lookup?_erase]; split; (rename_i h; subst h; rw [hk0] at hy; cases hy); rfl
    rw [hk_er] at hev
    cases hev with
    | pairAbortLeft _ hab | pairAbortRight _ _ hab => cases hab
    | pairVal hl hr =>
      cases hl with | lam _ _ _ =>
      exact ⟨ρ, _, fun _ _ => rfl, rfl, hr, .refl _ _⟩
  | cons x e hx _ ih =>
    dsimp only at hev ⊢; rw [Expr.substMany_letIn] at hev
    cases hev with
    | letAbort _ hab => cases hab
    | @letVal _ _ _ _ v_x _ hs_e hs_b =>
      rw [Expr.subst_substMany_erase] at hs_b
      obtain ⟨ρ_end, m_f, hz, hvl, hsf, heq⟩ := ih hs_b
      have hef_eq : e_f.substMany (ρ.set x v_x) = e_f.substMany ρ :=
        Expr.substMany_congr_lookup (ρ₀ := ρ.set x v_x) (ρ₁ := ρ) fun y hy => by
          rw [HLLCEnv.lookup?_set]; simp [show y ≠ x from fun h => hx (h ▸ he_f y hy)]
      exact ⟨ρ_end, m_f,
        fun z hza => (hz z hza).trans (by rw [HLLCEnv.lookup?_set]; simp [show z ≠ x from fun h => hx (h ▸ hza)]),
        hvl, hef_eq ▸ hsf, (StepEquiv.substMany_letIn_of_stepEval_val hs_e).trans heq⟩

private inductive RawLetCtx : (HLLC.Expr → HLLC.Expr) → Prop where
  | id : RawLetCtx id
  | cons (x : Var) (e : HLLC.Expr) {C : HLLC.Expr → HLLC.Expr} :
      RawLetCtx C → RawLetCtx (fun k => .letIn x e (C k))

private theorem RawLetCtx.comp {C₁ C₂ : HLLC.Expr → HLLC.Expr}
    (h₁ : RawLetCtx C₁) (h₂ : RawLetCtx C₂) : RawLetCtx (fun k => C₁ (C₂ k)) := by
  induction h₁ with | id => exact h₂ | cons x e _ ih => exact .cons x e ih

private theorem RawLetCtx.letIn (x : Var) (e : HLLC.Expr) : RawLetCtx (HLLC.Expr.letIn x e) := .cons x e .id

private theorem bindValSyms_rawLetCtx (v : Val) (e : HLLC.Expr) : RawLetCtx (bindValSyms v e) := by
  induction v generalizing e with
  | sym _ _ => exact .letIn _ _
  | pair _ _ ih₀ ih₁ => exact (ih₀ _).comp (ih₁ _)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih _
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact .id

private def spineHasLetVar (z : Var) : HLLC.Expr → Bool
  | .letIn x _ e₂ => (x == z) || spineHasLetVar z e₂
  | _ => Bool.false

private theorem applyHLLCVar_ne_backVar {sub : IdSubst} {b : AbsId}
    (hne : ∀ a, sub.absId a ≠ b) (s : Var) : sub.applyHLLCVar s ≠ backVar b := by
  intro heq
  by_cases hs : s = backVar b
  · subst hs; rw [IdSubst.applyHLLCVar_backVar] at heq; exact hne b (backVar_inj.mp heq)
  · dsimp only [IdSubst.applyHLLCVar] at heq; split at heq
    · exact progVar_ne_backVar _ _ heq
    · split at heq
      · exact anonVar_ne_backVar _ _ heq
      · split at heq
        · exact symVar_ne_backVar _ _ heq
        · split at heq
          · exact hne _ (backVar_inj.mp heq)
          · exact hs heq

private theorem spineHasLetVar_backVar_applySubst_false {sub : IdSubst} {b : AbsId}
    (hne : ∀ a, sub.absId a ≠ b) : (e : HLLC.Expr) →
    spineHasLetVar (backVar b) (e.applySubst sub) = Bool.false
  | .letIn x _ e₂ => by
    have ih := spineHasLetVar_backVar_applySubst_false hne e₂
    simp only [HLLC.Expr.applySubst] at ih ⊢
    simp [HLLC.Expr.renameVars, spineHasLetVar, applyHLLCVar_ne_backVar hne x, ih]
  | .val _ | .var _ | .unop _ _ | .binop _ _ _ | .pair _ _ | .fst _ | .snd _ | .inl _ | .inr _
  | .matchSum _ _ _ _ _ | .ite _ _ _ | .lam _ _ | .app _ _ | .call _ _ | .loop _ _ _ | .panic => rfl

private theorem RawLetCtx.toCleanLetCtx {C : HLLC.Expr → HLLC.Expr} (hC : RawLetCtx C)
    {avoid : Var → Prop} {k₀ : HLLC.Expr}
    (hno : ∀ z, avoid z → spineHasLetVar z (C k₀) = Bool.false) : CleanLetCtx avoid C := by
  induction hC with
  | id => exact .id
  | cons x e _ ih =>
    refine .cons x e (fun hx => by simpa [spineHasLetVar] using hno x hx) (ih fun z hz => ?_)
    have h := hno z hz; simp only [spineHasLetVar, Bool.or_eq_false_iff] at h; exact h.2

private theorem ToAbsHLLC.rawLetCtx {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {k : HLLC.Expr} {idx : Nat} {k_out : HLLC.Expr} (h : ToAbsHLLC e_u v As k idx k_out) :
    ∃ C, RawLetCtx C ∧ C k = k_out ∧ ∀ k', ToAbsHLLC e_u v As k' idx (C k') := by
  induction h with
  | empty hp => exact ⟨id, .id, rfl, fun _ => .empty hp⟩
  | plain a rs hp => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .plain a rs hp⟩
  | sumLeft _ ih => obtain ⟨C, hC, rfl, ht⟩ := ih; exact ⟨_, (RawLetCtx.letIn _ _).comp hC, rfl, fun _ => .sumLeft (ht _)⟩
  | sumRight _ ih => obtain ⟨C, hC, rfl, ht⟩ := ih; exact ⟨_, (RawLetCtx.letIn _ _).comp hC, rfl, fun _ => .sumRight (ht _)⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨Cl, hCl, rfl, htl⟩ := ihl; obtain ⟨Cr, hCr, rfl, htr⟩ := ihr
    exact ⟨_, (RawLetCtx.letIn _ _).comp ((RawLetCtx.letIn _ _).comp (hCl.comp hCr)), rfl, fun _ => .pair (htl _) (htr _) hdisj⟩
  | sharedBorrow a rs ℓ τ => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .sharedBorrow a rs ℓ τ⟩
  | sharedLoan a rs ℓ v => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .sharedLoan a rs ℓ v⟩
  | mutLoan a rs ℓ τ => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .mutLoan a rs ℓ τ⟩
  | mutBorrow a rs hn hi hm hs ht => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .mutBorrow a rs hn hi hm hs ht⟩

private theorem StateRelHLLC.rawLetCtx {Ω_a Ω_b : State} {k_r k_l : HLLC.Expr}
    (h : StateRelHLLC Ω_a Ω_b k_r k_l) :
    ∃ C, RawLetCtx C ∧ C k_r = k_l ∧ ∀ k', StateRelHLLC Ω_a Ω_b k' (C k') := by
  induction h with
  | refl _ _ => exact ⟨id, .id, rfl, fun _ => .refl _ _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨C₁, h₁, rfl, ht₁⟩ := ih₁; obtain ⟨C₂, h₂, rfl, ht₂⟩ := ih₂
    exact ⟨_, h₁.comp h₂, rfl, fun k' => .trans (ht₁ _) (ht₂ k')⟩
  | toSymbolic hl hp hf hu he hs hty hq => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .toSymbolic hl hp hf hu he hs hty hq⟩
  | moveValue hl ho hb ha hu hf he hs hnb hty => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .moveValue hl ho hb ha hu hf he hs hnb hty⟩
  | toAbs hl hto hn hf => obtain ⟨C, hC, rfl, ht⟩ := hto.rawLetCtx; exact ⟨C, hC, rfl, fun _ => .toAbs hl (ht _) hn hf⟩
  | mergeAbs h0 h1 hne hm hq0 hq1 hfa hns hnm =>
    cases hm with | mk hmg => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .mergeAbs h0 h1 hne (.mk hmg) hq0 hq1 hfa hns hnm⟩
  | clearAbs hA he hq => exact ⟨id, .id, rfl, fun _ => .clearAbs hA he hq⟩
  | @freshMutLoan _ _ h v _ _ _ _ _ hl hfl hu hfa he hs hns hna hty =>
    cases h with
    | id _ =>
      by_cases hb : v.isBot = Bool.true
      · simp only [hb, ↓reduceIte]
        exact ⟨_, (RawLetCtx.letIn _ _).comp (RawLetCtx.letIn _ _), rfl, fun _ => by simpa [hb] using StateRelHLLC.freshMutLoan hl hfl hu hfa he hs hns hna hty⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => by simpa [hb] using StateRelHLLC.freshMutLoan hl hfl hu hfa he hs hns hna hty⟩
    | abs _ _ | step _ _ => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => StateRelHLLC.freshMutLoan hl hfl hu hfa he hs hns hna hty⟩
  | freshSharedLoan hl hf hu hnl hq hns hc => exact ⟨id, .id, rfl, fun _ => .freshSharedLoan hl hf hu hnl hq hns hc⟩
  | reborrowMutBorrow hl hf hu hfa he hs hq hty => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .reborrowMutBorrow hl hf hu hfa he hs hq hty⟩
  | freshSharedBorrow hl hfa he hty => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .freshSharedBorrow hl hfa he hty⟩
  | reborrowSharedLoan hl hp hfl hfa hu hnl hrw he hnm hni hqi hq hfs hns hnds hrws =>
    exact ⟨_, (bindValSyms_rawLetCtx _ _).comp (RawLetCtx.letIn _ _), rfl, fun _ => .reborrowSharedLoan hl hp hfl hfa hu hnl hrw he hnm hni hqi hq hfs hns hnds hrws⟩
  | absEndSharedLoan hi hl hnb hu hf hq => exact ⟨id, .id, rfl, fun _ => .absEndSharedLoan hi hl hnb hu hf hq⟩
  | absEndDupSharedBorrow hA hv hl hq => exact ⟨id, .id, rfl, fun _ => .absEndDupSharedBorrow hA hv hl hq⟩
  | reborrowSharedBorrow hl hp hfl hfa hu hrw he hni hqi hq hfs hns hnds hrws =>
    exact ⟨_, (bindValSyms_rawLetCtx _ _).comp (RawLetCtx.letIn _ _), rfl, fun _ => .reborrowSharedBorrow hl hp hfl hfa hu hrw he hni hqi hq hfs hns hnds hrws⟩
  | absClearValue hA hp hv hq => exact ⟨id, .id, rfl, fun _ => .absClearValue hA hp hv hq⟩
  | absDeconstructPair hA hv hp0 hp1 hq => exact ⟨id, .id, rfl, fun _ => .absDeconstructPair hA hv hp0 hp1 hq⟩
  | absDeconstructSum hA hw hv hp hq => exact ⟨id, .id, rfl, fun _ => .absDeconstructSum hA hw hv hp hq⟩
  | anonValue hf hc he => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .anonValue hf hc he⟩
  | absPerm hA hp hq => exact ⟨_, RawLetCtx.letIn _ _, rfl, fun _ => .absPerm hA hp hq⟩
  | substLoan hf hv => exact ⟨id, .id, rfl, fun _ => .substLoan hf hv⟩
  | botCongr hl hu hty hq => exact ⟨id, .id, rfl, fun _ => .botCongr hl hu hty hq⟩
  | borrowCongr hv hl hu hty hq => exact ⟨id, .id, rfl, fun _ => .borrowCongr hv hl hu hty hq⟩

private theorem mkTupleVal_inj_of_len : ∀ {vs₁ vs₂ : List HLLC.Val},
    vs₁.length = vs₂.length → mkTupleVal vs₁ = mkTupleVal vs₂ → vs₁ = vs₂
  | [], [], _, _ => rfl
  | [_], [_], _, h => congrArg (· :: []) h
  | _ :: _ :: _, _ :: _ :: _, hlen, h => by
    simp only [mkTupleVal, HLLC.Val.pair.injEq] at h
    rw [h.1, mkTupleVal_inj_of_len (Nat.succ.inj hlen) h.2]

theorem StateRelHLLC.typedEval_hllc_of_callFrame_keep_abs {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω₁ Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁)
    (hdom : ∀ x : Var, Ω₁ (.var x) = Option.none ↔ Ω_init (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₁.applySubst sub))
    (hsem : S_fr.TypedSemWF prog_hllc) (hk₂ : SynthCont k₂) (hwt₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ S'_fr : EnvState, S'_fr.Ω = Ω_f.union (Ω₂.applySubst sub) ∧ S'_fr.TypedSemWF prog_hllc ∧
      StateRelEnv S_fr S'_fr ∧
      (∀ B ∈ Ω_f.abs, S'_fr.ρ.lookup? (backVar B.absId) = S_fr.ρ.lookup? (backVar B.absId)) ∧
      TypedEvalEquiv prog_hllc τ_out ((k₂.applySubst sub).substMany S'_fr.ρ) ((k₁.applySubst sub).substMany S_fr.ρ) := by
  have hwt₂_fr := hwt₂.frame_applySubst hcall.inj Ω_f
  have hrel_fr := hΩ ▸ hrel.frame_applySubst_of_callFrame hcall hord hdom hinv
    (hΩ ▸ hsem.wf.wf_Ω.allUniqueAbs) (hΩ ▸ hsem.wf.uniqueLoanShr)
  obtain ⟨C, hC_raw, hCk, hrel_any⟩ := hrel_fr.rawLetCtx
  let avoid : Var → Prop := fun x => ∃ B ∈ Ω_f.abs, x = backVar B.absId
  have hC : CleanLetCtx avoid C := hC_raw.toCleanLetCtx (k₀ := k₂.applySubst sub) fun z ⟨B, hB, hz⟩ => by
    subst hz; rw [hCk]; exact spineHasLetVar_backVar_applySubst_false (fun a h => hcall.freshAbsId a ⟨B, hB, h.symm⟩) k₁
  let fVars := Ω_f.abs.map fun B => backVar B.absId
  let k_pair := HLLC.Expr.pair (.lam (tmpVar 0) (k₂.applySubst sub)) (accTupleExpr fVars)
  have hwt_pair : ContWellTyped prog_hllc (Ω_f.union (Ω₂.applySubst sub)) k_pair
      (.pair (.fn .unit τ_out) (mkTupleTy (Ω_f.abs.map RegionAbs.backFnTy))) := fun Γ ⟨L, rank, hw⟩ =>
    .pair (.lam (hwt₂_fr _ ⟨L, rank, hw.cons_tmpVar 0 .unit⟩))
      (hasType_mkTupleExpr <| by
        simp only [fVars, List.map_map]
        exact argsHaveType_of_forall Ω_f.abs (fun B => .var (backVar B.absId)) RegionAbs.backFnTy
          fun B hB => .var (hw.abs_wt B (List.mem_append_left _ hB)))
  obtain ⟨S'_fr, hΩ', hS'_sem, hre, hstep_pair⟩ := (hrel_any k_pair).typedStepEquiv hsem hwt_pair
  have hk0 : (k₂.applySubst sub).hasVar (tmpVar 0) = Bool.false :=
    exprNoTmpVars_of_forall_envWellTyped_hasType ⟨_, (hΩ' ▸ hS'_sem.wf.wf_Ω).canonicalEnvWellTyped⟩ hwt₂_fr 0
  have hbd : ∀ {S : EnvState}, S.TypedSemWF prog_hllc → (∀ B ∈ Ω_f.abs, B ∈ S.Ω.abs) →
      ∀ x ∈ fVars, ∃ hv, S.ρ.lookup? x = some hv := fun hS hm x hx => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx; obtain ⟨f, hf, _⟩ := hS.toSemWF.abs_wt B (hm B hB); exact ⟨f, hf⟩
  have hbd₁ := hbd hsem fun B hB => hΩ ▸ List.mem_append_left _ hB
  have hbd₂ := hbd hS'_sem fun B hB => hΩ' ▸ List.mem_append_left _ hB
  have hev_pair : HLLC.StepEval prog_hllc 1 (k_pair.substMany S'_fr.ρ)
      (.val (.pair (.lam (tmpVar 0) ((k₂.applySubst sub).substMany S'_fr.ρ)) (accTupleVal fVars S'_fr.ρ))) := by
    simp only [k_pair, Expr.substMany_pair, Expr.substMany_lam, Expr.substMany_erase_tmpVar hS'_sem.wf.no_tmp]
    exact .pairVal (.lam 0 _ _) (stepEval_accTupleExpr_substMany prog_hllc 0 hbd₂)
  obtain ⟨m, hev_C⟩ := hstep_pair.1 _ _ (HLLC.Result.val_ne_div _) hev_pair
  have he_f : ∀ x, (accTupleExpr fVars).hasVar x = Bool.true → avoid x := fun x hx =>
    Classical.byContradiction fun hna => by
      unfold accTupleExpr at hx
      rw [hasVar_mkTupleExpr_false fun e he => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hy
        simp [HLLC.Expr.hasVar, show backVar B.absId ≠ x from fun h => hna ⟨B, hB, h.symm⟩]] at hx; cases hx
  obtain ⟨ρ_end, m_f, _, hvl, hsf, heq_C⟩ := hC.eval_pair_inv hk0 he_f hev_C
  injection hvl with _ hbody
  have hstep_k : StepEquiv prog_hllc ((k₂.applySubst sub).substMany S'_fr.ρ) ((k₁.applySubst sub).substMany S_fr.ρ) :=
    (hbody ▸ (hCk ▸ heq_C)).symm
  have hdet := HLLC.StepEval.deterministic
    (hsf.mono_fuel (Nat.le_add_right m_f 1) nofun)
    ((stepEval_accTupleExpr_substMany prog_hllc 0 hbd₁).mono_fuel (Nat.le_add_left 1 m_f) nofun)
  injection hdet with htv
  have hmap_eq := mkTupleVal_inj_of_len (by simp) htv
  refine ⟨S'_fr, hΩ', hS'_sem, hre, fun B hB => ?_,
    TypedEvalEquiv.of_refl_and_stepEquiv (hS'_sem.typedEvalEquiv_refl hprog hprog_fo (hk₂.applySubst hcall.inj) (hΩ'.symm ▸ hwt₂_fr)) hstep_k⟩
  obtain ⟨f₁, hf₁⟩ := hbd₁ _ (List.mem_map_of_mem hB)
  obtain ⟨f₂, hf₂⟩ := hbd₂ _ (List.mem_map_of_mem hB)
  have hgetD : ∀ {xs : List Var} {x : Var}, x ∈ xs →
      xs.map (fun y => (S'_fr.ρ.lookup? y).getD (.lit .unit)) = xs.map (fun y => (S_fr.ρ.lookup? y).getD (.lit .unit)) →
      (S'_fr.ρ.lookup? x).getD (.lit .unit) = (S_fr.ρ.lookup? x).getD (.lit .unit) := by
    intro xs x hx hm; induction xs with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.map_cons, List.cons.injEq] at hm
      rcases List.mem_cons.mp hx with rfl | htl; exact hm.1; exact ih htl hm.2
  have hg := hgetD (List.mem_map_of_mem hB) hmap_eq
  rw [hf₁, hf₂] at hg ⊢; exact congrArg some hg

theorem EvalOpEnv.lookup?_backVar {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S op v S') (a : AbsId) : S'.ρ.lookup? (backVar a) = S.ρ.lookup? (backVar a) := by
  induction h with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hc => exact hc.sym_bound_and_lookup.2.1 a
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalRvalEnv.lookup?_backVar {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (h : EvalRvalEnv m S rv v S') (a : AbsId) : S'.ρ.lookup? (backVar a) = S.ρ.lookup? (backVar a) := by
  cases h with
  | op he | unOpNeg he | unOpNot he => exact he.lookup?_backVar a
  | mutBorrow _ _ _ _ _ _ _ | sharedBorrow _ _ _ _ _ _ | reservedBorrow _ _ _ _ _ => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact (h₁.lookup?_backVar a).trans (h₀.lookup?_backVar a)
  | unOpNegSym _ he _ | unOpNotSym _ he _ =>
    dsimp [EnvState.stepTo]; simp [(symVar_ne_backVar _ a).symm, he.lookup?_backVar a]
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    dsimp [EnvState.stepTo]; simp [(symVar_ne_backVar _ a).symm, (h₁.lookup?_backVar a).trans (h₀.lookup?_backVar a)]

theorem PassArgsEnv.lookup?_backVar {m : SymMode} {S₀ S₂ : EnvState} {params : List (Var × Ty)} {args : List Operand}
    (h : PassArgsEnv m S₀ params args S₂) (a : AbsId) : S₂.ρ.lookup? (backVar a) = S₀.ρ.lookup? (backVar a) := by
  induction h with
  | nil _ => rfl
  | @cons _ _ _ x _ _ _ _ _ hv? hop _ _ _ _ _ ih =>
    exact ih.trans (by dsimp [EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm, hop.lookup?_backVar a])

theorem DropVarsEnv.lookup?_backVar {m : SymMode} {S S' : EnvState} {vars : List (Var × Ty)}
    (h : DropVarsEnv m S vars S') (a : AbsId) : S'.ρ.lookup? (backVar a) = S.ρ.lookup? (backVar a) := by
  induction h with
  | nil _ => rfl
  | @cons _ _ _ x _ _ _ _ u _ _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (by
      dsimp [EnvState.stepTo]
      simp [HLLCEnv.lookup?_erase, (progVar_ne_backVar x a).symm, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm])

theorem PopReturnEnv.lookup?_backVar {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturnEnv m S₀ retVar retTy dest S') (a : AbsId) : S'.ρ.lookup? (backVar a) = S₀.ρ.lookup? (backVar a) := by
  cases h with | mk hm _ _ _ _ _ hw _ _ _ =>
  dsimp [EnvState.stepTo]
  rw [hw.lookup?_backVar a, HLLCEnv.lookup?_erase]
  simp [(progVar_ne_backVar retVar a).symm, hm.lookup?_backVar a]

/-! ## 4B. Framed `.loopFixpoint` `TypedEvalEquiv` Wrappers -/

theorem SynthCont.inl {e : HLLC.Expr} (h : SynthCont e) : SynthCont (.inl e) :=
  ⟨.inl h.synth (fun _ _ _ => trivial), h.no_tmp⟩

theorem SynthCont.inr {e : HLLC.Expr} (h : SynthCont e) : SynthCont (.inr e) :=
  ⟨.inr h.synth (fun _ _ _ => trivial), h.no_tmp⟩

theorem SynthCont.accTupleExpr (xs : List Var) (hxs : ∀ x ∈ xs, ∀ j, x ≠ tmpVar j) :
    SynthCont (accTupleExpr xs) := by
  unfold _root_.LeanDev.LLBCSharp.accTupleExpr
  induction xs with
  | nil => exact ⟨.val rfl trivial, fun _ => rfl⟩
  | cons x rs ih =>
    cases rs with
    | nil => exact ⟨.var (.any _), fun j => by simp [mkTupleExpr, HLLC.Expr.hasVar, hxs x List.mem_cons_self j]⟩
    | cons r rs' =>
      have ihr := ih fun y hy => hxs y (.tail _ hy)
      exact ⟨.pair (.var (.any _)) ihr.synth (fun _ _ _ _ _ _ => trivial), fun j => by
        have htl := ihr.no_tmp j; simp only [List.map_cons, mkTupleExpr, HLLC.Expr.hasVar] at htl ⊢
        simp [hxs x List.mem_cons_self j, htl]⟩

theorem SynthCont.sumInj (j n : Nat) {e : HLLC.Expr} (h : SynthCont e) : SynthCont (sumInj j n e) := by
  induction j generalizing n with
  | zero => unfold _root_.LeanDev.LLBCSharp.sumInj; split; exact h; exact h.inl
  | succ j' ih => unfold _root_.LeanDev.LLBCSharp.sumInj; split; exact h; exact (ih (n - 1)).inr

open scoped Classical in
noncomputable def loopStateAccVarTy (Ω : State) (x : Var) : HLLC.Ty :=
  if h : ∃ Γ, EnvWellTyped Ω Γ then (HLLC.TyEnv.lookup? (Classical.choose h) x).getD .unit else .unit

noncomputable def loopStateAccTys (Ω : State) : List HLLC.Ty := Ω.loopAccVars.map (loopStateAccVarTy Ω)

def loopExitSumTy : List HLLC.Ty → HLLC.Ty
  | [] => .unit
  | [τ] => τ
  | τ :: τs => .sum τ (loopExitSumTy τs)

noncomputable def loopBodyTy (Ω_inv : State) (S_exit : List (Outcome × State)) : HLLC.Ty :=
  .sum (mkTupleTy (loopStateAccTys Ω_inv)) (loopExitSumTy (S_exit.map fun p => mkTupleTy (loopStateAccTys p.2)))

theorem accTupleExpr_loopHasType {prog_hllc : HLLC.Prog} {Ω : State} {Γ : HLLC.TyEnv}
    (hw_ex : EnvWellTyped Ω Γ) :
    HLLC.HasType prog_hllc Γ (accTupleExpr Ω.loopAccVars) (mkTupleTy (loopStateAccTys Ω)) := by
  have hex : ∃ Γ', EnvWellTyped Ω Γ' := ⟨Γ, hw_ex⟩
  obtain ⟨L_w, _, hw_w⟩ := Classical.choose_spec hex
  obtain ⟨L, _, hw⟩ := hw_ex
  refine hasType_mkTupleExpr (argsHaveType_of_forall Ω.loopAccVars HLLC.Expr.var (loopStateAccVarTy Ω) fun x hx => .var ?_)
  simp only [loopStateAccVarTy, dite_eq_left_of_eq_true (eq_true hex)]
  simp only [State.loopAccVars, List.mem_append, List.mem_filterMap, List.mem_map] at hx
  rcases hx with (⟨⟨id, v⟩, hpair, hif⟩ | ⟨σ, hσ, rfl⟩) | ⟨A, hA, rfl⟩
  · cases hbot : v.isBot <;> simp only [hbot, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hif
    subst hif; have hget := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hpair
    rw [hw_w.env_wt id v hget hbot, Option.getD_some, valHLLCTy_eq_eraseTySharp_ty, ← valHLLCTy_eq_eraseTySharp_ty L v]
    exact hw.env_wt id v hget hbot
  · obtain ⟨τ, hcon⟩ := State.exists_containsSymWithTy_of_containsSym (State.containsSym_iff_mem_allSyms.mpr hσ)
    rw [hw_w.sym_wt σ τ hcon, Option.getD_some]; exact hw.sym_wt σ τ hcon
  · rw [hw_w.abs_wt A hA, Option.getD_some]; exact hw.abs_wt A hA

theorem sumInj_loopHasType {prog_hllc : HLLC.Prog} {Γ : HLLC.TyEnv} {e : HLLC.Expr}
    {τs : List HLLC.Ty} {j : Nat} (hj : j < τs.length)
    (he : HLLC.HasType prog_hllc Γ e (τs[j]'hj)) :
    HLLC.HasType prog_hllc Γ (sumInj j τs.length e) (loopExitSumTy τs) := by
  induction τs generalizing j with
  | nil => cases hj
  | cons τ rest ih =>
    cases rest with
    | nil => have hj0 : j = 0 := by simp at hj; omega
             subst hj0; simpa [sumInj, loopExitSumTy] using he
    | cons τ₂ rs =>
      have hlen : ¬ ((τ :: τ₂ :: rs).length ≤ 1) := by simp
      cases j with
      | zero => simp only [sumInj, hlen, ↓reduceIte, loopExitSumTy]; exact .inl he
      | succ j' =>
        simp only [sumInj, loopExitSumTy, List.length_cons, show ¬ (rs.length + 1 + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact .inr (ih (by simp at hj ⊢; omega) he)

private theorem valInj_typedProgValRel_left_inv {prog : HLLC.Prog} :
    ∀ {τs : List HLLC.Ty} {j : Nat} (hj : j < τs.length) {u w : HLLC.Val},
      TypedProgValRel prog (loopExitSumTy τs) (valInj j τs.length u) w →
      ∃ v, w = valInj j τs.length v ∧ TypedProgValRel prog (τs[j]'hj) u v
  | [], _, hj, _, _, _ => by cases hj
  | [τ], j, hj, u, w, h => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; exact ⟨w, rfl, h⟩
  | τ₀ :: τ₁ :: rs, 0, _, u, _, h => by
    simp only [valInj, loopExitSumTy, List.length_cons, show ¬ (rs.length + 1 + 1 ≤ 1) by omega, ↓reduceIte] at h ⊢
    rcases h with ⟨a₀, v, ha, rfl, hr⟩ | ⟨_, _, hb, _, _⟩
    · injection ha with ha'; subst ha'; exact ⟨v, rfl, hr⟩
    · cases hb
  | τ₀ :: τ₁ :: rs, j' + 1, hj, u, _, h => by
    simp only [valInj, loopExitSumTy, List.length_cons, show ¬ (rs.length + 1 + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel] at h ⊢
    rcases h with ⟨_, _, ha, _, _⟩ | ⟨b₀, w', hb, rfl, hr⟩
    · cases ha
    · injection hb with hb'; subst hb'
      obtain ⟨v, rfl, hrv⟩ := valInj_typedProgValRel_left_inv (τs := τ₁ :: rs) (by simp at hj ⊢; omega) hr
      exact ⟨v, rfl, hrv⟩

private theorem accTupleVal_typedProgValRel_left_inv {prog : HLLC.Prog} (f_ty : Var → HLLC.Ty)
    (sub : IdSubst) (ρ₀ : HLLCEnv) :
    ∀ (xs : List Var) {w : HLLC.Val},
      TypedProgValRel prog (mkTupleTy (xs.map f_ty)) (accTupleVal (xs.map sub.applyHLLCVar) ρ₀) w →
      ∃ vs, w = mkTupleVal vs ∧
        List.Forall₂ (fun x v => TypedProgValRel prog (f_ty x) ((ρ₀.lookup? (sub.applyHLLCVar x)).getD (.lit .unit)) v) xs vs
  | [], _, h => ⟨[], h.1.symm, .nil⟩
  | [x], w, h => ⟨[w], rfl, .cons h .nil⟩
  | x₀ :: x₁ :: rs, _, h => by
    dsimp [mkTupleTy, accTupleVal, mkTupleVal] at h
    obtain ⟨_, _, v₀, w', he₀, rfl, h₀, hr⟩ := h
    injection he₀ with hu₀ hrest; subst hu₀
    obtain ⟨vs', rfl, hvs'⟩ := accTupleVal_typedProgValRel_left_inv f_ty sub ρ₀ (x₁ :: rs) (hrest.symm ▸ hr)
    cases hvs' with | cons h₁ htl => exact ⟨_ :: _ :: _, rfl, .cons h₀ (.cons h₁ htl)⟩

private inductive ConsistentZip : List Var → List HLLC.Val → Prop where
  | nil : ConsistentZip [] []
  | cons {x : Var} {v : HLLC.Val} {xs : List Var} {vs : List HLLC.Val} :
      (∀ p ∈ xs.zip vs, p.1 = x → p.2 = v) → ConsistentZip xs vs → ConsistentZip (x :: xs) (v :: vs)

private theorem mem_zip_of_forall₂_lookup? {ρ : HLLCEnv} :
    ∀ {xs : List Var} {vs : List HLLC.Val},
      List.Forall₂ (fun x v => ρ.lookup? x = some v) xs vs →
      ∀ {p : Var × HLLC.Val}, p ∈ xs.zip vs → ρ.lookup? p.1 = some p.2
  | _, _, .nil, _, hp => by cases hp
  | _, _, .cons hhd htl, _, hp => by
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact hhd
    · exact mem_zip_of_forall₂_lookup? htl hrest

private theorem forall₂_lookup?_setList_of_consistentZip {xs : List Var} {vs : List HLLC.Val}
    (hc : ConsistentZip xs vs) (ρ : HLLCEnv) :
    List.Forall₂ (fun x v => (ρ.setList (xs.zip vs)).lookup? x = some v) xs vs := by
  induction hc generalizing ρ with
  | nil => exact .nil
  | @cons x v xs vs h _ ih =>
    have htl := ih (ρ.set x v)
    refine .cons ?_ htl
    dsimp [HLLCEnv.setList]
    by_cases hx : ∃ w, (x, w) ∈ xs.zip vs
    · obtain ⟨w, hw⟩ := hx
      exact h (x, w) hw rfl ▸ mem_zip_of_forall₂_lookup? htl hw
    · have hnot : x ∉ (xs.zip vs).map Prod.fst := fun hm => by
        obtain ⟨⟨y, w⟩, hzw, rfl⟩ := List.mem_map.mp hm; exact hx ⟨w, hzw⟩
      rw [HLLCEnv.lookup?_setList_of_not_mem _ _ hnot, HLLCEnv.lookup?_set]; simp

private theorem consistentZip_of_nodup : ∀ {xs : List Var} {vs : List HLLC.Val},
    xs.Nodup → xs.length = vs.length → ConsistentZip xs vs
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hnd, hlen =>
    .cons (fun _ hp hx => False.elim ((List.nodup_cons.mp hnd).1 (hx ▸ (List.of_mem_zip hp).1)))
      (consistentZip_of_nodup (List.nodup_cons.mp hnd).2 (Nat.succ.inj hlen))

private theorem forall₂_append_left_inv {α β : Type _} {R : α → β → Prop} :
    ∀ (l₁ : List α) {l₂ : List α} {ys : List β}, List.Forall₂ R (l₁ ++ l₂) ys →
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R l₁ ys₁ ∧ List.Forall₂ R l₂ ys₂
  | [], _, ys, h => ⟨[], ys, rfl, .nil, h⟩
  | _ :: l₁, _, _ :: _, .cons hhd htl =>
    let ⟨ys₁, ys₂, heq, h₁, h₂⟩ := forall₂_append_left_inv l₁ htl
    ⟨_ :: ys₁, ys₂, heq ▸ rfl, .cons hhd h₁, h₂⟩

private theorem forall₂_append_cancel_left {α β : Type _} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {ys₁ ys₂ : List β}, l₁.length = ys₁.length →
      List.Forall₂ R (l₁ ++ l₂) (ys₁ ++ ys₂) → List.Forall₂ R l₂ ys₂
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, hlen, .cons _ htl => forall₂_append_cancel_left (Nat.succ.inj hlen) htl

private theorem mem_zip_append_eq {α β : Type _} :
    ∀ {xs₁ xs₂ : List α} {vs₁ vs₂ : List β}, xs₁.length = vs₁.length →
      (xs₁ ++ xs₂).zip (vs₁ ++ vs₂) = xs₁.zip vs₁ ++ xs₂.zip vs₂
  | [], _, [], _, _ => rfl
  | _ :: _, _, _ :: _, _, h => congrArg (_ :: ·) (mem_zip_append_eq (Nat.succ.inj h))

private theorem consistentZip_append {ρ : HLLCEnv} :
    ∀ {xs₁ xs₂ : List Var} {vs₁ vs₂ : List HLLC.Val},
      List.Forall₂ (fun x v => ρ.lookup? x = some v) xs₁ vs₁ →
      (∀ x ∈ xs₁, ∀ y ∈ xs₂, x ≠ y) → xs₂.Nodup → xs₂.length = vs₂.length →
      ConsistentZip (xs₁ ++ xs₂) (vs₁ ++ vs₂)
  | _, _, _, _, .nil, _, hnd, hlen => consistentZip_of_nodup hnd hlen
  | x :: _, xs₂, v :: _, vs₂, .cons hxv htl, hdisj, hnd, hlen =>
    .cons (fun p hp hx => by
      simp only [List.append_eq] at hp
      rw [mem_zip_append_eq htl.length_eq, List.mem_append] at hp
      rcases hp with hp₁ | hp₂
      · have hlk := mem_zip_of_forall₂_lookup? htl hp₁
        rw [hx, hxv] at hlk; injection hlk with hv; exact hv.symm
      · exact False.elim (hdisj x List.mem_cons_self p.1 (List.of_mem_zip hp₂).1 hx.symm))
      (consistentZip_append htl (fun x' hx' => hdisj x' (.tail _ hx')) hnd hlen)

private theorem lookup?_setList_nonBack_eq {ρ_base : HLLCEnv} :
    ∀ {bs : List (Var × HLLC.Val)} {ρ : HLLCEnv} {z : Var},
      (∀ p ∈ bs, ρ_base.lookup? p.1 = some p.2 ∨ ∃ a, p.1 = backVar a) →
      (∀ a, z ≠ backVar a) → ρ.lookup? z = ρ_base.lookup? z →
      (ρ.setList bs).lookup? z = ρ_base.lookup? z
  | [], _, _, _, _, h => h
  | (y, w) :: tl, ρ, z, hbs, hz, h =>
    lookup?_setList_nonBack_eq (bs := tl) (ρ := ρ.set y w) (fun p hp => hbs p (List.mem_cons_of_mem _ hp)) hz (by
      by_cases hyz : z = y
      · subst hyz
        rcases hbs (z, w) List.mem_cons_self with hlk | ⟨a, ha⟩
        · rw [HLLCEnv.lookup?_set, hlk]; simp
        · exact False.elim (hz a ha)
      · rw [HLLCEnv.lookup?_set]; simp [hyz, h])

private theorem loopStateAccVarTy_props {Ω : State} (hwt_Ω : ∃ Γ, EnvWellTyped Ω Γ) (sub : IdSubst) :
    (∀ x ∈ (Ω.env.toList.filterMap fun (id, v) => if v.isBot then none else some (identToHLLC id)) ++ Ω.allSyms.map symVar,
      hllcTyHasNoFn (loopStateAccVarTy Ω x) = Bool.true ∧ ∀ a, sub.applyHLLCVar x ≠ backVar a) ∧
    (∀ A ∈ Ω.abs, loopStateAccVarTy Ω (backVar A.absId) = A.backFnTy) := by
  obtain ⟨L_w, _, hw_w⟩ := Classical.choose_spec hwt_Ω
  refine ⟨fun x hx => ?_, fun A hA => by simp [loopStateAccVarTy, dite_eq_left_of_eq_true (eq_true hwt_Ω), hw_w.abs_wt A hA]⟩
  simp only [loopStateAccVarTy, dite_eq_left_of_eq_true (eq_true hwt_Ω)]
  simp only [List.mem_append, List.mem_filterMap, List.mem_map] at hx
  rcases hx with ⟨⟨id, val⟩, hp, hif⟩ | ⟨σ, hσ, rfl⟩
  · cases hb : val.isBot <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hif
    subst hif; have hg := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := val)).mp hp
    rw [hw_w.env_wt id val hg hb, Option.getD_some, valHLLCTy_eq_eraseTySharp_ty, IdSubst.applyHLLCVar_identToHLLC]
    exact ⟨eraseTySharp_hasNoFn val.ty, fun a => identToHLLC_ne_backVar _ a⟩
  · obtain ⟨τ, hc⟩ := State.exists_containsSymWithTy_of_containsSym (State.containsSym_iff_mem_allSyms.mpr hσ)
    rw [hw_w.sym_wt σ τ hc, Option.getD_some, IdSubst.applyHLLCVar_symVar]
    exact ⟨eraseTySharp_hasNoFn τ, fun a => symVar_ne_backVar _ a⟩

private theorem forall₂_mem_left {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y, R x y
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons hhd htl, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hm; exact ⟨_, hhd⟩; exact forall₂_mem_left htl _ hm

private theorem forall₂_abs_lookup_and_rel {prog_hllc : HLLC.Prog} {Ω : State} {sub : IdSubst}
    {ρ₀ ρ₁ : HLLCEnv} :
    ∀ {As : List RegionAbs} {vs : List HLLC.Val},
      List.Forall₂ (fun y v => ρ₁.lookup? y = some v) ((As.map fun A => backVar A.absId).map sub.applyHLLCVar) vs →
      List.Forall₂ (fun x v => TypedProgValRel prog_hllc (loopStateAccVarTy Ω x) ((ρ₀.lookup? (sub.applyHLLCVar x)).getD (.lit .unit)) v)
        (As.map fun A => backVar A.absId) vs →
      ∀ {A : RegionAbs}, A ∈ As →
        ∃ v, ρ₁.lookup? (backVar (sub.absId A.absId)) = some v ∧
          TypedProgValRel prog_hllc (loopStateAccVarTy Ω (backVar A.absId)) ((ρ₀.lookup? (backVar (sub.absId A.absId))).getD (.lit .unit)) v
  | [], _, _, _, _, hA => by cases hA
  | _ :: _, _ :: _, .cons hfl hft, .cons hrl hrt, _, hA => by
    rcases List.mem_cons.mp hA with rfl | htl
    · rw [IdSubst.applyHLLCVar_backVar] at hfl hrl; exact ⟨_, hfl, hrl⟩
    · exact forall₂_abs_lookup_and_rel hft hrt htl

private theorem typedProgValRel_refl_of_closureSemWF {prog_hllc : HLLC.Prog} {A : RegionAbs} {f : HLLC.Val}
    (hf : ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f) :
    TypedProgValRel prog_hllc A.backFnTy f f := by
  obtain ⟨x, b, rfl⟩ := hf.1
  have hvr := ValRel.of_closureSemWF (loanMutTys_hasNoFn A) (borrowMutTys_hasNoFn A) hf ⟨x, b, rfl⟩ (.refl _)
  have hfo : hllcTyFirstOrder A.backFnTy = Bool.true := by
    simp [RegionAbs.backFnTy, hllcTyFirstOrder, loanMutTys_hasNoFn A, borrowMutTys_hasNoFn A]
  exact .of_valRel_firstOrder hfo hvr

private theorem nodup_map_backVar : ∀ {as : List AbsId}, as.Nodup → (as.map backVar).Nodup
  | [], _ => .nil
  | _ :: _, h => List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨_, hb, he⟩ := List.mem_map.mp hm; exact (List.nodup_cons.mp h).1 (backVar_inj.mp he ▸ hb),
    nodup_map_backVar (List.nodup_cons.mp h).2⟩

private theorem valHasType_weaken_noFn_cs {prog : HLLC.Prog} {v : HLLC.Val} {τ : HLLC.Ty}
    (ht : HLLC.ValHasType [] v τ) (hnf : hllcTyHasNoFn τ = Bool.true) : HLLC.ValHasType prog v τ :=
  ((TypedProgValRel.of_valRel_firstOrder (prog := prog) (hllcTyFirstOrder_of_hasNoFn hnf)
    (ValRel.refl_of_hasNoFn ht hnf)).eq_and_hasType_of_hasNoFn hnf).2.2

private theorem setList_loopAccVars_props {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω : State} {S_out : EnvState} {vs : List HLLC.Val}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hΩ : S_out.Ω = Ω_f.union (Ω.applySubst sub))
    (hsem : S_out.TypedSemWF prog_hllc) (hwt_Ω : ∃ Γ, EnvWellTyped Ω Γ)
    (hvs : List.Forall₂ (fun x v => TypedProgValRel prog_hllc (loopStateAccVarTy Ω x)
      ((S_out.ρ.lookup? (sub.applyHLLCVar x)).getD (.lit .unit)) v) Ω.loopAccVars vs) :
    let ρ_set := S_out.ρ.setList ((Ω.loopAccVars.map sub.applyHLLCVar).zip vs)
    accTupleVal (Ω.loopAccVars.map sub.applyHLLCVar) ρ_set = mkTupleVal vs ∧
    (∀ y ∈ Ω.loopAccVars.map sub.applyHLLCVar, ∃ hv, ρ_set.lookup? y = some hv) ∧
    (∀ {k : HLLC.Expr} {τ_out : HLLC.Ty}, SynthCont k → ContWellTyped prog_hllc Ω k τ_out →
      TypedEvalEquiv prog_hllc τ_out ((k.applySubst sub).substMany S_out.ρ) ((k.applySubst sub).substMany ρ_set)) := by
  let l₁ := (Ω.env.toList.filterMap fun (id, v) => if v.isBot then none else some (identToHLLC id)) ++ Ω.allSyms.map symVar
  let l₂ := Ω.abs.map fun A => backVar A.absId
  obtain ⟨vs₁, vs₂, rfl, hvs₁, hvs₂⟩ := forall₂_append_left_inv l₁ hvs
  obtain ⟨hl₁_nf, hl₂_ty⟩ := loopStateAccVarTy_props hwt_Ω sub
  have h₁_lk : ∀ {xs : List Var} {ws : List HLLC.Val}, (∀ x ∈ xs, x ∈ l₁) →
      List.Forall₂ (fun x v => TypedProgValRel prog_hllc (loopStateAccVarTy Ω x) ((S_out.ρ.lookup? (sub.applyHLLCVar x)).getD (.lit .unit)) v) xs ws →
      List.Forall₂ (fun y v => S_out.ρ.lookup? y = some v) (xs.map sub.applyHLLCVar) ws := by
    intro xs ws hm hf; induction hf with
    | nil => exact .nil
    | @cons x v _ _ hr _ ih =>
      have hx := hm x List.mem_cons_self
      obtain ⟨u, hu⟩ := hsem.wf.lookup?_loopAccVars_applySubst_some hcall.inj hΩ (List.mem_map_of_mem (List.mem_append_left l₂ hx))
      rw [hu, Option.getD_some] at hr
      exact .cons ((hr.eq_and_hasType_of_hasNoFn (hl₁_nf x hx).1).1 ▸ hu) (ih fun z hz => hm z (.tail _ hz))
  have hf₁ := h₁_lk (fun _ h => h) hvs₁
  have hl₂_eq : l₂.map sub.applyHLLCVar = ((Ω.applySubst sub).abs.map RegionAbs.absId).map backVar := by
    simp [l₂, State.applySubst, List.map_map, Function.comp_def, IdSubst.applyHLLCVar_backVar, RegionAbs.applySubst_absId]
  have hnd₂ : (l₂.map sub.applyHLLCVar).Nodup := by
    have hall := hsem.wf.wf_Ω.allUniqueAbs; unfold State.AllUniqueAbs at hall
    rw [hΩ] at hall; simp only [State.union, List.map_append] at hall
    exact hl₂_eq ▸ nodup_map_backVar (List.nodup_append.mp hall).2.1
  have hcz : ConsistentZip (Ω.loopAccVars.map sub.applyHLLCVar) (vs₁ ++ vs₂) := by
    show ConsistentZip ((l₁ ++ l₂).map sub.applyHLLCVar) (vs₁ ++ vs₂); rw [List.map_append]
    exact consistentZip_append hf₁ (fun y hy z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; obtain ⟨_, hA, rfl⟩ := List.mem_map.mp hz
      obtain ⟨A, _, rfl⟩ := List.mem_map.mp hA; rw [IdSubst.applyHLLCVar_backVar]; exact (hl₁_nf x hx).2 _) hnd₂
      (by have := hvs₂.length_eq; simpa [l₂] using this)
  have hf₂ := forall₂_lookup?_setList_of_consistentZip hcz S_out.ρ
  have hbs : ∀ p ∈ (Ω.loopAccVars.map sub.applyHLLCVar).zip (vs₁ ++ vs₂), S_out.ρ.lookup? p.1 = some p.2 ∨ ∃ a, p.1 = backVar a := fun p hp => by
    change p ∈ ((l₁ ++ l₂).map sub.applyHLLCVar).zip (vs₁ ++ vs₂) at hp
    rw [List.map_append, mem_zip_append_eq hf₁.length_eq, List.mem_append] at hp
    rcases hp with hp₁ | hp₂
    · exact .inl (mem_zip_of_forall₂_lookup? hf₁ hp₁)
    · obtain ⟨_, hA, heq⟩ := List.mem_map.mp (List.of_mem_zip hp₂).1
      obtain ⟨A, _, rfl⟩ := List.mem_map.mp hA; exact .inr ⟨_, heq.symm.trans (IdSubst.applyHLLCVar_backVar sub A.absId)⟩
  refine ⟨accTupleVal_eq_mkTupleVal_of_forall₂ hf₂, forall₂_mem_left hf₂, fun hk hwt_k => ?_⟩
  refine typedEvalEquiv_of_synthCont hprog hprog_fo (S₀ := S_out) (S₁ := { Ω := S_out.Ω, ρ := _ })
    hsem.toSemWF rfl (hk.applySubst hcall.inj) (hΩ.symm ▸ hwt_k.frame_applySubst hcall.inj Ω_f)
    (fun id w hg hb => by
      obtain ⟨hv, hlk, hty⟩ := hsem.env_wt id w hg hb
      exact ⟨hv, hlk, (lookup?_setList_nonBack_eq hbs (identToHLLC_ne_backVar id) rfl).trans hlk,
        valHasType_weaken_noFn_cs hty (eraseTySharp_hasNoFn w.ty)⟩)
    (fun σ τ_s hc => by
      obtain ⟨hv, hlk, _⟩ := hsem.sym_wt σ τ_s hc
      exact ⟨hv, hlk, (lookup?_setList_nonBack_eq hbs (symVar_ne_backVar σ) rfl).trans hlk⟩)
    (fun A' hA' => ?_)
  have hA'_u : A' ∈ Ω_f.abs ++ (Ω.applySubst sub).abs := by simpa [hΩ, State.union] using hA'
  rcases List.mem_append.mp hA'_u with hB | hA_sub
  · obtain ⟨f₀, hlk₀, hf₀⟩ := hsem.abs_wt A' hA'
    have hnot : backVar A'.absId ∉ ((Ω.loopAccVars.map sub.applyHLLCVar).zip (vs₁ ++ vs₂)).map Prod.fst := fun hm => by
      obtain ⟨⟨y, _⟩, hz, hy⟩ := List.mem_map.mp hm
      obtain ⟨x, hx, hxy⟩ := List.mem_map.mp (List.of_mem_zip hz).1
      rcases List.mem_append.mp hx with hx₁ | hx₂
      · exact (hl₁_nf x hx₁).2 A'.absId (hxy.trans hy)
      · obtain ⟨A, _, rfl⟩ := List.mem_map.mp hx₂; rw [IdSubst.applyHLLCVar_backVar] at hxy
        exact hcall.freshAbsId A.absId ⟨A', hB, (backVar_inj.mp (hxy.trans hy)).symm⟩
    exact ⟨f₀, f₀, hlk₀, (HLLCEnv.lookup?_setList_of_not_mem _ _ hnot).trans hlk₀, typedProgValRel_refl_of_closureSemWF hf₀⟩
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA_sub
    obtain ⟨f₀, hlk₀, _⟩ := hsem.abs_wt (A.applySubst sub) hA'
    rw [RegionAbs.applySubst_absId] at hlk₀ ⊢; rw [RegionAbs.backFnTy_applySubst]
    have hf₂_app : List.Forall₂ (fun x v => (S_out.ρ.setList ((Ω.loopAccVars.map sub.applyHLLCVar).zip (vs₁ ++ vs₂))).lookup? x = some v)
        (l₁.map sub.applyHLLCVar ++ l₂.map sub.applyHLLCVar) (vs₁ ++ vs₂) := by rw [← List.map_append]; exact hf₂
    obtain ⟨f₁, hlk₁, hrel⟩ := forall₂_abs_lookup_and_rel (forall₂_append_cancel_left hf₁.length_eq hf₂_app) hvs₂ hA
    rw [hl₂_ty A hA, hlk₀, Option.getD_some] at hrel; exact ⟨f₀, f₁, hlk₀, hlk₁, hrel⟩

theorem loopFixpoint_exit_typedEvalEquiv {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω_inv : State} {S_exit : List (Outcome × State)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr} {τ_out : HLLC.Ty}
    {S_inv_fr S_exit_fr : EnvState} {j : Nat} (hj : j < S_exit.length) (hlen : S_exit.length = K_exit.length)
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hΩ_inv : S_inv_fr.Ω = Ω_f.union (Ω_inv.applySubst sub)) (hsem_inv : S_inv_fr.TypedSemWF prog_hllc)
    (hwt_inv : ∃ Γ, EnvWellTyped Ω_inv Γ)
    (hΩ_e : S_exit_fr.Ω = Ω_f.union ((S_exit[j]'hj).2.applySubst sub)) (hsem_e : S_exit_fr.TypedSemWF prog_hllc)
    (hwt_e : ∃ Γ, EnvWellTyped (S_exit[j]'hj).2 Γ)
    (hwt_body : ContWellTyped prog_hllc Ω_inv e_body (loopBodyTy Ω_inv S_exit))
    (hk_exit : SynthCont (K_exit[j]'(hlen ▸ hj)))
    (hwt_exit : ContWellTyped prog_hllc (S_exit[j]'hj).2 (K_exit[j]'(hlen ▸ hj)) τ_out)
    (heq_b : TypedEvalEquiv prog_hllc (loopBodyTy Ω_inv S_exit)
      (((HLLC.Expr.inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]'hj).2.loopAccVars))).applySubst sub).substMany S_exit_fr.ρ)
      ((e_body.applySubst sub).substMany S_inv_fr.ρ)) :
    TypedEvalEquiv prog_hllc τ_out
      (((K_exit[j]'(hlen ▸ hj)).applySubst sub).substMany S_exit_fr.ρ)
      (((buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit).applySubst sub).substMany S_inv_fr.ρ) := by
  have hev_lhs : HLLC.StepEval prog_hllc 1
      (((HLLC.Expr.inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]'hj).2.loopAccVars))).applySubst sub).substMany S_exit_fr.ρ)
      (.val (.inr (valInj j S_exit.length (accTupleVal ((S_exit[j]'hj).2.loopAccVars.map sub.applyHLLCVar) S_exit_fr.ρ)))) :=
    by simpa using HLLC.StepEval.inrVal (stepEval_sumInj_accTupleExpr_applySubst_substMany prog_hllc 0 j S_exit.length sub
      fun _ hy => hsem_e.wf.lookup?_loopAccVars_applySubst_some hcall.inj hΩ_e hy)
  obtain ⟨m_b, w, hbody_ev, hrel⟩ := heq_b.val_fwd _ _ hev_lhs
  rcases hrel with ⟨_, _, ha, _, _⟩ | ⟨b₀, w', hb, rfl, hr_sum⟩; · cases ha
  injection hb with hb'; subst hb'
  have hj_map : j < (S_exit.map fun p => mkTupleTy (loopStateAccTys p.2)).length := by simp [hj]
  obtain ⟨u, rfl, hr_tup⟩ := valInj_typedProgValRel_left_inv hj_map (by simpa using hr_sum)
  obtain ⟨vs, rfl, hvs⟩ := accTupleVal_typedProgValRel_left_inv (loopStateAccVarTy (S_exit[j]'hj).2) sub S_exit_fr.ρ
    (S_exit[j]'hj).2.loopAccVars (by simpa [loopStateAccTys] using hr_tup)
  obtain ⟨hacc_eq, hbd_set, heq_set⟩ := setList_loopAccVars_props hprog hprog_fo hcall hΩ_e hsem_e hwt_e hvs
  refine heq_set hk_exit hwt_exit |>.trans_stepEquiv ⟨fun _ res hne hev => ?_, fun _ res hne hev => ?_⟩
  · exact (stepEval_buildLoopExpr_applySubst_exit_nondiv_iff sub hne (hlen ▸ hj) (by simp [hlen])
      (fun _ hx idx _ => State.loopAccVars_ne_tmpVar _ hx idx)
      (fun _ hy => hsem_inv.wf.lookup?_loopAccVars_applySubst_some hcall.inj hΩ_inv hy)
      ((hwt_body.exprNoTmpVars hwt_inv).applySubst sub)
      (fun _ hx idx _ => State.loopAccVars_ne_tmpVar _ (by simpa using hx) idx)
      (by simpa using hbd_set) ((hwt_exit.exprNoTmpVars hwt_e).applySubst sub)
      (fun _ hy hnot => False.elim (hnot (by simpa using hwt_exit.applySubst_hasVar_mem_loopAccVars hwt_e sub hy)))
      (by simpa [hlen, hacc_eq] using hbody_ev)).mpr ⟨_, hev⟩
  · exact (stepEval_buildLoopExpr_applySubst_exit_nondiv_iff sub hne (hlen ▸ hj) (by simp [hlen])
      (fun _ hx idx _ => State.loopAccVars_ne_tmpVar _ hx idx)
      (fun _ hy => hsem_inv.wf.lookup?_loopAccVars_applySubst_some hcall.inj hΩ_inv hy)
      ((hwt_body.exprNoTmpVars hwt_inv).applySubst sub)
      (fun _ hx idx _ => State.loopAccVars_ne_tmpVar _ (by simpa using hx) idx)
      (by simpa using hbd_set) ((hwt_exit.exprNoTmpVars hwt_e).applySubst sub)
      (fun _ hy hnot => False.elim (hnot (by simpa using hwt_exit.applySubst_hasVar_mem_loopAccVars hwt_e sub hy)))
      (by simpa [hlen, hacc_eq] using hbody_ev)).mp ⟨_, hev⟩

theorem loopFixpoint_continue_typedEvalEquiv {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω_inv : State} {S_exit : List (Outcome × State)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr} {τ_out : HLLC.Ty}
    {S_inv_fr S_next_fr : EnvState} (hlen : S_exit.length = K_exit.length)
    (hcall : CallFrameSubst sub Ω_init Ω_f)
    (hΩ_inv : S_inv_fr.Ω = Ω_f.union (Ω_inv.applySubst sub)) (hsem_inv : S_inv_fr.TypedSemWF prog_hllc)
    (hΩ_next : S_next_fr.Ω = Ω_f.union (Ω_inv.applySubst sub)) (hsem_next : S_next_fr.TypedSemWF prog_hllc)
    (hwt_inv : ∃ Γ, EnvWellTyped Ω_inv Γ)
    (hwt_exits : ∀ (j : Nat) (hj : j < S_exit.length), ∃ Γ, EnvWellTyped (S_exit[j]'hj).2 Γ)
    (hwt_body : ContWellTyped prog_hllc Ω_inv e_body (loopBodyTy Ω_inv S_exit))
    (hwt_exit : ∀ (j : Nat) (hj : j < S_exit.length), ContWellTyped prog_hllc (S_exit[j]'hj).2 (K_exit[j]'(hlen ▸ hj)) τ_out)
    (hk_loop : SynthCont (buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit))
    (hwt_loop : ContWellTyped prog_hllc Ω_inv (buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit) τ_out)
    (heq_b : TypedEvalEquiv prog_hllc (loopBodyTy Ω_inv S_exit)
      (((HLLC.Expr.inl (accTupleExpr Ω_inv.loopAccVars)).applySubst sub).substMany S_next_fr.ρ)
      ((e_body.applySubst sub).substMany S_inv_fr.ρ)) :
    TypedEvalEquiv prog_hllc τ_out
      (((buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit).applySubst sub).substMany S_next_fr.ρ)
      (((buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit).applySubst sub).substMany S_inv_fr.ρ) := by
  have hev_lhs : HLLC.StepEval prog_hllc 1
      (((HLLC.Expr.inl (accTupleExpr Ω_inv.loopAccVars)).applySubst sub).substMany S_next_fr.ρ)
      (.val (.inl (accTupleVal (Ω_inv.loopAccVars.map sub.applyHLLCVar) S_next_fr.ρ))) :=
    by simpa using HLLC.StepEval.inlVal (stepEval_accTupleExpr_applySubst_substMany prog_hllc 0 sub
      fun _ hy => hsem_next.wf.lookup?_loopAccVars_applySubst_some hcall.inj hΩ_next hy)
  obtain ⟨m_b, w, hbody_ev, hrel⟩ := heq_b.val_fwd _ _ hev_lhs
  rcases hrel with ⟨a₀, w', ha, rfl, hr_tup⟩ | ⟨_, _, hb, _, _⟩
  · injection ha with ha'; subst ha'
    obtain ⟨vs, rfl, hvs⟩ := accTupleVal_typedProgValRel_left_inv (loopStateAccVarTy Ω_inv) sub S_next_fr.ρ
      Ω_inv.loopAccVars (by simpa [loopStateAccTys] using hr_tup)
    obtain ⟨hacc_eq, hbd_set, heq_set⟩ := setList_loopAccVars_props hprog hprog_fo hcall hΩ_next hsem_next hwt_inv hvs
    have hiff : ∀ {res}, res ≠ .div →
        ((∃ m, HLLC.StepEval prog_hllc m (((buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit).applySubst sub).substMany S_inv_fr.ρ) res) ↔
        (∃ m', HLLC.StepEval prog_hllc m' (((buildLoopExpr Ω_inv.loopAccVars (S_exit.map fun p => p.2.loopAccVars) e_body K_exit).applySubst sub).substMany
          (S_next_fr.ρ.setList ((Ω_inv.loopAccVars.map sub.applyHLLCVar).zip vs))) res)) := fun hne =>
      stepEval_buildLoopExpr_applySubst_continue_nondiv_iff sub hne (by simp [hlen])
        (fun _ hx idx _ => State.loopAccVars_ne_tmpVar _ hx idx)
        (fun _ hy => hsem_inv.wf.lookup?_loopAccVars_applySubst_some hcall.inj hΩ_inv hy)
        hbd_set ((hwt_body.exprNoTmpVars hwt_inv).applySubst sub)
        (fun j hj _ hx idx _ => State.loopAccVars_ne_tmpVar _ (by simpa using hx) idx)
        (fun j hj => ((hwt_exit j (hlen.symm ▸ hj)).exprNoTmpVars (hwt_exits j (hlen.symm ▸ hj))).applySubst sub)
        (fun _ hy hnot => False.elim (hnot (hwt_body.applySubst_hasVar_mem_loopAccVars hwt_inv sub hy)))
        (fun j hj _ hy hnot => False.elim (hnot (by simpa using (hwt_exit j (hlen.symm ▸ hj)).applySubst_hasVar_mem_loopAccVars (hwt_exits j (hlen.symm ▸ hj)) sub hy)))
        (hacc_eq.symm ▸ hbody_ev)
    exact (heq_set hk_loop hwt_loop).trans_stepEquiv ⟨fun _ _ hne hev => (hiff hne).mpr ⟨_, hev⟩, fun _ _ hne hev => (hiff hne).mp ⟨_, hev⟩⟩
  · cases hb

/-! ## 5. Framed `.callSymbolic` `StepEquiv` Unpacking & Full Simulation -/

private theorem stepEquiv_substMany_foldr_bindParamSyms (prog_hllc : HLLC.Prog)
    (As : List RegionAbs) (k : HLLC.Expr) :
    ∀ (xs : List LLBC.Var) (paramVals : List Val) (hvs : List HLLC.Val) (ρ : HLLCEnv),
      List.Forall₂ (fun x hv => ρ.lookup? (progVar x) = some hv) xs hvs →
      List.Forall₂ (fun v_p hv => ValLiveAgree (v_p.expandShrLoans As) hv hv) paramVals hvs →
      StepEquiv prog_hllc
        (((xs.zip paramVals).foldr (fun (x, v_param) acc =>
          bindValSyms (v_param.expandShrLoans As) (.var (progVar x)) acc) k).substMany ρ)
        (k.substMany (bindParamSymsEnv (paramVals.zip hvs) As ρ))
  | [], [], [], _, _, _ => .refl prog_hllc _
  | _ :: _, _, [], _, hx, _ => by cases hx
  | [], _, _ :: _, _, hx, _ => by cases hx
  | _ :: _, [], _ :: _, _, _, hv => by cases hv
  | [], _ :: _, [], _, _, hv => by cases hv
  | x :: xs, v_p :: paramVals, hv :: hvs, ρ, .cons hlook hxs, .cons hagree hpvs => by
    dsimp only [List.zip_cons_cons, List.foldr_cons, bindParamSymsEnv]
    have he_x : HLLC.StepEval prog_hllc 1 (((HLLC.Expr.var (progVar x)).substMany ρ)) (.val hv) := by
      rw [Expr.substMany_var_of_lookup?_some hlook]; exact .val 0 hv
    have hxs' : List.Forall₂ (fun y w => (bindValSymsEnv (v_p.expandShrLoans As) hv ρ).lookup? (progVar y) = some w) xs hvs :=
      hxs.imp fun {y _} hl => (lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv ρ fun σ _ => progVar_ne_symVar y σ).trans hl
    exact (StepEquiv.substMany_bindValSyms he_x hagree fun σ _ => beq_false_of_ne (progVar_ne_symVar x σ)).trans
      (stepEquiv_substMany_foldr_bindParamSyms prog_hllc As k xs paramVals hvs _ hxs' hpvs)

private theorem stepEquiv_substMany_foldr_bindInitAbs (prog_hllc : HLLC.Prog)
    (absIds : List AbsId) (e_body : HLLC.Expr) (ρ : HLLCEnv) :
    StepEquiv prog_hllc
      ((absIds.foldr (fun absId acc =>
        HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body).substMany ρ)
      (e_body.substMany (bindInitAbsEnv absIds ρ)) := by
  induction absIds generalizing ρ with
  | nil => exact .refl prog_hllc _
  | cons a _ ih =>
    dsimp only [List.foldr_cons, bindInitAbsEnv]
    exact (StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _)).trans (ih _)

theorem stepEquiv_substMany_initSymWrapHLLC (prog_hllc : HLLC.Prog)
    (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val) (As : List RegionAbs)
    (hvs : List HLLC.Val) (e_body : HLLC.Expr)
    (hlen : fd.params.length = hvs.length) (hnodup : (fd.params.map Prod.fst).Nodup)
    (hagree : List.Forall₂ (fun v_p hv => ValLiveAgree (v_p.expandShrLoans As) hv hv) paramVals hvs) :
    StepEquiv prog_hllc
      ((initSymWrapHLLC fd absIds paramVals As e_body).substMany ((fd.params.map (fun p => progVar p.1)).zip hvs))
      (e_body.substMany (initSymHLLCEnv fd absIds paramVals As hvs)) :=
  (stepEquiv_substMany_foldr_bindParamSyms prog_hllc As _ (fd.params.map Prod.fst) paramVals hvs
    (initSymParamsEnv fd hvs) (lookup?_initSymHLLCEnv_progVar_forall₂ fd [] [] As hvs hnodup hlen) hagree).trans
    (stepEquiv_substMany_foldr_bindInitAbs prog_hllc absIds e_body _)

private theorem stepEquiv_substMany_buildCallExpr_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) (ρ_arg : HLLCEnv)
    {m_args m_body : Nat} {hvs vs_back : List HLLC.Val} {fd_hllc : HLLC.FunDecl} {hv_ret : HLLC.Val}
    (hargs : HLLC.StepEvalArgs prog_hllc m_args
      (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg)) (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc)
    (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) (.val (mkTupleVal (hv_ret :: vs_back))))
    (hlen_back : backVars.length = vs_back.length)
    (hdest_notmp : ∀ j, 1 ≤ j → dest ≠ tmpVar j)
    (hbacks_notmp : ∀ x ∈ backVars, ∀ j, 1 ≤ j → x ≠ tmpVar j)
    (hk_notmp : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false) :
    StepEquiv prog_hllc
      (((buildCallExpr Ω₀ dest fnName args backVars k).applySubst sub).substMany ρ_arg)
      ((k.applySubst sub).substMany
        ((ρ_arg.set (sub.applyHLLCVar dest) hv_ret).setList ((backVars.map sub.applyHLLCVar).zip vs_back))) := by
  unfold buildCallExpr; rw [letTuple_applySubst]
  have hcall_eq : (((HLLC.Expr.call fnName (args.map (translateOperand Ω₀))).applySubst sub).substMany ρ_arg) =
      .call fnName (args.map (fun op => ((translateOperand Ω₀ op).applySubst sub).substMany ρ_arg)) := by simp [List.map_map]
  have hcall_ev : HLLC.StepEval prog_hllc (max m_args m_body + 1)
      (((HLLC.Expr.call fnName (args.map (translateOperand Ω₀))).applySubst sub).substMany ρ_arg)
      (.val (mkTupleVal (hv_ret :: vs_back))) := by
    rw [hcall_eq]
    exact .callVal (HLLC.StepEvalArgs.mono_fuel (by omega) hargs nofun) hfind hlen_params
      (HLLC.StepEval.mono_fuel (Nat.le_max_right _ _) hbody nofun)
  simpa [HLLCEnv.setList] using StepEquiv.substMany_letTuple
    ((dest :: backVars).map sub.applyHLLCVar) (hv_ret :: vs_back) (body := k.applySubst sub) (ρ := ρ_arg) (tmpBase := 1)
    hcall_ev (by simp [hlen_back])
    (fun x hx j hj heq => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hy_tmp := (IdSubst.applyHLLCVar_eq_tmpVar_iff sub y j).mp heq
      rcases List.mem_cons.mp hy with rfl | hyb; exact hdest_notmp j hj hy_tmp; exact hbacks_notmp y hyb j hj hy_tmp)
    (fun j hj => (hasVar_tmpVar_applySubst sub k j).trans (hk_notmp j hj))

private theorem stepEquiv_substMany_foldr_defaultBackClosures_applySubst (prog_hllc : HLLC.Prog)
    (sub : IdSubst) (As : List RegionAbs) (k : HLLC.Expr) (ρ : HLLCEnv) :
    StepEquiv prog_hllc
      (((As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k).applySubst sub).substMany ρ)
      ((k.applySubst sub).substMany
        (ρ.setList ((As.map (fun A => backVar (sub.absId A.absId))).zip (defaultBackClosures As)))) := by
  induction As generalizing ρ with
  | nil => simp [defaultBackClosures, HLLCEnv.setList]; exact .refl _ _
  | cons A As ih =>
    let vA : HLLC.Val := .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))
    have hvA : (HLLC.Expr.val vA).applySubst sub = .val vA :=
      congrArg (fun v => HLLC.Expr.val (.lam (tmpVar 0) (.val v))) (defaultValOfHLLCTy_applySubst sub _)
    dsimp only [List.foldr_cons, defaultBackClosures, List.map_cons, List.zip_cons_cons, HLLCEnv.setList]
    rw [HLLC.Expr.applySubst_letIn, IdSubst.applyHLLCVar_backVar, hvA]
    exact (StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 vA)).trans (ih _)

private theorem hasVar_tmpVar_succ_foldr_defaultBackClosures_cs (As : List RegionAbs)
    {k : HLLC.Expr} {idx : Nat} (hk : k.hasVar (tmpVar idx) = Bool.false) :
    (As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
      (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k).hasVar (tmpVar idx) = Bool.false := by
  induction As with | nil => exact hk | cons _ _ ih => simp [HLLC.Expr.hasVar, ih]

private def applyCallSymbolicTupEnv_cs (sub : IdSubst) (fd : FunDecl) (As : List RegionAbs)
    (v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv) : HLLCEnv :=
  let hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  ((applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre).set (tmpVar 0) hv_ret).setList
    (((if hasMut then As.map (fun A => backVar A.absId) else []).map sub.applyHLLCVar).zip
      (if hasMut then backClosures else []))

private def applyCallSymbolicMidEnv_cs (sub : IdSubst) (fd : FunDecl) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv) : HLLCEnv :=
  bindValSymsEnv ((v_out.expandShrLoans As).applySubst sub) hv_ret
    (applyCallSymbolicTupEnv_cs sub fd As v_p u hv_p hv_ret backClosures ρ_pre)

private theorem lookup?_applyCallSymbolicTupEnv_cs_of_ne_backVar (sub : IdSubst) (fd : FunDecl)
    (As : List RegionAbs) (v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val)
    (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv) {y : Var} (hy : ∀ b, y ≠ backVar b) :
    (applyCallSymbolicTupEnv_cs sub fd As v_p u hv_p hv_ret backClosures ρ_pre).lookup? y =
      ((applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre).set (tmpVar 0) hv_ret).lookup? y := by
  refine lookup?_setList_of_forall_ne _ fun p hp heq => ?_
  obtain ⟨z, hz, hEq⟩ := List.mem_map.mp (List.of_mem_zip hp).1
  by_cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simp only [hm, ↓reduceIte, List.mem_map] at hz; obtain ⟨A, _, rfl⟩ := hz
    exact hy (sub.absId A.absId) ((IdSubst.applyHLLCVar_backVar sub A.absId ▸ hEq).trans heq).symm
  · simp [hm] at hz

private theorem substMany_translatePlaceUpdate_applyCallSymbolicMidEnv_cs (sub : IdSubst)
    (Ω₀ : State) (dest : Place) (fd : FunDecl) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) (hv_p hv_ret : HLLC.Val) (backClosures : List HLLC.Val) (ρ_pre : HLLCEnv) :
    (((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub).substMany
        (applyCallSymbolicMidEnv_cs sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre)) =
      (((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub).substMany
        ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set (tmpVar 0) hv_ret)) := by
  refine substMany_translatePlaceUpdate_applySubst_eq_of_eq sub Ω₀ dest ?_ fun q => ?_
  · change HLLC.Expr.substMany (.var (tmpVar 0)) _ = HLLC.Expr.substMany (.var (tmpVar 0)) _
    have hl : (applyCallSymbolicMidEnv_cs sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre).lookup? (tmpVar 0) = some hv_ret := by
      rw [applyCallSymbolicMidEnv_cs, lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _ fun σ _ => (symVar_ne_tmpVar σ 0).symm,
        lookup?_applyCallSymbolicTupEnv_cs_of_ne_backVar _ _ _ _ _ _ _ _ _ fun b => (backVar_ne_tmpVar b 0).symm]; simp
    rw [Expr.substMany_var_of_lookup?_some hl, Expr.substMany_var_of_lookup?_some (hv := hv_ret) (by simp)]
  · refine Expr.substMany_congr_lookup fun y hy => ?_
    have hy_notmp : ∀ idx, y ≠ tmpVar idx := fun idx h => by
      subst h; rw [(hasVar_tmpVar_applySubst sub (translatePlace Ω₀ q) idx).trans (hasVar_tmpVar_translatePlace Ω₀ q idx)] at hy; cases hy
    have hy_noback : ∀ b, y ≠ backVar b := fun b h => by
      subst h; rw [hasVar_backVar_translatePlace_applySubst sub Ω₀ q b] at hy; cases hy
    simp only [HLLCEnv.lookup?_set, hy_notmp 0, ↓reduceIte]
    exact lookup?_bindValSymsEnv_congr _ hv_ret (by rw [lookup?_applyCallSymbolicTupEnv_cs_of_ne_backVar _ _ _ _ _ _ _ _ _ hy_noback]; simp [hy_notmp 0])

private theorem stepEquiv_substMany_applyCallSymbolicHLLC_to_letUpd_applySubst
    {prog_hllc : HLLC.Prog} (sub : IdSubst) (Ω₀ : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    (k : HLLC.Expr) (ρ_pre : HLLCEnv)
    {m_p m_args m_body : Nat} {hv_p hv_ret : HLLC.Val} {hvs backClosures : List HLLC.Val} {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false → HLLC.StepEval prog_hllc m_p (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre) (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args (args.map fun op => ((translateOperand Ω₀ op).applySubst sub).substMany (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)) (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc) (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true → As.length = backClosures.length)
    (hk_notmp : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hshape_out : ValLiveAgree ((v_out.expandShrLoans As).applySubst sub) hv_ret hv_ret) :
    let k_backs := if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then k
      else As.foldr (fun A acc => HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
    StepEquiv prog_hllc
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany ρ_pre)
      ((HLLC.Expr.letIn (progVar (sub.var dest.rootVar)) ((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub) (k_backs.applySubst sub)).substMany
        (applyCallSymbolicMidEnv_cs sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre)) := by
  intro k_backs
  let hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
  let vs_back := if hasMut then backClosures else []
  let k_let := HLLC.Expr.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k_backs
  let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0)) k_let
  let k_call := buildCallExpr Ω₀ (tmpVar 0) fnName args backVars k_upd
  have h1 : StepEquiv prog_hllc (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany ρ_pre)
      ((k_call.applySubst sub).substMany (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)) := by
    unfold applyCallSymbolicHLLC applyCallSymbolicArgsEnv; cases hbot : v_p.isBot
    · simp only [Bool.false_eq_true, ↓reduceIte, HLLC.Expr.applySubst_letIn, IdSubst.applyHLLCVar_anonVar]
      exact StepEquiv.substMany_letIn_of_stepEval_val (hp hbot)
    · simp only [↓reduceIte]; exact .refl _ _
  have hk_upd_notmp : ∀ j, 1 ≤ j → k_upd.hasVar (tmpVar j) = Bool.false := fun j hj => by
    have hv0 : (HLLC.Expr.var (tmpVar 0)).hasVar (tmpVar j) = Bool.false := beq_false_of_ne (mt tmpVar_inj.mp (by omega))
    have hkb : k_backs.hasVar (tmpVar j) = Bool.false := by
      dsimp only [k_backs]; split; exact hk_notmp j hj; exact hasVar_tmpVar_succ_foldr_defaultBackClosures_cs As (hk_notmp j hj)
    exact hasVar_tmpVar_succ_bindValSyms _ hj hv0 (by simp [k_let, HLLC.Expr.hasVar, hkb, hasVar_tmpVar_translatePlaceUpdate Ω₀ dest hv0])
  have h2 : StepEquiv prog_hllc ((k_call.applySubst sub).substMany (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre))
      ((k_upd.applySubst sub).substMany (applyCallSymbolicTupEnv_cs sub fd As v_p u hv_p hv_ret backClosures ρ_pre)) := by
    simpa [applyCallSymbolicTupEnv_cs, IdSubst.applyHLLCVar_tmpVar, hasMut, backVars, vs_back] using
      stepEquiv_substMany_buildCallExpr_applySubst sub Ω₀ (tmpVar 0) fnName args backVars k_upd
        (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre) hargs hfind hlen_params (vs_back := vs_back) (hv_ret := hv_ret) hbody
        (by by_cases hm : hasMut <;> simp [backVars, vs_back, hm, hasMut, hlen_backs])
        (fun j hj => mt tmpVar_inj.mp (by omega))
        (fun x hx j _ => by by_cases hm : hasMut; (simp only [backVars, hm, ↓reduceIte, List.mem_map] at hx; obtain ⟨A, _, rfl⟩ := hx; exact backVar_ne_tmpVar A.absId j); simp [backVars, hm] at hx)
        hk_upd_notmp
  have hltup : (applyCallSymbolicTupEnv_cs sub fd As v_p u hv_p hv_ret backClosures ρ_pre).lookup? (tmpVar 0) = some hv_ret := by
    rw [lookup?_applyCallSymbolicTupEnv_cs_of_ne_backVar _ _ _ _ _ _ _ _ _ fun b => (backVar_ne_tmpVar b 0).symm]; simp
  have h3 : StepEquiv prog_hllc ((k_upd.applySubst sub).substMany (applyCallSymbolicTupEnv_cs sub fd As v_p u hv_p hv_ret backClosures ρ_pre))
      ((k_let.applySubst sub).substMany (applyCallSymbolicMidEnv_cs sub fd As v_out v_p u hv_p hv_ret backClosures ρ_pre)) := by
    dsimp only [k_upd, applyCallSymbolicMidEnv_cs]; rw [bindValSyms_applySubst]; change StepEquiv _ (((bindValSyms _ (.var (tmpVar 0)) _)).substMany _) _
    exact StepEquiv.substMany_bindValSyms (by rw [Expr.substMany_var_of_lookup?_some hltup]; exact .val 0 hv_ret) hshape_out fun σ _ => beq_false_of_ne (symVar_ne_tmpVar σ 0).symm
  have hklet_eq : k_let.applySubst sub = HLLC.Expr.letIn (progVar (sub.var dest.rootVar)) ((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub) (k_backs.applySubst sub) := by simp [k_let]
  exact hklet_eq ▸ (h1.trans h2).trans h3

theorem stepEquiv_substMany_applyCallSymbolicHLLC_applySubst {prog_hllc : HLLC.Prog}
    (sub : IdSubst) (Ω₀ : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr) (ρ_pre : HLLCEnv)
    {m_p m_args m_body m_upd : Nat} {hv_p hv_ret hv_upd : HLLC.Val} {hvs backClosures : List HLLC.Val} {fd_hllc : HLLC.FunDecl}
    (hp : v_p.isBot = Bool.false → HLLC.StepEval prog_hllc m_p (((translatePlace Ω₀ dest).applySubst sub).substMany ρ_pre) (.val hv_p))
    (hargs : HLLC.StepEvalArgs prog_hllc m_args (args.map fun op => ((translateOperand Ω₀ op).applySubst sub).substMany (applyCallSymbolicArgsEnv sub v_p u hv_p ρ_pre)) (.inr hvs))
    (hfind : prog_hllc.findFun? fnName = some fd_hllc) (hlen_params : fd_hllc.params.length = hvs.length)
    (hbody : HLLC.StepEval prog_hllc m_body (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) (.val (finalContVal fd hv_ret backClosures)))
    (hlen_backs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true → As.length = backClosures.length)
    (hk_notmp : ExprNoTmpVars k)
    (hshape_out : ValLiveAgree ((v_out.expandShrLoans As).applySubst sub) hv_ret hv_ret)
    (hupd : HLLC.StepEval prog_hllc m_upd (((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).applySubst sub).substMany
      ((applyCallSymbolicSymsEnv sub As v_out v_p u hv_p hv_ret ρ_pre).set (tmpVar 0) hv_ret)) (.val hv_upd)) :
    StepEquiv prog_hllc
      (((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).applySubst sub).substMany ρ_pre)
      ((k.applySubst sub).substMany
        (applyCallSymbolicPostEnv sub dest fd As v_out v_p u hv_p hv_ret hv_upd backClosures ρ_pre)) := by
  have heq := stepEquiv_substMany_applyCallSymbolicHLLC_to_letUpd_applySubst sub Ω₀ dest fnName
    args fd As v_out v_p u k ρ_pre hp hargs hfind hlen_params hbody hlen_backs (fun j _ => hk_notmp j) hshape_out
  rw [← substMany_translatePlaceUpdate_applyCallSymbolicMidEnv_cs sub Ω₀ dest fd As v_out v_p u hv_p hv_ret backClosures ρ_pre] at hupd
  refine (heq.trans (StepEquiv.substMany_letIn_of_stepEval_val hupd)).trans ?_
  cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine (stepEquiv_substMany_foldr_defaultBackClosures_applySubst prog_hllc sub As k _).trans (.of_eq ?_)
    unfold applyCallSymbolicPostEnv callPostBackClosures
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    refine Expr.substMany_congr_lookup fun y hy => HLLCEnv.lookup?_setList_congr ?_
    have hy0 : y ≠ tmpVar 0 := fun h => by subst h; rw [(hasVar_tmpVar_applySubst sub k 0).trans (hk_notmp 0)] at hy; cases hy
    simp only [HLLCEnv.lookup?_set]; split; · rfl
    exact lookup?_bindValSymsEnv_congr _ hv_ret (by simp [applyCallSymbolicTupEnv_cs, hm, HLLCEnv.setList, hy0])
  · simp only [↓reduceIte]
    refine .of_eq (Expr.substMany_congr_lookup fun y hy => ?_)
    have hy0 : y ≠ tmpVar 0 := fun h => by subst h; rw [(hasVar_tmpVar_applySubst sub k 0).trans (hk_notmp 0)] at hy; cases hy
    by_cases hb : ∃ b, y = backVar b
    · rcases hb with ⟨b, rfl⟩
      simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar _ b).symm, ↓reduceIte]
      rw [applyCallSymbolicMidEnv_cs, lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _ fun σ _ => (symVar_ne_backVar σ b).symm]
      unfold applyCallSymbolicTupEnv_cs applyCallSymbolicPostEnv callPostBackClosures
      simp only [hm, ↓reduceIte, List.map_map, show (sub.applyHLLCVar ∘ fun A : RegionAbs => backVar A.absId) = fun A => backVar (sub.absId A.absId) from funext fun A => IdSubst.applyHLLCVar_backVar sub A.absId]
      refine HLLCEnv.lookup?_setList_congr ?_
      simp only [HLLCEnv.lookup?_set, backVar_ne_tmpVar b 0, (progVar_ne_backVar _ b).symm, ↓reduceIte]
      exact (lookup?_applyCallSymbolicSymsEnv_of_ne_symVar _ _ _ _ _ _ _ _ fun σ => (symVar_ne_backVar σ b).symm).symm
    · have hnb : ∀ b, y ≠ backVar b := fun b h => hb ⟨b, h⟩
      rw [lookup?_applyCallSymbolicPostEnv_of_ne_backVar _ _ _ _ _ _ _ _ _ _ _ _ hnb]
      simp only [HLLCEnv.lookup?_set]; split; · rfl
      exact lookup?_bindValSymsEnv_congr _ hv_ret (by rw [lookup?_applyCallSymbolicTupEnv_cs_of_ne_backVar _ _ _ _ _ _ _ _ _ hnb]; simp [hy0])

/-! ## 5B. `EnvWT` Preservation, `finalContHLLC_contWellTyped`, and `callSymbolic` HLLC Bridges -/

theorem EvalOpEnv.lookup?_ident {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S op v S') (id : Ident) :
    S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id) := by
  induction heval with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hcopy => exact hcopy.lookup?_unchanged.2 id
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalRvalEnv.lookup?_ident {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hrv : EvalRvalEnv m S rv v S') (id : Ident) :
    S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id) := by
  cases hrv with
  | op h | unOpNeg h | unOpNot h => exact h.lookup?_ident id
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact (h₁.lookup?_ident id).trans (h₀.lookup?_ident id)
  | mutBorrow _ _ _ _ _ _ _ | sharedBorrow _ _ _ _ _ _ | reservedBorrow _ _ _ _ _ => rfl
  | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    simpa [EnvState.stepTo, identToHLLC_ne_symVar id] using h.lookup?_ident id
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    simpa [EnvState.stepTo, identToHLLC_ne_symVar id] using (h₁.lookup?_ident id).trans (h₀.lookup?_ident id)

theorem EvalArgsEnv.lookup?_ident {m : SymMode} {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgsEnv m S ops vs S') (id : Ident) :
    S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id) := by
  induction hargs with
  | nil _ => rfl
  | cons hhd _ ih => exact ih.trans (hhd.lookup?_ident id)

private theorem update_isSome_and_notBot {Ω Ω' : State} {h : Hole} {u w_new : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w_new = some Ω')
    (hnb : ∀ x, h = .id x → w_new.isBot = Bool.false → u.isBot = Bool.false) :
    (∀ id, (Ω' id).isSome = (Ω id).isSome) ∧
      (∀ id w', Ω' id = some w' → w'.isBot = Bool.false → ∃ w, Ω id = some w ∧ w.isBot = Bool.false) := by
  induction h generalizing u w_new with
  | id x =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    refine ⟨fun id => by by_cases he : id = x <;> simp [State.set_apply, he, hlook], fun id w' hg' hnb' => ?_⟩
    by_cases he : id = x
    · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨u, hlook, hnb id rfl hnb'⟩
    · rw [State.set_ne _ _ he] at hg'; exact ⟨w', hg', hnb'⟩
  | abs _ _ =>
    dsimp [State.update] at hupd; split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    cases hupd; exact ⟨fun _ => rfl, fun id w' hg' hnb' => ⟨w', hg', hnb'⟩⟩
  | step h₀ δ ih =>
    cases δ <;> dsimp [State.lookup, State.update] at hlook hupd <;>
      (cases hl₀ : Ω.lookup h₀ with
       | none => rw [hl₀] at hupd; cases hupd
       | some u₀ =>
         rw [hl₀] at hlook hupd; cases u₀ <;> dsimp only at hlook hupd <;> try contradiction
         cases hlook; exact ih hl₀ hupd fun _ _ _ => rfl)

theorem EvalOp.isSome_and_notBot {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (h : EvalOp m Ω op v Ω') :
    (∀ id, (Ω' id).isSome = (Ω id).isSome) ∧
      (∀ id w', Ω' id = some w' → w'.isBot = Bool.false → ∃ w, Ω id = some w ∧ w.isBot = Bool.false) := by
  induction h with
  | move _ hlook _ hupd _ => exact update_isSome_and_notBot hlook hupd fun _ _ hb => nomatch hb
  | copy _ _ | const _ => exact ⟨fun _ => rfl, fun _ w' hg hnb => ⟨w', hg, hnb⟩⟩
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨fun id => (ih₁.1 id).trans (ih₀.1 id), fun id w' hg hnb => by
      obtain ⟨w₁, hg₁, hnb₁⟩ := ih₁.2 id w' hg hnb; exact ih₀.2 id w₁ hg₁ hnb₁⟩

theorem EvalRval.isSome_and_notBot {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (h : EvalRval m Ω rv v Ω') :
    (∀ id, (Ω' id).isSome = (Ω id).isSome) ∧
      (∀ id w', Ω' id = some w' → w'.isBot = Bool.false → ∃ w, Ω id = some w ∧ w.isBot = Bool.false) := by
  cases h with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ => exact h.isSome_and_notBot
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact ⟨fun id => (h₁.isSome_and_notBot.1 id).trans (h₀.isSome_and_notBot.1 id), fun id w' hg hnb => by
      obtain ⟨w₁, hg₁, hnb₁⟩ := h₁.isSome_and_notBot.2 id w' hg hnb
      exact h₀.isSome_and_notBot.2 id w₁ hg₁ hnb₁⟩
  | @mutBorrow _ _ _ v₀ _ _ _ hlook hvalid _ hupd _ =>
    exact update_isSome_and_notBot hlook hupd fun _ _ _ => by
      cases v₀ <;> simp [Val.canTakeMutBor, Val.isBot] at hvalid ⊢
  | sharedBorrow _ hlook hvalid _ hupd | reservedBorrow _ hlook hvalid _ hupd =>
    exact update_isSome_and_notBot hlook hupd fun _ _ _ => Val.isBot_false_of_canTakeImmBor hvalid

theorem EvalArgs.isSome_and_notBot {m : SymMode} {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (h : EvalArgs m Ω ops vs Ω') :
    (∀ id, (Ω' id).isSome = (Ω id).isSome) ∧
      (∀ id w', Ω' id = some w' → w'.isBot = Bool.false → ∃ w, Ω id = some w ∧ w.isBot = Bool.false) := by
  induction h with
  | nil _ => exact ⟨fun _ => rfl, fun _ w' hg hnb => ⟨w', hg, hnb⟩⟩
  | cons hhd _ ih =>
    exact ⟨fun id => (ih.1 id).trans (hhd.isSome_and_notBot.1 id), fun id w' hg hnb => by
      obtain ⟨w₁, hg₁, hnb₁⟩ := ih.2 id w' hg hnb; exact hhd.isSome_and_notBot.2 id w₁ hg₁ hnb₁⟩

theorem envWT_of_framed_envTypesPreserved {S S' : EnvState} {Ω_f Ω₀ Ω₁ : State} {sub : IdSubst}
    (henv : S.EnvWT)
    (hρ : ∀ id, S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id))
    (hΩ : S.Ω = Ω_f.union (Ω₀.applySubst sub)) (hΩ' : S'.Ω = Ω_f.union (Ω₁.applySubst sub))
    (hinj : sub.Injective) (htys : Ω₀.envTypesPreserved Ω₁ = Bool.true)
    (hdom_nb : (∀ id, (Ω₁ id).isSome = (Ω₀ id).isSome) ∧
      (∀ id w₁, Ω₁ id = some w₁ → w₁.isBot = Bool.false → ∃ w₀, Ω₀ id = some w₀ ∧ w₀.isBot = Bool.false)) :
    S'.EnvWT := by
  intro id w' hg' hnb'
  rw [hΩ', State.union_apply] at hg'
  cases hs₁ : (Ω₁.applySubst sub) id with
  | some _ =>
    rw [hs₁, Option.some_or, Option.some.injEq] at hg'; subst hg'
    obtain ⟨id₀, w₁, rfl, hg₁, rfl⟩ := State.applySubst_apply_of_some hinj hs₁
    obtain ⟨w₀, hg₀, hnb₀⟩ := hdom_nb.2 id₀ w₁ hg₁ (by simpa using hnb')
    have hmem₀ := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₀.env) (k := id₀) (v := w₀)).mpr hg₀
    have heq_r : EqUpToRegions (stateValTy Ω₁ w₁) (stateValTy Ω₀ w₀) := by
      have hall := (List.all_eq_true.mp htys) (id₀, w₀) hmem₀
      simpa [hg₁] using hall
    have hg_u : S.Ω (sub.applyIdent id₀) = some (w₀.applySubst sub) := by
      rw [hΩ]; exact State.union_apply_of_right_some (by simpa [hg₀] using Ω₀.applySubst_apply hinj id₀)
    obtain ⟨hv, hlk, hwt⟩ := henv _ _ hg_u (by simpa using hnb₀)
    have hty_eq : eraseTySharp (w₁.applySubst sub).ty = eraseTySharp (w₀.applySubst sub).ty := by
      simpa [Val.applySubst_ty, stateValTy, eraseTySharp_eraseRegions] using eraseTySharp_eq_of_eqUpToRegions heq_r
    exact ⟨hv, (hρ _).trans hlk, hty_eq ▸ hwt⟩
  | none =>
    rw [hs₁, Option.none_or] at hg'
    have hs₀ : (Ω₀.applySubst sub) id = none := by
      cases h : (Ω₀.applySubst sub) id with
      | none => rfl
      | some _ =>
        obtain ⟨id₀, w₀, rfl, hg₀, _⟩ := State.applySubst_apply_of_some hinj h
        have his₁ : (Ω₁ id₀).isSome = Bool.true := (hdom_nb.1 id₀).trans (by simp [hg₀])
        obtain ⟨w₁, hg₁⟩ := Option.isSome_iff_exists.mp his₁
        rw [Ω₁.applySubst_apply hinj id₀, hg₁] at hs₁; cases hs₁
    obtain ⟨hv, hlk, hwt⟩ := henv id w' (by rw [hΩ, State.union_apply, hs₀, Option.none_or]; exact hg') hnb'
    exact ⟨hv, (hρ id).trans hlk, hwt⟩

theorem substSym_isBot_and_ty {w v_sub : Val} {σ : SymId}
    (hv_nb : v_sub.isBot = Bool.false)
    (hσ : ∀ τ', w.containsSymWithTy σ τ' = Bool.true → eraseTySharp τ' = eraseTySharp v_sub.ty) :
    (Val.substSym σ v_sub w).isBot = w.isBot ∧ eraseTySharp (Val.substSym σ v_sub w).ty = eraseTySharp w.ty := by
  induction w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact ⟨rfl, rfl⟩
  | sym σ' τ' =>
    cases hc : (σ' == σ && v_sub.sizeof == τ'.sizeof)
    · simp [Val.substSym, hc]
    · simp only [Val.substSym, hc, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hv_nb, (hσ τ' (by simp [Val.containsSymWithTy, hc.1])).symm⟩
  | left u τ₁ ih | right u τ₁ ih | borrowMut _ u ih | loanShr _ u ih =>
    obtain ⟨_, hty⟩ := ih fun τ' hs => hσ τ' (by simpa [Val.containsSymWithTy] using hs)
    exact ⟨rfl, by simp [Val.substSym, Val.ty, hty]⟩
  | pair u₀ u₁ ih₀ ih₁ =>
    obtain ⟨_, h₀⟩ := ih₀ fun τ' hs => hσ τ' (by simp [Val.containsSymWithTy, hs])
    obtain ⟨_, h₁⟩ := ih₁ fun τ' hs => hσ τ' (by simp [Val.containsSymWithTy, hs])
    exact ⟨rfl, by simp [Val.substSym, Val.ty, h₀, h₁]⟩

theorem ifSymbolic_envWT {prog_hllc : HLLC.Prog} {S_op : EnvState} {σ' : SymId} (b : Bool) {b₀ : Bool}
    (hS_op : S_op.SemWF prog_hllc) (henv : S_op.EnvWT)
    (hlk_b : S_op.ρ.lookup? (symVar σ') = some (.lit (.bool b₀))) :
    (S_op.substSymEnv σ' (if b then .true else .false)).EnvWT := by
  intro id w' hg' hnb'
  simp only [EnvState.substSymEnv, State.substSym_apply, Option.map_eq_some_iff] at hg'
  obtain ⟨w, hg, rfl⟩ := hg'
  have hσ : ∀ τ', w.containsSymWithTy σ' τ' = Bool.true →
      eraseTySharp τ' = eraseTySharp (if b then Val.true else Val.false).ty := fun τ' hs => by
    obtain ⟨hv, hlk, hty⟩ := hS_op.sym_wt σ' τ' (.inl ⟨id, w, hg, hs⟩)
    cases hlk_b.symm.trans hlk
    generalize eraseTySharp τ' = t at hty ⊢; cases hty; cases b <;> rfl
  obtain ⟨hnb_eq, hty_eq⟩ := substSym_isBot_and_ty (by cases b <;> rfl) hσ
  obtain ⟨hv, hlk, hwt⟩ := henv id w hg (hnb_eq.symm.trans hnb')
  exact ⟨hv, by simpa [identToHLLC_ne_symVar id σ'] using hlk, hty_eq.symm ▸ hwt⟩

theorem matchSymbolic_envWT {S : EnvState} {σ' σ_br : SymId} {τ₀ τ₁ : Ty} {v_sub : Val} {hv_br : HLLC.Val}
    (hΩ : S.Ω.WF) (henv : S.EnvWT) (hcon₀ : S.Ω.containsSymWithTy σ' (.sum τ₀ τ₁))
    (hv_nb : v_sub.isBot = Bool.false) (hv_ty : eraseTySharp v_sub.ty = eraseTySharp (.sum τ₀ τ₁)) :
    (S.substSymBindEnv σ' v_sub σ_br hv_br).EnvWT := by
  intro id w' hg' hnb'
  simp only [EnvState.substSymBindEnv, State.substSym_apply, Option.map_eq_some_iff] at hg'
  obtain ⟨w, hg, rfl⟩ := hg'
  have hσ : ∀ τ', w.containsSymWithTy σ' τ' = Bool.true → eraseTySharp τ' = eraseTySharp v_sub.ty :=
    fun τ' hs => (congrArg eraseTySharp (hΩ.containsSymWithTy_unique (.inl ⟨id, w, hg, hs⟩) hcon₀)).trans hv_ty.symm
  obtain ⟨hnb_eq, hty_eq⟩ := substSym_isBot_and_ty hv_nb hσ
  obtain ⟨hv, hlk, hwt⟩ := henv id w hg (hnb_eq.symm.trans hnb')
  exact ⟨hv, by simpa [identToHLLC_ne_symVar id σ_br, identToHLLC_ne_symVar id σ'] using hlk, hty_eq.symm ▸ hwt⟩

theorem overwrite_and_save_envWT {prog_hllc : HLLC.Prog} {S' : EnvState} {Ω'' : State}
    {p : Place} {h_u : Hole} {v_new v_p' : Val} {u' : Unnamed} {ρ'_out : HLLCEnv}
    (hS' : S'.TypedSemWF prog_hllc)
    (hS_fin : (S'.stepTo (Ω''.set (.unnamed u') v_p') ρ'_out).SemWF prog_hllc)
    (hres : ResolvePlace S'.Ω .mut p h_u) (hlook : S'.Ω.lookup h_u = some v_p')
    (hoverwrite : v_p'.canOverwriteInAssign = Bool.true)
    (hupd : S'.Ω.update h_u v_new = some Ω'') (hnd_new : v_new.hasNoDeadLeaves = Bool.true)
    (hty_eq : (v_p'.isBot = Bool.false ∨ ∀ x, h_u ≠ .id x) → eraseTySharp v_new.ty = eraseTySharp v_p'.ty)
    (hwrite : ApplyAssignWriteEnv S'.Ω Ω'' p h_u v_p' u' S'.ρ ρ'_out) :
    (S'.stepTo (Ω''.set (.unnamed u') v_p') ρ'_out).EnvWT := by
  by_cases hcase : v_p'.isBot = Bool.false ∨ ∀ x, h_u ≠ .id x
  · have hty := hty_eq hcase
    have hnb_imp : ∀ x, h_u = .id x → v_new.isBot = Bool.false → v_p'.isBot = Bool.false :=
      fun x hx _ => hcase.elim id fun hne => absurd hx (hne x)
    cases hwrite with
    | isBot hbot href =>
      refine href.preserves_envWT (fun id w' hg' hnb' => ?_) hS_fin.wf.wf_Ω
        (fun σ τ hs => by rw [← href.lookup?_symVar σ]; exact hS_fin.sym_wt σ τ hs)
      by_cases hu : id = .unnamed u'
      · subst hu; rw [State.set_self] at hg'; cases hg'; cases hbot.symm.trans hnb'
      · rw [State.set_ne _ _ hu] at hg'
        obtain ⟨w, hg, hnb_w, hty_w⟩ := env_ty_of_update hlook hupd hty hnb_imp hg' hnb'
        obtain ⟨hv, hlk, hwt⟩ := hS'.env_wt id w hg hnb_w; exact ⟨hv, hlk, hty_w ▸ hwt⟩
    | @notBot hv_p? _ hnotBot heval_vp href =>
      have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
      have hnb : v_p'.notBotOrLoanMut = Bool.true := by
        cases v_p' <;> simp_all [Val.canOverwriteInAssign, Val.hasOuterLoan, Val.isBot, Val.notBotOrLoanMut]
      obtain ⟨hv_p, _, hhv_p⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS'.wf
        (SymProjConsistent.of_read_sub hS'.wf.wf_Ω.allUniqueAbs hS'.wf.uniqueLoanShr fun _ _ hr => hr)
        (fun _ => rfl) (fun _ _ => rfl) hres hlook hnb
      have hvp_eq : hv_p? = some hv_p := by
        cases heval_vp with
        | someHole _ hev => obtain ⟨hep, hevp⟩ := hhv_p.1 hnotAbs; rw [hep] at hev; exact hev.det hevp
        | noneHole hnone _ =>
          obtain ⟨_, _⟩ := holeToExprHLLC_ne_none hnotAbs
          dsimp [holeToExprStateHLLC] at hnone; rw [hlook, Option.map_some] at hnone
          cases v_p' with
          | bot _ | loanMut _ _ => cases hnb
          | loanShr _ _ => cases hoverwrite
          | borrowMut _ w => cases w <;> simp_all [Val.stripLoans]
          | _ => simp_all [Val.stripLoans]
      subst hvp_eq
      refine href.preserves_envWT (fun id w' hg' hnb' => ?_) hS_fin.wf.wf_Ω
        (fun σ τ hs => by rw [← href.lookup?_symVar σ]; exact hS_fin.sym_wt σ τ hs)
      by_cases hu : id = .unnamed u'
      · subst hu; rw [State.set_self] at hg'; cases hg'
        exact ⟨hv_p, by simp [identToHLLC, HLLCEnv.setOpt], hS'.valHasType_of_evalHoleOrVal hlook (.inl rfl) heval_vp⟩
      · rw [State.set_ne _ _ hu] at hg'
        obtain ⟨w, hg, hnb_w, hty_w⟩ := env_ty_of_update hlook hupd hty hnb_imp hg' hnb'
        obtain ⟨hv, hlk, hwt⟩ := hS'.env_wt id w hg hnb_w
        have hne_u : identToHLLC id ≠ anonVar u' := fun h => hu (identToHLLC_inj.mp h)
        exact ⟨hv, (HLLCEnv.lookup?_setOpt_of_ne S'.ρ hne_u (some hv_p)).trans hlk, hty_w ▸ hwt⟩
  · have hb : v_p'.isBot = Bool.true := by cases h : v_p'.isBot; exact False.elim (hcase (.inl h)); rfl
    obtain ⟨x, hx⟩ := Classical.not_forall.mp (mt Or.inr hcase)
    obtain rfl : h_u = .id x := Classical.not_not.mp hx
    have hx_eq : x = .var p.rootVar := by generalize hh : Hole.id x = h₀ at hres; cases hres <;> cases hh; rfl
    subst hx_eq; simp only [State.update, Option.some.injEq] at hupd; subst hupd
    cases hwrite with
    | notBot hnb _ _ => cases hb.symm.trans hnb
    | isBot _ href =>
      intro id w' hg' hnb'
      by_cases hu : id = .unnamed u'
      · subst hu; dsimp [EnvState.stepTo] at hg'; rw [State.set_self] at hg'; cases hg'; cases hb.symm.trans hnb'
      · by_cases hr : id = .var p.rootVar
        · subst hr; have hg'' := hg'; dsimp [EnvState.stepTo] at hg''
          rw [State.set_ne _ _ hu, State.set_self] at hg''; cases hg''
          exact hS_fin.valHasType_id_of_noDeadLeaves hg' hnb' hnd_new
        · have hg₀ : S'.Ω id = some w' := by
            dsimp [EnvState.stepTo] at hg'; rwa [State.set_ne _ _ hu, State.set_ne _ _ hr] at hg'
          have hlk_eq : ρ'_out.lookup? (identToHLLC id) = S'.ρ.lookup? (identToHLLC id) := by
            cases href with
            | inactive _ => rfl
            | active _ _ _ => exact HLLCEnv.lookup?_setOpt_of_ne _ (fun h => hr (identToHLLC_inj.mp h)) _
          rw [EnvState.ρ_stepTo, hlk_eq]; exact hS'.env_wt id w' hg₀ hnb'

private theorem map_fst_zip_eq {α β : Type} : ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => congrArg (_ :: ·) (map_fst_zip_eq xs ys (Nat.succ.inj h))

private theorem map_snd_zip_eq {α β : Type} : ∀ (xs : List α) (ys : List β), xs.length = ys.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => congrArg (_ :: ·) (map_snd_zip_eq xs ys (Nat.succ.inj h))

private theorem mutBorrowTysAt_eq_nil_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) (ρ : RegionVar) :
    τ.mutBorrowTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasBorrows, Ty.mutBorrowTysAt]

private theorem projOutput_ty_and_loans {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) :
    v.isBot = Bool.false ∧ eraseTySharp v.ty = eraseTySharp τ ∧
      ∀ ρ, (A ρ).flatMap Val.activeBorrowsMutTyped = [] ∧
        ((A ρ).flatMap Val.activeLoansMutTyped).map Prod.snd = τ.mutBorrowTysAt ρ := by
  induction h with
  | symbolic hnb => exact ⟨rfl, rfl, fun ρ => ⟨rfl, (mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb ρ).symm⟩⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨rfl, by simp [Val.ty, eraseTySharp, ih₀.2.1, ih₁.2.1], fun ρ =>
      ⟨by simp [List.flatMap_append, (ih₀.2.2 ρ).1, (ih₁.2.2 ρ).1],
       by simp [List.flatMap_append, Ty.mutBorrowTysAt, (ih₀.2.2 ρ).2, (ih₁.2.2 ρ).2]⟩⟩
  | @shared ρ₀ _ _ _ hnb =>
    exact ⟨rfl, rfl, fun ρ => by
      by_cases hr : ρ = ρ₀ <;> simp [hr, Val.activeBorrowsMutTyped, Val.activeLoansMutTyped, Ty.mutBorrowTysAt, mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb]⟩
  | @«mut» ρ₀ _ _ _ hnb =>
    exact ⟨rfl, rfl, fun ρ => by
      by_cases hr : ρ = ρ₀
      · subst hr; simp [Val.activeBorrowsMutTyped, Val.activeLoansMutTyped, Ty.mutBorrowTysAt, mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb]
      · simp [hr, Ne.symm hr, Ty.mutBorrowTysAt, mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb]⟩

private theorem initExtern_loans_borrows {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (h : InitExtern Ω τ A) :
    ∀ ρ, (A ρ).flatMap Val.activeLoansMutTyped = [] ∧
      ((A ρ).flatMap Val.activeBorrowsMutTyped).map Prod.snd = τ.mutBorrowTysAt ρ := by
  induction h with
  | symbolic hnb => exact fun ρ => ⟨rfl, (mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb ρ).symm⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact fun ρ => ⟨by simp [List.flatMap_append, (ih₀ ρ).1, (ih₁ ρ).1],
      by simp [List.flatMap_append, Ty.mutBorrowTysAt, (ih₀ ρ).2, (ih₁ ρ).2]⟩
  | @shared ρ₀ _ _ hnb =>
    exact fun ρ => by
      by_cases hr : ρ = ρ₀ <;> simp [hr, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Ty.mutBorrowTysAt, mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb]
  | @«mut» ρ₀ _ _ hnb =>
    exact fun ρ => by
      by_cases hr : ρ = ρ₀
      · subst hr; simp [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Ty.mutBorrowTysAt, Val.ty, mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb]
      · simp [hr, Ne.symm hr, Ty.mutBorrowTysAt, mutBorrowTysAt_eq_nil_of_hasBorrows_false hnb]

private theorem initExternList_loans_borrows {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (h : InitExternList Ω τs A) :
    ∀ ρ, (A ρ).flatMap Val.activeLoansMutTyped = [] ∧
      ((A ρ).flatMap Val.activeBorrowsMutTyped).map Prod.snd = τs.flatMap (fun τ => τ.mutBorrowTysAt ρ) := by
  induction h with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons hhd _ _ ih =>
    exact fun ρ => ⟨by simp [List.flatMap_append, (initExtern_loans_borrows hhd ρ).1, (ih ρ).1],
      by simp [List.flatMap_append, (initExtern_loans_borrows hhd ρ).2, (ih ρ).2]⟩

theorem finalContHLLC_contWellTyped {prog_hllc : HLLC.Prog} {fd : FunDecl}
    {absIds : List AbsId} {A_ext : RegionVar → List Val} {Ω₀ Ω' Ω₁ : State}
    (hlenAbs : absIds.length = fd.regions.length)
    (hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext)
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    ContWellTyped prog_hllc Ω₁ (finalContHLLC fd absIds) (eraseReturnTy fd) := by
  intro Γ₁ ⟨L₁, _, hw₁⟩
  match hfinal with
  | .mk (v_out := v_out) (A_out_ret := A_out_ret) hret₀ _ hA_sig =>
    subst hA_sig
    obtain ⟨hvo_nb, hvo_ty_eq, hm_ret⟩ := projOutput_ty_and_loans hret₀
    have hext_p := initExternList_loans_borrows hext
    let A_sig : List RegionAbs := (absIds.zip fd.regions).map fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := A_out_ret ρ ++ A_ext ρ }
    have habs_sig : (fd.finalSymState v_out A_sig).abs = A_sig := by
      simp [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty]
    have he_ret : HLLC.HasType prog_hllc Γ₁
        (if fd.retTy == .unit then .val (.lit .unit) else .var (progVar fd.retVar)) (eraseTySharp fd.retTy) := by
      by_cases hu : fd.retTy == .unit
      · simp only [hu, ↓reduceIte]; rw [beq_iff_eq.mp hu]; exact .val .litUnit
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        have hlk := hw₁.env_wt (.var fd.retVar) v_out (by simp [FunDecl.finalSymState]) hvo_nb
        exact .var (hlk.trans (congrArg some ((valHLLCTy_eq_eraseTySharp_ty L₁ v_out).trans hvo_ty_eq)))
    unfold finalContHLLC eraseReturnTy
    cases fd.params.any (fun (_, τ) => τ.hasMutBorrows)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact he_ret
    · simp only [↓reduceIte]
      have habsIds : A_sig.map RegionAbs.absId = absIds := by
        rw [List.map_map]; exact (List.map_congr_left (g := Prod.fst) fun ⟨_, _⟩ _ => rfl).trans (map_fst_zip_eq _ _ hlenAbs)
      have hbackTys : A_sig.map RegionAbs.backFnTy = fd.regions.map (fun ρ =>
          HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
            (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))) := by
        conv => rhs; rw [← map_snd_zip_eq _ _ hlenAbs, List.map_map]
        dsimp only [A_sig]; rw [List.map_map]
        refine List.map_congr_left fun ⟨_, ρ⟩ _ => ?_
        simp [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
          RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, (hm_ret ρ).1, (hm_ret ρ).2, (hext_p ρ).1, (hext_p ρ).2]
      have htup : HLLC.HasType prog_hllc Γ₁ (mkTupleExpr (absIds.map fun id => .var (backVar id)))
          (mkTupleTy (fd.regions.map fun ρ => .fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
            (mkTupleTy ((fd.params.map Prod.snd).flatMap fun τ => τ.mutBorrowTysAt ρ)))) := by
        rw [← habsIds, List.map_map, ← hbackTys]
        exact hasType_mkTupleExpr (argsHaveType_of_forall A_sig (fun A => .var (backVar A.absId)) RegionAbs.backFnTy
          fun A hA => .var (hw₁.abs_wt A (by rwa [habs_sig])))
      cases absIds with
      | nil =>
        cases hregs : fd.regions with
        | nil => exact he_ret
        | cons _ _ => rw [hregs] at hlenAbs; simp at hlenAbs
      | cons _ _ =>
        cases hregs : fd.regions with
        | nil => rw [hregs] at hlenAbs; simp at hlenAbs
        | cons _ _ => rw [hregs] at htup; exact .pair he_ret htup

/-! ## 6. Call-Framed HLLC Call Preservation (`callSymbolic_hllc_framed_preserves`) -/

private theorem ValSymRho.congr_sym {ρ₁ ρ₂ : HLLCEnv} {v_m v_a : Val}
    (heq : ∀ σ, v_a.containsSym σ = Bool.true → ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (hvs : ValSymRho ρ₁ v_m v_a) : ValSymRho ρ₂ v_m v_a := by
  induction v_a generalizing v_m with
  | sym σ τ =>
    cases v_m <;> try exact hvs
    all_goals exact (heq σ (by simp [Val.containsSym])).trans hvs
  | pair a b iha ihb =>
    cases v_m with
    | pair m₀ m₁ => exact ⟨iha (fun σ h => heq σ (by simp [Val.containsSym, h])) hvs.1,
        ihb (fun σ h => heq σ (by simp [Val.containsSym, h])) hvs.2⟩
    | _ => exact hvs
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    cases v_m <;> try exact hvs
    all_goals exact ih (fun σ h => heq σ (by simpa [Val.containsSym] using h)) hvs
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => cases v_m <;> trivial

private theorem StateSymRho.congr_sym {ρ₁ ρ₂ : HLLCEnv} {Ω_m Ω_a : State}
    (heq : ∀ σ, ¬ Ω_a.FreshSym σ → ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (hs : StateSymRho ρ₁ Ω_m Ω_a) : StateSymRho ρ₂ Ω_m Ω_a where
  env_rel id v_m v_a hm ha := (hs.env_rel id v_m v_a hm ha).congr_sym
    fun σ hc => heq σ fun hf => hf (.inl ⟨id, v_a, ha, hc⟩)
  abs_rel := by
    have haux : ∀ (as_m as_a : List RegionAbs),
        (∀ A ∈ as_a, A ∈ Ω_a.abs) →
        List.Forall₂ (fun A_m A_a => List.Forall₂ (ValSymRho ρ₁) A_m.vals A_a.vals) as_m as_a →
        List.Forall₂ (fun A_m A_a => List.Forall₂ (ValSymRho ρ₂) A_m.vals A_a.vals) as_m as_a := by
      intro as_m as_a hmem hrel; induction hrel with
      | nil => exact .nil
      | @cons A_m A_a _ _ hvals _ ih =>
        have hA := hmem A_a List.mem_cons_self
        have hv_aux : ∀ (ws_m ws_a : List Val), (∀ w ∈ ws_a, w ∈ A_a.vals) →
            List.Forall₂ (ValSymRho ρ₁) ws_m ws_a → List.Forall₂ (ValSymRho ρ₂) ws_m ws_a := by
          intro ws_m ws_a hw hr; induction hr with
          | nil => exact .nil
          | @cons u_m u_a _ _ hu _ ihw =>
            exact .cons (hu.congr_sym fun σ hc => heq σ fun hf =>
              hf (.inr ⟨A_a, hA, List.any_eq_true.mpr ⟨u_a, hw u_a List.mem_cons_self, hc⟩⟩))
              (ihw fun w h => hw w (List.mem_cons_of_mem _ h))
        exact .cons (hv_aux _ _ (fun _ h => h) hvals) (ih fun A h => hmem A (List.mem_cons_of_mem _ h))
    exact haux _ _ (fun _ h => h) hs.abs_rel

private theorem CopyValEnv.lookup?_sym_of_disj {m : SymMode} {S : EnvState} {v w : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v w ρ') {σ : SymId} (hnot : w.containsSym σ = Bool.false) :
    ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ) := by
  induction h with
  | scalar _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih => exact ih hnot
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.containsSym] using hnot)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hnot
    exact (ih₁ hnot.2).trans (ih₀ hnot.1)
  | @sym _ _ σ' _ _ _ _ _ =>
    simp only [Val.containsSym, beq_eq_false_iff_ne] at hnot
    simp [mt symVar_inj.mp hnot]

private theorem CopyValEnv.lift_coarsen_symRho {m : SymMode} {S_a : EnvState} (Ω_m : State)
    {v_m v_a v'_a : Val} {ρ'_a : HLLCEnv}
    (hc : StateCoarsen Ω_m S_a.Ω) (hs : StateSymRho S_a.ρ Ω_m S_a.Ω)
    (hin : ∀ σ, v_a.containsSym σ = Bool.true → ¬ S_a.Ω.FreshSym σ)
    (hvc : ValCoarsen v_m v_a) (hvs : ValSymRho S_a.ρ v_m v_a)
    (hcopy : CopyValEnv m S_a v_a v'_a ρ'_a) :
    ∃ v'_m, CopyVal .llbc Ω_m v_m v'_m ∧ ValCoarsen v'_m v'_a ∧ ValSymRho ρ'_a v'_m v'_a ∧
      StateSymRho ρ'_a Ω_m S_a.Ω := by
  induction hcopy generalizing v_m with
  | scalar _ l => cases hvc; exact ⟨.lit l, .scalar l, .lit l, trivial, hs⟩
  | sharedBorrow _ ℓ τ => cases hvc; exact ⟨.borrowShr ℓ τ, .sharedBorrow ℓ τ, .borrowShr ℓ τ, trivial, hs⟩
  | sharedLoan _ ih =>
    cases hvc with | loanShr _ g =>
      obtain ⟨w, hcm, g', s', hs'⟩ := ih hc hs (fun σ h => hin σ (by simpa [Val.containsSym] using h)) g hvs
      exact ⟨w, .sharedLoan hcm, g', s', hs'⟩
  | sumLeft _ ih =>
    cases hvc with | left _ g =>
      obtain ⟨w, hcm, g', s', hs'⟩ := ih hc hs (fun σ h => hin σ (by simpa [Val.containsSym] using h)) g hvs
      exact ⟨.left w _, .sumLeft hcm, .left _ g', s', hs'⟩
  | sumRight _ ih =>
    cases hvc with | right _ g =>
      obtain ⟨w, hcm, g', s', hs'⟩ := ih hc hs (fun σ h => hin σ (by simpa [Val.containsSym] using h)) g hvs
      exact ⟨.right w _, .sumRight hcm, .right _ g', s', hs'⟩
  | @pair _ _ _ _ _ _ _ h₀ h₁ hdisj ih₀ ih₁ =>
    cases hvc with | pair g₀ g₁ =>
      obtain ⟨u₀, hcm₀, g'₀, s'₀, hs₁⟩ := ih₀ hc hs (fun σ h => hin σ (by simp [Val.containsSym, h])) g₀ hvs.1
      have hvs₁' := hvs.2.congr_sym fun σ h => h₀.lookup?_unchanged.1 σ (hin σ (by simp [Val.containsSym, h]))
      obtain ⟨u₁, hcm₁, g'₁, s'₁, hs₂⟩ := ih₁ hc hs₁ (fun σ h => hin σ (by simp [Val.containsSym, h])) g₁ hvs₁'
      exact ⟨.pair u₀ u₁, .pair hcm₀ hcm₁ (fun σ _ => Val.containsSym_eq_false_of_isSymFree g'₁.isSymFree_left σ),
        .pair g'₀ g'₁, ⟨s'₀.congr_sym fun σ h => h₁.lookup?_sym_of_disj (hdisj σ h), s'₁⟩, hs₂⟩
  | @sym _ _ σ' _ hv _ hfresh hlook =>
    cases hvc with | toSym hp hsf hs_eq hty =>
      have hv_eq : hv = v_m.evalPlainSymFree := Option.some.inj (hlook.symm.trans (ValSymRho.sym_iff.mp hvs))
      exact ⟨v_m, CopyVal.llbc_iff_copy.mpr (Val.copy_self_of_plain_symFree hp hsf),
        .toSym hp hsf hs_eq hty, ValSymRho.sym_iff.mpr (by simp [hv_eq]),
        hs.congr_sym fun σ₁ hnf => by
          have hne : symVar σ₁ ≠ symVar σ' := mt symVar_inj.mp fun he => hnf (he ▸ hfresh)
          simp [hne]⟩

private theorem EvalOpEnv.lookup?_sym_of_fresh_disj {m : SymMode} {S S' : EnvState} {op : Operand} {w : Val}
    (h : EvalOpEnv m S op w S') (hu : S.Ω.AllUniqueAbs) {σ : SymId} (hf : S.Ω.FreshSym σ)
    (hnot : w.containsSym σ = Bool.false) :
    S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ) := by
  induction h with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hcopy => exact hcopy.lookup?_sym_of_disj hnot
  | sumLeft _ ih | sumRight _ ih => exact ih hu hf (by simpa [Val.containsSym] using hnot)
  | @pair _ _ _ _ _ _ _ h₀ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hnot
    exact (ih₁ (h₀.toEvalOp.preserves_allUniqueAbs hu) (h₀.toEvalOp.freshSym_imp hu hf) hnot.2).trans
      (ih₀ hu hf hnot.1)

private theorem EvalOpEnv.lift_coarsen_symRho {m : SymMode} {S_a S'_a : EnvState} {Ω_m : State}
    (hu_a : S_a.Ω.AllUniqueAbs)
    {op : Operand} {v_a : Val} (hc : StateCoarsen Ω_m S_a.Ω) (hs : StateSymRho S_a.ρ Ω_m S_a.Ω)
    (heval : EvalOpEnv m S_a op v_a S'_a) :
    ∃ v_m Ω'_m, EvalOp .llbc Ω_m op v_m Ω'_m ∧ ValCoarsen v_m v_a ∧ ValSymRho S'_a.ρ v_m v_a ∧
      StateCoarsen Ω'_m S'_a.Ω ∧ StateSymRho S'_a.ρ Ω'_m S'_a.Ω := by
  induction heval generalizing Ω_m with
  | @move _ _ p _ _ hres hlook hvalid hupd hsize =>
    obtain ⟨v_m, hlook_m, hvc⟩ := hc.lookup_of_right hlook
    obtain ⟨Ω'_m, hupd_m, hc'⟩ := hc.update_of_right hupd (.bot p.ty)
    exact ⟨v_m, Ω'_m, .move (ResolvePlace.lift_stateCoarsen hc hres) hlook_m
      (hvc.canTakeMutBor_eq.trans hvalid) hupd_m (hvc.sizeof_eq.trans hsize),
      hvc, StateSymRho.lookup_of_both hc hs hlook_m hlook, hc',
      StateSymRho.update hc hs hupd_m hupd trivial⟩
  | copy hread hcopy =>
    cases hread with | mk hres hlook hsize =>
      obtain ⟨v₀_m, hlook_m, hvc₀⟩ := hc.lookup_of_right hlook
      obtain ⟨v'_m, hcopy_m, hvc', hvs', hs'⟩ := CopyValEnv.lift_coarsen_symRho Ω_m hc hs
        (fun σ h hf => hf (EnvState.containsSym_of_lookup hlook h)) hvc₀
        (StateSymRho.lookup_of_both hc hs hlook_m hlook) hcopy
      exact ⟨v'_m, Ω_m, .copy (.mk (ResolvePlace.lift_stateCoarsen hc hres) hlook_m (hvc₀.sizeof_eq.trans hsize)) hcopy_m,
        hvc', hvs', hc, hs'⟩
  | const l => exact ⟨.lit l, Ω_m, .const l, .lit l, trivial, hc, hs⟩
  | sumLeft _ ih =>
    obtain ⟨v_m, Ω'_m, he_m, hvc, hvs, hc', hs'⟩ := ih hu_a hc hs
    exact ⟨.left v_m _, Ω'_m, .sumLeft he_m, .left _ hvc, hvs, hc', hs'⟩
  | sumRight _ ih =>
    obtain ⟨v_m, Ω'_m, he_m, hvc, hvs, hc', hs'⟩ := ih hu_a hc hs
    exact ⟨.right v_m _, Ω'_m, .sumRight he_m, .right _ hvc, hvs, hc', hs'⟩
  | @pair _ S₁_a _ _ _ _ _ h₀ h₁ hdisj ih₀ ih₁ =>
    have hu₁ := h₀.toEvalOp.preserves_allUniqueAbs hu_a
    obtain ⟨v₀_m, Ω₁_m, he₀, hvc₀, hvs₀, hc₁, hs₁⟩ := ih₀ hu_a hc hs
    obtain ⟨v₁_m, Ω₂_m, he₁, hvc₁, hvs₁, hc₂, hs₂⟩ := ih₁ hu₁ hc₁ hs₁
    have hvs₀' := hvs₀.congr_sym fun σ h => by
      by_cases hf : S₁_a.Ω.FreshSym σ
      · exact h₁.lookup?_sym_of_fresh_disj hu₁ hf
          (hdisj σ h fun id w hg => Bool.eq_false_iff.mpr fun hc' => hf (.inl ⟨id, w, hg, hc'⟩))
      · exact (h₁.lookup?_unchanged hu₁).1 σ hf
    exact ⟨.pair v₀_m v₁_m, Ω₂_m, .pair he₀ he₁ (fun σ _ _ => Val.containsSym_eq_false_of_isSymFree hvc₁.isSymFree_left σ),
      .pair hvc₀ hvc₁, ⟨hvs₀', hvs₁⟩, hc₂, hs₂⟩

private theorem evalVal_congr_symFree {Ω : State} {ρ₁ ρ₂ : HLLCEnv} {w : Val} {hv : HLLC.Val}
    (hsf : w.isSymFree = Bool.true)
    (hsym_shr : ∀ ℓ z, Ω.findSharedLoanVal? ℓ = some z → z.isSymFree = Bool.true)
    (hev : EvalVal Ω ρ₁ w (some hv)) : EvalVal Ω ρ₂ w (some hv) := by
  generalize hout : (some hv : Option HLLC.Val) = out at hev
  induction hev generalizing hv with
  | lit l => simp only [Option.some.injEq] at hout; subst hout; exact .lit l
  | sym _ _ => simp [Val.isSymFree] at hsf
  | @pair _ _ a? b? _ _ ih₀ ih₁ =>
    rcases a? with _ | a <;> rcases b? with _ | b <;> simp only [pairHLLCOpt, Option.some.injEq, reduceCtorEq] at hout
    subst hout; simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    exact .pair (ih₀ hsf.1 rfl) (ih₁ hsf.2 rfl)
  | @left _ τ a? _ ih =>
    rcases a? with _ | a <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hout
    subst hout; exact .left τ (ih hsf rfl)
  | @right _ τ a? _ ih =>
    rcases a? with _ | a <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hout
    subst hout; exact .right τ (ih hsf rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hsf hout)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hsf hout)
  | borrowShr τ hf _ ih => exact .borrowShr τ hf (ih (hsym_shr _ _ hf) hout)
  | borrowRes τ hf _ ih => exact .borrowRes τ hf (ih (hsym_shr _ _ hf) hout)
  | bot _ | loanMut _ _ | ignored _ => cases hout

private theorem bindVars_evalOp_and_loanShr {Ω₀ Ω₁ : State} {op : Operand} {w : Val}
    (bs : List (Var × Val)) (hnodup : (bs.map Prod.fst).Nodup)
    (hop : EvalOp .llbc Ω₀ op w Ω₁) (hsf_w : w.isSymFree = Bool.true)
    (hfresh : ∀ p ∈ bs, Ω₀ (.var p.1) = none)
    (hclean : ∀ p ∈ bs, p.2.isSymFree = Bool.true ∧ ∀ ℓ, p.2.containsLoanShr ℓ = Bool.false)
    (hu₁ : Ω₁.UniqueLoanShr) :
    EvalOp .llbc (Ω₀.bindVars bs) op w (Ω₁.bindVars bs) ∧
      (Ω₁.bindVars bs).UniqueLoanShr ∧
      (∀ ℓ, (Ω₁.bindVars bs).findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ) := by
  induction bs generalizing Ω₀ Ω₁ with
  | nil => exact ⟨hop, hu₁, fun _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hx₀ : Ω₀ (.var x) = none := hfresh _ List.mem_cons_self
    have hx₁ : Ω₁ (.var x) = none := (hop.var_none_iff x).mpr hx₀
    obtain ⟨_, hv_nl⟩ := hclean _ List.mem_cons_self
    have hf₁ : ∀ ℓ, (Ω₁.set (.var x) v).findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ :=
      fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hu₁ ℓ) (fun _ hw => by cases hx₁.symm.trans hw) (hv_nl ℓ)
    have hu₁' : (Ω₁.set (.var x) v).UniqueLoanShr := fun ℓ =>
      (hu₁ ℓ).of_set_zero_general (.var x) (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hv_nl ℓ))
    obtain ⟨hop', hu_tl, hf_tl⟩ := ih hnodup.2 (hop.set_var_of_none hsf_w hx₀ v)
      (fun p hp => by
        have hne : Ident.var p.1 ≠ .var x := fun he => hnodup.1 (Ident.var.inj he ▸ List.mem_map_of_mem hp)
        rw [State.set_ne _ _ hne]; exact hfresh p (List.mem_cons_of_mem _ hp))
      (fun p hp => hclean p (List.mem_cons_of_mem _ hp)) hu₁'
    exact ⟨hop', hu_tl, fun ℓ => (hf_tl ℓ).trans (hf₁ ℓ)⟩

private theorem EvalArgsEnv.findSharedLoanVal?_eq {m : SymMode} {S S' : EnvState}
    {ops : List Operand} {vs : List Val} (hS : S.WF) (h : EvalArgsEnv m S ops vs S') (ℓ : Loan) :
    S'.Ω.findSharedLoanVal? ℓ = S.Ω.findSharedLoanVal? ℓ := by
  induction h with
  | nil => rfl
  | cons hhd _ ih =>
    exact (ih (hhd.preserves_wf hS)).trans
      ((hhd.toEvalOp.preserves_loanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean).2.2 ℓ)

private theorem isSymFree_of_findSharedLoan? {v z : Val} {ℓ : Loan}
    (hsf : v.isSymFree = Bool.true) (hf : v.findSharedLoan? ℓ = some z) : z.isSymFree = Bool.true := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ' == ℓ
    · simp [he] at hf; exact hf ▸ hsf
    · simp [he] at hf; exact ih hsf hf
  | pair a b iha ihb =>
    simp only [Val.isSymFree, Bool.and_eq_true, Val.findSharedLoan?] at hsf hf
    cases ha : a.findSharedLoan? ℓ with
    | some _ => rw [ha] at hf; injection hf with h; subst h; exact iha hsf.1 ha
    | none => rw [ha] at hf; exact ihb hsf.2 hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hsf hf
  | lit _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem evalArgs_coarsen_hllc {prog_hllc : HLLC.Prog} {S_m S_a : EnvState}
    {Ω_c Ω_n_a : State} {ρ_eval : HLLCEnv} {args : List Operand} {argVals : List Val}
    (hc₀ : EnvStateCoarsen S_m S_a) (hsym_c : SymProjConsistent Ω_c S_a.Ω)
    (hid_eq : ∀ x, ρ_eval.lookup? (progVar x) = S_a.ρ.lookup? (progVar x))
    (hsym_eq : ∀ σ, ¬ S_a.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S_a.ρ.lookup? (symVar σ))
    (hargs : EvalArgs .llbcSharp S_a.Ω args argVals Ω_n_a) :
    ∃ S_n_m S_n_a vs_m hvs,
      S_n_a.Ω = Ω_n_a ∧ EvalArgsEnv .llbcSharp S_a args argVals S_n_a ∧
      EvalArgs .llbc S_m.Ω args vs_m S_n_m.Ω ∧
      (∀ id, S_n_m.ρ.lookup? (identToHLLC id) = S_m.ρ.lookup? (identToHLLC id)) ∧
      (∀ b, S_n_m.ρ.lookup? (backVar b) = S_m.ρ.lookup? (backVar b)) ∧
      List.Forall₂ ValCoarsen vs_m argVals ∧ EnvStateCoarsen S_n_m S_n_a ∧ SymProjConsistent Ω_c S_n_a.Ω ∧
      HLLC.StepEvalArgs prog_hllc 1 (args.map fun op => (translateOperand Ω_c op).substMany ρ_eval) (.inr hvs) ∧
      List.Forall₂ (fun v_m hv => EvalVal S_n_m.Ω S_n_m.ρ v_m (some hv)) vs_m hvs := by
  induction args generalizing S_m S_a argVals with
  | nil =>
    cases hargs
    exact ⟨S_m, S_a, [], [], rfl, .nil S_a, .nil S_m.Ω, fun _ => rfl, fun _ => rfl, .nil,
      hc₀, hsym_c, .nil 0, .nil⟩
  | cons op ops' ih =>
    cases hargs with | @cons _ Ω₁_a _ _ _ v_a vs_a hop_a htail =>
    obtain ⟨ρ₁_a, hop_env⟩ := hop_a.exists_env hc₀.wf_a.toRhoWF
    let S₁_a := S_a.stepTo Ω₁_a ρ₁_a
    have hwf₁_a : S₁_a.WF := hop_env.preserves_wf hc₀.wf_a
    obtain ⟨hv, hs_op, hev_a, hsym_c₁⟩ :=
      translateOperand_stepEval_of_symProjConsistent prog_hllc hc₀.wf_a hsym_c hid_eq hsym_eq hop_env
    obtain ⟨v_m, Ω₁_m, hop_m, hvc, hvs_op, hc₁_st, hs₁⟩ :=
      EvalOpEnv.lift_coarsen_symRho hc₀.wf_a.wf_Ω.allUniqueAbs hc₀.coarsen hc₀.sym_ρ hop_env
    obtain ⟨ρ₁_m, hop_m_env⟩ := hop_m.exists_env hc₀.wf_m.toRhoWF
    let S₁_m := S_m.stepTo Ω₁_m ρ₁_m
    obtain ⟨u_s, u_i, u_b, _⟩ := hop_env.lookup?_unchanged hc₀.wf_a.wf_Ω.allUniqueAbs
    obtain ⟨_, um_i, um_b, _⟩ := hop_m_env.lookup?_unchanged hc₀.wf_m.wf_Ω.allUniqueAbs
    have hc₁ : EnvStateCoarsen S₁_m S₁_a :=
      ⟨hop_m_env.preserves_wf hc₀.wf_m, hwf₁_a, hc₁_st, hs₁, fun A hA => by
        obtain ⟨x₀, b₀, x₁, b₁, hm, ha, hcl⟩ := hc₀.abs_ρ A (hop_a.abs_eq hc₀.wf_a.wf_Ω.allUniqueAbs ▸ hA)
        exact ⟨x₀, b₀, x₁, b₁, (um_b A.absId).trans hm, (u_b A.absId).trans ha, hcl⟩⟩
    have hev_m₁ : EvalVal S₁_m.Ω S₁_m.ρ v_m (some hv) := hc₁.evalVal_of_right hvc hvs_op hev_a
    obtain ⟨S_n_m, S_n_a, vs_m, hvs, hΩ_na, hargs_env_tl, hargs_m_tl, hid_tl, hb_tl, hvcs, hc_n, hsym_cn, hs_tl, hevs_tl⟩ :=
      ih hc₁ hsym_c₁ (fun x => (hid_eq x).trans (u_i (.var x)).symm)
        (fun σ hf₁ => (hsym_eq σ (mt (hop_a.freshSym_imp hc₀.wf_a.wf_Ω.allUniqueAbs) hf₁)).trans
          (u_s σ (mt (hop_a.freshSym_imp hc₀.wf_a.wf_Ω.allUniqueAbs) hf₁)).symm) htail
    have hshr_m : ∀ ℓ, S_n_m.Ω.findSharedLoanVal? ℓ = S₁_m.Ω.findSharedLoanVal? ℓ := fun ℓ => by
      obtain ⟨_, htl_env⟩ := hargs_m_tl.exists_env hc₁.wf_m.toRhoWF
      exact EvalArgsEnv.findSharedLoanVal?_eq hc₁.wf_m htl_env ℓ
    have hsf_shr : ∀ ℓ z, S_n_m.Ω.findSharedLoanVal? ℓ = some z → z.isSymFree = Bool.true := fun ℓ z hf => by
      have hm_in : ∀ {α β} {R : α → β → Prop} {xs : List α} {ys : List β},
          List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y, R x y := by
        intro _ _ _ _ _ hr; induction hr with
        | nil => nofun
        | cons h _ iht => intro x hx; rcases List.mem_cons.mp hx with rfl | hm; exact ⟨_, h⟩; exact iht x hm
      rcases (State.findSharedLoanVal?_eq_some_iff (hc_n.wf_m.uniqueLoanShr ℓ)).mp hf with
        ⟨id, w, hg, hfind⟩ | ⟨A, hA, w, hw, hfind⟩
      · obtain ⟨_, _, hwc⟩ := hc_n.coarsen.get_of_left hg
        exact isSymFree_of_findSharedLoan? hwc.isSymFree_left hfind
      · obtain ⟨_, hAc⟩ := hm_in hc_n.coarsen.abs_rel A hA
        obtain ⟨_, hwc⟩ := hm_in hAc.vals_rel w hw
        exact isSymFree_of_findSharedLoan? hwc.isSymFree_left hfind
    exact ⟨S_n_m, S_n_a, v_m :: vs_m, hv :: hvs, hΩ_na, .cons hop_env hargs_env_tl, .cons hop_m hargs_m_tl,
      fun id => (hid_tl id).trans (um_i id), fun b => (hb_tl b).trans (um_b b),
      .cons hvc hvcs, hc_n, hsym_cn, .consVal hs_op hs_tl,
      .cons (evalVal_congr_symFree hvc.isSymFree_left hsf_shr (hev_m₁.congr_findSharedLoanVal?_eq hshr_m)) hevs_tl⟩

private theorem EvalArgsEnv.preserves_wf {m : SymMode} {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hS : S.WF) (h : EvalArgsEnv m S ops vs S') : S'.WF := by
  induction h with
  | nil => exact hS
  | cons hhd _ ih => exact ih (hhd.preserves_wf hS)

private theorem EvalArgsEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : SymMode}
    {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hS : S.SemWF prog_hllc) (h : EvalArgsEnv m S ops vs S') : S'.SemWF prog_hllc := by
  induction h with
  | nil => exact hS
  | cons hhd _ ih => exact ih (hhd.preserves_semWF_and_out_wt hS).1

private theorem valHasType_of_isPlainVal_evalVal {Ω : State} {ρ : HLLCEnv} {v : Val} {out : Option HLLC.Val} {hv : HLLC.Val}
    (hp : v.isPlainVal = Bool.true) (hsf : v.isSymFree = Bool.true)
    (hev : EvalVal Ω ρ v out) (hout : out = some hv) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  induction hev generalizing hv with
  | lit l => cases hout; exact evalLit_valHasType [] l
  | sym _ _ => cases hsf
  | @pair _ _ a? b? _ _ iha ihb =>
    simp only [Val.isPlainVal, Val.isSymFree, Bool.and_eq_true] at hp hsf
    rcases a? with _ | a <;> rcases b? with _ | b <;>
      simp only [pairHLLCOpt, Option.some.injEq, reduceCtorEq] at hout
    subst hout; exact .pair (iha hp.1 hsf.1 rfl) (ihb hp.2 hsf.2 rfl)
  | @left _ _ a? _ ih =>
    rcases a? with _ | a <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hout
    subst hout; exact .inl (ih hp hsf rfl)
  | @right _ _ a? _ ih =>
    rcases a? with _ | a <;> simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hout
    subst hout; exact .inr (ih hp hsf rfl)
  | borrowMut _ _ _ | loanShr _ _ _ | borrowShr _ _ _ _ | borrowRes _ _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    cases hp

private theorem WellTypedArg.props_hllc {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (ht : WellTypedArg Ω regions v τ) :
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ {ρ hv}, v.isSymFree = Bool.true →
      (∀ ℓ z, Ω.findSharedLoanVal? ℓ = some z → z.isSymFree = Bool.true) →
      Ω.AllUniqueAbs → Ω.UniqueLoanShr → EvalVal Ω ρ v (some hv) →
      HLLC.ValHasType [] hv (eraseTySharp τ)) := by
  have hnl : ∀ {u : Val}, u.isPlainVal = Bool.true → ∀ ℓ, u.containsLoanShr ℓ = Bool.false := by
    intro u hu ℓ; induction u <;> simp_all [Val.isPlainVal, Val.containsLoanShr]
  induction ht with
  | symbolic _ hp _ hty =>
    exact ⟨hnl hp, fun hsf _ _ _ hev => hty ▸ valHasType_of_isPlainVal_evalVal hp hsf hev rfl⟩
  | pair _ _ ih₀ ih₁ =>
    refine ⟨fun ℓ => by simp [Val.containsLoanShr, ih₀.1, ih₁.1], fun hsf hshr hu hun hev => ?_⟩
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    generalize hout : (some _ : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ga gb =>
    rcases a? with _ | a <;> rcases b? with _ | b <;>
      simp only [pairHLLCOpt, Option.some.injEq, reduceCtorEq] at hout
    subst hout; exact .pair (ih₀.2 hsf.1 hshr hu hun ga) (ih₁.2 hsf.2 hshr hu hun gb)
  | shared _ _ hloan hp _ hty =>
    refine ⟨fun _ => rfl, fun _ hshr hu hun hev => ?_⟩
    generalize hout : (some _ : Option HLLC.Val) = out at hev
    cases hev with | borrowShr _ hfind gw =>
    cases hfind.symm.trans (State.findSharedLoanVal?_of_lookup_loanShr (hun _) hloan (hu.uniqueAbsIn _))
    exact hty ▸ valHasType_of_isPlainVal_evalVal hp (hshr _ _ hfind) gw hout.symm
  | «mut» _ _ hp _ hty =>
    refine ⟨fun ℓ => by simpa [Val.containsLoanShr] using hnl hp ℓ, fun hsf _ _ _ hev => ?_⟩
    generalize hout : (some _ : Option HLLC.Val) = out at hev
    cases hev with | borrowMut _ gw =>
    exact hty ▸ valHasType_of_isPlainVal_evalVal hp (by simpa [Val.isSymFree] using hsf) gw hout.symm

private theorem passArgsEnv_of_evalArgs_hllc {S₀ : EnvState} {Ω_n : State} {ρ_n : HLLCEnv}
    {params : List (Var × Ty)} {args : List Operand} {vs : List Val} {hvs : List HLLC.Val}
    (hwf₀ : S₀.WF) (hargs : EvalArgs .llbc S₀.Ω args vs Ω_n)
    (hsf : ∀ w ∈ vs, w.isSymFree = Bool.true)
    (hnol : ∀ w ∈ vs, ∀ ℓ, w.containsLoanShr ℓ = Bool.false)
    (hsf_shr : ∀ ℓ z, Ω_n.findSharedLoanVal? ℓ = some z → z.isSymFree = Bool.true)
    (hevs : List.Forall₂ (fun v hv => EvalVal Ω_n ρ_n v (some hv)) vs hvs)
    (hsize : List.Forall₂ (fun v τ => v.sizeof = τ.sizeof) vs (params.map Prod.snd))
    (hfresh : ∀ x ∈ params.map Prod.fst, S₀.Ω (.var x) = none)
    (hnodup : (params.map Prod.fst).Nodup) :
    ∃ ρ_out,
      PassArgsEnv .llbcPlus S₀ params args (S₀.stepTo (Ω_n.bindVars ((params.map Prod.fst).zip vs)) ρ_out) ∧
      (∀ id, (∀ x ∈ params.map Prod.fst, id ≠ .var x) → ρ_out.lookup? (identToHLLC id) = S₀.ρ.lookup? (identToHLLC id)) ∧
      (∀ b, ρ_out.lookup? (backVar b) = S₀.ρ.lookup? (backVar b)) ∧
      List.Forall₂ (fun x hv => ρ_out.lookup? (progVar x) = some hv) (params.map Prod.fst) hvs := by
  induction params generalizing S₀ Ω_n args vs hvs with
  | nil =>
    cases hsize; cases hargs; cases hevs
    exact ⟨S₀.ρ, .nil S₀, fun _ _ => rfl, fun _ => rfl, .nil⟩
  | cons p params' ih =>
    rcases p with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hsize hfresh hnodup ⊢
    cases hsize with | @cons v _ vs' _ hsize_hd hsize_tl =>
    cases hargs with | @cons _ Ω₁ _ op ops' _ _ hop htail =>
    cases hevs with | @cons _ hv _ hvs' hev_hd hevs_tl =>
    have hnone₁ : Ω₁ (.var x) = none := (hop.var_none_iff x).mpr (hfresh x List.mem_cons_self)
    obtain ⟨ρ₁, hop_llbc⟩ := hop.exists_env hwf₀.toRhoWF
    have hop_plus : EvalOpEnv .llbcPlus S₀ op v (S₀.stepTo Ω₁ ρ₁) := hop_llbc.of_llbc_mode
    have hwf₁ : (S₀.stepTo Ω₁ ρ₁).WF := hop_plus.preserves_wf hwf₀
    obtain ⟨_, htl_env⟩ := htail.exists_env hwf₁.toRhoWF
    have hshr₁ : ∀ ℓ, Ω_n.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ :=
      fun ℓ => EvalArgsEnv.findSharedLoanVal?_eq hwf₁ htl_env ℓ
    have hev₁ : EvalVal Ω₁ ρ₁ v (some hv) := evalVal_congr_symFree (hsf v List.mem_cons_self)
      (fun ℓ z hf => hsf_shr ℓ z ((hshr₁ ℓ).trans hf))
      (hev_hd.congr_findSharedLoanVal?_eq fun ℓ => (hshr₁ ℓ).symm)
    let S₁' : EnvState := S₀.stepTo (Ω₁.set (.var x) v) (ρ₁.setOpt (progVar x) (some hv))
    have hwf₁' : S₁'.WF :=
      PassArgsEnv.preserves_wf hwf₀ (.cons hop_plus hev₁ hnone₁ (.nil S₁') hsize_hd (fun _ h => nomatch h))
    have hx_n : Ω_n (.var x) = none := (htail.var_none_iff x).mpr hnone₁
    have hshr_set : ∀ ℓ, (Ω_n.set (.var x) v).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ := fun ℓ =>
      State.findSharedLoanVal?_eq_of_set_no_loanShr ((htl_env.preserves_wf hwf₁).uniqueLoanShr ℓ)
        (fun _ hw => by cases hx_n.symm.trans hw) (hnol v List.mem_cons_self ℓ)
    obtain ⟨ρ_out, hpass_tl, hid_tl, hb_tl, hvs_tl⟩ := ih hwf₁'
      (htail.set_var_of_none (fun w hw => hsf w (List.mem_cons_of_mem _ hw)) hnone₁ v)
      (fun w hw => hsf w (List.mem_cons_of_mem _ hw)) (fun w hw => hnol w (List.mem_cons_of_mem _ hw))
      (fun ℓ z hf => hsf_shr ℓ z ((hshr_set ℓ).symm.trans hf))
      (hevs_tl.imp fun h => h.congr_findSharedLoanVal?_eq hshr_set)
      hsize_tl
      (fun y hy => by
        have hne : Ident.var y ≠ .var x := fun h => by injection h with hxy; exact hnodup.1 (hxy ▸ hy)
        change (Ω₁.set (.var x) v) (.var y) = none
        rw [State.set_ne _ _ hne]
        exact (hop.var_none_iff y).mpr (hfresh y (List.mem_cons_of_mem _ hy)))
      hnodup.2
    obtain ⟨_, _, hb_op, _⟩ := hop_llbc.lookup?_unchanged hwf₀.wf_Ω.allUniqueAbs
    refine ⟨ρ_out, .cons hop_plus hev₁ hnone₁ hpass_tl hsize_hd (htail.mentionsVar_false_of_var_none hnone₁),
      fun id hid => (hid_tl id fun y hy => hid y (List.mem_cons_of_mem _ hy)).trans ?_,
      fun b => (hb_tl b).trans ((HLLCEnv.lookup?_setOpt_of_ne ρ₁ (progVar_ne_backVar x b).symm (some hv)).trans (hb_op b)),
      .cons ((hid_tl (.var x) fun y hy h => by injection h with hxy; exact hnodup.1 (hxy ▸ hy)).trans
        (by simp [S₁', identToHLLC, HLLCEnv.setOpt])) hvs_tl⟩
    have hne : identToHLLC id ≠ progVar x := fun h => hid x List.mem_cons_self (identToHLLC_inj.mp h)
    exact (HLLCEnv.lookup?_setOpt_of_ne ρ₁ hne (some hv)).trans (hop_plus.lookup?_ident id)

private theorem mutBorrowTysAt_hasNoFn (ρ : RegionVar) (τ : Ty) :
    ∀ t ∈ τ.mutBorrowTysAt ρ, hllcTyHasNoFn t = Bool.true := by
  induction τ with
  | bool | int | unit => nofun
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    intro t ht; rcases List.mem_append.mp ht with h₀ | h₁; exact ih₀ t h₀; exact ih₁ t h₁
  | ref _ τ ih => exact ih
  | refMut ρ' τ ih =>
    intro t ht; dsimp [Ty.mutBorrowTysAt] at ht; split at ht
    · rcases List.mem_cons.mp ht with rfl | ht'; exact eraseTySharp_hasNoFn τ; exact ih t ht'
    · exact ih t ht

theorem progFirstOrder_of_borrowChecksHLLC {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) :
    ∀ fd_h ∈ prog_hllc,
      (∀ p ∈ fd_h.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd_h.retTy = Bool.true := by
  have hmk_nf : ∀ ts, (∀ t ∈ ts, hllcTyHasNoFn t = Bool.true) → hllcTyHasNoFn (mkTupleTy ts) = Bool.true := by
    intro ts h; induction ts with
    | nil => rfl
    | cons t rest ih => cases rest with
      | nil => exact h t List.mem_cons_self
      | cons _ _ => simp [mkTupleTy, hllcTyHasNoFn, h t List.mem_cons_self, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
  have hmk_fo : ∀ ts, (∀ t ∈ ts, hllcTyFirstOrder t = Bool.true) → hllcTyFirstOrder (mkTupleTy ts) = Bool.true := by
    intro ts h; induction ts with
    | nil => rfl
    | cons t rest ih => cases rest with
      | nil => exact h t List.mem_cons_self
      | cons _ _ => simp [mkTupleTy, hllcTyFirstOrder, h t List.mem_cons_self, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
  have hex : ∀ {R : FunDecl → HLLC.FunDecl → Prop} {fs : Prog} {gs : HLLC.Prog},
      List.Forall₂ R fs gs → ∀ fd_h ∈ gs, ∃ fd, R fd fd_h := by
    intro _ _ _ h; induction h with
    | nil => nofun
    | cons hhd _ ih => intro fd_h hm; rcases List.mem_cons.mp hm with rfl | hm'; exact ⟨_, hhd⟩; exact ih fd_h hm'
  intro fd_h hm
  obtain ⟨fd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp_eq, hr_eq, _⟩ := hex hbc fd_h hm
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [hp_eq] at hp; obtain ⟨⟨_, τ⟩, _, rfl⟩ := List.mem_map.mp hp; exact eraseTySharp_hasNoFn τ
  · rw [hr_eq]; dsimp only [eraseReturnTy]
    have hret : hllcTyFirstOrder (eraseTySharp fd.retTy) = Bool.true :=
      hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy)
    split
    · cases hregs : fd.regions with
      | nil => exact hret
      | cons r₀ rs =>
        simp only [List.map_cons, hllcTyFirstOrder, hret, Bool.true_and]
        refine hmk_fo _ fun t ht => ?_
        obtain ⟨ρ, rfl⟩ : ∃ ρ, t = (mkTupleTy (fd.retTy.mutBorrowTysAt ρ)).fn
            (mkTupleTy ((fd.params.map Prod.snd).flatMap fun τ => τ.mutBorrowTysAt ρ)) := by
          rcases List.mem_cons.mp ht with rfl | ht'; · exact ⟨r₀, rfl⟩
          obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp ht'; exact ⟨ρ, rfl⟩
        simp only [hllcTyFirstOrder, Bool.and_eq_true]
        exact ⟨hmk_nf _ (mutBorrowTysAt_hasNoFn ρ fd.retTy), hmk_nf _ fun u hu => by
          obtain ⟨τ, _, hu'⟩ := List.mem_flatMap.mp hu; exact mutBorrowTysAt_hasNoFn ρ τ u hu'⟩
    · exact hret

theorem findFun_of_borrowChecksHLLC {prog : Prog} {prog_hllc : HLLC.Prog} {fnName : FunName} {fd : FunDecl}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc)
    (hfd : prog.findFun? fnName = some fd) :
    ∃ fd_hllc, prog_hllc.findFun? fnName = some fd_hllc ∧ BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
  have haux : ∀ {fs : Prog} {gs : HLLC.Prog},
      List.Forall₂ (BorrowChecksHLLC prog prog_hllc) fs gs → fs.findFun? fnName = some fd →
      ∃ fd_hllc, gs.findFun? fnName = some fd_hllc ∧ BorrowChecksHLLC prog prog_hllc fd fd_hllc := by
    intro fs gs h; induction h with
    | nil => intro hf; cases hf
    | @cons f f_h _ _ hhd _ ih =>
      intro hf
      have hhd' := hhd
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hname, _, _⟩ := hhd'
      dsimp [Prog.findFun?, HLLC.Prog.findFun?, List.find?] at hf ⊢
      rw [hname]
      cases hb : (f.name == fnName)
      · simp only [hb] at hf ⊢; exact ih hf
      · simp only [hb, Option.some.injEq] at hf ⊢; subst hf; exact ⟨f_h, rfl, hhd⟩
  exact haux hbc hfd

private theorem ValCoarsen.eq_of_isSymFree_right {u w : Val}
    (hc : ValCoarsen u w) (hsf : w.isSymFree = Bool.true) : u = w := by
  induction hc with
  | toSym _ _ _ _ => cases hsf
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | pair _ _ iha ihb =>
    simp only [Val.isSymFree, Bool.and_eq_true] at hsf
    rw [iha hsf.1, ihb hsf.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [ih (by simpa [Val.isSymFree] using hsf)]

private theorem EvalArgsEnv.props_hllc {m : SymMode} {S S' : EnvState} {ops : List Operand} {vs : List Val}
    (hu : S.Ω.AllUniqueAbs) (h : EvalArgsEnv m S ops vs S') :
    S'.Ω.AllUniqueAbs ∧ S'.Ω.abs = S.Ω.abs ∧
      (∀ σ, S.Ω.FreshSym σ → S'.Ω.FreshSym σ) ∧
      (∀ σ, ¬ S'.Ω.FreshSym σ → S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
      (∀ b, S'.ρ.lookup? (backVar b) = S.ρ.lookup? (backVar b)) := by
  induction h with
  | nil => exact ⟨hu, rfl, fun _ hf => hf, fun _ _ => rfl, fun _ => rfl⟩
  | cons hhd _ ih =>
    have hu₁ := hhd.toEvalOp.preserves_allUniqueAbs hu
    obtain ⟨us, _, ub, _⟩ := hhd.lookup?_unchanged hu
    obtain ⟨hu', habs', hf', hs', hb'⟩ := ih hu₁
    exact ⟨hu', habs'.trans (hhd.toEvalOp.abs_eq hu),
      fun σ hf => hf' σ (hhd.toEvalOp.freshSym_imp hu hf),
      fun σ hnf => (hs' σ hnf).trans (us σ (mt (hhd.toEvalOp.freshSym_imp hu) (mt (hf' σ) hnf))),
      fun b => (hb' b).trans (ub b)⟩

private def alignFromEnv : List (Ident × Val) → HLLCEnv → HLLCEnv → HLLCEnv
  | [], _, ρ_dst => ρ_dst
  | hd :: tl, ρ_src, ρ_dst =>
    match ρ_src.lookup? (identToHLLC hd.1) with
    | some hv => (alignFromEnv tl ρ_src ρ_dst).set (identToHLLC hd.1) hv
    | none => alignFromEnv tl ρ_src ρ_dst

private theorem lookup?_alignFromEnv_of_forall_ne {xs : List (Ident × Val)} {ρ_src ρ_dst : HLLCEnv} {y : Var}
    (hne : ∀ p ∈ xs, y ≠ identToHLLC p.1) :
    (alignFromEnv xs ρ_src ρ_dst).lookup? y = ρ_dst.lookup? y := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [alignFromEnv]
    have h₁ : y ≠ identToHLLC hd.1 := hne hd List.mem_cons_self
    have h₂ := ih fun p hp => hne p (List.mem_cons_of_mem _ hp)
    cases ρ_src.lookup? (identToHLLC hd.1) with
    | none => exact h₂
    | some hv => rw [HLLCEnv.lookup?_set]; simp [h₁, h₂]

private theorem lookup?_alignFromEnv_of_mem {xs : List (Ident × Val)} {ρ_src ρ_dst : HLLCEnv}
    {p : Ident × Val} {hv : HLLC.Val} (hp : p ∈ xs) (hlk : ρ_src.lookup? (identToHLLC p.1) = some hv) :
    (alignFromEnv xs ρ_src ρ_dst).lookup? (identToHLLC p.1) = some hv := by
  induction xs with
  | nil => nomatch hp
  | cons hd tl ih =>
    dsimp only [alignFromEnv]
    by_cases he : identToHLLC p.1 = identToHLLC hd.1
    · rw [← he, hlk, HLLCEnv.lookup?_set]; simp
    · rcases List.mem_cons.mp hp with rfl | htl
      · exact False.elim (he rfl)
      · cases ρ_src.lookup? (identToHLLC hd.1) with
        | none => exact ih htl
        | some hv' => rw [HLLCEnv.lookup?_set]; simp [he, ih htl]

private theorem evalVal_lift_symFree {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {w : Val} {o? : Option HLLC.Val}
    (hsf : w.isSymFree = Bool.true)
    (hshr : ∀ ℓ z, Ω₁.findSharedLoanVal? ℓ = some z → Ω₂.findSharedLoanVal? ℓ = some z ∧ z.isSymFree = Bool.true)
    (hev : EvalVal Ω₁ ρ₁ w o?) : EvalVal Ω₂ ρ₂ w o? := by
  induction hev with
  | lit l => exact .lit l
  | sym _ _ => cases hsf
  | pair _ _ ia ib => simp only [Val.isSymFree, Bool.and_eq_true] at hsf; exact .pair (ia hsf.1) (ib hsf.2)
  | left τ _ i => exact .left τ (i hsf)
  | right τ _ i => exact .right τ (i hsf)
  | borrowMut ℓ _ i => exact .borrowMut ℓ (i hsf)
  | loanShr ℓ _ i => exact .loanShr ℓ (i hsf)
  | borrowShr τ f _ i => exact .borrowShr τ (hshr _ _ f).1 (i (hshr _ _ f).2)
  | borrowRes τ f _ i => exact .borrowRes τ (hshr _ _ f).1 (i (hshr _ _ f).2)
  | bot τ => exact .bot τ | loanMut ℓ τ => exact .loanMut ℓ τ | ignored τ => exact .ignored τ

private theorem evalValWithPrev_lift_symFree {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {w : Val} {p? o? : Option HLLC.Val}
    (hsf : w.isSymFree = Bool.true)
    (hshr : ∀ ℓ z, Ω₁.findSharedLoanVal? ℓ = some z → Ω₂.findSharedLoanVal? ℓ = some z ∧ z.isSymFree = Bool.true)
    (hev : EvalValWithPrev Ω₁ ρ₁ w p? o?) : EvalValWithPrev Ω₂ ρ₂ w p? o? := by
  induction hev with
  | lit l p => exact .lit l p
  | sym _ _ _ => cases hsf
  | pair _ _ ia ib => simp only [Val.isSymFree, Bool.and_eq_true] at hsf; exact .pair (ia hsf.1) (ib hsf.2)
  | left τ _ i => exact .left τ (i hsf)
  | right τ _ i => exact .right τ (i hsf)
  | borrowMut ℓ _ i => exact .borrowMut ℓ (i hsf)
  | loanShr ℓ _ i => exact .loanShr ℓ (i hsf)
  | borrowShr τ p f hw => exact .borrowShr τ p (hshr _ _ f).1 (evalVal_lift_symFree (hshr _ _ f).2 hshr hw)
  | borrowRes τ p f hw => exact .borrowRes τ p (hshr _ _ f).1 (evalVal_lift_symFree (hshr _ _ f).2 hshr hw)
  | bot τ p => exact .bot τ p | loanMut ℓ τ p => exact .loanMut ℓ τ p | ignored τ p => exact .ignored τ p

private theorem valLiveAgree_of_coarsen {w w_a : Val} {hv₀ hv_m hv_a : HLLC.Val}
    (hvc : ValCoarsen w w_a) (h₁ : ValLiveAgree w hv₀ hv_m) (h₂ : ValLiveAgree w_a hv_m hv_a) :
    ValLiveAgree w hv₀ hv_a := by
  induction hvc generalizing hv₀ hv_m hv_a with
  | toSym | lit | borrowShr | borrowRes => cases h₂; exact h₁
  | bot => exact .bot _ _ _
  | loanMut => exact .loanMut _ _ _ _
  | ignored => exact .ignored _ _ _
  | pair _ _ ih₀ ih₁ => cases h₁ with | pair g₀ g₁ => cases h₂ with | pair k₀ k₁ => exact .pair (ih₀ g₀ k₀) (ih₁ g₁ k₁)
  | left _ _ ih => cases h₁ with | left _ g => cases h₂ with | left _ k => exact .left _ (ih g k)
  | right _ _ ih => cases h₁ with | right _ g => cases h₂ with | right _ k => exact .right _ (ih g k)
  | borrowMut _ _ ih => cases h₁ with | borrowMut _ g => cases h₂ with | borrowMut _ k => exact .borrowMut _ (ih g k)
  | loanShr _ _ ih => cases h₁ with | loanShr _ g => cases h₂ with | loanShr _ k => exact .loanShr _ (ih g k)

private theorem alignMid_typedSemWF {prog_hllc : HLLC.Prog} {S_n_m S_n_a S_fp : EnvState}
    (hc_n : EnvStateCoarsen S_n_m S_n_a) (hSa_env : S_n_a.EnvWT) (hfp_sem : S_fp.SemWF prog_hllc)
    (hΩ_id : ∀ id w_m, S_n_m.Ω id = some w_m → S_fp.Ω id = some w_m)
    (hΩ_abs : ∀ A ∈ S_n_m.Ω.abs, A ∈ S_fp.Ω.abs)
    (hΩ_other : ∀ id w, S_fp.Ω id = some w → w.isBot = Bool.false → S_n_m.Ω id = some w ∨ w.hasNoDeadLeaves = Bool.true) :
    ∃ ρ_fp',
      StateRelEnv S_fp (S_fp.stepTo S_fp.Ω ρ_fp') ∧
      (S_fp.stepTo S_fp.Ω ρ_fp').TypedSemWF prog_hllc ∧
      (∀ x, S_n_m.Ω (.var x) = none → ρ_fp'.lookup? (progVar x) = S_fp.ρ.lookup? (progVar x)) ∧
      (∀ σ, ρ_fp'.lookup? (symVar σ) = S_fp.ρ.lookup? (symVar σ)) ∧
      (∀ b, ρ_fp'.lookup? (backVar b) = S_fp.ρ.lookup? (backVar b)) := by
  let xs := S_n_m.Ω.env.toList
  let ρ_fp' := alignFromEnv xs S_n_a.ρ S_fp.ρ
  have hxs_get : ∀ {p : Ident × Val}, p ∈ xs ↔ S_n_m.Ω p.1 = some p.2 :=
    fun {p} => Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := S_n_m.Ω.env) (k := p.1) (v := p.2)
  have hsym_eq : ∀ σ, ρ_fp'.lookup? (symVar σ) = S_fp.ρ.lookup? (symVar σ) :=
    fun σ => lookup?_alignFromEnv_of_forall_ne fun p _ h => (identToHLLC_ne_symVar p.1 σ) h.symm
  have hback_eq : ∀ b, ρ_fp'.lookup? (backVar b) = S_fp.ρ.lookup? (backVar b) :=
    fun b => lookup?_alignFromEnv_of_forall_ne fun p _ h => (identToHLLC_ne_backVar p.1 b) h.symm
  have htmp_eq : ∀ j, ρ_fp'.lookup? (tmpVar j) = S_fp.ρ.lookup? (tmpVar j) :=
    fun j => lookup?_alignFromEnv_of_forall_ne fun ⟨id_p, _⟩ _ h => by
      cases id_p with
      | var x => exact progVar_ne_tmpVar x j h.symm
      | unnamed u => exact anonVar_ne_tmpVar u j h.symm
  have hshr : ∀ ℓ z, S_n_m.Ω.findSharedLoanVal? ℓ = some z → S_fp.Ω.findSharedLoanVal? ℓ = some z ∧ z.isSymFree = Bool.true := fun ℓ z hf => by
    have hm_in : ∀ {α β} {R : α → β → Prop} {as₁ : List α} {as₂ : List β}, List.Forall₂ R as₁ as₂ → ∀ a ∈ as₁, ∃ b, R a b := by
      intro _ _ _ _ _ hr; induction hr with | nil => nofun | cons h _ iht => intro a ha; rcases List.mem_cons.mp ha with rfl | hm; exact ⟨_, h⟩; exact iht a hm
    rcases (State.findSharedLoanVal?_eq_some_iff (hc_n.wf_m.uniqueLoanShr ℓ)).mp hf with ⟨id, w, hg, hfind⟩ | ⟨A, hA, w, hw, hfind⟩
    · obtain ⟨_, _, hwc⟩ := hc_n.coarsen.get_of_left hg
      exact ⟨(State.findSharedLoanVal?_eq_some_iff (hfp_sem.wf.uniqueLoanShr ℓ)).mpr (.inl ⟨id, w, hΩ_id id w hg, hfind⟩), isSymFree_of_findSharedLoan? hwc.isSymFree_left hfind⟩
    · obtain ⟨_, hAc⟩ := hm_in hc_n.coarsen.abs_rel A hA; obtain ⟨_, hwc⟩ := hm_in hAc.vals_rel w hw
      exact ⟨(State.findSharedLoanVal?_eq_some_iff (hfp_sem.wf.uniqueLoanShr ℓ)).mpr (.inr ⟨A, hΩ_abs A hA, w, hw, hfind⟩), isSymFree_of_findSharedLoan? hwc.isSymFree_left hfind⟩
  have hrel : StateRelEnv S_fp (S_fp.stepTo S_fp.Ω ρ_fp') :=
    .envEquiv (fun σ hnf => let ⟨hv, hlk⟩ := hfp_sem.wf.sym_bound σ hnf; ⟨hv, hlk, (hsym_eq σ).trans hlk⟩)
      (fun A hA => let ⟨x, b, hlk⟩ := hfp_sem.wf.abs_bound A hA; ⟨x, b, x, b, hlk, (hback_eq A.absId).trans hlk, .refl _⟩)
      (fun id w hg hnb => by
        obtain ⟨hv₀, hlk₀, hevp₀⟩ := hfp_sem.wf.val_coherent id w hg hnb
        cases hm : S_n_m.Ω id with
        | none =>
          have hlk' : ρ_fp'.lookup? (identToHLLC id) = S_fp.ρ.lookup? (identToHLLC id) :=
            lookup?_alignFromEnv_of_forall_ne fun ⟨id_p, v_p⟩ hp h => by
              have heq := identToHLLC_inj.mp h; dsimp at heq; subst heq
              have hg_p := hxs_get.mp hp; dsimp at hg_p; rw [hg_p] at hm; cases hm
          exact ⟨hv₀, hv₀, hlk₀, hlk'.trans hlk₀, ValLiveAgree.of_evalValWithPrev_both hevp₀ hevp₀⟩
        | some w_m =>
          cases (hΩ_id id w_m hm).symm.trans hg
          obtain ⟨w_a, hg_a, hvc⟩ := hc_n.coarsen.get_of_left hm
          have hnb_a : w_a.isBot = Bool.false := by cases hvc <;> simp_all [Val.isBot]
          obtain ⟨hv_a, hlk_a, hevp_a⟩ := hc_n.wf_a.val_coherent id w_a hg_a hnb_a
          obtain ⟨hv_m, _, hevp_m⟩ := hc_n.wf_m.val_coherent id w hm hnb
          have hag₁ := ValLiveAgree.of_evalValWithPrev_both hevp₀ (evalValWithPrev_lift_symFree hvc.isSymFree_left hshr hevp_m)
          have hag₂ := hc_n.valLiveAgree_of_evalValWithPrev hvc (hc_n.sym_ρ.env_rel id w w_a hm hg_a) hevp_m hevp_a
          exact ⟨hv₀, hv_a, hlk₀, lookup?_alignFromEnv_of_mem (p := (id, w)) (hxs_get.mpr hm) hlk_a, valLiveAgree_of_coarsen hvc hag₁ hag₂⟩)
      (fun j => (hfp_sem.wf.no_tmp j).trans ((htmp_eq j).trans (hfp_sem.wf.no_tmp j)).symm)
  have hsem' := hrel.preserves_semWF hfp_sem
  have hprog_eq : ∀ x, S_n_m.Ω (.var x) = none → ρ_fp'.lookup? (progVar x) = S_fp.ρ.lookup? (progVar x) :=
    fun x hx => lookup?_alignFromEnv_of_forall_ne fun ⟨id_p, v_p⟩ hp h => by
      cases id_p with
      | var y => cases progVar_inj.mp h; have hg_p := hxs_get.mp hp; dsimp at hg_p; rw [hg_p] at hx; cases hx
      | unnamed u => exact progVar_ne_anonVar x u h
  refine ⟨ρ_fp', hrel, ⟨hsem', fun id w hg hnb => ?_⟩, hprog_eq, hsym_eq, hback_eq⟩
  rcases hΩ_other id w hg hnb with hm | hnd
  · obtain ⟨w_a, hg_a, hvc⟩ := hc_n.coarsen.get_of_left hm
    obtain ⟨hv_a, hlk_a, hwt_a⟩ := hSa_env id w_a hg_a (by cases hvc <;> simp_all [Val.isBot])
    exact ⟨hv_a, lookup?_alignFromEnv_of_mem (p := (id, w)) (hxs_get.mpr hm) hlk_a, hvc.ty_eq ▸ hwt_a⟩
  · exact hsem'.valHasType_id_of_noDeadLeaves hg hnb hnd

theorem typedProgValRel_id_lam {prog : HLLC.Prog} {A : RegionAbs} {f : HLLC.Val}
    (hi : IsIdentityClosureFor A f) :
    TypedProgValRel prog A.backFnTy f (.lam (tmpVar 0) (.var (tmpVar 0))) := by
  dsimp only [RegionAbs.backFnTy]; rw [hi.1]
  have hg : ∀ va, HLLC.StepEval prog 2 (.app (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) (.val va)) (.val va) :=
    fun va => .appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 va)
  refine ⟨hi.2.1, ⟨_, _, rfl⟩, fun va m₀ res₀ hva hne₀ hev₀ => ?_, fun va m₁ res₁ hva hne₁ hev₁ => ?_⟩
  · cases hi.2.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1 with | val hs₀ =>
    cases stepEval_det_nondiv hev₀ hs₀.prog_weaken_empty hne₀ nofun
    exact ⟨2, hg va, fun _ h => by cases h; exact hva⟩
  · cases hi.2.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1 with | val hs₀ =>
    cases stepEval_det_nondiv hev₁ (hg va) hne₁ nofun
    exact ⟨_, hs₀.prog_weaken_empty, fun _ h => by cases h; exact hva⟩

private theorem ValBindExact.lookup?_symVar_eq {w : Val} {hv : HLLC.Val} (hb : ValBindExact w hv)
    {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv}
    (he₁ : EvalVal Ω₁ ρ₁ w (some hv)) (he₂ : EvalVal Ω₂ ρ₂ w (some hv)) :
    ∀ σ ∈ w.allSyms, ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ) := by
  induction hb with
  | lit _ => nofun
  | @sym σ₀ _ hv₀ =>
    generalize ho₁ : (some hv₀ : Option HLLC.Val) = o₁ at he₁
    generalize ho₂ : (some hv₀ : Option HLLC.Val) = o₂ at he₂
    cases he₁; cases he₂; intro σ hσ; simp only [Val.allSyms, List.mem_singleton] at hσ; subst hσ
    exact ho₁.symm.trans ho₂
  | pair _ _ ih₀ ih₁ =>
    generalize ho₁ : (some (_ : HLLC.Val) : Option HLLC.Val) = o₁ at he₁
    generalize ho₂ : (some (_ : HLLC.Val) : Option HLLC.Val) = o₂ at he₂
    cases he₁ with | @pair _ _ a₁? b₁? g₁ k₁ => cases he₂ with | @pair _ _ a₂? b₂? g₂ k₂ =>
    cases a₁? <;> cases b₁? <;> simp [pairHLLCOpt] at ho₁; obtain ⟨rfl, rfl⟩ := ho₁
    cases a₂? <;> cases b₂? <;> simp [pairHLLCOpt] at ho₂; obtain ⟨rfl, rfl⟩ := ho₂
    intro σ hσ; rcases List.mem_append.mp hσ with h₀ | h₁; exact ih₀ g₁ g₂ σ h₀; exact ih₁ k₁ k₂ σ h₁
  | left _ _ ih =>
    generalize ho₁ : (some (_ : HLLC.Val) : Option HLLC.Val) = o₁ at he₁
    generalize ho₂ : (some (_ : HLLC.Val) : Option HLLC.Val) = o₂ at he₂
    cases he₁ with | @left _ _ a₁? g₁ => cases he₂ with | @left _ _ a₂? g₂ =>
    cases a₁? <;> simp at ho₁; subst ho₁; cases a₂? <;> simp at ho₂; subst ho₂; exact ih g₁ g₂
  | right _ _ ih =>
    generalize ho₁ : (some (_ : HLLC.Val) : Option HLLC.Val) = o₁ at he₁
    generalize ho₂ : (some (_ : HLLC.Val) : Option HLLC.Val) = o₂ at he₂
    cases he₁ with | @right _ _ a₁? g₁ => cases he₂ with | @right _ _ a₂? g₂ =>
    cases a₂? <;> simp at ho₂; subst ho₂; cases a₁? <;> simp at ho₁; subst ho₁; exact ih g₁ g₂
  | borrowMut _ _ ih => cases he₁ with | borrowMut _ g₁ => cases he₂ with | borrowMut _ g₂ => exact ih g₁ g₂
  | loanShr _ _ ih => cases he₁ with | loanShr _ g₁ => cases he₂ with | loanShr _ g₂ => exact ih g₁ g₂

private theorem projOutput_expandShrLoans_props {prog : HLLC.Prog} {Ω : State} {τ : Ty}
    {v₀ : Val} {A_o : RegionVar → List Val} {As : List RegionAbs} {sub : IdSubst} {hv : HLLC.Val}
    (hout : ProjOutput Ω τ v₀ A_o) (hv_wt : HLLC.ValHasType prog hv (eraseTySharp τ))
    (hshr_As : ∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) :
    ValBindExact ((v₀.expandShrLoans As).applySubst sub) hv ∧
    (∀ {Ω' : State} {ρ' : HLLCEnv},
      (∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
        Ω'.findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub)) →
      EvalVal Ω' ρ' (v₀.applySubst sub) (some hv) →
      EvalVal Ω' ρ' ((v₀.expandShrLoans As).applySubst sub) (some hv)) ∧
    (∀ σ', ((v₀.applySubst sub).containsSym σ' = Bool.true ∨
        ∃ ρ₀ w', w' ∈ (A_o ρ₀).map (Val.applySubst sub) ∧ w'.containsSym σ' = Bool.true) →
      σ' ∈ ((v₀.expandShrLoans As).applySubst sub).allSyms) := by
  induction hout generalizing hv with
  | @symbolic σ τ₀ _ =>
    refine ⟨.sym _ _ hv, fun _ he => he, fun σ' h => ?_⟩
    rcases h with hv_s | ⟨_, _, hm, _⟩
    · simp [Val.applySubst, Val.containsSym, beq_iff_eq] at hv_s; simp [Val.expandShrLoans, Val.applySubst, Val.allSyms, hv_s]
    · nomatch hm
  | @«mut» ρ₀ τ₀ σ ℓ _ =>
    refine ⟨.borrowMut _ (.sym _ _ hv), fun _ he => he, fun σ' h => ?_⟩
    rcases h with hv_s | ⟨ρ', w', hm, hc⟩
    · simp [Val.applySubst, Val.containsSym, beq_iff_eq] at hv_s; simp [Val.expandShrLoans, Val.applySubst, Val.allSyms, hv_s]
    · by_cases hr : ρ' = ρ₀ <;> simp_all [Val.applySubst, Val.containsSym]
  | @shared ρ₀ τ₀ σ ℓ _ =>
    have hf := hshr_As ρ₀ (.loanShr ℓ (.sym σ τ₀)) (by simp) ℓ (.sym σ τ₀) (by simp [Val.findSharedLoan?])
    refine ⟨by simp [Val.expandShrLoans, hf, Val.applySubst]; exact .sym _ _ hv, fun hshr' he => ?_, fun σ' h => ?_⟩
    · have hf' := hshr' ρ₀ (.loanShr ℓ (.sym σ τ₀)) (by simp) ℓ (.sym σ τ₀) (by simp [Val.findSharedLoan?])
      cases he with | borrowShr _ hg hw => cases hg.symm.trans hf'; simpa [Val.expandShrLoans, hf] using hw
    · rcases h with hv_s | ⟨ρ', w', hm, hc⟩
      · simp [Val.applySubst, Val.containsSym] at hv_s
      · by_cases hr : ρ' = ρ₀ <;> simp_all [Val.expandShrLoans, Val.applySubst, Val.containsSym, Val.allSyms, beq_iff_eq]
  | @pair τ₀ τ₁ u₀ u₁ A₀ A₁ _ _ _ ih₀ ih₁ =>
    dsimp only [eraseTySharp] at hv_wt
    cases hv_wt with | pair ht₀ ht₁ =>
    obtain ⟨hb₀, he₀, hs₀⟩ := ih₀ ht₀ fun ρ₀ w_l hw => hshr_As ρ₀ w_l (List.mem_append_left _ hw)
    obtain ⟨hb₁, he₁, hs₁⟩ := ih₁ ht₁ fun ρ₀ w_l hw => hshr_As ρ₀ w_l (List.mem_append_right _ hw)
    refine ⟨.pair hb₀ hb₁, fun hshr' he => ?_, fun σ' h => ?_⟩
    · generalize ho : (some (HLLC.Val.pair _ _) : Option HLLC.Val) = o at he
      cases he with | @pair _ _ a? b? g₀ g₁ =>
      cases a? <;> cases b? <;> simp [pairHLLCOpt] at ho; obtain ⟨rfl, rfl⟩ := ho
      exact .pair (he₀ (fun ρ₀ w_l hw => hshr' ρ₀ w_l (List.mem_append_left _ hw)) g₀)
        (he₁ (fun ρ₀ w_l hw => hshr' ρ₀ w_l (List.mem_append_right _ hw)) g₁)
    · simp only [Val.expandShrLoans, Val.applySubst, Val.allSyms, List.mem_append]
      rcases h with hv_s | ⟨ρ', w', hm, hc⟩
      · simp only [Val.applySubst, Val.containsSym, Bool.or_eq_true] at hv_s
        exact hv_s.elim (fun h₀ => .inl (hs₀ σ' (.inl h₀))) (fun h₁ => .inr (hs₁ σ' (.inl h₁)))
      · rw [List.map_append] at hm; rcases List.mem_append.mp hm with hm₀ | hm₁
        · exact .inl (hs₀ σ' (.inr ⟨ρ', w', hm₀, hc⟩))
        · exact .inr (hs₁ σ' (.inr ⟨ρ', w', hm₁, hc⟩))

private theorem projOutputList_expandShrLoans_props {prog : HLLC.Prog} {Ω : State}
    {τs : List Ty} {vs₀ : List Val} {A_o : RegionVar → List Val}
    {As : List RegionAbs} {sub : IdSubst} {hvs : List HLLC.Val}
    (hout : ProjOutputList Ω τs vs₀ A_o)
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs (τs.map eraseTySharp))
    (hshr_As : ∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) :
    List.Forall₂ (fun v₀ hv => ValBindExact ((v₀.expandShrLoans As).applySubst sub) hv) vs₀ hvs ∧
    (∀ {Ω' : State} {ρ' : HLLCEnv},
      (∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
        Ω'.findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub)) →
      List.Forall₂ (fun v₀ hv => EvalVal Ω' ρ' (v₀.applySubst sub) (some hv)) vs₀ hvs →
      List.Forall₂ (fun v₀ hv => EvalVal Ω' ρ' ((v₀.expandShrLoans As).applySubst sub) (some hv)) vs₀ hvs) ∧
    (∀ σ', ((∃ v₀ ∈ vs₀, (v₀.applySubst sub).containsSym σ' = Bool.true) ∨
        ∃ ρ₀ w', w' ∈ (A_o ρ₀).map (Val.applySubst sub) ∧ w'.containsSym σ' = Bool.true) →
      ∃ v₀ ∈ vs₀, σ' ∈ ((v₀.expandShrLoans As).applySubst sub).allSyms) := by
  induction hout generalizing hvs with
  | nil => cases hvs_wt; exact ⟨.nil, fun _ _ => .nil, fun _ h => by rcases h with ⟨_, hm, _⟩ | ⟨_, _, hm, _⟩ <;> nomatch hm⟩
  | @cons τ τs' v₀ vs₀' A₀ A_rest hhd _ _ ih =>
    cases hvs_wt with | cons hhd_wt htl_wt =>
    obtain ⟨hb₀, he₀, hs₀⟩ := projOutput_expandShrLoans_props hhd hhd_wt fun ρ₀ w_l hw => hshr_As ρ₀ w_l (List.mem_append_left _ hw)
    obtain ⟨hb_tl, he_tl, hs_tl⟩ := ih htl_wt fun ρ₀ w_l hw => hshr_As ρ₀ w_l (List.mem_append_right _ hw)
    refine ⟨.cons hb₀ hb_tl, fun hshr' hf => ?_, fun σ' h => ?_⟩
    · cases hf with | cons g₀ g_tl =>
      exact .cons (he₀ (fun ρ₀ w_l hw => hshr' ρ₀ w_l (List.mem_append_left _ hw)) g₀)
        (he_tl (fun ρ₀ w_l hw => hshr' ρ₀ w_l (List.mem_append_right _ hw)) g_tl)
    · rcases h with ⟨w₀, hm, hc⟩ | ⟨ρ', w', hm, hc⟩
      · rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨w₀, List.mem_cons_self, hs₀ σ' (.inl hc)⟩
        · obtain ⟨u, hu, hs⟩ := hs_tl σ' (.inl ⟨w₀, hm', hc⟩); exact ⟨u, List.mem_cons_of_mem _ hu, hs⟩
      · rw [List.map_append] at hm; rcases List.mem_append.mp hm with hm₀ | hm₁
        · exact ⟨v₀, List.mem_cons_self, hs₀ σ' (.inr ⟨ρ', w', hm₀, hc⟩)⟩
        · obtain ⟨u, hu, hs⟩ := hs_tl σ' (.inr ⟨ρ', w', hm₁, hc⟩); exact ⟨u, List.mem_cons_of_mem _ hu, hs⟩

private theorem AlphaVal.eq_of_hasNoFn {prog : HLLC.Prog} {v₀ v₁ : HLLC.Val} {τ : HLLC.Ty}
    (hα : AlphaVal v₀ v₁) (ht : HLLC.ValHasType prog v₀ τ) (hnf : hllcTyHasNoFn τ = Bool.true) :
    v₀ = v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => cases ht <;> cases hα <;> rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    cases ht with | pair a₀ b₀ => cases hα with | pair g₀ g₁ => rw [ih₀ g₀ a₀ hnf.1, ih₁ g₁ b₀ hnf.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hnf
    cases ht with
    | inl a₀ => cases hα with | inl g => exact congrArg HLLC.Val.inl (ih₀ g a₀ hnf.1)
    | inr b₀ => cases hα with | inr g => exact congrArg HLLC.Val.inr (ih₁ g b₀ hnf.2)
  | fn _ _ _ _ => simp [hllcTyHasNoFn] at hnf

private theorem AlphaVal.to_typedProgValRel_of_firstOrder {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {τ : HLLC.Ty} {v₀ v₁ : HLLC.Val}
    (hfo : hllcTyFirstOrder τ = Bool.true) (ht₀ : HLLC.ValHasType prog v₀ τ)
    (ht₁ : HLLC.ValHasType prog v₁ τ) (hα : AlphaVal v₀ v₁) :
    TypedProgValRel prog τ v₀ v₁ := by
  induction τ generalizing v₀ v₁ with
  | bool | int | unit => cases ht₀ <;> cases hα <;> exact ⟨rfl, by assumption⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases ht₀ with | pair a₀ b₀ => cases ht₁ with | pair a₁ b₁ => cases hα with | pair g₀ g₁ =>
      exact ⟨_, _, _, _, rfl, rfl, ih₀ hfo.1 a₀ a₁ g₀, ih₁ hfo.2 b₀ b₁ g₁⟩
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases ht₀ with
    | inl a₀ => cases hα with | inl g => cases ht₁ with | inl a₁ => exact .inl ⟨_, _, rfl, rfl, ih₀ hfo.1 a₀ a₁ g⟩
    | inr b₀ => cases hα with | inr g => cases ht₁ with | inr b₁ => exact .inr ⟨_, _, rfl, rfl, ih₁ hfo.2 b₀ b₁ g⟩
  | fn τ_a τ_r _ _ =>
    simp only [hllcTyFirstOrder, Bool.and_eq_true] at hfo
    cases ht₀ with | lam hb₀ => cases hα with | @lam x₀ x₁ b₀ b₁ g =>
    have hstep : ∀ {f₁ f₂ : HLLC.Val} (hf₁ : HLLC.ValHasType prog f₁ (.fn τ_a τ_r))
        (hα_f : AlphaVal f₁ f₂) (va : HLLC.Val) (m₁ : Nat) (res : HLLC.Result),
        TypedProgValRel prog τ_a va va → res ≠ .div →
        HLLC.StepEval prog m₁ (.app (.val f₁) (.val va)) res →
        ∃ m₂, HLLC.StepEval prog m₂ (.app (.val f₂) (.val va)) res ∧
          (∀ o, res = .val o → TypedProgValRel prog τ_r o o) := by
      intro f₁ f₂ hf₁ hα_f va m₁ res hva hne hev
      have hva_ty := (hva.eq_and_hasType_of_hasNoFn hfo.1).2.2
      obtain ⟨res₂, hs₂, hr⟩ := (AlphaExpr.app (.val hα_f) (.val (.refl_of_valHasType hva_ty))).stepEval hprog hev
      cases res with
      | div => exact False.elim (hne rfl)
      | panic => cases hr; exact ⟨m₁, hs₂, nofun⟩
      | val o =>
        cases hr with | val ho_α =>
        have ho_ty := stepEval_valHasType hprog (.app (.val hf₁) (.val hva_ty)) hev
        obtain rfl := ho_α.eq_of_hasNoFn ho_ty hfo.2
        exact ⟨m₁, hs₂, fun _ h => by cases h; exact .of_valHasType_firstOrder hprog (hllcTyFirstOrder_of_hasNoFn hfo.2) ho_ty⟩
    exact ⟨⟨_, _, rfl⟩, ⟨x₁, b₁, rfl⟩, hstep (.lam hb₀) (AlphaVal.lam g), hstep ht₁ (AlphaVal.lam g).symm⟩

private theorem stepEval_shiftVars_initSymWrapHLLC_typedEvalEquiv {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog) {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    {k_sh : Nat} {sub : IdSubst} {absIds₀ : List AbsId} {paramVals₀ : List Val}
    {As₀ : List RegionAbs} {e_body : HLLC.Expr} {hvs : List HLLC.Val}
    (hfd_wt : HLLC.FunWellTyped prog fd_hllc) (hfo_ret : hllcTyFirstOrder fd_hllc.retTy = Bool.true)
    (hinj : sub.Injective) (hvar : sub.var = id)
    (hparams_fd : fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hbody_sh : (fd_hllc.shiftVars k_sh).body = initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body)
    (hparams_sh : (fd_hllc.shiftVars k_sh).params = (fd.shiftVars k_sh).params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs (fd_hllc.params.map Prod.snd)) :
    TypedEvalEquiv prog fd_hllc.retTy
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      (((initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body).applySubst sub).substMany
        (((fd.shiftVars k_sh).params.map (fun p => progVar p.1)).zip hvs)) := by
  have hty₀ : HLLC.HasType prog [] (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs)) fd_hllc.retTy :=
    HLLC.HasType.substMany ((List.append_nil fd_hllc.params).symm ▸ hfd_wt) (listForall₂_to_hllc hvs_wt)
  have hty₁ : HLLC.HasType prog [] (((initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ As₀ e_body).applySubst sub).substMany
      (((fd.shiftVars k_sh).params.map (fun p => progVar p.1)).zip hvs)) fd_hllc.retTy := by
    rw [substMany_shiftVars_initSymWrapHLLC_eq hinj hvar hparams_fd hbody_sh hparams_sh hvs_wt]
    exact HasType.renameVars (hinj.comp (IdSubst.Injective.ofShiftVar k_sh)).applyHLLCVar hty₀
  refine ⟨⟨fun ⟨n, hp₀⟩ => ?_, fun ⟨n, hp₁⟩ => ?_⟩, fun n v₀ hv₀ => ?_, fun n v₁ hv₁ => ?_⟩
  · obtain ⟨_, hp₁, hr⟩ := stepEval_shiftVars_initSymWrapHLLC_fwd hprog hfd_wt hinj hvar hparams_fd hbody_sh hparams_sh hvs_wt hp₀
    cases hr; exact ⟨n, hp₁⟩
  · obtain ⟨_, hp₀, hr⟩ := stepEval_shiftVars_initSymWrapHLLC_bwd hprog hfd_wt hinj hvar hparams_fd hbody_sh hparams_sh hvs_wt hp₁
    cases hr; exact ⟨n, hp₀⟩
  · obtain ⟨_, hv₁, hr⟩ := stepEval_shiftVars_initSymWrapHLLC_fwd hprog hfd_wt hinj hvar hparams_fd hbody_sh hparams_sh hvs_wt hv₀
    cases hr with | val hα =>
    exact ⟨n, _, hv₁, hα.to_typedProgValRel_of_firstOrder hprog hfo_ret (stepEval_valHasType hprog hty₀ hv₀) (stepEval_valHasType hprog hty₁ hv₁)⟩
  · obtain ⟨_, hv₀, hr⟩ := stepEval_shiftVars_initSymWrapHLLC_bwd hprog hfd_wt hinj hvar hparams_fd hbody_sh hparams_sh hvs_wt hv₁
    cases hr with | val hα =>
    exact ⟨n, _, hv₀, hα.to_typedProgValRel_of_firstOrder hprog hfo_ret (stepEval_valHasType hprog hty₀ hv₀) (stepEval_valHasType hprog hty₁ hv₁)⟩

private theorem typedProgValRel_mkTupleTy_inv {prog : HLLC.Prog} :
    ∀ {τs : List HLLC.Ty} {bs₁ : List HLLC.Val} {v₀ : HLLC.Val},
      τs ≠ [] → τs.length = bs₁.length →
      TypedProgValRel prog (mkTupleTy τs) v₀ (mkTupleVal bs₁) →
      ∃ bs₀, v₀ = mkTupleVal bs₀ ∧ List.Forall₂ (fun b₀ p => TypedProgValRel prog p.1 b₀ p.2) bs₀ (τs.zip bs₁)
  | [], _, _, hne, _, _ => False.elim (hne rfl)
  | [τ], [b₁], v₀, _, _, h => ⟨[v₀], rfl, .cons h .nil⟩
  | [_], _ :: _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _ :: _, [_], _, _, hlen, _ => by simp at hlen
  | _ :: τ₁ :: τs', b₁ :: b₂ :: bs₁', _, _, hlen, ⟨a₀, w₀, _, _, rfl, heq, h₀, h₁⟩ => by
    injection heq with h_eq hw; subst h_eq hw
    obtain ⟨bs₀, rfl, htl⟩ := @typedProgValRel_mkTupleTy_inv prog (τ₁ :: τs') (b₂ :: bs₁') _ nofun (Nat.succ.inj hlen) h₁
    exact ⟨a₀ :: bs₀, by cases bs₀ <;> cases htl <;> rfl, .cons h₀ htl⟩

private theorem typedProgValRel_finalContVal_inv {prog : HLLC.Prog} (fd : FunDecl)
    {hv_ret : HLLC.Val} {bs₁ : List HLLC.Val} {w₀ : HLLC.Val}
    (hlen : fd.regions.length = bs₁.length)
    (hrel : TypedProgValRel prog (eraseReturnTy fd) w₀ (finalContVal fd hv_ret bs₁)) :
    let backTys := fd.regions.map (fun ρ => HLLC.Ty.fn (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
      (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ))))
    ∃ bs₀, w₀ = finalContVal fd hv_ret bs₀ ∧
      (fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true →
        bs₀.length = bs₁.length ∧
        List.Forall₂ (fun b₀ p => TypedProgValRel prog p.1 b₀ p.2) bs₀ (backTys.zip bs₁)) := by
  intro backTys
  unfold eraseReturnTy at hrel
  cases hmut : fd.params.any (fun x => x.2.hasMutBorrows)
  · rw [hmut] at hrel; simp only [Bool.false_eq_true, ↓reduceIte] at hrel
    rw [finalContVal_of_hasMut_false hv_ret bs₁ hmut] at hrel
    obtain ⟨heq, _⟩ := hrel.eq_and_hasType_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy); subst heq
    exact ⟨bs₁, (finalContVal_of_hasMut_false w₀ bs₁ hmut).symm, nofun⟩
  · rw [hmut] at hrel; simp only [↓reduceIte] at hrel
    cases hregs : fd.regions with
    | nil =>
      rw [hregs] at hlen hrel; cases bs₁ with | cons _ _ => simp at hlen | nil =>
      simp only [List.map_nil, finalContVal_nil] at hrel
      obtain ⟨heq, _⟩ := hrel.eq_and_hasType_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy); subst heq
      exact ⟨[], (finalContVal_nil fd w₀).symm, fun _ => ⟨rfl, by simp⟩⟩
    | cons ρ₀ ρs =>
      have hne_b : bs₁ ≠ [] := by intro h; rw [hregs, h] at hlen; simp at hlen
      rw [hregs] at hrel; simp only [List.map_cons] at hrel
      rw [finalContVal_eq_pair hmut hne_b] at hrel
      obtain ⟨r₀, t₀, _, _, rfl, heq, hr, ht⟩ := hrel; injection heq with h_eq hteq; subst h_eq hteq
      obtain ⟨heq_r, _⟩ := hr.eq_and_hasType_of_hasNoFn (eraseTySharp_hasNoFn fd.retTy); subst heq_r
      obtain ⟨bs₀, rfl, hfb⟩ := typedProgValRel_mkTupleTy_inv (τs := backTys)
        (by simp [backTys, hregs]) (by simp [backTys]; exact hlen) (by simpa [backTys, hregs] using ht)
      have hlen₀ : bs₀.length = bs₁.length := hfb.length_eq.trans (by simp [backTys]; omega)
      have hne₀ : bs₀ ≠ [] := fun h => hne_b (List.length_eq_zero_iff.mp (hlen₀.symm.trans (by simp [h])))
      exact ⟨bs₀, (finalContVal_eq_pair hmut hne₀).symm, fun _ => ⟨hlen₀, hfb⟩⟩

private theorem applyMergeAbsHLLC_absRelStep {keep : List RegionAbs} {S : EnvState} {Ω' : State}
    {A₀ A₁ A_m : RegionAbs}
    (hrel : StateRelEnv S (S.stepTo Ω' (applyMergeAbsHLLC A₀ A₁ A_m S.ρ)))
    (henv : ∀ id, Ω' id = S.Ω id)
    (hkeep : ∀ B ∈ keep, B.absId ≠ A₀.absId ∧ B.absId ≠ A₁.absId ∧ B.absId ≠ A_m.absId) :
    AbsRelStep keep S (S.stepTo Ω' (applyMergeAbsHLLC A₀ A₁ A_m S.ρ)) := by
  refine ⟨hrel, henv, ?_, ?_, ?_, ?_⟩
  · intro id _; dsimp [EnvState.stepTo, applyMergeAbsHLLC]; simp [identToHLLC_ne_backVar id]
  · intro x; dsimp [EnvState.stepTo, applyMergeAbsHLLC]; simp [progVar_ne_backVar]
  · intro σ; dsimp [EnvState.stepTo, applyMergeAbsHLLC]; simp [symVar_ne_backVar]
  · intro B hB; obtain ⟨h₀, h₁, hm⟩ := hkeep B hB
    dsimp [EnvState.stepTo, applyMergeAbsHLLC]
    rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
    simp [mt backVar_inj.mp h₀, mt backVar_inj.mp h₁, mt backVar_inj.mp hm]

private theorem merge_post_call_step_obligations
    {B₀ : Nat} {sub : IdSubst} {A_ext₀ A_reb A_in_mid in_bor out_ret : RegionVar → List Val}
    {Ω_rem : State} {ρ : RegionVar} {r a s : AbsId}
    (hloan_ext : AbsMapLoanProps A_ext₀)
    (hspec : ∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext₀ ρ').map (Val.applySubst sub)) (A_in_mid ρ') (in_bor ρ'))
    (hext_props : ∀ ℓ, ((A_ext₀ ρ).map (Val.applySubst sub)).any (·.containsLoan ℓ) = Bool.true →
      B₀ ≤ (ℓ : Nat) ∧ Ω_rem.FreshLoan ℓ ∧ (in_bor ρ).any (·.containsLoan ℓ) = Bool.false ∧
      (out_ret ρ).any (·.containsLoan ℓ) = Bool.false ∧
      ((A_ext₀ ρ).map (Val.applySubst sub)).countP (·.containsLoan ℓ) ≤ 1) :
    let A_r : RegionAbs := { absId := r, regions := [], vals := A_reb ρ }
    let A_a : RegionAbs := { absId := a, regions := [ρ], vals := out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub) }
    let A_m : RegionAbs := { absId := s, regions := [ρ], vals := A_in_mid ρ ++ out_ret ρ }
    (∀ ℓ, A_a.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false → ¬ Ω_rem.containsLoanShr ℓ) ∧
    (∀ ℓ, A_r.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
      Ω_rem.FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false) ∧
    (∀ ℓ v, .loanShr ℓ v ∈ A_in_mid ρ → Ω_rem.FreshLoan ℓ ∧ (A_in_mid ρ ++ out_ret ρ).countP (·.containsLoan ℓ) ≤ 1) := by
  refine ⟨fun ℓ hbs hnot => ?_, fun ℓ hlm _ => ?_, fun ℓ v hls => ?_⟩
  · simp only [RegionAbs.containsBorrowShrRes, List.any_append, Bool.or_eq_true, Bool.or_eq_false_iff] at hbs hnot
    exact hbs.elim (fun hbo => absurd hbo (by simp [hnot.2])) (fun hbe => let ⟨w, hw, hcw⟩ := List.any_eq_true.mp hbe
      State.not_containsLoanShr_of_freshLoan (hext_props ℓ (List.any_eq_true.mpr ⟨w, hw, containsLoan_of_containsBorrowShrRes_val hcw⟩)).2.1)
  · simp only [RegionAbs.containsLoanMut] at hlm; rw [((hspec ρ).loan_bor_props.1 ℓ).2.2.2.2.1] at hlm
    obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hlm; have hcl := Val.containsLoan_of_containsBorrowMut hcw
    obtain ⟨_, hf_rem, hin_f, hout_f, hcnt_e⟩ := hext_props ℓ (List.any_eq_true.mpr ⟨w, hw, hcl⟩)
    have hnbs : ((A_ext₀ ρ).map (Val.applySubst sub)).any (·.containsBorrowShrRes ℓ) = Bool.false :=
      List.any_eq_false.mpr fun z hz hcz => by
        cases eq_of_mem_of_countP_le_one hcnt_e hz hw (containsLoan_of_containsBorrowShrRes_val hcz) hcl
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        rcases hloan_ext.1 ρ u hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.applySubst, Val.containsBorrowShrRes, Val.containsBorrowMut] at hcz hcw
    refine ⟨hf_rem, ?_⟩; simp only [RegionAbs.containsLoan, List.any_append, hout_f, Bool.or_false]
    rw [((hspec ρ).loan_bor_props.1 ℓ).2.2.2.2.2.2.2.2.2.1, hin_f, hnbs]; rfl
  · obtain ⟨τ_ext, h_bs⟩ := (hspec ρ).loan_bor_props.2 ℓ v hls
    obtain ⟨_, hf_rem, hin_f, hout_f, hcnt_e⟩ := hext_props ℓ (List.any_eq_true.mpr ⟨.borrowShr ℓ τ_ext, h_bs, by simp [Val.containsLoan]⟩)
    have hcnt_out : (out_ret ρ).countP (·.containsLoan ℓ) = 0 := List.countP_eq_zero.mpr fun u hu => by simp [List.any_eq_false.mp hout_f u hu]
    have hcnt_in : (in_bor ρ).countP (·.containsLoan ℓ) = 0 := List.countP_eq_zero.mpr fun u hu => by simp [List.any_eq_false.mp hin_f u hu]
    have hle := ((hspec ρ).loan_bor_props.1 ℓ).2.2.2.2.2.2.2.2.2.2
    refine ⟨hf_rem, ?_⟩; rw [List.countP_append, hcnt_out]; omega

private theorem merge_post_call_nodup_obligations {Ω : State}
    {vals_reb vals_ext vals_rem vals_in vals_out : List Val} {A_r A_a : RegionAbs}
    (hWF : Ω.WF) (hspec : ReborrowExtSpec vals_reb vals_ext vals_rem vals_in)
    (hout_nobor : vals_out.flatMap Val.activeBorrowsMutTyped = [])
    (hA_r : A_r ∈ Ω.abs) (hA_a : A_a ∈ Ω.abs)
    (hvals_r : A_r.vals = vals_reb) (hvals_a : A_a.vals = vals_out ++ vals_ext) :
    ((vals_out.flatMap Val.activeLoansMutTyped).map Prod.fst).Nodup ∧
    ((vals_ext.flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup ∧
    ((vals_in.flatMap Val.activeBorrowsMutTyped).map Prod.fst).Nodup := by
  obtain ⟨_, hrb_ib, _, hel, _, _⟩ := hspec.loans_borrows_eq
  have h₁ := hWF.nodup_loansMutTyped hA_a
  have h₂ := hWF.nodup_borrowsMutTyped hA_a
  have h₃ := hWF.nodup_borrowsMutTyped hA_r
  refine ⟨?_, ?_, ?_⟩
  · simpa [RegionAbs.loansMutTyped, hvals_a, List.flatMap_append, hel] using h₁
  · simpa [RegionAbs.borrowsMutTyped, hvals_a, List.flatMap_append, hout_nobor] using h₂
  · simpa [RegionAbs.borrowsMutTyped, hvals_r, hrb_ib] using h₃

private theorem merge_post_call_head_hllc {prog_hllc : HLLC.Prog}
    {B₀ : Nat} {sub : IdSubst} {A_ext₀ A_reb A_in_mid in_bor out_ret : RegionVar → List Val}
    {ρ : RegionVar} {ρs' : List RegionVar} {r a s : AbsId} {rs' ins' : List AbsId}
    {Ω₀ : State} {As_done as_sig' : List RegionAbs} {ρ_cur : HLLCEnv} {f_r f_a g : HLLC.Val}
    (hloan_ext : AbsMapLoanProps A_ext₀) (hinj_loan : Function.Injective sub.loan)
    (hloan_sub : ∀ ℓ, B₀ ≤ (sub.loan ℓ : Nat))
    (hspec : ∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext₀ ρ').map (Val.applySubst sub)) (A_in_mid ρ') (in_bor ρ'))
    (hin_lt : ∀ ρ' ℓ, B₀ ≤ (ℓ : Nat) → (in_bor ρ').any (·.containsLoan ℓ) = Bool.false)
    (hout_lt : ∀ ρ' ℓ, B₀ ≤ (ℓ : Nat) → (out_ret ρ').any (·.containsLoan ℓ) = Bool.false)
    (hout_nobor : (out_ret ρ).flatMap Val.activeBorrowsMutTyped = [])
    (hρ_not : ρ ∉ ρs') (hΩ₀_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → Ω₀.FreshLoan ℓ)
    (hdone_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → ∀ B ∈ As_done, B.containsLoan ℓ = Bool.false)
    (hS : EnvState.TypedSemWF prog_hllc
      { Ω := (((Ω₀.pushAbsList (mkRegionAbsList ((r, ρ) :: rs'.zip ρs') (fun _ => []) A_reb)).pushAbsList
          (mkRegionAbsList ((a, ρ) :: ins'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => out_ret ρ' ++ (A_ext₀ ρ').map (Val.applySubst sub)))).pushAbsList As_done)
        ρ := ρ_cur })
    (huniq_all : ((((Ω₀.pushAbsList (mkRegionAbsList ((r, ρ) :: rs'.zip ρs') (fun _ => []) A_reb)).pushAbsList
      (mkRegionAbsList ((a, ρ) :: ins'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => out_ret ρ' ++ (A_ext₀ ρ').map (Val.applySubst sub)))).pushAbsList
      As_done).pushAbsList ({ absId := s, regions := [ρ], vals := in_bor ρ ++ out_ret ρ } :: as_sig')).AllUniqueAbs)
    (hlk_r : ρ_cur.lookup? (backVar r) = some f_r) (hi_r : IsIdentityClosureFor { absId := r, regions := [], vals := A_reb ρ } f_r)
    (hlk_a : ρ_cur.lookup? (backVar a) = some f_a) (hrel_a : TypedProgValRel prog_hllc ({ absId := a, regions := [ρ], vals := out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub) } : RegionAbs).backFnTy f_a g) :
    let as_reb' := mkRegionAbsList (rs'.zip ρs') (fun _ => []) A_reb
    let as_in' := mkRegionAbsList (ins'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => out_ret ρ' ++ (A_ext₀ ρ').map (Val.applySubst sub))
    let A_s : RegionAbs := { absId := s, regions := [ρ], vals := in_bor ρ ++ out_ret ρ }
    ∃ ρ_mid f_m,
      AbsRelStep (Ω₀.abs ++ as_reb' ++ (as_in' ++ As_done))
        { Ω := (((Ω₀.pushAbsList ({ absId := r, regions := [], vals := A_reb ρ } :: as_reb')).pushAbsList
            ({ absId := a, regions := [ρ], vals := out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub) } :: as_in')).pushAbsList As_done), ρ := ρ_cur }
        { Ω := (((Ω₀.pushAbsList as_reb').pushAbsList as_in').pushAbsList (As_done ++ [A_s])), ρ := ρ_mid } ∧
      ρ_mid.lookup? (backVar s) = some f_m ∧ TypedProgValRel prog_hllc A_s.backFnTy f_m g := by
  intro as_reb' as_in' A_s
  let A_r : RegionAbs := { absId := r, regions := [], vals := A_reb ρ }
  let A_a : RegionAbs := { absId := a, regions := [ρ], vals := out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub) }
  let Ω_cur := (((Ω₀.pushAbsList (A_r :: as_reb')).pushAbsList (A_a :: as_in')).pushAbsList As_done)
  have hnod5 : ((Ω_cur.abs ++ (A_s :: as_sig')).map RegionAbs.absId).Nodup := huniq_all
  have huniq_cur : Ω_cur.AllUniqueAbs := (List.nodup_append.mp (List.map_append ▸ hnod5)).1
  have hfresh_s_cur : Ω_cur.FreshAbsId s := fun ⟨B, hB, hEq⟩ =>
    (List.nodup_append.mp (List.map_append ▸ hnod5)).2.2 B.absId (List.mem_map_of_mem hB) s List.mem_cons_self hEq
  have hsplit_r := State.findAbs?_of_nodup_split huniq_cur (pre := Ω₀.abs) (A := A_r) (suf := as_reb' ++ (A_a :: as_in') ++ As_done) (by simp [Ω_cur, State.pushAbsList, List.append_assoc])
  have hsplit_a := State.findAbs?_of_nodup_split huniq_cur (pre := Ω₀.abs ++ (A_r :: as_reb')) (A := A_a) (suf := as_in' ++ As_done) (by simp [Ω_cur, State.pushAbsList, List.append_assoc])
  have hsplit_a2 := State.findAbs?_of_nodup_split (huniq_cur.removeAbs r) (pre := Ω₀.abs ++ as_reb') (A := A_a) (suf := as_in' ++ As_done) (by rw [hsplit_r.2]; simp [List.append_assoc])
  have hne_ra : r ≠ a := fun hEq => by
    subst hEq; have h := huniq_cur; simp only [State.AllUniqueAbs, Ω_cur, State.pushAbsList, A_r, A_a, List.append_assoc, List.map_append, List.map_cons] at h
    exact (List.nodup_cons.mp ((List.nodup_append.mp h).2.1)).1 (List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self))
  have hfresh_s_rem : ((Ω_cur.removeAbs r).removeAbs a).FreshAbsId s := fun ⟨B, hB, hEq⟩ => hfresh_s_cur ⟨B, (List.mem_filter.mp (List.mem_filter.mp hB).1).1, hEq⟩
  have hob := merge_post_call_step_obligations (r := r) (a := a) (s := s) hloan_ext hspec fun ℓ hcon =>
    merge_post_call_ext_props (Ω_rem := (Ω_cur.removeAbs r).removeAbs a) hloan_ext hinj_loan hloan_sub hspec hin_lt hout_lt hρ_not hΩ₀_lt hdone_lt (fun _ => rfl) hsplit_a2.2 hcon
  have hstep := (hspec ρ).mergeAndClearToSig (S := { Ω := Ω_cur, ρ := ρ_cur }) (A_reb := A_r) (A_final := A_a) s (out_ret ρ)
    hsplit_r.1 hsplit_a.1 (huniq_cur.uniqueAbsAt r) (huniq_cur.uniqueAbsAt a) hne_ra rfl rfl hfresh_s_rem hob.1 hob.2.1 hob.2.2
  dsimp only [EnvState.stepTo] at hstep; rw [State.updateAbsVals_pushAbs_self _ _ hfresh_s_rem] at hstep
  have htarget_eq : ((Ω_cur.removeAbs r).removeAbs a).pushAbs { absId := s, regions := A_r.regions ++ A_a.regions, vals := in_bor ρ ++ out_ret ρ } =
      (((Ω₀.pushAbsList as_reb').pushAbsList as_in').pushAbsList (As_done ++ [A_s])) :=
    State.ext (fun _ => rfl) (by simp [State.pushAbs, State.pushAbsList, hsplit_a2.2, A_r, A_a, A_s, List.append_assoc])
  rw [htarget_eq] at hstep
  obtain ⟨hnd_l, hnd_b₁, hnd_b₀⟩ := merge_post_call_nodup_obligations hS.wf.wf_Ω (hspec ρ) hout_nobor
    (List.mem_of_find?_eq_some hsplit_r.1) (List.mem_of_find?_eq_some hsplit_a.1) rfl rfl
  obtain ⟨f_m, hlk_m, hrel_m⟩ := mergeAndClearToSig_typedProgValRel (hspec ρ) s rfl rfl hout_nobor hnd_l hnd_b₁ hnd_b₀ hS.wf.no_tmp hlk_r hi_r hlk_a hrel_a
  refine ⟨_, f_m, applyMergeAbsHLLC_absRelStep (S := { Ω := Ω_cur, ρ := ρ_cur }) hstep (fun _ => rfl) fun B hB => ?_, hlk_m, hrel_m⟩
  have hB_rem : B ∈ ((Ω_cur.removeAbs r).removeAbs a).abs := hsplit_a2.2 ▸ hB
  exact ⟨bne_iff_ne.mp (List.mem_filter.mp (List.mem_filter.mp hB_rem).1).2,
    bne_iff_ne.mp (List.mem_filter.mp hB_rem).2, fun hEq => hfresh_s_rem ⟨B, hB_rem, hEq⟩⟩

private theorem merge_post_call_regions_hllc {prog_hllc : HLLC.Prog}
    {B₀ : Nat} {sub : IdSubst} {A_ext₀ A_reb A_in_mid in_bor out_ret : RegionVar → List Val}
    (hloan_ext : AbsMapLoanProps A_ext₀) (hinj_loan : Function.Injective sub.loan)
    (hloan_sub : ∀ ℓ, B₀ ≤ (sub.loan ℓ : Nat))
    (hspec : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (in_bor ρ))
    (hin_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (in_bor ρ).any (·.containsLoan ℓ) = Bool.false)
    (hout_lt : ∀ ρ ℓ, B₀ ≤ (ℓ : Nat) → (out_ret ρ).any (·.containsLoan ℓ) = Bool.false)
    (hout_nobor : ∀ ρ, (out_ret ρ).flatMap Val.activeBorrowsMutTyped = [])
    {ρs : List RegionVar} {rs ins sigs : List AbsId} {gs : List HLLC.Val}
    (Ω₀ : State) (As_done : List RegionAbs) {ρ_cur : HLLCEnv}
    (hS : EnvState.TypedSemWF prog_hllc
      { Ω := (((Ω₀.pushAbsList (mkRegionAbsList (rs.zip ρs) (fun _ => []) A_reb)).pushAbsList
          (mkRegionAbsList (ins.zip ρs) (fun ρ => [ρ]) (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub)))).pushAbsList As_done)
        ρ := ρ_cur })
    (hnodupR : ρs.Nodup) (hlen_r : rs.length = ρs.length) (hlen_i : ins.length = ρs.length) (hlen_s : sigs.length = ρs.length)
    (hΩ₀_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → Ω₀.FreshLoan ℓ)
    (hdone_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → ∀ B ∈ As_done, B.containsLoan ℓ = Bool.false)
    (huniq_all : ((((Ω₀.pushAbsList (mkRegionAbsList (rs.zip ρs) (fun _ => []) A_reb)).pushAbsList
      (mkRegionAbsList (ins.zip ρs) (fun ρ => [ρ]) (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub)))).pushAbsList
      As_done).pushAbsList (mkRegionAbsList (sigs.zip ρs) (fun ρ => [ρ]) (fun ρ => in_bor ρ ++ out_ret ρ))).AllUniqueAbs)
    (hid_reb : HasIdClosures (mkRegionAbsList (rs.zip ρs) (fun _ => []) A_reb) ρ_cur)
    (hrel_in : List.Forall₂ (fun A_a g => ∃ f_a, ρ_cur.lookup? (backVar A_a.absId) = some f_a ∧
        TypedProgValRel prog_hllc A_a.backFnTy f_a g)
      (mkRegionAbsList (ins.zip ρs) (fun ρ => [ρ]) (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub))) gs) :
    ∃ ρ_out : HLLCEnv,
      AbsRelStep (Ω₀.abs ++ As_done)
        { Ω := (((Ω₀.pushAbsList (mkRegionAbsList (rs.zip ρs) (fun _ => []) A_reb)).pushAbsList
              (mkRegionAbsList (ins.zip ρs) (fun ρ => [ρ]) (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub)))).pushAbsList As_done)
          ρ := ρ_cur }
        { Ω := (Ω₀.pushAbsList As_done).pushAbsList (mkRegionAbsList (sigs.zip ρs) (fun ρ => [ρ]) (fun ρ => in_bor ρ ++ out_ret ρ))
          ρ := ρ_out } ∧
      List.Forall₂ (fun A_s g => ∃ f_s, ρ_out.lookup? (backVar A_s.absId) = some f_s ∧
          TypedProgValRel prog_hllc A_s.backFnTy f_s g)
        (mkRegionAbsList (sigs.zip ρs) (fun ρ => [ρ]) (fun ρ => in_bor ρ ++ out_ret ρ)) gs := by
  induction ρs generalizing rs ins sigs gs As_done ρ_cur with
  | nil =>
    simp only [List.zip_nil_right, mkRegionAbsList, List.map_nil, State.pushAbsList_nil] at hrel_in ⊢
    cases hrel_in; exact ⟨ρ_cur, .refl _ _, .nil⟩
  | cons ρ ρs' ih =>
    cases rs with | nil => simp at hlen_r | cons r rs' =>
    cases ins with | nil => simp at hlen_i | cons a ins' =>
    cases sigs with | nil => simp at hlen_s | cons s sigs' =>
    obtain ⟨hρ_not, hnodupR'⟩ := List.nodup_cons.mp hnodupR
    cases hrel_in with | @cons _ g _ gs' hhd_in htl_in =>
    obtain ⟨f_a, hlk_a, hrel_a⟩ := hhd_in
    obtain ⟨f_r, hlk_r, hi_r⟩ := hid_reb { absId := r, regions := [], vals := A_reb ρ } List.mem_cons_self
    obtain ⟨ρ_mid, f_m, hstep, hlk_m, hrel_m⟩ := merge_post_call_head_hllc hloan_ext hinj_loan hloan_sub hspec
      hin_lt hout_lt (hout_nobor ρ) hρ_not hΩ₀_lt hdone_lt hS huniq_all hlk_r hi_r hlk_a hrel_a
    let as_reb' := mkRegionAbsList (rs'.zip ρs') (fun _ => []) A_reb
    let as_in' := mkRegionAbsList (ins'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => out_ret ρ' ++ (A_ext₀ ρ').map (Val.applySubst sub))
    let as_sig' := mkRegionAbsList (sigs'.zip ρs') (fun ρ' => [ρ']) (fun ρ' => in_bor ρ' ++ out_ret ρ')
    let A_r : RegionAbs := { absId := r, regions := [], vals := A_reb ρ }
    let A_a : RegionAbs := { absId := a, regions := [ρ], vals := out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub) }
    let A_s : RegionAbs := { absId := s, regions := [ρ], vals := in_bor ρ ++ out_ret ρ }
    have hdone'_lt : ∀ ℓ, B₀ ≤ (ℓ : Nat) → ∀ B ∈ As_done ++ [A_s], B.containsLoan ℓ = Bool.false := by
      intro ℓ hge B hB; rcases List.mem_append.mp hB with hBd | hBs; · exact hdone_lt ℓ hge B hBd
      obtain rfl := List.mem_singleton.mp hBs; simp [A_s, RegionAbs.containsLoan, List.any_append, hin_lt ρ ℓ hge, hout_lt ρ ℓ hge]
    have huniq_next : ((((Ω₀.pushAbsList as_reb').pushAbsList as_in').pushAbsList (As_done ++ [A_s])).pushAbsList as_sig').AllUniqueAbs := by
      have hsub : (Ω₀.abs ++ (as_reb' ++ (as_in' ++ (As_done ++ (A_s :: as_sig'))))).Sublist
          (Ω₀.abs ++ ((A_r :: as_reb') ++ ((A_a :: as_in') ++ (As_done ++ (A_s :: as_sig'))))) :=
        List.Sublist.append_left ((List.sublist_cons_self A_r as_reb').append
          ((List.sublist_cons_self A_a as_in').append (List.Sublist.refl _))) Ω₀.abs
      have hnod5 : ((Ω₀.abs ++ ((A_r :: as_reb') ++ ((A_a :: as_in') ++ (As_done ++ (A_s :: as_sig'))))).map RegionAbs.absId).Nodup := by
        simpa [State.AllUniqueAbs, State.pushAbsList, mkRegionAbsList, A_r, A_a, A_s, as_reb', as_in', as_sig', List.append_assoc] using huniq_all
      simpa [State.AllUniqueAbs, State.pushAbsList, List.append_assoc] using (hsub.map RegionAbs.absId).nodup hnod5
    have htl_in' : List.Forall₂ (fun A_x g_x => ∃ f_x, ρ_mid.lookup? (backVar A_x.absId) = some f_x ∧ TypedProgValRel prog_hllc A_x.backFnTy f_x g_x) as_in' gs' := by
      have haux : ∀ (xs : List RegionAbs) (ys : List HLLC.Val), (∀ A_x ∈ xs, A_x ∈ as_in') →
          List.Forall₂ (fun A_x g_x => ∃ f_x, ρ_cur.lookup? (backVar A_x.absId) = some f_x ∧ TypedProgValRel prog_hllc A_x.backFnTy f_x g_x) xs ys →
          List.Forall₂ (fun A_x g_x => ∃ f_x, ρ_mid.lookup? (backVar A_x.absId) = some f_x ∧ TypedProgValRel prog_hllc A_x.backFnTy f_x g_x) xs ys := by
        intro xs ys hm hr; induction hr with
        | nil => exact .nil
        | @cons A_x _ _ _ hh _ iht =>
          obtain ⟨f_x, hf_x, hr_x⟩ := hh
          exact .cons ⟨f_x, (hstep.2.2.2.2.2 A_x (by simp [as_in', hm A_x List.mem_cons_self])).trans hf_x, hr_x⟩
            (iht fun B hB => hm B (List.mem_cons_of_mem _ hB))
      exact haux as_in' gs' (fun _ h => h) htl_in
    obtain ⟨ρ_out, hstep_tl, hrel_tl⟩ := ih (gs := gs') (As_done ++ [A_s]) (hstep.preserves_typedSemWF hS) hnodupR'
      (Nat.succ.inj hlen_r) (Nat.succ.inj hlen_i) (Nat.succ.inj hlen_s) hdone'_lt huniq_next
      (fun C hC => let ⟨f, hf, hif⟩ := hid_reb C (List.mem_cons_of_mem _ hC); ⟨f, (hstep.2.2.2.2.2 C (by simp [hC])).trans hf, hif⟩) htl_in'
    have hend_eq : ((Ω₀.pushAbsList (As_done ++ [A_s])).pushAbsList as_sig') = ((Ω₀.pushAbsList As_done).pushAbsList (A_s :: as_sig')) :=
      State.ext (fun _ => rfl) (by simp [State.pushAbsList, List.append_assoc])
    exact ⟨ρ_out, (hstep.mono_keep fun C hC => by rcases List.mem_append.mp hC with h | h <;> simp [h]).trans
      (hend_eq ▸ hstep_tl.mono_keep fun C hC => by rcases List.mem_append.mp hC with h | h <;> simp [h]),
      .cons ⟨f_m, (hstep_tl.2.2.2.2.2 A_s (by simp)).trans hlk_m, hrel_m⟩ hrel_tl⟩

private theorem containsLoan_of_mem_activeMut {w : Val} {p : Loan × HLLC.Ty}
    (h : p ∈ w.activeLoansMutTyped ∨ p ∈ w.activeBorrowsMutTyped) : w.containsLoan p.1 = Bool.true := by
  induction w with
  | loanMut ℓ _ => rcases h with h | h <;> simp_all [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, Val.containsLoan]
  | borrowMut ℓ u ih =>
    rcases h with h | h <;> simp only [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, List.mem_cons] at h
    · exact Bool.or_eq_true_iff.mpr (.inr (ih (.inl h)))
    · rcases h with rfl | h'; · simp [Val.containsLoan]
      nomatch h'
  | loanShr ℓ u ih =>
    rcases h with h | h <;> simp only [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped] at h
    · exact Bool.or_eq_true_iff.mpr (.inr (ih (.inl h)))
    · exact Bool.or_eq_true_iff.mpr (.inr (ih (.inr h)))
  | pair a b iha ihb =>
    rcases h with h | h <;> simp only [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, List.mem_append] at h
    · exact Bool.or_eq_true_iff.mpr (h.elim (fun g => .inl (iha (.inl g))) (fun g => .inr (ihb (.inl g))))
    · exact Bool.or_eq_true_iff.mpr (h.elim (fun g => .inl (iha (.inr g))) (fun g => .inr (ihb (.inr g))))
  | left u _ ih | right u _ ih =>
    rcases h with h | h <;> exact ih (by first | exact .inl h | exact .inr h)
  | lit _ | sym _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases h with h | h <;> simp [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped] at h

private theorem absDelta_disj_obligations {B₀ : Nat} {sub : IdSubst}
    {A_ext₀ A_out₀ A_reb A_in_mid in_bor : RegionVar → List Val}
    (hinj_loan : Function.Injective sub.loan) (hloan_sub : ∀ ℓ, B₀ ≤ (sub.loan ℓ : Nat))
    (hspec : ∀ ρ', ReborrowExtSpec (A_reb ρ') ((A_ext₀ ρ').map (Val.applySubst sub)) (A_in_mid ρ') (in_bor ρ'))
    (hin_lt : ∀ ρ' ℓ, B₀ ≤ (ℓ : Nat) → (in_bor ρ').any (·.containsLoan ℓ) = Bool.false)
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext₀ ℓ → ¬ AbsMap.containsLoan A_out₀ ℓ) :
    (∀ ρ' p, p ∈ (A_reb ρ').flatMap Val.activeLoansMutTyped →
      p.1 ∉ ((A_reb ρ').flatMap Val.activeBorrowsMutTyped).map Prod.fst) ∧
    (∀ ρ' p, p ∈ ((A_out₀ ρ').map (Val.applySubst sub)).flatMap Val.activeLoansMutTyped →
      p.1 ∉ (((A_ext₀ ρ').map (Val.applySubst sub)).flatMap Val.activeBorrowsMutTyped).map Prod.fst) := by
  refine ⟨fun ρ' p hp hm => ?_, fun ρ' p hp hm => ?_⟩
  · rw [(hspec ρ').loans_borrows_eq.1] at hp; rw [(hspec ρ').loans_borrows_eq.2.1] at hm
    obtain ⟨w, hw, hpw⟩ := List.mem_flatMap.mp hp; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨ℓ₀, hℓ₀, _⟩ := Val.containsLoan_of_applySubst (containsLoan_of_mem_activeMut (.inr hpw))
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm; obtain ⟨z, hz, hqz⟩ := List.mem_flatMap.mp hq
    have hge : B₀ ≤ (q.1 : Nat) := hqp ▸ hℓ₀ ▸ hloan_sub ℓ₀
    exact List.any_eq_false.mp (hin_lt ρ' _ hge) z hz
      (containsLoan_of_mem_activeMut (.inr hqz))
  · obtain ⟨w₁, hw₁, hpw₁⟩ := List.mem_flatMap.mp hp; obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hw₁
    obtain ⟨ℓ₁, hℓ₁, hcu₁⟩ := Val.containsLoan_of_applySubst (containsLoan_of_mem_activeMut (.inl hpw₁))
    obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm; obtain ⟨w₂, hw₂, hqw₂⟩ := List.mem_flatMap.mp hq
    obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hw₂
    obtain ⟨ℓ₂, hℓ₂, hcu₂⟩ := Val.containsLoan_of_applySubst (containsLoan_of_mem_activeMut (.inr hqw₂))
    have heq := hinj_loan (hℓ₂.trans (hqp.trans hℓ₁.symm)); subst heq
    exact hdisjExt ℓ₂ ⟨ρ', u₂, hu₂, hcu₂⟩ ⟨ρ', u₁, hu₁, hcu₁⟩

private theorem dropVarsEnv_of_bindBotVars_hllc {prog_hllc : HLLC.Prog}
    {S_l : EnvState} {Ω_r : State} {ρ_r : HLLCEnv} {vars : List (Var × Ty)}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l { Ω := Ω_r.bindBotVars vars, ρ := ρ_r })
    (hS_r : ({ Ω := Ω_r.bindBotVars vars, ρ := ρ_r } : EnvState).TypedSemWF prog_hllc)
    (hfresh : ∀ x ∈ vars.map Prod.fst, Ω_r (.var x) = none)
    (hnodup : (vars.map Prod.fst).Nodup) :
    ∃ S'_l, DropVarsEnv .llbcPlus S_l vars S'_l ∧
      StateRelEnv S'_l { Ω := Ω_r, ρ := ρ_r } ∧
      ({ Ω := Ω_r, ρ := ρ_r } : EnvState).TypedSemWF prog_hllc := by
  induction vars generalizing S_l with
  | nil => exact ⟨S_l, .nil S_l, hrel, hS_r⟩
  | cons hd xs ih =>
    rcases hd with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hfresh hnodup
    let Ω'_r := Ω_r.bindBotVars xs
    have hx_none : Ω'_r (.var x) = none := by
      have haux : ∀ {bs : List (Var × Ty)} {Ω : State}, x ∉ bs.map Prod.fst → Ω (.var x) = none →
          (Ω.bindBotVars bs) (.var x) = none := fun {bs} => by
        induction bs with
        | nil => intro _ _ hn; exact hn
        | cons b tl ihb =>
          intro Ω hnm hn; simp only [List.map_cons, List.mem_cons, not_or] at hnm
          exact ihb hnm.2 (by rw [State.set_ne _ _ (fun h => hnm.1 (Ident.var.inj h))]; exact hn)
      exact haux hnodup.1 (hfresh x List.mem_cons_self)
    simp only [State.bindBotVars] at hrel hS_r
    rw [State.bindBotVars_set_var_comm hnodup.1 (.bot τ)] at hrel hS_r
    let S₀_r : EnvState := { Ω := Ω'_r.set (.var x) (.bot τ), ρ := ρ_r }
    let u_r : Unnamed := Ω'_r.maxUnnamed + 1
    have hu_none : Ω'_r (.unnamed u_r) = none := Ω'_r.unnamed_eq_none_of_maxUnnamed_lt (by omega)
    have hu_fresh : (S₀_r.Ω.set (.var x) (.bot τ)) (.unnamed u_r) = none := by
      dsimp only [S₀_r]
      rw [State.set_ne _ _ (fun h => Ident.noConfusion h), State.set_ne _ _ (fun h => Ident.noConfusion h)]
      exact hu_none
    obtain ⟨hv_r?, heval_r⟩ :=
      hS_r.wf.exists_evalHoleOrVal (v := .bot τ) (.id (.var x)) (fun _ hc => by cases hc)
    let ρ₁_r := (ρ_r.setOpt (anonVar u_r) hv_r?).erase (progVar x)
    have hdrop1_r : DropVarsEnv .llbcPlus S₀_r [(x, τ)]
        (S₀_r.stepTo (((S₀_r.Ω.set (.var x) (.bot τ)).set (.unnamed u_r) (.bot τ)).erase (.var x)) ρ₁_r) :=
      .cons (.base (by simp [S₀_r, State.inDom])) (State.set_self Ω'_r (.var x) (.bot τ)) rfl rfl hu_fresh heval_r (.nil _) rfl
    obtain ⟨S₁_l, hdrop1_l, hrel₁⟩ := DropVarsEnv.preserves_rel hS_l hrel hdrop1_r
    have hS₁_l : S₁_l.WF := hdrop1_l.preserves_wf hS_l
    have hΩ₁_r : (((S₀_r.Ω.set (.var x) (.bot τ)).set (.unnamed u_r) (.bot τ)).erase (.var x)) = Ω'_r.set (.unnamed u_r) (.bot τ) := by
      dsimp only [S₀_r]
      rw [State.erase_set_comm _ _ (fun h => Ident.noConfusion h), State.erase_set_self, State.erase_set_of_none hx_none]
    change StateRelEnv S₁_l { Ω := _, ρ := ρ₁_r } at hrel₁; rw [hΩ₁_r] at hrel₁
    have herase : StateRelEnv { Ω := Ω'_r.set (.unnamed u_r) (.bot τ), ρ := ρ₁_r } { Ω := Ω'_r, ρ := ρ₁_r.erase (anonVar u_r) } := by
      have h₀ := StateRelEnv.erase_unnamed_bot (S := { Ω := Ω'_r.set (.unnamed u_r) (.bot τ), ρ := ρ₁_r })
        (State.set_self Ω'_r (.unnamed u_r) (.bot τ))
      simpa [EnvState.eraseWithHLLC, State.erase_set_of_none hu_none, identToHLLC] using h₀
    have hwf₁ : ({ Ω := Ω'_r, ρ := ρ₁_r.erase (anonVar u_r) } : EnvState).WF := (hrel₁.trans herase).preserves_wf hS₁_l
    have heq : StateRelEnv { Ω := Ω'_r, ρ := ρ₁_r.erase (anonVar u_r) } { Ω := Ω'_r, ρ := ρ_r } :=
      .envEquiv
        (fun σ hnf => let ⟨hv, hlk⟩ := hwf₁.sym_bound σ hnf
          ⟨hv, hlk, by simpa [ρ₁_r, (anonVar_ne_symVar u_r σ).symm, (progVar_ne_symVar x σ).symm,
            HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u_r σ).symm] using hlk⟩)
        (fun A hA => let ⟨x₀, b₀, hlk⟩ := hwf₁.abs_bound A hA
          ⟨x₀, b₀, x₀, b₀, hlk, by simpa [ρ₁_r, (anonVar_ne_backVar u_r A.absId).symm, (progVar_ne_backVar x A.absId).symm,
            HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u_r A.absId).symm] using hlk, .refl _⟩)
        (fun id w hg hnb => by
          obtain ⟨hv, hlk, hevp⟩ := hwf₁.val_coherent id w hg hnb
          have hne_u : identToHLLC id ≠ anonVar u_r := fun h => by
            cases id with
            | var y => exact progVar_ne_anonVar y u_r h
            | unnamed v => cases anonVar_inj.mp h; rw [hu_none] at hg; cases hg
          have hne_x : identToHLLC id ≠ progVar x := fun h => by
            cases id with
            | var y => cases progVar_inj.mp h; rw [hx_none] at hg; cases hg
            | unnamed v => exact progVar_ne_anonVar x v h.symm
          have hlk₀ : ρ_r.lookup? (identToHLLC id) = some hv := by
            simpa [ρ₁_r, hne_u, hne_x, HLLCEnv.lookup?_setOpt_of_ne _ hne_u] using hlk
          exact ⟨hv, hv, hlk, hlk₀, ValLiveAgree.of_evalValWithPrev_both hevp hevp⟩)
        (fun j => by
          simp [ρ₁_r, (anonVar_ne_tmpVar u_r j).symm, (progVar_ne_tmpVar x j).symm,
            HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_tmpVar u_r j).symm])
    have hrel_next := (hrel₁.trans herase).trans heq
    have hS'_r : ({ Ω := Ω'_r, ρ := ρ_r } : EnvState).TypedSemWF prog_hllc :=
      ⟨⟨hrel_next.preserves_wf hS₁_l,
        fun σ t hs => hS_r.toSemWF.sym_wt σ t (hs.elim
          (fun ⟨id, w, hg, hc⟩ => .inl ⟨id, w, by rw [State.set_ne _ _ (fun h => by subst h; rw [hx_none] at hg; cases hg)]; exact hg, hc⟩) .inr),
        fun A hA => hS_r.toSemWF.abs_wt A hA⟩,
       fun id w hg hnb => hS_r.env_wt id w (by rw [State.set_ne _ _ (fun h => by subst h; rw [hx_none] at hg; cases hg)]; exact hg) hnb⟩
    obtain ⟨S₂_l, hdrop_xs, hrel₂, hS₂_r⟩ := ih hS₁_l hrel_next hS'_r (fun y hy => hfresh y (List.mem_cons_of_mem _ hy)) hnodup.2
    cases hdrop1_l with
    | cons hres_l hlook_l hover_l hupd_l hfresh_l heval_l hnil_l hsize_l =>
      cases hnil_l
      exact ⟨S₂_l, .cons hres_l hlook_l hover_l hupd_l hfresh_l heval_l hdrop_xs hsize_l, hrel₂, hS₂_r⟩

private theorem lookup_pushAbsList_of_insideAbs_false {Ω : State} (As : List RegionAbs) {h : Hole}
    (hna : h.insideAbs = Bool.false) : (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h₀ δ ih => simp only [Hole.insideAbs] at hna; cases δ <;> simp [State.lookup, ih hna]

private theorem resolvePlace_of_pushAbsList_ne_imm {Ω : State} {As : List RegionAbs}
    {k : Cap} {p : Place} {h : Hole} (hk : k ≠ .imm)
    (hres : ResolvePlace (Ω.pushAbsList As) k p h) : ResolvePlace Ω k p h := by
  refine ((@ResolvePlace.rec (Ω.pushAbsList As)
    (fun k p h _ => k ≠ .imm → ResolvePlace Ω k p h ∧ h.insideAbs = Bool.false)
    (fun k p h _ => k ≠ .imm → ResolvePlaceIn Ω k p h ∧ h.insideAbs = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres) hk).1
  · intro _ _ _ hdom _; exact ⟨.base hdom, rfl⟩
  · intro _ _ _ _ _ _ hl ih hk'
    obtain ⟨hr, hna⟩ := ih hk'; rw [lookup_pushAbsList_of_insideAbs_false As hna] at hl
    exact ⟨.projPairFst hr hl, hna⟩
  · intro _ _ _ _ _ _ hl hsz ih hk'
    obtain ⟨hr, hna⟩ := ih hk'; rw [lookup_pushAbsList_of_insideAbs_false As hna] at hl
    exact ⟨.projPairSnd hr hl hsz, hna⟩
  · intro _ _ _ _ _ _ hl ih hk'
    obtain ⟨hr, hna⟩ := ih hk'; rw [lookup_pushAbsList_of_insideAbs_false As hna] at hl
    exact ⟨.projSumLeft hr hl, hna⟩
  · intro _ _ _ _ _ _ hl ih hk'
    obtain ⟨hr, hna⟩ := ih hk'; rw [lookup_pushAbsList_of_insideAbs_false As hna] at hl
    exact ⟨.projSumRight hr hl, hna⟩
  · intro _ _ _ _ _ hk₀ _ hl ih hk'
    obtain ⟨hr, hna⟩ := ih hk'; rw [lookup_pushAbsList_of_insideAbs_false As hna] at hl
    exact ⟨.derefMutBorrow hk₀ hr hl, hna⟩
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact absurd rfl hk'
  · intro _ _ _ _ ih hk'; obtain ⟨hr, hna⟩ := ih hk'; exact ⟨.sub hr, hna⟩
  · intro _ _ _ _ _ _ _ hk'; exact absurd rfl hk'

private theorem update_pushAbsList_of_insideAbs_false {Ω : State} (As : List RegionAbs) {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) :
    (Ω.pushAbsList As).update h v = (Ω.update h v).map (fun Ω' => Ω'.pushAbsList As) := by
  induction h generalizing v with
  | id x => rfl
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hna
    cases δ <;> dsimp [State.update] <;> rw [lookup_pushAbsList_of_insideAbs_false As hna] <;>
      (cases Ω.lookup h₀ with
       | none => rfl
       | some u₀ => cases u₀ <;> first | rfl | exact ih hna)

private theorem hasVar_anonVar_translatePlace (Ω : State) (p : Place) (u : Unnamed) :
    (translatePlace Ω p).hasVar (anonVar u) = Bool.false := by
  have hta : (tmpVar 0 == anonVar u) = Bool.false := beq_false_of_ne (anonVar_ne_tmpVar u 0).symm
  induction p with
  | var x _ => exact beq_false_of_ne (progVar_ne_anonVar x u)
  | deref _ ih => exact ih
  | proj q δ ih =>
    cases δ with
    | fst | snd => exact ih
    | left | right =>
      dsimp only [translatePlace]; split
      · split; (exact beq_false_of_ne (anonVar_ne_symVar u _).symm); simp [HLLC.Expr.hasVar, ih, hta]
      · simp [HLLC.Expr.hasVar, ih, hta]

private theorem hasVar_anonVar_translateOperand (Ω : State) (op : Operand) (u : Unnamed) :
    (translateOperand Ω op).hasVar (anonVar u) = Bool.false := by
  induction op with
  | move p | copy p => exact hasVar_anonVar_translatePlace Ω p u
  | lit l => cases l <;> rfl
  | left o _ ih | right o _ ih => exact ih
  | pair o₀ o₁ ih₀ ih₁ => simp [translateOperand, HLLC.Expr.hasVar, ih₀, ih₁]

private theorem ProjOutput.hasNoDeadLeaves {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) : v.hasNoDeadLeaves = Bool.true := by
  induction h with
  | symbolic _ | «mut» _ | shared _ => rfl
  | pair _ _ _ ih₀ ih₁ => simp [Val.hasNoDeadLeaves, ih₀, ih₁]

private theorem map_translateOperand_applyCallSymbolicArgsEnv_idSubst
    (Ω_c : State) (args : List Operand) (v_p : Val) (u : Unnamed) (hv_p : HLLC.Val) (ρ_pre : HLLCEnv) :
    (args.map fun op => ((translateOperand Ω_c op).applySubst IdSubst.idSubst).substMany
      (applyCallSymbolicArgsEnv IdSubst.idSubst v_p u hv_p ρ_pre)) =
    args.map fun op => (translateOperand Ω_c op).substMany ρ_pre := by
  refine List.map_congr_left fun op _ => ?_
  simp only [HLLC.Expr.applySubst_idSubst, applyCallSymbolicArgsEnv]
  split
  · rfl
  · refine Expr.substMany_congr_lookup fun y hy => ?_
    have hne : y ≠ anonVar u := fun h => by
      subst h; rw [hasVar_anonVar_translateOperand Ω_c op u] at hy; cases hy
    change (ρ_pre.set (anonVar u) hv_p).lookup? y = ρ_pre.lookup? y
    simp [hne]

/-! ## 6. Framed Symbolic Function Call Bridge (`callSymbolic_hllc_framed_preserves`) -/

/-- Leaf typing of a borrow-checked body: every leaf continuation of the body's symbolic
    evaluation is well-typed (at its post-state) with the erased return type, and synthesized. -/
theorem body_contsWellTyped_and_synthConts {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State} {S : List (Outcome × State)} {K : List HLLC.Expr}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hlen : S.length = K.length)
    (hpost : ∀ i (hi : i < S.length),
      (∃ Ω_p, S[i] = (.panic, Ω_p) ∧ K[i]'(hlen ▸ hi) = .panic) ∨
      (∃ Ω' Ω₁, S[i] = (.ret, Ω') ∧ FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧
        StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) (K[i]'(hlen ▸ hi)))) :
    ContsWellTyped prog_hllc S K (eraseReturnTy fd) ∧ ∀ k ∈ K, SynthCont k := by
  have ⟨hlenAbs, hext⟩ : absIds.length = fd.regions.length ∧
      InitExternList State.empty (fd.params.map Prod.snd) A_ext := by
    match hinit with | .mk hl _ he _ _ _ _ _ => exact ⟨hl, he⟩
  refine ⟨fun i hi _ _ hw_i => ?_, fun k hmk => ?_⟩
  · rcases hpost i hi with ⟨_, _, hk_p⟩ | ⟨_, _, hS_eq, hfinal, hrel⟩
    · rw [hk_p]; exact .panic
    · exact stateRelHLLC_hasType hrel (finalContHLLC_contWellTyped hlenAbs hext hfinal)
        (by simpa [hS_eq] using hw_i)
  · obtain ⟨i, hiK, rfl⟩ := List.mem_iff_getElem.mp hmk
    rcases hpost i (hlen.symm ▸ hiK) with ⟨_, _, hk_p⟩ | ⟨_, _, _, _, hrel⟩
    · rw [hk_p]; exact ⟨.panic, fun _ => rfl⟩
    · exact hrel.preserves_synthCont (.of_finalContHLLC fd absIds)

private theorem body_contWellTyped_and_synthCont {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State} {S : List (Outcome × State)} {K : List HLLC.Expr} {e_body : HLLC.Expr}
    (hsig : ProgSigsMatch prog prog_hllc)
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (heval : SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e_body)
    (hlen : S.length = K.length)
    (hpost : ∀ i (hi : i < S.length),
      (∃ Ω_p, S[i] = (.panic, Ω_p) ∧ K[i]'(hlen ▸ hi) = .panic) ∨
      (∃ Ω' Ω₁, S[i] = (.ret, Ω') ∧ FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧
        StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) (K[i]'(hlen ▸ hi)))) :
    ContWellTyped prog_hllc Ω₀ e_body (eraseReturnTy fd) ∧ SynthCont e_body :=
  have h := body_contsWellTyped_and_synthConts (prog_hllc := prog_hllc) hinit hlen hpost
  ⟨fun _ hw₀ => symEvalStmtHLLC_hasType hsig heval h.1 hw₀, heval.preserves_synthCont h.2⟩

private theorem ValBindExact.lookup?_bindValSymsEnv_sym {w : Val} {hv : HLLC.Val}
    (hb : ValBindExact w hv) {Ω : State} {ρ₀ : HLLCEnv} (hev : EvalVal Ω ρ₀ w (some hv))
    (ρ : HLLCEnv) (σ : SymId) :
    (σ ∈ w.allSyms → (bindValSymsEnv w hv ρ).lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) ∧
    (ρ.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) →
      (bindValSymsEnv w hv ρ).lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) := by
  induction hb generalizing ρ with
  | lit _ => exact ⟨nofun, id⟩
  | @sym σ₀ _ hv₀ =>
    generalize ho : (some hv₀ : Option HLLC.Val) = o at hev; cases hev
    dsimp only [bindValSymsEnv]; rw [HLLCEnv.lookup?_set]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Val.allSyms, List.mem_singleton] at h; subst h; simp [ho]
    · by_cases hs : symVar σ = symVar σ₀
      · cases symVar_inj.mp hs; simp [ho]
      · simp [hs, h]
  | pair _ _ ih₀ ih₁ =>
    generalize ho : (some (_ : HLLC.Val) : Option HLLC.Val) = o at hev
    cases hev with | @pair _ _ a? b? g₀ g₁ =>
    cases a? <;> cases b? <;> simp [pairHLLCOpt] at ho; obtain ⟨rfl, rfl⟩ := ho
    dsimp only [bindValSymsEnv]
    exact ⟨fun hm => (List.mem_append.mp hm).elim
        (fun h₀ => (ih₁ g₁ _).2 ((ih₀ g₀ ρ).1 h₀)) (fun h₁ => (ih₁ g₁ _).1 h₁),
      fun h => (ih₁ g₁ _).2 ((ih₀ g₀ ρ).2 h)⟩
  | left _ _ ih =>
    generalize ho : (some (_ : HLLC.Val) : Option HLLC.Val) = o at hev
    cases hev with | @left _ _ a? g => cases a? <;> simp at ho; subst ho; exact ih g ρ
  | right _ _ ih =>
    generalize ho : (some (_ : HLLC.Val) : Option HLLC.Val) = o at hev
    cases hev with | @right _ _ a? g => cases a? <;> simp at ho; subst ho; exact ih g ρ
  | borrowMut _ _ ih => cases hev with | borrowMut _ g => exact ih g ρ
  | loanShr _ _ ih => cases hev with | loanShr _ g => exact ih g ρ

private theorem initExternList_noSym {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (h : InitExternList Ω τs A) : ∀ ρ u, u ∈ A ρ → u.isSymFree = Bool.true := by
  have h1 : ∀ {τ A₀}, InitExtern Ω τ A₀ → ∀ ρ u, u ∈ A₀ ρ → u.isSymFree = Bool.true := by
    intro _ _ he; induction he with
    | symbolic _ => nofun
    | pair _ _ _ ih₀ ih₁ => intro ρ u hu; exact (List.mem_append.mp hu).elim (ih₀ ρ u) (ih₁ ρ u)
    | @shared ρ₀ _ _ _ | @«mut» ρ₀ _ _ _ =>
      intro ρ u hu; by_cases hr : ρ = ρ₀ <;> simp_all [Val.isSymFree]
  induction h with
  | nil => nofun
  | cons hhd _ _ ih => intro ρ u hu; exact (List.mem_append.mp hu).elim (h1 hhd ρ u) (ih ρ u)

private theorem projOutputList_mem_allRegions {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val} (h : ProjOutputList Ω τs vs A) :
    ∀ ρ u, u ∈ A ρ → ∃ τ ∈ τs, ρ ∈ τ.allRegions := by
  have h1 : ∀ {τ v A₀}, ProjOutput Ω τ v A₀ → ∀ ρ u, u ∈ A₀ ρ → ρ ∈ τ.allRegions := by
    intro _ _ _ ho; induction ho with
    | symbolic _ _ => nofun
    | pair _ _ _ ih₀ ih₁ =>
      intro ρ u hu; simp only [Ty.allRegions, List.mem_append]
      exact (List.mem_append.mp hu).imp (ih₀ ρ u) (ih₁ ρ u)
    | @shared ρ₀ _ _ _ _ | @«mut» ρ₀ _ _ _ _ =>
      intro ρ u hu; by_cases hr : ρ = ρ₀ <;> simp_all [Ty.allRegions]
  induction h with
  | nil => nofun
  | @cons τ _ _ _ _ _ hhd _ _ ih =>
    intro ρ u hu; rcases List.mem_append.mp hu with h₀ | h₁
    · exact ⟨τ, List.mem_cons_self, h1 hhd ρ u h₀⟩
    · obtain ⟨t, ht, hρ⟩ := ih ρ u h₁; exact ⟨t, List.mem_cons_of_mem _ ht, hρ⟩

private theorem ValBindExact.expandShrLoans_eq_self {w : Val} {hv : HLLC.Val}
    (hb : ValBindExact w hv) (As : List RegionAbs) : w.expandShrLoans As = w := by
  induction hb with
  | lit _ | sym _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [Val.expandShrLoans, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.expandShrLoans, ih]

private theorem initSymWrapHLLC_applySubst_eq {sub : IdSubst} (hvar : sub.var = id)
    (fd : FunDecl) (absIds : List AbsId) {paramVals : List Val} {hvs : List HLLC.Val}
    (As : List RegionAbs) (e_body : HLLC.Expr)
    (hbe : List.Forall₂ (fun v₀ hv => ValBindExact ((v₀.expandShrLoans As).applySubst sub) hv) paramVals hvs) :
    (initSymWrapHLLC fd absIds paramVals As e_body).applySubst sub =
      initSymWrapHLLC fd (absIds.map sub.absId)
        (paramVals.map fun v => (v.expandShrLoans As).applySubst sub) [] (e_body.applySubst sub) := by
  have hinner : (absIds.foldr (fun a acc => HLLC.Expr.letIn (backVar a) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body).applySubst sub =
      (absIds.map sub.absId).foldr (fun a acc => HLLC.Expr.letIn (backVar a) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) (e_body.applySubst sub) := by
    induction absIds with
    | nil => rfl
    | cons a _ ih =>
      dsimp only [List.foldr_cons, List.map_cons]
      rw [HLLC.Expr.applySubst_letIn, IdSubst.applyHLLCVar_backVar, ih]; rfl
  have houter : ∀ (xs : List LLBC.Var) (pvs : List Val) (ws : List HLLC.Val) (k : HLLC.Expr),
      List.Forall₂ (fun v₀ hv => ValBindExact ((v₀.expandShrLoans As).applySubst sub) hv) pvs ws →
      (((xs.zip pvs).foldr (fun (x, v_p) acc => bindValSyms (v_p.expandShrLoans As) (.var (progVar x)) acc) k).applySubst sub) =
      (xs.zip (pvs.map fun v => (v.expandShrLoans As).applySubst sub)).foldr
        (fun (x, w) acc => bindValSyms (w.expandShrLoans []) (.var (progVar x)) acc) (k.applySubst sub) := by
    intro xs pvs ws k hb; induction hb generalizing xs with
    | nil => simp
    | @cons v_p _ _ _ hbh _ ih =>
      cases xs with
      | nil => simp
      | cons x xs' =>
        simp only [List.map_cons, List.zip_cons_cons, List.foldr_cons,
          bindValSyms_applySubst, ih xs', hbh.expandShrLoans_eq_self []]
        have hx : (HLLC.Expr.var (progVar x)).applySubst sub = .var (progVar x) := by
          simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars, IdSubst.applyHLLCVar_progVar, hvar]
        rw [hx]
  unfold initSymWrapHLLC
  exact (houter (fd.params.map Prod.fst) paramVals hvs _ hbe).trans (by rw [hinner])

private theorem bindParamSymsEnv_lookup?_sym_of_evalVal {Ω : State} {ρ₀ : HLLCEnv}
    {ws : List Val} {hvs : List HLLC.Val}
    (hbe : List.Forall₂ ValBindExact ws hvs)
    (hevs : List.Forall₂ (fun w hv => EvalVal Ω ρ₀ w (some hv)) ws hvs)
    (ρ : HLLCEnv) (σ : SymId) :
    ((∃ w, w ∈ ws ∧ σ ∈ w.allSyms) →
      (bindParamSymsEnv (ws.zip hvs) [] ρ).lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) ∧
    (ρ.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) →
      (bindParamSymsEnv (ws.zip hvs) [] ρ).lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) := by
  induction hbe generalizing ρ with
  | nil =>
    refine ⟨?_, id⟩
    rintro ⟨_, hm, _⟩; cases hm
  | @cons w hv _ _ hbh _ ih =>
    cases hevs with | cons heh het =>
    dsimp only [List.zip_cons_cons, bindParamSymsEnv]
    rw [hbh.expandShrLoans_eq_self []]
    have h₀ := hbh.lookup?_bindValSymsEnv_sym heh ρ σ
    have h₁ := ih het (bindValSymsEnv w hv ρ)
    refine ⟨?_, fun h => h₁.2 (h₀.2 h)⟩
    rintro ⟨u, hu, hs⟩
    exact (List.mem_cons.mp hu).elim (fun h => h₁.2 (h₀.1 (h ▸ hs))) (fun hm => h₁.1 ⟨u, hm, hs⟩)

private theorem typedProgValRel_idClosure_right {prog : HLLC.Prog} {A : RegionAbs} {f : HLLC.Val}
    (hi : IsIdentityClosureFor A f) :
    TypedProgValRel prog A.backFnTy f (.lam (tmpVar 0) (.var (tmpVar 0))) := by
  dsimp only [RegionAbs.backFnTy]
  have hg : ∀ va : HLLC.Val, HLLC.StepEval prog 2
      (.app (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) (.val va)) (.val va) :=
    fun va => .appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 va)
  refine ⟨hi.2.1, ⟨_, _, rfl⟩, fun va m₀ res₀ hva hne₀ hev₀ => ?_, fun va m₁ res₁ hva hne₁ hev₁ => ?_⟩
  · cases hi.2.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1 with | val hs₀ =>
    cases stepEval_det_nondiv hev₀ hs₀.prog_weaken_empty hne₀ nofun
    exact ⟨2, hg va, fun _ h => by cases h; exact hi.1 ▸ hva⟩
  · cases hi.2.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1 with | val hs₀ =>
    cases stepEval_det_nondiv hev₁ (hg va) hne₁ nofun
    exact ⟨_, hs₀.prog_weaken_empty, fun _ h => by cases h; exact hi.1 ▸ hva⟩

private theorem projOutputList_noLoanShr_and_outEq {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val} (h : ProjOutputList Ω τs vs A) (ℓ : Loan) :
    (∀ v ∈ vs, v.findSharedLoan? ℓ = none) ∧
    (∀ ρ w_l, w_l ∈ A ρ → ∀ w, w_l.findSharedLoan? ℓ = some w → w_l = .loanShr ℓ w) := by
  have h1 : ∀ {τ v A₀}, ProjOutput Ω τ v A₀ → v.findSharedLoan? ℓ = none ∧
      ∀ ρ w_l, w_l ∈ A₀ ρ → ∀ w, w_l.findSharedLoan? ℓ = some w → w_l = .loanShr ℓ w := by
    intro _ _ _ ho; induction ho with
    | symbolic _ _ => exact ⟨rfl, nofun⟩
    | @«mut» ρ₀ _ _ _ _ => refine ⟨rfl, fun ρ w_l hm w hf => ?_⟩; by_cases hr : ρ = ρ₀ <;> simp_all [Val.findSharedLoan?]
    | @shared ρ₀ _ _ _ _ => refine ⟨rfl, fun ρ w_l hm w hf => ?_⟩; by_cases hr : ρ = ρ₀ <;> simp_all [Val.findSharedLoan?]
    | pair _ _ _ ih₀ ih₁ =>
      exact ⟨by simp [Val.findSharedLoan?, ih₀.1, ih₁.1],
        fun ρ w_l hm w hf => (List.mem_append.mp hm).elim (fun g => ih₀.2 ρ w_l g w hf) (fun g => ih₁.2 ρ w_l g w hf)⟩
  induction h with
  | nil => exact ⟨nofun, nofun⟩
  | cons hhd _ _ ih =>
    exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ (h1 hhd).1) (ih.1 v),
      fun ρ w_l hm w hf => (List.mem_append.mp hm).elim (fun g => (h1 hhd).2 ρ w_l g w hf) (fun g => ih.2 ρ w_l g w hf)⟩

private theorem abs_findSome_of_mem_loanShr {As : List RegionAbs} {A₀ : RegionAbs} {ℓ : Loan} {w : Val}
    (hsum : absSumCnt (Val.countLoanShr ℓ) As ≤ 1) (hA₀ : A₀ ∈ As) (hw : .loanShr ℓ w ∈ A₀.vals) :
    As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w := by
  have hmem_le : ∀ {α : Type} (f : α → Nat) {x : α} {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum := by
    intro _ f _ xs hm; induction xs with
    | nil => cases hm
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (List.mem_cons.mp hm).elim (fun e => by subst e; omega) (fun h => by have := ih h; omega)
  have hzero : ∀ u : Val, u.countLoanShr ℓ = 0 → u.findSharedLoan? ℓ = none := by
    intro u; induction u with
    | loanShr ℓ' v ih =>
      intro hc; simp only [Val.countLoanShr] at hc; split at hc
      · omega
      · rename_i hne; have hne' : (ℓ' == ℓ) = Bool.false := beq_false_of_ne (fun e => hne (beq_iff_eq.mpr e.symm))
        simp [Val.findSharedLoan?, hne', ih (by omega)]
    | pair _ _ ih₀ ih₁ => intro hc; simp only [Val.countLoanShr] at hc; simp [Val.findSharedLoan?, ih₀ (by omega), ih₁ (by omega)]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih => intro hc; exact ih hc
    | _ => intro; rfl
  have hvals : ∀ {vs : List Val}, (vs.map (Val.countLoanShr ℓ)).sum ≤ 1 → .loanShr ℓ w ∈ vs →
      vs.findSome? (Val.findSharedLoan? ℓ) = some w := by
    intro vs hs hm; induction vs with
    | nil => cases hm
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons] at hs
      rcases List.mem_cons.mp hm with rfl | htl
      · simp [Val.findSharedLoan?]
      · have hge : 1 ≤ (us.map (Val.countLoanShr ℓ)).sum := by
          have := hmem_le (Val.countLoanShr ℓ) htl; simp [Val.countLoanShr] at this; omega
        simp [hzero u (by omega), ih (by omega) htl]
  induction As with
  | nil => cases hA₀
  | cons B Bs ih =>
    simp only [absSumCnt, listSumCnt, List.map_cons, List.sum_cons] at hsum
    have hpos : 1 ≤ (A₀.vals.map (Val.countLoanShr ℓ)).sum := by
      have := hmem_le (Val.countLoanShr ℓ) hw; simp [Val.countLoanShr] at this; omega
    rcases List.mem_cons.mp hA₀ with rfl | htl
    · simp [hvals (by omega) hw]
    · have hge : 1 ≤ (Bs.map fun A : RegionAbs => (A.vals.map (Val.countLoanShr ℓ)).sum).sum :=
        Nat.le_trans hpos (hmem_le (fun A : RegionAbs => (A.vals.map (Val.countLoanShr ℓ)).sum) htl)
      have hb_none : B.vals.findSome? (Val.findSharedLoan? ℓ) = none :=
        List.findSome?_eq_none_iff.mpr fun u hu => hzero u (by
          have := hmem_le (Val.countLoanShr ℓ) hu; omega)
      simp [hb_none, ih (by simpa [absSumCnt, listSumCnt] using Nat.le_trans (Nat.le_add_left _ _) hsum) htl]

private theorem evalVal_of_evalValWithPrev_noDead {Ω : State} {ρ : HLLCEnv} {u : Val} {pr o : Option HLLC.Val}
    (hnd : u.hasNoDeadLeaves = Bool.true) (hevp : EvalValWithPrev Ω ρ u pr o) : EvalVal Ω ρ u o := by
  induction hevp with
  | lit l => exact .lit l
  | sym σ τ => exact .sym σ τ
  | borrowShr τ _ hf hw => exact .borrowShr τ hf hw
  | borrowRes τ _ hf hw => exact .borrowRes τ hf hw
  | bot | loanMut | ignored => simp [Val.hasNoDeadLeaves] at hnd
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoDeadLeaves, Bool.and_eq_true] at hnd
    exact .pair (ih₀ hnd.1) (ih₁ hnd.2)
  | left τ _ ih => exact .left τ (ih hnd)
  | right τ _ ih => exact .right τ (ih hnd)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hnd)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hnd)

private theorem findAbs?_of_mem_allUniqueAbs {Ω : State} {B : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hm : B ∈ Ω.abs) : Ω.findAbs? B.absId = some B := by
  have haux : ∀ As : List RegionAbs, (As.map RegionAbs.absId).Nodup → B ∈ As →
      As.find? (fun C => C.absId == B.absId) = some B := by
    intro As hnd hB; induction As with
    | nil => cases hB
    | cons C Cs ih =>
      obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hB with rfl | htl
      · simp
      · have hne : (C.absId == B.absId) = Bool.false := beq_false_of_ne fun e => hn (e ▸ List.mem_map_of_mem htl)
        simp [hne, ih hnd' htl]
  exact haux Ω.abs hall hm

private theorem Val.hasNoDeadLeaves_applySubst (sub : IdSubst) : ∀ v : Val, (v.applySubst sub).hasNoDeadLeaves = v.hasNoDeadLeaves
  | .lit _ | .sym _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .pair a b => by simp [Val.applySubst, Val.hasNoDeadLeaves, Val.hasNoDeadLeaves_applySubst sub a, Val.hasNoDeadLeaves_applySubst sub b]
  | .left u _ | .right u _ | .borrowMut _ u | .loanShr _ u => Val.hasNoDeadLeaves_applySubst sub u

private theorem projOutputList_hasNoDeadLeaves {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val} (h : ProjOutputList Ω τs vs A) : ∀ v ∈ vs, v.hasNoDeadLeaves = Bool.true := by
  induction h with
  | nil => nofun
  | cons hhd _ _ ih => intro v hv; exact (List.mem_cons.mp hv).elim (fun e => e ▸ hhd.hasNoDeadLeaves) (ih v)

private theorem initSym_shr_and_eval_hllc {prog : HLLC.Prog}
    {fd' : FunDecl} {absIds₀ : List AbsId} {A_ext₀ : RegionVar → List Val}
    {paramVals₀ : List Val} {Ω_init Ω_f : State} {sub : IdSubst}
    {S₂_fr : EnvState} {hvs : List HLLC.Val}
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (hregs : ∀ p ∈ fd'.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd'.regions)
    (hinj : sub.Injective) (hvar : sub.var = id)
    (hΩ₂_fr : S₂_fr.Ω = Ω_f.union (Ω_init.applySubst sub)) (hS₂_fr : S₂_fr.WF)
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs ((fd'.params.map Prod.snd).map eraseTySharp))
    (hparams_lk : List.Forall₂ (fun x hv => S₂_fr.ρ.lookup? (progVar x) = some hv) (fd'.params.map Prod.fst) hvs) :
    let ws := paramVals₀.map fun v => (v.expandShrLoans Ω_init.abs).applySubst sub
    List.Forall₂ ValBindExact ws hvs ∧
    List.Forall₂ (fun w hv => EvalVal S₂_fr.Ω S₂_fr.ρ w (some hv)) ws hvs ∧
    (∀ σ, ¬ Ω_init.FreshSym σ → ∃ w ∈ ws, sub.sym σ ∈ w.allSyms) := by
  cases hinit with | mk hlenAbs₀ hnodupAbs₀ hext₀ hparams₀ hdisjExt₀ hA_in₀ hnodupV hnodupR =>
  rename_i A_out_params₀ A_in₀
  have hshr : ∀ ρ₀ w_l, w_l ∈ A_out_params₀ ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
      A_in₀.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w ∧
      S₂_fr.Ω.findSharedLoanVal? (sub.loan ℓ) = some (w.applySubst sub) := by
    intro ρ₀ w_l hw_l ℓ w hfl
    obtain rfl := (projOutputList_noLoanShr_and_outEq hparams₀ ℓ).2 ρ₀ w_l hw_l w hfl
    obtain ⟨τ, hτ, hρ⟩ := projOutputList_mem_allRegions hparams₀ ρ₀ _ hw_l
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hregs p hp ρ₀ hρ)
    let A₀ : RegionAbs :=
      { absId := absIds₀[idx]'(hlenAbs₀.symm ▸ hidx), regions := [fd'.regions[idx]], vals := A_ext₀ fd'.regions[idx] ++ A_out_params₀ fd'.regions[idx] }
    have hA₀ : A₀ ∈ A_in₀ := by
      rw [hA_in₀]; have hz : idx < (absIds₀.zip fd'.regions).length := by simp [hlenAbs₀, hidx]
      exact List.mem_map.mpr ⟨(absIds₀[idx], fd'.regions[idx]), by simpa [List.getElem_zip] using List.getElem_mem hz, rfl⟩
    have huniq_init := State.UniqueLoanShr.of_union_applySubst hinj (hΩ₂_fr ▸ hS₂_fr.uniqueLoanShr)
    refine ⟨abs_findSome_of_mem_loanShr (by simpa [FunDecl.initSymState] using (huniq_init ℓ).2.2.1) hA₀
        (List.mem_append_right _ hw_l), ?_⟩
    obtain ⟨j, hj, hget_j⟩ := List.getElem_of_mem (List.mem_append_right (A_ext₀ fd'.regions[idx]) hw_l)
    have hA_fr : A₀.applySubst sub ∈ S₂_fr.Ω.abs := by
      rw [hΩ₂_fr]; exact List.mem_append_right _ (List.mem_map_of_mem (by simpa [FunDecl.initSymState] using hA₀))
    have hfA := findAbs?_of_mem_allUniqueAbs hS₂_fr.wf_Ω.allUniqueAbs hA_fr; rw [RegionAbs.applySubst_absId] at hfA
    have hlk_fr : S₂_fr.Ω.lookup (.abs (sub.absId A₀.absId) j) = some (.loanShr (sub.loan ℓ) (w.applySubst sub)) := by
      simp only [State.lookup, hfA, RegionAbs.applySubst, List.getElem?_map, Option.map_eq_some_iff]
      exact ⟨.loanShr ℓ w, by rw [List.getElem?_eq_getElem hj]; exact congrArg some hget_j, rfl⟩
    exact State.findSharedLoanVal?_of_lookup_loanShr (hS₂_fr.uniqueLoanShr _) hlk_fr (hS₂_fr.wf_Ω.allUniqueAbs.uniqueAbsIn _)
  obtain ⟨hbe, hevs_exp, hsym_all⟩ := projOutputList_expandShrLoans_props (As := A_in₀) (sub := sub)
    hparams₀ hvs_wt fun ρ₀ w_l hw ℓ w hf => (hshr ρ₀ w_l hw ℓ w hf).1
  have hnod_r := (List.nodup_cons.mp hnodupV).2
  have hlen_xp : (fd'.params.map Prod.fst).length = paramVals₀.length := by
    have h₁ := hparams₀.closedUnder_props.1; simp at h₁ ⊢; omega
  have hlen_pv : paramVals₀.length = hvs.length := by
    have h₁ := hparams₀.closedUnder_props.1; have h₂ := hvs_wt.length_eq; simp at h₁ h₂; omega
  have hf2_map : ∀ {R : Val → HLLC.Val → Prop} (f : Val → Val) {xs : List Val} {ys : List HLLC.Val},
      List.Forall₂ (fun x y => R (f x) y) xs ys → List.Forall₂ R (xs.map f) ys := by
    intro _ _ _ _ hf; induction hf with | nil => exact .nil | cons hh _ ih => exact .cons hh ih
  have hf2_get : ∀ {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → ∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), R xs[i] ys[i] := by
    intro _ _ _ _ _ hf; induction hf with
    | nil => intro _ h₁; cases h₁
    | cons hh _ ih => intro i h₁ h₂; cases i with | zero => exact hh | succ k => exact ih k (by simp at h₁; omega) (by simp at h₂; omega)
  have hbb_ne : ∀ (Ω : State) (vs : List (LLBC.Var × Ty)) x, x ∉ vs.map Prod.fst → (Ω.bindBotVars vs) (.var x) = Ω (.var x) := by
    intro Ω vs x; induction vs generalizing Ω with
    | nil => intro _; rfl
    | cons vt tl ih =>
      intro hx; simp only [List.map_cons, List.mem_cons, not_or] at hx
      exact (ih _ hx.2).trans (State.set_ne _ _ fun e => by injection e with e'; exact hx.1 e')
  have hevs_sub : List.Forall₂ (fun v₀ hv => EvalVal S₂_fr.Ω S₂_fr.ρ (v₀.applySubst sub) (some hv)) paramVals₀ hvs := by
    have hmk : ∀ (xs : List Val) (ys : List HLLC.Val), xs.length = ys.length →
        (∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), EvalVal S₂_fr.Ω S₂_fr.ρ (xs[i].applySubst sub) (some ys[i])) →
        List.Forall₂ (fun v₀ hv => EvalVal S₂_fr.Ω S₂_fr.ρ (v₀.applySubst sub) (some hv)) xs ys := by
      intro xs ys hl hg; induction xs generalizing ys with
      | nil => cases ys <;> simp at hl ⊢
      | cons a as ih =>
        cases ys with | nil => simp at hl | cons b bs =>
        exact .cons (hg 0 (by simp) (by simp)) (ih bs (Nat.succ.inj hl) fun i h₁ h₂ => hg (i + 1) (by simp; omega) (by simp; omega))
    refine hmk paramVals₀ hvs hlen_pv fun i hi₁ hi₂ => ?_
    have hxi : i < (fd'.params.map Prod.fst).length := hlen_xp.symm ▸ hi₁
    let x_i := (fd'.params.map Prod.fst)[i]
    have hmem_x : x_i ∈ fd'.params.map Prod.fst := List.getElem_mem hxi
    have hmem_z : (x_i, paramVals₀[i]) ∈ (fd'.params.map Prod.fst).zip paramVals₀ := by
      have hz : i < ((fd'.params.map Prod.fst).zip paramVals₀).length := by simp [hlen_xp, hi₁]
      simpa [x_i, List.getElem_zip] using List.getElem_mem hz
    have hg₀ : (fd'.initSymState paramVals₀ A_in₀) (.var x_i) = some paramVals₀[i] := by
      have hbv_ne : ∀ (Ω : State) (bs : List (LLBC.Var × Val)) x, x ∉ bs.map Prod.fst → (Ω.bindVars bs) (.var x) = Ω (.var x) := by
        intro Ω bs x; induction bs generalizing Ω with
        | nil => intro _; rfl
        | cons xv tl ih =>
          intro hx; simp only [List.map_cons, List.mem_cons, not_or] at hx
          exact (ih _ hx.2).trans (State.set_ne _ _ fun e => by injection e with e'; exact hx.1 e')
      have hbv_nd : ∀ (Ω : State) (bs : List (LLBC.Var × Val)) {x v}, (bs.map Prod.fst).Nodup → (x, v) ∈ bs → (Ω.bindVars bs) (.var x) = some v := by
        intro Ω bs x v; induction bs generalizing Ω with
        | nil => intro _ h; cases h
        | cons xv tl ih =>
          intro hnd hm; simp only [List.map_cons, List.nodup_cons] at hnd
          exact (List.mem_cons.mp hm).elim (fun e => by subst e; exact (hbv_ne _ tl _ hnd.1).trans (State.set_self _ _ _)) (ih _ hnd.2)
      dsimp only [FunDecl.initSymState]
      rw [State.pushAbsList_apply, State.set_ne _ _ (fun e => by injection e with e'; exact (List.nodup_cons.mp hnodupV).1 (List.mem_append_left _ (e' ▸ hmem_x))),
        hbb_ne _ _ x_i (fun hx => (List.nodup_append.mp hnod_r).2.2 _ hmem_x _ hx rfl)]
      exact hbv_nd _ _ (by rw [List.map_fst_zip (Nat.le_of_eq hlen_xp)]; exact (List.nodup_append.mp hnod_r).1) hmem_z
    have hg_fr : S₂_fr.Ω (.var x_i) = some (paramVals₀[i].applySubst sub) := by
      rw [hΩ₂_fr]
      have hsub_app := (fd'.initSymState paramVals₀ A_in₀).applySubst_apply hinj (.var x_i)
      rw [IdSubst.applyIdent, hvar, id_eq, hg₀] at hsub_app
      exact State.union_apply_of_right_some hsub_app
    have hnd₀ : (paramVals₀[i].applySubst sub).hasNoDeadLeaves = Bool.true := by
      rw [Val.hasNoDeadLeaves_applySubst]; exact projOutputList_hasNoDeadLeaves hparams₀ _ (List.getElem_mem hi₁)
    have hnb₀ : (paramVals₀[i].applySubst sub).isBot = Bool.false := by
      cases hpv : paramVals₀[i] <;> simp_all [Val.applySubst, Val.hasNoDeadLeaves, Val.isBot]
    obtain ⟨hv', hlk', hevp⟩ := hS₂_fr.val_coherent (.var x_i) _ hg_fr hnb₀
    cases hlk'.symm.trans (hf2_get hparams_lk i hxi hi₂)
    exact evalVal_of_evalValWithPrev_noDead hnd₀ hevp
  refine ⟨by simpa [FunDecl.initSymState] using hf2_map _ hbe,
    by simpa [FunDecl.initSymState] using hf2_map _ (hevs_exp (fun ρ₀ w_l hw ℓ w hf => (hshr ρ₀ w_l hw ℓ w hf).2) hevs_sub),
    fun σ hnf => ?_⟩
  have hbb : ∀ (Ω : State) (vs : List (LLBC.Var × Ty)) {id w}, (Ω.bindBotVars vs) id = some w → Ω id = some w ∨ ∃ τ, w = .bot τ := by
    intro Ω vs id w; induction vs generalizing Ω with
    | nil => exact .inl
    | cons vt tl ih => intro hg; rcases ih _ hg with h | h; (by_cases he : id = .var vt.1; (subst he; rw [State.set_self] at h; cases h; exact .inr ⟨_, rfl⟩); (rw [State.set_ne _ _ he] at h; exact .inl h)); exact .inr h
  have hbv : ∀ (Ω : State) (bs : List (LLBC.Var × Val)) {id w}, (Ω.bindVars bs) id = some w → Ω id = some w ∨ w ∈ bs.map Prod.snd := by
    intro Ω bs id w; induction bs generalizing Ω with
    | nil => exact .inl
    | cons xv tl ih => intro hg; rcases ih _ hg with h | h; (by_cases he : id = .var xv.1; (subst he; rw [State.set_self] at h; cases h; exact .inr List.mem_cons_self); (rw [State.set_ne _ _ he] at h; exact .inl h)); exact .inr (.tail _ h)
  have hex : (∃ v₀ ∈ paramVals₀, (v₀.applySubst sub).containsSym (sub.sym σ) = Bool.true) ∨
      ∃ ρ₀ w', w' ∈ (A_out_params₀ ρ₀).map (Val.applySubst sub) ∧ w'.containsSym (sub.sym σ) = Bool.true := by
    apply Classical.byContradiction; intro hnot; apply hnf; rintro (⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩)
    · dsimp only [FunDecl.initSymState] at hg; rw [State.pushAbsList_apply] at hg
      by_cases hr : id = .var fd'.retVar
      · subst hr; rw [State.set_self] at hg; cases hg; simp [Val.containsSym] at hc
      · rw [State.set_ne _ _ hr] at hg
        rcases hbb _ _ hg with hb | ⟨_, rfl⟩
        · rcases hbv _ _ hb with hE | hw
          · cases hE
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
            exact hnot (.inl ⟨p.2, (List.of_mem_zip hp).2, Val.containsSym_applySubst hinj.sym p.2 σ ▸ hc⟩)
        · simp [Val.containsSym] at hc
    · dsimp only [FunDecl.initSymState] at hA; simp only [State.pushAbsList, State.set, State.abs_bindBotVars, State.abs_bindVars, State.empty, List.nil_append, hA_in₀, List.mem_map] at hA
      obtain ⟨⟨_, ρ₀⟩, _, rfl⟩ := hA; obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp hc
      rcases List.mem_append.mp hu with he | ho
      · exact Bool.noConfusion ((Val.containsSym_eq_false_of_isSymFree (initExternList_noSym hext₀ ρ₀ u he) σ).symm.trans hcu)
      · exact hnot (.inr ⟨ρ₀, u.applySubst sub, List.mem_map_of_mem ho, Val.containsSym_applySubst hinj.sym u σ ▸ hcu⟩)
  obtain ⟨v₀, hv₀, hs⟩ := hsym_all (sub.sym σ) hex
  exact ⟨_, List.mem_map_of_mem hv₀, by simpa [FunDecl.initSymState] using hs⟩

private theorem callSymbolic_entry_callee_equiv {prog : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog)
    (hprog_fo : ∀ fd_h ∈ prog,
      (∀ p ∈ fd_h.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd_h.retTy = Bool.true)
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl} {k_sh : Nat} {sub : IdSubst}
    {absIds₀ : List AbsId} {A_ext₀ : RegionVar → List Val} {paramVals₀ : List Val}
    {Ω_init Ω_f : State} {e_body : HLLC.Expr} {S₂_fr : EnvState} {hvs : List HLLC.Val}
    (hfd_wt : HLLC.FunWellTyped prog fd_hllc)
    (hfo_ret : hllcTyFirstOrder fd_hllc.retTy = Bool.true)
    (hinit : InitSym (fd.shiftVars k_sh) absIds₀ A_ext₀ paramVals₀ Ω_init)
    (hregs : ∀ p ∈ (fd.shiftVars k_sh).params, ∀ ρ ∈ p.2.allRegions, ρ ∈ (fd.shiftVars k_sh).regions)
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hvar : sub.var = id)
    (hparams_fd : fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (hret_fd : fd_hllc.retTy = eraseReturnTy (fd.shiftVars k_sh))
    (hbody_sh : (fd_hllc.shiftVars k_sh).body = initSymWrapHLLC (fd.shiftVars k_sh) absIds₀ paramVals₀ Ω_init.abs e_body)
    (hparams_sh : (fd_hllc.shiftVars k_sh).params = (fd.shiftVars k_sh).params.map (fun (x, τ) => (progVar x, eraseTySharp τ)))
    (he_wt : ContWellTyped prog Ω_init e_body (eraseReturnTy (fd.shiftVars k_sh)))
    (he_synth : SynthCont e_body)
    (hΩ₂_fr : S₂_fr.Ω = Ω_f.union (Ω_init.applySubst sub)) (hsem₂_fr : S₂_fr.TypedSemWF prog)
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs (fd_hllc.params.map Prod.snd))
    (hparams_lk : List.Forall₂ (fun x hv => S₂_fr.ρ.lookup? (progVar x) = some hv) ((fd.shiftVars k_sh).params.map Prod.fst) hvs)
    (hid_in : ∀ A ∈ (Ω_init.applySubst sub).abs, ∃ f, S₂_fr.ρ.lookup? (backVar A.absId) = some f ∧ IsIdentityClosureFor A f) :
    TypedEvalEquiv prog (eraseReturnTy (fd.shiftVars k_sh))
      (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip hvs))
      ((e_body.applySubst sub).substMany S₂_fr.ρ) := by
  let fd' := fd.shiftVars k_sh
  have hvs_wt' : List.Forall₂ (HLLC.ValHasType prog) hvs ((fd'.params.map Prod.snd).map eraseTySharp) := by
    rw [FunDecl.shiftVars_params_snd]; simpa [hparams_fd, List.map_map, Function.comp_def] using hvs_wt
  obtain ⟨hbe, hevs_ws, hsym_ws⟩ := initSym_shr_and_eval_hllc hinit hregs hcall.inj hvar hΩ₂_fr hsem₂_fr.wf hvs_wt' hparams_lk
  have hbe_raw : List.Forall₂ (fun v₀ hv => ValBindExact ((v₀.expandShrLoans Ω_init.abs).applySubst sub) hv) paramVals₀ hvs := by
    have haux : ∀ {f : Val → Val} {xs : List Val} {ys : List HLLC.Val}, List.Forall₂ ValBindExact (xs.map f) ys →
        List.Forall₂ (fun v₀ hv => ValBindExact (f v₀) hv) xs ys := by
      intro _ xs ys hf; induction xs generalizing ys with | nil => cases hf; exact .nil | cons _ _ ih => cases hf with | cons a b => exact .cons a (ih b)
    exact haux hbe
  have hlen_p : fd'.params.length = hvs.length := (List.length_map Prod.fst).symm.trans hparams_lk.length_eq
  have ⟨hlenAbs₀, hA_in₀_ids, hnod_r⟩ : absIds₀.length = fd'.regions.length ∧ Ω_init.abs.map RegionAbs.absId = absIds₀ ∧
      (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst).Nodup := by
    cases hinit with | mk hl _ _ _ _ hAi hv _ =>
      refine ⟨hl, ?_, (List.nodup_cons.mp hv).2⟩
      simp only [FunDecl.initSymState, State.pushAbsList, State.set, State.abs_bindBotVars, State.abs_bindVars, State.empty, List.nil_append, hAi, List.map_map]
      exact (List.map_congr_left (g := Prod.fst) fun ⟨_, _⟩ _ => rfl).trans (List.map_fst_zip (Nat.le_of_eq hl))
  have hstep₀ := hret_fd ▸ stepEval_shiftVars_initSymWrapHLLC_typedEvalEquiv hprog hfd_wt hfo_ret hcall.inj hvar hparams_fd hbody_sh hparams_sh hvs_wt
  rw [initSymWrapHLLC_applySubst_eq hvar fd' absIds₀ Ω_init.abs e_body hbe_raw] at hstep₀
  have hstep₁ := hstep₀.trans_stepEquiv (stepEquiv_substMany_initSymWrapHLLC prog fd' (absIds₀.map sub.absId) _ [] hvs (e_body.applySubst sub)
    hlen_p (List.nodup_append.mp hnod_r).1 (hbe.imp fun hb => by rw [hb.expandShrLoans_eq_self []]; exact hb.toValLiveAgree))
  have hsub_eq : (e_body.applySubst sub).substMany (initSymHLLCEnv fd' (absIds₀.map sub.absId) (paramVals₀.map fun v => (v.expandShrLoans Ω_init.abs).applySubst sub) [] hvs) =
      (e_body.applySubst sub).substMany (bindInitAbsEnv (absIds₀.map sub.absId) S₂_fr.ρ) := by
    refine Expr.substMany_congr_lookup fun y hy => ?_
    have hwt_init : ∃ Γ, EnvWellTyped Ω_init Γ :=
      ⟨_, EnvWellTyped.pullback_frame_applySubst hcall.inj (hΩ₂_fr ▸ hsem₂_fr.wf.wf_Ω.canonicalEnvWellTyped)⟩
    have hmem_acc := he_wt.applySubst_hasVar_mem_loopAccVars hwt_init sub hy
    simp only [State.loopAccVars, List.map_append, List.mem_append, List.mem_map, List.mem_filterMap] at hmem_acc
    rcases hmem_acc with (⟨_, ⟨⟨id, val⟩, hpair, hif⟩, rfl⟩ | ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩) | ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    · cases hb : val.isBot <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hif; subst hif
      have hg := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω_init.env) (k := id) (v := val)).mp hpair
      change Ω_init id = some val at hg
      have hx_mem : ∃ x ∈ fd'.params.map Prod.fst, id = .var x := by
        cases hinit with | mk _ _ _ _ _ _ _ _ =>
        dsimp only [FunDecl.initSymState] at hg; rw [State.pushAbsList_apply] at hg
        by_cases hr : id = .var fd'.retVar; · subst hr; rw [State.set_self] at hg; cases hg; cases hb
        · rw [State.set_ne _ _ hr] at hg
          have hbb : ∀ (Ω : State) (vs : List (LLBC.Var × Ty)), (Ω.bindBotVars vs) id = some val → Ω id = some val := by
            intro Ω vs; induction vs generalizing Ω with | nil => exact fun h => h | cons vt tl ih => intro h; have h' := ih _ h; by_cases he : id = .var vt.1; (subst he; rw [State.set_self] at h'; cases h'; cases hb); rwa [State.set_ne _ _ he] at h'
          have hbv : ∀ (Ω : State) (bs : List (LLBC.Var × Val)), (Ω.bindVars bs) id = some val → Ω id = some val ∨ ∃ x ∈ bs.map Prod.fst, id = .var x := by
            intro Ω bs; induction bs generalizing Ω with | nil => exact .inl | cons xv tl ih => intro h; rcases ih _ h with h' | ⟨x, hx, he⟩; (by_cases he : id = .var xv.1; exact .inr ⟨xv.1, List.mem_cons_self, he⟩; rw [State.set_ne _ _ he] at h'; exact .inl h'); exact .inr ⟨x, .tail _ hx, he⟩
          rcases hbv _ _ (hbb _ _ hg) with hE | ⟨x, hx, he⟩; (cases hE)
          obtain ⟨⟨_, _⟩, hp, rfl⟩ := List.mem_map.mp hx; exact ⟨_, (List.of_mem_zip hp).1, he⟩
      obtain ⟨x, hx, rfl⟩ := hx_mem
      rw [IdSubst.applyHLLCVar_identToHLLC, IdSubst.applyIdent, hvar, id_eq]; dsimp only [identToHLLC]
      have hf_init := lookup?_initSymHLLCEnv_progVar_forall₂ fd' (absIds₀.map sub.absId) (paramVals₀.map fun v => (v.expandShrLoans Ω_init.abs).applySubst sub) [] hvs (List.nodup_append.mp hnod_r).1 hlen_p
      have h_eq : ∀ {xs : List LLBC.Var} {ys : List HLLC.Val} {ρ₁ ρ₂ : HLLCEnv},
          List.Forall₂ (fun z w => ρ₁.lookup? (progVar z) = some w) xs ys →
          List.Forall₂ (fun z w => ρ₂.lookup? (progVar z) = some w) xs ys → x ∈ xs → ρ₁.lookup? (progVar x) = ρ₂.lookup? (progVar x) := by
        intro _ _ _ _ f₁ f₂ hm; induction f₁ with | nil => cases hm | cons a₁ _ ih => cases f₂ with | cons a₂ t₂ => rcases List.mem_cons.mp hm with rfl | htl; exact a₁.trans a₂.symm; exact ih t₂ htl
      exact (h_eq hf_init hparams_lk hx).trans (lookup?_bindInitAbsEnv_of_ne_backVar _ _ (progVar_ne_backVar x)).symm
    · rw [IdSubst.applyHLLCVar_symVar]
      have hnf : ¬ Ω_init.FreshSym σ := fun hf => hf (State.containsSym_iff_mem_allSyms.mpr hσ)
      unfold initSymHLLCEnv
      rw [lookup?_bindInitAbsEnv_of_ne_backVar _ _ (symVar_ne_backVar _), lookup?_bindInitAbsEnv_of_ne_backVar _ _ (symVar_ne_backVar _)]
      exact (bindParamSymsEnv_lookup?_sym_of_evalVal hbe hevs_ws _ (sub.sym σ)).1 (hsym_ws σ hnf)
    · rw [IdSubst.applyHLLCVar_backVar]
      have hmem_a : sub.absId A.absId ∈ absIds₀.map sub.absId := List.mem_map_of_mem (hA_in₀_ids ▸ List.mem_map_of_mem hA)
      exact (lookup?_initSymHLLCEnv_backVar _ _ _ _ hmem_a).trans (lookup?_bindInitAbsEnv_mem _ hmem_a).symm
  rw [hsub_eq] at hstep₁
  refine hstep₁.trans (typedEvalEquiv_of_synthCont hprog hprog_fo (S₀ := S₂_fr)
    (S₁ := { Ω := S₂_fr.Ω, ρ := bindInitAbsEnv (absIds₀.map sub.absId) S₂_fr.ρ })
    hsem₂_fr.toSemWF rfl (he_synth.applySubst hcall.inj) (hΩ₂_fr.symm ▸ he_wt.frame_applySubst hcall.inj Ω_f)
    (fun id w hg hb => let ⟨hv, hlk, hty⟩ := hsem₂_fr.env_wt id w hg hb
      ⟨hv, hlk, (lookup?_bindInitAbsEnv_of_ne_backVar _ _ (identToHLLC_ne_backVar id)).trans hlk, valHasType_weaken_noFn_cs hty (eraseTySharp_hasNoFn w.ty)⟩)
    (fun σ τ_s hc => let ⟨hv, hlk, _⟩ := hsem₂_fr.sym_wt σ τ_s hc
      ⟨hv, hlk, (lookup?_bindInitAbsEnv_of_ne_backVar _ _ (symVar_ne_backVar σ)).trans hlk⟩)
    (fun A' hA' => ?_)).symm
  have hA'_u : A' ∈ Ω_f.abs ++ (Ω_init.applySubst sub).abs := by simpa [hΩ₂_fr, State.union] using hA'
  rcases List.mem_append.mp hA'_u with hB | hA_sub
  · obtain ⟨f₀, hlk₀, hf₀⟩ := hsem₂_fr.abs_wt A' hA'
    have hnot : A'.absId ∉ absIds₀.map sub.absId := fun hm => by
      obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp (hA_in₀_ids.symm ▸ ha)
      exact hcall.freshAbsId A₀.absId ⟨A', hB, heq.symm⟩
    exact ⟨f₀, f₀, hlk₀, (lookup?_bindInitAbsEnv_of_not_mem _ hnot).trans hlk₀, typedProgValRel_refl_of_closureSemWF hf₀⟩
  · obtain ⟨f₀, hlk₀, hi₀⟩ := hid_in A' hA_sub
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA_sub; rw [RegionAbs.applySubst_absId] at hlk₀ ⊢
    have hmem_a : sub.absId A₀.absId ∈ absIds₀.map sub.absId := List.mem_map_of_mem (hA_in₀_ids ▸ List.mem_map_of_mem hA₀)
    exact ⟨f₀, _, hlk₀, lookup?_bindInitAbsEnv_mem _ hmem_a, typedProgValRel_idClosure_right hi₀⟩

private theorem callSymbolic_entry_phase1_hllc {prog_hllc : HLLC.Prog}
    {S_l S_a : EnvState} {Ω_c Ω_n : State} {args : List Operand} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel₀ : StateRelEnv S_l S_a)
    (hsem_a : S_a.TypedSemWF prog_hllc) (hsym_c : SymProjConsistent Ω_c S_a.Ω)
    (hargs : EvalArgs .llbcSharp S_a.Ω args argVals Ω_n)
    (hSn_env : ∀ {S_n_a : EnvState}, S_n_a.Ω = Ω_n →
      (∀ id, S_n_a.ρ.lookup? (identToHLLC id) = S_a.ρ.lookup? (identToHLLC id)) → S_n_a.EnvWT)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupVars : ((fd.shiftVars S_l.Ω.freshVarShift).retVar ::
      ((fd.shiftVars S_l.Ω.freshVarShift).params.map Prod.fst ++
       (fd.shiftVars S_l.Ω.freshVarShift).locals.map Prod.fst)).Nodup) :
    let fd' := fd.shiftVars S_l.Ω.freshVarShift
    ∃ S₁_l S₂_l S_n_m S_n_a vs_m hvs ρ_pre,
      S_n_a.Ω = Ω_n ∧ S_n_a.TypedSemWF prog_hllc ∧ EvalArgsEnv .llbcSharp S_a args argVals S_n_a ∧
      EnvStateCoarsen S_n_m S_n_a ∧ SymProjConsistent Ω_c S_n_a.Ω ∧
      PassArgsEnv .llbcPlus S_l fd'.params args S₁_l ∧
      InitVarsEnv S₁_l ((fd'.retVar, fd'.retTy) :: fd'.locals) S₂_l ∧ S₂_l.isConcrete ∧ S₂_l.WF ∧
      List.Forall₂ ValCoarsen vs_m argVals ∧ (∀ w ∈ vs_m, w.isSymFree = Bool.true) ∧
      HLLC.StepEvalArgs prog_hllc 1 (args.map fun op => (translateOperand Ω_c op).substMany S_a.ρ) (.inr hvs) ∧
      List.Forall₂ (HLLC.ValHasType prog_hllc) hvs ((fd'.params.map Prod.snd).map eraseTySharp) ∧
      StateRelEnv S₂_l { Ω := ((S_n_m.Ω.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy), ρ := ρ_pre } ∧
      (∀ b, ρ_pre.lookup? (backVar b) = S_n_m.ρ.lookup? (backVar b)) ∧
      List.Forall₂ (fun x hv => ρ_pre.lookup? (progVar x) = some hv) (fd'.params.map Prod.fst) hvs ∧
      (∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst),
        S_n_m.Ω (.var x) = none ∧ Ω_n (.var x) = none) := by
  intro fd'
  obtain ⟨S₀_m, hrel₀_m, hc₀⟩ := hrel₀.factor_envStateCoarsen (EnvStateCoarsen.refl_of_isConcrete hS_l hS_wf)
  obtain ⟨S_n_m, S_n_a, vs_m, hvs, hΩ_na, hargs_env, hargs_m, _, hb_nm, hvcs, hc_n, hsym_cn, hs_args, hevs_m⟩ :=
    evalArgs_coarsen_hllc hc₀ hsym_c (fun _ => rfl) (fun _ _ => rfl) hargs
  have hsem_na : S_n_a.TypedSemWF prog_hllc :=
    ⟨hargs_env.preserves_semWF hsem_a.toSemWF, hSn_env hΩ_na hargs_env.lookup?_ident⟩
  have hfresh₀ : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), S₀_m.Ω (.var x) = none :=
    fun x hx => (hrel₀_m.var_eq_none_iff x).mp (FunDecl.shiftVars_var_fresh fd x hx)
  have hfresh_m : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), S_n_m.Ω (.var x) = none :=
    fun x hx => (hargs_m.var_none_iff x).mpr (hfresh₀ x hx)
  have hfresh_n : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_n (.var x) = none :=
    fun x hx => hΩ_na ▸ (hc_n.coarsen.none_iff (.var x)).mp (hfresh_m x hx)
  have hinst' : InstSig S_n_a.Ω fd'.regions (fd'.params.map Prod.snd) argVals fd'.retTy As v_out := by
    rw [hΩ_na, FunDecl.shiftVars_regions, FunDecl.shiftVars_params_snd, FunDecl.shiftVars_retTy]; exact hinst
  obtain ⟨_, _, _, _, _, _, _, hwt_m, _, _, _, _⟩ := instSig_pullback_coarsen hinst' hvcs hc_n.coarsen
  have hsf_m : ∀ w ∈ vs_m, w.isSymFree = Bool.true := fun w hw => List.forall₂_valCoarsen_isSymFree hvcs w hw
  have hsf_shr : ∀ ℓ z, S_n_m.Ω.findSharedLoanVal? ℓ = some z → z.isSymFree = Bool.true := fun ℓ z hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff (hc_n.wf_m.uniqueLoanShr ℓ)).mp hf with ⟨_, w, hg, hfind⟩ | ⟨A, hA, w, hw, hfind⟩
    · obtain ⟨_, _, hwc⟩ := hc_n.coarsen.get_of_left hg; exact isSymFree_of_findSharedLoan? hwc.isSymFree_left hfind
    · have hm_in : ∀ {α β} {R : α → β → Prop} {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ a ∈ xs, ∃ b, R a b := by
        intro _ _ _ _ _ hr; induction hr with | nil => nofun | cons h _ ih => intro a ha; exact (List.mem_cons.mp ha).elim (fun e => ⟨_, e ▸ h⟩) (ih a)
      obtain ⟨_, hAc⟩ := hm_in hc_n.coarsen.abs_rel A hA; obtain ⟨_, hwc⟩ := hm_in hAc.vals_rel w hw
      exact isSymFree_of_findSharedLoan? hwc.isSymFree_left hfind
  have hwt_props : ∀ w ∈ vs_m, ∀ ℓ, w.containsLoanShr ℓ = Bool.false := by
    have haux : ∀ {ws τs}, List.Forall₂ (WellTypedArg S_n_m.Ω fd'.regions) ws τs → ∀ w ∈ ws, ∀ ℓ, w.containsLoanShr ℓ = Bool.false := by
      intro _ _ hf; induction hf with | nil => nofun | cons hh _ ih => intro w hw; exact (List.mem_cons.mp hw).elim (fun e => e ▸ hh.props_hllc.1) (ih w)
    exact haux hwt_m
  have hvs_wt : List.Forall₂ (HLLC.ValHasType prog_hllc) hvs ((fd'.params.map Prod.snd).map eraseTySharp) := by
    have haux : ∀ {ws ys τs}, List.Forall₂ (WellTypedArg S_n_m.Ω fd'.regions) ws τs → (∀ w ∈ ws, w.isSymFree = Bool.true) →
        List.Forall₂ (fun v hv => EvalVal S_n_m.Ω S_n_m.ρ v (some hv)) ws ys → List.Forall₂ (HLLC.ValHasType prog_hllc) ys (τs.map eraseTySharp) := by
      intro _ ys _ hf hs he; induction hf generalizing ys with
      | nil => cases he; exact .nil
      | @cons _ τ _ _ hh _ ih =>
        cases he with | cons heh het =>
        exact .cons (valHasType_weaken_noFn_cs (hh.props_hllc.2 (hs _ List.mem_cons_self) hsf_shr hc_n.wf_m.wf_Ω.allUniqueAbs hc_n.wf_m.uniqueLoanShr heh) (eraseTySharp_hasNoFn τ))
          (ih (fun w hw => hs w (.tail _ hw)) het)
    exact haux hwt_m hsf_m hevs_m
  have hnod_r := (List.nodup_cons.mp hnodupVars).2
  obtain ⟨ρ_out, hpass_m, _, hb_out, hparams_lk⟩ := passArgsEnv_of_evalArgs_hllc hc₀.wf_m hargs_m hsf_m hwt_props hsf_shr hevs_m
    (WellTypedArg.forall₂_sizeof_eq hwt_m) (fun x hx => hfresh₀ x (.tail _ (List.mem_append_left _ hx))) (List.nodup_append.mp hnod_r).1
  obtain ⟨S₁_l, hpass_l, hrel₁⟩ := PassArgsEnv.preserves_rel hS_wf hrel₀_m hpass_m
  let S_bp : EnvState := { Ω := S_n_m.Ω.bindVars ((fd'.params.map Prod.fst).zip vs_m), ρ := ρ_out }
  have hnot_ret : fd'.retVar ∉ fd'.params.map Prod.fst ∧ fd'.retVar ∉ fd'.locals.map Prod.fst :=
    ⟨fun hm => (List.nodup_cons.mp hnodupVars).1 (List.mem_append_left _ hm), fun hm => (List.nodup_cons.mp hnodupVars).1 (List.mem_append_right _ hm)⟩
  have hfresh_init : ∀ x ∈ (((fd'.retVar, fd'.retTy) :: fd'.locals).map Prod.fst), S_bp.Ω (.var x) = none := by
    intro x hx; simp only [List.map_cons, List.mem_cons] at hx; rcases hx with rfl | hxl
    · exact State.bindVars_var_none_of_not_mem (fun hm => by obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.mp hm; exact hnot_ret.1 (List.of_mem_zip hz).1) (hfresh_m _ List.mem_cons_self)
    · exact State.bindVars_var_none_of_not_mem (fun hm => by obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.mp hm; exact (List.nodup_append.mp hnod_r).2.2 _ (List.of_mem_zip hz).1 _ hxl rfl)
        (hfresh_m x (.tail _ (List.mem_append_right _ hxl)))
  have hinit_r := InitVarsEnv.of_bindBotVars (S := S_bp) hfresh_init (List.nodup_cons.mpr ⟨hnot_ret.2, (List.nodup_append.mp hnod_r).2.1⟩)
  obtain ⟨S₂_l, hinit_l, hS₂_wf, hrel₂⟩ := InitVarsEnv.preserves_rel (hpass_l.preserves_wf hS_wf) hrel₁ hinit_r
  simp only [S_bp, EnvState.stepTo, State.bindBotVars] at hrel₂
  rw [State.bindBotVars_set_var_comm hnot_ret.2 (.bot fd'.retTy)] at hrel₂
  exact ⟨S₁_l, S₂_l, S_n_m, S_n_a, vs_m, hvs, ρ_out, hΩ_na, hsem_na, hargs_env, hc_n, hsym_cn, hpass_l, hinit_l,
    hinit_l.isConcrete (hpass_l.to_llbc_of_isConcrete hS_l).1, hS₂_wf, hvcs, hsf_m, hs_args, hvs_wt, hrel₂,
    fun b => (hb_out b).trans (hb_nm b).symm, hparams_lk, fun x hx => ⟨hfresh_m x hx, hfresh_n x hx⟩⟩

private theorem foldr_abs_maxAbsId_le_cs {Ω : State} {A : RegionAbs} (hA : A ∈ Ω.abs) :
    (A.absId : Nat) ≤ Ω.maxAbsId := by
  have haux : ∀ (bs : List RegionAbs), A ∈ bs → (A.absId : Nat) ≤ bs.foldr (fun B acc => max B.absId acc) 0 := by
    intro bs hm; induction bs with
    | nil => cases hm
    | cons B tl ih => exact (List.mem_cons.mp hm).elim (fun e => e ▸ Nat.le_max_left _ _) (fun h => Nat.le_trans (ih h) (Nat.le_max_right _ _))
  exact haux Ω.abs hA

private theorem baseState_env_props {Ω_m : State} {fd' : FunDecl} {pvs : List Val}
    (hnd : ∀ v ∈ pvs, v.hasNoDeadLeaves = Bool.true)
    (hvars : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), Ω_m (.var x) = none) :
    let Ω_b := ((Ω_m.bindVars ((fd'.params.map Prod.fst).zip pvs)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
    (∀ id w_m, Ω_m id = some w_m → Ω_b id = some w_m) ∧
    (∀ id w, Ω_b id = some w → w.isBot = Bool.false → Ω_m id = some w ∨ w.hasNoDeadLeaves = Bool.true) := by
  intro Ω_b
  have hbb_eq : ∀ (Ω : State) (vs : List (Var × Ty)) {id}, (∀ x ∈ vs.map Prod.fst, id ≠ .var x) → (Ω.bindBotVars vs) id = Ω id := by
    intro Ω vs id; induction vs generalizing Ω with | nil => intro _; rfl | cons vt tl ih => intro hn; exact (ih _ fun x hx => hn x (.tail _ hx)).trans (State.set_ne _ _ (hn vt.1 List.mem_cons_self))
  have hbv_eq : ∀ (Ω : State) (bs : List (Var × Val)) {id}, (∀ x ∈ bs.map Prod.fst, id ≠ .var x) → (Ω.bindVars bs) id = Ω id := by
    intro Ω bs id; induction bs generalizing Ω with | nil => intro _; rfl | cons xv tl ih => intro hn; exact (ih _ fun x hx => hn x (.tail _ hx)).trans (State.set_ne _ _ (hn xv.1 List.mem_cons_self))
  have hbb_inv : ∀ (Ω : State) (vs : List (Var × Ty)) {id w}, (Ω.bindBotVars vs) id = some w → w.isBot = Bool.false → Ω id = some w := by
    intro Ω vs id w; induction vs generalizing Ω with | nil => exact fun h _ => h | cons vt tl ih => intro h hb; have h' := ih _ h hb; by_cases he : id = .var vt.1; (subst he; rw [State.set_self] at h'; cases h'; cases hb); rwa [State.set_ne _ _ he] at h'
  have hbv_inv : ∀ (Ω : State) (bs : List (Var × Val)) {id w}, (Ω.bindVars bs) id = some w → Ω id = some w ∨ w ∈ bs.map Prod.snd := by
    intro Ω bs id w; induction bs generalizing Ω with | nil => exact .inl | cons xv tl ih => intro h; rcases ih _ h with h' | hm; (by_cases he : id = .var xv.1; (subst he; rw [State.set_self] at h'; cases h'; exact .inr List.mem_cons_self); (rw [State.set_ne _ _ he] at h'; exact .inl h')); exact .inr (.tail _ hm)
  refine ⟨fun id w_m hg => ?_, fun id w hg hb => ?_⟩
  · have hne : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), id ≠ .var x :=
      fun x hx he => by subst he; cases (hvars x hx).symm.trans hg
    dsimp only [Ω_b]
    rw [State.set_ne _ _ (hne _ List.mem_cons_self), hbb_eq _ _ (fun x hx => hne x (.tail _ (List.mem_append_right _ hx))),
      hbv_eq _ _ (fun x hx => by obtain ⟨⟨_, _⟩, hz, rfl⟩ := List.mem_map.mp hx; exact hne _ (.tail _ (List.mem_append_left _ (List.of_mem_zip hz).1)))]
    exact hg
  · dsimp only [Ω_b] at hg
    by_cases hr : id = .var fd'.retVar; · subst hr; rw [State.set_self] at hg; cases hg; cases hb
    · rw [State.set_ne _ _ hr] at hg
      rcases hbv_inv _ _ (hbb_inv _ _ hg hb) with hm | hw
      · exact .inl hm
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw; exact .inr (hnd _ (List.of_mem_zip hp).2)

private theorem semWF_of_isConcrete_cs {prog_hllc : HLLC.Prog} {S : EnvState}
    (hc : S.isConcrete) (hwf : S.WF) : S.SemWF prog_hllc := by
  refine ⟨hwf, fun σ τ h => ?_, fun A hA => by rw [hc.1] at hA; nomatch hA⟩
  rcases h with ⟨id, w, hg, hs⟩ | ⟨A, hA, _, _, _⟩
  · have hno : ∀ {u : Val}, u.isConcrete = Bool.true → u.containsSymWithTy σ τ = Bool.true → False := by
      intro u; induction u <;> simp_all [Val.isConcrete, Val.containsSymWithTy]
    exact False.elim (hno (hc.2 id w hg) hs)
  · rw [hc.1] at hA; nomatch hA

private theorem projOutputList_applySubst_hasNoDeadLeaves_cs {Ω : State} {τs : List Ty}
    {vs : List Val} {A : RegionVar → List Val} (sub : IdSubst)
    (hp : ProjOutputList Ω τs vs A) :
    ∀ v ∈ vs.map (Val.applySubst sub), v.hasNoDeadLeaves = Bool.true := by
  have h1 : ∀ {Ω' : State} {τ : Ty} {w : Val} {A' : RegionVar → List Val}, ProjOutput Ω' τ w A' → (w.applySubst sub).hasNoDeadLeaves = Bool.true := by
    intro _ _ _ _ h; induction h with
    | symbolic _ _ | shared _ _ _ | «mut» _ _ _ => rfl
    | pair _ _ _ iha ihb => simp [Val.applySubst, Val.hasNoDeadLeaves, iha, ihb]
  induction hp with
  | nil => nofun
  | cons hd _ _ ih => intro v hv; simp only [List.map_cons, List.mem_cons] at hv; exact hv.elim (fun e => e ▸ h1 hd) (ih v)

private theorem callSymbolic_entry_phase2_hllc {prog_hllc : HLLC.Prog}
    {fd' : FunDecl} {absIds₀ sigAbsIds : List AbsId} {A_ext₀ : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {Ω_init : State} {S₂_l S_n_m S_n_a : EnvState}
    {hvs : List HLLC.Val} {ρ_pre : HLLCEnv} (v_out : Val)
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (hS₂_l : S₂_l.isConcrete) (hS₂_wf : S₂_l.WF)
    (hc_n : EnvStateCoarsen S_n_m S_n_a) (hSa_env : S_n_a.EnvWT)
    (hwt_m : List.Forall₂ (WellTypedArg S_n_m.Ω fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hsf_m : ∀ w ∈ vs_m, w.isSymFree = Bool.true)
    (hvars_mid : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), S_n_m.Ω (.var x) = none)
    (hrel₂ : StateRelEnv S₂_l { Ω := ((S_n_m.Ω.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy), ρ := ρ_pre })
    (hb_pre : ∀ b, ρ_pre.lookup? (backVar b) = S_n_m.ρ.lookup? (backVar b))
    (hparams_lk : List.Forall₂ (fun x hv => ρ_pre.lookup? (progVar x) = some hv) (fd'.params.map Prod.fst) hvs) :
    ∃ (B₀ : Nat) (sub : IdSubst) (rebIds : List AbsId) (A_reb A_in_mid : RegionVar → List Val) (S₂_fr : EnvState),
      let As_reb := mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb
      S₂_fr.Ω = (S_n_m.Ω.pushAbsList As_reb).union (Ω_init.applySubst sub) ∧
      S₂_fr.TypedSemWF prog_hllc ∧ StateRelEnv S₂_l S₂_fr ∧
      CallFrameSubst sub Ω_init (S_n_m.Ω.pushAbsList As_reb) ∧ sub.Injective ∧ sub.OrderPreserving ∧
      sub.var = id ∧ sub.loan = (fun ℓ => 2 * ℓ + B₀) ∧ sub.unnamed = (fun u => 2 * u + B₀) ∧
      List.Forall₂ (fun x hv => S₂_fr.ρ.lookup? (progVar x) = some hv) (fd'.params.map Prod.fst) hvs ∧
      (∀ B ∈ S_n_m.Ω.abs, S₂_fr.ρ.lookup? (backVar B.absId) = S_n_m.ρ.lookup? (backVar B.absId)) ∧
      HasIdClosures As_reb S₂_fr.ρ ∧ HasIdClosures ((Ω_init.applySubst sub).abs) S₂_fr.ρ ∧
      v_out.maxLoan < B₀ ∧ (∀ ℓ ≥ B₀, S_n_m.Ω.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false) ∧
      (∀ σ, S_n_m.Ω.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0) ∧
      (∀ a, S_n_m.Ω.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a)) ∧
      (∀ u, S_n_m.Ω (.unnamed (sub.unnamed u)) = none) ∧
      rebIds.length = fd'.regions.length ∧ rebIds.Nodup ∧
      (∀ r ∈ rebIds, S_n_m.Ω.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r) ∧
      (∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd))) ∧
      (∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1) := by
  cases hinit with | mk hlenAbs₀ hnodupAbs₀ hext₀ hparams₀ hdisjExt₀ hA_in₀ hnodupV hnodupR =>
  rename_i A_out_params₀ A_in₀
  have hinit' : InitSym fd' absIds₀ A_ext₀ paramVals₀ (fd'.initSymState paramVals₀ A_in₀) :=
    .mk hlenAbs₀ hnodupAbs₀ hext₀ hparams₀ hdisjExt₀ hA_in₀ hnodupV hnodupR
  obtain ⟨M₀, A_reb, A_in_mid, As_all, _, hfp, huniq_all, hspec₀, hdelta₀, hodd, hvout_le, hsym_le, hunn_le, hloan_ge⟩ :=
    callSymbolic_phase2_params v_out hext₀ hparams₀ hdisjExt₀ hnodupV hS₂_l hrel₂.toStateRel hwt_m hsf_m hvars_mid
  let B₀ := 2 * M₀ + 2; let sub₀ := IdSubst.callFrame B₀
  let Ω_base₀ := ((S_n_m.Ω.bindVars ((fd'.params.map Prod.fst).zip (paramVals₀.map (Val.applySubst sub₀)))).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
  let M_abs := max (max B₀ (Ω_base₀.pushAbsList As_all).maxAbsId) (sigAbsIds.foldr max 0)
  let B_abs := 2 * M_abs + 2; let sub : IdSubst := { sub₀ with absId := fun a => 2 * a + B_abs }
  have hinj : sub.Injective := {
    loan := (IdSubst.callFrame_inj B₀).loan
    sym := (IdSubst.callFrame_inj B₀).sym
    absId := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
    unnamed := (IdSubst.callFrame_inj B₀).unnamed
    var := fun _ _ h => h }
  have hord : sub.OrderPreserving := IdSubst.OrderPreserving.of_var_id_two_mul_add B₀ rfl rfl
  have hval_sub : Val.applySubst sub = Val.applySubst sub₀ := funext (Val.applySubst_congr_loan_sym rfl rfl)
  let Ω_base := ((S_n_m.Ω.bindVars ((fd'.params.map Prod.fst).zip (paramVals₀.map (Val.applySubst sub)))).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)
  rw [← hval_sub] at hfp huniq_all hspec₀ hdelta₀
  obtain ⟨ρ_fp, As_new, hr_fp, habs_fp, hp_fp, hb_fp, hi_new⟩ := FrameParamRel.lift_env hfp (hrel₂.preserves_wf hS₂_wf)
  have hAs_new : As_all = As_new := by simpa [Ω_base, State.pushAbsList, State.set, State.abs_bindBotVars, State.abs_bindVars] using habs_fp
  subst hAs_new
  have hb_props := baseState_env_props (projOutputList_applySubst_hasNoDeadLeaves_cs sub hparams₀) hvars_mid
  obtain ⟨ρ_fp', hr_al, hsem_al, hp_al, _, hb_al⟩ := alignMid_typedSemWF (S_fp := { Ω := Ω_base.pushAbsList As_all, ρ := ρ_fp }) hc_n hSa_env
    ((hrel₂.trans hr_fp).preserves_semWF (semWF_of_isConcrete_cs hS₂_l hS₂_wf))
    (fun id w hg => by rw [State.pushAbsList_apply]; exact hb_props.1 id w hg)
    (fun A hA => by simp [Ω_base, State.pushAbsList, State.set, State.abs_bindBotVars, State.abs_bindVars, hA])
    (fun id w hg hb => hb_props.2 id w (by rwa [State.pushAbsList_apply] at hg) hb)
  have hmax_lt : (Ω_base.pushAbsList As_all).maxAbsId < B_abs := by
    have : (Ω_base.pushAbsList As_all).maxAbsId ≤ M_abs := by dsimp [Ω_base, Ω_base₀, sub₀, B₀, M_abs]; rw [hval_sub]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    omega
  have hmid_max_lt : S_n_m.Ω.maxAbsId < B_abs :=
    Nat.lt_of_le_of_lt (State.maxAbsId_le_of_subset_abs fun A hA => by simp [Ω_base, State.pushAbsList, State.set, State.abs_bindBotVars, State.abs_bindVars, hA]) hmax_lt
  let rebIds : List AbsId := (List.range fd'.regions.length).map fun i => 2 * i + 1 + B_abs
  let rebPs := rebIds.zip fd'.regions; let inPs := (absIds₀.map sub.absId).zip fd'.regions
  have hlen_reb : rebIds.length = fd'.regions.length := by simp [rebIds]
  have hnodup_reb : rebIds.Nodup := nodup_map_of_injective (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel (Nat.add_right_cancel h))) List.nodup_range
  have hreb_bound : ∀ r ∈ rebIds, B_abs ≤ r ∧ r % 2 = 1 := fun r hr => let ⟨i, _, hE⟩ := List.mem_map.mp hr; hE ▸ ⟨by dsimp [B_abs]; omega, nat_mul_two_add_odd_mod i M_abs⟩
  have hin_bound : ∀ a, B_abs ≤ sub.absId a ∧ (sub.absId a) % 2 = 0 := fun a => ⟨by dsimp [sub, B_abs]; omega, nat_mul_two_add_even_mod a M_abs⟩
  have huniq_triple : (((Ω_base.pushAbsList As_all).pushAbsList (mkRegionAbsList rebPs (fun _ => []) (fun _ => []))).pushAbsList (mkRegionAbsList inPs (fun ρ => [ρ]) (fun _ => []))).AllUniqueAbs := by
    have hmk : ∀ ps rg f, (mkRegionAbsList ps rg f).map RegionAbs.absId = ps.map Prod.fst := fun _ _ _ => by simp [mkRegionAbsList, List.map_map]
    change ((((Ω_base.pushAbsList As_all).abs ++ mkRegionAbsList rebPs (fun _ => []) (fun _ => [])) ++ mkRegionAbsList inPs (fun ρ => [ρ]) (fun _ => [])).map RegionAbs.absId).Nodup
    rw [List.map_append, List.map_append, hmk, hmk, List.map_fst_zip (by simp [rebIds]), List.map_fst_zip (by simp [hlenAbs₀]), List.nodup_append, List.nodup_append]
    refine ⟨⟨huniq_all, hnodup_reb, fun x hx y hy hxy => ?_⟩, nodup_map_of_injective hinj.absId hnodupAbs₀, fun x hx y hy hxy => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; subst hxy; exact absurd (Nat.lt_of_le_of_lt (foldr_abs_maxAbsId_le_cs hA) hmax_lt) (Nat.not_lt.mpr (hreb_bound A.absId hy).1)
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy; rcases List.mem_append.mp hx with hx₀ | hx₁
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx₀; have h1 := Nat.lt_of_le_of_lt (foldr_abs_maxAbsId_le_cs hA) hmax_lt; rw [hxy] at h1; exact absurd h1 (Nat.not_lt.mpr (hin_bound a).1)
      · have h1 := (hreb_bound x hx₁).2; rw [hxy] at h1; exact absurd ((hin_bound a).2.symm.trans h1) (by decide)
  have hdisj := absDelta_disj_obligations (B₀ := B₀) hinj.loan (fun ℓ => Nat.le_add_left B₀ (2 * ℓ)) hspec₀
    (fun ρ' ℓ hge => List.any_eq_false.mpr fun w hw hcw => let ⟨v, hv, hcv⟩ := (projInputsBorrows_val_props hw).2.2.2.2 ℓ hcw; Bool.noConfusion (((hloan_ge ℓ hge).2 v hv).symm.trans hcv))
    fun ℓ hc => (hdisjExt₀ ℓ hc).2
  obtain ⟨ρ₂_fr, hstep_abs, hi_abs⟩ := hdelta₀.absorb_env (Ω_base := Ω_base) (ρ := ρ_fp') (List.map_snd_zip (by simp [rebIds])) (List.map_snd_zip (by simp [hlenAbs₀])) hnodupR
    hsem_al.wf huniq_triple (fun A hA => let ⟨f, hf, hif⟩ := hi_new A hA; ⟨f, (hb_al A.absId).trans hf, hif⟩) hdisj.1 hdisj.2
  have hinit_ren : (fd'.renameVars sub.var).initSymState (paramVals₀.map (Val.applySubst sub)) (A_in₀.map (RegionAbs.applySubst sub)) =
      fd'.initSymState (paramVals₀.map (Val.applySubst sub)) (A_in₀.map (RegionAbs.applySubst sub)) := by simp [FunDecl.initSymState, FunDecl.renameVars, sub, sub₀, IdSubst.callFrame, List.map_id']
  have hunion_eq : ((Ω_base.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)).pushAbsList
      (mkRegionAbsList inPs (fun ρ => [ρ]) (fun ρ => (A_ext₀ ρ).map (Val.applySubst sub) ++ (A_out_params₀ ρ).map (Val.applySubst sub)))) =
      (S_n_m.Ω.pushAbsList (mkRegionAbsList rebPs (fun _ => []) A_reb)).union ((fd'.initSymState paramVals₀ A_in₀).applySubst sub) := by
    rw [FunDecl.initSymState_applySubst hinj, hinit_ren, hA_in₀, map_applySubst_zip_regions sub absIds₀ fd'.regions A_ext₀ A_out_params₀, State.union_initSymState]
  have hsym_mid : ∀ σ, S_n_m.Ω.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0 := fun σ =>
    ⟨State.freshSym_of_maxSym_lt (by dsimp [sub, sub₀, IdSubst.callFrame, B₀]; omega), nat_mul_two_add_even_mod σ M₀⟩
  have habs_mid : ∀ a, S_n_m.Ω.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a) := fun a =>
    ⟨State.freshAbsId_of_maxAbsId_lt (by have := (hin_bound a).1; omega),
      fun r hr hE => by have h1 := (hreb_bound r hr).2; rw [hE] at h1; exact absurd ((hin_bound a).2.symm.trans h1) (by decide),
      fun s hs hE => by subst hE; have := foldr_nat_max_le hs; have : sigAbsIds.foldr max 0 ≤ M_abs := Nat.le_max_right _ _; have := (hin_bound a).1; omega⟩
  have hunn_mid : ∀ u, S_n_m.Ω (.unnamed (sub.unnamed u)) = none := fun u => S_n_m.Ω.unnamed_eq_none_of_maxUnnamed_lt (by dsimp [sub, sub₀, IdSubst.callFrame, B₀]; omega)
  have hreb_mid : ∀ r ∈ rebIds, S_n_m.Ω.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r := fun r hr =>
    ⟨State.freshAbsId_of_maxAbsId_lt (by have := (hreb_bound r hr).1; omega),
      fun s hs hE => by subst hE; have := foldr_nat_max_le hs; have : sigAbsIds.foldr max 0 ≤ M_abs := Nat.le_max_right _ _; have := (hreb_bound s hr).1; omega⟩
  have hcall := callFrameSubst_of_reborrow (rebPs := rebPs) hinit' hwt_m hvars_mid hinj rfl hsym_mid
    (fun a => ⟨(habs_mid a).1, fun p hp => (habs_mid a).2.1 p.1 (List.of_mem_zip hp).1⟩) hunn_mid hodd hspec₀
    (fun ℓ => hloan_ge (sub.loan ℓ) (by dsimp [sub, sub₀, IdSubst.callFrame, B₀]; omega))
  have hsem₂ := hstep_abs.preserves_typedSemWF hsem_al
  refine ⟨B₀, sub, rebIds, A_reb, A_in_mid, _, hunion_eq, hsem₂, ((hrel₂.trans hr_fp).trans hr_al).trans hstep_abs.1,
    hcall, hinj, hord, rfl, rfl, rfl, ?_, ?_, fun A hA => hi_abs A (List.mem_append_left _ hA), ?_,
    by omega, hloan_ge, hsym_mid, habs_mid, hunn_mid, hlen_reb, hnodup_reb, hreb_mid, hspec₀, hodd⟩
  · have haux : ∀ {xs ys}, (∀ x ∈ xs, S_n_m.Ω (.var x) = none) → List.Forall₂ (fun x hv => ρ_pre.lookup? (progVar x) = some hv) xs ys →
        List.Forall₂ (fun x hv => ρ₂_fr.lookup? (progVar x) = some hv) xs ys := by
      intro xs ys hn hf; induction hf with
      | nil => exact .nil
      | @cons x _ _ _ hh _ ih =>
        exact .cons (((hstep_abs.2.2.2.1 x).trans (hp_al x (hn x List.mem_cons_self))).trans ((hp_fp x).trans hh)) (ih fun z hz => hn z (.tail _ hz))
    exact haux (fun x hx => hvars_mid x (.tail _ (List.mem_append_left _ hx))) hparams_lk
  · intro B hB
    have hB_b : B ∈ Ω_base.abs := by simpa [Ω_base, State.set, State.abs_bindBotVars, State.abs_bindVars] using hB
    have hB_pre : B ∈ (((S_n_m.Ω.bindVars ((fd'.params.map Prod.fst).zip vs_m)).bindBotVars fd'.locals).set (.var fd'.retVar) (.bot fd'.retTy)).abs := by
      simpa [State.set, State.abs_bindBotVars, State.abs_bindVars] using hB
    exact (((hstep_abs.2.2.2.2.2 B hB_b).trans (hb_al B.absId)).trans (hb_fp B hB_pre)).trans (hb_pre B.absId)
  · intro A hA
    have hEq_in : ((fd'.initSymState paramVals₀ A_in₀).applySubst sub).abs =
        mkRegionAbsList inPs (fun ρ => [ρ]) (fun ρ => (A_ext₀ ρ).map (Val.applySubst sub) ++ (A_out_params₀ ρ).map (Val.applySubst sub)) := by
      rw [FunDecl.initSymState_applySubst hinj, hinit_ren, hA_in₀, map_applySubst_zip_regions sub absIds₀ fd'.regions A_ext₀ A_out_params₀]
      simp [inPs, FunDecl.initSymState, State.pushAbsList, State.set, State.abs_bindBotVars, State.abs_bindVars, State.empty]
    exact hi_abs A (List.mem_append_right _ (hEq_in ▸ hA))

private theorem hllcVal_applySubst_eq_self_of_hasNoFn {prog : HLLC.Prog} {hv : HLLC.Val} {τ : HLLC.Ty}
    (sub : IdSubst) (hty : HLLC.ValHasType prog hv τ) (hno : hllcTyHasNoFn τ = Bool.true) :
    hv.applySubst sub = hv := by
  induction τ generalizing hv with
  | bool | int | unit => cases hty <;> rfl
  | pair _ _ ih₀ ih₁ =>
    cases hty with | pair h₀ h₁ =>
      simp only [hllcTyHasNoFn, Bool.and_eq_true] at hno
      change (.pair _ _) = HLLC.Val.pair _ _
      exact congr (congrArg HLLC.Val.pair (ih₀ h₀ hno.1)) (ih₁ h₁ hno.2)
  | sum _ _ ih₀ ih₁ =>
    simp only [hllcTyHasNoFn, Bool.and_eq_true] at hno
    cases hty with
    | inl h₀ => exact congrArg HLLC.Val.inl (ih₀ h₀ hno.1)
    | inr h₁ => exact congrArg HLLC.Val.inr (ih₁ h₁ hno.2)
  | fn _ _ => simp [hllcTyHasNoFn] at hno

private theorem expr_applySubst_congr_nonLoan {sub₁ sub₂ : IdSubst}
    (hsym : sub₁.sym = sub₂.sym) (habs : sub₁.absId = sub₂.absId)
    (hunn : sub₁.unnamed = sub₂.unnamed) (hvar : sub₁.var = sub₂.var) (e : HLLC.Expr) :
    e.applySubst sub₁ = e.applySubst sub₂ := by
  have hf : sub₁.applyHLLCVar = sub₂.applyHLLCVar := by
    funext s; simp [IdSubst.applyHLLCVar, hsym, habs, hunn, hvar]
  simp [HLLC.Expr.applySubst, hf]

private theorem mkTupleExpr_applySubst_cs (sub : IdSubst) :
    ∀ es : List HLLC.Expr, (mkTupleExpr es).applySubst sub = mkTupleExpr (es.map (HLLC.Expr.applySubst sub))
  | [] => rfl
  | [_] => rfl
  | e₀ :: e₁ :: es => congrArg (HLLC.Expr.pair (e₀.applySubst sub)) (mkTupleExpr_applySubst_cs sub (e₁ :: es))

private theorem finalContHLLC_applySubst_var_id (fd : FunDecl) (absIds : List AbsId) {sub : IdSubst}
    (hvar : sub.var = id) :
    (finalContHLLC fd absIds).applySubst sub = finalContHLLC fd (absIds.map sub.absId) := by
  have he_ret : (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit) else .var (progVar fd.retVar)).applySubst sub =
      (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit) else .var (progVar fd.retVar)) := by
    cases fd.retTy == .unit <;> simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars, HLLC.Val.renameVars, IdSubst.applyHLLCVar_progVar, hvar]
  have hb_sub : ∀ b : AbsId, (HLLC.Expr.var (backVar b)).applySubst sub = .var (backVar (sub.absId b)) :=
    fun b => by simp [HLLC.Expr.applySubst, HLLC.Expr.renameVars, IdSubst.applyHLLCVar_backVar]
  unfold finalContHLLC; dsimp only
  cases fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · exact he_ret
  · simp only [↓reduceIte]
    cases absIds with
    | nil => exact he_ret
    | cons a as =>
      simp only [List.map_cons]
      rw [HLLC.Expr.applySubst_pair, he_ret, mkTupleExpr_applySubst_cs]
      simp [List.map_map, Function.comp_def, hb_sub]

private theorem post_call_final_state_hllc {prog : Prog} {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd_h ∈ prog_hllc,
      (∀ p ∈ fd_h.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd_h.retTy = Bool.true)
    {fd' : FunDecl} {absIds₀ rebIds : List AbsId} {A_ext₀ A_reb A_in_mid A_out_ret₀ A_out : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {S_body : List (Outcome × State)} {K_body : List HLLC.Expr}
    {e_body e_call k_i : HLLC.Expr} {A_sig₀ : List RegionAbs}
    {S₃_l S₃_fr S_n_m S_n_a : EnvState} {ρ_keep : HLLCEnv} {Ω_init Ω' : State}
    {v_out₀ v_out : Val} {B₀ : Nat} {sub : IdSubst}
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (heval_body : SymEvalStmtHLLC prog prog_hllc Ω_init fd'.body S_body K_body e_body) (hmem_S : (.ret, Ω') ∈ S_body)
    (hret₀ : ProjOutput Ω_init fd'.retTy v_out₀ A_out_ret₀) (hret' : ProjOutput Ω' fd'.retTy v_out₀ A_out_ret₀)
    (hout : ProjOutput S_n_a.Ω fd'.retTy v_out A_out)
    (hA_sig₀ : A_sig₀ = (absIds₀.zip fd'.regions).map fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := A_out_ret₀ ρ ++ A_ext₀ ρ })
    (hrel_final : StateRelHLLC Ω' (fd'.finalSymState v_out₀ A_sig₀) (finalContHLLC fd' absIds₀) k_i)
    (hS₃_wf : S₃_l.WF) (hrel₃ : StateRelEnv S₃_l S₃_fr) (hsem₃_fr : S₃_fr.TypedSemWF prog_hllc)
    (hΩ₃_fr : S₃_fr.Ω = (S_n_m.Ω.pushAbsList (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)).union (Ω'.applySubst sub))
    (hb_fr₃ : ∀ B ∈ (S_n_m.Ω.pushAbsList (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)).abs,
      S₃_fr.ρ.lookup? (backVar B.absId) = ρ_keep.lookup? (backVar B.absId))
    (heq_callee : TypedEvalEquiv prog_hllc (eraseReturnTy fd') e_call ((k_i.applySubst sub).substMany S₃_fr.ρ))
    (hc_n : EnvStateCoarsen S_n_m S_n_a)
    (hvars_mn : ∀ x ∈ fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst), S_n_m.Ω (.var x) = none ∧ S_n_a.Ω (.var x) = none)
    (hwt_m : List.Forall₂ (WellTypedArg S_n_m.Ω fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hdisjOut_m : ∀ v ∈ vs_m, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false)
    (hinj : sub.Injective) (hvar : sub.var = id) (hloan_sub : sub.loan = (fun ℓ => 2 * ℓ + B₀))
    (hunn_sub : sub.unnamed = (fun u => 2 * u + B₀)) (hvout_lt : v_out.maxLoan < B₀)
    (hloan_ge : ∀ ℓ ≥ B₀, S_n_m.Ω.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false)
    (hsym_mid : ∀ σ, S_n_m.Ω.FreshSym (sub.sym σ) ∧ (sub.sym σ) % 2 = 0)
    (habs_reb : ∀ a, S_n_m.Ω.FreshAbsId (sub.absId a) ∧ ∀ r ∈ rebIds, r ≠ sub.absId a)
    (hunn_mid : ∀ u, S_n_m.Ω (.unnamed (sub.unnamed u)) = none)
    (hspec₀ : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd)))
    (hodd : ∀ ρ w σ, w ∈ A_reb ρ → w.containsSym σ = Bool.true → σ % 2 = 1) :
    ∃ (sub_ret : IdSubst) (S₄_l : EnvState) (ρ_fin : HLLCEnv),
      let out_ret := fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret)
      let Ω₀ := S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)
      let As_reb := mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb
      let As_in_f := mkRegionAbsList ((absIds₀.map sub.absId).zip fd'.regions) (fun ρ => [ρ])
        (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub))
      sub_ret.Injective ∧
      (∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ S_n_m.Ω.FreshLoan ℓ) ∧
      (∀ {v_m}, ValCoarsen v_m (v_out₀.applySubst sub_ret) → ValCoarsen v_m v_out) ∧
      (∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m (out_ret ρ) → List.Forall₂ ValCoarsen ws_m (A_out ρ)) ∧
      DropVarsEnv .llbcPlus S₃_l (fd'.params ++ fd'.locals) S₄_l ∧
      StateRelEnv S₄_l { Ω := (Ω₀.pushAbsList As_reb).pushAbsList As_in_f, ρ := ρ_fin } ∧
      ({ Ω := (Ω₀.pushAbsList As_reb).pushAbsList As_in_f, ρ := ρ_fin } : EnvState).TypedSemWF prog_hllc ∧
      (∀ B ∈ (S_n_m.Ω.pushAbsList As_reb).abs, ρ_fin.lookup? (backVar B.absId) = ρ_keep.lookup? (backVar B.absId)) ∧
      TypedEvalEquiv prog_hllc (eraseReturnTy fd') e_call ((finalContHLLC fd' (absIds₀.map sub.absId)).substMany ρ_fin) := by
  have ⟨hlenAbs₀, hext₀, hnodupVars⟩ : absIds₀.length = fd'.regions.length ∧
      InitExternList State.empty (fd'.params.map Prod.snd) A_ext₀ ∧
      (fd'.retVar :: (fd'.params.map Prod.fst ++ fd'.locals.map Prod.fst)).Nodup := by
    cases hinit with | mk hl _ he _ _ _ hv _ => exact ⟨hl, he, hv⟩
  obtain ⟨sub_ret, hinj_ret, hsym_ret, habs_ret, hunn_ret, hvar_ret, hcall_ret, hΩ'_eq, hext_eq, hvout_loans, htr_v, htr_A⟩ :=
    exists_ret_frame_subst hinit hret₀ hret' hout (fun ℓ => (hc_n.coarsen.loan_invariants ℓ).2.1) hwt_m hdisjOut_m
      (fun x hx => (hvars_mn x hx).1) hinj hvar hloan_sub hvout_lt hloan_ge hsym_mid habs_reb hunn_mid hspec₀ hodd
  have hord_ret := IdSubst.OrderPreserving.of_var_id_two_mul_add B₀ hvar_ret (hunn_ret.trans hunn_sub)
  obtain ⟨S₃_fin, hΩ₃_fin, hsem₃_fin, hrel₃_fin, hb_fin, heq_fin⟩ :=
    StateRelHLLC.typedEval_hllc_of_callFrame_keep_abs hprog hprog_fo hcall_ret hord_ret hrel_final
      (fun x => heval_body.var_none_iff hmem_S x)
      (fun ℓ hnf => ExtBorrowInv.of_symEvalStmtHLLC heval_body (hcall_ret.extBorrow ℓ hnf) hmem_S)
      (hΩ₃_fr.trans (congrArg _ hΩ'_eq.symm)) hsem₃_fr (.of_finalContHLLC fd' absIds₀)
      (finalContHLLC_contWellTyped hlenAbs₀ hext₀ (.mk hret₀ hret' hA_sig₀))
  let out_ret := fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret)
  let Ω₀ := S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)
  let As_reb := mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb
  let As_in_f := mkRegionAbsList ((absIds₀.map sub.absId).zip fd'.regions) (fun ρ => [ρ])
    (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub))
  have hAsig_sub : A_sig₀.map (RegionAbs.applySubst sub_ret) = As_in_f := by
    rw [hA_sig₀, map_applySubst_zip_regions, habs_ret]; simp only [As_in_f, out_ret, hext_eq]
  have hren_id : fd'.renameVars sub_ret.var = fd' := by rw [hvar_ret]; exact FunDecl.renameVars_id fd'
  have hfinal_eq : (S_n_m.Ω.pushAbsList As_reb).union ((fd'.finalSymState v_out₀ A_sig₀).applySubst sub_ret) =
      ((Ω₀.pushAbsList As_reb).pushAbsList As_in_f).bindBotVars (fd'.params ++ fd'.locals) := by
    rw [FunDecl.finalSymState_applySubst hinj_ret, hren_id, hAsig_sub,
      State.union_finalSymState _ _ _ _ (List.nodup_cons.mp hnodupVars).1,
      State.set_pushAbsList_comm, State.set_pushAbsList_comm]
  rcases S₃_fin with ⟨Ω₃_fin, ρ_fin⟩
  dsimp only at hΩ₃_fin hsem₃_fin hb_fin heq_fin
  subst hΩ₃_fin; rw [hfinal_eq] at hrel₃_fin hsem₃_fin
  obtain ⟨S₄_l, hdrop_l, hrel₄, hsem₄⟩ := dropVarsEnv_of_bindBotVars_hllc hS₃_wf (hrel₃.trans hrel₃_fin) hsem₃_fin
    (fun x hx => by
      rw [List.map_append] at hx
      have hne : Ident.var x ≠ .var fd'.retVar := fun hE => (List.nodup_cons.mp hnodupVars).1 (Ident.var.inj hE ▸ hx)
      simp only [Ω₀, State.pushAbsList_apply, State.set_ne _ _ hne]
      exact (hvars_mn x (List.mem_cons_of_mem _ hx)).1)
    (by rw [List.map_append]; exact (List.nodup_cons.mp hnodupVars).2)
  rw [finalContHLLC_applySubst_var_id fd' absIds₀ hvar_ret, habs_ret,
    expr_applySubst_congr_nonLoan hsym_ret habs_ret hunn_ret (hvar_ret.trans hvar.symm) k_i] at heq_fin
  exact ⟨sub_ret, S₄_l, ρ_fin, hinj_ret, hvout_loans, htr_v, htr_A, hdrop_l, hrel₄, hsem₄,
    fun B hB => (hb_fin B hB).trans (hb_fr₃ B hB), heq_callee.trans heq_fin.symm⟩

private theorem activeMutTys_applySubst (sub : IdSubst) (w : Val) :
    ((w.applySubst sub).activeLoansMutTyped).map Prod.snd = w.activeLoansMutTyped.map Prod.snd ∧
    ((w.applySubst sub).activeBorrowsMutTyped).map Prod.snd = w.activeBorrowsMutTyped.map Prod.snd := by
  induction w <;> simp_all [Val.applySubst, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, List.map_append, Function.comp_def]

private theorem mutBorrowTysAt_eq_nil_of_hasMutBorrows_false {τ : Ty}
    (h : τ.hasMutBorrows = Bool.false) (ρ : RegionVar) : τ.mutBorrowTysAt ρ = [] := by
  induction τ <;> simp_all [Ty.hasMutBorrows, Ty.mutBorrowTysAt]

private theorem typedProgValRel_default_of_borrowMutTys_nil {prog : HLLC.Prog} {A B : RegionAbs} {f : HLLC.Val}
    (hf : ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f)
    (hA : A.borrowMutTys = []) (hB : B.borrowMutTys = []) :
    TypedProgValRel prog A.backFnTy f (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy B.borrowMutTys)))) := by
  dsimp only [RegionAbs.backFnTy]; rw [hA, hB]
  change TypedProgValRel prog (.fn _ .unit) f (.lam (tmpVar 0) (.val (.lit .unit)))
  rw [hA] at hf; change ClosureSemWF _ .unit f at hf
  have hg : ∀ va, HLLC.StepEval prog 2 (.app (.val (.lam (tmpVar 0) (.val (.lit .unit)))) (.val va)) (.val (.lit .unit)) :=
    fun va => .appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 _)
  refine ⟨hf.1, ⟨_, _, rfl⟩, fun va m₀ res₀ hva hne₀ hev₀ => ?_, fun va m₁ res₁ hva hne₁ hev₁ => ?_⟩
  · obtain ⟨out, hp₀, hout_ty⟩ := hf.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1
    cases hout_ty; cases hp₀ with | val hs₀ =>
    cases stepEval_det_nondiv hev₀ hs₀.prog_weaken_empty hne₀ nofun
    exact ⟨2, hg va, fun _ h => by cases h; exact ⟨rfl, .litUnit⟩⟩
  · obtain ⟨out, hp₀, hout_ty⟩ := hf.2 va (hva.eq_and_hasType_of_hasNoFn (loanMutTys_hasNoFn A)).2.1
    cases hout_ty; cases hp₀ with | val hs₀ =>
    cases stepEval_det_nondiv hev₁ (hg va) hne₁ nofun
    exact ⟨_, hs₀.prog_weaken_empty, fun _ h => by cases h; exact ⟨rfl, .litUnit⟩⟩

private theorem plainVal_activeMut_nil {u : Val} (hp : u.isPlainVal = Bool.true) :
    u.activeLoansMutTyped = [] ∧ u.activeBorrowsMutTyped = [] := by
  induction u <;> simp_all [Val.isPlainVal, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]

private theorem activeMut_of_valCoarsen {u w : Val} (hc : ValCoarsen u w) :
    u.activeLoansMutTyped = w.activeLoansMutTyped ∧ u.activeBorrowsMutTyped = w.activeBorrowsMutTyped := by
  induction hc with
  | toSym hp _ _ _ => exact ⟨(plainVal_activeMut_nil hp).1, (plainVal_activeMut_nil hp).2⟩
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => exact ⟨rfl, rfl⟩
  | pair _ _ iha ihb => simp [Val.activeLoansMutTyped, Val.activeBorrowsMutTyped, iha.1, iha.2, ihb.1, ihb.2]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
  | borrowMut _ hsub ih => exact ⟨ih.1, by simp [Val.activeBorrowsMutTyped, hsub.ty_eq]⟩

private theorem absCoarsen_mutTys_eq {B A : RegionAbs} (hc : AbsCoarsen B A) :
    B.loanMutTys = A.loanMutTys ∧ B.borrowMutTys = A.borrowMutTys ∧ B.backFnTy = A.backFnTy := by
  have haux : ∀ {xs ys : List Val}, List.Forall₂ ValCoarsen xs ys →
      xs.flatMap Val.activeLoansMutTyped = ys.flatMap Val.activeLoansMutTyped ∧
      xs.flatMap Val.activeBorrowsMutTyped = ys.flatMap Val.activeBorrowsMutTyped := by
    intro xs ys hf; induction hf with
    | nil => exact ⟨rfl, rfl⟩
    | cons h _ ih => simp [(activeMut_of_valCoarsen h).1, (activeMut_of_valCoarsen h).2, ih.1, ih.2]
  obtain ⟨hl, hb⟩ := haux hc.vals_rel
  have hlt : B.loanMutTys = A.loanMutTys := by simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, hl]
  have hbt : B.borrowMutTys = A.borrowMutTys := by simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hb]
  exact ⟨hlt, hbt, by simp [RegionAbs.backFnTy, hlt, hbt]⟩

private theorem flatMap_applySubst_mutTys (sub : IdSubst) (ws : List Val) :
    ((ws.map (Val.applySubst sub)).flatMap Val.activeLoansMutTyped).map Prod.snd =
      (ws.flatMap Val.activeLoansMutTyped).map Prod.snd ∧
    ((ws.map (Val.applySubst sub)).flatMap Val.activeBorrowsMutTyped).map Prod.snd =
      (ws.flatMap Val.activeBorrowsMutTyped).map Prod.snd := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons w _ ih =>
    exact ⟨by rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, (activeMutTys_applySubst sub w).1, ih.1],
      by rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, (activeMutTys_applySubst sub w).2, ih.2]⟩

private theorem in_rel_of_finalCont_hllc {prog_hllc : HLLC.Prog} {fd' fd : FunDecl}
    {Ω_init : State} {v_out₀ : Val} {A_out_ret₀ A_ext₀ : RegionVar → List Val}
    {sub sub_ret : IdSubst} {ins : List AbsId} {As_c : List RegionAbs} {bs₁ bs₀ : List HLLC.Val} {ρ_fin : HLLCEnv}
    (hm_eq : fd'.params.any (fun (_, τ) => τ.hasMutBorrows) = fd.params.any (fun (_, τ) => τ.hasMutBorrows))
    (hlen_i : ins.length = fd'.regions.length)
    (hAc_noMut : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false →
      As_c.length = fd'.regions.length ∧ ∀ B ∈ As_c, B.borrowMutTys = [])
    (hret₀ : ProjOutput Ω_init fd'.retTy v_out₀ A_out_ret₀)
    (hext₀ : InitExternList State.empty (fd'.params.map Prod.snd) A_ext₀)
    (habs_wt : ∀ A ∈ mkRegionAbsList (ins.zip fd'.regions) (fun ρ => [ρ])
      (fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret) ++ (A_ext₀ ρ).map (Val.applySubst sub)),
      ∀ f, ρ_fin.lookup? (backVar A.absId) = some f → ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f)
    (hbacks₁ : List.Forall₂ (fun id f => ρ_fin.lookup? (backVar id) = some f ∧ ∃ x b, f = .lam x b) ins bs₁)
    (hbs₀ : fd'.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true → bs₀.length = bs₁.length ∧
      List.Forall₂ (fun b₀ p => TypedProgValRel prog_hllc p.1 b₀ p.2) bs₀
        ((fd'.regions.map fun ρ => HLLC.Ty.fn (mkTupleTy (fd'.retTy.mutBorrowTysAt ρ))
          (mkTupleTy ((fd'.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))).zip bs₁)) :
    List.Forall₂ (fun A_a g => ∃ f_a, ρ_fin.lookup? (backVar A_a.absId) = some f_a ∧
        TypedProgValRel prog_hllc A_a.backFnTy f_a g)
      (mkRegionAbsList (ins.zip fd'.regions) (fun ρ => [ρ])
        (fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret) ++ (A_ext₀ ρ).map (Val.applySubst sub)))
      (callPostBackClosures fd As_c bs₀) := by
  let vals_in := fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret) ++ (A_ext₀ ρ).map (Val.applySubst sub)
  have hbor_A : ∀ a ρ, ({ absId := a, regions := [ρ], vals := vals_in ρ } : RegionAbs).borrowMutTys =
      (fd'.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ) := fun a ρ => by
    simp [vals_in, RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, List.map_append,
      (flatMap_applySubst_mutTys sub_ret _).2, (flatMap_applySubst_mutTys sub _).2,
      ((projOutput_ty_and_loans hret₀).2.2 ρ).1, (initExternList_loans_borrows hext₀ ρ).2]
  have hback_A : ∀ a ρ, ({ absId := a, regions := [ρ], vals := vals_in ρ } : RegionAbs).backFnTy =
      .fn (mkTupleTy (fd'.retTy.mutBorrowTysAt ρ)) (mkTupleTy ((fd'.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ))) := fun a ρ => by
    simp [RegionAbs.backFnTy, hbor_A, vals_in, RegionAbs.loanMutTys, RegionAbs.loansMutTyped, List.map_append,
      (flatMap_applySubst_mutTys sub_ret _).1, (flatMap_applySubst_mutTys sub _).1,
      ((projOutput_ty_and_loans hret₀).2.2 ρ).2, (initExternList_loans_borrows hext₀ ρ).1]
  unfold callPostBackClosures; cases hm : fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlen_c, hB_nil⟩ := hAc_noMut hm
    have hnil_bor : ∀ ρ, (fd'.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ) = [] := fun ρ =>
      List.flatMap_eq_nil_iff.mpr fun τ hτ => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
        exact mutBorrowTysAt_eq_nil_of_hasMutBorrows_false (Bool.eq_false_iff.mpr (List.any_eq_false.mp (hm_eq.trans hm) p hp)) ρ
    have haux : ∀ (ρs : List RegionVar) (is : List AbsId) (fs : List HLLC.Val) (Bs : List RegionAbs),
        is.length = ρs.length → Bs.length = ρs.length → (∀ B ∈ Bs, B.borrowMutTys = []) →
        (∀ A ∈ mkRegionAbsList (is.zip ρs) (fun ρ => [ρ]) vals_in, ∀ f, ρ_fin.lookup? (backVar A.absId) = some f →
          ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f) →
        List.Forall₂ (fun id f => ρ_fin.lookup? (backVar id) = some f ∧ ∃ x b, f = .lam x b) is fs →
        List.Forall₂ (fun A_a g => ∃ f_a, ρ_fin.lookup? (backVar A_a.absId) = some f_a ∧ TypedProgValRel prog_hllc A_a.backFnTy f_a g)
          (mkRegionAbsList (is.zip ρs) (fun ρ => [ρ]) vals_in) (defaultBackClosures Bs) := by
      intro ρs is fs Bs hli hlb hBn hwt hb; induction ρs generalizing is fs Bs with
      | nil => cases is <;> cases Bs <;> simp_all [mkRegionAbsList, defaultBackClosures]
      | cons ρ ρs' ih =>
        cases is with | nil => simp at hli | cons a is' =>
        cases Bs with | nil => simp at hlb | cons B Bs' =>
        cases hb with | cons hhd htl =>
        exact .cons ⟨_, hhd.1, typedProgValRel_default_of_borrowMutTys_nil (hwt _ List.mem_cons_self _ hhd.1)
          ((hbor_A a ρ).trans (hnil_bor ρ)) (hBn B List.mem_cons_self)⟩
          (ih is' _ Bs' (Nat.succ.inj hli) (Nat.succ.inj hlb) (fun C hC => hBn C (.tail _ hC)) (fun C hC => hwt C (.tail _ hC)) htl)
    exact haux fd'.regions ins bs₁ As_c hlen_i hlen_c hB_nil habs_wt hbacks₁
  · simp only [↓reduceIte]
    obtain ⟨_, hrel_b⟩ := hbs₀ (hm_eq.trans hm)
    have haux : ∀ (ρs : List RegionVar) (is : List AbsId) (fs gs : List HLLC.Val),
        is.length = ρs.length →
        List.Forall₂ (fun id f => ρ_fin.lookup? (backVar id) = some f ∧ ∃ x b, f = .lam x b) is fs →
        List.Forall₂ (fun b₀ p => TypedProgValRel prog_hllc p.1 b₀ p.2) gs
          ((ρs.map fun ρ => HLLC.Ty.fn (mkTupleTy (fd'.retTy.mutBorrowTysAt ρ))
            (mkTupleTy ((fd'.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ)))).zip fs) →
        List.Forall₂ (fun A_a g => ∃ f_a, ρ_fin.lookup? (backVar A_a.absId) = some f_a ∧ TypedProgValRel prog_hllc A_a.backFnTy f_a g)
          (mkRegionAbsList (is.zip ρs) (fun ρ => [ρ]) vals_in) gs := by
      intro ρs is fs gs hli hb hr; induction ρs generalizing is fs gs with
      | nil => cases is <;> simp at hli hb hr ⊢; cases hr; exact .nil
      | cons ρ ρs' ih =>
        cases is with | nil => simp at hli | cons a is' =>
        cases hb with | cons hhd htl => cases hr with | cons hr_hd hr_tl =>
        exact .cons ⟨_, hhd.1, hback_A a ρ ▸ hr_hd.symm⟩ (ih is' _ _ (Nat.succ.inj hli) htl hr_tl)
    exact haux fd'.regions ins bs₁ bs₀ hlen_i hbacks₁ hrel_b

private theorem post_call_eval_and_merge_hllc {prog_hllc : HLLC.Prog}
    {fd' fd : FunDecl} {absIds₀ rebIds sigAbsIds : List AbsId}
    {A_ext₀ A_reb A_in_mid A_out_ret₀ : RegionVar → List Val}
    {paramVals₀ vs_m : List Val} {As_c : List RegionAbs} {e_call : HLLC.Expr}
    {S₄_l S_n_m : EnvState} {ρ_fin ρ_keep : HLLCEnv} {Ω_init : State}
    {v_out₀ : Val} {B₀ : Nat} {sub sub_ret : IdSubst}
    (hm_eq : fd'.params.any (fun (_, τ) => τ.hasMutBorrows) = fd.params.any (fun (_, τ) => τ.hasMutBorrows))
    (hinit : InitSym fd' absIds₀ A_ext₀ paramVals₀ Ω_init)
    (hret₀ : ProjOutput Ω_init fd'.retTy v_out₀ A_out_ret₀)
    (hAc_noMut : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false →
      As_c.length = fd'.regions.length ∧ ∀ B ∈ As_c, B.borrowMutTys = [])
    (hrel₄ : StateRelEnv S₄_l
      { Ω := (((S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)).pushAbsList
          (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)).pushAbsList
          (mkRegionAbsList ((absIds₀.map sub.absId).zip fd'.regions) (fun ρ => [ρ])
            (fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret) ++ (A_ext₀ ρ).map (Val.applySubst sub)))), ρ := ρ_fin })
    (hsem₄ : ({ Ω := (((S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)).pushAbsList
          (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)).pushAbsList
          (mkRegionAbsList ((absIds₀.map sub.absId).zip fd'.regions) (fun ρ => [ρ])
            (fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret) ++ (A_ext₀ ρ).map (Val.applySubst sub)))), ρ := ρ_fin } : EnvState).TypedSemWF prog_hllc)
    (hb_fin : ∀ B ∈ (S_n_m.Ω.pushAbsList (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb)).abs,
      ρ_fin.lookup? (backVar B.absId) = ρ_keep.lookup? (backVar B.absId))
    (hb_keep_m : ∀ B ∈ S_n_m.Ω.abs, ρ_keep.lookup? (backVar B.absId) = S_n_m.ρ.lookup? (backVar B.absId))
    (hid_reb₀ : HasIdClosures (mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb) ρ_keep)
    (heq_fc : TypedEvalEquiv prog_hllc (eraseReturnTy fd') e_call ((finalContHLLC fd' (absIds₀.map sub.absId)).substMany ρ_fin))
    (hu_mid : S_n_m.Ω.AllUniqueAbs) (hinj : sub.Injective) (hloan_sub : sub.loan = (fun ℓ => 2 * ℓ + B₀))
    (hinj_ret : sub_ret.Injective)
    (hvout_loans : ∀ ℓ, (v_out₀.applySubst sub_ret).containsLoan ℓ = Bool.true → (ℓ : Nat) < B₀ ∧ S_n_m.Ω.FreshLoan ℓ)
    (hloan_ge : ∀ ℓ ≥ B₀, S_n_m.Ω.FreshLoan ℓ ∧ ∀ v ∈ vs_m, v.containsLoan ℓ = Bool.false)
    (habs_mid : ∀ a, S_n_m.Ω.FreshAbsId (sub.absId a) ∧ (∀ r ∈ rebIds, r ≠ sub.absId a) ∧ (∀ s ∈ sigAbsIds, s ≠ sub.absId a))
    (hlen_reb : rebIds.length = fd'.regions.length) (hnodup_reb : rebIds.Nodup)
    (hreb_mid : ∀ r ∈ rebIds, S_n_m.Ω.FreshAbsId r ∧ ∀ s ∈ sigAbsIds, s ≠ r)
    (hlen_sig : sigAbsIds.length = fd'.regions.length) (hnodup_sig : sigAbsIds.Nodup)
    (hfresh_sig : ∀ s ∈ sigAbsIds, S_n_m.Ω.FreshAbsId s)
    (hspec₀ : ∀ ρ, ReborrowExtSpec (A_reb ρ) ((A_ext₀ ρ).map (Val.applySubst sub)) (A_in_mid ρ) (projInputsBorrows ρ vs_m (fd'.params.map Prod.snd))) :
    ∃ (m_body : Nat) (hv_ret : HLLC.Val) (bs₀ : List HLLC.Val) (ρ_m : HLLCEnv),
      let out_ret := fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret)
      let in_bor := fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd)
      let Ω₀ := S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)
      let As_m := mkRegionAbsList (sigAbsIds.zip fd'.regions) (fun ρ => [ρ]) (fun ρ => in_bor ρ ++ out_ret ρ)
      HLLC.StepEval prog_hllc m_body e_call (.val (finalContVal fd hv_ret bs₀)) ∧
      (fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true → bs₀.length = fd'.regions.length) ∧
      HLLC.ValHasType [] hv_ret (eraseTySharp fd'.retTy) ∧
      ρ_m.lookup? (progVar fd'.retVar) = some hv_ret ∧
      StateRelEnv S₄_l { Ω := Ω₀.pushAbsList As_m, ρ := ρ_m } ∧
      ({ Ω := Ω₀.pushAbsList As_m, ρ := ρ_m } : EnvState).TypedSemWF prog_hllc ∧
      (∀ B ∈ S_n_m.Ω.abs, ρ_m.lookup? (backVar B.absId) = S_n_m.ρ.lookup? (backVar B.absId)) ∧
      List.Forall₂ (fun A_s g => ∃ f_s, ρ_m.lookup? (backVar A_s.absId) = some f_s ∧
          TypedProgValRel prog_hllc A_s.backFnTy f_s g) As_m (callPostBackClosures fd As_c bs₀) := by
  cases hinit with | mk hlenAbs₀ hnodupAbs₀ hext₀ _ _ _ _ hnodupR =>
  let out_ret := fun ρ => (A_out_ret₀ ρ).map (Val.applySubst sub_ret)
  let in_bor := fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd)
  let Ω₀ := S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)
  let As_reb := mkRegionAbsList (rebIds.zip fd'.regions) (fun _ => []) A_reb
  let As_in_f := mkRegionAbsList ((absIds₀.map sub.absId).zip fd'.regions) (fun ρ => [ρ]) (fun ρ => out_ret ρ ++ (A_ext₀ ρ).map (Val.applySubst sub))
  have hg_ret : ((Ω₀.pushAbsList As_reb).pushAbsList As_in_f) (.var fd'.retVar) = some (v_out₀.applySubst sub_ret) := by simp [Ω₀]
  have hnb_ret : (v_out₀.applySubst sub_ret).isBot = Bool.false := by
    have := (projOutput_ty_and_loans hret₀).1; cases v_out₀ <;> simp_all [Val.applySubst, Val.isBot]
  have habs_in : ∀ id ∈ absIds₀.map sub.absId, ∃ A ∈ ((Ω₀.pushAbsList As_reb).pushAbsList As_in_f).abs, A.absId = id := fun id hid => by
    have hids : As_in_f.map RegionAbs.absId = absIds₀.map sub.absId := by
      simp only [As_in_f, mkRegionAbsList, List.map_map, Function.comp_def]
      exact map_fst_zip_eq _ _ (by simp [hlenAbs₀])
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp (hids ▸ hid); exact ⟨A, List.mem_append_right _ hA, rfl⟩
  obtain ⟨hv_ret, bs₁, hret_c, hbacks₁, hev_fc⟩ :=
    stepEval_substMany_finalContHLLC prog_hllc hsem₄.wf fd' (absIds₀.map sub.absId) (.inr ⟨_, hg_ret, hnb_ret⟩) habs_in
  obtain ⟨hv_var, hlk_var, hwt_var⟩ := hsem₄.env_wt (.var fd'.retVar) _ hg_ret hnb_ret
  have hty_sub : (v_out₀.applySubst sub_ret).ty = v_out₀.ty := by induction v_out₀ <;> simp_all [Val.applySubst, Val.ty]
  rw [hty_sub, (projOutput_ty_and_loans hret₀).2.1] at hwt_var
  have ⟨hlk_ret, hwt_ret⟩ : ρ_fin.lookup? (progVar fd'.retVar) = some hv_ret ∧ HLLC.ValHasType [] hv_ret (eraseTySharp fd'.retTy) := by
    rcases hret_c with ⟨hu, rfl⟩ | ⟨_, _, _, _, hlk_r, _⟩
    · rw [beq_iff_eq.mp hu] at hwt_var ⊢; cases hwt_var; exact ⟨hlk_var, .litUnit⟩
    · cases hlk_var.symm.trans hlk_r; exact ⟨hlk_var, hwt_var⟩
  have hlen_bs₁ : fd'.regions.length = bs₁.length := hlenAbs₀.symm.trans ((List.length_map sub.absId).symm.trans hbacks₁.length_eq)
  obtain ⟨m_body, w₀, hev_body, hrel_w⟩ := heq_fc.val_bwd 1 _ hev_fc
  obtain ⟨bs₀, rfl, hbs₀⟩ := typedProgValRel_finalContVal_inv fd' hlen_bs₁ hrel_w
  have hrel_in := in_rel_of_finalCont_hllc hm_eq (by simp [hlenAbs₀]) hAc_noMut hret₀ hext₀
    (fun A hA f hf => let ⟨_, hlk, hwf⟩ := hsem₄.abs_wt A (List.mem_append_right _ hA); by cases hf.symm.trans hlk; exact hwf) hbacks₁ hbs₀
  obtain ⟨hin_lt, hout_lt, hΩ₀_lt⟩ := post_call_loan_bounds (retVar := fd'.retVar) (fd'.params.map Prod.snd) hinj_ret.loan hret₀ hvout_loans hloan_ge
  have hout_nobor : ∀ ρ, (out_ret ρ).flatMap Val.activeBorrowsMutTyped = [] := fun ρ =>
    List.map_eq_nil_iff.mp (((flatMap_applySubst_mutTys sub_ret _).2).trans (congrArg (List.map Prod.snd) ((projOutput_ty_and_loans hret₀).2.2 ρ).1))
  have hid_reb : HasIdClosures As_reb ρ_fin := fun B hB =>
    let ⟨f, hf, hif⟩ := hid_reb₀ B hB; ⟨f, (hb_fin B (List.mem_append_right _ hB)).trans hf, hif⟩
  obtain ⟨ρ_m, hstep_m, hrel_m⟩ := merge_post_call_regions_hllc hext₀.loan_props hinj.loan (fun ℓ => by rw [hloan_sub]; exact Nat.le_add_left B₀ (2 * ℓ))
    hspec₀ hin_lt hout_lt hout_nobor Ω₀ [] (by simpa [State.pushAbsList_nil] using hsem₄) hnodupR hlen_reb (by simp [hlenAbs₀])
    hlen_sig hΩ₀_lt (fun _ _ _ h => nomatch h)
    (post_call_allUniqueAbs rfl hu_mid hlen_reb hnodup_reb hreb_mid hlenAbs₀ hnodupAbs₀ hinj.absId habs_mid hlen_sig hnodup_sig hfresh_sig)
    hid_reb hrel_in
  simp only [State.pushAbsList_nil, List.append_nil] at hstep_m
  have hfcv : finalContVal fd' hv_ret bs₀ = finalContVal fd hv_ret bs₀ := by unfold finalContVal; rw [hm_eq]
  exact ⟨m_body, hv_ret, bs₀, ρ_m, hfcv ▸ hev_body,
    fun hm => (hbs₀ (hm_eq.trans hm)).1.trans hlen_bs₁.symm, hwt_ret, (hstep_m.2.2.2.1 fd'.retVar).trans hlk_ret,
    hrel₄.trans hstep_m.1, hstep_m.preserves_typedSemWF hsem₄,
    fun B hB => ((hstep_m.2.2.2.2.2 B hB).trans (hb_fin B (List.mem_append_left _ hB))).trans (hb_keep_m B hB), hrel_m⟩

private theorem valSymRho_of_evalVal_both {Ω_m Ω_a : State} {ρ_m ρ_a : HLLCEnv}
    {u_m w_a : Val} {hv : HLLC.Val} (hvc : ValCoarsen u_m w_a)
    (hm : EvalVal Ω_m ρ_m u_m (some hv)) (ha : EvalVal Ω_a ρ_a w_a (some hv)) :
    ValSymRho ρ_a u_m w_a := by
  induction hvc generalizing hv with
  | @toSym u σ _ hp hsf _ _ =>
    generalize ho : (some hv : Option HLLC.Val) = o at ha; cases ha
    exact ValSymRho.sym_iff.mpr (ho.symm.trans (hm.det (Val.evalVal_of_plain_symFree Ω_m ρ_m hp hsf)))
  | lit _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ => trivial
  | pair _ _ ia ib =>
    generalize ho₁ : (some hv : Option HLLC.Val) = o₁ at hm
    generalize ho₂ : (some hv : Option HLLC.Val) = o₂ at ha
    cases hm with | @pair _ _ a₁ b₁ g₁ g₂ => cases ha with | @pair _ _ a₂ b₂ k₁ k₂ =>
    cases a₁ <;> cases b₁ <;> simp [pairHLLCOpt] at ho₁; subst ho₁
    cases a₂ <;> cases b₂ <;> simp [pairHLLCOpt] at ho₂; obtain ⟨rfl, rfl⟩ := ho₂
    exact ⟨ia g₁ k₁, ib g₂ k₂⟩
  | left _ _ ih =>
    generalize ho₁ : (some hv : Option HLLC.Val) = o₁ at hm
    generalize ho₂ : (some hv : Option HLLC.Val) = o₂ at ha
    cases hm with | @left _ _ a₁ g₁ => cases ha with | @left _ _ a₂ k₁ =>
    cases a₁ <;> simp at ho₁; subst ho₁; cases a₂ <;> simp at ho₂; subst ho₂; exact ih g₁ k₁
  | right _ _ ih =>
    generalize ho₁ : (some hv : Option HLLC.Val) = o₁ at hm
    generalize ho₂ : (some hv : Option HLLC.Val) = o₂ at ha
    cases hm with | @right _ _ a₁ g₁ => cases ha with | @right _ _ a₂ k₁ =>
    cases a₁ <;> simp at ho₁; subst ho₁; cases a₂ <;> simp at ho₂; subst ho₂; exact ih g₁ k₁
  | borrowMut _ _ ih => cases hm with | borrowMut _ g => cases ha with | borrowMut _ k => exact ih g k
  | loanShr _ _ ih => cases hm with | loanShr _ g => cases ha with | loanShr _ k => exact ih g k

private theorem absSymRho_of_projOutput {Ω_n Ω_m Ω_a : State} {ρ_m ρ_a : HLLCEnv}
    {τ : Ty} {u_m v_out : Val} {A_o : RegionVar → List Val} {hv : HLLC.Val}
    (hout : ProjOutput Ω_n τ v_out A_o) (hu_m : Ω_m.UniqueLoanShr)
    (hshr_a : ∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w → Ω_a.findSharedLoanVal? ℓ = some w)
    (hvc : ValCoarsen u_m v_out) (hm : EvalVal Ω_m ρ_m u_m (some hv)) (ha : EvalVal Ω_a ρ_a v_out (some hv)) :
    ∀ {B_m : RegionAbs} (_ : B_m ∈ Ω_m.abs) {ρ : RegionVar} {ws_m : List Val},
      (∀ z ∈ ws_m, z ∈ B_m.vals) → List.Forall₂ ValCoarsen ws_m (A_o ρ) →
      List.Forall₂ (ValSymRho ρ_a) ws_m (A_o ρ) := by
  induction hout generalizing u_m hv with
  | symbolic _ _ => intro _ _ _ _ _ hr; cases hr; exact .nil
  | @«mut» ρ₀ _ _ _ _ =>
    intro _ _ ρ _ _ hr; by_cases hρ : ρ == ρ₀ <;> simp only [hρ, ↓reduceIte, Bool.false_eq_true] at hr ⊢
    · cases hr with | cons hd tl => cases tl; cases hd; exact .cons trivial .nil
    · cases hr; exact .nil
  | @shared ρ₀ τ₀ σ ℓ _ =>
    cases hvc; cases hm with | borrowShr _ hf_m hm_w => cases ha with | borrowShr _ hf_a ha_w =>
    cases hf_a.symm.trans (hshr_a ρ₀ (.loanShr ℓ (.sym σ τ₀)) (by simp) ℓ (.sym σ τ₀) (by simp [Val.findSharedLoan?]))
    intro B_m hB ρ ws_m hsub hr; by_cases hρ : ρ == ρ₀ <;> simp only [hρ, ↓reduceIte, Bool.false_eq_true] at hr ⊢
    · cases hr with | cons hd tl => cases tl; cases hd with | @loanShr _ w_m _ hvc_w =>
      cases hf_m.symm.trans ((State.findSharedLoanVal?_eq_some_iff (w := w_m) (hu_m ℓ)).mpr
        (.inr ⟨B_m, hB, .loanShr ℓ w_m, hsub _ List.mem_cons_self, by simp [Val.findSharedLoan?]⟩))
      exact .cons (valSymRho_of_evalVal_both (.loanShr ℓ hvc_w) (.loanShr ℓ hm_w) (.loanShr ℓ ha_w)) .nil
    · cases hr; exact .nil
  | @pair _ _ _ _ A₀ A₁ _ _ _ ih₀ ih₁ =>
    cases hvc with | pair vc₀ vc₁ =>
    generalize ho₁ : (some hv : Option HLLC.Val) = o₁ at hm
    generalize ho₂ : (some hv : Option HLLC.Val) = o₂ at ha
    cases hm with | @pair _ _ a₁ b₁ m₀ m₁ => cases ha with | @pair _ _ a₂ b₂ k₀ k₁ =>
    cases a₁ <;> cases b₁ <;> simp [pairHLLCOpt] at ho₁; subst ho₁
    cases a₂ <;> cases b₂ <;> simp [pairHLLCOpt] at ho₂; obtain ⟨rfl, rfl⟩ := ho₂
    intro B_m hB ρ ws_m hsub hr
    obtain ⟨ws₀, ws₁, rfl, hr₀, hr₁⟩ := forall₂_split_append_right hr
    exact (ih₀ (fun r w hw => hshr_a r w (List.mem_append_left _ hw)) vc₀ m₀ k₀ hB (fun z hz => hsub z (List.mem_append_left _ hz)) hr₀).append
      (ih₁ (fun r w hw => hshr_a r w (List.mem_append_right _ hw)) vc₁ m₁ k₁ hB (fun z hz => hsub z (List.mem_append_right _ hz)) hr₁)

private theorem projOutput_expand_nodup_fresh_eval {Ω : State} {τ : Ty} {v₀ : Val}
    {A_o : RegionVar → List Val} {As : List RegionAbs} (hout : ProjOutput Ω τ v₀ A_o)
    (hshr_As : ∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) :
    (v₀.expandShrLoans As).allSyms.Nodup ∧
    (∀ σ ∈ (v₀.expandShrLoans As).allSyms, Ω.FreshSym σ ∧
      (v₀.containsSym σ = Bool.true ∨ ∃ ρ₀ w, w ∈ A_o ρ₀ ∧ w.containsSym σ = Bool.true)) ∧
    (∀ {Ω' : State} {ρ' : HLLCEnv} {hv : HLLC.Val},
      (∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w → Ω'.findSharedLoanVal? ℓ = some w) →
      EvalVal Ω' ρ' (v₀.expandShrLoans As) (some hv) → EvalVal Ω' ρ' v₀ (some hv)) := by
  induction hout with
  | symbolic _ hf =>
    exact ⟨by simp [Val.expandShrLoans, Val.allSyms],
      fun σ h => by simp [Val.expandShrLoans, Val.allSyms] at h; subst h; exact ⟨hf, .inl (by simp [Val.containsSym])⟩,
      fun _ he => he⟩
  | «mut» _ hf _ =>
    exact ⟨by simp [Val.expandShrLoans, Val.allSyms],
      fun σ h => by simp [Val.expandShrLoans, Val.allSyms] at h; subst h; exact ⟨hf, .inl (by simp [Val.containsSym])⟩,
      fun _ he => he⟩
  | @shared ρ₀ τ₀ σ ℓ _ hf _ =>
    have hfs := hshr_As ρ₀ (.loanShr ℓ (.sym σ τ₀)) (by simp) ℓ (.sym σ τ₀) (by simp [Val.findSharedLoan?])
    exact ⟨by simp [Val.expandShrLoans, hfs, Val.allSyms],
      fun σ' h => by simp [Val.expandShrLoans, hfs, Val.allSyms] at h; subst h; exact ⟨hf, .inr ⟨ρ₀, .loanShr ℓ (.sym σ' τ₀), by simp, by simp [Val.containsSym]⟩⟩,
      fun hshr' he => .borrowShr τ₀ (hshr' ρ₀ (.loanShr ℓ (.sym σ τ₀)) (by simp) ℓ (.sym σ τ₀) (by simp [Val.findSharedLoan?])) (by simpa [Val.expandShrLoans, hfs] using he)⟩
  | @pair _ _ u₀ u₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨hn₀, hf₀, he₀⟩ := ih₀ fun r w hw => hshr_As r w (List.mem_append_left _ hw)
    obtain ⟨hn₁, hf₁, he₁⟩ := ih₁ fun r w hw => hshr_As r w (List.mem_append_right _ hw)
    refine ⟨List.nodup_append.mpr ⟨hn₀, hn₁, fun σ hm₀ _ hm₁ hEq => ?_⟩, fun σ hm => ?_, fun hshr' he => ?_⟩
    · subst hEq; obtain ⟨nu₁, na₁⟩ := hdisj.1 σ (hf₀ σ hm₀).2
      exact (hf₁ σ hm₁).2.elim (fun h => Bool.noConfusion (nu₁.symm.trans h)) fun ⟨r, w, hw, hc⟩ => na₁ ⟨r, w, hw, hc⟩
    · exact (List.mem_append.mp hm).elim
        (fun h => ⟨(hf₀ σ h).1, (hf₀ σ h).2.imp (fun c => by simp [Val.containsSym, c]) fun ⟨r, w, hw, c⟩ => ⟨r, w, List.mem_append_left _ hw, c⟩⟩)
        (fun h => ⟨(hf₁ σ h).1, (hf₁ σ h).2.imp (fun c => by simp [Val.containsSym, c]) fun ⟨r, w, hw, c⟩ => ⟨r, w, List.mem_append_right _ hw, c⟩⟩)
    · generalize ho : (some (_ : HLLC.Val) : Option HLLC.Val) = o at he
      cases he with | @pair _ _ a? b? g₀ g₁ =>
      cases a? <;> cases b? <;> simp [pairHLLCOpt] at ho; obtain ⟨rfl, rfl⟩ := ho
      exact .pair (he₀ (fun r w hw => hshr' r w (List.mem_append_left _ hw)) g₀)
        (he₁ (fun r w hw => hshr' r w (List.mem_append_right _ hw)) g₁)

private def copyBackVars (ids : List AbsId) (ρ_src ρ_dst : HLLCEnv) : HLLCEnv :=
  ids.foldr (fun a acc => match ρ_src.lookup? (backVar a) with
    | some f => acc.set (backVar a) f | none => acc) ρ_dst

private theorem lookup?_copyBackVars_mem {ids : List AbsId} {ρ_src : HLLCEnv} (ρ_dst : HLLCEnv)
    {a : AbsId} {f : HLLC.Val} (hm : a ∈ ids) (hlk : ρ_src.lookup? (backVar a) = some f) :
    (copyBackVars ids ρ_src ρ_dst).lookup? (backVar a) = some f := by
  induction ids with
  | nil => cases hm
  | cons b tl ih =>
    dsimp only [copyBackVars, List.foldr_cons]
    by_cases hab : a = b
    · subst hab; rw [hlk]; simp
    · have htl := ih (List.mem_of_ne_of_mem hab hm)
      cases ρ_src.lookup? (backVar b) with
      | none => exact htl
      | some fb => simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hab, ↓reduceIte]; exact htl

private theorem lookup?_copyBackVars_of_ne {ids : List AbsId} (ρ_src ρ_dst : HLLCEnv) {y : Var}
    (hne : ∀ a ∈ ids, y ≠ backVar a) :
    (copyBackVars ids ρ_src ρ_dst).lookup? y = ρ_dst.lookup? y := by
  induction ids with
  | nil => rfl
  | cons b tl ih =>
    dsimp only [copyBackVars, List.foldr_cons]
    have htl := ih fun a ha => hne a (.tail _ ha)
    cases ρ_src.lookup? (backVar b) with
    | none => exact htl
    | some fb => simp only [HLLCEnv.lookup?_set, hne b List.mem_cons_self, ↓reduceIte]; exact htl

private theorem projOutput_valBindExact_and_symWT {prog_hllc : HLLC.Prog} {Ω_n : State} {τ : Ty}
    {v₀ : Val} {A_o : RegionVar → List Val} {As : List RegionAbs} {hv : HLLC.Val}
    (hout : ProjOutput Ω_n τ v₀ A_o) (hwt : HLLC.ValHasType prog_hllc hv (eraseTySharp τ))
    (hshr_As : ∀ ρ₀ w_l, w_l ∈ A_o ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) :
    ValBindExact (v₀.expandShrLoans As) hv ∧
    (∀ {Ω' : State} {ρ' : HLLCEnv}, EvalVal Ω' ρ' (v₀.expandShrLoans As) (some hv) →
      ∀ σ τ_s, (v₀.containsSymWithTy σ τ_s = Bool.true ∨ ∃ ρ_r w_l, w_l ∈ A_o ρ_r ∧ w_l.containsSymWithTy σ τ_s = Bool.true) →
        ∃ hv_s, ρ'.lookup? (symVar σ) = some hv_s ∧ HLLC.ValHasType prog_hllc hv_s (eraseTySharp τ_s)) := by
  induction hout generalizing hv with
  | @symbolic τ₀ σ _ _ =>
    refine ⟨.sym σ τ₀ hv, fun hev σ' τ_s hc => ?_⟩
    generalize ho : (some hv : Option HLLC.Val) = o at hev; cases hev
    rcases hc with hv_c | ⟨_, _, hm, _⟩; · simp [Val.containsSymWithTy] at hv_c; obtain ⟨rfl, rfl⟩ := hv_c; exact ⟨hv, ho.symm, hwt⟩
    · cases hm
  | @«mut» ρ₀ τ₀ σ ℓ _ _ _ =>
    refine ⟨.borrowMut ℓ (.sym σ τ₀ hv), fun hev σ' τ_s hc => ?_⟩
    cases hev with | borrowMut _ hs =>
    generalize ho : (some hv : Option HLLC.Val) = o at hs; cases hs
    rcases hc with hv_c | ⟨r, w_l, hm, hw_c⟩
    · simp [Val.containsSymWithTy] at hv_c; obtain ⟨rfl, rfl⟩ := hv_c; exact ⟨hv, ho.symm, hwt⟩
    · by_cases hr : r == ρ₀ <;> simp_all [Val.containsSymWithTy]
  | @shared ρ₀ τ₀ σ ℓ _ _ _ =>
    have hfs := hshr_As ρ₀ (.loanShr ℓ (.sym σ τ₀)) (by simp) ℓ (.sym σ τ₀) (by simp [Val.findSharedLoan?])
    refine ⟨by simpa [Val.expandShrLoans, hfs] using ValBindExact.sym σ τ₀ hv, fun hev σ' τ_s hc => ?_⟩
    rw [Val.expandShrLoans, hfs] at hev; generalize ho : (some hv : Option HLLC.Val) = o at hev; cases hev
    rcases hc with hv_c | ⟨r, w_l, hm, hw_c⟩; · cases hv_c
    · by_cases hr : r == ρ₀ <;> simp_all [Val.containsSymWithTy]; obtain ⟨rfl, rfl⟩ := hw_c; exact ⟨hv, ho.symm, hwt⟩
  | pair _ _ _ ih₀ ih₁ =>
    cases hwt with | pair hwt₀ hwt₁ =>
    obtain ⟨hb₀, hs₀⟩ := ih₀ hwt₀ fun r w hw => hshr_As r w (List.mem_append_left _ hw)
    obtain ⟨hb₁, hs₁⟩ := ih₁ hwt₁ fun r w hw => hshr_As r w (List.mem_append_right _ hw)
    refine ⟨.pair hb₀ hb₁, fun hev σ' τ_s hc => ?_⟩
    generalize ho : (some (_ : HLLC.Val) : Option HLLC.Val) = o at hev
    cases hev with | @pair _ _ a? b? g₀ g₁ =>
    cases a? <;> cases b? <;> simp [pairHLLCOpt] at ho; obtain ⟨rfl, rfl⟩ := ho
    rcases hc with hv_c | ⟨r, w_l, hm, hw_c⟩
    · rcases Bool.or_eq_true_iff.mp hv_c with c₀ | c₁; exact hs₀ g₀ σ' τ_s (.inl c₀); exact hs₁ g₁ σ' τ_s (.inl c₁)
    · rcases List.mem_append.mp hm with m₀ | m₁; exact hs₀ g₀ σ' τ_s (.inr ⟨r, w_l, m₀, hw_c⟩); exact hs₁ g₁ σ' τ_s (.inr ⟨r, w_l, m₁, hw_c⟩)

private theorem Val.isSymFree_of_countSym_zero {v : Val} (h : ∀ σ, v.countSym σ = 0) :
    v.isSymFree = Bool.true := by
  induction v with
  | sym σ _ => have := h σ; simp [Val.countSym] at this
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.countSym] at h
    simp [Val.isSymFree, ih₀ fun σ => by have := h σ; omega, ih₁ fun σ => by have := h σ; omega]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | _ => rfl

private theorem projOutput_abs_mem {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (h : ProjOutput Ω τ v A) {ρ₀ : RegionVar} {w : Val} (hw : w ∈ A ρ₀) :
    ρ₀ ∈ τ.allRegions ∧ ((∃ ℓ τ', w = .loanMut ℓ τ') ∨ ∃ ℓ σ τ', w = .loanShr ℓ (.sym σ τ')) := by
  induction h with
  | symbolic _ _ => cases hw
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact ⟨List.mem_append_left _ (ih₀ h₀).1, (ih₀ h₀).2⟩
    · exact ⟨List.mem_append_right _ (ih₁ h₁).1, (ih₁ h₁).2⟩
  | @shared ρ τ' σ ℓ _ _ _ =>
    by_cases hr : ρ₀ == ρ <;> simp only [hr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.not_mem_nil] at hw
    exact ⟨by simp [Ty.allRegions, beq_iff_eq.mp hr], .inr ⟨ℓ, σ, τ', hw⟩⟩
  | @«mut» ρ τ' σ ℓ _ _ _ =>
    by_cases hr : ρ₀ == ρ <;> simp only [hr, ↓reduceIte, Bool.false_eq_true, List.mem_singleton, List.not_mem_nil] at hw
    exact ⟨by simp [Ty.allRegions, beq_iff_eq.mp hr], .inl ⟨ℓ, τ', hw⟩⟩

private theorem forall₂_and_of {α β : Type _} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h₁ : List.Forall₂ R xs ys) (h₂ : List.Forall₂ S xs ys) :
    List.Forall₂ (fun a b => R a b ∧ S a b) xs ys := by
  induction h₁ with
  | nil => exact .nil
  | cons ha _ ih => cases h₂ with | cons hb htl => exact .cons ⟨ha, hb⟩ (ih htl)

private theorem forall₂_of_forall₂_forall₂ {α β γ : Type _} {R : α → β → Prop} {S : α → γ → Prop}
    {T : β → γ → Prop} {xs : List α} {ys : List β} {zs : List γ}
    (h₁ : List.Forall₂ R xs ys) (h₂ : List.Forall₂ S xs zs) (hT : ∀ x y z, R x y → S x z → T y z) :
    List.Forall₂ T ys zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons ha _ ih => cases h₂ with | cons hb htl => exact .cons (hT _ _ _ ha hb) (ih htl)

private theorem forall₂_trans_of {α β γ : Type _} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} {xs : List α} {ys : List β} {zs : List γ}
    (h₁ : List.Forall₂ R xs ys) (h₂ : List.Forall₂ S ys zs) (hT : ∀ x y z, R x y → S y z → T x z) :
    List.Forall₂ T xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons ha _ ih => cases h₂ with | cons hb htl => exact .cons (hT _ _ _ ha hb) (ih htl)

private theorem post_call_stateCoarsen_target
    {Ω₄_mid Ω_n_mid Ω_n : State} {regions : List RegionVar} {paramTys : List Ty} {vs_m : List Val}
    {retVar : Var} {v_ret v_out : Val} {sigAbsIds : List AbsId}
    {out_ret A_in A_out : RegionVar → List Val} {As : List RegionAbs}
    (hc₄ : StateCoarsen Ω₄_mid ((Ω_n_mid.set (.var retVar) v_ret).pushAbsList
      (mkRegionAbsList (sigAbsIds.zip regions) (fun ρ => [ρ]) (fun ρ => projInputsBorrows ρ vs_m paramTys ++ out_ret ρ))))
    (hc_n : StateCoarsen Ω_n_mid Ω_n)
    (hwt_m : List.Forall₂ (WellTypedArg Ω_n_mid regions) vs_m paramTys)
    (hin_m : ∀ ρ ∈ regions, ProjInputs ρ vs_m paramTys (A_in ρ))
    (hAs_eq : As = (sigAbsIds.zip regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (htr_v : ∀ {v_m}, ValCoarsen v_m v_ret → ValCoarsen v_m v_out)
    (htr_A : ∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m (out_ret ρ) → List.Forall₂ ValCoarsen ws_m (A_out ρ)) :
    StateCoarsen Ω₄_mid ((Ω_n.pushAbsList As).set (.var retVar) v_out) := by
  refine ⟨fun id => ?_, ?_⟩
  · by_cases h : id = .var retVar
    · subst h
      have henv := hc₄.env_rel (.var retVar)
      change OptValCoarsen (Ω₄_mid (.var retVar)) ((Ω_n_mid.set (.var retVar) v_ret) (.var retVar)) at henv
      rw [State.set_self] at henv
      change OptValCoarsen (Ω₄_mid (.var retVar)) (((Ω_n.pushAbsList As).set (.var retVar) v_out) (.var retVar))
      rw [State.set_self]
      cases hm : Ω₄_mid (.var retVar) with
      | none => rw [hm] at henv; cases henv
      | some u_m => rw [hm] at henv; exact htr_v henv
    · have henv₁ := hc₄.env_rel id
      change OptValCoarsen (Ω₄_mid id) ((Ω_n_mid.set (.var retVar) v_ret) id) at henv₁
      rw [State.set_ne _ _ h] at henv₁
      have henv₂ := hc_n.env_rel id
      change OptValCoarsen (Ω₄_mid id) (((Ω_n.pushAbsList As).set (.var retVar) v_out) id)
      rw [State.set_ne _ _ h]; change OptValCoarsen (Ω₄_mid id) (Ω_n id)
      cases hm₁ : Ω₄_mid id <;> cases hm₂ : Ω_n_mid id <;> cases hn : Ω_n id <;>
        simp_all only [OptValCoarsen]
      exact henv₁.trans henv₂
  · obtain ⟨abs₁, abs₂, habs_eq, habs₁, habs₂⟩ := forall₂_split_append_right hc₄.abs_rel
    rw [habs_eq]; refine List.Forall₂.append ?_ ?_
    · exact forall₂_trans_of habs₁ hc_n.abs_rel fun _ _ _ ha hb =>
        ⟨ha.absId_eq.trans hb.absId_eq, ha.regions_eq.trans hb.regions_eq, forall₂_valCoarsen_trans ha.vals_rel hb.vals_rel⟩
    · subst hAs_eq
      have hps : ∀ (ps : List (AbsId × RegionVar)) (bs : List RegionAbs),
          (∀ p ∈ ps, p.2 ∈ regions) →
          List.Forall₂ AbsCoarsen bs (mkRegionAbsList ps (fun ρ => [ρ]) (fun ρ => projInputsBorrows ρ vs_m paramTys ++ out_ret ρ)) →
          List.Forall₂ AbsCoarsen bs (ps.map (fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })) := by
        intro ps bs hmem hrel; induction ps generalizing bs with
        | nil => cases hrel; exact .nil
        | cons p ps' ih =>
          rcases p with ⟨id, ρ⟩; cases hrel with | @cons B _ _ _ hB htl =>
          obtain ⟨ws₁, ws₂, hvals_B, hws₁, hws₂⟩ := forall₂_split_append_right hB.vals_rel
          have hin_eq : projInputsBorrows ρ vs_m paramTys = (A_in ρ).flatMap Val.flattenProjInput :=
            (ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (hmem _ List.mem_cons_self))).symm
          exact .cons ⟨hB.absId_eq, hB.regions_eq, hvals_B ▸ List.Forall₂.append (hin_eq ▸ hws₁) (htr_A ρ ws₂ hws₂)⟩
            (ih _ (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) htl)
      exact hps _ _ (fun _ hp => (List.of_mem_zip hp).2) habs₂

private theorem post_call_target_shr {Ω_n Ω_t : State} {retVar : Var} {retTy : Ty} {regions : List RegionVar}
    {sigAbsIds : List AbsId} {A_in A_out : RegionVar → List Val} {As : List RegionAbs} {v_out : Val}
    (hout : ProjOutput Ω_n retTy v_out A_out)
    (hret_regs : ∀ ρ ∈ retTy.allRegions, ρ ∈ regions)
    (hAs_eq : As = (sigAbsIds.zip regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (hlen_sig : sigAbsIds.length = regions.length)
    (habs_t : Ω_t.abs = Ω_n.abs ++ As) (hu_t : Ω_t.UniqueLoanShr) (hu_n : Ω_n.UniqueLoanShr)
    (henv_t : ∀ id, id ≠ .var retVar → Ω_t id = Ω_n id) (hnone_n : Ω_n (.var retVar) = none) :
    (∀ ρ₀ w_l, w_l ∈ A_out ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) ∧
    (∀ ρ₀ w_l, w_l ∈ A_out ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w → Ω_t.findSharedLoanVal? ℓ = some w) ∧
    (∀ ℓ z, Ω_n.findSharedLoanVal? ℓ = some z → Ω_t.findSharedLoanVal? ℓ = some z) := by
  have hmemA : ∀ ρ₀ w_l, w_l ∈ A_out ρ₀ → ∃ A ∈ As, w_l ∈ A.vals := by
    intro ρ₀ w_l hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hret_regs ρ₀ (projOutput_abs_mem hout hw).1)
    refine ⟨_, hAs_eq ▸ List.mem_map_of_mem (List.getElem_mem (l := sigAbsIds.zip regions) (n := i)
      (by simp [List.length_zip, hlen_sig, hi])), ?_⟩
    simp only [List.getElem_zip]; exact List.mem_append_right _ hw
  have hshape : ∀ ρ₀ w_l, w_l ∈ A_out ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w → w_l = .loanShr ℓ w := by
    intro ρ₀ w_l hw ℓ w hf
    rcases (projOutput_abs_mem hout hw).2 with ⟨ℓ', τ', rfl⟩ | ⟨ℓ', σ, τ', rfl⟩
    · simp [Val.findSharedLoan?] at hf
    · simp only [Val.findSharedLoan?] at hf
      split at hf
      · rename_i he; injection hf with hf; subst hf; rw [beq_iff_eq.mp he]
      · simp at hf
  refine ⟨fun ρ₀ w_l hw ℓ w hf => ?_, fun ρ₀ w_l hw ℓ w hf => ?_, fun ℓ z hf => ?_⟩
  · obtain ⟨A, hA, hwA⟩ := hmemA ρ₀ w_l hw
    have hsum : absSumCnt (Val.countLoanShr ℓ) As ≤ 1 := by
      have := (hu_t ℓ).2.2.1; rw [habs_t, absSumCnt_append] at this; omega
    exact abs_findSome_of_mem_loanShr hsum hA (hshape ρ₀ w_l hw ℓ w hf ▸ hwA)
  · obtain ⟨A, hA, hwA⟩ := hmemA ρ₀ w_l hw
    exact (State.findSharedLoanVal?_eq_some_iff (hu_t ℓ)).mpr (.inr ⟨A, habs_t ▸ List.mem_append_right _ hA, w_l, hwA, hf⟩)
  · rcases (State.findSharedLoanVal?_eq_some_iff (hu_n ℓ)).mp hf with ⟨id, w', hid, hw'⟩ | ⟨A, hA, w', hw', hf'⟩
    · refine (State.findSharedLoanVal?_eq_some_iff (hu_t ℓ)).mpr (.inl ⟨id, w', ?_, hw'⟩)
      rw [henv_t id (fun h => by subst h; rw [hnone_n] at hid; cases hid)]; exact hid
    · exact (State.findSharedLoanVal?_eq_some_iff (hu_t ℓ)).mpr (.inr ⟨A, habs_t ▸ List.mem_append_left _ hA, w', hw', hf'⟩)

private theorem forall₂_imp_mem {α β : Type _} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (himp : ∀ x y, x ∈ xs → y ∈ ys → R x y → S x y) : List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (himp _ _ List.mem_cons_self List.mem_cons_self hr)
      (ih fun x y hx hy => himp x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))

private theorem forall₂_left_mem {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx'; exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem forall₂_right_mem {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

private theorem forall₂_valCoarsen_eq_of_isSymFree {xs ys : List Val}
    (h : List.Forall₂ ValCoarsen xs ys) (hsf : ∀ y ∈ ys, y.isSymFree = Bool.true) : xs = ys := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    rw [ValCoarsen.eq_of_isSymFree_right hr (hsf _ List.mem_cons_self), ih fun y hy => hsf y (List.mem_cons_of_mem _ hy)]

private theorem post_call_target_lookups (sigAbsIds : List AbsId) (ρ_m ρ_a : HLLCEnv)
    (w_e : Val) (hv_ret : HLLC.Val) (retVar : Var) :
    let ρ_t := copyBackVars sigAbsIds ρ_m ((bindValSymsEnv w_e hv_ret ρ_a).set (progVar retVar) hv_ret)
    (∀ id, id ≠ .var retVar → ρ_t.lookup? (identToHLLC id) = ρ_a.lookup? (identToHLLC id)) ∧
    ρ_t.lookup? (progVar retVar) = some hv_ret ∧
    (∀ σ, ρ_t.lookup? (symVar σ) = (bindValSymsEnv w_e hv_ret ρ_a).lookup? (symVar σ)) ∧
    (∀ b, b ∉ sigAbsIds → ρ_t.lookup? (backVar b) = ρ_a.lookup? (backVar b)) ∧
    (∀ idx, ρ_t.lookup? (tmpVar idx) = ρ_a.lookup? (tmpVar idx)) := by
  intro ρ_t
  refine ⟨fun id hne => ?_, ?_, fun σ => ?_, fun b hb => ?_, fun idx => ?_⟩
  · rw [lookup?_copyBackVars_of_ne _ _ (fun a _ => identToHLLC_ne_backVar id a)]
    simp only [HLLCEnv.lookup?_set, show identToHLLC id ≠ progVar retVar from fun h => hne (identToHLLC_inj.mp h), ↓reduceIte]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _ fun σ _ => identToHLLC_ne_symVar id σ
  · rw [lookup?_copyBackVars_of_ne _ _ (fun a _ => progVar_ne_backVar _ a)]; simp
  · rw [lookup?_copyBackVars_of_ne _ _ (fun a _ => symVar_ne_backVar σ a)]
    simp [(progVar_ne_symVar _ σ).symm]
  · rw [lookup?_copyBackVars_of_ne _ _ (fun a ha h => hb (by rw [backVar_inj.mp h]; exact ha))]
    simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar _ b).symm, ↓reduceIte]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _ fun σ _ => (symVar_ne_backVar σ b).symm
  · rw [lookup?_copyBackVars_of_ne _ _ (fun a _ => (backVar_ne_tmpVar a idx).symm)]
    simp only [HLLCEnv.lookup?_set, (progVar_ne_tmpVar retVar idx).symm, ↓reduceIte]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _ fun σ _ => (symVar_ne_tmpVar σ idx).symm

private theorem post_call_target_abs {prog_hllc : HLLC.Prog} {fd : FunDecl}
    {S₄_mid S_n_m S_n_a : EnvState} {Ω_mid Ω_t : State} {ρ_m ρ_t : HLLCEnv}
    {sigAbsIds : List AbsId} {As As_m : List RegionAbs} {bs₀ : List HLLC.Val}
    (hc₄ : EnvStateCoarsen S₄_mid { Ω := Ω_mid, ρ := ρ_m }) (hc_n : EnvStateCoarsen S_n_m S_n_a)
    (habs_mid : Ω_mid.abs = S_n_m.Ω.abs ++ As_m) (habs_t : Ω_t.abs = S_n_a.Ω.abs ++ As)
    (hcoarse : StateCoarsen S₄_mid.Ω Ω_t) (hids : As.map RegionAbs.absId = sigAbsIds)
    (hfresh_sig : ∀ s ∈ sigAbsIds, S_n_m.Ω.FreshAbsId s)
    (hb_m : ∀ B ∈ S_n_m.Ω.abs, ρ_m.lookup? (backVar B.absId) = S_n_m.ρ.lookup? (backVar B.absId))
    (hlk_back : ∀ b, b ∉ sigAbsIds → ρ_t.lookup? (backVar b) = S_n_a.ρ.lookup? (backVar b))
    (hlk_sig : ∀ b ∈ sigAbsIds, ∀ f, ρ_m.lookup? (backVar b) = some f → ρ_t.lookup? (backVar b) = some f)
    (hbacks_m : List.Forall₂ (fun A_s g => ∃ f_s, ρ_m.lookup? (backVar A_s.absId) = some f_s ∧
        TypedProgValRel prog_hllc A_s.backFnTy f_s g) As_m (callPostBackClosures fd As bs₀)) :
    (∀ A ∈ Ω_t.abs, ∃ x₀ b₀ x₁ b₁, S₄_mid.ρ.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      ρ_t.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧ ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁)) ∧
    List.Forall₂ (fun A g => ∃ f, ρ_t.lookup? (backVar A.absId) = some f ∧ TypedProgValRel prog_hllc A.backFnTy f g)
      As (callPostBackClosures fd As bs₀) := by
  have hsub_m : ∀ A ∈ S_n_a.Ω.abs, ∃ A' ∈ S_n_m.Ω.abs, A'.absId = A.absId := fun A hA => by
    have hm : A.absId ∈ S_n_m.Ω.abs.map RegionAbs.absId := by
      rw [hc_n.coarsen.map_absId_eq]; exact List.mem_map_of_mem hA
    exact List.mem_map.mp hm
  have hnot_sig : ∀ A ∈ S_n_a.Ω.abs, A.absId ∉ sigAbsIds := fun A hA hmem =>
    let ⟨A', hA', he⟩ := hsub_m A hA; hfresh_sig _ hmem ⟨A', hA', he⟩
  have hmem_sig : ∀ A ∈ As, A.absId ∈ sigAbsIds := fun A hA => hids ▸ List.mem_map_of_mem hA
  obtain ⟨L₁, L₂, hL, hL₁, hL₂⟩ := forall₂_split_append_right (habs_mid ▸ hc₄.coarsen.abs_rel)
  obtain ⟨L₁', L₂', hL', hL₁', hL₂'⟩ := forall₂_split_append_right (habs_t ▸ hcoarse.abs_rel)
  obtain ⟨rfl, rfl⟩ := List.append_inj (hL.symm.trans hL')
    (hL₁.length_eq.trans (hc_n.coarsen.abs_rel.length_eq.trans hL₁'.length_eq.symm))
  have hpair : List.Forall₂ (fun A_s A => A_s.absId = A.absId ∧ A_s.backFnTy = A.backFnTy) As_m As :=
    forall₂_of_forall₂_forall₂ hL₂ hL₂' fun _ _ _ h₁ h₂ =>
      ⟨h₁.absId_eq.symm.trans h₂.absId_eq, (absCoarsen_mutTys_eq h₁).2.2.symm.trans (absCoarsen_mutTys_eq h₂).2.2⟩
  refine ⟨fun A hA => ?_, ?_⟩
  · rcases List.mem_append.mp (habs_t ▸ hA) with hA_n | hA_s
    · obtain ⟨A', hA', he⟩ := hsub_m A hA_n
      obtain ⟨x₀, b₀, x₁, b₁, hm₀, hm₁, hce⟩ := hc₄.abs_ρ A' (habs_mid ▸ List.mem_append_left _ hA')
      obtain ⟨y₀, c₀, y₁, c₁, hn₀, hn₁, hce'⟩ := hc_n.abs_ρ A hA_n
      rw [hb_m A' hA', he, hn₀] at hm₁; injection hm₁ with hm₁; cases hm₁
      rw [he] at hm₀
      exact ⟨x₀, b₀, y₁, c₁, hm₀, (hlk_back _ (hnot_sig A hA_n)).trans hn₁, hce.trans hce'⟩
    · obtain ⟨A_s, hA_s_m, hid, _⟩ := forall₂_right_mem hpair hA_s
      obtain ⟨x₀, b₀, x₁, b₁, hm₀, hm₁, hce⟩ := hc₄.abs_ρ A_s (habs_mid ▸ List.mem_append_right _ hA_s_m)
      rw [hid] at hm₀ hm₁
      exact ⟨x₀, b₀, x₁, b₁, hm₀, hlk_sig _ (hmem_sig A hA_s) _ hm₁, hce⟩
  · have hT : List.Forall₂ (fun A g => ∃ f, ρ_m.lookup? (backVar A.absId) = some f ∧
        TypedProgValRel prog_hllc A.backFnTy f g) As (callPostBackClosures fd As bs₀) :=
      forall₂_of_forall₂_forall₂ hpair hbacks_m fun _ _ _ h₁ h₂ =>
        let ⟨f, hf, hr⟩ := h₂; ⟨f, h₁.1 ▸ hf, h₁.2 ▸ hr⟩
    exact forall₂_imp_mem hT fun A g hA _ h => let ⟨f, hf, hr⟩ := h; ⟨f, hlk_sig _ (hmem_sig A hA) _ hf, hr⟩

private theorem post_call_target_symRho {fd' : FunDecl} {S₄_mid S_n_m S_n_a : EnvState} {Ω_mid Ω_t : State}
    {ρ_m ρ_t : HLLCEnv} {sigAbsIds : List AbsId} {vs_m : List Val} {A_in A_out out_ret : RegionVar → List Val}
    {As : List RegionAbs} {v_ret v_out u_m : Val} {hv_ret : HLLC.Val}
    (hc₄ : EnvStateCoarsen S₄_mid { Ω := Ω_mid, ρ := ρ_m }) (hc_n : EnvStateCoarsen S_n_m S_n_a)
    (hΩmid_ne : ∀ id, id ≠ .var fd'.retVar → Ω_mid id = S_n_m.Ω id)
    (habs_mid : Ω_mid.abs = S_n_m.Ω.abs ++ mkRegionAbsList (sigAbsIds.zip fd'.regions) (fun ρ => [ρ])
      (fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd) ++ out_ret ρ))
    (hΩt_ret : Ω_t (.var fd'.retVar) = some v_out) (hΩt_ne : ∀ id, id ≠ .var fd'.retVar → Ω_t id = S_n_a.Ω id)
    (habs_t : Ω_t.abs = S_n_a.Ω.abs ++ As)
    (hwt_m : List.Forall₂ (WellTypedArg S_n_m.Ω fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hin_m : ∀ ρ ∈ fd'.regions, ProjInputs ρ vs_m (fd'.params.map Prod.snd) (A_in ρ))
    (hAs_eq : As = (sigAbsIds.zip fd'.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (hout : ProjOutput S_n_a.Ω fd'.retTy v_out A_out)
    (htr_v : ∀ {v_m}, ValCoarsen v_m v_ret → ValCoarsen v_m v_out)
    (htr_A : ∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m (out_ret ρ) → List.Forall₂ ValCoarsen ws_m (A_out ρ))
    (hu_m_g : S₄_mid.Ω (.var fd'.retVar) = some u_m) (hvc_ret : ValCoarsen u_m v_ret)
    (hev_m_ret : EvalVal S₄_mid.Ω S₄_mid.ρ u_m (some hv_ret)) (hev_t : EvalVal Ω_t ρ_t v_out (some hv_ret))
    (hshr_t : ∀ ρ₀ w_l, w_l ∈ A_out ρ₀ → ∀ ℓ w, w_l.findSharedLoan? ℓ = some w → Ω_t.findSharedLoanVal? ℓ = some w)
    (hsym_old : ∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_t.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ)) :
    StateSymRho ρ_t S₄_mid.Ω Ω_t := by
  refine ⟨fun id v_m v_a hm ha => ?_, ?_⟩
  · by_cases hr : id = .var fd'.retVar
    · subst hr; rw [hΩt_ret] at ha; cases ha; rw [hu_m_g] at hm; cases hm
      exact valSymRho_of_evalVal_both (htr_v hvc_ret) hev_m_ret hev_t
    · rw [hΩt_ne id hr] at ha
      obtain ⟨v', hg', hvc'⟩ := hc₄.coarsen.get_of_left hm
      rw [hΩmid_ne id hr] at hg'
      obtain ⟨v_a', hga', hvc_n⟩ := hc_n.coarsen.get_of_left hg'
      rw [ha] at hga'; cases hga'
      rw [ValCoarsen.eq_of_isSymFree_right hvc' hvc_n.isSymFree_left]
      exact (hc_n.sym_ρ.env_rel id v' v_a hg' ha).mono_lookup fun σ hc => hsym_old σ fun hf => hf (.inl ⟨id, v_a, ha, hc⟩)
  · rw [habs_t]
    have hcomb : List.Forall₂ (fun a b => AbsCoarsen a b ∧ AbsSymRho ρ_m a b) S₄_mid.Ω.abs (S_n_m.Ω.abs ++ _) :=
      habs_mid ▸ forall₂_and_of hc₄.coarsen.abs_rel hc₄.sym_ρ.abs_rel
    obtain ⟨L₁, L₂, hL, hL₁, hL₂⟩ := forall₂_split_append_right hcomb
    rw [hL]; refine List.Forall₂.append ?_ ?_
    · have hL₁' := forall₂_trans_of (T := fun B_m B_a => ∃ B_n, (AbsCoarsen B_m B_n ∧ AbsSymRho ρ_m B_m B_n) ∧
          (AbsCoarsen B_n B_a ∧ AbsSymRho S_n_a.ρ B_n B_a))
        hL₁ (forall₂_and_of hc_n.coarsen.abs_rel hc_n.sym_ρ.abs_rel) fun _ _ _ h₁ h₂ => ⟨_, h₁, h₂⟩
      refine forall₂_imp_mem hL₁' fun B_m B_a _ hB_a h => ?_
      obtain ⟨B_n, ⟨hc₁, _⟩, ⟨hc₂, hs₂⟩⟩ := h
      show List.Forall₂ (ValSymRho ρ_t) B_m.vals B_a.vals
      rw [forall₂_valCoarsen_eq_of_isSymFree hc₁.vals_rel fun y hy =>
        let ⟨_, _, hyz⟩ := forall₂_left_mem hc₂.vals_rel hy; hyz.isSymFree_left]
      exact forall₂_imp_mem hs₂ fun _ z_a _ hz_a hs => hs.mono_lookup fun σ hc =>
        hsym_old σ fun hf => hf (.inr ⟨B_a, hB_a, List.any_eq_true.mpr ⟨z_a, hz_a, hc⟩⟩)
    · have hps : ∀ (ps : List (AbsId × RegionVar)) (bs : List RegionAbs), (∀ p ∈ ps, p.2 ∈ fd'.regions) →
          (∀ B ∈ bs, B ∈ S₄_mid.Ω.abs) →
          List.Forall₂ AbsCoarsen bs (mkRegionAbsList ps (fun ρ => [ρ]) (fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd) ++ out_ret ρ)) →
          List.Forall₂ (AbsSymRho ρ_t) bs (ps.map (fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })) := by
        intro ps bs hmem hsub hrel; induction ps generalizing bs with
        | nil => cases hrel; exact .nil
        | cons p ps' ih =>
          rcases p with ⟨id, ρ⟩; cases hrel with | @cons B _ _ _ hB htl =>
          obtain ⟨ws₁, ws₂, hvals_B, hws₁, hws₂⟩ := forall₂_split_append_right hB.vals_rel
          refine .cons ?_ (ih _ (fun q hq => hmem q (List.mem_cons_of_mem _ hq)) (fun C hC => hsub C (List.mem_cons_of_mem _ hC)) htl)
          show List.Forall₂ (ValSymRho ρ_t) B.vals ((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ)
          rw [hvals_B, ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (hmem _ List.mem_cons_self))]
          refine List.Forall₂.append (forall₂_imp_mem hws₁ fun _ z _ hz _ =>
            ValSymRho.of_isSymFree _ (Val.isSymFree_of_countSym_zero (projInputsBorrows_val_props hz).1)) ?_
          exact absSymRho_of_projOutput hout hc₄.wf_m.uniqueLoanShr hshr_t (htr_v hvc_ret) hev_m_ret hev_t
            (hsub B List.mem_cons_self) (fun z hz => hvals_B ▸ List.mem_append_right _ hz) (htr_A ρ ws₂ hws₂)
      rw [hAs_eq]
      exact hps _ _ (fun _ hp => (List.of_mem_zip hp).2) (fun B hB => by rw [hL]; exact List.mem_append_right _ hB)
        (hL₂.imp fun h => h.1)

private theorem post_call_target_env {prog_hllc : HLLC.Prog} {fd' fd : FunDecl}
    {sigAbsIds : List AbsId} {vs_m : List Val} {A_in A_out A_out_ret₀ : RegionVar → List Val}
    {As : List RegionAbs} {S₄_l S_n_m S_n_a : EnvState} {Ω_mid : State} {ρ_m : HLLCEnv}
    {v_out₀ v_out : Val} {sub_ret : IdSubst} {hv_ret : HLLC.Val} {bs₀ : List HLLC.Val}
    (hS₄_l : S₄_l.isConcrete) (hS₄_wf : S₄_l.WF)
    (hΩ_mid : Ω_mid = (S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)).pushAbsList
      (mkRegionAbsList (sigAbsIds.zip fd'.regions) (fun ρ => [ρ])
        (fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd) ++ (A_out_ret₀ ρ).map (Val.applySubst sub_ret))))
    (hrel_m : StateRelEnv S₄_l { Ω := Ω_mid, ρ := ρ_m })
    (hsem_m : ({ Ω := Ω_mid, ρ := ρ_m } : EnvState).TypedSemWF prog_hllc)
    (hc_n : EnvStateCoarsen S_n_m S_n_a) (hsem_na : S_n_a.TypedSemWF prog_hllc) (hg_n : GlobalSymUnique S_n_a.Ω)
    (hnone_a : S_n_a.Ω (.var fd'.retVar) = none) (hnodupR : fd'.regions.Nodup)
    (hwt_m : List.Forall₂ (WellTypedArg S_n_m.Ω fd'.regions) vs_m (fd'.params.map Prod.snd))
    (hin_m : ∀ ρ ∈ fd'.regions, ProjInputs ρ vs_m (fd'.params.map Prod.snd) (A_in ρ))
    (hAs_eq : As = (sigAbsIds.zip fd'.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (hout : ProjOutput S_n_a.Ω fd'.retTy v_out A_out)
    (hret_regs : ∀ ρ ∈ fd'.retTy.allRegions, ρ ∈ fd'.regions)
    (hlen_sig : sigAbsIds.length = fd'.regions.length)
    (hfresh_sig : ∀ s ∈ sigAbsIds, S_n_m.Ω.FreshAbsId s)
    (htr_v : ∀ {v_m}, ValCoarsen v_m (v_out₀.applySubst sub_ret) → ValCoarsen v_m v_out)
    (htr_A : ∀ ρ ws_m, List.Forall₂ ValCoarsen ws_m ((A_out_ret₀ ρ).map (Val.applySubst sub_ret)) →
      List.Forall₂ ValCoarsen ws_m (A_out ρ))
    (hnd_ret : (v_out₀.applySubst sub_ret).hasNoDeadLeaves = Bool.true)
    (hlk_ret : ρ_m.lookup? (progVar fd'.retVar) = some hv_ret)
    (hwt_ret : HLLC.ValHasType [] hv_ret (eraseTySharp fd'.retTy))
    (hb_m : ∀ B ∈ S_n_m.Ω.abs, ρ_m.lookup? (backVar B.absId) = S_n_m.ρ.lookup? (backVar B.absId))
    (hbacks_m : List.Forall₂ (fun A_s g => ∃ f_s, ρ_m.lookup? (backVar A_s.absId) = some f_s ∧
        TypedProgValRel prog_hllc A_s.backFnTy f_s g)
      (mkRegionAbsList (sigAbsIds.zip fd'.regions) (fun ρ => [ρ])
        (fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd) ++ (A_out_ret₀ ρ).map (Val.applySubst sub_ret)))
      (callPostBackClosures fd As bs₀)) :
    ∃ ρ_t, StateRelEnv S₄_l { Ω := (S_n_a.Ω.pushAbsList As).set (.var fd'.retVar) v_out, ρ := ρ_t } ∧
      ({ Ω := (S_n_a.Ω.pushAbsList As).set (.var fd'.retVar) v_out, ρ := ρ_t } : EnvState).TypedSemWF prog_hllc ∧
      (∀ id, id ≠ .var fd'.retVar → ρ_t.lookup? (identToHLLC id) = S_n_a.ρ.lookup? (identToHLLC id)) ∧
      ρ_t.lookup? (progVar fd'.retVar) = some hv_ret ∧
      (∀ σ, ρ_t.lookup? (symVar σ) = (bindValSymsEnv (v_out.expandShrLoans As) hv_ret S_n_a.ρ).lookup? (symVar σ)) ∧
      (∀ b, b ∉ sigAbsIds → ρ_t.lookup? (backVar b) = S_n_a.ρ.lookup? (backVar b)) ∧
      List.Forall₂ (fun A g => ∃ f, ρ_t.lookup? (backVar A.absId) = some f ∧ TypedProgValRel prog_hllc A.backFnTy f g)
        As (callPostBackClosures fd As bs₀) ∧
      (∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_t.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ)) ∧
      EvalVal ((S_n_a.Ω.pushAbsList As).set (.var fd'.retVar) v_out) ρ_t v_out (some hv_ret) ∧
      EvalVal ((S_n_a.Ω.pushAbsList As).set (.var fd'.retVar) v_out) ρ_t (v_out.expandShrLoans As) (some hv_ret) ∧
      ValBindExact (v_out.expandShrLoans As) hv_ret ∧
      (∀ σ ∈ (v_out.expandShrLoans As).allSyms, S_n_a.Ω.FreshSym σ) ∧
      (∀ σ, (v_out.containsSym σ = Bool.true ∨ ∃ ρ₀ w, w ∈ A_out ρ₀ ∧ w.containsSym σ = Bool.true) →
        σ ∈ (v_out.expandShrLoans As).allSyms) := by
  generalize hAsm : mkRegionAbsList (sigAbsIds.zip fd'.regions) (fun ρ => [ρ])
    (fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd) ++ (A_out_ret₀ ρ).map (Val.applySubst sub_ret)) = As_m at hΩ_mid hbacks_m
  obtain ⟨S₄_mid, hrel₄_mid, hc₄⟩ := hrel_m.factor_envStateCoarsen (EnvStateCoarsen.refl_of_isConcrete hS₄_l hS₄_wf)
  have hc₄' : StateCoarsen S₄_mid.Ω ((S_n_m.Ω.set (.var fd'.retVar) (v_out₀.applySubst sub_ret)).pushAbsList As_m) :=
    hΩ_mid ▸ hc₄.coarsen
  rw [← hAsm] at hc₄'
  have hu₄ := hrel₄_mid.preserves_allUniqueAbs (State.AllUniqueAbs.of_isConcrete hS₄_l)
  have hcoarse := post_call_stateCoarsen_target hc₄' hc_n.coarsen hwt_m hin_m hAs_eq htr_v htr_A
  have hg_t := GlobalSymUnique.of_instSig_post hg_n hnone_a hnodupR hAs_eq hlen_sig hwt_m hin_m hout
  obtain ⟨ρ', hrel'⟩ := StateRelEnv.of_stateCoarsen hcoarse hu₄ hg_t
  have hwf' := (hrel₄_mid.trans hrel').preserves_wf hS₄_wf
  obtain ⟨hlk_id, hlk_ret_t, hlk_sym, hlk_back, hlk_tmp⟩ :=
    post_call_target_lookups sigAbsIds ρ_m S_n_a.ρ (v_out.expandShrLoans As) hv_ret fd'.retVar
  have hlk_sig : ∀ b ∈ sigAbsIds, ∀ f, ρ_m.lookup? (backVar b) = some f → (copyBackVars sigAbsIds ρ_m
      ((bindValSymsEnv (v_out.expandShrLoans As) hv_ret S_n_a.ρ).set (progVar fd'.retVar) hv_ret)).lookup? (backVar b) = some f :=
    fun b hb f hf => lookup?_copyBackVars_mem _ hb hf
  generalize hρt : copyBackVars sigAbsIds ρ_m ((bindValSymsEnv (v_out.expandShrLoans As) hv_ret S_n_a.ρ).set
    (progVar fd'.retVar) hv_ret) = ρ_t at hlk_id hlk_ret_t hlk_sym hlk_back hlk_tmp hlk_sig
  generalize hΩt : (S_n_a.Ω.pushAbsList As).set (.var fd'.retVar) v_out = Ω_t at hcoarse hg_t hwf' ⊢
  have hΩt_ret : Ω_t (.var fd'.retVar) = some v_out := by rw [← hΩt]; exact State.set_self _ _ _
  have hΩt_ne : ∀ id, id ≠ .var fd'.retVar → Ω_t id = S_n_a.Ω id := fun id hne => by
    rw [← hΩt, State.set_ne _ _ hne]; rfl
  have habs_t : Ω_t.abs = S_n_a.Ω.abs ++ As := by rw [← hΩt]; rfl
  have hg_mid : Ω_mid (.var fd'.retVar) = some (v_out₀.applySubst sub_ret) := by rw [hΩ_mid]; exact State.set_self _ _ _
  have hΩmid_ne : ∀ id, id ≠ .var fd'.retVar → Ω_mid id = S_n_m.Ω id := fun id hne => by
    rw [hΩ_mid, State.pushAbsList_apply, State.set_ne _ _ hne]
  have habs_mid : Ω_mid.abs = S_n_m.Ω.abs ++ As_m := by rw [hΩ_mid]; rfl
  have hids : As.map RegionAbs.absId = sigAbsIds := by
    rw [hAs_eq, List.map_map]
    exact (List.map_congr_left fun ⟨_, _⟩ _ => rfl).trans (List.map_fst_zip (Nat.le_of_eq hlen_sig))
  obtain ⟨hshr_As, hshr_t, hf_mono⟩ := post_call_target_shr hout hret_regs hAs_eq hlen_sig habs_t
    hwf'.uniqueLoanShr hsem_na.wf.uniqueLoanShr hΩt_ne hnone_a
  obtain ⟨hbe, hsymwt⟩ := projOutput_valBindExact_and_symWT (prog_hllc := []) hout hwt_ret hshr_As
  obtain ⟨hnodup_e, hfresh_e, hev_e⟩ := projOutput_expand_nodup_fresh_eval hout hshr_As
  have hev_t_e : EvalVal Ω_t ρ_t (v_out.expandShrLoans As) (some hv_ret) :=
    hbe.congr_evalVal (hbe.evalVal_bindValSymsEnv Ω_t S_n_a.ρ hnodup_e) fun σ _ => hlk_sym σ
  have hev_t : EvalVal Ω_t ρ_t v_out (some hv_ret) := hev_e hshr_t hev_t_e
  have hsym_old : ∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_t.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ) := fun σ hnf => by
    rw [hlk_sym σ]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ hv_ret _ fun σ' hσ' he => hnf (symVar_inj.mp he ▸ (hfresh_e σ' hσ').1)
  have hnb_ret : (v_out₀.applySubst sub_ret).isBot = Bool.false := by
    generalize v_out₀.applySubst sub_ret = u at hnd_ret ⊢
    cases u <;> first | rfl | simp [Val.hasNoDeadLeaves] at hnd_ret
  obtain ⟨hv', hlk', hevp'⟩ := hsem_m.wf.val_coherent (.var fd'.retVar) _ hg_mid hnb_ret
  have hv'_eq : hv' = hv_ret := Option.some.inj (hlk'.symm.trans hlk_ret)
  rw [hv'_eq] at hevp'
  have hev_mid : EvalVal Ω_mid ρ_m (v_out₀.applySubst sub_ret) (some hv_ret) := evalVal_of_evalValWithPrev_noDead hnd_ret hevp'
  obtain ⟨u_m, hu_m_g, hvc_ret⟩ := hc₄.coarsen.get_of_right hg_mid
  have hev_m_ret : EvalVal S₄_mid.Ω S₄_mid.ρ u_m (some hv_ret) :=
    hc₄.evalVal_of_right hvc_ret (hc₄.sym_ρ.env_rel _ _ _ hu_m_g hg_mid) hev_mid
  obtain ⟨habs_ρ, hbacks_t⟩ := post_call_target_abs hc₄ hc_n habs_mid habs_t hcoarse hids hfresh_sig hb_m hlk_back hlk_sig hbacks_m
  have habs_mid' : Ω_mid.abs = S_n_m.Ω.abs ++ mkRegionAbsList (sigAbsIds.zip fd'.regions) (fun ρ => [ρ])
      (fun ρ => projInputsBorrows ρ vs_m (fd'.params.map Prod.snd) ++ (A_out_ret₀ ρ).map (Val.applySubst sub_ret)) := by
    rw [habs_mid, hAsm]
  have hsymρ := post_call_target_symRho hc₄ hc_n hΩmid_ne habs_mid' hΩt_ret hΩt_ne habs_t hwt_m hin_m hAs_eq hout
    htr_v htr_A hu_m_g hvc_ret hev_m_ret hev_t hshr_t hsym_old
  have hevp_old : ∀ {w : Val} {hv : HLLC.Val}, EvalValWithPrev S_n_a.Ω S_n_a.ρ w (some hv) (some hv) →
      (∀ σ, w.containsSym σ = Bool.true → ¬ S_n_a.Ω.FreshSym σ) → EvalValWithPrev Ω_t ρ_t w (some hv) (some hv) :=
    fun hev hws => (hev.congr_find_and_sym (fun _ => rfl) (fun σ hc => hsym_old σ (hws σ hc))
      fun ℓ z σ hf hc => hsym_old σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)).congr_find_sym'
        hf_mono fun _ => rfl
  have hsb : ∀ σ, ¬ Ω_t.FreshSym σ → ∃ v, ρ_t.lookup? (symVar σ) = some v := by
    intro σ hnf
    have hold : ¬ S_n_a.Ω.FreshSym σ → ∃ v, ρ_t.lookup? (symVar σ) = some v := fun h =>
      hsym_old σ h ▸ hsem_na.wf.sym_bound σ h
    rcases Classical.not_not.mp hnf with ⟨id, w, hg, hc⟩ | ⟨A, hA, hcA⟩
    · by_cases hr : id = .var fd'.retVar
      · subst hr; rw [hΩt_ret] at hg; cases hg
        obtain ⟨τ, hτ⟩ := Val.exists_containsSymWithTy_of_containsSym hc
        exact let ⟨v, hv, _⟩ := hsymwt hev_t_e σ τ (.inl hτ); ⟨v, hv⟩
      · rw [hΩt_ne id hr] at hg; exact hold fun hf => hf (.inl ⟨id, w, hg, hc⟩)
    · rcases List.mem_append.mp (habs_t ▸ hA) with hA_n | hA_s
      · exact hold fun hf => hf (.inr ⟨A, hA_n, hcA⟩)
      · obtain ⟨⟨id, ρ⟩, hp, rfl⟩ := List.mem_map.mp (hAs_eq ▸ hA_s)
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcA
        rcases List.mem_append.mp hw with hw_in | hw_out
        · rw [ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (List.of_mem_zip hp).2)] at hw_in
          have := (projInputsBorrows_val_props hw_in).1 σ
          rw [Val.containsSym_iff_countSym_pos] at hcw; omega
        · obtain ⟨τ, hτ⟩ := Val.exists_containsSymWithTy_of_containsSym hcw
          exact let ⟨v, hv, _⟩ := hsymwt hev_t_e σ τ (.inr ⟨ρ, w, hw_out, hτ⟩); ⟨v, hv⟩
  have hvc : ∀ id w, Ω_t id = some w → w.isBot = Bool.false →
      ∃ hv, ρ_t.lookup? (identToHLLC id) = some hv ∧ EvalValWithPrev Ω_t ρ_t w (some hv) (some hv) := by
    intro id w hg hnb
    by_cases hr : id = .var fd'.retVar
    · subst hr; rw [hΩt_ret] at hg; cases hg
      exact ⟨hv_ret, hlk_ret_t, EvalValWithPrev.of_evalVal_some hev_t _⟩
    · rw [hΩt_ne id hr] at hg
      obtain ⟨hv, hlk, hevp⟩ := hsem_na.wf.val_coherent id w hg hnb
      exact ⟨hv, (hlk_id id hr).trans hlk, hevp_old hevp fun σ hc hf => hf (.inl ⟨id, w, hg, hc⟩)⟩
  have hwf_t : EnvState.WF { Ω := Ω_t, ρ := ρ_t } :=
    { sym_bound := hsb, abs_bound := fun A hA => let ⟨_, _, x₁, b₁, _, h, _⟩ := habs_ρ A hA; ⟨x₁, b₁, h⟩,
      no_tmp := fun idx => (hlk_tmp idx).trans (hsem_na.wf.no_tmp idx),
      wf_Ω := hwf'.wf_Ω, uniqueLoanShr := hwf'.uniqueLoanShr, loanShrClean := hwf'.loanShrClean, val_coherent := hvc }
  have hrel_t : StateRelEnv S₄_l { Ω := Ω_t, ρ := ρ_t } :=
    hrel₄_mid.trans (StateRelEnv.of_envStateCoarsen ⟨hc₄.wf_m, hwf_t, hcoarse, hsymρ, habs_ρ⟩ hg_t)
  have hmem_e : ∀ σ, (v_out.containsSym σ = Bool.true ∨ ∃ ρ₀ w, w ∈ A_out ρ₀ ∧ w.containsSym σ = Bool.true) →
      σ ∈ (v_out.expandShrLoans As).allSyms := by
    have h3 := (projOutput_expandShrLoans_props (prog := []) (sub := IdSubst.idSubst) hout hwt_ret hshr_As).2.2
    intro σ hσ
    have := h3 σ (hσ.imp (fun hv => by rwa [Val.applySubst_idSubst]) fun ⟨ρ₀, w, hw, hc⟩ =>
      ⟨ρ₀, w, List.mem_map.mpr ⟨w, hw, Val.applySubst_idSubst w⟩, hc⟩)
    rwa [Val.applySubst_idSubst] at this
  refine ⟨ρ_t, hrel_t, ⟨hrel_t.preserves_semWF (semWF_of_isConcrete_cs hS₄_l hS₄_wf), fun id w hg hnb => ?_⟩,
    hlk_id, hlk_ret_t, hlk_sym, hlk_back, hbacks_t, hsym_old, hev_t, hev_t_e, hbe, fun σ hσ => (hfresh_e σ hσ).1, hmem_e⟩
  by_cases hr : id = .var fd'.retVar
  · subst hr; rw [hΩt_ret] at hg; cases hg
    exact ⟨hv_ret, hlk_ret_t, by rw [(projOutput_ty_and_loans hout).2.1]; exact hwt_ret⟩
  · rw [hΩt_ne id hr] at hg
    obtain ⟨hv, hlk, hwt⟩ := hsem_na.env_wt id w hg hnb
    exact ⟨hv, (hlk_id id hr).trans hlk, hwt⟩

private theorem popReturn_hllc_refresh {prog_hllc : HLLC.Prog} {S_n_a : EnvState} {As : List RegionAbs}
    {Ω_c Ω'_r : State} {ρ_in ρ_eval ρ_t : HLLCEnv} {retVar : Var} {dest : Place}
    {v_out v_p : Val} {h : Hole} {u : Unnamed} {hv_ret : HLLC.Val}
    (hsem_na : S_n_a.TypedSemWF prog_hllc) (hsym_c : SymProjConsistent Ω_c S_n_a.Ω)
    (hnone : S_n_a.Ω (.var retVar) = none) (hvalid : v_out.canTakeMutBor = Bool.true)
    (hres : ResolvePlace (S_n_a.Ω.pushAbsList As) .mut dest h)
    (hupd : (S_n_a.Ω.pushAbsList As).update h v_out = some Ω'_r)
    (hu_abs : (S_n_a.Ω.pushAbsList As).UniqueLoanShr)
    (hf_eq : ∀ ℓ, (Ω'_r.set (.unnamed u) v_p).findSharedLoanVal? ℓ = (S_n_a.Ω.pushAbsList As).findSharedLoanVal? ℓ)
    (hsym_old : ∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_t.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ))
    (hev_t : EvalVal ((S_n_a.Ω.pushAbsList As).set (.var retVar) v_out) ρ_t v_out (some hv_ret))
    (hid_in : ∀ x, x ≠ retVar → ρ_in.lookup? (progVar x) = S_n_a.ρ.lookup? (progVar x))
    (hin_ret : ρ_in.lookup? (progVar retVar) = none)
    (hsym_in : ∀ σ, ρ_in.lookup? (symVar σ) = ρ_t.lookup? (symVar σ))
    (hid_eval : ∀ x, ρ_eval.lookup? (progVar x) = S_n_a.ρ.lookup? (progVar x))
    (hsym_eval : ∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ))
    (htmp_eval : ρ_eval.lookup? (tmpVar 0) = some hv_ret) :
    ∃ m_out hv_root, HLLC.StepEval prog_hllc m_out ((translatePlaceUpdate Ω_c dest (.var (tmpVar 0))).substMany ρ_eval) (.val hv_root) ∧
      RefreshIdentEnv (Ω'_r.set (.unnamed u) v_p) (.var dest.rootVar) ρ_in (ρ_in.set (progVar dest.rootVar) hv_root) := by
  have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
  have hres_n : ResolvePlace S_n_a.Ω .mut dest h := resolvePlace_of_pushAbsList_ne_imm (by decide) hres
  have hupd' := update_pushAbsList_of_insideAbs_false As hnotAbs (Ω := S_n_a.Ω) (v := v_out)
  rw [hupd] at hupd'
  obtain ⟨Ω'_n, hupd_n, heq⟩ := Option.map_eq_some_iff.mp hupd'.symm
  have hroot_ne : dest.rootVar ≠ retVar := hres_n.rootVar_ne_of_var_none hnone
  obtain ⟨ρ_pre, hpre_id, hpre_sym, hpre_root⟩ : ∃ ρ_pre : HLLCEnv,
      (∀ x, ρ_pre.lookup? (progVar x) = S_n_a.ρ.lookup? (progVar x)) ∧
      (∀ σ, ρ_pre.lookup? (symVar σ) = ρ_in.lookup? (symVar σ)) ∧
      ρ_pre.lookup? (progVar dest.rootVar) = ρ_in.lookup? (progVar dest.rootVar) := by
    cases hg : S_n_a.ρ.lookup? (progVar retVar) with
    | none =>
      refine ⟨ρ_in, fun x => ?_, fun _ => rfl, rfl⟩
      by_cases hx : x = retVar
      · subst hx; exact hin_ret.trans hg.symm
      · exact hid_in x hx
    | some g =>
      refine ⟨ρ_in.set (progVar retVar) g, fun x => ?_, fun σ => ?_, ?_⟩
      · by_cases hx : x = retVar
        · subst hx; simp [hg]
        · simp only [HLLCEnv.lookup?_set, mt progVar_inj.mp hx, ↓reduceIte]; exact hid_in x hx
      · simp only [HLLCEnv.lookup?_set, (progVar_ne_symVar _ σ).symm, ↓reduceIte]
      · simp only [HLLCEnv.lookup?_set, mt progVar_inj.mp hroot_ne, ↓reduceIte]
  have hsym_pre : ∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_pre.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ) :=
    fun σ hnf => (hpre_sym σ).trans ((hsym_in σ).trans (hsym_old σ hnf))
  have hf_abs : ∀ ℓ, S_n_a.Ω.containsBorrowShrRes ℓ →
      (S_n_a.Ω.pushAbsList As).findSharedLoanVal? ℓ = S_n_a.Ω.findSharedLoanVal? ℓ := by
    intro ℓ hbor
    obtain ⟨z, hz⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hsem_na.wf.uniqueLoanShr ℓ)
      (hsem_na.wf.wf_Ω.borrowShrResHasLoan ℓ hbor)
    rw [hz]
    rcases (State.findSharedLoanVal?_eq_some_iff (hsem_na.wf.uniqueLoanShr ℓ)).mp hz with ⟨id, w', hid, hw'⟩ | ⟨A, hA, w', hw', hf'⟩
    · exact (State.findSharedLoanVal?_eq_some_iff (hu_abs ℓ)).mpr (.inl ⟨id, w', hid, hw'⟩)
    · exact (State.findSharedLoanVal?_eq_some_iff (hu_abs ℓ)).mpr (.inr ⟨A, List.mem_append_left _ hA, w', hw', hf'⟩)
  have hshr : SharedLoansEvalPreserved S_n_a { Ω := Ω'_r.set (.unnamed u) v_p, ρ := ρ_pre } :=
    SharedLoansEvalPreserved.of_findSharedLoanVal?_eq hsym_pre fun ℓ hbor => (hf_eq ℓ).trans (hf_abs ℓ hbor)
  have hno_shr_out : ∀ ℓ, v_out.containsLoanShr ℓ = Bool.false := fun ℓ =>
    Val.containsLoanShr_false_of_canEndMutBor ℓ (Val.canEndMutBor_of_canTakeMutBor hvalid)
  have hw_ev : EvalValWithPrev (Ω'_r.set (.unnamed u) v_p) ρ_pre v_out (evalHolePrev? S_n_a.ρ h) (some hv_ret) :=
    EvalValWithPrev.of_evalVal_some ((hev_t.congr_findSharedLoanVal?_eq fun ℓ => (hf_eq ℓ).trans
      (State.findSharedLoanVal?_set_fresh_of_countLoanShr_zero hu_abs hnone hno_shr_out ℓ).symm).congr_sym_all
      fun σ => (hpre_sym σ).trans (hsym_in σ)) _
  obtain ⟨m_out, v_root, hv_root, hg_root, hnb_root, hs_upd, hevp_root⟩ :=
    translatePlaceUpdate_stepEval_of_symProjConsistent prog_hllc hsem_na.wf hsym_c hid_eval hsym_eval hshr hpre_id hsym_pre
      hres_n (by decide) (Val.isBot_false_of_canTakeMutBor hvalid) hupd_n
      (by rw [Expr.substMany_var_of_lookup?_some htmp_eval]; exact .val 0 hv_ret) hw_ev
  have hg_fin : (Ω'_r.set (.unnamed u) v_p) (.var dest.rootVar) = some v_root := by
    rw [State.set_ne _ _ (by nofun), ← heq, State.pushAbsList_apply]; exact hg_root
  rw [hpre_root] at hevp_root
  exact ⟨m_out, hv_root, hs_upd, RefreshIdentEnv.active hg_fin hnb_root (hevp_root.congr_sym_all fun σ => (hpre_sym σ).symm)⟩

private theorem erase_retVar_typedSemWF {prog_hllc : HLLC.Prog} {Ω_abs : State} {ρ_t : HLLCEnv}
    {retVar : Var} {v_out : Val}
    (hsem_t : ({ Ω := Ω_abs.set (.var retVar) v_out, ρ := ρ_t } : EnvState).TypedSemWF prog_hllc)
    (hnone : Ω_abs (.var retVar) = none)
    (hS_er : EnvState.WF { Ω := Ω_abs, ρ := ρ_t.erase (progVar retVar) }) :
    ({ Ω := Ω_abs, ρ := ρ_t.erase (progVar retVar) } : EnvState).TypedSemWF prog_hllc := by
  have hset : ∀ id w, Ω_abs id = some w → (Ω_abs.set (.var retVar) v_out) id = some w := fun id w hg => by
    rw [State.set_ne _ _ (fun he => by subst he; rw [hnone] at hg; cases hg)]; exact hg
  refine ⟨⟨hS_er, fun σ τ hc => ?_, fun A hA => ?_⟩, fun id w hg hnb => ?_⟩
  · obtain ⟨hv, hlk, hwt⟩ := hsem_t.sym_wt σ τ (by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨A, hA, v, hv, hc⟩
      · exact .inl ⟨id, v, hset id v hg, hv⟩
      · exact .inr ⟨A, hA, v, hv, hc⟩)
    exact ⟨hv, (HLLCEnv.lookup?_erase_of_ne _ (progVar_ne_symVar _ σ).symm).trans hlk, hwt⟩
  · obtain ⟨f, hlk, hf⟩ := hsem_t.abs_wt A hA
    exact ⟨f, (HLLCEnv.lookup?_erase_of_ne _ (progVar_ne_backVar _ _).symm).trans hlk, hf⟩
  · have hne : id ≠ .var retVar := fun he => by subst he; rw [hnone] at hg; cases hg
    obtain ⟨hv, hlk, hwt⟩ := hsem_t.env_wt id w (hset id w hg) hnb
    exact ⟨hv, (HLLCEnv.lookup?_erase_of_ne _ fun he => hne (identToHLLC_inj.mp he)).trans hlk, hwt⟩

private theorem evalHoleOrVal_some_of_overwrite {Ω : State} {ρ : HLLCEnv} {dest : Place} {h : Hole}
    {v_p : Val} {hv_p : HLLC.Val}
    (hS : EnvState.WF { Ω := Ω, ρ := ρ }) (hres : ResolvePlace Ω .mut dest h) (hlook : Ω.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hnb : v_p.isBot = Bool.false)
    (hep : evalHolePrev? ρ h = some hv_p) (hevp : EvalValWithPrev Ω ρ v_p (some hv_p) (some hv_p)) :
    EvalHoleOrVal Ω ρ h v_p (some hv_p) := by
  obtain ⟨hv_p?, heval_vp⟩ := hS.exists_evalHoleOrVal (v := v_p) h (fun _ hc => containsBorrowShrRes_of_lookup hlook hc)
  have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
  suffices hv_p? = some hv_p by rw [this] at heval_vp; exact heval_vp
  cases heval_vp with
  | someHole _ hev => rw [hep] at hev; exact hev.det hevp
  | noneHole hnone _ =>
    obtain ⟨_, _⟩ := holeToExprHLLC_ne_none hnotAbs
    dsimp [holeToExprStateHLLC] at hnone; rw [hlook, Option.map_some] at hnone
    cases v_p with
    | borrowMut _ w => cases w <;> simp_all [Val.stripLoans]
    | _ => simp_all [Val.canOverwriteInAssign, Val.hasOuterLoan, Val.isBot, Val.stripLoans]

private theorem popReturn_hllc {prog_hllc : HLLC.Prog} {S₄_l S_n_a : EnvState} {As : List RegionAbs}
    {Ω_c Ω'_r : State} {ρ_t ρ_eval : HLLCEnv} {retVar : Var} {retTy : Ty} {dest : Place}
    {v_out v_p : Val} {h : Hole} {u : Unnamed} {hv_ret hv_p : HLLC.Val}
    (hS₄_l : S₄_l.isConcrete) (hS₄_wf : S₄_l.WF)
    (hrel_t : StateRelEnv S₄_l { Ω := (S_n_a.Ω.pushAbsList As).set (.var retVar) v_out, ρ := ρ_t })
    (hsem_t : ({ Ω := (S_n_a.Ω.pushAbsList As).set (.var retVar) v_out, ρ := ρ_t } : EnvState).TypedSemWF prog_hllc)
    (hsem_na : S_n_a.TypedSemWF prog_hllc) (hsym_c : SymProjConsistent Ω_c S_n_a.Ω)
    (hnone : S_n_a.Ω (.var retVar) = none) (hvalid : v_out.canTakeMutBor = Bool.true)
    (hsize_ret : v_out.sizeof = retTy.sizeof) (hnd_out : v_out.hasNoDeadLeaves = Bool.true)
    (hres : ResolvePlace (S_n_a.Ω.pushAbsList As) .mut dest h) (hlook : (S_n_a.Ω.pushAbsList As).lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : (S_n_a.Ω.pushAbsList As).update h v_out = some Ω'_r)
    (hfresh : Ω'_r (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty)
    (hty_eq : (v_p.isBot = Bool.false ∨ ∀ x, h ≠ .id x) → eraseTySharp v_out.ty = eraseTySharp v_p.ty)
    (hlk_id : ∀ id, id ≠ .var retVar → ρ_t.lookup? (identToHLLC id) = S_n_a.ρ.lookup? (identToHLLC id))
    (hsym_old : ∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_t.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ))
    (hev_t : EvalVal ((S_n_a.Ω.pushAbsList As).set (.var retVar) v_out) ρ_t v_out (some hv_ret))
    (hp_ev : v_p.isBot = Bool.false →
      evalHolePrev? S_n_a.ρ h = some hv_p ∧ EvalValWithPrev S_n_a.Ω S_n_a.ρ v_p (some hv_p) (some hv_p))
    (hid_eval : ∀ x, ρ_eval.lookup? (progVar x) = S_n_a.ρ.lookup? (progVar x))
    (hsym_eval : ∀ σ, ¬ S_n_a.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S_n_a.ρ.lookup? (symVar σ))
    (htmp_eval : ρ_eval.lookup? (tmpVar 0) = some hv_ret) :
    ∃ S₅_l ρ₅ m_out hv_root, PopReturnEnv .llbcPlus S₄_l retVar retTy dest S₅_l ∧
      StateRelEnv S₅_l { Ω := Ω'_r.set (.unnamed u) v_p, ρ := ρ₅ } ∧
      ({ Ω := Ω'_r.set (.unnamed u) v_p, ρ := ρ₅ } : EnvState).TypedSemWF prog_hllc ∧
      HLLC.StepEval prog_hllc m_out ((translatePlaceUpdate Ω_c dest (.var (tmpVar 0))).substMany ρ_eval) (.val hv_root) ∧
      ρ₅.lookup? (progVar dest.rootVar) = some hv_root ∧
      (∀ id, id ≠ .var dest.rootVar → id ≠ .var retVar → id ≠ .unnamed u →
        ρ₅.lookup? (identToHLLC id) = ρ_t.lookup? (identToHLLC id)) ∧
      (v_p.isBot = Bool.true → ρ₅.lookup? (anonVar u) = ρ_t.lookup? (anonVar u)) ∧
      (v_p.isBot = Bool.false → ρ₅.lookup? (anonVar u) = some hv_p) ∧
      (∀ σ, ρ₅.lookup? (symVar σ) = ρ_t.lookup? (symVar σ)) ∧
      (∀ b, ρ₅.lookup? (backVar b) = ρ_t.lookup? (backVar b)) := by
  let Ω_abs := S_n_a.Ω.pushAbsList As
  let S₀_r : EnvState := { Ω := Ω_abs.set (.var retVar) v_out, ρ := ρ_t }
  have hS₀_r : S₀_r.WF := hsem_t.wf
  let Ω₁_r := S₀_r.Ω.set (.var retVar) (.bot retTy)
  let ρ_er := ρ_t.erase (progVar retVar)
  have hnone_abs : Ω_abs (.var retVar) = none := hnone
  have hmove_r : EvalOpEnv .llbcPlus S₀_r (.move (.var retVar retTy)) v_out (S₀_r.stepTo Ω₁_r ρ_t) :=
    .move (.base (by simp [S₀_r, State.inDom])) (State.set_self Ω_abs (.var retVar) v_out) hvalid rfl hsize_ret
  obtain ⟨hS₁_r, _⟩ := hmove_r.evalVal_some hS₀_r
  have herase_eq : Ω₁_r.erase (.var retVar) = Ω_abs := by
    rw [State.erase_set_self, State.erase_set_of_none hnone_abs]
  have hS_er : EnvState.WF { Ω := Ω_abs, ρ := ρ_er } := by
    simpa [EnvState.stepTo, herase_eq, ρ_er] using
      hS₁_r.erase_var_bot (State.set_self S₀_r.Ω (.var retVar) (.bot retTy))
  have hfresh₁ : Ω₁_r (.unnamed u) = none := by
    rw [State.set_ne _ _ (fun hc => Ident.noConfusion hc), State.set_ne _ _ (fun hc => Ident.noConfusion hc)]
    exact State.update_eq_none_of_eq_none hupd hfresh
  have hret_set : (Ω₁_r.set (.unnamed u) v_out) (.var retVar) = some (.bot retTy) := by
    rw [State.set_ne _ _ (fun hc => Ident.noConfusion hc)]; exact State.set_self ..
  have hwf₁ : (Ω_abs.set (.unnamed u) v_out).WF := by
    have hw := ((EvalOp.preserves_wf hS₀_r.wf_Ω hmove_r.toEvalOp).2 (.unnamed u) hfresh₁).erase
      (.var retVar) (fun w hw _ => by dsimp only [EnvState.stepTo] at hw; rw [hret_set] at hw; cases hw; exact ⟨rfl, rfl⟩)
    dsimp only [EnvState.stepTo] at hw
    rwa [State.erase_set_comm _ _ (fun hc => Ident.noConfusion hc), herase_eq] at hw
  have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
  have hnotShr := hres.insideSharedValue_false_of_ne_imm (by decide)
  have hno_shr := (EvalRval.op hmove_r.toEvalOp).no_loanShr_and_clean.1
  have hWF_fin : (Ω'_r.set (.unnamed u) v_p).WF :=
    State.WF.of_assign_write hwf₁ hlook hupd hfresh (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres)) hnotAbs hnotShr
  obtain ⟨hu_fin, _, hf_eq⟩ := assign_write_loanShr hS_er.wf_Ω.allUniqueAbs hS_er.uniqueLoanShr hS_er.loanShrClean
    hlook hupd hfresh hnotShr (fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr ℓ))
    (Val.badLoanShrClean_eq_zero_of_no_loanShr hno_shr)
  have hroot_ne : dest.rootVar ≠ retVar := (resolvePlace_of_pushAbsList_ne_imm (by decide) hres).rootVar_ne_of_var_none hnone
  have her_id : ∀ id, id ≠ .var retVar → ρ_er.lookup? (identToHLLC id) = ρ_t.lookup? (identToHLLC id) :=
    fun id hne => HLLCEnv.lookup?_erase_of_ne _ fun he => hne (identToHLLC_inj.mp he)
  have her_sym : ∀ σ, ρ_er.lookup? (symVar σ) = ρ_t.lookup? (symVar σ) :=
    fun σ => HLLCEnv.lookup?_erase_of_ne _ (progVar_ne_symVar _ σ).symm
  have her_back : ∀ b, ρ_er.lookup? (backVar b) = ρ_t.lookup? (backVar b) :=
    fun b => HLLCEnv.lookup?_erase_of_ne _ (progVar_ne_backVar _ b).symm
  have hlook_n : S_n_a.Ω.lookup h = some v_p := by
    rw [← lookup_pushAbsList_of_insideAbs_false As hnotAbs]; exact hlook
  have hf_mono_abs : ∀ ℓ w, S_n_a.Ω.findSharedLoanVal? ℓ = some w → Ω_abs.findSharedLoanVal? ℓ = some w := by
    intro ℓ w hf
    rcases (State.findSharedLoanVal?_eq_some_iff (hsem_na.wf.uniqueLoanShr ℓ)).mp hf with ⟨id, w', hid, hw'⟩ | ⟨A, hA, w', hw', hf'⟩
    · exact (State.findSharedLoanVal?_eq_some_iff (hS_er.uniqueLoanShr ℓ)).mpr (.inl ⟨id, w', hid, hw'⟩)
    · exact (State.findSharedLoanVal?_eq_some_iff (hS_er.uniqueLoanShr ℓ)).mpr (.inr ⟨A, List.mem_append_left _ hA, w', hw', hf'⟩)
  have hev_hole : v_p.isBot = Bool.false → EvalHoleOrVal Ω_abs ρ_er h v_p (some hv_p) := fun hnb => by
    obtain ⟨hep, hevp⟩ := hp_ev hnb
    have hroot : ∀ id, h.root = .id id → id = .var dest.rootVar := by
      have h1 := ((resolvePlace_of_pushAbsList_ne_imm (by decide) hres).rootIdent?_of_ne_imm (by decide)).1
      have haux : ∀ (h : Hole) {id : Ident}, h.root = .id id → h.rootIdent? = some id := by
        intro h id hr; induction h with
        | id _ => cases hr; rfl
        | abs _ _ => cases hr
        | step h' _ ih => exact ih (by simpa [Hole.root] using hr)
      intro id hr; exact Option.some.inj ((haux h hr).symm.trans h1)
    have hep' : evalHolePrev? ρ_er h = some hv_p := by
      rw [← hep]; exact evalHolePrev?_congr_root fun id hid => by
        rw [hroot id hid]
        exact (her_id _ (by simpa using hroot_ne)).trans (hlk_id _ (by simpa using hroot_ne))
    refine evalHoleOrVal_some_of_overwrite hS_er hres hlook hoverwrite hnb hep' ?_
    refine (hevp.congr_find_and_sym (fun _ => rfl) (fun σ hc => ?_) (fun ℓ z σ hf hc => ?_)).congr_find_sym' hf_mono_abs fun _ => rfl
    · exact (her_sym σ).trans (hsym_old σ fun hf => hf (EnvState.containsSym_of_lookup hlook_n hc))
    · exact (her_sym σ).trans (hsym_old σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc))
  obtain ⟨ρ_in, hw_in, hin_id, hin_ret, hin_anon_t, hin_anon_f, hin_sym, hin_back⟩ : ∃ ρ_in : HLLCEnv,
      (∀ ρ', RefreshIdentEnv (Ω'_r.set (.unnamed u) v_p) (.var dest.rootVar) ρ_in ρ' →
        ApplyAssignWriteEnv Ω_abs Ω'_r dest h v_p u ρ_er ρ') ∧
      (∀ id, id ≠ .var retVar → id ≠ .unnamed u → ρ_in.lookup? (identToHLLC id) = ρ_t.lookup? (identToHLLC id)) ∧
      ρ_in.lookup? (progVar retVar) = none ∧
      (v_p.isBot = Bool.true → ρ_in.lookup? (anonVar u) = ρ_t.lookup? (anonVar u)) ∧
      (v_p.isBot = Bool.false → ρ_in.lookup? (anonVar u) = some hv_p) ∧
      (∀ σ, ρ_in.lookup? (symVar σ) = ρ_t.lookup? (symVar σ)) ∧
      (∀ b, ρ_in.lookup? (backVar b) = ρ_t.lookup? (backVar b)) := by
    have her_ret : ρ_er.lookup? (progVar retVar) = none := by simp [ρ_er, HLLCEnv.lookup?_erase]
    cases hb : v_p.isBot with
    | true =>
      exact ⟨ρ_er, fun _ href => .isBot hb href, fun id hne _ => her_id id hne, her_ret,
        fun _ => her_id (.unnamed u) (by nofun), (fun h => nomatch h), her_sym, her_back⟩
    | false =>
      refine ⟨ρ_er.set (anonVar u) hv_p, fun _ href => .notBot hb (hev_hole hb) href, fun id hne hnu => ?_, ?_,
        (fun h => nomatch h), fun _ => (by simp), fun σ => ?_, fun b => ?_⟩
      · simp only [HLLCEnv.lookup?_set, show identToHLLC id ≠ anonVar u from fun he => hnu (identToHLLC_inj.mp he), ↓reduceIte]
        exact her_id id hne
      · simp only [HLLCEnv.lookup?_set, progVar_ne_anonVar _ u, ↓reduceIte]; exact her_ret
      · simp only [HLLCEnv.lookup?_set, (anonVar_ne_symVar u σ).symm, ↓reduceIte]; exact her_sym σ
      · simp only [HLLCEnv.lookup?_set, (anonVar_ne_backVar u b).symm, ↓reduceIte]; exact her_back b
  obtain ⟨m_out, hv_root, hs_upd, href⟩ := popReturn_hllc_refresh hsem_na hsym_c hnone hvalid hres hupd
    hS_er.uniqueLoanShr hf_eq hsym_old hev_t
    (fun x hx => (hin_id (.var x) (fun he => hx (Ident.var.inj he)) (by nofun)).trans (hlk_id (.var x) (fun he => hx (Ident.var.inj he))))
    hin_ret hin_sym hid_eval hsym_eval htmp_eval
  have hwrite := hw_in _ href
  have hpop_r : PopReturnEnv .llbcPlus S₀_r retVar retTy dest
      { Ω := Ω'_r.set (.unnamed u) v_p, ρ := ρ_in.set (progVar dest.rootVar) hv_root } := by
    refine PopReturnEnv.mk (h := h) hmove_r ?_ ?_ hoverwrite ?_ hfresh ?_ hsize_p hsize_v hty_bor
    · simpa [EnvState.stepTo, herase_eq] using hres
    · simpa [EnvState.stepTo, herase_eq] using hlook
    · simpa [EnvState.stepTo, herase_eq] using hupd
    · simpa [EnvState.stepTo, herase_eq, ρ_er] using hwrite
  obtain ⟨S₅_l, hpop_l, hrel₅⟩ := PopReturnEnv.preserves_rel hS₄_wf hrel_t hpop_r
  have hsem₅ := hrel₅.preserves_semWF (prog_hllc := prog_hllc)
    (semWF_of_isConcrete_cs (hpop_l.to_llbc_of_isConcrete hS₄_l).1 (hpop_l.preserves_wf hS₄_wf))
  have henv₅ := overwrite_and_save_envWT (S' := { Ω := Ω_abs, ρ := ρ_er })
    (erase_retVar_typedSemWF hsem_t hnone_abs hS_er) hsem₅ hres hlook hoverwrite hupd hnd_out hty_eq hwrite
  refine ⟨S₅_l, _, m_out, hv_root, hpop_l, hrel₅, ⟨hsem₅, henv₅⟩, hs_upd, by simp, fun id hr hne hnu => ?_,
    fun hb => ?_, fun hb => ?_, fun σ => ?_, fun b => ?_⟩
  · simp only [HLLCEnv.lookup?_set, show identToHLLC id ≠ progVar dest.rootVar from fun he => hr (identToHLLC_inj.mp he), ↓reduceIte]
    exact hin_id id hne hnu
  · simp only [HLLCEnv.lookup?_set, (progVar_ne_anonVar _ u).symm, ↓reduceIte]; exact hin_anon_t hb
  · simp only [HLLCEnv.lookup?_set, (progVar_ne_anonVar _ u).symm, ↓reduceIte]; exact hin_anon_f hb
  · simp only [HLLCEnv.lookup?_set, (progVar_ne_symVar _ σ).symm, ↓reduceIte]; exact hin_sym σ
  · simp only [HLLCEnv.lookup?_set, (progVar_ne_backVar _ b).symm, ↓reduceIte]; exact hin_back b

@[simp] private theorem idSubst_absId_cs (a : AbsId) : IdSubst.idSubst.absId a = a := rfl
@[simp] private theorem idSubst_var_cs (x : Var) : IdSubst.idSubst.var x = x := rfl
@[simp] private theorem idSubst_unnamed_cs (u : Unnamed) : IdSubst.idSubst.unnamed u = u := rfl

private theorem post_call_final_typedEvalEquiv {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd_h ∈ prog_hllc, (∀ p ∈ fd_h.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd_h.retTy = Bool.true)
    {Ω₅ Ω_old : State} {ρ₅ ρ_a : HLLCEnv} {dest : Place} {fd : FunDecl} {As : List RegionAbs}
    {v_out v_p : Val} {u : Unnamed} {hv_p hv_ret hv_root : HLLC.Val} {bs₀ : List HLLC.Val}
    {retVar : Var} {k_e : HLLC.Expr} {τ_out : HLLC.Ty}
    (hsem₅ : ({ Ω := Ω₅, ρ := ρ₅ } : EnvState).TypedSemWF prog_hllc)
    (hk_synth : SynthCont k_e) (hk_wt : ContWellTyped prog_hllc Ω₅ k_e τ_out)
    (hΩ₅_ret : Ω₅ (.var retVar) = none) (hΩ₅_u : Ω₅ (.unnamed u) = some v_p)
    (habs₅ : Ω₅.abs = Ω_old.abs ++ As) (hnot_sig : ∀ A ∈ Ω_old.abs, A.absId ∉ As.map RegionAbs.absId)
    (hnodup_As : (As.map RegionAbs.absId).Nodup)
    (hlen_bs : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.true → As.length = bs₀.length)
    (hroot₅ : ρ₅.lookup? (progVar dest.rootVar) = some hv_root)
    (hid₅ : ∀ id, id ≠ .var dest.rootVar → id ≠ .unnamed u → id ≠ .var retVar →
      ρ₅.lookup? (identToHLLC id) = ρ_a.lookup? (identToHLLC id))
    (hanon₅ : v_p.isBot = Bool.false → ρ₅.lookup? (anonVar u) = some hv_p)
    (hbe : ValBindExact (v_out.expandShrLoans As) hv_ret)
    (hev₅ : ∃ Ω', EvalVal Ω' ρ₅ (v_out.expandShrLoans As) (some hv_ret))
    (hsym_old₅ : ∀ σ, σ ∉ (v_out.expandShrLoans As).allSyms → ¬ Ω₅.FreshSym σ →
      ρ₅.lookup? (symVar σ) = ρ_a.lookup? (symVar σ))
    (hback_old₅ : ∀ b, b ∉ As.map RegionAbs.absId → ρ₅.lookup? (backVar b) = ρ_a.lookup? (backVar b))
    (hbacks₅ : List.Forall₂ (fun A g => ∃ f, ρ₅.lookup? (backVar A.absId) = some f ∧ TypedProgValRel prog_hllc A.backFnTy f g)
      As (callPostBackClosures fd As bs₀)) :
    TypedEvalEquiv prog_hllc τ_out (k_e.substMany ρ₅)
      (k_e.substMany (applyCallSymbolicPostEnv IdSubst.idSubst dest fd As v_out v_p u hv_p hv_ret hv_root bs₀ ρ_a)) := by
  refine typedEvalEquiv_of_synthCont hprog hprog_fo (S₀ := { Ω := Ω₅, ρ := ρ₅ })
    (S₁ := { Ω := Ω₅, ρ := applyCallSymbolicPostEnv IdSubst.idSubst dest fd As v_out v_p u hv_p hv_ret hv_root bs₀ ρ_a })
    hsem₅.toSemWF rfl hk_synth hk_wt (fun id w hg hnb => ?_) (fun σ τ_s hc => ?_) (fun A hA => ?_)
  · obtain ⟨hv, hlk, hwt⟩ := hsem₅.env_wt id w hg hnb
    dsimp only at hg hlk ⊢
    refine ⟨hv, hlk, ?_, valHasType_weaken_noFn_cs hwt (eraseTySharp_hasNoFn w.ty)⟩
    by_cases hr : id = .var dest.rootVar
    · subst hr; simp only [identToHLLC] at hlk ⊢; rw [hroot₅] at hlk; cases hlk
      exact lookup?_applyCallSymbolicPostEnv_progVar_self IdSubst.idSubst dest fd As v_out v_p u hv_p hv_ret hv_root bs₀ ρ_a
    · by_cases hu : id = .unnamed u
      · subst hu; simp only [identToHLLC] at hlk ⊢; rw [hΩ₅_u] at hg; cases hg; rw [hanon₅ hnb] at hlk; cases hlk
        exact lookup?_applyCallSymbolicPostEnv_anonVar_self IdSubst.idSubst dest fd As v_out v_p u hv_p hv_ret hv_root bs₀ ρ_a hnb
      · have hret : id ≠ .var retVar := fun he => by subst he; rw [hΩ₅_ret] at hg; cases hg
        refine Eq.trans ?_ ((hid₅ id hr hu hret).symm.trans hlk)
        cases id with
        | var x =>
          exact lookup?_applyCallSymbolicPostEnv_progVar_ne IdSubst.idSubst dest fd As v_out v_p u hv_p hv_ret hv_root bs₀ ρ_a
            (fun he => hr (congrArg Ident.var he))
        | unnamed u' =>
          exact lookup?_applyCallSymbolicPostEnv_anonVar_other IdSubst.idSubst dest fd As v_out v_p u hv_p hv_ret hv_root bs₀ ρ_a
            (.inr fun he => hu (congrArg Ident.unnamed he))
  · obtain ⟨hv, hlk, _⟩ := hsem₅.sym_wt σ τ_s hc
    refine ⟨hv, hlk, ?_⟩
    rw [lookup?_applyCallSymbolicPostEnv_symVar, applyCallSymbolicSymsEnv, Val.applySubst_idSubst]
    by_cases hm : σ ∈ (v_out.expandShrLoans As).allSyms
    · obtain ⟨Ω', hev₅'⟩ := hev₅
      rw [(hbe.lookup?_bindValSymsEnv_sym hev₅' _ σ).1 hm]; exact hlk
    · rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ' hσ' he => hm (by rw [symVar_inj.mp he]; exact hσ'),
        lookup?_applyCallSymbolicArgsEnv_of_ne_anonVar _ _ _ _ _ fun u' => (anonVar_ne_symVar u' σ).symm,
        ← hsym_old₅ σ hm fun hf => hf (State.containsSym_of_containsSymWithTy hc)]
      exact hlk
  · obtain ⟨f, hlk, hf⟩ := hsem₅.abs_wt A hA
    rw [habs₅] at hA
    rcases List.mem_append.mp hA with hA_old | hA_new
    · refine ⟨f, f, hlk, ?_, typedProgValRel_refl_of_closureSemWF hf⟩
      rw [lookup?_applyCallSymbolicPostEnv_backVar_not_mem _ _ _ _ _ _ _ _ _ _ _ _
        (fun B hB he => hnot_sig A hA_old (by rw [← he]; exact List.mem_map_of_mem hB)), ← hback_old₅ _ (hnot_sig A hA_old)]
      exact hlk
    · have hpost := lookup?_applyCallSymbolicPostEnv_backVar_forall₂ IdSubst.idSubst dest fd As v_out v_p u hv_p hv_ret hv_root bs₀ ρ_a
        (by simpa [List.map_map, Function.comp_def] using
          nodup_map_of_injective (f := backVar) (fun _ _ h => backVar_inj.mp h) hnodup_As) hlen_bs
      obtain ⟨g, _, ⟨f', hf', hr⟩, hg⟩ := forall₂_left_mem (forall₂_and_of hbacks₅ hpost) hA_new
      rw [hlk] at hf'; cases hf'
      exact ⟨f, g, hlk, hg, hr⟩

private theorem projInputBorrows_activeBorrowsMut_nil (ρ : RegionVar) {v : Val} {τ : Ty}
    (hτ : τ.hasMutBorrows = Bool.false) : ∀ w ∈ projInputBorrows ρ v τ, w.activeBorrowsMutTyped = [] := by
  induction τ generalizing v with
  | bool | int | unit | sum _ _ => cases v <;> simp [projInputBorrows]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hτ
    cases v <;> simp only [projInputBorrows, List.not_mem_nil, false_implies, implies_true]
    intro w hw; rcases List.mem_append.mp hw with h | h; exact ih₀ hτ.1 w h; exact ih₁ hτ.2 w h
  | ref ρ' τ₀ _ =>
    cases v <;> simp only [projInputBorrows, List.not_mem_nil, false_implies, implies_true]
    intro w hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw; rfl
    · cases hw
  | refMut _ _ _ => simp [Ty.hasMutBorrows] at hτ

private theorem projInputsBorrows_activeBorrowsMut_nil (ρ : RegionVar) : ∀ {vs : List Val} {τs : List Ty},
    (∀ τ ∈ τs, τ.hasMutBorrows = Bool.false) → ∀ w ∈ projInputsBorrows ρ vs τs, w.activeBorrowsMutTyped = []
  | v :: vs, τ :: τs, hτs, w, hw => by
    simp only [projInputsBorrows] at hw
    rcases List.mem_append.mp hw with h | h
    · exact projInputBorrows_activeBorrowsMut_nil ρ (hτs τ List.mem_cons_self) w h
    · exact projInputsBorrows_activeBorrowsMut_nil ρ (fun τ' hτ' => hτs τ' (List.mem_cons_of_mem _ hτ')) w h
  | [], _, _, _, hw => by simp [projInputsBorrows] at hw
  | _ :: _, [], _, _, hw => by simp [projInputsBorrows] at hw

private theorem ProjOutput.applySubst_hasNoDeadLeaves {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (sub : IdSubst) (h : ProjOutput Ω τ v A) : (v.applySubst sub).hasNoDeadLeaves = Bool.true := by
  induction h with
  | symbolic _ _ | shared _ _ _ | «mut» _ _ _ => rfl
  | pair _ _ _ iha ihb => simp [Val.applySubst, Val.hasNoDeadLeaves, iha, ihb]

private theorem Val.notBotOrLoanMut_of_canOverwrite {v : Val} (hov : v.canOverwriteInAssign = Bool.true)
    (hnb : v.isBot = Bool.false) : v.notBotOrLoanMut = Bool.true := by
  cases v <;> simp_all [Val.canOverwriteInAssign, Val.hasOuterLoan, Val.isBot, Val.notBotOrLoanMut]

private theorem post_call_sym_old {Ω_n Ω_m Ω'_r : State} {As : List RegionAbs} {regions : List RegionVar}
    {sigAbsIds : List AbsId} {A_in A_out : RegionVar → List Val} {vs_m : List Val} {paramTys : List Ty}
    {v_out v_p : Val} {h : Hole} {u : Unnamed} {σ : SymId}
    (hupd : (Ω_n.pushAbsList As).update h v_out = some Ω'_r) (hlook : (Ω_n.pushAbsList As).lookup h = some v_p)
    (hmem_e : ∀ σ, (v_out.containsSym σ = Bool.true ∨ ∃ ρ₀ w, w ∈ A_out ρ₀ ∧ w.containsSym σ = Bool.true) →
      σ ∈ (v_out.expandShrLoans As).allSyms)
    (hwt_m : List.Forall₂ (WellTypedArg Ω_m regions) vs_m paramTys)
    (hin_m : ∀ ρ ∈ regions, ProjInputs ρ vs_m paramTys (A_in ρ))
    (hAs_eq : As = (sigAbsIds.zip regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
    (hm : σ ∉ (v_out.expandShrLoans As).allSyms) (hnf : ¬ (Ω'_r.set (.unnamed u) v_p).FreshSym σ) :
    ¬ Ω_n.FreshSym σ := by
  intro hfresh_n
  have habs_sym : ∀ A ∈ As, A.containsSym σ → False := fun A hA hc => by
    obtain ⟨⟨id, ρ⟩, hp, rfl⟩ := List.mem_map.mp (hAs_eq ▸ hA)
    obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
    rcases List.mem_append.mp hw with hw_in | hw_out
    · rw [ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (List.of_mem_zip hp).2)] at hw_in
      have := (projInputsBorrows_val_props hw_in).1 σ; rw [Val.containsSym_iff_countSym_pos] at hcw; omega
    · exact hm (hmem_e σ (.inr ⟨ρ, w, hw_out, hcw⟩))
  have habs_c : ¬ (Ω_n.pushAbsList As).containsSym σ := fun hc => by
    rcases hc with ⟨id, w, hg, hc⟩ | ⟨A, hA, hcA⟩
    · exact hfresh_n (.inl ⟨id, w, hg, hc⟩)
    · rcases List.mem_append.mp hA with hA_n | hA_s
      · exact hfresh_n (.inr ⟨A, hA_n, hcA⟩)
      · exact habs_sym A hA_s hcA
  rcases EnvState.containsSym_set (Classical.not_not.mp hnf) with hvp | hΩ'
  · exact habs_c (EnvState.containsSym_of_lookup hlook hvp)
  · rcases EnvState.containsSym_of_update hupd hΩ' with hv | hΩ
    · exact hm (hmem_e σ (.inl hv))
    · exact habs_c hΩ

/-- HLLC-tracking call-framed step outcome: the `LLBC+` outcome of `s` from `S_l` together with
    the HLLC behaviour of `(e.applySubst sub).substMany S_fr.ρ` (panic propagation, or a typed
    evaluation equivalence with the selected symbolic continuation). -/
def FramedSimStepOutcomeHLLC (prog : Prog) (prog_hllc : HLLC.Prog) (n : Nat)
    (S_l S_fr : EnvState) (Ω_f : State) (sub : IdSubst) (s : Stmt)
    (S : List (Outcome × State)) (K : List HLLC.Expr) (e : HLLC.Expr) (τ_out : HLLC.Ty) : Prop :=
  StepEvalStmtEnv .llbcPlus prog n S_l s .div ∨
  ((∃ S₁_l, StepEvalStmtEnv .llbcPlus prog n S_l s (.done .panic S₁_l)) ∧
    ∃ m, HLLC.StepEval prog_hllc m ((e.applySubst sub).substMany S_fr.ρ) .panic) ∨
  (∃ r S₁_l, ∃ i, ∃ (hi : i < S.length) (hiK : i < K.length), ∃ S₁_fr, r ≠ .panic ∧ (S[i]'hi).1 = r ∧
    StepEvalStmtEnv .llbcPlus prog n S_l s (.done r S₁_l) ∧
    S₁_fr.Ω = Ω_f.union ((S[i]'hi).2.applySubst sub) ∧
    S₁_fr.TypedSemWF prog_hllc ∧ StateRelEnv S₁_l S₁_fr ∧
    (∀ B ∈ Ω_f.abs, S₁_fr.ρ.lookup? (backVar B.absId) = S_fr.ρ.lookup? (backVar B.absId)) ∧
    TypedEvalEquiv prog_hllc τ_out ((e.applySubst sub).substMany S_fr.ρ)
      (((K[i]'hiK).applySubst sub).substMany S₁_fr.ρ))

/-- **Symbolic function call with HLLC tracking** (`callSymbolic` case of the HLLC forward
    simulation, unframed): a symbolic `dest := fnName(args)` step from the HLLC-tracked state `S_a`
    is simulated by `LLBC+` call evaluation, propagating HLLC panics and yielding a typed evaluation
    equivalence between `applyCallSymbolicHLLC` and the post-call continuation `k_e`. -/
theorem callSymbolic_hllc_preserves {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc)
    {k : Nat} {S_l S_a : EnvState} {Ω_c Ω_n Ω_abs Ω'_r : State} {dest : Place} {fnName : FunName}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val}
    {h : Hole} {u : Unnamed} {k_e : HLLC.Expr} {τ_out : HLLC.Ty}
    (ih_fuel : ∀ {S_body_l S_body_fr : EnvState} {Ω_f Ω_init : State} {sub : IdSubst} {s_body : Stmt}
      {S_body : List (Outcome × State)} {K_body : List HLLC.Expr} {e_body : HLLC.Expr} {τ_b : HLLC.Ty},
      S_body_l.isConcrete → S_body_l.WF → CallFrameSubst sub Ω_init Ω_f → sub.OrderPreserving →
      S_body_fr.Ω = Ω_f.union (Ω_init.applySubst sub) → S_body_fr.TypedSemWF prog_hllc →
      StateRelEnv S_body_l S_body_fr → SymEvalStmtHLLC prog prog_hllc Ω_init s_body S_body K_body e_body →
      ContsWellTyped prog_hllc S_body K_body τ_b → (∀ k ∈ K_body, SynthCont k) → hllcTyFirstOrder τ_b = Bool.true →
      FramedSimStepOutcomeHLLC prog prog_hllc k S_body_l S_body_fr Ω_f sub s_body S_body K_body e_body τ_b)
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel₀ : StateRelEnv S_l S_a)
    (hsem_a : S_a.TypedSemWF prog_hllc) (hsym_c : SymProjConsistent Ω_c S_a.Ω)
    (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp S_a.Ω args argVals Ω_n)
    (hSn_env : ∀ {S_n_a : EnvState}, S_n_a.Ω = Ω_n →
      (∀ id, S_n_a.ρ.lookup? (identToHLLC id) = S_a.ρ.lookup? (identToHLLC id)) → S_n_a.EnvWT)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω'_r)
    (hfresh : Ω'_r (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty)
    (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTySharp (stateValTy Ω_abs v_p) = eraseTySharp dest.ty)
    (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty)
    (hk_wt : ContWellTyped prog_hllc (Ω'_r.set (.unnamed u) v_p) k_e τ_out) (hk_synth : SynthCont k_e) :
    StepEvalStmtEnv .llbcPlus prog (k + 1) S_l (.call dest fnName args) .div ∨
    ((∃ S₁_l, StepEvalStmtEnv .llbcPlus prog (k + 1) S_l (.call dest fnName args) (.done .panic S₁_l)) ∧
      ∃ m, HLLC.StepEval prog_hllc m ((applyCallSymbolicHLLC Ω_c dest fnName args fd As v_out v_p u k_e).substMany S_a.ρ) .panic) ∨
    (∃ S₅_l S₅_fr, StepEvalStmtEnv .llbcPlus prog (k + 1) S_l (.call dest fnName args) (.done .unit S₅_l) ∧
      S₅_fr.Ω = Ω'_r.set (.unnamed u) v_p ∧ S₅_fr.TypedSemWF prog_hllc ∧ StateRelEnv S₅_l S₅_fr ∧
      (∀ B ∈ S_a.Ω.abs, S₅_fr.ρ.lookup? (backVar B.absId) = S_a.ρ.lookup? (backVar B.absId)) ∧
      TypedEvalEquiv prog_hllc τ_out
        ((applyCallSymbolicHLLC Ω_c dest fnName args fd As v_out v_p u k_e).substMany S_a.ρ) (k_e.substMany S₅_fr.ρ)) := by
  subst habs
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig : ProgSigsMatch prog prog_hllc := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  obtain ⟨fd_hllc, hfind_h, hbc_fd⟩ := findFun_of_borrowChecksHLLC hbc hfd
  have hbc_fd' := hbc_fd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hparams_fd, hret_fd₀, _⟩ := hbc_fd'
  obtain ⟨absIds₀, A_ext₀, paramVals₀, Ω_init, S_body, K_body, e_body, hinit, heval_body, hlen_body,
    hparams_regs, hret_regs, hbody_sh, _, hparams_sh, hret_sh, hbranches⟩ :=
    BorrowChecksHLLC.shiftVars S_l.Ω.freshVarShift hbc_fd
  have hnodupVars : ((fd.shiftVars S_l.Ω.freshVarShift).retVar :: ((fd.shiftVars S_l.Ω.freshVarShift).params.map Prod.fst ++
      (fd.shiftVars S_l.Ω.freshVarShift).locals.map Prod.fst)).Nodup := by
    cases hinit with | mk _ _ _ _ _ _ hv _ => exact hv
  have hnodupR : (fd.shiftVars S_l.Ω.freshVarShift).regions.Nodup := by
    cases hinit with | mk _ _ _ _ _ _ _ hr => exact hr
  obtain ⟨S₁_l, S₂_l, S_n_m, S_n_a, vs_m, hvs, ρ_pre, hΩ_na, hsem_na, hargs_env, hc_n, hsym_cn, hpass_l, hinit_l,
    hS₂_l, hS₂_wf, hvcs, hsf_m, hs_args, hvs_wt, hrel₂, hb_pre, hparams_lk, hvars_mn⟩ :=
    callSymbolic_entry_phase1_hllc hS_l hS_wf hrel₀ hsem_a hsym_c hargs hSn_env hinst hnodupVars
  subst hΩ_na
  have hu_l : S_l.Ω.AllUniqueAbs := State.AllUniqueAbs.of_isConcrete hS_l
  obtain ⟨hu_n, hg_n⟩ := hargs.preserves_unique_and_symUnique (State.AllUniqueAbs.of_stateRel hrel₀ hu_l)
    (GlobalSymUnique.of_stateRel hrel₀ hu_l (GlobalSymUnique.of_isConcrete hS_l))
  have hu_mid : S_n_m.Ω.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [hc_n.coarsen.map_absId_eq]; exact hu_n
  have hinst' : InstSig S_n_a.Ω (fd.shiftVars S_l.Ω.freshVarShift).regions
      ((fd.shiftVars S_l.Ω.freshVarShift).params.map Prod.snd) argVals (fd.shiftVars S_l.Ω.freshVarShift).retTy As v_out := by
    rw [FunDecl.shiftVars_regions, FunDecl.shiftVars_params_snd, FunDecl.shiftVars_retTy]; exact hinst
  obtain ⟨A_in, A_out, sigAbsIds, hAs_eq, hlen_sig, hnodup_sig, hfresh_sig, hwt_m, hin_m, hout, _, hdisjOut_m⟩ :=
    instSig_pullback_coarsen hinst' hvcs hc_n.coarsen
  obtain ⟨B₀, sub, rebIds, A_reb, A_in_mid, S₂_fr, hΩ₂_fr, hsem₂_fr, hrel₂_fr, hcall, hinj, hord, hvar, hloan_sub, hunn_sub,
    hparams_lk₂, hb₂, hid_reb, hid_in, hvout_lt, hloan_ge, hsym_mid, habs_mid, hunn_mid, hlen_reb, hnodup_reb, hreb_mid,
    hspec₀, hodd⟩ :=
    callSymbolic_entry_phase2_hllc (sigAbsIds := sigAbsIds) v_out hinit hS₂_l hS₂_wf hc_n hsem_na.env_wt hwt_m hsf_m
      (fun x hx => (hvars_mn x hx).1) hrel₂ hb_pre hparams_lk
  obtain ⟨hleaves_wt, hleaves_synth⟩ := body_contsWellTyped_and_synthConts (prog_hllc := prog_hllc) hinit hlen_body hbranches
  have he_wt : ContWellTyped prog_hllc Ω_init e_body (eraseReturnTy (fd.shiftVars S_l.Ω.freshVarShift)) :=
    fun _ hw₀ => symEvalStmtHLLC_hasType hsig heval_body hleaves_wt hw₀
  have he_synth : SynthCont e_body := heval_body.preserves_synthCont hleaves_synth
  have hvs_wt' : List.Forall₂ (HLLC.ValHasType prog_hllc) hvs (fd_hllc.params.map Prod.snd) := by
    rw [FunDecl.shiftVars_params_snd, List.map_map] at hvs_wt
    rw [hparams_fd, List.map_map, List.map_congr_left (l := fd.params)
      (fun ⟨_, _⟩ _ => rfl : ∀ p ∈ fd.params, (Prod.snd ∘ fun (x, τ) => (progVar x, eraseTySharp τ)) p = (eraseTySharp ∘ Prod.snd) p)]
    exact hvs_wt
  have hcallee := callSymbolic_entry_callee_equiv hprog hprog_fo (borrowChecksHLLC_funWellTyped hsig hbc_fd)
    (by rw [hret_fd₀]; exact eraseReturnTy_firstOrder fd) hinit hparams_regs hcall hvar hparams_fd hret_sh hbody_sh hparams_sh
    he_wt he_synth hΩ₂_fr hsem₂_fr hvs_wt' hparams_lk₂ hid_in
  have hres_n : ResolvePlace S_n_a.Ω .mut dest h := resolvePlace_of_pushAbsList_ne_imm (by decide) hres
  have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
  have hlook_n : S_n_a.Ω.lookup h = some v_p := by rw [← lookup_pushAbsList_of_insideAbs_false As hnotAbs]; exact hlook
  obtain ⟨hu_a, habs_na, _, hs_na, hb_na⟩ := EvalArgsEnv.props_hllc (State.AllUniqueAbs.of_stateRel hrel₀ hu_l) hargs_env
  obtain ⟨hv_p, hp_tp, hp_ev⟩ : ∃ hv_p : HLLC.Val,
      (v_p.isBot = Bool.false → HLLC.StepEval prog_hllc 1 ((translatePlace Ω_c dest).substMany S_a.ρ) (.val hv_p)) ∧
      (v_p.isBot = Bool.false → evalHolePrev? S_n_a.ρ h = some hv_p ∧
        EvalValWithPrev S_n_a.Ω S_n_a.ρ v_p (some hv_p) (some hv_p)) := by
    cases hb : v_p.isBot with
    | true => exact ⟨.lit .unit, (fun h => nomatch h), (fun h => nomatch h)⟩
    | false =>
      obtain ⟨hv_p, hs_p, hhv_p⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hsem_na.wf hsym_cn
        (fun x => (hargs_env.lookup?_ident (.var x)).symm) (fun σ hnf => (hs_na σ hnf).symm) hres_n hlook_n
        (Val.notBotOrLoanMut_of_canOverwrite hoverwrite hb)
      exact ⟨hv_p, fun _ => hs_p, fun _ => hhv_p.1 hnotAbs⟩
  have hmap := map_translateOperand_applyCallSymbolicArgsEnv_idSubst Ω_c args v_p u hv_p S_a.ρ
  have hlen_params : fd_hllc.params.length = hvs.length := by
    have h1 := hparams_lk.length_eq
    rw [List.length_map, FunDecl.shiftVars_params, List.length_map] at h1
    rw [hparams_fd, List.length_map, h1]
  have hlen_As : As.length = (fd.shiftVars S_l.Ω.freshVarShift).regions.length := by
    rw [hAs_eq, List.length_map, List.length_zip, hlen_sig, Nat.min_self]
  rcases ih_fuel hS₂_l hS₂_wf hcall hord hΩ₂_fr hsem₂_fr hrel₂_fr heval_body hleaves_wt hleaves_synth (eraseReturnTy_firstOrder _) with
    hdiv | ⟨⟨S₃_l, hpanic⟩, m_p, hpanic_h⟩ |
    ⟨r_out, S₃_l, i, hi, hiK, S₃_fr, hr_ne, hr_eq, hbody_l, hΩ₃_fr, hsem₃_fr, hrel₃, hb_fr₃, hteq₃⟩
  · exact Or.inl (.callDiv hfd hpass_l hinit_l hdiv)
  · refine Or.inr (Or.inl ⟨⟨S₃_l, .callPanic hfd hpass_l hinit_l hpanic⟩, ?_⟩)
    obtain ⟨m_b, hpanic_b⟩ := hcallee.panic_iff.mpr ⟨m_p, hpanic_h⟩
    have hmap' := hmap; simp only [HLLC.Expr.applySubst_idSubst] at hmap'
    have hcase : (v_p.isBot = Bool.true ∧ applyCallSymbolicArgsEnv IdSubst.idSubst v_p u hv_p S_a.ρ = S_a.ρ) ∨
        (v_p.isBot = Bool.false ∧ ∃ m_p hv_p', HLLC.StepEval prog_hllc m_p ((translatePlace Ω_c dest).substMany S_a.ρ) (.val hv_p') ∧
          applyCallSymbolicArgsEnv IdSubst.idSubst v_p u hv_p S_a.ρ = S_a.ρ.set (anonVar u) hv_p') := by
      cases hb : v_p.isBot
      · exact Or.inr ⟨rfl, 1, hv_p, hp_tp hb, by simp [applyCallSymbolicArgsEnv, hb]⟩
      · exact Or.inl ⟨rfl, by simp [applyCallSymbolicArgsEnv, hb]⟩
    obtain ⟨m, hm⟩ := stepEval_panic_applyCallSymbolicHLLC Ω_c dest fnName args fd As v_out v_p u k_e S_a.ρ
      (Or.inr ⟨_, hcase, Or.inr ⟨1, m_b, hvs, fd_hllc, by rw [hmap']; exact hs_args, hfind_h, hlen_params, hpanic_b⟩⟩)
    exact ⟨m + 1, hm⟩
  · rcases hbranches i hi with ⟨_, hEq, _⟩ | ⟨Ω', _, hEq, hfinal, hrel_final⟩
    · rw [hEq] at hr_eq; exact absurd hr_eq.symm hr_ne
    · have hmem_S : (.ret, Ω') ∈ S_body := hEq ▸ List.getElem_mem hi
      rw [hEq] at hr_eq hΩ₃_fr; dsimp only at hr_eq hΩ₃_fr; subst hr_eq
      have hS₃_l : S₃_l.isConcrete := (StepEvalStmtEnv.to_llbc_of_isConcrete hS₂_l hbody_l).1 .ret S₃_l rfl
      have hS₃_wf : S₃_l.WF := hbody_l.preserves_wf hS₂_wf
      cases hfinal with
      | @mk v_out₀ A_out_ret₀ A_sig₀ hret₀ hret' hA_sig₀ =>
      obtain ⟨sub_ret, S₄_l, ρ_fin, hinj_ret, hvout_loans, htr_v, htr_A, hdrop_l, hrel₄, hsem₄, hb_fin, heq_fc⟩ :=
        post_call_final_state_hllc hprog hprog_fo hinit heval_body hmem_S hret₀ hret' hout hA_sig₀ hrel_final hS₃_wf hrel₃
          hsem₃_fr hΩ₃_fr hb_fr₃ (hcallee.trans hteq₃) hc_n hvars_mn hwt_m hdisjOut_m hinj hvar hloan_sub hunn_sub hvout_lt
          hloan_ge hsym_mid (fun a => ⟨(habs_mid a).1, (habs_mid a).2.1⟩) hunn_mid hspec₀ hodd
      have hS₄_l : S₄_l.isConcrete := (hdrop_l.to_llbc_of_isConcrete hS₃_l).1
      have hS₄_wf : S₄_l.WF := hdrop_l.preserves_wf hS₃_wf
      have hany : ∀ (ps : List (Var × Ty)), ps.any (fun (_, τ) => τ.hasMutBorrows) = (ps.map Prod.snd).any Ty.hasMutBorrows := by
        intro ps; induction ps with | nil => rfl | cons p ps ih => simp [List.any_cons, ih]
      have hm_eq : (fd.shiftVars S_l.Ω.freshVarShift).params.any (fun (_, τ) => τ.hasMutBorrows) =
          fd.params.any (fun (_, τ) => τ.hasMutBorrows) := by rw [hany, hany, FunDecl.shiftVars_params_snd]
      have hAc_noMut : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false →
          As.length = (fd.shiftVars S_l.Ω.freshVarShift).regions.length ∧ ∀ B ∈ As, B.borrowMutTys = [] := by
        intro hm; refine ⟨hlen_As, fun B hB => ?_⟩
        obtain ⟨⟨id, ρ⟩, hp, rfl⟩ := List.mem_map.mp (hAs_eq ▸ hB)
        have hnoMut : ∀ τ ∈ (fd.shiftVars S_l.Ω.freshVarShift).params.map Prod.snd, τ.hasMutBorrows = Bool.false := by
          rw [FunDecl.shiftVars_params_snd]; intro τ hτ; obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hτ
          exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hm p hp')
        show ((((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ).flatMap Val.activeBorrowsMutTyped).map Prod.snd) = []
        rw [ProjInputs.flatMap_flattenProjInput_eq hwt_m (hin_m ρ (List.of_mem_zip hp).2), List.flatMap_append,
          ((projOutput_ty_and_loans hout).2.2 ρ).1, List.append_nil,
          List.flatMap_eq_nil_iff.mpr (projInputsBorrows_activeBorrowsMut_nil ρ hnoMut)]; rfl
      obtain ⟨m_body, hv_ret, bs₀, ρ_m, hev_call, hlen_bs, hwt_ret, hlk_ret, hrel_m, hsem_m, hb_m, hbacks_m⟩ :=
        post_call_eval_and_merge_hllc hm_eq hinit hret₀ hAc_noMut hrel₄ hsem₄ hb_fin hb₂ hid_reb heq_fc hu_mid hinj hloan_sub
          hinj_ret hvout_loans hloan_ge habs_mid hlen_reb hnodup_reb hreb_mid hlen_sig hnodup_sig hfresh_sig hspec₀
      have hnone_a := (hvars_mn _ List.mem_cons_self).2
      obtain ⟨ρ_t, hrel_t, hsem_t, hlk_id, hlk_ret_t, hlk_sym, hlk_back, hbacks_t, hsym_old, hev_t, hev_t_e, hbe, hfresh_e, hmem_e⟩ :=
        post_call_target_env hS₄_l hS₄_wf rfl hrel_m hsem_m hc_n hsem_na hg_n hnone_a hnodupR hwt_m hin_m hAs_eq
          hout hret_regs hlen_sig hfresh_sig htr_v htr_A (ProjOutput.applySubst_hasNoDeadLeaves sub_ret hret₀) hlk_ret hwt_ret
          hb_m hbacks_m
      have hty_eq : (v_p.isBot = Bool.false ∨ ∀ x, h ≠ .id x) → eraseTySharp v_out.ty = eraseTySharp v_p.ty := fun hc => by
        have h1 := eraseTySharp_eq_of_eqUpToRegions hty_out; have h2 := hty_p hc
        simp only [stateValTy_eq, eraseTySharp_eraseRegions] at h1 h2; exact h1.trans h2.symm
      have hid_eval : ∀ x, ((applyCallSymbolicSymsEnv IdSubst.idSubst As v_out v_p u hv_p hv_ret S_a.ρ).set (tmpVar 0) hv_ret).lookup?
          (progVar x) = S_n_a.ρ.lookup? (progVar x) := fun x => by
        simp only [HLLCEnv.lookup?_set, progVar_ne_tmpVar x 0, ↓reduceIte]
        rw [lookup?_applyCallSymbolicSymsEnv_of_ne_symVar _ _ _ _ _ _ _ _ (progVar_ne_symVar x),
          lookup?_applyCallSymbolicArgsEnv_of_ne_anonVar _ _ _ _ _ (progVar_ne_anonVar x)]
        exact (hargs_env.lookup?_ident (.var x)).symm
      have hsym_eval : ∀ σ, ¬ S_n_a.Ω.FreshSym σ →
          ((applyCallSymbolicSymsEnv IdSubst.idSubst As v_out v_p u hv_p hv_ret S_a.ρ).set (tmpVar 0) hv_ret).lookup? (symVar σ) =
            S_n_a.ρ.lookup? (symVar σ) := fun σ hnf => by
        simp only [HLLCEnv.lookup?_set, symVar_ne_tmpVar σ 0, ↓reduceIte]
        rw [applyCallSymbolicSymsEnv, Val.applySubst_idSubst,
          lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ' hσ' he => hnf (by rw [symVar_inj.mp he]; exact hfresh_e σ' hσ'),
          lookup?_applyCallSymbolicArgsEnv_of_ne_anonVar _ _ _ _ _ fun u' => (anonVar_ne_symVar u' σ).symm]
        exact (hs_na σ hnf).symm
      obtain ⟨S₅_l, ρ₅, m_out, hv_root, hpop_l, hrel₅, hsem₅, hs_upd, hroot₅, hid₅, _, hanon_f, hsym₅, hback₅⟩ :=
        popReturn_hllc hS₄_l hS₄_wf hrel_t hsem_t hsem_na hsym_cn hnone_a hout.canTakeMutBor hout.sizeof_eq
          (ProjOutput.hasNoDeadLeaves hout) hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor hty_eq hlk_id hsym_old hev_t
          hp_ev hid_eval hsym_eval (by simp)
      have hstep := stepEquiv_substMany_applyCallSymbolicHLLC_applySubst (hv_p := hv_p) (hv_ret := hv_ret) (hv_upd := hv_root)
        (backClosures := bs₀) (hvs := hvs) (fd_hllc := fd_hllc) IdSubst.idSubst Ω_c dest fnName args fd As v_out v_p u k_e S_a.ρ
        (fun hnb => by rw [HLLC.Expr.applySubst_idSubst]; exact hp_tp hnb) (by rw [hmap]; exact hs_args) hfind_h hlen_params
        hev_call (fun hm => hlen_As.trans (hlen_bs hm).symm) hk_synth.no_tmp
        (by rw [Val.applySubst_idSubst]; exact hbe.toValLiveAgree) (by rw [HLLC.Expr.applySubst_idSubst]; exact hs_upd)
      simp only [HLLC.Expr.applySubst_idSubst] at hstep
      have hΩ₅_ret : (Ω'_r.set (.unnamed u) v_p) (.var (fd.shiftVars S_l.Ω.freshVarShift).retVar) = none := by
        rw [State.set_ne _ _ (by nofun), State.update_apply_ne_rootIdent? hupd (by
          rw [(hres.rootIdent?_of_ne_imm (by decide)).1]
          exact fun he => hres_n.rootVar_ne_of_var_none hnone_a (Ident.var.inj (Option.some.inj he))), State.pushAbsList_apply]
        exact hnone_a
      have habs₅ : (Ω'_r.set (.unnamed u) v_p).abs = S_n_a.Ω.abs ++ As := by
        show Ω'_r.abs = _; rw [State.update_abs_eq_of_not_insideAbs hnotAbs hupd]; rfl
      have hids : As.map RegionAbs.absId = sigAbsIds := by
        rw [hAs_eq, List.map_map]
        exact (List.map_congr_left fun ⟨_, _⟩ _ => rfl).trans (List.map_fst_zip (Nat.le_of_eq hlen_sig))
      have hnot_sig : ∀ A ∈ S_n_a.Ω.abs, A.absId ∉ As.map RegionAbs.absId := fun A hA hmem => by
        rw [hids] at hmem
        have hm : A.absId ∈ S_n_m.Ω.abs.map RegionAbs.absId := by
          rw [hc_n.coarsen.map_absId_eq]; exact List.mem_map_of_mem hA
        obtain ⟨A', hA', he⟩ := List.mem_map.mp hm
        exact hfresh_sig _ hmem ⟨A', hA', he⟩
      have hback_fin : ∀ b, b ∉ As.map RegionAbs.absId → ρ₅.lookup? (backVar b) = S_a.ρ.lookup? (backVar b) :=
        fun b hb => (hback₅ b).trans ((hlk_back b (by rw [← hids]; exact hb)).trans (hb_na b))
      have hbacks₅ : List.Forall₂ (fun A g => ∃ f, ρ₅.lookup? (backVar A.absId) = some f ∧ TypedProgValRel prog_hllc A.backFnTy f g)
          As (callPostBackClosures fd As bs₀) :=
        forall₂_imp_mem hbacks_t fun A _ _ _ ⟨f, hf, hr⟩ => ⟨f, (hback₅ A.absId).trans hf, hr⟩
      have hteq := post_call_final_typedEvalEquiv hprog hprog_fo hsem₅ hk_synth hk_wt hΩ₅_ret (State.set_self _ _ _) habs₅ hnot_sig
        (by rw [hids]; exact hnodup_sig) (fun hm => hlen_As.trans (hlen_bs hm).symm) hroot₅
        (fun id hr hu hret => (hid₅ id hr hret hu).trans ((hlk_id id hret).trans (hargs_env.lookup?_ident id))) hanon_f hbe
        ⟨_, hev_t_e.congr_sym_all hsym₅⟩
        (fun σ hm hnf => by
          have hold := post_call_sym_old hupd hlook hmem_e hwt_m hin_m hAs_eq hm hnf
          rw [hsym₅ σ, hsym_old σ hold]; exact hs_na σ hold)
        hback_fin hbacks₅
      refine Or.inr (Or.inr ⟨S₅_l, _, .callRet hfd hpass_l hinit_l hbody_l hdrop_l hpop_l, rfl, hsem₅, hrel₅, fun B hB => ?_,
        (hteq.trans_stepEquiv hstep.symm).symm⟩)
      exact hback_fin B.absId (hnot_sig B (by rw [habs_na]; exact hB))

/-- **Callee entry for a parameterless borrow-checked function**: from the base initial bundled
    state `initSymState [] []` of `fd` (with `fd.params = []`), there is a call frame
    `CallFrameSubst sub Ω_init Ω_f` and an HLLC-tracked state `S₂_fr` at `Ω_f ∪ Ω_init[sub]` related
    to it, whose tracked body expression is typed-equivalent to the HLLC body `fd_hllc.body`. -/
theorem callee_entry_hllc_nil_params {prog : Prog} {prog_hllc : HLLC.Prog} {fd : FunDecl}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc)
    (hfd : prog.findFun? fd.name = some fd) (hparams : fd.params = [])
    (hS₂_l : (EnvState.ofState (fd.initSymState [] []) HLLCEnv.empty).isConcrete)
    (hS₂_wf : (EnvState.ofState (fd.initSymState [] []) HLLCEnv.empty).WF) :
    ∃ (fd_hllc : HLLC.FunDecl) (Ω_f Ω_init : State) (sub : IdSubst) (S₂_fr : EnvState)
      (S_body : List (Outcome × State)) (K_body : List HLLC.Expr) (e_body : HLLC.Expr),
      prog_hllc.findFun? fd.name = some fd_hllc ∧ fd_hllc.params = [] ∧
      CallFrameSubst sub Ω_init Ω_f ∧ sub.OrderPreserving ∧
      S₂_fr.Ω = Ω_f.union (Ω_init.applySubst sub) ∧ S₂_fr.TypedSemWF prog_hllc ∧
      StateRelEnv (EnvState.ofState (fd.initSymState [] []) HLLCEnv.empty) S₂_fr ∧
      SymEvalStmtHLLC prog prog_hllc Ω_init fd.body S_body K_body e_body ∧
      ContsWellTyped prog_hllc S_body K_body (eraseReturnTy fd) ∧ (∀ k ∈ K_body, SynthCont k) ∧
      TypedEvalEquiv prog_hllc (eraseReturnTy fd)
        (fd_hllc.body.substMany ((fd_hllc.params.map Prod.fst).zip [])) ((e_body.applySubst sub).substMany S₂_fr.ρ) := by
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig : ProgSigsMatch prog prog_hllc := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  obtain ⟨fd_hllc, hfind_h, hbc_fd⟩ := findFun_of_borrowChecksHLLC hbc hfd
  have hbc_fd' := hbc_fd
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hparams_fd, hret_fd₀, _⟩ := hbc_fd'
  obtain ⟨absIds₀, A_ext₀, paramVals₀, Ω_init, S_body, K_body, e_body, hinit, heval_body, hlen_body,
    hparams_regs, _, hbody_sh, _, hparams_sh, hret_sh, hbranches⟩ := BorrowChecksHLLC.shiftVars 0 hbc_fd
  have hΩeq : fd.initSymState [] [] =
      ((State.empty.bindVars ((fd.params.map Prod.fst).zip [])).bindBotVars fd.locals).set (.var fd.retVar) (.bot fd.retTy) :=
    State.ext (fun _ => rfl) (by simp [FunDecl.initSymState, State.pushAbsList])
  have hS₂_eq : EnvState.ofState (fd.initSymState [] []) HLLCEnv.empty =
      { Ω := ((State.empty.bindVars ((fd.params.map Prod.fst).zip [])).bindBotVars fd.locals).set (.var fd.retVar) (.bot fd.retTy),
        ρ := HLLCEnv.empty } := by
    rw [hΩeq]; rfl
  obtain ⟨_, sub, rebIds, A_reb, _, S₂_fr, hΩ₂_fr, hsem₂_fr, hrel₂_fr, hcall, _, hord, hvar, _, _, hparams_lk₂, _, _, hid_in, _⟩ :=
    callSymbolic_entry_phase2_hllc (fd' := fd.shiftVars 0) (sigAbsIds := []) (vs_m := []) (hvs := [])
      (ρ_pre := HLLCEnv.empty) (S_n_m := EnvState.empty) (S_n_a := EnvState.empty) (.lit .unit) hinit hS₂_l hS₂_wf
      (EnvStateCoarsen.refl_of_isConcrete EnvState.isConcrete.empty EnvState.WF.empty)
      (fun _ _ hg _ => by simp [EnvState.empty, State.empty_apply] at hg)
      (by show List.Forall₂ _ [] (fd.params.map Prod.snd); rw [hparams]; exact .nil) nofun
      (fun _ _ => State.empty_apply _) (by rw [hS₂_eq]; exact .refl _) (fun _ => rfl)
      (by show List.Forall₂ _ (fd.params.map Prod.fst) []; rw [hparams]; exact .nil)
  obtain ⟨hleaves_wt, hleaves_synth⟩ := body_contsWellTyped_and_synthConts (prog_hllc := prog_hllc) hinit hlen_body hbranches
  have he_wt : ContWellTyped prog_hllc Ω_init e_body (eraseReturnTy (fd.shiftVars 0)) :=
    fun _ hw₀ => symEvalStmtHLLC_hasType hsig heval_body hleaves_wt hw₀
  have he_synth : SynthCont e_body := heval_body.preserves_synthCont hleaves_synth
  have hvs_wt' : List.Forall₂ (HLLC.ValHasType prog_hllc) [] (fd_hllc.params.map Prod.snd) := by
    rw [hparams_fd, hparams]; exact .nil
  have hcallee := callSymbolic_entry_callee_equiv hprog hprog_fo (borrowChecksHLLC_funWellTyped hsig hbc_fd)
    (by rw [hret_fd₀]; exact eraseReturnTy_firstOrder fd) hinit hparams_regs hcall hvar hparams_fd hret_sh hbody_sh hparams_sh
    he_wt he_synth hΩ₂_fr hsem₂_fr hvs_wt' hparams_lk₂ hid_in
  exact ⟨fd_hllc, _, Ω_init, sub, S₂_fr, S_body, K_body, e_body, hfind_h, by rw [hparams_fd, hparams]; rfl, hcall, hord,
    hΩ₂_fr, hsem₂_fr, hrel₂_fr, heval_body, hleaves_wt, hleaves_synth, hcallee⟩

end LeanDev.LLBCSharp
