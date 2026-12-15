import LeanDev.Examples.PanicUnwindCore
import LeanDev.Examples.PanicUnwindRejectRel

/-!
# Negative Borrow-Checker Rejection Theorems for `panic=unwind` (§6.1.9, `PanicUnwindReject.lean`)
-/

namespace LeanDev.LLBC.PanicUnwind

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp LeanDev.LLBCSharp.IrisWP LeanDev.LLBC.PanicUnwindLib
open LeanDev.UnsafeAutomation _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

open RejectEngine

/-! ### 6.1.9 (a1): Aliased Borrow Across `catch_unwind` Before Outer Borrow Ends -/

private abbrev NEG_A1_X   : TypedVar := Var.of "x" .int
private abbrev NEG_A1_P   : TypedVar := Var.of "p" (.refMut 0 .int)
private abbrev NEG_A1_R   : TypedVar := Var.of "r" (.refMut 0 .int)
private abbrev NEG_A1_RES : TypedVar := Var.of "res" (.sum .unit .unit)
private abbrev NEG_A1_RET : TypedVar := Var.of "ret" .int

/-- Ill-typed caller (§6.1.9 (a1)): holds `p = &mut x` across `catch_unwind(&mut *p)`,
    directly mutates `x := 99` while `p`'s borrow is still needed, and then writes `*p := 1`. -/
def badAliasedCatchUnwindDecl : LLBC.FunDecl :=
  { name := "bad_aliased_catch_unwind", regions := [], params := [],
    locals := [NEG_A1_X.decl, NEG_A1_P.decl, NEG_A1_R.decl, NEG_A1_RES.decl],
    retVar := NEG_A1_RET, retTy := .int,
    body := seq [
      NEG_A1_X.assign_to (i 10), NEG_A1_P.assign_to (NEG_A1_X.borrowed Mut),
      NEG_A1_R.assign_to (NEG_A1_P.deref.borrowed Mut),
      call NEG_A1_RES "catch_unwind" [NEG_A1_R.moved],
      NEG_A1_X.assign_to (i 99), NEG_A1_P.deref.assign_to (i 1),
      NEG_A1_RET.assign_to NEG_A1_X.copied, ret ] }

def badAliasedCatchUnwindSymDecl : LLBCSharp.FunDecl :=
  (LLBCSharp.SafeFunDecl.ofDecl badAliasedCatchUnwindDecl).toSymbolicFunDecl
def negA1CatchUnwindStub : LLBCSharp.FunDecl :=
  ExternFunNested.stubOfSig (catchUnwindSig midDecl.sig "catch_unwind")
def negA1Prog : LLBCSharp.Prog := [negA1CatchUnwindStub, badAliasedCatchUnwindSymDecl]
def negA1FnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("catch_unwind", fun _ => .ret (.inl (.inr (.lit .unit), [fun _ => .ret [.lit (.int 0)]])))]
    fun _ => none

/-- Executable borrow-checker rejection for §6.1.9 (a1). -/
theorem badAliasedCatchUnwind_exec_rejects :
    LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      negA1Prog negA1FnEnv badAliasedCatchUnwindSymDecl = none := by decide

private theorem negA1_step_x10 {E : Effect} {fnEnv : LLBCSharp.FnEnv E} {R : Type}
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree negA1Prog fnEnv Ω
      (LLBCSharp.toSymbolicStmt (NEG_A1_X.assign_to (Rval.op (i 10)))) S K k)
    (huc : UnrankedClean Ω) : HasOutcomeWith .unit UnrankedClean S :=
  symEval_assign_step closedPred_unrankedClean.toPreClosed closedPred_unrankedClean
    (fun {Ω Ω' Ω'' v v_p h u} ⟨Rk, hV⟩ hrv hres hlook _ hupd hfresh _ => by
      cases hrv with
      | op hop =>
        cases hop with
        | const _ =>
          cases hres
          injection hupd with hE; subst hE
          have hgb_vp : ValBipolarGuard Bool.false Rk v_p := by
            rcases hV.envOk (.var "x") v_p hlook with ⟨_, h, _⟩ | ⟨⟨_, h, _⟩, _⟩ | hg
            · cases h
            · cases h
            · exact hg
          exact ⟨Rk, (hV.of_set_var_bipolar (x := "x") (w := .lit (.int 10)) (by decide) (by decide) trivial).of_set_unnamed
            hfresh hgb_vp (fun h => nomatch h) (fun _ h => nomatch h)⟩)
    heval huc

private theorem negA1_step_p_bor_x {E : Effect} {fnEnv : LLBCSharp.FnEnv E} {R : Type}
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree negA1Prog fnEnv Ω
      (LLBCSharp.toSymbolicStmt (NEG_A1_P.assign_to (NEG_A1_X.borrowed Mut))) S K k)
    (huc : UnrankedClean Ω) : HasOutcomeWith .unit (fun Ω' => LockedXP Ω' ∨ DeadVar "p" Ω') S :=
  symEval_assign_step closedPred_unrankedClean.toPreClosed closedPred_lockedXP_or_deadP
    (fun {Ω Ω' Ω'' v v_p h u} ⟨R₀, hV₀⟩ hrv hres hlook _ hupd hfresh hty_v => by
      obtain ⟨Rk, hV, hfreshL, _⟩ := hV₀.trim
      cases hrv with
      | mutBorrow hres_x hlook_vx _hcan hfresh_lx hupd_x _hsz _hty =>
        rename_i v_x ℓ_x τ_x
        cases hres_x
        change Ω (.var "x") = some v_x at hlook_vx
        injection hupd_x with hEx; subst hEx
        have hR_lx : Rk.bwd ℓ_x = none ∧ Rk.fwd ℓ_x = none := hfreshL ℓ_x hfresh_lx
        have hvx_ty : v_x.ty = .int := by
          have h1 : LLBCSharp.EqUpToRegions (.refMut 0 v_x.ty) (.refMut 0 .int) :=
            LLBCSharp.eqUpToRegions_stateValTy_iff.mp hty_v
          cases h1 with
          | refMut _ _ h2 => exact ty_eq_int_of_eqUpToRegions h2
        cases hres
        injection hupd with hEp; subst hEp
        have hlook_p : Ω (.var "p") = some v_p := by
          simpa [LLBCSharp.State.lookup, LLBCSharp.State.set_apply] using hlook
        have hnoEnv : ∀ id w, Ω id = some w → valUsesRankedLoan ℓ_x w = Bool.false :=
          fun id w hw => valUsesRankedLoan_false_of_containsLoan_false
            (Bool.eq_false_iff.mpr fun hc => hfresh_lx (.inl ⟨id, w, hw, hc⟩))
        have hnoAbs : ∀ B ∈ Ω.abs, B.containsLoan ℓ_x = Bool.false :=
          fun B hB => Bool.eq_false_iff.mpr fun hc => hfresh_lx (.inr ⟨B, hB, hc⟩)
        let R₁ := (Rk.shift 0).setFwd ℓ_x 1
        have hV₁ : ValidBipolarRank Bool.false none none none 0 R₁ Ω :=
          (hV.shift 0).congr_except_loan ℓ_x
            (RankCtx.setFwd_wf (RankCtx.shift_wf hV.wf 0) (by simp [RankCtx.shift, hR_lx.1])
              (Nat.succ_pos 0) (Nat.add_le_add_right (Nat.zero_le _) 1))
            (RankCtx.agreeExcept_setFwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
        have hgb_vx : ValBipolarGuard Bool.false R₁ v_x := by
          rcases hV₁.envOk (.var "x") v_x hlook_vx with ⟨_, h, _⟩ | ⟨⟨_, h, _⟩, _⟩ | hg
          · cases h
          · cases h
          · exact hg
        have hgb_vp : ValBipolarGuard Bool.false R₁ v_p := by
          rcases hV₁.envOk (.var "p") v_p hlook_p with ⟨_, h, _⟩ | ⟨⟨_, h, _⟩, _⟩ | hg
          · cases h
          · cases h
          · exact hg
        have hV_xp : ValidBipolarRank Bool.false (some "x") (some "p") none 0 R₁
            ((Ω.set (.var "x") (.loanMut ℓ_x τ_x)).set (.var "p") (.borrowMut ℓ_x v_x)) := {
          wf := hV₁.wf, wfCap := (fun h => nomatch h),
          exDisj := fun _ _ hx hp => by injection hx with h1; injection hp with h2; subst h1 h2; decide
          exMode := fun _ => rfl, extMode := fun h => nomatch h
          deadOk := fun d hd => by
            injection hd with h1; subst h1
            exact ⟨.loanMut ℓ_x τ_x, by simp [LLBCSharp.State.set_apply],
              by simp [valDeadRk, R₁, RankCtx.setFwd]⟩
          envOk := fun id' w' hw' => by
            simp only [LLBCSharp.State.set_apply] at hw'
            by_cases hid_p : id' == .var "p"
            · have heq := beq_iff_eq.mp hid_p; subst heq
              simp only [hid_p, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
              exact .inr (.inl ⟨⟨"p", rfl, rfl⟩,
                ⟨1, by simp [valCarrierRk, peelLoanShr, hvx_ty, R₁, RankCtx.setFwd], Nat.zero_lt_one⟩,
                by simp [R₁, RankCtx.setFwd, RankCtx.shift, hR_lx.1], hgb_vx⟩)
            · simp only [hid_p, Bool.false_eq_true, ↓reduceIte] at hw'
              by_cases hid_x : id' == .var "x"
              · exact .inl ⟨"x", rfl, beq_iff_eq.mp hid_x⟩
              · simp only [hid_x, Bool.false_eq_true, ↓reduceIte] at hw'
                rcases hV₁.envOk id' w' hw' with ⟨_, h, _⟩ | ⟨⟨_, h, _⟩, _⟩ | hg
                · cases h
                · cases h
                · exact .inr (.inr hg)
          absValOk := hV₁.absValOk, absProjOk := hV₁.absProjOk, staticOk := hV₁.staticOk
          extLoanOk := fun _ h => nomatch h }
        exact .inl ⟨R₁, hV_xp.of_set_unnamed hfresh hgb_vp (fun h => nomatch h) (fun _ h => nomatch h)⟩)
    heval huc

private theorem negA1_step_r_rebor_p {E : Effect} {fnEnv : LLBCSharp.FnEnv E} {R : Type}
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree negA1Prog fnEnv Ω
      (LLBCSharp.toSymbolicStmt (NEG_A1_R.assign_to (NEG_A1_P.deref.borrowed Mut))) S K k)
    (hmid : LockedXP Ω ∨ DeadVar "p" Ω) :
    HasOutcomeWith .unit (fun Ω' => LockedXP Ω' ∨ DeadVar "p" Ω') S :=
  symEval_assign_step closedPred_lockedXP_or_deadP.toPreClosed closedPred_lockedXP_or_deadP
    (fun {Ω Ω' Ω'' v v_p h u} hpre hrv hres hlook _ hupd hfresh hty_v => by
      rcases hpre with ⟨R₀, hV₀⟩ | hdp
      · obtain ⟨Rk, hV, hfreshL, _⟩ := hV₀.trim
        cases hrv with
        | mutBorrow hres_p hlook_up hcan_up hfresh_lr hupd_p _hsz hty_up =>
          rename_i u_p0 ℓ_r τ_r
          obtain ⟨ℓ_p, u_p, rfl, hget_p⟩ := resolvePlace_deref_var_mut hres_p
          change (match Ω (.var "p") with | some (.borrowMut _ w) => some w | _ => none) = some u_p0 at hlook_up
          rw [hget_p] at hlook_up; injection hlook_up with hEu; subst hEu
          change (match Ω (.var "p") with
            | some (.borrowMut ℓ _) => some (Ω.set (.var "p") (.borrowMut ℓ (.loanMut ℓ_r τ_r)))
            | _ => none) = some Ω' at hupd_p
          rw [hget_p] at hupd_p; injection hupd_p with hEp'; subst hEp'
          have hR_lr : Rk.bwd ℓ_r = none ∧ Rk.fwd ℓ_r = none := hfreshL ℓ_r hfresh_lr
          have hup_ty : u_p.ty = .int := by
            have h1 : LLBCSharp.EqUpToRegions (.refMut 0 u_p.ty) (.refMut 0 .int) :=
              LLBCSharp.eqUpToRegions_stateValTy_iff.mp hty_v
            cases h1 with
            | refMut _ _ h2 => exact ty_eq_int_of_eqUpToRegions h2
          have hτ_r : τ_r = .int := by
            rw [hup_ty] at hty_up
            have h := LLBCSharp.eqUpToRegions_iff_eraseRegions_eq.mp hty_up
            cases τ_r <;> simp [LLBCSharp.Ty.eraseRegions] at h; rfl
          subst hτ_r
          cases hres
          injection hupd with hEr; subst hEr
          have hlook_r : Ω (.var "r") = some v_p := by
            simpa [LLBCSharp.State.lookup, LLBCSharp.State.set_apply] using hlook
          have hgb_vp : ValBipolarGuard Bool.false Rk v_p := by
            rcases hV.envOk (.var "r") v_p hlook_r with
              ⟨_, hEq, hId⟩ | ⟨⟨_, hEq, hId⟩, _⟩ | hg
            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
            · exact hg
          have hp_slot : CarrierAt Bool.false Rk 0 (.borrowMut ℓ_p (.loanMut ℓ_r .int)) ∧
              ValBipolarGuard Bool.false Rk u_p ∨
              ValBipolarGuard Bool.false Rk (.borrowMut ℓ_p (.loanMut ℓ_r .int)) ∧
              ValBipolarGuard Bool.false Rk u_p := by
            rcases hV.envOk (.var "p") (.borrowMut ℓ_p u_p) hget_p with
              ⟨_, hEq, hId⟩ | ⟨_, ⟨k, hk, hlt⟩, hb_lp, hgb_up⟩ | hg
            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
            · dsimp only [valCarrierRk, peelLoanShr] at hk
              simp only [hup_ty, beq_self_eq_true, ↓reduceIte] at hk
              exact .inl ⟨⟨⟨k, by simp [valCarrierRk, peelLoanShr, LLBCSharp.Val.ty, hk], hlt⟩, hb_lp, hR_lr⟩, hgb_up⟩
            · dsimp only [ValBipolarGuard] at hg
              cases hb : Rk.bwd ℓ_p with
              | some _ =>
                rw [hb] at hg
                have hmut := isMutIntRefTy_of_carrierAt ⟨hg.2.1, hg.2.2⟩
                rw [hup_ty] at hmut; cases hmut
              | none =>
                rw [hb] at hg
                cases hf : Rk.fwd ℓ_p with
                | some n => exact False.elim (deadLt_false_of_canMove hcan_up (hg.1 n hf))
                | none =>
                  exact .inr ⟨by dsimp only [ValBipolarGuard]; rw [hb]; exact ⟨fun _ hn => (nomatch hf.symm.trans hn), fun _ => hR_lr⟩, hg.2 hf⟩
          have hV_p : ValidBipolarRank Bool.false (some "x") (some "p") none 0 Rk
              (Ω.set (.var "p") (.borrowMut ℓ_p (.loanMut ℓ_r .int))) := {
            wf := hV.wf, wfCap := (fun h => nomatch h), exDisj := hV.exDisj,
            exMode := hV.exMode, extMode := hV.extMode
            deadOk := fun d hd => by
              injection hd with h1; subst h1
              simpa [LLBCSharp.State.set_apply] using hV.deadOk "x" rfl
            envOk := fun id' w' hw' => by
              simp only [LLBCSharp.State.set_apply] at hw'
              by_cases hid : id' == .var "p"
              · have heq := beq_iff_eq.mp hid; subst heq
                simp only [hid, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                exact hp_slot.elim (fun h => .inr (.inl ⟨⟨"p", rfl, rfl⟩, h.1⟩)) (fun h => .inr (.inr h.1))
              · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hw'; exact hV.envOk id' w' hw'
            absValOk := hV.absValOk, absProjOk := hV.absProjOk, staticOk := hV.staticOk
            extLoanOk := fun _ h => nomatch h }
          have hgb_up : ValBipolarGuard Bool.false Rk u_p := hp_slot.elim And.right And.right
          have hgb_vr : ValBipolarGuard Bool.false Rk (.borrowMut ℓ_r u_p) := by
            dsimp only [ValBipolarGuard]; rw [hR_lr.1]
            exact ⟨fun _ hn => (nomatch hR_lr.2.symm.trans hn), fun _ => hgb_up⟩
          exact .inl ⟨Rk, (hV_p.of_set_var_bipolar (x := "r") (by decide) (by decide) hgb_vr).of_set_unnamed
            hfresh hgb_vp (fun h => nomatch h) (fun _ h => nomatch h)⟩
      · cases hrv with
        | mutBorrow hres_p => exact False.elim (deadVar_not_deref_mut hdp hres_p))
    heval hmid

private theorem negA1_step_catch_unwind {E : Effect} {fnEnv : LLBCSharp.FnEnv E} {R : Type}
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree negA1Prog fnEnv Ω
      (LLBCSharp.toSymbolicStmt (call NEG_A1_RES "catch_unwind" [NEG_A1_R.moved])) S K k)
    (hmid : LockedXP Ω ∨ DeadVar "p" Ω) :
    HasOutcomeWith .unit (fun Ω' => LockedXP Ω' ∨ DeadVar "p" Ω') S :=
  symEval_call_step closedPred_lockedXP_or_deadP.toPreClosed closedPred_lockedXP_or_deadP
    (fun {Ω_c Ω_n Ω' fd argVals As v_out v_p h u} hpre hfd hargs hinst hres hlook _ hupd hfresh => by
      have hfd_eq : fd = negA1CatchUnwindStub := by
        dsimp only [negA1Prog, LLBCSharp.Prog.findFun?, List.find?,
          negA1CatchUnwindStub, ExternFunNested.stubOfSig, catchUnwindSig] at hfd
        injection hfd with hE; exact hE.symm
      subst hfd_eq
      cases hargs with
      | cons hop hnil =>
        cases hnil
        cases hop with
        | move hres_r hlook_r _ hupd_r =>
          cases hres_r
          injection hupd_r with hEr; subst hEr
          rcases hinst with hinst1 | hinst2
          · cases hinst1 with
            | @mk A_in A_out ids _ hlen _ _ htyped hin hout _ _ _ _ _ _ noPureShr staticId =>
              have hids_len : ids.length = 1 := hlen
              have hptys : List.map Prod.snd negA1CatchUnwindStub.params = [.refMut 0 .int] := rfl
              rw [hptys] at htyped hin
              cases ids with
              | nil => cases hids_len
              | cons aid ids_tl =>
                cases ids_tl with
                | cons _ _ => cases hids_len
                | nil =>
                  cases htyped with
                  | cons hwt hwt_nil =>
                    cases hwt_nil
                    cases hwt with
                    | @«mut» ℓ_arg v_0 _ _ _ _ hplain_v0 =>
                      have hhin0 := hin 0 (.head _)
                      generalize hAv0 : (A_in 0).1 = Av0, hAp0 : (A_in 0).2 = Ap0 at hhin0
                      cases hhin0 with
                      | cons hpi hpi_nil =>
                        cases hpi_nil
                        have hA_in0 : (A_in 0).1 = [.borrowMut ℓ_arg (.ignored .int)] ∧ (A_in 0).2 = [] := by
                          rw [hAv0, hAp0]
                          cases hpi with
                          | ignore hnr => simp [LLBCSharp.Ty.containsRegion] at hnr
                          | «mut» _ => exact ⟨by simp, rfl⟩
                        have hv_out_sym : ∃ σ_out, v_out = .sym σ_out (.sum .unit .unit) ∧
                            ∀ ρ, (A_out ρ).1 = [] ∧ (A_out ρ).2 = [] := by
                          have hret_ty : negA1CatchUnwindStub.retTy = .sum .unit .unit := rfl
                          rw [hret_ty] at hout
                          cases hout with
                          | symbolic _ _ => exact ⟨_, rfl, fun _ => ⟨rfl, rfl⟩⟩
                          | symProj hbor => cases hbor
                        obtain ⟨σ_out, rfl, hA_out⟩ := hv_out_sym
                        have hstat_nil : (A_out LLBCSharp.staticRegion).1 = [] := (hA_out _).1
                        cases hres
                        injection hupd with hEres; subst hEres
                        let A_cu : SAbs := {
                          absId := aid, regions := [0],
                          vals := [.borrowMut ℓ_arg (.ignored .int)], projs := [],
                          noPureShr := noPureShr }
                        have hAs_eq : ((List.zip [aid] (negA1CatchUnwindStub.regions)).map (fun (id, ρ) =>
                            { absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
                              projs := (A_in ρ).2 ++ (A_out ρ).2, noPureShr := noPureShr } : _ → SAbs) ++
                            LLBCSharp.mkStaticOutAbs staticId (A_out LLBCSharp.staticRegion).1) = [A_cu] := by
                          simp [negA1CatchUnwindStub, ExternFunNested.stubOfSig, catchUnwindSig, midDecl,
                            LLBC.FunDecl.sig, hA_in0.1, hA_in0.2, (hA_out 0).1, (hA_out 0).2, hstat_nil, A_cu]
                        rw [hAs_eq] at hlook hfresh ⊢
                        have hlook_res : (Ω_c.set (.var "r") (.bot (.refMut 0 .int))) (.var "res") = some v_p := by
                          simpa [LLBCSharp.State.lookup, LLBCSharp.State.pushAbsList, state_get_with_abs] using hlook
                        rcases hpre with ⟨Rk, hV⟩ | ⟨Rk, hV⟩
                        · have hgb_r : ValBipolarGuard Bool.false Rk (.borrowMut ℓ_arg v_0) := by
                            rcases hV.envOk (.var "r") (.borrowMut ℓ_arg v_0) hlook_r with
                              ⟨_, hEq, hId⟩ | ⟨⟨_, hEq, hId⟩, _⟩ | hg
                            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
                            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
                            · exact hg
                          have hR_arg : Rk.bwd ℓ_arg = none ∧ Rk.fwd ℓ_arg = none := by
                            dsimp only [ValBipolarGuard] at hgb_r
                            cases hb : Rk.bwd ℓ_arg with
                            | some _ =>
                              rw [hb] at hgb_r; obtain ⟨_, ⟨_, hk, _⟩, _⟩ := hgb_r
                              rw [valCarrierRk_eq_none_of_isPlainVal hplain_v0] at hk; cases hk
                            | none =>
                              rw [hb] at hgb_r; refine ⟨rfl, ?_⟩
                              cases hf : Rk.fwd ℓ_arg with
                              | none => rfl
                              | some n => exact False.elim (deadLt_false_of_isPlainVal hplain_v0 (hgb_r.1 n hf))
                          have hV₁ := hV.of_set_var_bipolar (x := "r") (w := .bot (.refMut 0 .int)) (by decide) (by decide) trivial
                          have hgb_vp : ValBipolarGuard Bool.false Rk v_p := by
                            rcases hV₁.envOk (.var "res") v_p hlook_res with
                              ⟨_, hEq, hId⟩ | ⟨⟨_, hEq, hId⟩, _⟩ | hg
                            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
                            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
                            · exact hg
                          have hV₂ := hV₁.of_pushAbsList_noExt (As := [A_cu])
                            (fun A hA w hw => by
                              simp only [List.mem_singleton] at hA; subst hA
                              simp only [A_cu, List.mem_singleton] at hw; subst hw
                              exact .inr (.inr ⟨hR_arg.1, fun _ hn => (nomatch hR_arg.2.symm.trans hn), trivial⟩))
                            (fun A hA _ hp => by simp only [List.mem_singleton] at hA; subst hA; cases hp)
                            (fun A hA hs => by
                              simp only [List.mem_singleton] at hA; subst hA
                              simp [A_cu, LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion] at hs)
                          exact .inl ⟨Rk, (hV₂.of_set_var_bipolar (x := "res") (w := .sym σ_out (.sum .unit .unit)) (by decide) (by decide) trivial).of_set_unnamed
                            hfresh hgb_vp (fun h => nomatch h) (fun _ h => nomatch h)⟩
                        · have hgb_r : ValBipolarGuard Bool.true Rk (.borrowMut ℓ_arg v_0) := by
                            rcases hV.envOk (.var "r") (.borrowMut ℓ_arg v_0) hlook_r with
                              ⟨_, hEq, hId⟩ | ⟨⟨_, hEq, _⟩, _⟩ | hg
                            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
                            · cases hEq
                            · exact hg
                          have hR_arg : Rk.bwd ℓ_arg = none ∧ Rk.fwd ℓ_arg = none := by
                            dsimp only [ValBipolarGuard] at hgb_r
                            cases hb : Rk.bwd ℓ_arg with
                            | some _ =>
                              rw [hb] at hgb_r; obtain ⟨_, ⟨_, hk, _⟩, _⟩ := hgb_r
                              rw [valCarrierRk_eq_none_of_isPlainVal hplain_v0] at hk; cases hk
                            | none =>
                              rw [hb] at hgb_r; refine ⟨rfl, ?_⟩
                              cases hf : Rk.fwd ℓ_arg with
                              | none => rfl
                              | some n => exact False.elim (deadLt_false_of_isPlainVal hplain_v0 (hgb_r.1 n hf))
                          have hV₁ := hV.of_set_var_bipolar (x := "r") (w := .bot (.refMut 0 .int)) (by decide) (by decide) trivial
                          have hgb_vp : ValBipolarGuard Bool.true Rk v_p := by
                            rcases hV₁.envOk (.var "res") v_p hlook_res with
                              ⟨_, hEq, hId⟩ | ⟨⟨_, hEq, _⟩, _⟩ | hg
                            · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
                            · cases hEq
                            · exact hg
                          have hV₂ := hV₁.of_pushAbsList_noExt (As := [A_cu])
                            (fun A hA w hw => by
                              simp only [List.mem_singleton] at hA; subst hA
                              simp only [A_cu, List.mem_singleton] at hw; subst hw
                              exact .inr (.inr ⟨hR_arg.1, fun _ hn => (nomatch hR_arg.2.symm.trans hn), trivial⟩))
                            (fun A hA _ hp => by simp only [List.mem_singleton] at hA; subst hA; cases hp)
                            (fun A hA hs => by
                              simp only [List.mem_singleton] at hA; subst hA
                              simp [A_cu, LLBCSharp.RegionAbs.isStatic, LLBCSharp.staticRegion] at hs)
                          exact .inr ⟨Rk, (hV₂.of_set_var_bipolar (x := "res") (w := .sym σ_out (.sum .unit .unit)) (by decide) (by decide) trivial).of_set_unnamed
                            hfresh hgb_vp (fun h => nomatch h) (fun _ h => nomatch h)⟩
                    | symbolic hnb => cases hnb
                    | symProj _ _ _ _ hh => cases hh
            | mkNested hne => exact False.elim (hne rfl)
          · cases hinst2 with
            | mk hdag => exact False.elim (hdag ⟨rfl, rfl⟩))
    heval hmid

private theorem negA1_step_x99 {E : Effect} {fnEnv : LLBCSharp.FnEnv E} {R : Type}
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree negA1Prog fnEnv Ω
      (LLBCSharp.toSymbolicStmt (NEG_A1_X.assign_to (Rval.op (i 99)))) S K k)
    (hmid : LockedXP Ω ∨ DeadVar "p" Ω) : HasOutcomeWith .unit (DeadVar "p") S :=
  symEval_assign_step closedPred_lockedXP_or_deadP.toPreClosed (closedPred_deadVar "p")
    (fun {Ω Ω' Ω'' v v_p h u} hpre hrv hres hlook hover hupd hfresh _ => by
      cases hrv with
      | op hop =>
        cases hop with
        | const _ =>
          cases hres
          injection hupd with hE; subst hE
          rcases hpre with ⟨Rk, hV⟩ | ⟨Rk, hV⟩
          · obtain ⟨vx, hvx, hdk⟩ := hV.deadOk "x" rfl
            change Ω (.var "x") = some v_p at hlook
            rw [hvx] at hlook; injection hlook with hEv; subst hEv
            cases vx <;> simp [valDeadRk] at hdk
            simp [LLBCSharp.Val.canOverwriteInAssign, LLBCSharp.Val.hasOuterLoan] at hover
          · have hvp : ValBipolarGuard Bool.true Rk v_p := by
              rcases hV.envOk (.var "x") v_p hlook with ⟨_, hEq, hId⟩ | ⟨⟨_, hEq, _⟩, _⟩ | hg
              · injection hEq with h1; injection hId with h2; exact absurd (h2.trans h1.symm) (by decide)
              · cases hEq
              · exact hg
            exact ⟨Rk, (hV.of_set_var_bipolar (x := "x") (w := .lit (.int 99)) (by decide) (by decide) trivial).of_set_unnamed
              hfresh hvp (fun h => nomatch h) (fun _ h => nomatch h)⟩)
    heval hmid

private theorem negA1_step_deref_p_false {E : Effect} {fnEnv : LLBCSharp.FnEnv E} {R : Type}
    {Ω : SState} {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (heval : LLBCSharp.SymEvalStmtITree negA1Prog fnEnv Ω
      (LLBCSharp.toSymbolicStmt (NEG_A1_P.deref.assign_to (Rval.op (i 1)))) S K k)
    (hdp : DeadVar "p" Ω) : False :=
  symEval_assign_false (closedPred_deadVar "p").toPreClosed
    (fun hd hrv hres _ _ => by
      cases hrv with
      | op hop =>
        cases hop with
        | const _ => exact deadVar_not_deref_mut hd hres)
    heval hdp

private theorem badAliasedCatchUnwind_symEval_false {E : Effect} {fnEnv : LLBCSharp.FnEnv E}
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List SVal × List SProj}
    {paramVals : List SVal} {Ω₀ : SState}
    {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E))}
    {e_body : LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)}
    (hinit : LLBCSharp.InitSym badAliasedCatchUnwindSymDecl absIds A_ext paramVals Ω₀)
    (heval : LLBCSharp.SymEvalStmtITree negA1Prog fnEnv Ω₀ badAliasedCatchUnwindSymDecl.body S K e_body) :
    False := by
  have hUC := closedPred_unrankedClean
  have hLP := closedPred_lockedXP_or_deadP
  have hDP := closedPred_deadVar "p"
  refine symEval_seq_left_false hUC.toPreClosed (fun h7 h0 => ?_) heval
    (unrankedClean_of_initSym_noBorrows rfl (by decide) hinit)
  refine symEval_seq_left_false hUC.toPreClosed (fun h6 h1 => ?_) h7 h0
  refine symEval_seq_false hUC.toPreClosed (Mid := DeadVar "p") ?_ negA1_step_deref_p_false h6 h1
  intro _ _ _ _ h5 h2
  refine symEval_seq_step hUC.toPreClosed hDP (Mid := fun Ω => LockedXP Ω ∨ DeadVar "p" Ω)
    ?_ negA1_step_x99 h5 h2
  intro _ _ _ _ h4 h3
  refine symEval_seq_step hUC.toPreClosed hLP (Mid := fun Ω => LockedXP Ω ∨ DeadVar "p" Ω)
    ?_ negA1_step_catch_unwind h4 h3
  intro _ _ _ _ h3' h4'
  refine symEval_seq_step hUC.toPreClosed hLP (Mid := fun Ω => LockedXP Ω ∨ DeadVar "p" Ω)
    ?_ negA1_step_r_rebor_p h3' h4'
  intro _ _ _ _ h2' h5'
  refine symEval_seq_step hUC.toPreClosed hLP (Mid := UnrankedClean) ?_ negA1_step_p_bor_x h2' h5'
  intro _ _ _ _ h1' h6'
  exact symEval_seq_step hUC.toPreClosed hUC (symEval_skip_step hUC) negA1_step_x10 h1' h6'

/-- Declarative Stage 1a semantic borrow-checker rejection for §6.1.9 (a1). -/
theorem badAliasedCatchUnwind_no_borrowChecksSem {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSem negA1Prog fnEnv badAliasedCatchUnwindSymDecl f_sem := by
  rintro ⟨_, _, _, _, _, _, _, _, hinit, heval, _⟩
  exact badAliasedCatchUnwind_symEval_false hinit heval

/-- Declarative Stage 1b nested semantic borrow-checker rejection for §6.1.9 (a1). -/
theorem badAliasedCatchUnwind_no_borrowChecksSemNested {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSemNested negA1Prog fnEnv badAliasedCatchUnwindSymDecl f_sem := by
  rintro ⟨_, _, _, _, _, _, _, _, hinit, heval, _⟩
  exact badAliasedCatchUnwind_symEval_false hinit heval

/-- Stage 2b DAG stage-inapplicability lemma for §6.1.9 (a1) (`InitSymDag` rejects flat signatures). -/
theorem badAliasedCatchUnwind_no_borrowChecksSemDag {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSemDag negA1Prog fnEnv badAliasedCatchUnwindSymDecl f_sem := by
  rintro ⟨_, _, _, _, _, _, _, _, hinit, _⟩
  cases hinit with | mk hdag => exact hdag ⟨rfl, rfl⟩

/-- Unified `BorrowChecksSafeNested` rejection for §6.1.9 (a1) across all Stage 1a/1b/2b regimes. -/
theorem badAliasedCatchUnwind_no_borrowChecksSafeNested {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, BorrowChecksSafeNested negA1Prog fnEnv badAliasedCatchUnwindSymDecl f_sem := by
  rintro ⟨f_sem, h | h | ⟨_, h⟩⟩
  · exact badAliasedCatchUnwind_no_borrowChecksSem fnEnv ⟨f_sem, h⟩
  · exact badAliasedCatchUnwind_no_borrowChecksSemNested fnEnv ⟨f_sem, h⟩
  · exact badAliasedCatchUnwind_no_borrowChecksSemDag fnEnv ⟨f_sem, h⟩

/-! ### 6.1.9 (a2): Using a Moved Local `g` After a Call Whose Normal / `onUnwind` Edge Moved `g` -/

private abbrev NEG_A2_G   : TypedVar := Var.of "g" .int
private abbrev NEG_A2_U   : TypedVar := Var.of "u" .unit
private abbrev NEG_A2_RET : TypedVar := Var.of "ret" .int

/-- Callee stub `take_g(g: Int) -> ()` consuming `g` by move. -/
def takeGSig : LLBC.FunSig :=
  { name := "take_g", regions := [], params := [("g", .int)], retTy := .unit,
    emitBack := false, outlives := [] }
def takeGStub : LLBCSharp.FunDecl := ExternFunNested.stubOfSig takeGSig

/-- Ill-typed caller (§6.1.9 (a2)): moves `g` into `take_g(move g)` (whose call consumes `g`
    across normal and `onUnwind` edges) and subsequently attempts to read `g`. -/
def badUseMovedGDecl : LLBC.FunDecl :=
  { name := "bad_use_moved_g", regions := [], params := [NEG_A2_G.decl],
    locals := [NEG_A2_U.decl], retVar := NEG_A2_RET, retTy := .int,
    body := seq [call NEG_A2_U "take_g" [NEG_A2_G.moved],
                 NEG_A2_RET.assign_to NEG_A2_G.copied, ret] }

def badUseMovedGSymDecl : LLBCSharp.FunDecl :=
  (LLBCSharp.SafeFunDecl.ofDecl badUseMovedGDecl).toSymbolicFunDecl
def negA2Prog : LLBCSharp.Prog := [takeGStub, badUseMovedGSymDecl]
def negA2FnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv [("take_g", fun _ => .ret (.inl (.lit .unit, [])))] fun _ => none

/-- Executable borrow-checker rejection for §6.1.9 (a2). -/
theorem badUseMovedG_exec_rejects :
    LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      negA2Prog negA2FnEnv badUseMovedGSymDecl = none := by decide

/-- Ill-typed unwind-edge caller (§6.1.9 (a2), unwind-edge-only variant): moves `g` into
    `take_g(move g)` where the normal return path returns `0` cleanly, while `take_g`'s `onUnwind`
    edge attempts to read `copy g` before re-panicking. -/
def badUnwindEdgeUseMovedGDecl : LLBC.FunDecl :=
  { name := "bad_unwind_edge_use_moved_g", regions := [], params := [NEG_A2_G.decl],
    locals := [NEG_A2_U.decl], retVar := NEG_A2_RET, retTy := .int,
    body := seq [callUnwind NEG_A2_U "take_g" [NEG_A2_G.moved]
                   (seq [NEG_A2_RET.assign_to NEG_A2_G.copied, panic]),
                 NEG_A2_RET.assign_to (i 0), ret] }

def badUnwindEdgeUseMovedGSymDecl : LLBCSharp.FunDecl :=
  (LLBCSharp.SafeFunDecl.ofDecl badUnwindEdgeUseMovedGDecl).toSymbolicFunDecl
def negA2UnwindProg : LLBCSharp.Prog := [takeGStub, badUnwindEdgeUseMovedGSymDecl]

/-- Executable borrow-checker rejection for an unwind-edge-only use-after-move (`externMayUnwind := true`). -/
theorem badUnwindEdgeUseMovedG_exec_rejects :
    LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      negA2UnwindProg negA2FnEnv badUnwindEdgeUseMovedGSymDecl 200 (fun _ => Bool.true) = none := by decide

private theorem badUseMovedG_symEval_false {E : Effect} {fnEnv : LLBCSharp.FnEnv E}
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List SVal × List SProj}
    {paramVals : List SVal} {Ω₀ : SState}
    {S : List (LLBCSharp.Outcome × SState)}
    {K : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E))}
    {e_body : LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)}
    (hinit : LLBCSharp.InitSym badUseMovedGSymDecl absIds A_ext paramVals Ω₀)
    (heval : LLBCSharp.SymEvalStmtITree negA2Prog fnEnv Ω₀ badUseMovedGSymDecl.body S K e_body) :
    False := by
  have hΩ₀ : UnrankedClean Ω₀ := unrankedClean_of_initSym_noBorrows rfl (by decide) hinit
  refine symEval_seq_left_false closedPred_unrankedClean.toPreClosed (fun heval₁ h₀ => ?_) heval hΩ₀
  refine symEval_seq_false closedPred_unrankedClean.toPreClosed (Mid := DeadVar "g")
    (fun heval₂ h₁ => ?_)
    (fun heval_ass hd =>
      symEval_assign_false (closedPred_deadVar "g").toPreClosed
        (fun hd' hrv _ _ _ => deadVar_not_copy hd' hrv) heval_ass hd)
    heval₁ h₀
  refine symEval_seq_step closedPred_unrankedClean.toPreClosed (closedPred_deadVar "g")
    (fun hs => symEval_skip_step closedPred_unrankedClean hs)
    (fun heval_call huc =>
      symEval_call_step closedPred_unrankedClean.toPreClosed (closedPred_deadVar "g")
        (fun {_ _ _ fd _ As _ _ _ _} ⟨R, hV⟩ hfd hargs hinst hres _ _ hupd _ => by
          have hfd_eq : fd = takeGStub := by
            dsimp only [negA2Prog, LLBCSharp.Prog.findFun?, List.find?,
              takeGStub, ExternFunNested.stubOfSig, takeGSig] at hfd
            injection hfd with hE; exact hE.symm
          subst hfd_eq
          cases hargs with
          | cons hop hnil =>
            cases hnil
            cases hop with
            | move hres_g _ _ hupd_g =>
              cases hres_g
              injection hupd_g with hEg; subst hEg
              have hAs : As = [] := by
                rcases hinst with h1 | h2
                · cases h1 with
                  | @mk _ A_out ids _ hlen _ _ _ _ hout =>
                    have hids : ids = [] := List.eq_nil_of_length_eq_zero hlen
                    have hs : (A_out LLBCSharp.staticRegion).1 = [] :=
                      projOutput_noBorrows_abs_empty hout rfl _
                    simp [takeGStub, ExternFunNested.stubOfSig, takeGSig, hids, hs]
                  | mkNested hne => exact False.elim (hne rfl)
                · cases h2 with
                  | mk hdag => exact False.elim (hdag ⟨rfl, rfl⟩)
              subst hAs
              cases hres
              injection hupd with hEu; subst hEu
              exact deadVar_of_bot (τ := .int)
                (by simp [LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.set_apply, LLBCSharp.toSymbolicTy])
                (fun A hA ℓ τ' Rr hp =>
                  (hV.absProjOk A (by simpa [LLBCSharp.State.pushAbsList] using hA)
                    (.pendingProjBorrows ℓ τ' Rr) hp).1)
                (fun A hA hs =>
                  have hA' := by simpa [LLBCSharp.State.pushAbsList] using hA
                  ⟨(hV.staticOk A hA' hs).2.1, (hV.staticOk A hA' hs).2.2⟩))
        heval_call huc)
    heval₂ h₁

/-- Declarative Stage 1a semantic borrow-checker rejection for §6.1.9 (a2). -/
theorem badUseMovedG_no_borrowChecksSem {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSem negA2Prog fnEnv badUseMovedGSymDecl f_sem := by
  rintro ⟨_, _, _, _, _, _, _, _, hinit, heval, _⟩
  exact badUseMovedG_symEval_false hinit heval

/-- Declarative Stage 1b nested semantic borrow-checker rejection for §6.1.9 (a2). -/
theorem badUseMovedG_no_borrowChecksSemNested {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSemNested negA2Prog fnEnv badUseMovedGSymDecl f_sem := by
  rintro ⟨_, _, _, _, _, _, _, _, hinit, heval, _⟩
  exact badUseMovedG_symEval_false hinit heval

/-- Stage 2b DAG stage-inapplicability lemma for §6.1.9 (a2) (`InitSymDag` rejects flat signatures). -/
theorem badUseMovedG_no_borrowChecksSemDag {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSemDag negA2Prog fnEnv badUseMovedGSymDecl f_sem := by
  rintro ⟨_, _, _, _, _, _, _, _, hinit, _⟩
  cases hinit with | mk hdag => exact hdag ⟨rfl, rfl⟩

/-- Unified `BorrowChecksSafeNested` rejection for §6.1.9 (a2) across all Stage 1a/1b/2b regimes. -/
theorem badUseMovedG_no_borrowChecksSafeNested {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, BorrowChecksSafeNested negA2Prog fnEnv badUseMovedGSymDecl f_sem := by
  rintro ⟨f_sem, h | h | ⟨_, h⟩⟩
  · exact badUseMovedG_no_borrowChecksSem fnEnv ⟨f_sem, h⟩
  · exact badUseMovedG_no_borrowChecksSemNested fnEnv ⟨f_sem, h⟩
  · exact badUseMovedG_no_borrowChecksSemDag fnEnv ⟨f_sem, h⟩

/-! ### 6.1.9 (b): Missing `'1 : '0` Outlives When Storing `&'1 mut Int` into `&'2 mut &'0 mut Int` Before `.panic` -/

private abbrev NEG_B_X   : TypedVar := Var.of "x" (.refMut 1 .int)
private abbrev NEG_B_PP  : TypedVar := Var.of "pp" (.refMut 2 (.refMut 0 .int))
private abbrev NEG_B_RET : TypedVar := Var.of "ret" .unit

/-- Ill-typed Stage 2b DAG callback (§6.1.9 (b)): stores short-lived `&'1 mut Int` into
    `&'2 mut &'0 mut Int` (`*pp = &mut *x`) and panics, **without** `'1 : '0` (`outlives := []`).
    Allowing this across `catch_unwind` would let a dangling `'1` borrow escape into `'0`! -/
def badRetargetNoOutlivesDecl : LLBC.FunDecl :=
  { name := "bad_retarget_no_outlives", regions := [0, 1, 2],
    params := [NEG_B_X.decl, NEG_B_PP.decl], locals := [],
    retVar := NEG_B_RET, retTy := .unit, outlives := [],
    body := .seq (NEG_B_PP.deref.assign_to (NEG_B_X.deref.borrowed Mut)) panic }

def badRetargetNoOutlivesSymDecl : LLBCSharp.FunDecl :=
  (LLBCSharp.SafeFunDecl.ofDecl badRetargetNoOutlivesDecl).toSymbolicFunDecl
def negBProg : LLBCSharp.Prog := [badRetargetNoOutlivesSymDecl]
def negBFnEnv : LLBCSharp.FnEnv EmptyE := fun _ => none

/-- Executable Stage 2b DAG borrow-checker rejection for §6.1.9 (b). -/
theorem badRetargetNoOutlives_exec_rejects :
    LLBCSharp.synthesizeFunSemDagITree? (E := EmptyE) (fun _ _ => none)
      negBProg negBFnEnv badRetargetNoOutlivesSymDecl = none := by decide

/-- Executable Stage 1b nested semantic rejection (first conjunct) and Stage 1a flat stage-guard
    rejection (second conjunct, `nestedInnerRegions ≠ []`) for §6.1.9 (b). -/
theorem badRetargetNoOutlives_exec_nested_rejects :
    LLBCSharp.synthesizeFunSemNestedITree? (E := EmptyE) (fun _ _ => none)
      negBProg negBFnEnv badRetargetNoOutlivesSymDecl = none ∧
    LLBCSharp.synthesizeFunSemITree? (E := EmptyE) (fun _ _ => none)
      negBProg negBFnEnv badRetargetNoOutlivesSymDecl = none := ⟨by decide, by decide⟩

section NegBDeclarativeRejection

private def SimpleDeadVar (x : LLBCSharp.Var) (Ω : SState) : Prop :=
  ∃ τ, Ω (.var x) = some (.bot τ)

private theorem not_root_var_of_lookup_nonBot {x : LLBCSharp.Var} {τ_x : STy}
    {Ω : SState} {h : SHole} {u : SVal}
    (hx : Ω (.var x) = some (.bot τ_x)) (hlook : Ω.lookup h = some u)
    (hnb : ∀ τ, u ≠ .bot τ) : h.root ≠ .id (.var x) := by
  intro hr
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h
  rw [hlook, hr] at hroot
  simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hx, Option.bind_some] at hroot
  rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
  · rw [h0] at hroot; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hroot
    exact hnb τ_x hroot
  · rw [h1, LLBCSharp.Val.lookup_prepend] at hroot; cases δ <;> simp [LLBCSharp.Val.lookup] at hroot

private theorem var_eq_of_update_ne_root {x : LLBCSharp.Var} {Ω Ω' : SState} {h : SHole} {w : SVal}
    (hne : h.root ≠ .id (.var x)) (hupd : Ω.update h w = some Ω') :
    Ω' (.var x) = Ω (.var x) := by
  rcases LLBCSharp.IrisWP.State.update_eq_root_cases hupd with ⟨id₀, rfl, _, _⟩ | ⟨_, _, _, _, hru⟩
  · simp only [LLBCSharp.State.update, Option.some.injEq] at hupd; subst hupd
    have hne_id : (LLBCSharp.Ident.var x == id₀) = Bool.false :=
      beq_false_of_ne fun he => hne (congrArg LLBCSharp.HoleRoot.id he.symm)
    simp [LLBCSharp.State.set_apply, hne_id]
  · cases hr : h.root with
    | abs aid _ =>
      rw [hr] at hru; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.update] at hru
      cases hf : Ω.findAbs? aid <;> simp [hf] at hru
      rcases hru with ⟨_, rfl⟩; rfl
    | id id₀ =>
      rw [hr] at hru; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.update, Option.some.injEq] at hru
      subst hru
      have hne_id : (LLBCSharp.Ident.var x == id₀) = Bool.false :=
        beq_false_of_ne fun he => hne (hr.trans (congrArg LLBCSharp.HoleRoot.id he.symm))
      simp [LLBCSharp.State.set_apply, hne_id]

private theorem var_eq_of_releaseAbsVals {x : LLBCSharp.Var} {Ω Ω_mid : SState} {vs : List SVal}
    {pairs : List (LLBCSharp.Unnamed × SSymId × STy)}
    {shrPairs : List (LLBCSharp.Unnamed × SLoan × STy)}
    (hrel : LLBCSharp.ReleaseAbsValsI Ω vs Ω_mid pairs shrPairs) :
    Ω_mid (.var x) = Ω (.var x) := by
  induction hrel <;> simp_all [LLBCSharp.State.set_apply]

private theorem var_eq_of_releaseAbsValsNested {x : LLBCSharp.Var} {projs : List SProj}
    {Ω Ω_mid : SState} {vs : List SVal}
    {pairs : List (LLBCSharp.Unnamed × SSymId × STy)}
    {nestedPairs : List (LLBCSharp.Unnamed × SLoan × SSymId × STy)}
    {shrPairs : List (LLBCSharp.Unnamed × SLoan × STy)}
    (hrel : LLBCSharp.ReleaseAbsValsNestedI projs Ω vs Ω_mid pairs nestedPairs shrPairs) :
    Ω_mid (.var x) = Ω (.var x) := by
  induction hrel <;> simp_all [LLBCSharp.State.resolvePendingLoanProjs, state_get_with_abs, LLBCSharp.State.set_apply]

private theorem var_eq_of_releaseAbsProjs {x : LLBCSharp.Var} {Ω_mid Ω_p : SState}
    {projs : List SProj} {links : List LLBCSharp.ProjReleaseLink}
    (hrel : LLBCSharp.ReleaseAbsProjsI Ω_mid projs Ω_p links) :
    Ω_p (.var x) = Ω_mid (.var x) := by
  induction hrel <;> simp_all [LLBCSharp.State.updateAbsProjs, state_get_with_abs]

private theorem preClosed_simpleDeadVar (x : LLBCSharp.Var) : PreClosed (SimpleDeadVar x) where
  expandLeft := by
    rintro Ω Ω' ⟨τ, hx⟩ ⟨_, _, _, _, _, _, hlook, _, hupd₀, _, _, rfl⟩
    exact ⟨τ, (var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hlook (fun _ h => nomatch h)) hupd₀) ▸ hx⟩
  reorg := fun hd hr => by
    induction hr with
    | endMutBorrow hloan hbor _ _ _ hupd₁ hupd₂ =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, (var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hloan (fun _ h => nomatch h)) hupd₂).trans
        (var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hbor (fun _ h => nomatch h)) hupd₁) ▸ hx⟩
    | endSharedReservedBorrow hlook hv _ _ _ hupd =>
      obtain ⟨τ, hx⟩ := hd; obtain ⟨_, hor⟩ := hv
      exact ⟨τ, var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hlook
        (fun _ h => by rcases hor with rfl | rfl <;> cases h)) hupd ▸ hx⟩
    | endSharedLoan hlook _ hupd | expandPair _ hlook _ _ _ hupd
    | dropStaticMut hlook _ _ _ _ _ _ _ _ hupd =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hlook (fun _ h => nomatch h)) hupd ▸ hx⟩
    | expandSymPair _ hlook _ _ _ hupd | expandSymRefMut _ hlook _ _ _ hupd
    | expandSymRefMutNested _ hlook _ _ _ _ _ _ _ hupd | expandSymRef _ hlook _ _ _ _ hupd =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hlook (fun _ h => nomatch h)) hupd ▸ hx⟩
    | activateReserved hloan hbor _ _ _ _ _ _ _ hupd₁ hupd₂ =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, (var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hloan (fun _ h => nomatch h)) hupd₂).trans
        (var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hbor (fun _ h => nomatch h)) hupd₁) ▸ hx⟩
    | endAbstraction _ _ _ _ _ hrel hrelProjs =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, (var_eq_of_releaseAbsProjs hrelProjs).trans (var_eq_of_releaseAbsVals hrel) ▸ hx⟩
    | endAbstractionNested _ _ _ _ hrel hrelProjs =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, (var_eq_of_releaseAbsProjs hrelProjs).trans (var_eq_of_releaseAbsValsNested hrel) ▸ hx⟩
    | splitPendingMutBorrow hloan _ hbor _ _ _ _ hupd₁ hupd₂
    | splitPendingMutBorrowMulti _ _ _ hloan _ hbor _ _ _ _ hupd₁ hupd₂ =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, (var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hloan (fun _ h => nomatch h)) hupd₂).trans
        (var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hbor (fun _ h => nomatch h)) hupd₁) ▸ hx⟩
    | freezeStatic hlook _ _ _ hupd =>
      obtain ⟨τ, hx⟩ := hd
      exact ⟨τ, var_eq_of_update_ne_root (not_root_var_of_lookup_nonBot hx hlook (fun _ h => nomatch h)) hupd ▸ hx⟩
    | dropStaticLoanMut => obtain ⟨τ, hx⟩ := hd; exact ⟨τ, hx⟩
    | clearStaticAbs => obtain ⟨τ, hx⟩ := hd; exact ⟨τ, hx⟩
    | none => exact hd
    | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hd)

private def isNegBVal : SVal → Bool
  | .sym _ .int | .symB _ (.refMut _ .int) | .bot .unit | .ignored _ | .loanMut _ _ => Bool.true
  | .borrowMut _ w => isNegBVal w
  | _ => Bool.false

private theorem isNegBVal_of_valLookup {v u : SVal} {vh : LLBCSharp.ValHole}
    (hv : isNegBVal v = Bool.true) (hlk : v.lookup vh = some u) : isNegBVal u = Bool.true := by
  induction v generalizing vh with
  | borrowMut _ w ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hv
    · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
      exact ih hv hlk
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hv
    · rw [LLBCSharp.Val.lookup_prepend] at hlk
      first | (simp [isNegBVal] at hv; done) | (cases δ <;> simp [LLBCSharp.Val.lookup] at hlk)

private theorem not_isNegBVal_symB_nested {σ : SSymId} {r : LLBCSharp.RegionVar} {τ₀ : STy}
    (hb : isNegBVal (.symB σ (.refMut r τ₀)) = Bool.true) (hbor : τ₀.hasBorrows = Bool.true) : False := by
  cases τ₀ <;> cases hb; cases hbor

private def NegBAbsShape (id_p0 id_m0 id_m1 id_m2 : LLBCSharp.AbsId)
    (ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 : SLoan) (_σ_ext_pp : SSymId)
    (m0Vals : List SVal) (m0Projs : List SProj) (As : List SAbs) : Prop :=
  ∃ A_p0 A_m0 A_m1 A_m2, As = [A_p0, A_m0, A_m1, A_m2] ∧
    A_p0.absId = id_p0 ∧ A_p0.regions = [0] ∧ A_p0.vals = [] ∧
      A_p0.projs = [.pendingProjLoans ℓ_ext_pp (.refMut 0 .int) [0],
                    .pendingProjBorrows ℓ_pp0 (.refMut 0 .int) [0]] ∧ A_p0.waitsOn = [id_m2] ∧
    A_m0.absId = id_m0 ∧ A_m0.regions = [0] ∧ A_m0.vals = m0Vals ∧
      A_m0.projs = m0Projs ∧ A_m0.waitsOn = [id_p0] ∧
    A_m1.absId = id_m1 ∧ A_m1.regions = [1] ∧
      A_m1.vals = [.borrowMut ℓ_ext_x (.ignored .int), .loanMut ℓ_x0 .int] ∧
      A_m1.projs = [] ∧ A_m1.waitsOn = [] ∧
    A_m2.absId = id_m2 ∧ A_m2.regions = [2] ∧
      A_m2.vals = [.borrowMut ℓ_ext_pp (.ignored (.refMut 0 .int)), .loanMut ℓ_pp0 (.refMut 0 .int)] ∧
      A_m2.projs = [] ∧ A_m2.waitsOn = []

private def NegBLive (id_p0 id_m0 id_m1 id_m2 : LLBCSharp.AbsId)
    (ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 : SLoan) (σ_x0 σ_ext_pp : SSymId) (Ω : SState) : Prop :=
  [id_m0, id_m1, id_m2, id_p0].Nodup ∧
  [ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0].Nodup ∧
  Ω (.var "x") = some (.borrowMut ℓ_x0 (.sym σ_x0 .int)) ∧
  Ω (.var "ret") = some (.bot .unit) ∧
  (∀ id, id ≠ .var "x" → id ≠ .var "pp" → id ≠ .var "ret" → Ω id = none) ∧
  ((∃ σ_pp0, σ_pp0 ≠ σ_ext_pp ∧
      Ω (.var "pp") = some (.borrowMut ℓ_pp0 (.symB σ_pp0 (.refMut 0 .int))) ∧
      NegBAbsShape id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_ext_pp
        [] [.projBorrows σ_ext_pp (.refMut 0 .int) [0], .projLoans σ_pp0 (.refMut 0 .int) [0]] Ω.abs) ∨
   (∃ ℓ_exp σ_0, [ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0, ℓ_exp].Nodup ∧
      Ω (.var "pp") = some (.borrowMut ℓ_pp0 (.borrowMut ℓ_exp (.sym σ_0 .int))) ∧
      NegBAbsShape id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_ext_pp
        [.loanMut ℓ_exp .int] [.projBorrows σ_ext_pp (.refMut 0 .int) [0]] Ω.abs))

private theorem NegBLive.isNegBVal_of_lookup {id_p0 id_m0 id_m1 id_m2 : LLBCSharp.AbsId}
    {ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 : SLoan} {σ_x0 σ_ext_pp : SSymId} {Ω : SState}
    (hlive : NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω)
    {h : SHole} {u : SVal} (hlook : Ω.lookup h = some u) : isNegBVal u = Bool.true := by
  obtain ⟨_, _, hx, hret, hother, hbr⟩ := hlive
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h; rw [hlook] at hroot
  cases hrt : Ω.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt] at hroot
  | some v_r =>
    rw [hrt, Option.bind_some] at hroot
    refine isNegBVal_of_valLookup ?_ hroot.symm
    cases hr : h.root with
    | id id₀ =>
      rw [hr] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
      by_cases h1 : id₀ = .var "x"
      · subst h1; rw [hx] at hrt; injection hrt with hE; subst hE; rfl
      · by_cases h2 : id₀ = .var "pp"
        · subst h2
          rcases hbr with ⟨_, _, hpp, _⟩ | ⟨_, _, _, hpp, _⟩ <;>
            (rw [hpp] at hrt; injection hrt with hE; subst hE; rfl)
        · by_cases h3 : id₀ = .var "ret"
          · subst h3; rw [hret] at hrt; injection hrt with hE; subst hE; rfl
          · rw [hother id₀ h1 h2 h3] at hrt; cases hrt
    | abs aid idx =>
      rw [hr] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
      cases hf : Ω.findAbs? aid <;> simp [hf] at hrt
      rename_i A; have hAm := List.mem_of_find?_eq_some hf; have hvm := List.mem_of_getElem? hrt
      rcases hbr with ⟨_, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩ |
        ⟨_, _, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩ <;>
      (rw [habs] at hAm; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hAm;
       rcases hAm with rfl | rfl | rfl | rfl <;>
         simp only [hp0v, hm0v, hm1v, hm2v, List.mem_cons, List.not_mem_nil, _root_.or_false] at hvm <;>
         try (rcases hvm with rfl | rfl <;> rfl) <;> try (subst hvm; rfl))

private theorem NegBLive.abs_not_static_and_not_endable {id_p0 id_m0 id_m1 id_m2 : LLBCSharp.AbsId}
    {ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 : SLoan} {σ_x0 σ_ext_pp : SSymId} {Ω : SState}
    (hlive : NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω)
    {A : SAbs} (hA : A ∈ Ω.abs) :
    A.isStatic = Bool.false ∧ ¬ (A.waitsOn = [] ∧ A.hasNoActiveLoans = Bool.true) := by
  obtain ⟨_, _, _, _, _, hbr⟩ := hlive
  have hst : ∀ r : LLBCSharp.RegionVar, r ∈ ([0, 1, 2] : List LLBCSharp.RegionVar) →
      ([r] == [LLBCSharp.staticRegion]) = Bool.false := by decide
  rcases hbr with ⟨_, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, hp0r, _, _, hp0w, _, hm0r, _, _, hm0w, _, hm1r, hm1v, _, _, _, hm2r, hm2v, _, _⟩ |
    ⟨_, _, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, hp0r, _, _, hp0w, _, hm0r, _, _, hm0w, _, hm1r, hm1v, _, _, _, hm2r, hm2v, _, _⟩ <;>
  (rw [habs] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA;
   rcases hA with rfl | rfl | rfl | rfl
   · exact ⟨by simp [LLBCSharp.RegionAbs.isStatic, hp0r, hst 0 (by decide)], fun ⟨hw, _⟩ => by simp [hp0w] at hw⟩
   · exact ⟨by simp [LLBCSharp.RegionAbs.isStatic, hm0r, hst 0 (by decide)], fun ⟨hw, _⟩ => by simp [hm0w] at hw⟩
   · exact ⟨by simp [LLBCSharp.RegionAbs.isStatic, hm1r, hst 1 (by decide)],
       fun ⟨_, hnl⟩ => by simp [LLBCSharp.RegionAbs.hasNoLoans, hm1v, LLBCSharp.Val.hasNoLoans] at hnl⟩
   · exact ⟨by simp [LLBCSharp.RegionAbs.isStatic, hm2r, hst 2 (by decide)],
       fun ⟨_, hnl⟩ => by simp [LLBCSharp.RegionAbs.hasNoLoans, hm2v, LLBCSharp.Val.hasNoLoans] at hnl⟩)

private theorem NegBLive.clear_borrow_to_simpleDead {id_p0 id_m0 id_m1 id_m2 : LLBCSharp.AbsId}
    {ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 : SLoan} {σ_x0 σ_ext_pp : SSymId} {Ω Ω₁ Ω₂ : SState}
    (hlive : NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω)
    {h_loan h_borrow : SHole} {ℓ : SLoan} {τ τ_bot : STy} {v w_l : SVal}
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot τ_bot) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan w_l = some Ω₂) :
    SimpleDeadVar "x" Ω₂ ∨ SimpleDeadVar "pp" Ω₂ := by
  obtain ⟨_, _, hx, hret, hother, hbr⟩ := hlive
  have hloan_not_var : ∀ y : LLBCSharp.Var, h_loan.root ≠ .id (.var y) := by
    intro y hr
    have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h_loan
    rw [hloan, hr] at hroot; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hroot
    have hnoLM : ∀ w : SVal, (w = .borrowMut ℓ_x0 (.sym σ_x0 .int) ∨ w = .bot .unit ∨
        (∃ s, w = .borrowMut ℓ_pp0 (.symB s (.refMut 0 .int))) ∨
        (∃ l s, w = .borrowMut ℓ_pp0 (.borrowMut l (.sym s .int)))) →
        ∀ vh, w.lookup vh ≠ some (.loanMut ℓ τ) := by
      rintro w (rfl | rfl | ⟨s, rfl⟩ | ⟨l, s, rfl⟩) vh hlk
      · rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · cases hlk
        · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
          rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
          · cases hlk
          · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlk
      · rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
        · cases hlk
        · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
      · rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · cases hlk
        · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
          rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
          · cases hlk
          · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlk
      · rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · cases hlk
        · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
          rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, vh'', rfl⟩
          · cases hlk
          · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlk
            rcases LLBCSharp.Hole.ValHole.cases_head vh'' with rfl | ⟨δ₃, _, rfl⟩
            · cases hlk
            · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₃ <;> simp [LLBCSharp.Val.lookup] at hlk
    by_cases h1 : y = "x"
    · subst h1; rw [hx, Option.bind_some] at hroot; exact hnoLM _ (.inl rfl) _ hroot.symm
    · by_cases h2 : y = "pp"
      · subst h2
        rcases hbr with ⟨s, _, hpp, _⟩ | ⟨l, s, _, hpp, _⟩
        · rw [hpp, Option.bind_some] at hroot; exact hnoLM _ (.inr (.inr (.inl ⟨s, rfl⟩))) _ hroot.symm
        · rw [hpp, Option.bind_some] at hroot; exact hnoLM _ (.inr (.inr (.inr ⟨l, s, rfl⟩))) _ hroot.symm
      · by_cases h3 : y = "ret"
        · subst h3; rw [hret, Option.bind_some] at hroot; exact hnoLM _ (.inr (.inl rfl)) _ hroot.symm
        · rw [hother (.var y) (by simpa using h1) (by simpa using h2) (by simpa using h3)] at hroot; cases hroot
  have hbor_var : h_borrow = .id (.var "x") ∨ h_borrow = .id (.var "pp") := by
    have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h_borrow; rw [hbor] at hroot
    cases hrb : h_borrow.root with
    | abs aid idx =>
      have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
        intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
      rw [hin hrb] at hnotInAbs; cases hnotInAbs
    | id id₀ =>
      rw [hrb] at hroot; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hroot
      have hhere : LLBCSharp.holeToValHole h_borrow = .here := by
        rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_borrow) with h0 | ⟨δ, vh', h1⟩
        · exact h0
        · exfalso
          have hib := holeToValHole_insideBorrowedValue h_borrow
          rw [h1, insideBorrowedValue_prepend, hnotInBor] at hib
          cases hv0 : Ω id₀ with
          | none => rw [hv0] at hroot; cases hroot
          | some w0 =>
            rw [hv0, Option.bind_some, h1, LLBCSharp.Val.lookup_prepend] at hroot
            by_cases h1' : id₀ = .var "x"
            · subst h1'; rw [hx] at hv0; injection hv0 with hE; subst hE
              cases δ <;> simp [LLBCSharp.Val.lookup] at hroot; simp [LLBCSharp.ValStep.isBorrowed] at hib
            · by_cases h2' : id₀ = .var "pp"
              · subst h2'
                rcases hbr with ⟨_, _, hpp, _⟩ | ⟨_, _, _, hpp, _⟩ <;>
                  (rw [hpp] at hv0; injection hv0 with hE; subst hE;
                   cases δ <;> simp [LLBCSharp.Val.lookup] at hroot; simp [LLBCSharp.ValStep.isBorrowed] at hib)
              · by_cases h3' : id₀ = .var "ret"
                · subst h3'; rw [hret] at hv0; injection hv0 with hE; subst hE
                  cases δ <;> simp [LLBCSharp.Val.lookup] at hroot
                · rw [hother id₀ h1' h2' h3'] at hv0; cases hv0
      have h_eq : h_borrow = .id id₀ := by simpa [hrb, LLBCSharp.Hole.ofRoot] using hole_eq_of_valHole_here hhere
      by_cases h1' : id₀ = .var "x"
      · exact .inl (h_eq.trans (congrArg LLBCSharp.Hole.id h1'))
      · by_cases h2' : id₀ = .var "pp"
        · exact .inr (h_eq.trans (congrArg LLBCSharp.Hole.id h2'))
        · by_cases h3' : id₀ = .var "ret"
          · subst h3'; rw [h_eq] at hbor; simp [LLBCSharp.State.lookup, hret] at hbor
          · rw [h_eq] at hbor; simp [LLBCSharp.State.lookup, hother id₀ h1' h2' h3'] at hbor
  rcases hbor_var with rfl | rfl
  · injection hupd₁ with hE₁; subst hE₁
    exact .inl ⟨τ_bot, (var_eq_of_update_ne_root (hloan_not_var "x") hupd₂).trans (by simp [LLBCSharp.State.set_apply])⟩
  · injection hupd₁ with hE₁; subst hE₁
    exact .inr ⟨τ_bot, (var_eq_of_update_ne_root (hloan_not_var "pp") hupd₂).trans (by simp [LLBCSharp.State.set_apply])⟩

private theorem preClosed_negBPre (id_p0 id_m0 id_m1 id_m2 : LLBCSharp.AbsId)
    (ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 : SLoan) (σ_x0 σ_ext_pp : SSymId) :
    PreClosed (fun Ω =>
      NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω ∨
      (SimpleDeadVar "x" Ω ∨ SimpleDeadVar "pp" Ω)) := by
  have hDead : PreClosed (fun Ω => SimpleDeadVar "x" Ω ∨ SimpleDeadVar "pp" Ω) :=
    (preClosed_simpleDeadVar "x").or (preClosed_simpleDeadVar "pp")
  have hLiveReorg : ∀ {Ω Ω'},
      NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω →
      LLBCSharp.ReorgCoreI .llbcSharp Ω Ω' →
      NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω' ∨
      (SimpleDeadVar "x" Ω' ∨ SimpleDeadVar "pp" Ω') := by
    intro Ω Ω' hlive hr
    induction hr with
    | none => exact .inl hlive
    | seq _ h₂ ih₁ ih₂ => exact (ih₁ hlive).elim ih₂ (fun hd₁ => .inr (hDead.reorg hd₁ h₂))
    | endSharedReservedBorrow hlook hv =>
      obtain ⟨_, rfl | rfl⟩ := hv <;> exact False.elim (Bool.noConfusion (hlive.isNegBVal_of_lookup hlook))
    | endSharedLoan hlook =>
      exact False.elim (Bool.noConfusion (hlive.isNegBVal_of_lookup hlook))
    | activateReserved hloan =>
      exact False.elim (Bool.noConfusion (hlive.isNegBVal_of_lookup hloan))
    | expandPair _ hlook =>
      exact False.elim (Bool.noConfusion (hlive.isNegBVal_of_lookup hlook))
    | expandSymPair _ hlook =>
      exact False.elim (Bool.noConfusion (hlive.isNegBVal_of_lookup hlook))
    | expandSymRefMutNested _ hlook hbor =>
      exact False.elim (not_isNegBVal_symB_nested (hlive.isNegBVal_of_lookup hlook) hbor)
    | expandSymRef _ hlook =>
      exact False.elim (Bool.noConfusion (hlive.isNegBVal_of_lookup hlook))
    | endAbstraction _ hA hnl hw =>
      exact False.elim ((hlive.abs_not_static_and_not_endable (List.mem_of_find?_eq_some hA)).2 ⟨hw, hnl⟩)
    | endAbstractionNested _ hA hnl hw =>
      exact False.elim ((hlive.abs_not_static_and_not_endable (List.mem_of_find?_eq_some hA)).2 ⟨hw, hnl⟩)
    | dropStaticMut _ _ _ _ hA hs =>
      exact False.elim (by rw [(hlive.abs_not_static_and_not_endable hA).1] at hs; cases hs)
    | dropStaticLoanMut hA hs =>
      exact False.elim (by rw [(hlive.abs_not_static_and_not_endable (List.mem_of_find?_eq_some hA)).1] at hs; cases hs)
    | freezeStatic _ _ hnotAbs _ hupd _ hA hs =>
      exact False.elim (by
        rw [(hlive.abs_not_static_and_not_endable
          (LLBCSharp.State.update_abs_eq_of_not_insideAbs hnotAbs hupd ▸ List.mem_of_find?_eq_some hA)).1] at hs
        cases hs)
    | clearStaticAbs hA hs =>
      exact False.elim (by rw [(hlive.abs_not_static_and_not_endable (List.mem_of_find?_eq_some hA)).1] at hs; cases hs)
    | endMutBorrow hloan hbor hnb hna _ hupd₁ hupd₂ =>
      exact .inr (hlive.clear_borrow_to_simpleDead hloan hbor hnb hna hupd₁ hupd₂)
    | splitPendingMutBorrow hloan _ hbor hnb hna _ _ hupd₁ hupd₂ =>
      exact .inr ((hlive.clear_borrow_to_simpleDead hloan hbor hnb hna hupd₁ hupd₂).imp
        (fun ⟨τ, hx⟩ => ⟨τ, hx⟩) (fun ⟨τ, hp⟩ => ⟨τ, hp⟩))
    | splitPendingMutBorrowMulti _ _ _ hloan _ hbor hnb hna _ _ hupd₁ hupd₂ =>
      exact .inr ((hlive.clear_borrow_to_simpleDead hloan hbor hnb hna hupd₁ hupd₂).imp
        (fun ⟨τ, hx⟩ => ⟨τ, hx⟩) (fun ⟨τ, hp⟩ => ⟨τ, hp⟩))
    | @expandSymRefMut Ω₀ Ω₁ h_e ownerId A_owner ℓ_e σ_e σ₀ r_e τ₀ R_e pre suf _ hlook _ hfreshL _ hupd _ howner _ hprojs _ _ hnotAbs =>
      obtain ⟨hnd_id, hnd_l, hx, hret, hother, hbr⟩ := hlive
      have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω₀ h_e; rw [hlook] at hroot
      cases hr : h_e.root with
      | abs aid idx =>
        have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
          intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
        rw [hin hr] at hnotAbs; cases hnotAbs
      | id id₀ =>
        rw [hr] at hroot; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hroot
        rcases hbr with ⟨σ_pp0, hs_ne, hpp, A_p0, A_m0, A_m1, A_m2, habs,
            hp0id, hp0r, hp0v, hp0p, hp0w, hm0id, hm0r, hm0v, hm0p, hm0w,
            hm1id, hm1r, hm1v, hm1p, hm1w, hm2id, hm2r, hm2v, hm2p, hm2w⟩ |
          ⟨ℓ_exp, σ_0, _, hpp, _, _, _, _, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩
        · have hid_pp : id₀ = .var "pp" := by
            by_cases h1 : id₀ = .var "x"
            · subst h1; rw [hx, Option.bind_some] at hroot
              rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_e) with h0 | ⟨δ, vh', h1⟩
              · rw [h0] at hroot; cases hroot
              · rw [h1, LLBCSharp.Val.lookup_prepend] at hroot; cases δ <;> simp [LLBCSharp.Val.lookup] at hroot
                rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
                · cases hroot
                · rw [LLBCSharp.Val.lookup_prepend] at hroot; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hroot
            · by_cases h2 : id₀ = .var "pp"
              · exact h2
              · by_cases h3 : id₀ = .var "ret"
                · subst h3; rw [hret, Option.bind_some] at hroot
                  rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_e) with h0 | ⟨δ, _, h1⟩
                  · rw [h0] at hroot; cases hroot
                  · rw [h1, LLBCSharp.Val.lookup_prepend] at hroot; cases δ <;> simp [LLBCSharp.Val.lookup] at hroot
                · rw [hother id₀ h1 h2 h3] at hroot; cases hroot
          subst hid_pp; rw [hpp, Option.bind_some] at hroot
          have hvh_eq : LLBCSharp.holeToValHole h_e = .step .here .borrowMut ∧ σ_e = σ_pp0 ∧ r_e = 0 ∧ τ₀ = .int := by
            rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_e) with h0 | ⟨δ, vh', h1⟩
            · rw [h0] at hroot; cases hroot
            · rw [h1, LLBCSharp.Val.lookup_prepend] at hroot; cases δ <;> simp [LLBCSharp.Val.lookup] at hroot
              rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
              · simp only [LLBCSharp.Val.lookup, Option.some.injEq, LLBCSharp.Val.symB.injEq,
                  LLBCSharp.Ty.refMut.injEq] at hroot
                exact ⟨h1, hroot.1, hroot.2.1, hroot.2.2⟩
              · rw [LLBCSharp.Val.lookup_prepend] at hroot; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hroot
          rcases hvh_eq with ⟨hvh_e, hse, hre, hte⟩
          subst σ_e r_e τ₀
          have hhe_eq : h_e = .step (.id (.var "pp")) .borrowMut := by
            cases h_e with
            | id _ => cases hvh_e
            | abs _ _ => cases hr
            | step h_in δ =>
              simp only [LLBCSharp.holeToValHole, LLBCSharp.ValHole.step.injEq] at hvh_e
              rcases hvh_e with ⟨h0, rfl⟩
              simp only [LLBCSharp.Hole.root] at hr
              have hin_eq := hole_eq_of_valHole_here h0
              rw [hr] at hin_eq; exact congrArg (LLBCSharp.Hole.step · .borrowMut) hin_eq
          subst h_e
          simp only [LLBCSharp.State.update, LLBCSharp.State.lookup, hpp, Option.some.injEq] at hupd
          subst Ω₁
          have habs₁ : (Ω₀.set (.var "pp") (.borrowMut ℓ_pp0 (.borrowMut ℓ_e (.sym σ₀ .int)))).abs =
              [A_p0, A_m0, A_m1, A_m2] := habs
          have hAown_mem : A_owner ∈ [A_p0, A_m0, A_m1, A_m2] := habs₁ ▸ List.mem_of_find?_eq_some howner
          have hown_eq : A_owner = A_m0 := by
            have hmem_pl : LLBCSharp.AbsProj.projLoans σ_pp0 (.refMut 0 .int) R_e ∈ A_owner.projs := by simp [hprojs]
            simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hAown_mem
            rcases hAown_mem with rfl | rfl | rfl | rfl
            · simp [hp0p] at hmem_pl
            · rfl
            · simp [hm1p] at hmem_pl
            · simp [hm2p] at hmem_pl
          subst A_owner
          have hoid : ownerId = id_m0 := by
            have hb := List.find?_some howner; simp only [beq_iff_eq] at hb; exact hb.symm.trans hm0id
          subst ownerId
          have hpre_suf : pre ++ suf = [.projBorrows σ_ext_pp (.refMut 0 .int) [0]] := by
            rw [hm0p] at hprojs
            rcases pre with _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩ <;> simp at hprojs
            rcases hprojs with ⟨rfl, _, rfl⟩; rfl
          have hnd5 : [ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0, ℓ_e].Nodup := by
            have hne1 : ℓ_e ≠ ℓ_ext_x := fun he => hfreshL (.inr ⟨A_m1, by simp [habs], by
              subst he; simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, hm1v, LLBCSharp.Val.containsLoan]⟩)
            have hne2 : ℓ_e ≠ ℓ_x0 := fun he => hfreshL (.inl ⟨.var "x", _, hx, by subst he; simp [LLBCSharp.Val.containsLoan]⟩)
            have hne3 : ℓ_e ≠ ℓ_ext_pp := fun he => hfreshL (.inr ⟨A_m2, by simp [habs], by
              subst he; simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, hm2v, LLBCSharp.Val.containsLoan]⟩)
            have hne4 : ℓ_e ≠ ℓ_pp0 := fun he => hfreshL (.inl ⟨.var "pp", _, hpp, by subst he; simp [LLBCSharp.Val.containsLoan]⟩)
            rw [show [ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0, ℓ_e] = [ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0] ++ [ℓ_e] from rfl]
            exact List.nodup_append.mpr ⟨hnd_l, by simp, fun x hx_m y hy_m => by
              rw [List.mem_singleton.mp hy_m]
              simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hx_m
              rcases hx_m with rfl | rfl | rfl | rfl
              · exact Ne.symm hne1
              · exact Ne.symm hne2
              · exact Ne.symm hne3
              · exact Ne.symm hne4⟩
          have hnd_id_unp : id_m0 ≠ id_m1 ∧ id_m0 ≠ id_m2 ∧ id_m0 ≠ id_p0 := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hnd_id
            exact ⟨hnd_id.1.1, hnd_id.1.2.1, hnd_id.1.2.2⟩
          refine .inl ⟨hnd_id, hnd_l,
            by simpa [LLBCSharp.State.updateAbs, state_get_with_abs, LLBCSharp.State.set_apply] using hx,
            by simpa [LLBCSharp.State.updateAbs, state_get_with_abs, LLBCSharp.State.set_apply] using hret,
            fun id' h1 h2 h3 => by
              have hb2 : (id' == .var "pp") = Bool.false := beq_false_of_ne h2
              simpa [LLBCSharp.State.updateAbs, state_get_with_abs, LLBCSharp.State.set_apply, hb2] using hother id' h1 h2 h3,
            .inr ⟨ℓ_e, σ₀, hnd5, by simp [LLBCSharp.State.updateAbs, state_get_with_abs, LLBCSharp.State.set_apply],
              A_p0, { A_m0 with vals := [.loanMut ℓ_e .int], projs := [.projBorrows σ_ext_pp (.refMut 0 .int) [0]] }, A_m1, A_m2,
              ?_, hp0id, hp0r, hp0v, hp0p, hp0w, hm0id, hm0r, rfl, rfl, hm0w,
              hm1id, hm1r, hm1v, hm1p, hm1w, hm2id, hm2r, hm2v, hm2p, hm2w⟩⟩
          rw [LLBCSharp.State.updateAbs]; dsimp only; rw [habs₁]
          simp [hp0id, hm0id, hm1id, hm2id, hm0v, hpre_suf,
            Ne.symm hnd_id_unp.2.2, Ne.symm hnd_id_unp.1, Ne.symm hnd_id_unp.2.1]
        · exfalso
          have hnoSB : ∀ w : SVal, (w = .borrowMut ℓ_x0 (.sym σ_x0 .int) ∨ w = .bot .unit ∨
              w = .borrowMut ℓ_pp0 (.borrowMut ℓ_exp (.sym σ_0 .int))) →
              ∀ vh, w.lookup vh ≠ some (.symB σ_e (.refMut r_e τ₀)) := by
            rintro w (rfl | rfl | rfl) vh hlk
            · rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
              · cases hlk
              · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
                rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
                · cases hlk
                · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlk
            · rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
              · cases hlk
              · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
            · rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
              · cases hlk
              · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
                rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, vh'', rfl⟩
                · cases hlk
                · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlk
                  rcases LLBCSharp.Hole.ValHole.cases_head vh'' with rfl | ⟨δ₃, _, rfl⟩
                  · cases hlk
                  · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ₃ <;> simp [LLBCSharp.Val.lookup] at hlk
          by_cases h1 : id₀ = .var "x"
          · subst h1; rw [hx, Option.bind_some] at hroot; exact hnoSB _ (.inl rfl) _ hroot.symm
          · by_cases h2 : id₀ = .var "pp"
            · subst h2; rw [hpp, Option.bind_some] at hroot; exact hnoSB _ (.inr (.inr rfl)) _ hroot.symm
            · by_cases h3 : id₀ = .var "ret"
              · subst h3; rw [hret, Option.bind_some] at hroot; exact hnoSB _ (.inr (.inl rfl)) _ hroot.symm
              · rw [hother id₀ h1 h2 h3] at hroot; cases hroot
  refine {
    expandLeft := fun h he => by
      rcases h with hlive | hd
      · obtain ⟨_, _, _, _, _, _, hlook, _⟩ := he
        have hb := hlive.isNegBVal_of_lookup hlook; cases hb
      · exact .inr (hDead.expandLeft hd he)
    reorg := fun h hr => h.elim (fun hlive => hLiveReorg hlive hr) (fun hd => .inr (hDead.reorg hd hr)) }

private theorem initSymDag_badRetarget_shape
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List SVal × List SProj}
    {paramVals : List SVal} {Ω₀ : SState}
    (hinit : LLBCSharp.InitSymDag badRetargetNoOutlivesSymDecl absIds A_ext paramVals Ω₀) :
    ∃ id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp,
      absIds = [id_m0, id_m1, id_m2] ∧
      (A_ext 1).1 = [.borrowMut ℓ_ext_x (.ignored .int)] ∧ (A_ext 1).2 = [] ∧
      NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω₀ := by
  cases hinit with
  | @mk pipeIds A_out_params P_ext P_out_params _ A_in staticId _ _ hlenAbs hlenPipe hnodupAbs
      hext hparams hdisjExt hdisjExtSym hA_in =>
    have hlen3 : absIds.length = 3 := hlenAbs
    have hlen1 : pipeIds.length = 1 := hlenPipe
    rcases absIds with _ | ⟨id_m0, _ | ⟨id_m1, _ | ⟨id_m2, _ | _⟩⟩⟩ <;> try cases hlen3
    rcases pipeIds with _ | ⟨id_p0, _ | _⟩ <;> try cases hlen1
    cases hext with
    | @cons _ _ A_hx A_tx P_hx P_tx hh_x ht_x hdisj_e1 _ =>
      cases ht_x with
      | @cons _ _ A_hpp A_tnil P_hpp P_tnil hh_pp ht_nil _ _ =>
        cases ht_nil
        cases hh_x with
        | symbolic hnb => cases hnb
        | symProj _ _ _ hh => cases hh
        | refMutNested hbor => cases hbor
        | @«mut» _ _ ℓ_ext_x _ _ =>
          cases hh_pp with
          | symbolic hnb => cases hnb
          | symProj _ _ _ hh => cases hh
          | «mut» hnb => cases hnb
          | @refMutNested _ _ ℓ_ext_pp σ_ext_pp _ _ _ _ _ _ =>
            cases hparams with
            | @cons _ _ _ _ A_ox A_otx P_ox P_otx ho_x hto_x hdisj_p1 =>
              cases hto_x with
              | @cons _ _ _ _ A_opp _ P_opp _ ho_pp hto_nil _ =>
                cases hto_nil
                cases ho_x with
                | symbolic hnb => cases hnb
                | symProj _ _ _ hh => cases hh
                | refMutNested hbor => cases hbor
                | @«mut» _ _ σ_x0 ℓ_x0 _ _ _ =>
                  cases ho_pp with
                  | symbolic hnb => cases hnb
                  | symProj _ _ _ hh => cases hh
                  | «mut» hnb => cases hnb
                  | @refMutNested _ _ ℓ_pp0 σ_pp0 _ _ _ _ _ _ =>
                    have hne_ex_epp : ℓ_ext_x ≠ ℓ_ext_pp := fun he => by
                      subst he
                      exact (hdisj_e1 ℓ_ext_x (.inl ⟨1, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩)).1
                        ⟨2, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩
                    have hne_x0_pp0 : ℓ_x0 ≠ ℓ_pp0 := fun he => by
                      subst he
                      have h := (hdisj_p1.2 ℓ_x0 (.inl (by simp [LLBCSharp.Val.containsLoan]))).1
                      simp [List.any, LLBCSharp.Val.containsLoan] at h
                    have hd_ex := hdisjExt ℓ_ext_x (.inl ⟨1, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩)
                    have hne_ex_x0 : ℓ_ext_x ≠ ℓ_x0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_ex
                    have hne_ex_pp0 : ℓ_ext_x ≠ ℓ_pp0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_ex
                    have hd_epp := hdisjExt ℓ_ext_pp (.inl ⟨2, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩)
                    have hne_epp_x0 : ℓ_ext_pp ≠ ℓ_x0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_epp
                    have hne_epp_pp0 : ℓ_ext_pp ≠ ℓ_pp0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_epp
                    have hs_ne : σ_pp0 ≠ σ_ext_pp := fun he => by
                      subst he
                      have h := (hdisjExtSym σ_pp0 (.inl ⟨0, .inr ⟨.projBorrows σ_pp0 (.refMut 0 .int) [0],
                        by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion], by simp [LLBCSharp.AbsProj.containsSym]⟩⟩)).1
                      simp [List.any, LLBCSharp.Val.containsSym] at h
                    have hnd_l : [ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0].Nodup := by
                      simp [List.nodup_cons, hne_ex_x0, hne_ex_epp, hne_ex_pp0,
                        Ne.symm hne_epp_x0, hne_x0_pp0, hne_epp_pp0]
                    have hst1 : (LLBCSharp.staticRegion == (1 : LLBCSharp.RegionVar)) = Bool.false := by decide
                    have hst2 : (LLBCSharp.staticRegion == (2 : LLBCSharp.RegionVar)) = Bool.false := by decide
                    refine ⟨id_p0, id_m0, id_m1, id_m2, ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0, σ_x0, σ_ext_pp,
                      rfl, by simp [LLBCSharp.toSymbolicTy], rfl, hnodupAbs, hnd_l, ?_, ?_, ?_, .inl ⟨σ_pp0, hs_ne, ?_, ?_⟩⟩
                    · simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
                        LLBCSharp.State.set_apply]
                    · simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicTy,
                        LLBCSharp.State.set_apply]
                    · intro id' h1 h2 h3
                      have b1 : (id' == .var "x") = Bool.false := beq_false_of_ne h1
                      have b2 : (id' == .var "pp") = Bool.false := beq_false_of_ne h2
                      have b3 : (id' == .var "ret") = Bool.false := beq_false_of_ne h3
                      simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicVarTy,
                        LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply, b1, b2, b3]
                    · simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
                        LLBCSharp.State.set_apply]
                    · rw [LLBCSharp.FunDecl.initSymState_abs, hA_in]
                      simp only [hst1, hst2, Bool.false_eq_true, ↓reduceIte, List.append_nil,
                        LLBCSharp.mkStaticOutAbs, LLBCSharp.toSymbolicTy]
                      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem trapB_of_negBAssign {id_p0 id_m0 id_m1 id_m2 : LLBCSharp.AbsId}
    {ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 : SLoan} {σ_x0 σ_ext_pp : SSymId}
    {Ω Ω' Ω'' : SState} {v v_p : SVal} {h : SHole} {u : LLBCSharp.Unnamed}
    (hpre : NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω ∨
      (SimpleDeadVar "x" Ω ∨ SimpleDeadVar "pp" Ω))
    (hrv : LLBCSharp.EvalRval .llbcSharp Ω (.mutBorrow (.deref (.var "x" (.refMut 1 .int)))) v Ω')
    (hres : LLBCSharp.ResolvePlace Ω' .mut (.deref (.var "pp" (.refMut 2 (.refMut 0 .int)))) h)
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) :
    TrapB ℓ_ext_x (Ω''.set (.unnamed u) v_p) := by
  cases hrv with
  | mutBorrow hres_x hlook_ux _hcan hfresh_new hupd_x _hsz hty_ux =>
    rename_i u_x ℓ_new τ_new
    obtain ⟨ℓ_x', u_x', rfl, hget_x⟩ := resolvePlace_deref_var_mut hres_x
    obtain ⟨ℓ_p', u_p', rfl, hget_p'⟩ := resolvePlace_deref_var_mut hres
    rcases hpre with hlive | (⟨τ_dx, hdx⟩ | ⟨τ_dpp, hdpp⟩)
    · obtain ⟨_, hnd_l, hx, hret, hother, hbr⟩ := hlive
      rw [hx] at hget_x; injection hget_x with h0; injection h0 with h1 h2; subst h1 h2
      change (match Ω (.var "x") with | some (.borrowMut _ w) => some w | _ => none) = some u_x at hlook_ux
      rw [hx] at hlook_ux; injection hlook_ux with hEu; subst hEu
      change (match Ω (.var "x") with
        | some (.borrowMut ℓ _) => some (Ω.set (.var "x") (.borrowMut ℓ (.loanMut ℓ_new τ_new)))
        | _ => none) = some Ω' at hupd_x
      rw [hx] at hupd_x; injection hupd_x with hEx; subst hEx
      have hτ_new : τ_new = .int := ty_eq_int_of_eqUpToRegions (by
        have h := LLBCSharp.eqUpToRegions_iff_eraseRegions_eq.mp hty_ux
        exact LLBCSharp.eqUpToRegions_iff_eraseRegions_eq.mpr h.symm)
      subst hτ_new
      have hpp_Ω : Ω (.var "pp") = some (.borrowMut ℓ_p' u_p') := by
        simpa [LLBCSharp.State.set_apply] using hget_p'
      change (match (Ω.set (.var "x") (.borrowMut ℓ_x0 (.loanMut ℓ_new .int))) (.var "pp") with
        | some (.borrowMut _ w) => some w | _ => none) = some v_p at hlook
      simp only [LLBCSharp.State.set_apply, show (LLBCSharp.Ident.var "pp" == .var "x") = Bool.false from rfl,
        Bool.false_eq_true, ↓reduceIte, hpp_Ω, Option.some.injEq] at hlook
      subst hlook
      change (match (Ω.set (.var "x") (.borrowMut ℓ_x0 (.loanMut ℓ_new .int))) (.var "pp") with
        | some (.borrowMut ℓ _) =>
          some ((Ω.set (.var "x") (.borrowMut ℓ_x0 (.loanMut ℓ_new .int))).set (.var "pp")
            (.borrowMut ℓ (.borrowMut ℓ_new (.sym σ_x0 .int))))
        | _ => none) = some Ω'' at hupd
      simp only [LLBCSharp.State.set_apply, show (LLBCSharp.Ident.var "pp" == .var "x") = Bool.false from rfl,
        Bool.false_eq_true, ↓reduceIte, hpp_Ω, Option.some.injEq] at hupd
      subst hupd
      let R_trap : RankCtx := {
        bwd := fun ℓ => if ℓ == ℓ_ext_pp then some 0 else if ℓ == ℓ_pp0 then some 1 else none
        fwd := fun ℓ => if ℓ == ℓ_new then some 2 else if ℓ == ℓ_x0 then some 3 else if ℓ == ℓ_ext_x then some 4 else none
        sym := fun _ => none
        bound := 4 }
      have hnd_unp : ℓ_ext_x ≠ ℓ_x0 ∧ ℓ_ext_x ≠ ℓ_ext_pp ∧ ℓ_ext_x ≠ ℓ_pp0 ∧
          ℓ_x0 ≠ ℓ_ext_pp ∧ ℓ_x0 ≠ ℓ_pp0 ∧ ℓ_ext_pp ≠ ℓ_pp0 := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hnd_l
        exact ⟨hnd_l.1.1, hnd_l.1.2.1, hnd_l.1.2.2, hnd_l.2.1.1, hnd_l.2.1.2, hnd_l.2.2.1⟩
      obtain ⟨hne_ex_x0, hne_ex_epp, hne_ex_pp0, hne_x0_epp, hne_x0_pp0, hne_epp_pp0⟩ := hnd_unp
      have hne_new_x0 : ℓ_new ≠ ℓ_x0 := fun he => hfresh_new (.inl ⟨.var "x", _, hx, by subst he; simp [LLBCSharp.Val.containsLoan]⟩)
      have hne_new_pp0 : ℓ_new ≠ ℓ_pp0 := fun he => by
        rcases hbr with ⟨_, _, hpp, _⟩ | ⟨_, _, _, hpp, _⟩ <;>
          exact hfresh_new (.inl ⟨.var "pp", _, hpp, by subst he; simp [LLBCSharp.Val.containsLoan]⟩)
      have hne_new_ex : ℓ_new ≠ ℓ_ext_x := fun he => by
        rcases hbr with ⟨_, _, _, _, _, A_m1, _, habs, _, _, _, _, _, _, _, _, _, _, _, _, hm1v, _, _, _, _, _, _, _⟩ |
          ⟨_, _, _, _, _, _, A_m1, _, habs, _, _, _, _, _, _, _, _, _, _, _, _, hm1v, _, _, _, _, _, _, _⟩ <;>
          exact hfresh_new (.inr ⟨A_m1, by simp [habs], by
            subst he; simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, hm1v, LLBCSharp.Val.containsLoan]⟩)
      have hne_new_epp : ℓ_new ≠ ℓ_ext_pp := fun he => by
        rcases hbr with ⟨_, _, _, _, _, _, A_m2, habs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2v, _, _⟩ |
          ⟨_, _, _, _, _, _, _, A_m2, habs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm2v, _, _⟩ <;>
          exact hfresh_new (.inr ⟨A_m2, by simp [habs], by
            subst he; simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, hm2v, LLBCSharp.Val.containsLoan]⟩)
      have hwf_trap : R_trap.wf := by
        refine ⟨fun ℓ hs => ?_, fun ℓ n hn => ?_, fun ℓ n hn => ?_, fun _ _ hn => nomatch hn⟩
        · dsimp only [R_trap] at hs ⊢
          by_cases h1 : ℓ == ℓ_ext_pp
          · have heq := beq_iff_eq.mp h1; subst heq
            simp [beq_false_of_ne (Ne.symm hne_new_epp), beq_false_of_ne (Ne.symm hne_x0_epp), beq_false_of_ne (Ne.symm hne_ex_epp)]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h2 : ℓ == ℓ_pp0 <;> simp [h2] at hs
            have heq := beq_iff_eq.mp h2; subst heq
            simp [beq_false_of_ne (Ne.symm hne_new_pp0), beq_false_of_ne (Ne.symm hne_x0_pp0), beq_false_of_ne (Ne.symm hne_ex_pp0)]
        · dsimp only [R_trap] at hn ⊢
          split at hn
          · injection hn with hE; omega
          · split at hn <;> simp at hn; subst hn; omega
        · dsimp only [R_trap] at hn ⊢
          split at hn
          · injection hn with hE; omega
          · split at hn
            · injection hn with hE; omega
            · split at hn <;> simp at hn; subst hn; omega
      have hst : ∀ r : LLBCSharp.RegionVar, r ∈ ([0, 1, 2] : List LLBCSharp.RegionVar) →
          ([r] == [LLBCSharp.staticRegion]) = Bool.false := by decide
      -- Unify `ℓ_p' = ℓ_pp0` and construct `TrapB`
      refine ⟨R_trap, {
        wf := hwf_trap
        wfCap := fun h => nomatch h
        deadOk := fun _ h => nomatch h
        exDisj := fun _ _ h _ => nomatch h
        exMode := fun h => nomatch h
        extMode := fun _ => rfl
        envOk := fun id' w' hw' => .inr (.inr (by
          simp only [LLBCSharp.State.set_apply] at hw'
          by_cases hu : id' == .unnamed u
          · simp only [hu, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
            rcases hbr with ⟨σ_pp0, _, hpp, _⟩ | ⟨ℓ_exp, σ_0, hnd5, hpp, _, A_m0, _, _, habs, _, _, _, _, _, _, _, hm0v, _, _, _, _, _, _, _, _, _, _, _⟩
            · rw [hpp] at hpp_Ω; injection hpp_Ω with h0; injection h0 with _ hEq; subst hEq; rfl
            · rw [hpp] at hpp_Ω; injection hpp_Ω with h0; injection h0 with _ hEq; subst hEq
              have hne_new_exp : ℓ_exp ≠ ℓ_new := fun he => hfresh_new (.inr ⟨A_m0, by simp [habs], by
                subst he; simp [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan, hm0v, LLBCSharp.Val.containsLoan]⟩)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hnd5
              have hb_exp : R_trap.bwd ℓ_exp = none := by
                simp [R_trap, beq_false_of_ne (Ne.symm hnd5.2.2.1.2), beq_false_of_ne (Ne.symm hnd5.2.2.2.1)]
              have hf_exp : R_trap.fwd ℓ_exp = none := by
                simp [R_trap, beq_false_of_ne hne_new_exp, beq_false_of_ne (Ne.symm hnd5.2.1.2.2), beq_false_of_ne (Ne.symm hnd5.1.2.2.2)]
              dsimp only [ValBipolarGuard]; rw [hb_exp]
              exact ⟨fun _ hn => (nomatch hf_exp.symm.trans hn), fun _ => trivial⟩
          · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hw'
            by_cases hpp_id : id' == .var "pp"
            · simp only [hpp_id, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
              have hlp_eq : ℓ_p' = ℓ_pp0 := by
                rcases hbr with ⟨_, _, hpp, _⟩ | ⟨_, _, _, hpp, _⟩ <;>
                  (rw [hpp] at hpp_Ω; injection hpp_Ω with h0; injection h0 with h1 _; exact h1.symm)
              subst ℓ_p'
              have hb_pp0 : R_trap.bwd ℓ_pp0 = some 1 := by simp [R_trap, beq_false_of_ne (Ne.symm hne_epp_pp0)]
              have hf_pp0 : R_trap.fwd ℓ_pp0 = none := by
                simp [R_trap, beq_false_of_ne (Ne.symm hne_new_pp0), beq_false_of_ne (Ne.symm hne_x0_pp0), beq_false_of_ne (Ne.symm hne_ex_pp0)]
              have hb_new : R_trap.bwd ℓ_new = none := by
                simp [R_trap, beq_false_of_ne hne_new_epp, beq_false_of_ne hne_new_pp0]
              dsimp only [ValBipolarGuard]; rw [hb_pp0]
              exact ⟨hf_pp0, ⟨2, by simp [valCarrierRk, peelLoanShr, LLBCSharp.Val.ty, R_trap], by omega⟩, hb_new, trivial⟩
            · simp only [hpp_id, Bool.false_eq_true, ↓reduceIte] at hw'
              by_cases hx_id : id' == .var "x"
              · simp only [hx_id, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                have hb_x0 : R_trap.bwd ℓ_x0 = none := by
                  simp [R_trap, beq_false_of_ne hne_x0_epp, beq_false_of_ne hne_x0_pp0]
                have hf_x0 : R_trap.fwd ℓ_x0 = some 3 := by
                  simp [R_trap, beq_false_of_ne (Ne.symm hne_new_x0)]
                have hb_new : R_trap.bwd ℓ_new = none := by
                  simp [R_trap, beq_false_of_ne hne_new_epp, beq_false_of_ne hne_new_pp0]
                dsimp only [ValBipolarGuard]; rw [hb_x0]
                exact ⟨fun _ hn => by injection hf_x0.symm.trans hn with hE; subst hE; exact ⟨2, by simp [valDeadRk, R_trap], by omega⟩,
                  fun hfn => by rw [hf_x0] at hfn; cases hfn⟩
              · simp only [hx_id, Bool.false_eq_true, ↓reduceIte] at hw'
                by_cases hret_id : id' == .var "ret"
                · have heq := beq_iff_eq.mp hret_id; subst heq; rw [hret] at hw'; injection hw' with hE; subst hE; trivial
                · rw [hother id' (fun h => by simp [h] at hx_id) (fun h => by simp [h] at hpp_id)
                    (fun h => by simp [h] at hret_id)] at hw'; cases hw'))
        absValOk := fun A hA w hw => by
          change A ∈ Ω.abs at hA
          have hb_ex : R_trap.bwd ℓ_ext_x = none := by simp [R_trap, beq_false_of_ne hne_ex_epp, beq_false_of_ne hne_ex_pp0]
          have hf_ex : R_trap.fwd ℓ_ext_x = some 4 := by
            simp [R_trap, beq_false_of_ne (Ne.symm hne_new_ex), beq_false_of_ne hne_ex_x0]
          have hb_x0 : R_trap.bwd ℓ_x0 = none := by simp [R_trap, beq_false_of_ne hne_x0_epp, beq_false_of_ne hne_x0_pp0]
          have hf_x0 : R_trap.fwd ℓ_x0 = some 3 := by simp [R_trap, beq_false_of_ne (Ne.symm hne_new_x0)]
          have hb_epp : R_trap.bwd ℓ_ext_pp = some 0 := by simp [R_trap]
          have hf_epp : R_trap.fwd ℓ_ext_pp = none := by
            simp [R_trap, beq_false_of_ne (Ne.symm hne_new_epp), beq_false_of_ne (Ne.symm hne_x0_epp), beq_false_of_ne (Ne.symm hne_ex_epp)]
          have hb_pp0 : R_trap.bwd ℓ_pp0 = some 1 := by simp [R_trap, beq_false_of_ne (Ne.symm hne_epp_pp0)]
          have hf_pp0 : R_trap.fwd ℓ_pp0 = none := by
            simp [R_trap, beq_false_of_ne (Ne.symm hne_new_pp0), beq_false_of_ne (Ne.symm hne_x0_pp0), beq_false_of_ne (Ne.symm hne_ex_pp0)]
          rcases hbr with ⟨_, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩ |
            ⟨ℓ_exp, _, hnd5, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩
          · rw [habs] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
            rcases hA with rfl | rfl | rfl | rfl
            · simp [hp0v] at hw
            · simp [hm0v] at hw
            · simp only [hm1v, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
              rcases hw with rfl | rfl
              · exact .inr (.inr ⟨hb_ex, fun n hn => by
                  injection hf_ex.symm.trans hn with hE; subst hE
                  exact .inr ⟨0, ⟨3, .inl ⟨ℓ_x0, by simp [LLBCSharp.RegionAbs.containsLoanMut, hm1v, LLBCSharp.Val.containsLoanMut], hf_x0⟩, by omega⟩⟩,
                  trivial⟩)
              · exact .inr (.inr hb_x0)
            · simp only [hm2v, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
              rcases hw with rfl | rfl
              · exact .inl ⟨ℓ_ext_pp, .refMut 0 .int, 0, rfl, hb_epp, hf_epp, rfl⟩
              · exact .inr (.inl ⟨ℓ_pp0, .refMut 0 .int, 1, rfl, hb_pp0, hf_pp0, rfl⟩)
          · rw [habs] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA
            rcases hA with rfl | rfl | rfl | rfl
            · simp [hp0v] at hw
            · simp only [hm0v, List.mem_singleton] at hw; subst hw
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hnd5
              exact .inr (.inr (by simp [ValAbsSubGuard, R_trap, Ne.symm hnd5.2.2.1.2, Ne.symm hnd5.2.2.2.1]))
            · simp only [hm1v, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
              rcases hw with rfl | rfl
              · exact .inr (.inr ⟨hb_ex, fun n hn => by
                  injection hf_ex.symm.trans hn with hE; subst hE
                  exact .inr ⟨0, ⟨3, .inl ⟨ℓ_x0, by simp [LLBCSharp.RegionAbs.containsLoanMut, hm1v, LLBCSharp.Val.containsLoanMut], hf_x0⟩, by omega⟩⟩,
                  trivial⟩)
              · exact .inr (.inr hb_x0)
            · simp only [hm2v, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
              rcases hw with rfl | rfl
              · exact .inl ⟨ℓ_ext_pp, .refMut 0 .int, 0, rfl, hb_epp, hf_epp, rfl⟩
              · exact .inr (.inl ⟨ℓ_pp0, .refMut 0 .int, 1, rfl, hb_pp0, hf_pp0, rfl⟩)
        absProjOk := fun A hA p hp => by
          change A ∈ Ω.abs at hA
          have hb_epp : R_trap.bwd ℓ_ext_pp = some 0 := by simp [R_trap]
          have hb_pp0 : R_trap.bwd ℓ_pp0 = some 1 := by simp [R_trap, beq_false_of_ne (Ne.symm hne_epp_pp0)]
          rcases hbr with ⟨_, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, _, hp0p, _, _, _, _, hm0p, _, _, _, _, hm1p, _, _, _, _, hm2p, _⟩ |
            ⟨_, _, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, _, hp0p, _, _, _, _, hm0p, _, _, _, _, hm1p, _, _, _, _, hm2p, _⟩ <;>
          (rw [habs] at hA; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hA;
           rcases hA with rfl | rfl | rfl | rfl
           · simp only [hp0p, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
             rcases hp with rfl | rfl
             · trivial
             · refine ⟨rfl, fun m hm => ?_⟩
               injection hb_pp0.symm.trans hm with hE; subst hE
               exact ⟨rfl, rfl, 0, ⟨0, .inr (.inr ⟨ℓ_ext_pp, .refMut 0 .int, [0], by simp [hp0p], hb_epp⟩), by omega⟩⟩
           · simp only [hm0p, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
             try (rcases hp with rfl | rfl <;> first | (intro _ hn; cases hn) | trivial)
             try (subst hp; intro _ hn; cases hn)
           · simp [hm1p] at hp
           · simp [hm2p] at hp)
        staticOk := fun A hA hs => by
          change A ∈ Ω.abs at hA
          rw [(NegBLive.abs_not_static_and_not_endable ⟨‹_›, hnd_l, hx, hret, hother, hbr⟩ hA).1] at hs; cases hs
        extLoanOk := fun ℓ_ext hext => by
          injection hext with hE; subst hE
          have hf_ex : R_trap.fwd ℓ_ext_x = some 4 := by
            simp [R_trap, beq_false_of_ne (Ne.symm hne_new_ex), beq_false_of_ne hne_ex_x0]
          refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, by simp [hf_ex]⟩
          · rcases hc with ⟨id', w', hw', hwc⟩ | ⟨B, hB, hbc⟩
            · simp only [LLBCSharp.State.set_apply] at hw'
              by_cases hu : id' == .unnamed u
              · simp only [hu, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                rcases hbr with ⟨_, _, hpp, _⟩ | ⟨_, _, _, hpp, _⟩ <;>
                  (rw [hpp] at hpp_Ω; injection hpp_Ω with h0; injection h0 with _ hEq; subst hEq;
                   simp [LLBCSharp.Val.containsLoanMut] at hwc)
              · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hw'
                by_cases hpp_id : id' == .var "pp"
                · simp only [hpp_id, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                  simp [LLBCSharp.Val.containsLoanMut] at hwc
                · simp only [hpp_id, Bool.false_eq_true, ↓reduceIte] at hw'
                  by_cases hx_id : id' == .var "x"
                  · simp only [hx_id, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                    simp [LLBCSharp.Val.containsLoanMut, beq_false_of_ne (Ne.symm hne_new_ex)] at hwc
                  · simp only [hx_id, Bool.false_eq_true, ↓reduceIte] at hw'
                    by_cases hret_id : id' == .var "ret"
                    · have heq := beq_iff_eq.mp hret_id; subst heq; rw [hret] at hw'; injection hw' with hE; subst hE
                      simp [LLBCSharp.Val.containsLoanMut] at hwc
                    · rw [hother id' (fun h => by simp [h] at hx_id) (fun h => by simp [h] at hpp_id)
                        (fun h => by simp [h] at hret_id)] at hw'; cases hw'
            · change B ∈ Ω.abs at hB
              rcases hbr with ⟨_, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩ |
                ⟨ℓ_exp, _, hnd5, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩
              · rw [habs] at hB; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hB
                rcases hB with rfl | rfl | rfl | rfl <;>
                  simp [LLBCSharp.RegionAbs.containsLoanMut, hp0v, hm0v, hm1v, hm2v, LLBCSharp.Val.containsLoanMut,
                    beq_false_of_ne hne_ex_x0, beq_false_of_ne hne_ex_pp0] at hbc
              · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hnd5
                rw [habs] at hB; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hB
                rcases hB with rfl | rfl | rfl | rfl <;>
                  simp [LLBCSharp.RegionAbs.containsLoanMut, hp0v, hm0v, hm1v, hm2v, LLBCSharp.Val.containsLoanMut,
                    beq_false_of_ne hne_ex_x0, beq_false_of_ne hne_ex_pp0, beq_false_of_ne hnd5.1.2.2.2] at hbc
          · rcases hc with ⟨id', w', hw', hwc⟩ | ⟨B, hB, hbc⟩
            · simp only [LLBCSharp.State.set_apply] at hw'
              by_cases hu : id' == .unnamed u
              · simp only [hu, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                rcases hbr with ⟨_, _, hpp, _⟩ | ⟨_, _, _, hpp, _⟩ <;>
                  (rw [hpp] at hpp_Ω; injection hpp_Ω with h0; injection h0 with _ hEq; subst hEq;
                   simp [LLBCSharp.Val.containsLoanShr] at hwc)
              · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hw'
                by_cases hpp_id : id' == .var "pp"
                · simp only [hpp_id, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                  simp [LLBCSharp.Val.containsLoanShr] at hwc
                · simp only [hpp_id, Bool.false_eq_true, ↓reduceIte] at hw'
                  by_cases hx_id : id' == .var "x"
                  · simp only [hx_id, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                    simp [LLBCSharp.Val.containsLoanShr] at hwc
                  · simp only [hx_id, Bool.false_eq_true, ↓reduceIte] at hw'
                    by_cases hret_id : id' == .var "ret"
                    · have heq := beq_iff_eq.mp hret_id; subst heq; rw [hret] at hw'; injection hw' with hE; subst hE
                      simp [LLBCSharp.Val.containsLoanShr] at hwc
                    · rw [hother id' (fun h => by simp [h] at hx_id) (fun h => by simp [h] at hpp_id)
                        (fun h => by simp [h] at hret_id)] at hw'; cases hw'
            · change B ∈ Ω.abs at hB
              rcases hbr with ⟨_, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩ |
                ⟨_, _, _, _, A_p0, A_m0, A_m1, A_m2, habs, _, _, hp0v, _, _, _, _, hm0v, _, _, _, _, hm1v, _, _, _, _, hm2v, _, _⟩ <;>
                (rw [habs] at hB; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hB;
                 rcases hB with rfl | rfl | rfl | rfl <;>
                   simp [LLBCSharp.RegionAbs.containsLoanShr, hp0v, hm0v, hm1v, hm2v, LLBCSharp.Val.containsLoanShr] at hbc)
          · change _ ∨ _
            refine .inr ?_
            rcases hbr with ⟨_, _, _, _, _, A_m1, _, habs, _, _, _, _, _, _, _, _, _, _, _, _, hm1v, _, _, _, _, _, _, _⟩ |
              ⟨_, _, _, _, _, _, A_m1, _, habs, _, _, _, _, _, _, _, _, _, _, _, _, hm1v, _, _, _, _, _, _, _⟩ <;>
              exact ⟨A_m1, by change A_m1 ∈ Ω.abs; simp [habs], by simp [LLBCSharp.RegionAbs.containsBorrowMut, hm1v, LLBCSharp.Val.containsBorrowMut]⟩ }⟩
    · rw [hdx] at hget_x; cases hget_x
    · rw [var_eq_of_update_ne_root (by decide) hupd_x, hdpp] at hget_p'
      cases hget_p'

private theorem trapB_not_finalSymDagPanic {id_m0 id_m1 id_m2 : LLBCSharp.AbsId}
    {ℓ_ext_x : SLoan} {A_ext : LLBCSharp.RegionVar → List SVal × List SProj}
    {Ω₀ Ω' Ω₁_p : SState}
    (hA1_v : (A_ext 1).1 = [.borrowMut ℓ_ext_x (.ignored .int)])
    (hA1_p : (A_ext 1).2 = [])
    (hfin : LLBCSharp.FinalSymDagPanic badRetargetNoOutlivesSymDecl [id_m0, id_m1, id_m2] A_ext Ω₀ Ω' Ω₁_p)
    (htrap : TrapB ℓ_ext_x Ω₁_p) : False := by
  obtain ⟨R₁, hV₁⟩ := htrap
  obtain ⟨_, hfs⟩ := hV₁.extLoanOk ℓ_ext_x rfl
  obtain ⟨n_ext, hn_ext⟩ := Option.isSome_iff_exists.mp hfs
  cases hfin with
  | @mk pipeIds _ pipeLinks _ A_sig _ _ hlenPipe _ _ _ _ houter_links _ _ _ _ _ _ _ _ hA_sig =>
    have hp1 : pipeLinks 1 = [] := houter_links 1 (by decide)
    have hAm1_ex : ∃ A_m1 : SAbs,
        A_m1 ∈ (badRetargetNoOutlivesSymDecl.finalSymState (.bot badRetargetNoOutlivesSymDecl.retTy) A_sig).abs ∧
        A_m1.vals = [.borrowMut ℓ_ext_x (.ignored .int)] ∧ A_m1.projs = [] ∧ A_m1.waitsOn = [] := by
      have habs_eq : (badRetargetNoOutlivesSymDecl.finalSymState (.bot badRetargetNoOutlivesSymDecl.retTy) A_sig).abs = A_sig := by
        simp [LLBCSharp.FunDecl.finalSymState, LLBCSharp.State.pushAbsList,
          LLBCSharp.State.set, LLBCSharp.State.empty]
      rw [habs_eq, hA_sig]
      have hreg : badRetargetNoOutlivesSymDecl.regions = [0, 1, 2] := rfl
      have hni : badRetargetNoOutlivesSymDecl.nestedInnerRegionsDag = [0] := rfl
      have houtl : badRetargetNoOutlivesSymDecl.outlives = [] := rfl
      simp only [LLBCSharp.buildDagAbsList, hreg, hni, houtl, LLBCSharp.outlivesChildrenFor]
      dsimp only [List.flatMap, List.contains, List.filter, List.filterMap, List.eraseDups]
      refine ⟨_, .tail _ (.tail _ (.head _)), ?_, ?_, rfl⟩
      · simp [hp1, hA1_v]
      · simp [hp1, hA1_p]
    obtain ⟨A_m1, hAm1_mem, hAm1_v, hAm1_p, hAm1_w⟩ := hAm1_ex
    rcases hV₁.absValOk A_m1 hAm1_mem (.borrowMut ℓ_ext_x (.ignored .int)) (by simp [hAm1_v]) with
      ⟨_, _, _, hEq, _, _, hty⟩ | ⟨_, _, _, hEq, _⟩ | hsub
    · injection hEq with _ h2; injection h2 with h3; subst h3; cases hty
    · cases hEq
    · rcases hsub.2.1 n_ext hn_ext with ⟨_, hm, _⟩ | ⟨_, hblk⟩
      · cases hm
      · obtain ⟨_, hin, _⟩ := AbsBlocked.of_waitsOn_nil hAm1_w hblk
        rcases hin with ⟨_, hc, _⟩ | ⟨_, _, _, hp, _⟩ | ⟨_, _, _, hp, _⟩
        · simp [LLBCSharp.RegionAbs.containsLoanMut, hAm1_v, LLBCSharp.Val.containsLoanMut] at hc
        · simp [hAm1_p] at hp
        · simp [hAm1_p] at hp

private theorem initSymNested_badRetarget_shape
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List SVal × List SProj}
    {paramVals : List SVal} {Ω₀ : SState}
    (hinit : LLBCSharp.InitSym badRetargetNoOutlivesSymDecl absIds A_ext paramVals Ω₀) :
    ∃ id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp,
      absIds = [id_m0, id_m1, id_m2] ∧
      (A_ext 1).1 = [.borrowMut ℓ_ext_x (.ignored .int)] ∧ (A_ext 1).2 = [] ∧
      NegBLive id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp Ω₀ := by
  cases hinit with
  | mk _ _ _ _ _ _ _ _ _ hnested =>
    exact False.elim ((by decide : badRetargetNoOutlivesSymDecl.nestedInnerRegions ≠ []) hnested)
  | mkNested hnested' hself' hlenAbs hlenPipe hnodupAbs hext hparams hdisjExt hdisjExtSym hA_in h1' h2' h3' h4' h5' h6' h7' =>
    clear hnested' hself' h1' h2' h3' h4' h5' h6' h7'
    rename_i pipeIds _ _ _ A_in _
    have hlen3 : absIds.length = 3 := hlenAbs
    have hlen1 : pipeIds.length = 1 := hlenPipe
    rcases absIds with _ | ⟨id_m0, _ | ⟨id_m1, _ | ⟨id_m2, _ | _⟩⟩⟩ <;> try cases hlen3
    rcases pipeIds with _ | ⟨id_p0, _ | _⟩ <;> try cases hlen1
    cases hext with
    | @cons _ _ A_hx A_tx P_hx P_tx hh_x ht_x hdisj_e1 _ =>
      cases ht_x with
      | @cons _ _ A_hpp A_tnil P_hpp P_tnil hh_pp ht_nil _ _ =>
        cases ht_nil
        cases hh_x with
        | refMutNested hbor => cases hbor
        | base hbx =>
          cases hbx with
          | symbolic hnb => cases hnb
          | symProj _ _ _ hh => cases hh
          | @«mut» _ _ ℓ_ext_x _ _ =>
            cases hh_pp with
            | base hbpp =>
              cases hbpp with
              | symbolic hnb => cases hnb
              | symProj _ _ _ hh => cases hh
              | «mut» hnb _ => cases hnb
            | @refMutNested _ _ ℓ_ext_pp σ_ext_pp _ _ _ _ _ _ =>
              cases hparams with
              | @cons _ _ _ _ A_ox A_otx P_ox P_otx ho_x hto_x hdisj_p1 =>
                cases hto_x with
                | @cons _ _ _ _ A_opp _ P_opp _ ho_pp hto_nil _ =>
                  cases hto_nil
                  cases ho_x with
                  | refMutNested hbor => cases hbor
                  | base hbox =>
                    cases hbox with
                    | symbolic hnb => cases hnb
                    | symProj _ _ _ hh => cases hh
                    | @«mut» _ _ σ_x0 ℓ_x0 _ _ _ =>
                      cases ho_pp with
                      | base hbopp =>
                        cases hbopp with
                        | symbolic hnb => cases hnb
                        | symProj _ _ _ hh => cases hh
                        | «mut» hnb _ _ => cases hnb
                      | @refMutNested _ _ ℓ_pp0 σ_pp0 _ _ _ _ _ _ =>
                    have hne_ex_epp : ℓ_ext_x ≠ ℓ_ext_pp := fun he => by
                      subst he
                      exact (hdisj_e1 ℓ_ext_x (.inl ⟨1, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩)).1
                        ⟨2, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩
                    have hne_x0_pp0 : ℓ_x0 ≠ ℓ_pp0 := fun he => by
                      subst he
                      have h := (hdisj_p1.2 ℓ_x0 (.inl (by simp [LLBCSharp.Val.containsLoan]))).1
                      simp [List.any, LLBCSharp.Val.containsLoan] at h
                    have hd_ex := hdisjExt ℓ_ext_x (.inl ⟨1, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩)
                    have hne_ex_x0 : ℓ_ext_x ≠ ℓ_x0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_ex
                    have hne_ex_pp0 : ℓ_ext_x ≠ ℓ_pp0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_ex
                    have hd_epp := hdisjExt ℓ_ext_pp (.inl ⟨2, .inl ⟨_, List.Mem.head _, by simp [LLBCSharp.Val.containsLoan]⟩⟩)
                    have hne_epp_x0 : ℓ_ext_pp ≠ ℓ_x0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_epp
                    have hne_epp_pp0 : ℓ_ext_pp ≠ ℓ_pp0 := fun he => by
                      subst he; simp [List.any, LLBCSharp.Val.containsLoan] at hd_epp
                    have hs_ne : σ_pp0 ≠ σ_ext_pp := fun he => by
                      subst he
                      have h := (hdisjExtSym σ_pp0 (.inl ⟨0, .inr ⟨.projBorrows σ_pp0 (.refMut 0 .int) [0],
                        by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion], by simp [LLBCSharp.AbsProj.containsSym]⟩⟩)).1
                      simp [List.any, LLBCSharp.Val.containsSym] at h
                    have hnd_l : [ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0].Nodup := by
                      simp [List.nodup_cons, hne_ex_x0, hne_ex_epp, hne_ex_pp0,
                        Ne.symm hne_epp_x0, hne_x0_pp0, hne_epp_pp0]
                    have hst1 : (LLBCSharp.staticRegion == (1 : LLBCSharp.RegionVar)) = Bool.false := by decide
                    have hst2 : (LLBCSharp.staticRegion == (2 : LLBCSharp.RegionVar)) = Bool.false := by decide
                    refine ⟨id_p0, id_m0, id_m1, id_m2, ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0, σ_x0, σ_ext_pp,
                      rfl, by simp [LLBCSharp.toSymbolicTy], rfl, hnodupAbs, hnd_l, ?_, ?_, ?_, .inl ⟨σ_pp0, hs_ne, ?_, ?_⟩⟩
                    · simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
                        LLBCSharp.State.set_apply]
                    · simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicTy,
                        LLBCSharp.State.set_apply]
                    · intro id' h1 h2 h3
                      have b1 : (id' == .var "x") = Bool.false := beq_false_of_ne h1
                      have b2 : (id' == .var "pp") = Bool.false := beq_false_of_ne h2
                      have b3 : (id' == .var "ret") = Bool.false := beq_false_of_ne h3
                      simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicVarTy,
                        LLBCSharp.State.set_apply, LLBCSharp.State.empty_apply, b1, b2, b3]
                    · simp [badRetargetNoOutlivesSymDecl,
                        LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
                        badRetargetNoOutlivesDecl, LLBCSharp.FunDecl.initSymState,
                        LLBCSharp.State.pushAbsList, state_get_with_abs, LLBCSharp.State.bindBotVars,
                        LLBCSharp.State.bindVars, LLBCSharp.toSymbolicVarTy, LLBCSharp.toSymbolicTy,
                        LLBCSharp.State.set_apply]
                    · rw [LLBCSharp.FunDecl.initSymState_abs, hA_in]
                      simp only [hst1, hst2, Bool.false_eq_true, ↓reduceIte, List.append_nil,
                        LLBCSharp.mkStaticOutAbs, LLBCSharp.toSymbolicTy]
                      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem trapB_not_finalSymPanic {id_m0 id_m1 id_m2 : LLBCSharp.AbsId}
    {ℓ_ext_x : SLoan} {A_ext : LLBCSharp.RegionVar → List SVal × List SProj}
    {Ω₀ Ω' Ω₁_p : SState}
    (hA1_v : (A_ext 1).1 = [.borrowMut ℓ_ext_x (.ignored .int)])
    (hA1_p : (A_ext 1).2 = [])
    (hfin : LLBCSharp.FinalSymPanic badRetargetNoOutlivesSymDecl [id_m0, id_m1, id_m2] A_ext Ω₀ Ω' Ω₁_p)
    (htrap : TrapB ℓ_ext_x Ω₁_p) : False := by
  obtain ⟨R₁, hV₁⟩ := htrap
  obtain ⟨_, hfs⟩ := hV₁.extLoanOk ℓ_ext_x rfl
  obtain ⟨n_ext, hn_ext⟩ := Option.isSome_iff_exists.mp hfs
  cases hfin with
  | mk _ hnested =>
    exact False.elim ((by decide : badRetargetNoOutlivesSymDecl.nestedInnerRegions ≠ []) hnested)
  | @mkNested pipeIds _ links A_sig _ _ _ _ _ _ _ houter_links _ hA_sig =>
    have hp1 : links 1 = [] := houter_links 1 (by decide)
    have hAm1_ex : ∃ A_m1 : SAbs,
        A_m1 ∈ (badRetargetNoOutlivesSymDecl.finalSymState (.bot badRetargetNoOutlivesSymDecl.retTy) A_sig).abs ∧
        A_m1.vals = [.borrowMut ℓ_ext_x (.ignored .int)] ∧ A_m1.projs = [] ∧ A_m1.waitsOn = [] := by
      have habs_eq : (badRetargetNoOutlivesSymDecl.finalSymState (.bot badRetargetNoOutlivesSymDecl.retTy) A_sig).abs = A_sig := by
        simp [LLBCSharp.FunDecl.finalSymState, LLBCSharp.State.pushAbsList,
          LLBCSharp.State.set, LLBCSharp.State.empty]
      rw [habs_eq, hA_sig]
      have hreg : badRetargetNoOutlivesSymDecl.regions = [0, 1, 2] := rfl
      have hni : badRetargetNoOutlivesSymDecl.nestedInnerRegions = [0] := rfl
      simp only [LLBCSharp.buildNestedAbsList, hreg, hni]
      dsimp only [List.flatMap, List.contains, List.filter, List.filterMap]
      refine ⟨_, .tail _ (.tail _ (.head _)), ?_, ?_, rfl⟩
      · simp [hp1, hA1_v]
      · simp [hp1, hA1_p]
    obtain ⟨A_m1, hAm1_mem, hAm1_v, hAm1_p, hAm1_w⟩ := hAm1_ex
    rcases hV₁.absValOk A_m1 hAm1_mem (.borrowMut ℓ_ext_x (.ignored .int)) (by simp [hAm1_v]) with
      ⟨_, _, _, hEq, _, _, hty⟩ | ⟨_, _, _, hEq, _⟩ | hsub
    · injection hEq with _ h2; injection h2 with h3; subst h3; cases hty
    · cases hEq
    · rcases hsub.2.1 n_ext hn_ext with ⟨_, hm, _⟩ | ⟨_, hblk⟩
      · cases hm
      · obtain ⟨_, hin, _⟩ := AbsBlocked.of_waitsOn_nil hAm1_w hblk
        rcases hin with ⟨_, hc, _⟩ | ⟨_, _, _, hp, _⟩ | ⟨_, _, _, hp, _⟩
        · simp [LLBCSharp.RegionAbs.containsLoanMut, hAm1_v, LLBCSharp.Val.containsLoanMut] at hc
        · simp [hAm1_p] at hp
        · simp [hAm1_p] at hp

end NegBDeclarativeRejection

/-- Stage 1a flat stage-inapplicability lemma for §6.1.9 (b) (`nestedInnerRegions ≠ []`). -/
theorem badRetargetNoOutlives_no_borrowChecksSem {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSem negBProg fnEnv badRetargetNoOutlivesSymDecl f_sem := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hni⟩
  exact (by decide : badRetargetNoOutlivesSymDecl.nestedInnerRegions ≠ []) hni

/-- Declarative Stage 1b nested semantic borrow-checker rejection for §6.1.9 (b):
    storing `&'1 mut Int` into `&'2 mut &'0 mut Int` before `.panic` without `'1 : '0`
    admits no valid `BorrowChecksSemNested` witness. -/
theorem badRetargetNoOutlives_no_borrowChecksSemNested {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSemNested negBProg fnEnv badRetargetNoOutlivesSymDecl f_sem := by
  rintro ⟨_, absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, _, _, _, hfin_all⟩
  obtain ⟨id_p0, id_m0, id_m1, id_m2, ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0, σ_x0, σ_ext_pp,
    rfl, hA1_v, hA1_p, hlive₀⟩ := initSymNested_badRetarget_shape hinit
  have hPre := preClosed_negBPre id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp
  have hTrap := closedPred_trapB ℓ_ext_x
  have hout : HasOutcomeWith .panic (TrapB ℓ_ext_x) S :=
    symEval_seq_step hPre hTrap
      (fun heval_ass hpre =>
        symEval_assign_step hPre hTrap
          (fun hp hrv hres hlook _ hupd hfresh _ => trapB_of_negBAssign hp hrv hres hlook hupd hfresh)
          heval_ass hpre)
      (fun heval_pan htr => symEval_panic_step hTrap heval_pan htr)
      heval (.inl hlive₀)
  obtain ⟨Ω_pan, hmem, htrap_pan⟩ := hout
  obtain ⟨i, hi, heq_i⟩ := List.getElem_of_mem hmem
  rcases hfin_all i hi with ⟨Ω', Ω₁_p, hSi, hfin, hsrel⟩ | ⟨_, _, hSi, _⟩
  · rw [heq_i] at hSi
    injection hSi with _ hΩ_eq; subst hΩ_eq
    exact trapB_not_finalSymPanic hA1_v hA1_p hfin (hTrap.stateRel htrap_pan hsrel)
  · rw [heq_i] at hSi; cases hSi

/-- Declarative Stage 2b DAG semantic borrow-checker rejection for §6.1.9 (b):
    storing `&'1 mut Int` into `&'2 mut &'0 mut Int` before `.panic` without `'1 : '0`
    admits no valid `BorrowChecksSemDag` witness. -/
theorem badRetargetNoOutlives_no_borrowChecksSemDag {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, LLBCSharp.BorrowChecksSemDag negBProg fnEnv badRetargetNoOutlivesSymDecl f_sem := by
  rintro ⟨_, absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, _, _, _, hfin_all⟩
  obtain ⟨id_p0, id_m0, id_m1, id_m2, ℓ_ext_x, ℓ_x0, ℓ_ext_pp, ℓ_pp0, σ_x0, σ_ext_pp,
    rfl, hA1_v, hA1_p, hlive₀⟩ := initSymDag_badRetarget_shape hinit
  have hPre := preClosed_negBPre id_p0 id_m0 id_m1 id_m2 ℓ_ext_x ℓ_x0 ℓ_ext_pp ℓ_pp0 σ_x0 σ_ext_pp
  have hTrap := closedPred_trapB ℓ_ext_x
  have hout : HasOutcomeWith .panic (TrapB ℓ_ext_x) S :=
    symEval_seq_step hPre hTrap
      (fun heval_ass hpre =>
        symEval_assign_step hPre hTrap
          (fun hp hrv hres hlook _ hupd hfresh _ => trapB_of_negBAssign hp hrv hres hlook hupd hfresh)
          heval_ass hpre)
      (fun heval_pan htr => symEval_panic_step hTrap heval_pan htr)
      heval (.inl hlive₀)
  obtain ⟨Ω_pan, hmem, htrap_pan⟩ := hout
  obtain ⟨i, hi, heq_i⟩ := List.getElem_of_mem hmem
  rcases hfin_all i hi with ⟨Ω', Ω₁_p, hSi, hfin, hsrel⟩ | ⟨_, _, hSi, _⟩
  · rw [heq_i] at hSi
    injection hSi with _ hΩ_eq; subst hΩ_eq
    exact trapB_not_finalSymDagPanic hA1_v hA1_p hfin (hTrap.stateRel htrap_pan hsrel)
  · rw [heq_i] at hSi; cases hSi

/-- Unified `BorrowChecksSafeNested` rejection for §6.1.9 (b) across all Stage 1a/1b/2b regimes. -/
theorem badRetargetNoOutlives_no_borrowChecksSafeNested {E : Effect} (fnEnv : LLBCSharp.FnEnv E) :
    ¬ ∃ f_sem, BorrowChecksSafeNested negBProg fnEnv badRetargetNoOutlivesSymDecl f_sem := by
  rintro ⟨f_sem, h | h | ⟨_, h⟩⟩
  · exact badRetargetNoOutlives_no_borrowChecksSem fnEnv ⟨f_sem, h⟩
  · exact badRetargetNoOutlives_no_borrowChecksSemNested fnEnv ⟨f_sem, h⟩
  · exact badRetargetNoOutlives_no_borrowChecksSemDag fnEnv ⟨f_sem, h⟩


end LeanDev.LLBC.PanicUnwind
