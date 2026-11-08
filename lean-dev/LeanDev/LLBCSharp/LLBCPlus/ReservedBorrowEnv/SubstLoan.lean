/-
  Lifted `shrResBorrow_substLoan`: commuting a shared / reserved borrow at a `.mut`-resolved
  hole `h` with a `StateRelEnv.substLoan` step.
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv

namespace LeanDev.LLBCSharp

theorem shrResBorrow_substLoan_uniq_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l : EnvState} {Ω'_r : State} {h : Hole} {v_l v_r v'_r : Val} {ℓ_new ℓ_old ℓ_r : Loan}
    (hS_l : S_l.WF)
    (huniq_l : h.UniqueAbsIn S_l.Ω)
    (huniq_r : h.UniqueAbsIn (S_l.Ω.substLoan ℓ_new ℓ_old))
    (hne_step : (∀ ℓ₀ w, v_l ≠ .loanShr ℓ₀ w) → ∀ h', h ≠ .step h' .loanShr)
    (hfresh : S_l.Ω.FreshLoan ℓ_new)
    (hvalid : S_l.Ω.ValidSubstLoan ℓ_old)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : (S_l.Ω.substLoan ℓ_new ℓ_old).lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_bor : EqUpToRegions τ_bor v_l.ty)
    (hloan_r : SharedLoanStep (S_l.Ω.substLoan ℓ_new ℓ_old) v_r v'_r ℓ_r)
    (hupd_r : (S_l.Ω.substLoan ℓ_new ℓ_old).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
        (mkBor isShr ℓ_r τ_bor) { Ω := Ω'_r, ρ := S_l.ρ } := by
  have hS_r : EnvState.WF { Ω := S_l.Ω.substLoan ℓ_new ℓ_old, ρ := S_l.ρ } :=
    (StateRelEnv.substLoan (S_l := S_l) hfresh hvalid).preserves_wf hS_l
  have hlook_sub : (S_l.Ω.substLoan ℓ_new ℓ_old).lookup h = some (v_l.substLoan ℓ_new ℓ_old) := by
    rw [State.lookup_substLoan_eq, hlook_l]; rfl
  rw [hlook_sub] at hlook_r; injection hlook_r with hveq; subst hveq
  have hty_r : EqUpToRegions τ_bor (v_l.substLoan ℓ_new ℓ_old).ty := by rwa [Val.ty_substLoan]
  rcases hloan_r with ⟨w_r, heq_r, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · cases v_l with
    | loanShr ℓ_l w_l =>
      simp only [Val.substLoan, Val.loanShr.injEq] at heq_r
      obtain ⟨hℓ_map, hw_map⟩ := heq_r; subst hℓ_map; subst hw_map
      have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_sub
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l
      have hne_ln : ℓ_l ≠ ℓ_new := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfresh hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_l w_l, ℓ_l, S_l.Ω, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
        fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
      change S_l.Ω (.var x) = none at hx_l
      change (S_l.Ω.substLoan ℓ_new ℓ_old) (.var x) = none at hx_r
      change EvalVal S_l.Ω S_l.ρ (mkBor isShr ℓ_l τ_bor) hv_a? at hev_l
      change EvalVal (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ (mkBor isShr (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) τ_bor) hv_b? at hev_r
      have hvalid_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ_l τ_bor)).ValidSubstLoan ℓ_old := by
        by_cases heq_old : ℓ_l = ℓ_old
        · subst heq_old
          have hshr_l : S_l.Ω.containsLoanShr ℓ_l :=
            (State.containsLoanShr_iff_anyValTree _ ℓ_l).mpr
              (State.AnyValTree.of_lookup hlook_l (by simp [Val.treeSum, fLoanShr]))
          obtain ⟨hnlm, hnbm⟩ := hS_l.wf_Ω.noMixedLoans ℓ_l hshr_l
          have hne_hx := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
          have hlook_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ_l τ_bor)).lookup h = some (.loanShr ℓ_l w_l) := by
            rw [State.lookup_set_ne_root _ _ hne_hx, hlook_l]
          exact Or.inr ⟨(State.containsLoanShr_iff_anyValTree _ ℓ_l).mpr
              (State.AnyValTree.of_lookup hlook_set (by simp [Val.treeSum, fLoanShr])),
            State.not_containsLoanMut_set_of_false hnlm (.var x) (mkBor_containsLoanMut isShr ℓ_l ℓ_l τ_bor),
            State.not_containsBorrowMut_set_of_false hnbm (.var x) (mkBor_containsBorrowMut isShr ℓ_l ℓ_l τ_bor)⟩
        · exact State.ValidSubstLoan.set_of_copyVal hx_l
            (mkBor_containsLoanMut isShr ℓ_l ℓ_old τ_bor)
            (mkBor_containsBorrowMut isShr ℓ_l ℓ_old τ_bor)
            (mkBor_containsLoanShr isShr ℓ_l ℓ_old τ_bor)
            (fun _ => by cases isShr <;> simp [Val.containsBorrowShrRes, Ne.symm heq_old]) hvalid
      have hstep := StateRelEnv.substLoan
        (S_l := { Ω := S_l.Ω.set (.var x) (mkBor isShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        (State.FreshLoan.set_of_false hfresh (.var x) (mkBor_containsLoan isShr ℓ_l ℓ_new τ_bor hne_ln.symm))
        hvalid_set
      dsimp only [EnvState.stepTo] at hstep
      rw [State.substLoan_set_comm, mkBor_substLoan] at hstep
      exact hstep.close_except_var
        (hS_l.set_fresh_mkBor isShr hx_l (hS_l.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_l huniq_l) hty_bor hev_l)
        (hS_r.set_fresh_mkBor isShr hx_r (hS_r.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_sub huniq_r) hty_r hev_r)
        (AgreeExceptVar.refl x hv_a? S_l.ρ)
    | _ => simp [Val.substLoan] at heq_r
  · have hnot_l : ∀ ℓ' w, v_l ≠ .loanShr ℓ' w := by
      rintro ℓ' w rfl
      exact hnot_r (if ℓ' == ℓ_old then ℓ_new else ℓ') (w.substLoan ℓ_new ℓ_old) rfl
    have hne_s := hne_step hnot_l
    refine finish_sharedLoan_fresh_uniq_env (S_r := { Ω := S_l.Ω.substLoan ℓ_new ℓ_old, ρ := S_l.ρ })
      isShr hS_l hS_r huniq_l hne_s huniq_r hne_s
      hlook_l hnot_l himm_l hlook_sub hnot_r himm_r hty_bor hty_r hfresh_r hupd_r
      (max (ℓ_new + 1) (ℓ_old + 1)) ?_
    intro ℓ hfl_l hfl_r hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b
    change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
    change EvalVal Ω'_l S_l.ρ (mkBor isShr ℓ τ_bor) hv_a? at hev_a
    change EvalVal Ω'_r_ℓ S_l.ρ (mkBor isShr ℓ τ_bor) hv_b? at hev_b
    have hne_new : ℓ_new ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_left _ _) hle))
    have hne_old : ℓ_old ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_right _ _) hle))
    have hcomm := State.update_substLoan_comm hupd_ℓ_l ℓ_new ℓ_old
    have hbeq : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne_old.symm
    simp only [Val.substLoan, hbeq, Bool.false_eq_true, ↓reduceIte] at hcomm
    rw [hupd_ℓ_r] at hcomm; injection hcomm with hEq; subst hEq
    have hvalid' : Ω'_l.ValidSubstLoan ℓ_old :=
      State.validSubstLoan_of_update_loanShr_ne huniq_l hlook_l hne_old hupd_ℓ_l hvalid
    have hvalid_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).ValidSubstLoan ℓ_old :=
      State.ValidSubstLoan.set_of_copyVal hx'_l
        (mkBor_containsLoanMut isShr ℓ ℓ_old τ_bor)
        (mkBor_containsBorrowMut isShr ℓ ℓ_old τ_bor)
        (mkBor_containsLoanShr isShr ℓ ℓ_old τ_bor)
        (fun _ => by cases isShr <;> simp [Val.containsBorrowShrRes, hne_old]) hvalid'
    have hfresh' : Ω'_l.FreshLoan ℓ_new :=
      State.freshLoan_of_update_loanShr_ne hfresh hlook_l hne_new hupd_ℓ_l
    have hstep := StateRelEnv.substLoan
      (S_l := { Ω := Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (State.FreshLoan.set_of_false hfresh' (.var x) (mkBor_containsLoan isShr ℓ ℓ_new τ_bor hne_new))
      hvalid_set
    dsimp only [EnvState.stepTo] at hstep
    rw [State.substLoan_set_comm, mkBor_substLoan] at hstep
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hstep
    exact StateRelEnv.close_mkBor_same_ρ_uniq isShr
      (hS_l.wrap_loanShr_uniq hlook_l hnot_l hfl_l hupd_ℓ_l huniq_l hne_s himm_l)
      (hS_r.wrap_loanShr_uniq hlook_sub hnot_r hfl_r hupd_ℓ_r huniq_r hne_s himm_r)
      (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_ℓ_r)
      (huniq_l.of_update hupd_ℓ_l) (huniq_r.of_update hupd_ℓ_r)
      hty_bor hty_r hx'_l hx'_r hev_a hev_b hstep

theorem shrResBorrow_substLoan_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l : EnvState} {Ω'_r : State} {x_p : Var} {h : Hole} {v_l v_r v'_r : Val} {ℓ_new ℓ_old ℓ_r : Loan}
    (hS_l : S_l.WF)
    (_hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hfresh : S_l.Ω.FreshLoan ℓ_new)
    (hvalid : S_l.Ω.ValidSubstLoan ℓ_old)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : (S_l.Ω.substLoan ℓ_new ℓ_old).lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_bor : EqUpToRegions τ_bor v_l.ty)
    (hloan_r : SharedLoanStep (S_l.Ω.substLoan ℓ_new ℓ_old) v_r v'_r ℓ_r)
    (hupd_r : (S_l.Ω.substLoan ℓ_new ℓ_old).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
        (mkBor isShr ℓ_r τ_bor) { Ω := Ω'_r, ρ := S_l.ρ } :=
  shrResBorrow_substLoan_uniq_env isShr hS_l
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    (fun _ => Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr)
    hfresh hvalid hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r

end LeanDev.LLBCSharp
