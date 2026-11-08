import LeanDev.LLBCSharp.Reborrow.PostRel
import LeanDev.LLBCSharp.Reborrow.SBInsideStep

namespace LeanDev.LLBCSharp

/-! ## 3. Core Step Lifting Along `SharedReborrowSyncKeep` and `SharedReborrowSyncFresh` for `reborrowSharedLoan` -/

private theorem reborrowSharedLoan_step_syncKeep
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {vh_k : ValHole} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (heq_sub : h_r = ((Hole.abs absId 1).step .loanShr).append vh_k)
    (hne_k : vh_k ≠ .here)
    (hlook_k : v_keep.lookup vh_k = some v_r)
    (hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r) :
    ∃ vh_l v_l v'_l ℓ_l Ω'_l,
      SharedReborrowSyncKeep S_l.Ω v v_keep v_fresh splits vh_k vh_l ∧
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  have hfreshAbs_r : Ω_r.FreshAbsId absId :=
    State.FreshAbsId.of_rewriteBorrowShrList
      (State.FreshAbsId.of_rewriteBorrowShrRes (State.FreshAbsId.of_update hfreshAbs hupd) hrew)
      hrewSplits
  have hns_v : v.noStackedLoanShr = Bool.true := by
    have hns_loan := hS_l.wf_Ω.noStackedLoanShr.of_lookup hloan
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns_loan
    exact hns_loan.2
  have hstep_l : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
  rcases hloan_r with ⟨w_k, rfl, rfl⟩ | ⟨hnotLoan_k, hfresh_push, rfl⟩
  · obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, _, hsp⟩ :=
      SharedReborrowSyncKeep.of_lookup_loanShr hpart hns_v hlook_k
    have hlook_l_full : S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l w_l) :=
      (State.lookup_append hstep_l vh_l).trans hlook_l
    have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn S_l.Ω :=
      huniq.of_absId?_eq (by simp)
    have hupd_l_full : S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_l w_l) = some S_l.Ω :=
      State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
    have himm_l : (Val.loanShr ℓ_l w_l).canTakeImmBor = Bool.true :=
      Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
    have hlook_r_full :
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r =
          some (.loanShr ℓ_r w_k) := by
      rw [heq_sub]
      exact (State.lookup_pushAbs_slot1_loanShr_append hfreshAbs_r vh_k).trans hlook_k
    have huniq_r :
        h_r.UniqueAbsIn (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) := by
      rw [heq_sub]
      exact Hole.uniqueAbsIn_pushAbs_slot1_loanShr_append hfreshAbs_r vh_k
    have hupd_r_self := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r_full
    rw [hupd_r_self] at hupd_r
    injection hupd_r with hEq_r; subst hEq_r
    have hne_1 : ℓ₁ ≠ ℓ_l := State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full hfreshLoan
    have hne_sp : ∀ p ∈ splits, p.2 ≠ ℓ_l :=
      fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full (hfreshSplits p hp)
    refine ⟨vh_l, .loanShr ℓ_l w_l, .loanShr ℓ_l w_l, ℓ_l, S_l.Ω,
      hsync, hlook_l_full, himm_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_l_full, ?_⟩
    rw [hsync.lookup_ty_eq hlook_l hlook_k]
    rcases hsp with ⟨rfl, _⟩ | hmem_sp
    · exact reborrowSL_valStateRel_same hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hne_1 hne_sp
    · exact reborrowSL_valStateRel_mem_split hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hmem_sp hne_1 hne_sp
  · obtain ⟨v'_k, hupd_k, _⟩ := Val.update_lookup_self v_keep vh_k hlook_k (.loanShr ℓ_r v_r)
    have hupd_r_push :
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r (.loanShr ℓ_r v_r) =
          some (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v'_k] }) := by
      rw [heq_sub]
      exact State.update_pushAbs_slot1_loanShr_append hfreshAbs_r hupd_k
    rw [hupd_r_push] at hupd_r
    injection hupd_r with hEq_r; subst hEq_r
    obtain ⟨hfresh_r, _, _, _⟩ :=
      reborrowSL_freshLoan_back hloan hpart hupd hrew hrewSplits hfresh_push
    rcases hpart.sync_wrap_or_split_fresh_of_lookup_keep hlook_k hnotLoan_k hnotStep_k hupd_k with
      ⟨vh_l, u_l, v'_l, hsync, hlook_l, hnotLoan_l, hnotEnd_l, hne_imp, hupd_l, hpart'⟩ |
      ⟨vh_l, u_l, v'_l, vh_f_sym, w_sym, σ, τ, v_f_mid,
        hsync, hlook_l, hnotLoan_l, hnotEnd_l, hne_imp, hupd_l, hpart_mid,
        hlook_sym, hupd_sym, hno_sym, hplain, hfreshSym, hsize, hty⟩ |
      ⟨vh_l, ℓ_a, u_l, u_f, splits_u, pre, suf, hsync, hfresh_at, hpart'⟩
    · obtain ⟨Ω'_l, hlook_l_full, hupd_l_full, hval⟩ :=
        reborrowSharedLoan_post_rel_keep_wrap (τ_bor := v_r.ty) hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_l hnotLoan_l (Hole.append_ne_step_loanShr (hne_imp hne_k) hnotEnd_l) hupd_l hpart'
      have himm_l : u_l.canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      refine ⟨vh_l, u_l, .loanShr ℓ_r u_l, ℓ_r, Ω'_l,
        hsync, hlook_l_full, himm_l, Or.inr ⟨hnotLoan_l, hfresh_r, rfl⟩, hupd_l_full, ?_⟩
      rw [hsync.lookup_ty_eq hlook_l hlook_k]
      exact hval
    · obtain ⟨Ω'_l, hlook_l_full, hupd_l_full, hval⟩ :=
        reborrowSharedLoan_post_rel_keep_sym_wrap (τ_bor := v_r.ty) hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_l hnotLoan_l (Hole.append_ne_step_loanShr (hne_imp hne_k) hnotEnd_l) hupd_l hpart_mid
          hlook_sym hupd_sym hplain hfreshSym hsize hty hno_sym
      have himm_l : u_l.canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      refine ⟨vh_l, u_l, .loanShr ℓ_r u_l, ℓ_r, Ω'_l,
        hsync, hlook_l_full, himm_l, Or.inr ⟨hnotLoan_l, hfresh_r, rfl⟩, hupd_l_full, ?_⟩
      rw [hsync.lookup_ty_eq hlook_l hlook_k]
      exact hval
    · have hlook_l : v.lookup vh_l = some (.loanShr ℓ_a u_l) := hfresh_at.lookup_left
      have hsplit_eq : splits = pre ++ suf := hfresh_at.splits_eq
      obtain ⟨hlook_l_full, hval⟩ :=
        reborrowSharedLoan_post_rel_keep_split (τ_bor := v_r.ty) hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_l hsplit_eq hpart'
      have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn S_l.Ω :=
        huniq.of_absId?_eq (by simp)
      have hupd_l_full : S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_a u_l) = some S_l.Ω :=
        State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
      have himm_l : (Val.loanShr ℓ_a u_l).canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      refine ⟨vh_l, .loanShr ℓ_a u_l, .loanShr ℓ_a u_l, ℓ_a, S_l.Ω,
        hsync, hlook_l_full, himm_l, Or.inl ⟨u_l, rfl, rfl⟩, hupd_l_full, ?_⟩
      rw [hsync.lookup_ty_eq hlook_l hlook_k]
      exact hval

private theorem reborrowSharedLoan_step_syncFresh
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh u_f v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {vh_f : ValHole} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (heq_sub : h_r = (h_loan.step .loanShr).append vh_f)
    (hne_f : vh_f ≠ .here)
    (hlook_f : v_fresh.lookup vh_f = some u_f)
    (hrew_uf : Val.BorrowRewrite u_f v_r)
    (hnotStep_f : ¬ Hole.ValHole.EndsWithLoanShr vh_f)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r) :
    ∃ vh_l v_l v'_l ℓ_l Ω'_l,
      SharedReborrowSyncFresh S_l.Ω v v_keep v_fresh splits vh_f vh_l ∧
      S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update ((h_loan.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  have hnotNew : h_r.absId? ≠ some absId := by
    rw [heq_sub, Hole.absId?_append_priv, Hole.absId?_step_priv]
    exact Hole.absId?_ne_of_lookup_of_freshAbsId hloan hfreshAbs
  have hns_v : v.noStackedLoanShr = Bool.true := by
    have hns_loan := hS_l.wf_Ω.noStackedLoanShr.of_lookup hloan
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns_loan
    exact hns_loan.2
  have hstep_l : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
  have hrel := StateRelEnv.reborrowSharedLoan (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
    hfreshSplits hneSplits hnodupSplits hrewSplits
  have hΩ_end :
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).WF :=
    (hrel.preserves_wf hS_l).wf_Ω
  have hty_uf : u_f.ty = v_r.ty := hrew_uf.ty_eq
  rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnotLoan_r, hfresh_push, rfl⟩
  · obtain ⟨w_f, rfl, _⟩ := hrew_uf.loanShr_inv_right
    obtain ⟨vh_l, ℓ_l, w_l, hsync, hlook_l, _, hsp⟩ :=
      SharedReborrowSyncFresh.of_lookup_loanShr hpart hns_v hlook_f
    have hlook_l_full : S_l.Ω.lookup ((h_loan.step .loanShr).append vh_l) = some (.loanShr ℓ_l w_l) :=
      (State.lookup_append hstep_l vh_l).trans hlook_l
    have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn S_l.Ω :=
      huniq.of_absId?_eq (by simp)
    have hupd_l_full : S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_l w_l) = some S_l.Ω :=
      State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
    have himm_l : (Val.loanShr ℓ_l w_l).canTakeImmBor = Bool.true :=
      Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
    have huniq_r := hΩ_end.allUniqueAbs.uniqueAbsIn h_r
    have hupd_r_self := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r
    rw [hupd_r_self] at hupd_r
    injection hupd_r with hEq_r; subst hEq_r
    have hne_1 : ℓ₁ ≠ ℓ_l := State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full hfreshLoan
    have hne_sp : ∀ p ∈ splits, p.2 ≠ ℓ_l :=
      fun p hp => State.ne_of_lookup_loanShr_of_freshLoan hlook_l_full (hfreshSplits p hp)
    refine ⟨vh_l, .loanShr ℓ_l w_l, .loanShr ℓ_l w_l, ℓ_l, S_l.Ω,
      hsync, hlook_l_full, himm_l, Or.inl ⟨w_l, rfl, rfl⟩, hupd_l_full, ?_⟩
    rw [(hsync.lookup_ty_eq hlook_l hlook_f).trans hty_uf]
    rcases hsp with ⟨rfl, _⟩ | hmem_sp
    · exact reborrowSL_valStateRel_same hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hne_1 hne_sp
    · exact reborrowSL_valStateRel_mem_split hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hmem_sp hne_1 hne_sp
  · have hnotLoan_f : ∀ ℓ w, u_f ≠ .loanShr ℓ w := by
      intro ℓ w hEq
      subst hEq
      obtain ⟨w₂, hEq_r, _⟩ := hrew_uf.loanShr_inv_left
      exact hnotLoan_r ℓ w₂ hEq_r
    obtain ⟨v'_f, hupd_f, _⟩ := Val.update_lookup_self v_fresh vh_f hlook_f (.loanShr ℓ_r u_f)
    obtain ⟨hfresh_r, _, _, _⟩ :=
      reborrowSL_freshLoan_back hloan hpart hupd hrew hrewSplits hfresh_push
    have hlook_r_base : Ω_r.lookup ((h_loan.step .loanShr).append vh_f) = some v_r := by
      rw [← heq_sub, ← State.lookup_pushAbs_of_absId?_ne_priv (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) hnotNew]
      exact hlook_r
    rcases hpart.sync_wrap_or_split_kept_of_lookup_fresh hlook_f hnotLoan_f hnotStep_f hupd_f with
      ⟨vh_l, u_l, v'_l, hsync, hlook_l, hnotLoan_l, hnotEnd_l, hne_imp, hupd_l, hpart'⟩ |
      ⟨vh_l, ℓ_a, u_l, u_k, splits_u, pre, suf, hsync, hkept, hpart'⟩
    · obtain ⟨Ω'_l, u_r', Ω''_r, hlook_l_full, hupd_l_full, hlook_rf, hupd_rf, hval⟩ :=
        reborrowSharedLoan_post_rel_fresh_wrap (τ_bor := v_r.ty) hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_f hupd_f hlook_l hnotLoan_l (Hole.append_ne_step_loanShr (hne_imp hne_f) hnotEnd_l) hupd_l hpart'
      rw [hlook_r_base] at hlook_rf
      injection hlook_rf with hEq_u; subst hEq_u
      rw [State.update_pushAbs_of_absId?_ne_priv hnotNew, heq_sub, hupd_rf] at hupd_r
      injection hupd_r with hEq_r; subst hEq_r
      have himm_l : u_l.canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      refine ⟨vh_l, u_l, .loanShr ℓ_r u_l, ℓ_r, Ω'_l,
        hsync, hlook_l_full, himm_l, Or.inr ⟨hnotLoan_l, hfresh_r, rfl⟩, hupd_l_full, ?_⟩
      rw [(hsync.lookup_ty_eq hlook_l hlook_f).trans hty_uf]
      exact hval
    · have hlook_l : v.lookup vh_l = some (.loanShr ℓ_a u_l) := hkept.lookup_left
      have hsplit_eq : splits = pre ++ suf := hkept.splits_eq
      obtain ⟨u_r', Ω''_r, hlook_l_full, hlook_rf, hupd_rf, hval⟩ :=
        reborrowSharedLoan_post_rel_fresh_split (τ_bor := v_r.ty) hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
          hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
          hfresh_push hlook_f hupd_f hlook_l hsplit_eq hpart'
      rw [hlook_r_base] at hlook_rf
      injection hlook_rf with hEq_u; subst hEq_u
      rw [State.update_pushAbs_of_absId?_ne_priv hnotNew, heq_sub, hupd_rf] at hupd_r
      injection hupd_r with hEq_r; subst hEq_r
      have huniq_l : ((h_loan.step .loanShr).append vh_l).UniqueAbsIn S_l.Ω :=
        huniq.of_absId?_eq (by simp)
      have hupd_l_full : S_l.Ω.update ((h_loan.step .loanShr).append vh_l) (.loanShr ℓ_a u_l) = some S_l.Ω :=
        State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l_full
      have himm_l : (Val.loanShr ℓ_a u_l).canTakeImmBor = Bool.true :=
        Val.canTakeImmBor_of_lookup_priv hpart.canTakeImmBor_left_priv hlook_l
      refine ⟨vh_l, .loanShr ℓ_a u_l, .loanShr ℓ_a u_l, ℓ_a, S_l.Ω,
        hsync, hlook_l_full, himm_l, Or.inl ⟨u_l, rfl, rfl⟩, hupd_l_full, ?_⟩
      rw [(hsync.lookup_ty_eq hlook_l hlook_f).trans hty_uf]
      exact hval

/-! ## 4. Branch 1 (`h_fresh : h_r.absId? = some absId`): Step and Resolution Theorems -/

theorem sharedBorrow_reborrowSharedLoan_fresh_step
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (h_fresh : h_r.absId? = some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r) :
    ∃ h₀_l ℓ_l₀ w_l vh_l v_l v'_l ℓ_l Ω'_l,
      ((h₀_r = .abs absId 1 ∧ ℓ_b = ℓ₀ ∧ w_r = v_keep ∧ h₀_l = h_loan ∧ ℓ_l₀ = ℓ₀ ∧ w_l = v) ∨
       (h₀_r.insideAbs = Bool.true ∧ ((ℓ_l₀ = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l₀, ℓ_b) ∈ splits))) ∧
      S_l.Ω.lookup h₀_l = some (.loanShr ℓ_l₀ w_l) ∧
      Val.RPathLift w_l w_r vh vh_l ∧
      (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) ∧
      S_l.Ω.lookup ((h₀_l.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update ((h₀_l.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  have hrel := StateRelEnv.reborrowSharedLoan (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
    hfreshSplits hneSplits hnodupSplits hrewSplits
  have hne_step : ∀ h' : Hole, h_r ≠ h'.step .loanShr :=
    Hole.ne_step_loanShr_of_lookup_resolvePlace (hrel.preserves_wf hS_l).wf_Ω hres_r hlook_r
  have hnotStep_vh : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr :=
    ValHole.step_ne_loanShr_of_ne_step heq_hr hne_step
  have hfreshAbs_r : Ω_r.FreshAbsId absId :=
    State.FreshAbsId.of_rewriteBorrowShrList
      (State.FreshAbsId.of_rewriteBorrowShrRes (State.FreshAbsId.of_update hfreshAbs hupd) hrew)
      hrewSplits
  have habs₀ : h₀_r.absId? = some absId := by
    have heq := congrArg Hole.absId? heq_hr
    rw [h_fresh, Hole.absId?_append_priv, Hole.absId?_step_priv] at heq
    exact heq.symm
  rcases h₀_r_cases_fresh hfreshAbs_r habs₀ hlook₀_r with
    ⟨rfl, hℓ_b, hw_r⟩ | ⟨vh₀, h₀_eq, hlook_vh₀⟩
  · subst hℓ_b; subst hw_r
    have hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh :=
      ValHole.not_endsWithLoanShr_of_ne_step heq_hr hne_step
    obtain ⟨vh_l, v_l, v'_l, ℓ_l, Ω'_l, hsync, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
      reborrowSharedLoan_step_syncKeep hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
        heq_hr (fun h => by rw [h] at heq_hr; exact hne_step _ heq_hr) hlook_vh hnotStep_k hloan_r hupd_r
    exact ⟨h_loan, ℓ_b, v, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hloan, hsync.to_pathLift, hnotStep_vh, hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  · let vh_k : ValHole := (vh₀.step .loanShr).append vh
    have heq_sub : h_r = ((Hole.abs absId 1).step .loanShr).append vh_k := by
      rw [heq_hr, h₀_eq, Hole.append_step_append_priv]
    have hlook_k : v_keep.lookup vh_k = some v_r := by
      have hstep_vh₀ : v_keep.lookup (vh₀.step .loanShr) = some w_r := by
        simp [Val.lookup, hlook_vh₀]
      rw [Val.lookup_append_priv hstep_vh₀ vh, hlook_vh]
    have hnotStep_k : ¬ Hole.ValHole.EndsWithLoanShr vh_k :=
      ValHole.not_endsWithLoanShr_of_ne_step heq_sub hne_step
    obtain ⟨vh_l_full, v_l, v'_l, ℓ_l, Ω'_l, hsync, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
      reborrowSharedLoan_step_syncKeep hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
        heq_sub (fun h => by rw [h] at heq_sub; exact hne_step _ heq_sub) hlook_k hnotStep_k hloan_r hupd_r
    obtain ⟨vh₀_l, ℓ_l_in, w_l, vh₁_l, hvh_l_eq, hlook_in, _, hsp, hpl⟩ :=
      hsync.via_inner_loanShr rfl hlook_vh₀
    have hstep_loan : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
    have hlook₀_l : S_l.Ω.lookup ((h_loan.step .loanShr).append vh₀_l) = some (.loanShr ℓ_l_in w_l) := by
      rw [State.lookup_append hstep_loan vh₀_l, hlook_in]
    have h_hole_eq : (((h_loan.step .loanShr).append vh₀_l).step .loanShr).append vh₁_l =
        (h_loan.step .loanShr).append vh_l_full := by
      rw [Hole.append_step_append_priv, ← hvh_l_eq]
    have hinAbs₀ : h₀_r.insideAbs = Bool.true := by
      rw [h₀_eq]; exact Hole.insideAbs_abs_step_append absId 1 .loanShr vh₀
    exact ⟨(h_loan.step .loanShr).append vh₀_l, ℓ_l_in, w_l, vh₁_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inr ⟨hinAbs₀, hsp⟩, hlook₀_l, hpl, hnotStep_vh,
      h_hole_eq ▸ hlook_l, himm_l, hloan_l, h_hole_eq ▸ hupd_l, hval⟩

theorem sharedBorrow_reborrowSharedLoan_fresh
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {r₀ : HoleRoot} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole} {hv? : Option HLLC.Val}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (h_fresh : h_r.absId? = some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
    (horigin :
      (h₀_r.root = r₀ ∧
          h₀_r.insideAbs = false ∧
            h₀_r.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l : Val) (vh_l : ValHole),
                S_l.Ω.lookup h₀_r = some (Val.loanShr ℓ_l w_l) →
                  LiftRel w_l w_r vh vh_l → ResolvePlace S_l.Ω Cap.imm p ((h₀_r.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          (ℓ_l ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_l ≠ p.2) ∧
            ((ℓ_b = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (∃ p ∈ splits, ℓ_l = p.1 ∧ ℓ_b = p.2) ∨
             (ℓ_b ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_b ≠ p.2) ∧ ℓ_l = ℓ_b))) ∧
            ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
              S_l.Ω.lookup h₀_l = some (Val.loanShr ℓ_l w_l) →
                LiftRel w_l w_r vh vh_l → ResolvePlace S_l.Ω Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨h₀_l, ℓ_l₀, w_l, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      hcases, hlook₀_l, hpl, hnotStep, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
    sharedBorrow_reborrowSharedLoan_fresh_step hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr h_fresh hlook₀_r hlook_vh
  refine ⟨(h₀_l.step .loanShr).append vh_l, v_l, v'_l, ℓ_l, Ω'_l,
    ?_, hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  rcases hcases with ⟨rfl, hℓ_b, hw_r, rfl, hℓ_l₀, rfl⟩ | ⟨hinAbs₀, hsp⟩
  · subst hℓ_b; subst hw_r; subst hℓ_l₀
    exact resolve_of_horigin_top_loan to_lift hnotStep hlook_vh hloan
      hfreshLoan hfreshSplits hneSplits (Or.inl rfl) (Or.inr rfl) hpl horigin
  · rcases horigin with ⟨_, hinAbs_false, _, _⟩ | ⟨ℓ_l_orig, hR, hany⟩
    · rw [hinAbs₀] at hinAbs_false; cases hinAbs_false
    · have hne_1 : ℓ_l₀ ≠ ℓ₁ := (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l hfreshLoan).symm
      have hne_sp : ∀ q ∈ splits, ℓ_l₀ ≠ q.2 :=
        fun q hq => (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l (hfreshSplits q hq)).symm
      have hℓ_eq : ℓ_l_orig = ℓ_l₀ :=
        reborrowLoanRel_eq_of_step_priv hnodupSplits hneSplits (hsp.imp And.left id) hne_1 hne_sp hR
      subst hℓ_eq
      exact hany h₀_l w_l vh_l hlook₀_l (to_lift hpl hlook_vh hnotStep)

/-! ## 5. Branch 2 (`¬ h_pos ∧ ¬ h_fresh`): Step and Resolution Theorems -/

private theorem ValStep.eq_loanShr_of_lookup_step_append
    {Ω : State} {h_loan : Hole} {ℓ : Loan} {w v_r : Val} {δ₀ : ValStep} {vh : ValHole}
    (hlook_loan : Ω.lookup h_loan = some (.loanShr ℓ w))
    (hlook_r : Ω.lookup ((h_loan.step δ₀).append vh) = some v_r) :
    δ₀ = .loanShr := by
  have hnone_of : ∀ δ, δ ≠ .loanShr → Ω.lookup (h_loan.step δ) = none := by
    intro δ hne; cases δ <;> first | exact False.elim (hne rfl) | simp [State.lookup, hlook_loan]
  by_cases h : δ₀ = .loanShr
  · exact h
  · rw [State.lookup_append_none (hnone_of δ₀ h) vh] at hlook_r; cases hlook_r

private theorem sharedBorrow_reborrowSharedLoan_keep_step_sub
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w₁ w_r w_r_loan v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh vh_f : ValHole} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup
      ((h_loan.step .loanShr).append vh_f) = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update
      ((h_loan.step .loanShr).append vh_f) v'_r = some Ω'_r)
    (heq_hr : (h_loan.step .loanShr).append vh_f = (h₀_r.step .loanShr).append vh)
    (hne_step : ∀ h' : Hole, (h_loan.step .loanShr).append vh_f ≠ h'.step .loanShr)
    (hnotStep_vh : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr)
    (hlook₀_1 : Ω₁.lookup h₀_r = some (.loanShr ℓ_b w₁))
    (hrew_w₁ : Val.BorrowRewrite w₁ w_r)
    (hlook₁_loan : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh))
    (hlook_push_loan : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_loan
      = some (.loanShr ℓ₁ w_r_loan))
    (hrew_vf : Val.BorrowRewrite v_fresh w_r_loan) :
    ∃ h₀_l ℓ_l₀ w_l vh_l v_l v'_l ℓ_l Ω'_l,
      ((h₀_r = h_loan ∧ ℓ_b = ℓ₁ ∧ h₀_l = h_loan ∧ ℓ_l₀ = ℓ₀ ∧ w_l = v) ∨
       (h₀_l = h₀_r ∧ ℓ_l₀ = ℓ_b) ∨
       (h₀_r.insideSharedValue = Bool.true ∧ ((ℓ_l₀ = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l₀, ℓ_b) ∈ splits))) ∧
      S_l.Ω.lookup h₀_l = some (.loanShr ℓ_l₀ w_l) ∧
      Val.RPathLift w_l w_r vh vh_l ∧
      (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) ∧
      S_l.Ω.lookup ((h₀_l.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update ((h₀_l.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  have hstep_push :
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup (h_loan.step .loanShr) =
        some w_r_loan := by
    simp [State.lookup, hlook_push_loan]
  have hlook_w_r_loan : w_r_loan.lookup vh_f = some v_r := by
    rw [← State.lookup_append hstep_push vh_f]; exact hlook_r
  obtain ⟨u_f, hlook_f, hrew_uf⟩ := hrew_vf.lookup_right hlook_w_r_loan
  have hnotStep_f : ¬ Hole.ValHole.EndsWithLoanShr vh_f :=
    ValHole.not_endsWithLoanShr_of_ne_step rfl hne_step
  obtain ⟨vh_l, v_l, v'_l, ℓ_l, Ω'_l, hsync, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
    reborrowSharedLoan_step_syncFresh hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      rfl (fun h => by rw [h] at hne_step; exact hne_step _ rfl) hlook_f hrew_uf hnotStep_f hlook_r hloan_r hupd_r
  rcases Hole.step_append_eq_step_append_iff heq_hr.symm with
    ⟨h₀_eq, _, rfl⟩ | ⟨vh₀, hloan_eq, rfl⟩ | ⟨vh₀, h₀_eq, hvh_f_eq⟩
  · subst h₀_eq
    rw [hlook₁_loan] at hlook₀_1
    injection hlook₀_1 with hEq
    injection hEq with hℓ hw
    subst hw
    exact ⟨h₀_r, ℓ₀, v, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inl ⟨rfl, hℓ.symm, rfl, rfl, rfl⟩,
      hloan, hrew_w₁.pathLift_right hsync.to_pathLift, hnotStep_vh,
      hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  · obtain ⟨w_l, hlook₀_l, hsub_l, hw_upd⟩ :=
      State.lookup_update_step_loanShr_append_inv
        (hloan_eq ▸ hloan) (hloan_eq ▸ hupd) hlook₀_1
    have hpl₁ : Val.RPathLift w_l w₁ ((vh₀.step .loanShr).append vh_f) ((vh₀.step .loanShr).append vh_l) :=
      Val.RPathLift.of_update_loanShr_inside hsub_l hw_upd hsync.to_pathLift
    have hpl : Val.RPathLift w_l w_r ((vh₀.step .loanShr).append vh_f) ((vh₀.step .loanShr).append vh_l) :=
      hrew_w₁.pathLift_right hpl₁
    have h_hole_eq : (h₀_r.step .loanShr).append ((vh₀.step .loanShr).append vh_l) =
        (h_loan.step .loanShr).append vh_l := by
      rw [← Hole.append_step_append_priv, ← hloan_eq]
    exact ⟨h₀_r, ℓ_b, w_l, (vh₀.step .loanShr).append vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inr (Or.inl ⟨rfl, rfl⟩), hlook₀_l, hpl, hnotStep_vh,
      h_hole_eq.symm ▸ hlook_l, himm_l, hloan_l, h_hole_eq.symm ▸ hupd_l, hval⟩
  · have hstep₁ : Ω₁.lookup (h_loan.step .loanShr) = some v_fresh := by
      simp [State.lookup, hlook₁_loan]
    have hlook_vh₀ : v_fresh.lookup vh₀ = some (.loanShr ℓ_b w₁) := by
      rw [← State.lookup_append hstep₁ vh₀, ← h₀_eq]; exact hlook₀_1
    obtain ⟨vh₀_l, ℓ_l_in, w_l, vh₁_l, hvh_l_eq, hlook_in, _, hsp, hpl₁⟩ :=
      hsync.via_inner_loanShr hvh_f_eq hlook_vh₀
    have hstep_loan : S_l.Ω.lookup (h_loan.step .loanShr) = some v := by simp [State.lookup, hloan]
    have hlook₀_l : S_l.Ω.lookup ((h_loan.step .loanShr).append vh₀_l) = some (.loanShr ℓ_l_in w_l) := by
      rw [State.lookup_append hstep_loan vh₀_l, hlook_in]
    have h_hole_eq : (((h_loan.step .loanShr).append vh₀_l).step .loanShr).append vh₁_l =
        (h_loan.step .loanShr).append vh_l := by
      rw [Hole.append_step_append_priv, ← hvh_l_eq]
    have hinShr₀ : h₀_r.insideSharedValue = Bool.true := by
      rw [h₀_eq]; exact Hole.insideSharedValue_step_loanShr_append h_loan vh₀
    exact ⟨(h_loan.step .loanShr).append vh₀_l, ℓ_l_in, w_l, vh₁_l, v_l, v'_l, ℓ_l, Ω'_l,
      Or.inr (Or.inr ⟨hinShr₀, hsp⟩), hlook₀_l, hrew_w₁.pathLift_right hpl₁, hnotStep_vh,
      h_hole_eq ▸ hlook_l, himm_l, hloan_l, h_hole_eq ▸ hupd_l, hval⟩

theorem sharedBorrow_reborrowSharedLoan_keep_step
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hnot_pos : ¬ ((h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId))
    (hnot_fresh : h_r.absId? ≠ some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r) :
    ∃ h₀_l ℓ_l₀ w_l vh_l v_l v'_l ℓ_l Ω'_l,
      ((h₀_r = h_loan ∧ ℓ_b = ℓ₁ ∧ h₀_l = h_loan ∧ ℓ_l₀ = ℓ₀ ∧ w_l = v) ∨
       (h₀_l = h₀_r ∧ ℓ_l₀ = ℓ_b) ∨
       (h₀_r.insideSharedValue = Bool.true ∧ ((ℓ_l₀ = ℓ_b ∧ ℓ_b ∈ v.allLoansShr) ∨ (ℓ_l₀, ℓ_b) ∈ splits))) ∧
      S_l.Ω.lookup h₀_l = some (.loanShr ℓ_l₀ w_l) ∧
      Val.RPathLift w_l w_r vh vh_l ∧
      (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) ∧
      S_l.Ω.lookup ((h₀_l.step .loanShr).append vh_l) = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update ((h₀_l.step .loanShr).append vh_l) v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  have hrel := StateRelEnv.reborrowSharedLoan (regions := regions)
    hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
    hfreshSplits hneSplits hnodupSplits hrewSplits
  have hΩ_end :
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).WF :=
    (hrel.preserves_wf hS_l).wf_Ω
  have hne_step : ∀ h' : Hole, h_r ≠ h'.step .loanShr :=
    Hole.ne_step_loanShr_of_lookup_resolvePlace hΩ_end hres_r hlook_r
  have hnotStep_vh : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr :=
    ValHole.step_ne_loanShr_of_ne_step heq_hr hne_step
  have hnotNew₀ : h₀_r.absId? ≠ some absId := by
    rwa [heq_hr, Hole.absId?_append_priv, Hole.absId?_step_priv] at hnot_fresh
  have hlook₀_end : Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
    rwa [State.lookup_pushAbs_of_absId?_ne_priv hnotNew₀] at hlook₀_r
  obtain ⟨u_mid, hlook_mid, hrew_mid⟩ := hrewSplits.lookup_borrowRewrite_back hlook₀_end
  obtain ⟨u₁, hlook₀_1, hrew₁⟩ := hrew.lookup_borrowRewrite_back hlook_mid
  obtain ⟨w₁, rfl, hrew_w₁⟩ := (hrew₁.trans hrew_mid).loanShr_inv_right
  have hlook₁_loan : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  obtain ⟨u_mid_loan, hlook₂_loan, hrew_loan₁⟩ := hrew.lookup_borrowRewrite_forward hlook₁_loan
  obtain ⟨u_r_loan, hlook_r_loan, hrew_loan₂⟩ := hrewSplits.lookup_borrowRewrite_forward hlook₂_loan
  obtain ⟨w_r_loan, rfl, hrew_vf⟩ := (hrew_loan₁.trans hrew_loan₂).loanShr_inv_left
  have hnotNew_loan : h_loan.absId? ≠ some absId :=
    Hole.absId?_ne_of_lookup_of_freshAbsId hloan hfreshAbs
  have hlook_push_loan :
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_loan =
        some (.loanShr ℓ₁ w_r_loan) := by
    rw [State.lookup_pushAbs_of_absId?_ne_priv hnotNew_loan, hlook_r_loan]
  have hpref_or_eq : h_r = h_loan ∨ (h_loan.IsPrefixOf h_r ∧ h_r ≠ h_loan) := by
    by_cases heq : h_r = h_loan
    · exact Or.inl heq
    · by_cases hpref : h_loan.IsPrefixOf h_r
      · exact Or.inr ⟨hpref, heq⟩
      · by_cases hpref_r : h_r.IsPrefixOf h_loan
        · exact False.elim (hnot_pos ⟨Or.inr ⟨hpref_r, heq⟩, hnot_fresh⟩)
        · exact False.elim (hnot_pos ⟨Or.inl ⟨hpref, hpref_r⟩, hnot_fresh⟩)
  rcases hpref_or_eq with rfl | ⟨hpref, hne_hr⟩
  · rw [hlook_push_loan] at hlook_r
    injection hlook_r with hEq_vr; subst hEq_vr
    rcases hloan_r with ⟨w_r', hEq_loan, rfl⟩ | ⟨hnotLoan_r, _, _⟩
    · injection hEq_loan with hEq_ℓ hEq_w; subst hEq_ℓ hEq_w
      have huniq_r := hΩ_end.allUniqueAbs.uniqueAbsIn h_r
      have hupd_r_self := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_push_loan
      rw [hupd_r_self] at hupd_r
      injection hupd_r with hEq_r; subst hEq_r
      obtain ⟨w_l, hlook₀_l, hsub_l, hw_upd⟩ :=
        State.lookup_update_step_loanShr_append_inv
          (heq_hr ▸ hloan) (heq_hr ▸ hupd) hlook₀_1
      have hlook_w₁ : w₁.lookup vh = some (.loanShr ℓ₁ v_fresh) := Val.lookup_of_update hw_upd
      have hpl₁ : Val.RPathLift w_l w₁ vh vh :=
        Val.RPathLift.of_update_loanShr_not_inside hsub_l hw_upd hpart.sizeof_fresh_eq_priv hlook_w₁
          (ValHole.ne_step_append_self vh .loanShr)
      have hpl : Val.RPathLift w_l w_r vh vh := hrew_w₁.pathLift_right hpl₁
      have himm_l : (Val.loanShr ℓ₀ v).canTakeImmBor = Bool.true := hpart.canTakeImmBor_left_priv
      have hupd_l : S_l.Ω.update h_r (.loanShr ℓ₀ v) = some S_l.Ω :=
        State.update_self_of_lookup_uniqueAbsIn huniq hloan
      have hval := reborrowSL_valStateRel_01 (τ_bor := w_r_loan.ty) (regions := regions) hS_l
        hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      refine ⟨h₀_r, ℓ_b, w_l, vh, .loanShr ℓ₀ v, .loanShr ℓ₀ v, ℓ₀, S_l.Ω,
        Or.inr (Or.inl ⟨rfl, rfl⟩), hlook₀_l, hpl, hnotStep_vh,
        heq_hr ▸ hloan, himm_l, Or.inl ⟨v, rfl, rfl⟩, heq_hr ▸ hupd_l, ?_⟩
      change ValStateRelEnv (.borrowShr ℓ₀ v.ty) S_l (.borrowShr ℓ₁ w_r_loan.ty) _
      rw [hpart.ty_fresh.symm.trans hrew_vf.ty_eq]
      exact hval
    · exact False.elim (hnotLoan_r ℓ₁ w_r_loan rfl)
  · obtain ⟨vh_full, rfl⟩ := Hole.isPrefixOf_iff_append.mp hpref
    rcases Hole.ValHole.cases_head vh_full with rfl | ⟨δ₀, vh_f, rfl⟩
    · exact False.elim (hne_hr rfl)
    · rw [Hole.append_prepend] at hlook_r heq_hr hres_r hupd_r hne_step hnot_fresh
      have hδ₀ : δ₀ = .loanShr := ValStep.eq_loanShr_of_lookup_step_append hlook_push_loan hlook_r
      subst hδ₀
      exact sharedBorrow_reborrowSharedLoan_keep_step_sub hS_l hloan hpart hfreshLoan hfreshAbs
        hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
        hlook_r hloan_r hupd_r heq_hr hne_step hnotStep_vh hlook₀_1 hrew_w₁ hlook₁_loan hlook_push_loan hrew_vf

theorem sharedBorrow_reborrowSharedLoan_keep
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {r₀ : HoleRoot} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole} {hv? : Option HLLC.Val}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hnot_pos : ¬ ((h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId))
    (hnot_fresh : h_r.absId? ≠ some absId)
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
    (horigin :
      (h₀_r.root = r₀ ∧
          h₀_r.insideAbs = false ∧
            h₀_r.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l : Val) (vh_l : ValHole),
                S_l.Ω.lookup h₀_r = some (Val.loanShr ℓ_l w_l) →
                  LiftRel w_l w_r vh vh_l → ResolvePlace S_l.Ω Cap.imm p ((h₀_r.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          (ℓ_l ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_l ≠ p.2) ∧
            ((ℓ_b = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (∃ p ∈ splits, ℓ_l = p.1 ∧ ℓ_b = p.2) ∨
             (ℓ_b ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_b ≠ p.2) ∧ ℓ_l = ℓ_b))) ∧
            ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
              S_l.Ω.lookup h₀_l = some (Val.loanShr ℓ_l w_l) →
                LiftRel w_l w_r vh vh_l → ResolvePlace S_l.Ω Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  obtain ⟨h₀_l, ℓ_l₀, w_l, vh_l, v_l, v'_l, ℓ_l, Ω'_l,
      hcases, hlook₀_l, hpl, hnotStep, hlook_l, himm_l, hloan_l, hupd_l, hval⟩ :=
    sharedBorrow_reborrowSharedLoan_keep_step hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr hnot_pos hnot_fresh hlook₀_r hlook_vh
  refine ⟨(h₀_l.step .loanShr).append vh_l, v_l, v'_l, ℓ_l, Ω'_l,
    ?_, hlook_l, himm_l, hloan_l, hupd_l, hval⟩
  rcases hcases with ⟨rfl, hℓ_b, rfl, hℓ_l₀, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hinShr₀, hsp⟩
  · subst hℓ_b; subst hℓ_l₀
    exact resolve_of_horigin_top_loan to_lift hnotStep hlook_vh hloan
      hfreshLoan hfreshSplits hneSplits (Or.inr rfl) (Or.inl rfl) hpl horigin
  · exact resolve_of_horigin_existing_loan to_lift hnotStep hlook_vh
      hfreshLoan hfreshSplits hlook₀_l hpl horigin
  · rcases horigin with ⟨_, _, hinShr_false, _⟩ | ⟨ℓ_l_orig, hR, hany⟩
    · rw [hinShr₀] at hinShr_false; cases hinShr_false
    · have hne_1 : ℓ_l₀ ≠ ℓ₁ := (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l hfreshLoan).symm
      have hne_sp : ∀ q ∈ splits, ℓ_l₀ ≠ q.2 :=
        fun q hq => (State.ne_of_lookup_loanShr_of_freshLoan hlook₀_l (hfreshSplits q hq)).symm
      have hℓ_eq : ℓ_l_orig = ℓ_l₀ :=
        reborrowLoanRel_eq_of_step_priv hnodupSplits hneSplits (hsp.imp And.left id) hne_1 hne_sp hR
      subst hℓ_eq
      exact hany h₀_l w_l vh_l hlook₀_l (to_lift hpl hlook_vh hnotStep)

theorem sharedBorrow_reborrowSharedLoan_inside
    {LiftRel : Val → Val → ValHole → ValHole → Prop}
    {S_l : EnvState} {Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {r₀ : HoleRoot} {h_loan h_r h₀_r : Hole} {ℓ₀ ℓ₁ ℓ_b ℓ_r : Loan}
    {v v_keep v_fresh w_r v_r v'_r : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {vh : ValHole} {hv? : Option HLLC.Val}
    (to_lift : ∀ {w_l w_r vh vh_l u_r}, Val.RPathLift w_l w_r vh vh_l →
      w_r.lookup vh = some u_r → (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) → LiftRel w_l w_r vh vh_l)
    (hS_l : S_l.WF)
    (hloan : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hnot_pos : ¬ ((h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId))
    (hlook₀_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h₀_r
      = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
    (horigin :
      (h₀_r.root = r₀ ∧
          h₀_r.insideAbs = false ∧
            h₀_r.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l : Val) (vh_l : ValHole),
                S_l.Ω.lookup h₀_r = some (Val.loanShr ℓ_l w_l) →
                  LiftRel w_l w_r vh vh_l → ResolvePlace S_l.Ω Cap.imm p ((h₀_r.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          (ℓ_l ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_l ≠ p.2) ∧
            ((ℓ_b = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (∃ p ∈ splits, ℓ_l = p.1 ∧ ℓ_b = p.2) ∨
             (ℓ_b ≠ ℓ₁ ∧ (∀ p ∈ splits, ℓ_b ≠ p.2) ∧ ℓ_l = ℓ_b))) ∧
            ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
              S_l.Ω.lookup h₀_l = some (Val.loanShr ℓ_l w_l) →
                LiftRel w_l w_r vh vh_l → ResolvePlace S_l.Ω Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ) (.borrowShr ℓ_r v_r.ty)
        (S_l.stepTo Ω'_r
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
  by_cases h_fresh : h_r.absId? = some absId
  · exact sharedBorrow_reborrowSharedLoan_fresh to_lift hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr h_fresh hlook₀_r hlook_vh horigin
  · exact sharedBorrow_reborrowSharedLoan_keep to_lift hS_l hloan hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr hnot_pos h_fresh hlook₀_r hlook_vh horigin

end LeanDev.LLBCSharp
