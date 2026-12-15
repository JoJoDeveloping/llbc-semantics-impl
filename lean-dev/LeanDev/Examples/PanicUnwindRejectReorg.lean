import LeanDev.Examples.PanicUnwindRejectBase

/-!
# Pure Symbolic Borrow-Checker Rejection Engine — `ReorgCoreI` Preservation (`PanicUnwindRejectReorg.lean`)
-/

namespace LeanDev.LLBC.PanicUnwind.RejectEngine

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp LeanDev.LLBCSharp.IrisWP LeanDev.LLBC.PanicUnwindLib
open LeanDev.UnsafeAutomation _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode


mutual

theorem val_insert_mutLoan_bipolar {allowBot : Bool} {R : RankCtx} (hwf : R.wf)
    {ℓ : SLoan} {τ : STy} {u₀ v : SVal}
    (hRℓ : R.bwd ℓ = none ∧ R.fwd ℓ = none)
    (hno_v : valUsesRankedLoan ℓ v = Bool.false)
    (hty_u₀ : u₀.ty = .int → LLBCSharp.EqUpToRegions τ u₀.ty)
    (hty_v : LLBCSharp.EqUpToRegions v.ty τ)
    (hgb_uv : ValBipolarGuard allowBot R u₀ → ValBipolarGuard allowBot R v)
    (hcar_uv : ∀ m, CarrierAt allowBot R m u₀ → CarrierAt allowBot R m v)
    (hdead_uv : ∀ m, valDeadRk allowBot R.fwd u₀ = some m → valDeadRk allowBot R.fwd v = some m) :
    ∀ (v_r v_r' : SVal) (vh : LLBCSharp.ValHole),
      valUsesRankedLoan ℓ v_r = Bool.false →
      ValBipolarGuard allowBot R v_r →
      v_r.lookup vh = some u₀ →
      v_r.update vh (.loanMut ℓ τ) = some v_r' →
      MutLoanChoice allowBot R ℓ v v_r' (fun _ R' w' => ValBipolarGuard allowBot R' w')
  | v_r, v_r', vh, hno_r, hg, hlook, hupd => by
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd
      exact .inl ⟨hRℓ, by
        dsimp only [ValBipolarGuard]; rw [hRℓ.1]
        exact ⟨fun _ hn => (nomatch hRℓ.2.symm.trans hn), fun _ => hgb_uv hg⟩⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases v_r with
      | pair a b =>
        simp only [valUsesRankedLoan, Bool.or_eq_false_iff] at hno_r
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
        · rcases hupd with ⟨a', ha', rfl⟩
          exact (val_insert_mutLoan_bipolar hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
            a a' vh' hno_r.1 hg.1 hlook ha').mapP
            (fun ha => ⟨ha, hg.2⟩)
            (fun m _ ha => ⟨ha, (valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setBwd _ _ _) b hno_r.2).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m b).1 hg.2)⟩)
            (fun m _ ha => ⟨ha, (valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setFwd _ _ _) b hno_r.2).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m b).1 hg.2)⟩)
        · rcases hupd with ⟨b', hb', rfl⟩
          exact (val_insert_mutLoan_bipolar hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
            b b' vh' hno_r.2 hg.2 hlook hb').mapP
            (fun hb => ⟨hg.1, hb⟩)
            (fun m _ hb => ⟨(valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setBwd _ _ _) a hno_r.1).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m a).1 hg.1), hb⟩)
            (fun m _ hb => ⟨(valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setFwd _ _ _) a hno_r.1).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m a).1 hg.1), hb⟩)
      | left w τ_r =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        exact (val_insert_mutLoan_bipolar hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
          w w' vh' hno_r hg hlook hw').mapP id (fun _ _ => id) (fun _ _ => id)
      | right w τ_l =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        exact (val_insert_mutLoan_bipolar hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
          w w' vh' hno_r hg hlook hw').mapP id (fun _ _ => id) (fun _ _ => id)
      | loanShr ℓ_s w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        exact (val_insert_mutLoan_bipolar hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
          w w' vh' hno_r hg hlook hw').mapP id (fun _ _ => id) (fun _ _ => id)
      | borrowMut ℓ₀ w =>
        simp only [valUsesRankedLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno_r
        have hne₀ : ℓ₀ ≠ ℓ := Ne.symm hno_r.1
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        dsimp only [ValBipolarGuard] at hg
        cases hb₀ : R.bwd ℓ₀ with
        | some m₀ =>
          rw [hb₀] at hg; obtain ⟨hf₀, hcr₀, hin₀⟩ := hg
          exact (val_insert_mutLoan_carrier hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
            w w' vh' m₀ hno_r.2 ⟨hcr₀, hin₀⟩ hlook hw').mapP
            (fun ⟨hcr', hin'⟩ => by dsimp only [ValBipolarGuard]; rw [hb₀]; exact ⟨hf₀, hcr', hin'⟩)
            (fun m _ ⟨hcr', hin'⟩ => by
              dsimp only [ValBipolarGuard]
              have hb' : ((R.shift m).setBwd ℓ (m + 1)).bwd ℓ₀ = some (insertAbove m m₀) := by
                simp [RankCtx.setBwd, hne₀, RankCtx.shift, hb₀]
              rw [hb']; exact ⟨by simp [RankCtx.setBwd, RankCtx.shift, hf₀], hcr', hin'⟩)
            (fun m _ ⟨hcr', hin'⟩ => by
              dsimp only [ValBipolarGuard]
              have hb' : ((R.shift m).setFwd ℓ (m + 1)).bwd ℓ₀ = some (insertAbove m m₀) := by
                simp [RankCtx.setFwd, RankCtx.shift, hb₀]
              rw [hb']; exact ⟨by simp [RankCtx.setFwd, hne₀, RankCtx.shift, hf₀], hcr', hin'⟩)
        | none =>
          rw [hb₀] at hg
          cases hf₀ : R.fwd ℓ₀ with
          | some n₀ =>
            rcases hg.1 n₀ hf₀ with ⟨m, hm, hmn⟩
            rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
            · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlook hw'
              subst hlook; subst hw'
              have hle : m ≤ R.bound := valDeadRk_le_bound hwf hm
              refine .inr (.inr ⟨m, hle, ?_, ?_⟩)
              · dsimp only [ValBipolarGuard]
                have hb' : ((R.shift m).setFwd ℓ (m + 1)).bwd ℓ₀ = none := by
                  simp [RankCtx.setFwd, RankCtx.shift, hb₀]
                have hf' : ((R.shift m).setFwd ℓ (m + 1)).fwd ℓ₀ = some (n₀ + 1) := by
                  have hni : insertAbove m n₀ = n₀ + 1 := by dsimp only [insertAbove]; split <;> omega
                  simp [RankCtx.setFwd, hne₀, RankCtx.shift, hf₀, hni]
                rw [hb']; refine ⟨fun _ hn' => ?_, fun hfn => by rw [hf'] at hfn; cases hfn⟩
                injection hf'.symm.trans hn' with hEq; subst hEq
                exact ⟨m + 1, by simp [valDeadRk, RankCtx.setFwd], Nat.add_lt_add_right hmn 1⟩
              · dsimp only [ValBipolarGuard]
                have hb_ℓ : ((R.shift m).setFwd ℓ (m + 1)).bwd ℓ = none := by
                  simp [RankCtx.setFwd, RankCtx.shift, hRℓ.1]
                have hf_ℓ : ((R.shift m).setFwd ℓ (m + 1)).fwd ℓ = some (m + 1) := by
                  simp [RankCtx.setFwd]
                rw [hb_ℓ]; refine ⟨fun _ hn' => ?_, fun hfn => by rw [hf_ℓ] at hfn; cases hfn⟩
                injection hf_ℓ.symm.trans hn' with hEq; subst hEq
                have hmv := hdead_uv m hm
                have hmv_sh : valDeadRk allowBot (R.shift m).fwd v = some m := by
                  cases v <;> simp [valDeadRk] at hmv ⊢
                  · exact hmv
                  · simp [RankCtx.shift, hmv, insertAbove]
                dsimp only [DeadLt]
                rw [← valDeadRk_congr_except (RankCtx.agreeExcept_setFwd _ _ _) hno_v]
                exact ⟨m, hmv_sh, Nat.lt_succ_self m⟩
            · rw [LLBCSharp.Val.lookup_prepend] at hlook
              cases w <;> simp [valDeadRk] at hm <;> cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlook
          | none =>
            exact (val_insert_mutLoan_bipolar hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
              w w' vh' hno_r.2 (hg.2 hf₀) hlook hw').mapP
              (fun hgw' => by
                dsimp only [ValBipolarGuard]; rw [hb₀]
                exact ⟨fun _ hn => (nomatch hf₀.symm.trans hn), fun _ => hgw'⟩)
              (fun m _ hgw' => by
                dsimp only [ValBipolarGuard]
                have hb' : ((R.shift m).setBwd ℓ (m + 1)).bwd ℓ₀ = none := by
                  simp [RankCtx.setBwd, hne₀, RankCtx.shift, hb₀]
                have hf' : ((R.shift m).setBwd ℓ (m + 1)).fwd ℓ₀ = none := by
                  simp [RankCtx.setBwd, RankCtx.shift, hf₀]
                rw [hb']; exact ⟨fun _ hn => (nomatch hf'.symm.trans hn), fun _ => hgw'⟩)
              (fun m _ hgw' => by
                dsimp only [ValBipolarGuard]
                have hb' : ((R.shift m).setFwd ℓ (m + 1)).bwd ℓ₀ = none := by
                  simp [RankCtx.setFwd, RankCtx.shift, hb₀]
                have hf' : ((R.shift m).setFwd ℓ (m + 1)).fwd ℓ₀ = none := by
                  simp [RankCtx.setFwd, hne₀, RankCtx.shift, hf₀]
                rw [hb']; exact ⟨fun _ hn => (nomatch hf'.symm.trans hn), fun _ => hgw'⟩)
      | _ => cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem val_insert_mutLoan_carrier {allowBot : Bool} {R : RankCtx} (hwf : R.wf)
    {ℓ : SLoan} {τ : STy} {u₀ v : SVal}
    (hRℓ : R.bwd ℓ = none ∧ R.fwd ℓ = none)
    (hno_v : valUsesRankedLoan ℓ v = Bool.false)
    (hty_u₀ : u₀.ty = .int → LLBCSharp.EqUpToRegions τ u₀.ty)
    (hty_v : LLBCSharp.EqUpToRegions v.ty τ)
    (hgb_uv : ValBipolarGuard allowBot R u₀ → ValBipolarGuard allowBot R v)
    (hcar_uv : ∀ m, CarrierAt allowBot R m u₀ → CarrierAt allowBot R m v)
    (hdead_uv : ∀ m, valDeadRk allowBot R.fwd u₀ = some m → valDeadRk allowBot R.fwd v = some m) :
    ∀ (v_r v_r' : SVal) (vh : LLBCSharp.ValHole) (m₀ : Nat),
      valUsesRankedLoan ℓ v_r = Bool.false →
      CarrierAt allowBot R m₀ v_r →
      v_r.lookup vh = some u₀ →
      v_r.update vh (.loanMut ℓ τ) = some v_r' →
      MutLoanChoice allowBot R ℓ v v_r' (fun f R' w' => CarrierAt allowBot R' (f m₀) w')
  | v_r, v_r', vh, m₀, hno_r, hcar, hlook, hupd => by
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd
      have hcv := hcar_uv m₀ hcar
      have hty_m : IsMutIntRefTy τ = Bool.true := by
        rw [← isMutIntRefTy_of_eqUpToRegions hty_v]; exact isMutIntRefTy_of_carrierAt hcv
      obtain ⟨⟨k, hk_v, hmk⟩, hin_v⟩ := hcv
      have hlt_b : m₀ < R.bound := Nat.lt_of_lt_of_le hmk (valCarrierRk_le_bound hwf hk_v)
      refine .inr (.inl ⟨m₀, hlt_b, ?_, ?_⟩)
      · dsimp only
        have him : insertAbove m₀ m₀ = m₀ := by simp [insertAbove]
        rw [him]
        exact ⟨⟨m₀ + 1, by simp [valCarrierRk, peelLoanShr, hty_m, RankCtx.setBwd], Nat.lt_succ_self m₀⟩, trivial⟩
      · dsimp only [ValBipolarGuard]
        have hb_ℓ : ((R.shift m₀).setBwd ℓ (m₀ + 1)).bwd ℓ = some (m₀ + 1) := by simp [RankCtx.setBwd]
        have hf_ℓ : ((R.shift m₀).setBwd ℓ (m₀ + 1)).fwd ℓ = none := by simp [RankCtx.setBwd, RankCtx.shift, hRℓ.2]
        have hk_sh : valCarrierRk ((R.shift m₀).setBwd ℓ (m₀ + 1)) v = some (k + 1) := by
          rw [← valCarrierRk_congr_except (RankCtx.agreeExcept_setBwd _ _ _) hno_v, valCarrierRk_shift, hk_v]
          have hki : insertAbove m₀ k = k + 1 := by dsimp only [insertAbove]; split <;> omega
          simp [hki]
        have hin_sh : ValCarrierInnerGuard allowBot ((R.shift m₀).setBwd ℓ (m₀ + 1)) v :=
          (valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setBwd _ _ _) v hno_v).2.mp
            ((valBipolar_and_inner_shift allowBot hwf m₀ v).2 hin_v)
        rw [hb_ℓ]; exact ⟨hf_ℓ, ⟨k + 1, hk_sh, Nat.add_lt_add_right hmk 1⟩, hin_sh⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases v_r with
      | loanShr ℓ_s w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        exact (val_insert_mutLoan_carrier hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
          w w' vh' m₀ hno_r hcar hlook hw').mapP id (fun _ _ => id) (fun _ _ => id)
      | borrowMut ℓ_c w =>
        simp only [valUsesRankedLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno_r
        have hne_c : ℓ_c ≠ ℓ := Ne.symm hno_r.1
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        obtain ⟨⟨k, hk, hlt⟩, hb_c, hgw⟩ := hcar
        dsimp only [valCarrierRk, peelLoanShr] at hk
        by_cases hty_w : (w.ty == .int) = Bool.true
        · simp only [hty_w, ↓reduceIte] at hk
          have hw_int : w.ty = .int := beq_iff_eq.mp hty_w
          have hu_int : u₀.ty = .int := ty_eq_int_of_lookup_int hw_int hlook
          have hw'_int : w'.ty = .int :=
            ty_eq_int_of_eqUpToRegions (hw_int ▸ eqUpToRegions_ty_of_valUpdate hw' hlook (hty_u₀ hu_int))
          exact (val_insert_mutLoan_bipolar hwf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
            w w' vh' hno_r.2 hgw hlook hw').mapP
            (fun hgw' => ⟨⟨k, by simp [valCarrierRk, peelLoanShr, hw'_int, hk], hlt⟩, hb_c, hgw'⟩)
            (fun m _ hgw' =>
              ⟨⟨insertAbove m k, by simp [valCarrierRk, peelLoanShr, hw'_int, RankCtx.setBwd, RankCtx.shift, hk],
                insertAbove_lt hlt⟩, by simp [RankCtx.setBwd, hne_c, RankCtx.shift, hb_c], hgw'⟩)
            (fun m _ hgw' =>
              ⟨⟨insertAbove m k, by simp [valCarrierRk, peelLoanShr, hw'_int, RankCtx.setFwd, hne_c, RankCtx.shift, hk],
                insertAbove_lt hlt⟩, by simp [RankCtx.setFwd, RankCtx.shift, hb_c], hgw'⟩)
        · simp [hty_w] at hk
      | pair _ _ | left _ _ | right _ _ =>
        obtain ⟨⟨k, hk, _⟩, _⟩ := hcar; simp [valCarrierRk, peelLoanShr] at hk
      | _ => cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

end

theorem ValidBipolarRank.of_insert_mutLoan_env {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {R : RankCtx} {Ω Ω_L : SState}
    {h : SHole} {u₀ v : SVal} {ℓ : SLoan} {τ : STy}
    (hV : ValidBipolarRank allowBot deadVar ex none 0 R Ω)
    (hlook : Ω.lookup h = some u₀) (hna : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.loanMut ℓ τ) = some Ω_L)
    (hRℓ : R.bwd ℓ = none ∧ R.fwd ℓ = none)
    (hno_v : valUsesRankedLoan ℓ v = Bool.false)
    (hnoEnv : ∀ id w, Ω id = some w → valUsesRankedLoan ℓ w = Bool.false)
    (hnoAbs : ∀ A ∈ Ω.abs, A.containsLoan ℓ = Bool.false)
    (hty_u₀ : u₀.ty = .int → LLBCSharp.EqUpToRegions τ u₀.ty)
    (hty_v : LLBCSharp.EqUpToRegions v.ty τ)
    (hgb_uv : ValBipolarGuard allowBot R u₀ → ValBipolarGuard allowBot R v)
    (hcar_uv : ∀ m, CarrierAt allowBot R m u₀ → CarrierAt allowBot R m v)
    (hdead_uv : ∀ m, valDeadRk allowBot R.fwd u₀ = some m → valDeadRk allowBot R.fwd v = some m) :
    ∃ R', ValidBipolarRank allowBot deadVar ex none 0 R' Ω_L ∧
      ValBipolarGuard allowBot R' (.borrowMut ℓ v) ∧
      (∀ ℓ', R.fwd ℓ' ≠ none → (R'.fwd ℓ').isSome = Bool.true) := by
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h; rw [hlook] at hroot
  cases hrt : Ω.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt] at hroot
  | some v_r =>
    rw [hrt, Option.bind_some] at hroot
    have hvh : v_r.lookup (LLBCSharp.holeToValHole h) = some u₀ := hroot.symm
    obtain ⟨v_r', hv_upd, hr_upd⟩ := (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt).mp hupd
    cases hr_eq : h.root with
    | abs aid idx =>
      have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
        intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
      rw [hin hr_eq] at hna; cases hna
    | id id₀ =>
      rw [hr_eq] at hrt hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update, Option.some.injEq] at hrt hr_upd
      subst hr_upd
      have hno_r : valUsesRankedLoan ℓ v_r = Bool.false := hnoEnv id₀ v_r hrt
      have hmk_set : ∀ (R' : RankCtx),
          ValidBipolarRank allowBot deadVar ex none 0 R' Ω →
          (∀ x, deadVar = some x → id₀ = .var x → (valDeadRk allowBot R'.fwd v_r').isSome = Bool.true) →
          ((∃ x, deadVar = some x ∧ id₀ = .var x) ∨
           ((∃ y, ex = some y ∧ id₀ = .var y) ∧ CarrierAt allowBot R' 0 v_r') ∨
           ValBipolarGuard allowBot R' v_r') →
          ValidBipolarRank allowBot deadVar ex none 0 R' (Ω.set id₀ v_r') := by
        intro R' hV' hdead_ok hslot
        refine {
          wf := hV'.wf, wfCap := (fun h => nomatch h), exDisj := hV'.exDisj,
          exMode := hV'.exMode, extMode := hV'.extMode
          deadOk := fun x hx => by
            simp only [LLBCSharp.State.set_apply]
            by_cases hid : LLBCSharp.Ident.var x == id₀
            · have heq := (beq_iff_eq.mp hid).symm; simp [hid, hdead_ok x hx heq]
            · simpa [hid] using hV'.deadOk x hx
          envOk := fun id' w' hw' => by
            simp only [LLBCSharp.State.set_apply] at hw'
            by_cases hid : id' == id₀
            · have heq := beq_iff_eq.mp hid; subst heq
              simp only [hid, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
              exact hslot
            · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hw'; exact hV'.envOk id' w' hw'
          absValOk := hV'.absValOk, absProjOk := hV'.absProjOk, staticOk := hV'.staticOk
          extLoanOk := fun _ h => nomatch h }
      by_cases hdead_id : ∃ x, deadVar = some x ∧ id₀ = .var x
      · obtain ⟨x, hx, rfl⟩ := hdead_id
        obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt] at hvd; injection hvd with hEq; subst hEq
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hdk
        rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
        · rw [h0] at hvh hv_upd
          simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hvh hv_upd
          subst hvh; subst hv_upd
          have hle : m ≤ R.bound := valDeadRk_le_bound hV.wf hm
          let R' := (R.shift m).setFwd ℓ (m + 1)
          have hV'_Ω : ValidBipolarRank allowBot deadVar ex none 0 R' Ω :=
            (hV.shift m).congr_except_loan ℓ
              (RankCtx.setFwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ.1])
                (Nat.succ_pos m) (Nat.add_le_add_right hle 1))
              (RankCtx.agreeExcept_setFwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
          refine ⟨R', hmk_set R' hV'_Ω (fun _ _ _ => by simp [R', valDeadRk, RankCtx.setFwd])
            (.inl ⟨x, hx, rfl⟩), ?_, fun ℓ' hne => ?_⟩
          · dsimp only [ValBipolarGuard]
            have hb_ℓ : R'.bwd ℓ = none := by simp [R', RankCtx.setFwd, RankCtx.shift, hRℓ.1]
            have hf_ℓ : R'.fwd ℓ = some (m + 1) := by simp [R', RankCtx.setFwd]
            rw [hb_ℓ]; refine ⟨fun _ hn' => ?_, fun hfn => by rw [hf_ℓ] at hfn; cases hfn⟩
            injection hf_ℓ.symm.trans hn' with hEq; subst hEq
            have hmv := hdead_uv m hm
            have hmv_sh : valDeadRk allowBot (R.shift m).fwd v = some m := by
              cases v <;> simp [valDeadRk] at hmv ⊢
              · exact hmv
              · simp [RankCtx.shift, hmv, insertAbove]
            dsimp only [DeadLt, R']
            rw [← valDeadRk_congr_except (RankCtx.agreeExcept_setFwd _ _ _) hno_v]
            exact ⟨m, hmv_sh, Nat.lt_succ_self m⟩
          · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
            by_cases hEq : ℓ' = ℓ <;> simp [R', RankCtx.setFwd, hEq, RankCtx.shift, hn]
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh
          cases v_r <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
      · have hnot_dead : ∀ x, deadVar = some x → id₀ = .var x → False :=
          fun x hx hid => hdead_id ⟨x, hx, hid⟩
        rcases hV.envOk id₀ v_r hrt with h1 | ⟨hy, hcar_r⟩ | hgb_r
        · exact False.elim (hdead_id h1)
        · rcases val_insert_mutLoan_carrier hV.wf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
            v_r v_r' (LLBCSharp.holeToValHole h) 0 hno_r hcar_r hvh hv_upd with
            ⟨hcar', hbv⟩ | ⟨m, hlt, hcar', hbv⟩ | ⟨m, hle, hcar', hbv⟩
          · exact ⟨R, hmk_set R hV (fun x hx hid => (hnot_dead x hx hid).elim) (.inr (.inl ⟨hy, hcar'⟩)),
              hbv, fun _ hne => Option.isSome_iff_ne_none.mpr hne⟩
          · let R' := (R.shift m).setBwd ℓ (m + 1)
            have him : insertAbove m 0 = 0 := by simp [insertAbove]
            rw [him] at hcar'
            have hV'_Ω : ValidBipolarRank allowBot deadVar ex none 0 R' Ω :=
              (hV.shift m).congr_except_loan ℓ
                (RankCtx.setBwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ.2])
                  (Nat.add_lt_add_right hlt 1))
                (RankCtx.agreeExcept_setBwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
            exact ⟨R', hmk_set R' hV'_Ω (fun x hx hid => (hnot_dead x hx hid).elim) (.inr (.inl ⟨hy, hcar'⟩)),
              hbv, fun ℓ' hne => by
                obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
                simp [R', RankCtx.setBwd, RankCtx.shift, hn]⟩
          · let R' := (R.shift m).setFwd ℓ (m + 1)
            have him : insertAbove m 0 = 0 := by simp [insertAbove]
            rw [him] at hcar'
            have hV'_Ω : ValidBipolarRank allowBot deadVar ex none 0 R' Ω :=
              (hV.shift m).congr_except_loan ℓ
                (RankCtx.setFwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ.1])
                  (Nat.succ_pos m) (Nat.add_le_add_right hle 1))
                (RankCtx.agreeExcept_setFwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
            exact ⟨R', hmk_set R' hV'_Ω (fun x hx hid => (hnot_dead x hx hid).elim) (.inr (.inl ⟨hy, hcar'⟩)),
              hbv, fun ℓ' hne => by
                obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
                by_cases hEq : ℓ' = ℓ <;> simp [R', RankCtx.setFwd, hEq, RankCtx.shift, hn]⟩
        · rcases val_insert_mutLoan_bipolar hV.wf hRℓ hno_v hty_u₀ hty_v hgb_uv hcar_uv hdead_uv
            v_r v_r' (LLBCSharp.holeToValHole h) hno_r hgb_r hvh hv_upd with
            ⟨hgb', hbv⟩ | ⟨m, hlt, hgb', hbv⟩ | ⟨m, hle, hgb', hbv⟩
          · exact ⟨R, hmk_set R hV (fun x hx hid => (hnot_dead x hx hid).elim) (.inr (.inr hgb')),
              hbv, fun _ hne => Option.isSome_iff_ne_none.mpr hne⟩
          · let R' := (R.shift m).setBwd ℓ (m + 1)
            have hV'_Ω : ValidBipolarRank allowBot deadVar ex none 0 R' Ω :=
              (hV.shift m).congr_except_loan ℓ
                (RankCtx.setBwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ.2])
                  (Nat.add_lt_add_right hlt 1))
                (RankCtx.agreeExcept_setBwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
            exact ⟨R', hmk_set R' hV'_Ω (fun x hx hid => (hnot_dead x hx hid).elim) (.inr (.inr hgb')),
              hbv, fun ℓ' hne => by
                obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
                simp [R', RankCtx.setBwd, RankCtx.shift, hn]⟩
          · let R' := (R.shift m).setFwd ℓ (m + 1)
            have hV'_Ω : ValidBipolarRank allowBot deadVar ex none 0 R' Ω :=
              (hV.shift m).congr_except_loan ℓ
                (RankCtx.setFwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ.1])
                  (Nat.succ_pos m) (Nat.add_le_add_right hle 1))
                (RankCtx.agreeExcept_setFwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
            exact ⟨R', hmk_set R' hV'_Ω (fun x hx hid => (hnot_dead x hx hid).elim) (.inr (.inr hgb')),
              hbv, fun ℓ' hne => by
                obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
                by_cases hEq : ℓ' = ℓ <;> simp [R', RankCtx.setFwd, hEq, RankCtx.shift, hn]⟩

theorem ValidBipolarRank.bwd_fwd_eq_none_of_lookup_borrowRes {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R : RankCtx} {Ω : SState} {h : SHole} {ℓ : SLoan} {τ : STy}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hlook : Ω.lookup h = some (.borrowRes ℓ τ)) :
    R.bwd ℓ = none ∧ R.fwd ℓ = none := by
  have hnc : ∀ m, ¬ CarrierAt allowBot R m (.borrowRes ℓ τ) := by
    rintro _ ⟨⟨_, hk, _⟩, _⟩; simp [valCarrierRk, peelLoanShr] at hk
  have hnd : ∀ n, ¬ DeadLt allowBot R (.borrowRes ℓ τ) n := by
    rintro _ ⟨_, hm, _⟩; simp [valDeadRk] at hm
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h; rw [hlook] at hroot
  cases hrt : Ω.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt] at hroot
  | some v_r =>
    rw [hrt, Option.bind_some] at hroot; have hvh : v_r.lookup (LLBCSharp.holeToValHole h) = some (.borrowRes ℓ τ) := hroot.symm
    cases hr_eq : h.root with
    | id id₀ =>
      rw [hr_eq] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
      rcases hV.envOk id₀ v_r hrt with ⟨x, hx, rfl⟩ | ⟨_, hcar_r⟩ | hg_r
      · obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt] at hvd; injection hvd with hEq; subst hEq
        obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdk
        rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
        · rw [h0] at hvh; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh; subst hvh; simp [valDeadRk] at hm
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases v_r <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
      · rcases carrierAt_lens v_r hcar_r hvh with ⟨_, m, _, hc, _⟩ | ⟨_, hgu, _⟩ | ⟨_, n, hd, _⟩
        · exact False.elim (hnc m hc)
        · exact hgu
        · exact False.elim (hnd n hd)
      · rcases valBipolar_lens v_r hg_r hvh with ⟨hgu, _⟩ | ⟨_, m, hc, _⟩ | ⟨_, n, hd, _⟩
        · exact hgu
        · exact False.elim (hnc m hc)
        · exact False.elim (hnd n hd)
    | abs aid _ =>
      rw [hr_eq] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
      cases hf : Ω.findAbs? aid <;> simp [hf] at hrt
      rcases hV.absValOk _ (List.mem_of_find?_eq_some hf) v_r (List.mem_of_getElem? hrt) with
        ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | hsub_r
      · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, vh', h1⟩
        · rw [h0] at hvh; cases hvh
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
          rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
          · cases hvh
          · rw [LLBCSharp.Val.lookup_prepend] at hvh; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hvh
      · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
        · rw [h0] at hvh; cases hvh
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
      · exact (valAbsSubGuard_lens v_r hsub_r hvh).1

theorem ValidBipolarRank.of_activateReserved {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan} {cap : Nat}
    {R : RankCtx} {Ω Ω₁ Ω₂ Ω₃ Ω' : SState} {h_loan h_borrow : SHole}
    {ℓ : SLoan} {τ τ_b : STy} {v : SVal}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan cap R Ω)
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂)
    (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hty : LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω v) τ) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' Ω' ∧ cap = 0 := by
  have hcap : cap = 0 := Classical.byContradiction fun hne => by
    have hpos : 0 < cap := Nat.pos_of_ne_zero hne
    have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h_borrow; rw [hbor] at hroot
    cases hrt : Ω.lookup (LLBCSharp.Hole.ofRoot h_borrow.root) with
    | none => simp [hrt] at hroot
    | some v_r =>
      rw [hrt, Option.bind_some] at hroot
      cases hr : h_borrow.root with
      | id id₀ =>
        rw [hr] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
        have hfalse := ((hV.wfCap hpos).2 id₀ v_r hrt).symm.trans (valHasBorrowRes_of_lookup hroot.symm)
        cases hfalse
      | abs aid idx =>
        have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
          intro h0 h; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at h | abs _ _ => rfl | step _ _ ih => exact ih h
        rw [hin hr] at hborNotAbs; cases hborNotAbs
  subst hcap
  have hRℓ := hV.bwd_fwd_eq_none_of_lookup_borrowRes hbor
  have hdisj : h_borrow.Disjoint h_loan := by
    rcases LLBCSharp.Hole.trichotomy_of_lookup_isAtomic hbor (LLBCSharp.Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, rfl⟩ | hd
    · exfalso
      rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [LLBCSharp.Hole.append] at hbor; rw [hbor] at hloan; cases hloan
      · have hbr := hbor
        rw [LLBCSharp.State.lookup_append hloan, LLBCSharp.Val.lookup_prepend] at hbr
        cases δ <;> try (simp [LLBCSharp.Val.lookup] at hbr)
        have hc := LLBCSharp.Val.canEndMutBor_of_lookup hvalid (by simpa [LLBCSharp.Val.lookup] using hbr)
        simp [LLBCSharp.Val.canEndMutBor] at hc
    · exact hd
  have hty_v : LLBCSharp.EqUpToRegions v.ty τ := LLBCSharp.eqUpToRegions_eraseRegions_left_iff.mp hty
  obtain ⟨Ω₁', hu₁'⟩ := state_update_exists_notAbs (.lit .unit) hborNotAbs hbor
  have hloan₁' : Ω₁'.lookup h_loan = some (.loanShr ℓ v) := by
    rw [LLBCSharp.State.lookup_of_update_disjoint hdisj hu₁', hloan]
  obtain ⟨Ω₂', hu₂'⟩ := state_update_exists_notAbs v hloanNotAbs hloan₁'
  have h1_bot : Ω₁'.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁ := by
    rwa [state_update_overwrite_notAbs _ hborNotAbs hu₁']
  have h1_bm : Ω₁'.update h_borrow (.borrowMut ℓ v) = some Ω₃ := by
    rwa [state_update_overwrite_notAbs _ hborNotAbs hu₁']
  obtain ⟨Ω₂_c, hc_a, hc_b⟩ := LLBCSharp.State.update_comm_of_disjoint hdisj h1_bot hu₂'
  rw [hclear₂] at hc_a; injection hc_a with hEq_c; subst hEq_c
  have hfresh₂' : Ω₂'.FreshLoan ℓ := fun hc => by
    obtain ⟨Ω_tmp, htmp⟩ := state_update_exists_notAbs (.lit .unit) hborNotAbs
      (LLBCSharp.State.lookup_of_update hc_b)
    have htmp_eq : Ω_tmp = Ω₂' := by
      have ho := state_update_overwrite_notAbs (.lit .unit) hborNotAbs hc_b
      rw [LLBCSharp.State.update_self_of_lookup_uniqueAbsIn (Ω := Ω₂')
        (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs) (by
          rw [LLBCSharp.State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hu₂']
          exact LLBCSharp.State.lookup_of_update hu₁')] at ho
      rw [ho] at htmp; exact Option.some.inj htmp.symm
    subst htmp_eq
    exact (containsLoan_of_update_imp htmp hc).elim hnoLoan (by simp [LLBCSharp.Val.containsLoan])
  have hv_no_ℓ : valUsesRankedLoan ℓ v = Bool.false :=
    valUsesRankedLoan_false_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc =>
      hfresh₂' (LLBCSharp.State.containsLoan_of_lookup (LLBCSharp.State.lookup_of_update hu₂') hc))
  have hnoAbs₁' : ∀ A ∈ Ω₁'.abs, A.containsLoan ℓ = Bool.false := by
    have habs_eq : Ω₂'.abs = Ω₁'.abs := LLBCSharp.State.update_abs_eq_of_not_insideAbs hloanNotAbs hu₂'
    exact fun A hA => Bool.eq_false_iff.mpr fun hc => hfresh₂' (.inr ⟨A, habs_eq.symm ▸ hA, hc⟩)
  have hnoEnv₁' : ∀ id w, Ω₁' id = some w → valUsesRankedLoan ℓ w = Bool.false := by
    intro id w hw
    have hroot_l := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω₁' h_loan; rw [hloan₁'] at hroot_l
    cases hrt_l : Ω₁'.lookup (LLBCSharp.Hole.ofRoot h_loan.root) with
    | none => simp [hrt_l] at hroot_l
    | some v_rl =>
      rw [hrt_l, Option.bind_some] at hroot_l
      obtain ⟨v_rl', hv_up, hr_up⟩ := (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt_l).mp hu₂'
      cases hrl : h_loan.root with
      | abs aid idx =>
        have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
          intro h0 h; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at h | abs _ _ => rfl | step _ _ ih => exact ih h
        rw [hin hrl] at hloanNotAbs; cases hloanNotAbs
      | id id_l =>
        rw [hrl] at hrt_l hr_up
        simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update, Option.some.injEq] at hrt_l hr_up
        subst hr_up
        by_cases hid : id == id_l
        · have heq := beq_iff_eq.mp hid; subst heq; rw [hrt_l] at hw; injection hw with h1; subst h1
          rw [← valUpdate_valUsesRankedLoan_eq hv_up hroot_l.symm rfl]
          exact valUsesRankedLoan_false_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc =>
            hfresh₂' (.inl ⟨id, v_rl', by simp, hc⟩))
        · exact valUsesRankedLoan_false_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc =>
            hfresh₂' (.inl ⟨id, w, by simp [LLBCSharp.State.set_apply, hid, hw], hc⟩))
  have hV₁' : ValidBipolarRank allowBot deadVar ex none 0 R Ω₁' :=
    hV.dropExt.of_hole_update_same_rank hbor hu₁'
      (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
      (.inr fun h => by simp [LLBCSharp.Val.ty] at h)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr] at hk)
      (fun _ => trivial) (fun _ h => nomatch h) (fun h => by rw [hborNotAbs] at h; cases h)
      (fun _ h => nomatch h) (fun h => by rw [hborNotAbs] at h; cases h)
      (fun h => by rw [hborNotAbs] at h; cases h) (fun _ => rfl) (fun _ h => nomatch h)
  obtain ⟨Ω_L, hu_L⟩ := state_update_exists_notAbs (.loanMut ℓ τ) hloanNotAbs hloan₁'
  obtain ⟨Ω'_c, hc_1, hc_2⟩ := LLBCSharp.State.update_comm_of_disjoint hdisj h1_bm hu_L
  rw [hupd₂] at hc_1; injection hc_1 with hEq'; subst hEq'
  obtain ⟨R', hV_L, hbv_R', hfwd_pres⟩ := hV₁'.of_insert_mutLoan_env hloan₁' hloanNotAbs hu_L
    hRℓ hv_no_ℓ hnoEnv₁' hnoAbs₁' (fun _ => hty_v.symm) hty_v id (fun _ => id) (fun _ h => nomatch h)
  have hbor_L : Ω_L.lookup h_borrow = some (.lit .unit) := by
    rw [LLBCSharp.State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hu_L]
    exact LLBCSharp.State.lookup_of_update hu₁'
  have hv_noRes : valHasBorrowRes v = Bool.false := valHasBorrowRes_of_canEndMutBor hvalid
  have hV'_noExt : ValidBipolarRank allowBot deadVar ex none 0 R' Ω' :=
    hV_L.of_hole_update_same_rank hbor_L hc_2
      (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
      (.inr fun h => by simp [LLBCSharp.Val.ty] at h)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr] at hk)
      (fun _ => hbv_R') (fun _ h => nomatch h) (fun h => by rw [hborNotAbs] at h; cases h)
      (fun _ h => nomatch h) (fun h => by rw [hborNotAbs] at h; cases h)
      (fun h => by rw [hborNotAbs] at h; cases h) (fun _ => hv_noRes) (fun _ h => nomatch h)
      (fun h _ => by rw [hborNotAbs] at h; cases h)
  have hpin' : ∀ ℓ_ext, extLoan = some ℓ_ext → ExtLoanPin ℓ_ext Ω' ∧ (R'.fwd ℓ_ext).isSome = Bool.true := by
    intro ℓ_ext hext; obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
    have hne : ℓ ≠ ℓ_ext := hpin.ne_of_lookup_loanShr hloan
    have hv_lk : Ω.lookup (.step h_loan .loanShr) = some v := by simp [LLBCSharp.State.lookup, hloan]
    have hv_nlm : v.containsLoanMut ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hv_lk hc)
    have hv_nls : v.containsLoanShr ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hv_lk hc)
    have hnlm₃ : ¬ Ω₃.containsLoanMut ℓ_ext := fun hc =>
      (containsLoanMut_of_update_imp hupd₁ hc).elim hpin.1 (by simp [LLBCSharp.Val.containsLoanMut, hv_nlm])
    have hnls₃ : ¬ Ω₃.containsLoanShr ℓ_ext := fun hc =>
      (containsLoanShr_of_update_imp hupd₁ hc).elim hpin.2.1 (by simp [LLBCSharp.Val.containsLoanShr, hv_nls])
    have hnlm' : ¬ Ω'.containsLoanMut ℓ_ext := fun hc =>
      (containsLoanMut_of_update_imp hupd₂ hc).elim hnlm₃ (by simp [LLBCSharp.Val.containsLoanMut, hne.symm])
    have hnls' : ¬ Ω'.containsLoanShr ℓ_ext := fun hc =>
      (containsLoanShr_of_update_imp hupd₂ hc).elim hnls₃ (by simp [LLBCSharp.Val.containsLoanShr])
    refine ⟨⟨hnlm', hnls', ?_⟩, hfwd_pres ℓ_ext (Option.isSome_iff_ne_none.mp hfs)⟩
    by_cases hvbm : v.containsBorrowMut ℓ_ext = Bool.true
    · have hbm_3 : Ω₃.lookup h_borrow = some (.borrowMut ℓ v) := LLBCSharp.State.lookup_of_update hupd₁
      have hbm_' : Ω'.lookup h_borrow = some (.borrowMut ℓ v) := by
        rw [LLBCSharp.State.lookup_of_update_disjoint ⟨hdisj.2, hdisj.1⟩ hupd₂, hbm_3]
      exact containsBorrowMut_of_lookup hbm_' (by simp [LLBCSharp.Val.containsBorrowMut, hvbm])
    · have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
        rw [LLBCSharp.State.lookup_of_update_disjoint hdisj hupd₁, hloan]
      have hpin₃ := hpin.of_update hbor hupd₁ (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
        hv_nlm hv_nls (fun h => nomatch h)
      exact (hpin₃.of_update hloan₃ hupd₂ (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
        (by simp [LLBCSharp.Val.containsLoanMut, hne.symm]) rfl
        (fun hc => by simp [LLBCSharp.Val.containsBorrowMut, hvbm] at hc)).2.2
  exact ⟨R', hV'_noExt.restoreExt hV.extMode hpin', rfl⟩

/-! #### `endAbstraction` & `endAbstractionNested` Helpers -/

theorem releaseAbsValsNested_of_releaseAbsValsI (projs : List SProj)
    {Ω Ω' : SState} {vs : List SVal}
    {pairs : List (LLBCSharp.Unnamed × SSymId × STy)}
    {shrPairs : List (LLBCSharp.Unnamed × SLoan × STy)}
    (h : LLBCSharp.ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    LLBCSharp.ReleaseAbsValsNestedI projs Ω vs Ω' pairs [] shrPairs := by
  induction h with
  | nil _ => exact .nil _
  | plain hp _ ih => exact .plain hp ih
  | sharedBorrow hf _ ih => exact .sharedBorrow hf ih
  | mutBorrow hfa hfs _ hsz hty hv' hnn ih => exact .mutBorrow hfa hfs ih hsz hty hv' hnn

def RankCtx.clearSym (σ : SSymId) (R : RankCtx) : RankCtx :=
  { R with sym := fun s => if s == σ then none else R.sym s }

def RankCtx.setSym (R : RankCtx) (σ : SSymId) (n : Nat) : RankCtx :=
  { R with sym := fun s => if s == σ then some n else R.sym s }

theorem RankCtx.clearSym_wf {R : RankCtx} (hwf : R.wf) (σ : SSymId) : (R.clearSym σ).wf := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun s n hn => ?_⟩
  dsimp only [RankCtx.clearSym] at hn
  by_cases h : s == σ
  · simp [h] at hn
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hn; exact hwf.2.2.2 s n hn

theorem RankCtx.setSym_wf {R : RankCtx} (hwf : R.wf) {σ : SSymId} {n : Nat}
    (hpos : 0 < n) (hle : n ≤ R.bound) : (R.setSym σ n).wf := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun s k hk => ?_⟩
  dsimp only [RankCtx.setSym] at hk
  by_cases h : s == σ
  · simp only [h, ↓reduceIte, Option.some.injEq] at hk; exact hk ▸ ⟨hpos, hle⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hk; exact hwf.2.2.2 s k hk

theorem ValidBipolarRank.congr_freshSym {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₁ R₂ : RankCtx} {Ω : SState} (σ : SSymId)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R₁ Ω) (hwf₂ : R₂.wf)
    (hfresh : Ω.FreshSym σ)
    (hbwd : R₁.bwd = R₂.bwd) (hfwd : R₁.fwd = R₂.fwd)
    (hsym : ∀ s, s ≠ σ → R₁.sym s = R₂.sym s) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R₂ Ω :=
  hV.congr hwf₂ (fun h => nomatch h)
    (fun id v hv => ⟨fun ℓ _ => ⟨congrFun hbwd ℓ, congrFun hfwd ℓ⟩,
      fun s hc => hsym s fun h => hfresh (.inl ⟨id, v, hv, h ▸ hc⟩)⟩)
    (fun A hA => ⟨fun ℓ _ => ⟨congrFun hbwd ℓ, congrFun hfwd ℓ⟩,
      fun s hc => hsym s fun h => hfresh (.inr ⟨A, hA, h ▸ hc⟩)⟩)

theorem insertAbove_ne_succ (m j : Nat) : insertAbove m j ≠ m + 1 := by
  dsimp only [insertAbove]; split <;> omega

theorem containsLoanMut_false_of_hasNoLoans {v : SVal} (ℓ : SLoan)
    (h : v.hasNoLoans = Bool.true) : v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [LLBCSharp.Val.hasNoLoans, LLBCSharp.Val.containsLoanMut]

theorem containsLoanShr_false_of_hasNoLoans {v : SVal} (ℓ : SLoan)
    (h : v.hasNoLoans = Bool.true) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [LLBCSharp.Val.hasNoLoans, LLBCSharp.Val.containsLoanShr]

theorem valAbsSubGuard_no_ranked_fwd_borrowMut_of_hasNoLoans
    {R : RankCtx} {As : List SAbs} {A : SAbs} {v : SVal} {ℓ : SLoan}
    (hnoBlk : ∀ fuel n, ¬ AbsBlocked (AbsAnchorLt R) As fuel n A)
    (hnl : v.hasNoLoans = Bool.true)
    (hsub : ValAbsSubGuard Bool.false R As A v)
    (hfs : (R.fwd ℓ).isSome = Bool.true) :
    v.containsBorrowMut ℓ = Bool.false := by
  induction v with
  | borrowMut ℓ' u ih =>
    simp only [LLBCSharp.Val.hasNoLoans] at hnl
    have ih_u := ih hnl hsub.2.2
    have hne : (ℓ == ℓ') = Bool.false := beq_false_of_ne fun heq => by
      subst heq
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hfs
      rcases hsub.2.1 n hn with ⟨m, hm, _⟩ | ⟨fl, hfb⟩
      · cases u <;> simp [valDeadRk] at hm; simp [LLBCSharp.Val.hasNoLoans] at hnl
      · exact hnoBlk fl n hfb
    simp [LLBCSharp.Val.containsBorrowMut, hne, ih_u]
  | loanShr _ _ => simp [LLBCSharp.Val.hasNoLoans] at hnl
  | left _ _ ih | right _ _ ih => exact ih hnl hsub
  | pair _ _ iha ihb =>
    simp only [LLBCSharp.Val.hasNoLoans, Bool.and_eq_true] at hnl
    simp [LLBCSharp.Val.containsBorrowMut, iha hnl.1 hsub.1, ihb hnl.2 hsub.2]
  | _ => rfl

def EndAbsValInv (allowBot : Bool) (R : RankCtx) (v : SVal) : Prop :=
  (∃ ℓ τ m, v = .borrowMut ℓ (.ignored τ) ∧ R.bwd ℓ = some m ∧ R.fwd ℓ = none ∧ IsMutIntRefTy τ = Bool.true) ∨
  (∀ ℓ u, v = .borrowMut ℓ u → R.bwd ℓ = none ∧ (∀ n, R.fwd ℓ = some n → DeadLt allowBot R u n))

theorem EndAbsValInv.of_clear_or_setSym {allowBot : Bool} {R₁ R₂ : RankCtx} {v : SVal}
    (hb : R₁.bwd = R₂.bwd) (hf : R₁.fwd = R₂.fwd) (h : EndAbsValInv allowBot R₁ v) :
    EndAbsValInv allowBot R₂ v := by
  rcases h with ⟨ℓ, τ, m, rfl, h1, h2, h3⟩ | h2
  · exact .inl ⟨ℓ, τ, m, rfl, hb ▸ h1, hf ▸ h2, h3⟩
  · exact .inr fun ℓ u hv => ⟨hb ▸ (h2 ℓ u hv).1, fun n hn => by
      obtain ⟨k, hk, hlt⟩ := (h2 ℓ u hv).2 n (hf.symm ▸ hn); exact ⟨k, hf ▸ hk, hlt⟩⟩

theorem EndAbsValInv.of_shift {allowBot : Bool} {R : RankCtx} (hwf : R.wf) (m : Nat) {v : SVal}
    (h : EndAbsValInv allowBot R v) : EndAbsValInv allowBot (R.shift m) v := by
  rcases h with ⟨ℓ, τ, j, rfl, h1, h2, h3⟩ | h2
  · exact .inl ⟨ℓ, τ, insertAbove m j, rfl, by simp [RankCtx.shift, h1], by simp [RankCtx.shift, h2], h3⟩
  · refine .inr fun ℓ u hv => ⟨by simp [RankCtx.shift, (h2 ℓ u hv).1], fun n' hn' => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hn'
    exact deadLt_shift m (hwf.2.2.1 ℓ n hn).1 ((h2 ℓ u hv).2 n hn)

theorem ValidBipolarRank.of_releaseAbsValsNested {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {projs : List SProj} {R : RankCtx} {Ω Ω_mid : SState} {vs : List SVal}
    {pairs : List (LLBCSharp.Unnamed × SSymId × STy)}
    {nestedPairs : List (LLBCSharp.Unnamed × SLoan × SSymId × STy)}
    {shrPairs : List (LLBCSharp.Unnamed × SLoan × STy)}
    (hrel : LLBCSharp.ReleaseAbsValsNestedI projs Ω vs Ω_mid pairs nestedPairs shrPairs)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hprojs : ∀ σ τ Rr, LLBCSharp.AbsProj.projBorrows σ τ Rr ∈ projs → R.sym σ = none)
    (hvs : ∀ v ∈ vs, EndAbsValInv allowBot R v) :
    ∃ R_mid, ValidBipolarRank allowBot deadVar ex extLoan 0 R_mid Ω_mid ∧
      (∀ σ τ Rr, LLBCSharp.AbsProj.projBorrows σ τ Rr ∈ projs → R_mid.sym σ = none) ∧
      (Ω_mid.abs.map LLBCSharp.RegionAbs.absId = Ω.abs.map LLBCSharp.RegionAbs.absId) := by
  induction hrel generalizing R with
  | nil _ => exact ⟨R, hV, hprojs, rfl⟩
  | plain _ _ ih =>
    exact ih hV hprojs (fun v hv => hvs v (.tail _ hv))
  | @sharedBorrow _ _ ℓ τ _ u _ _ _ hfresh _ ih =>
    have hV' := hV.of_set_unnamed (u := u) (w := .borrowShr ℓ τ) hfresh trivial (fun h => nomatch h)
      (fun _ _ => ⟨rfl, rfl⟩)
    exact ih hV' hprojs (fun v hv => hvs v (.tail _ hv))
  | @mutBorrow Ω_c _ ℓ v' vs_tl u σ τ _ _ _ hfreshAnon hfreshSym _ _ hty hv' hnonNested ih =>
    let R₁ := R.clearSym σ
    have hV₁ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₁ Ω_c :=
      hV.congr_freshSym σ (RankCtx.clearSym_wf hV.wf σ) hfreshSym rfl rfl
        (fun s hne => by simp [R₁, RankCtx.clearSym, hne])
    have hR₁_ℓ : R₁.bwd ℓ = none ∧ R₁.fwd ℓ = none := by
      rcases (hvs (.borrowMut ℓ v') (.head _)).of_clear_or_setSym (R₂ := R₁) rfl rfl with
        ⟨ℓ', τ', m, hEq, _, _, hty_i⟩ | hsub
      · injection hEq with _ hEq2
        have hτ : τ' = τ := by rw [← hty, hEq2]; rfl
        have hnn : (τ'.hasBorrows && τ'.nestedMutShapeOk) = Bool.false := hτ.symm ▸ hnonNested
        cases τ' <;> simp [IsMutIntRefTy] at hty_i
        rename_i t; cases t <;> simp at hty_i
        simp [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk] at hnn
      · have ⟨hb, hfd⟩ := hsub ℓ v' rfl
        refine ⟨hb, ?_⟩
        cases hf : R₁.fwd ℓ with
        | none => rfl
        | some n => exact False.elim (deadLt_false_of_isPlainOrIgnored hv' (hfd n hf))
    have hV₂ := hV₁.of_set_unnamed (u := u) (w := .borrowMut ℓ (.sym σ τ)) hfreshAnon
      (by dsimp only [ValBipolarGuard]; rw [hR₁_ℓ.1]; exact ⟨fun _ hn => (nomatch hR₁_ℓ.2.symm.trans hn), fun _ => trivial⟩)
      (fun h => nomatch h) (fun _ _ => ⟨rfl, rfl⟩)
    exact ih hV₂ (fun s t Rr hp => by
        dsimp only [R₁, RankCtx.clearSym]; by_cases hs : s == σ <;> simp [hs, hprojs s t Rr hp])
      (fun v hv => (hvs v (.tail _ hv)).of_clear_or_setSym rfl rfl)
  | @mutBorrowPending Ω_c _ ℓ u σ_new τ_in vs_tl _ _ _ hbor hshape hfreshAnon hfreshSym _ hnotInProjs _ ih =>
    let R₁ := R.clearSym σ_new
    have hV₁ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₁ Ω_c :=
      hV.congr_freshSym σ_new (RankCtx.clearSym_wf hV.wf σ_new) hfreshSym rfl rfl
        (fun s hne => by simp [R₁, RankCtx.clearSym, hne])
    have hσ_n : R₁.sym σ_new = none := by simp [R₁, RankCtx.clearSym]
    have hprojs₁ : ∀ s t Rr, LLBCSharp.AbsProj.projBorrows s t Rr ∈ projs → R₁.sym s = none :=
      fun s t Rr hp => by dsimp only [R₁, RankCtx.clearSym]; by_cases hs : s == σ_new <;> simp [hs, hprojs s t Rr hp]
    have hne_projs : ∀ s t Rr, LLBCSharp.AbsProj.projBorrows s t Rr ∈ projs → s ≠ σ_new := by
      intro s t Rr hp hEq; subst hEq
      have hmem : (projs.any fun p => p.symId == s) = Bool.true :=
        List.any_eq_true.mpr ⟨_, hp, by simp [LLBCSharp.AbsProj.symId]⟩
      rw [hnotInProjs] at hmem; cases hmem
    rcases (hvs (.borrowMut ℓ (.ignored τ_in)) (.head _)).of_clear_or_setSym (R₂ := R₁) rfl rfl with
      ⟨ℓ', τ', m, hEq, hb_ℓ, hf_ℓ, hty_i⟩ | hsub
    · injection hEq with h1 h2; subst h1; injection h2 with h2'; subst h2'
      have hm_lt : m < R₁.bound := hV₁.wf.2.1 ℓ m hb_ℓ
      let R₂ := R₁.shift m
      let R₃ := R₂.setSym σ_new (m + 1)
      have hwf₃ : R₃.wf := RankCtx.setSym_wf (RankCtx.shift_wf hV₁.wf m)
        (Nat.succ_pos m) (Nat.le_trans hm_lt (Nat.le_succ _))
      have hV₃ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₃ Ω_c :=
        (hV₁.shift m).congr_freshSym σ_new hwf₃ hfreshSym rfl rfl
          (fun s hne => by simp [R₃, RankCtx.setSym, hne]; rfl)
      have hb₃_ℓ : R₃.bwd ℓ = some m := by simp [R₃, RankCtx.setSym, R₂, RankCtx.shift, hb_ℓ, insertAbove_self]
      have hf₃_ℓ : R₃.fwd ℓ = none := by simp [R₃, RankCtx.setSym, R₂, RankCtx.shift, hf_ℓ]
      have hs₃_σ : R₃.sym σ_new = some (m + 1) := by simp [R₃, RankCtx.setSym]
      have hV₃_set := hV₃.of_set_unnamed (u := u) (w := .borrowMut ℓ (.symB σ_new τ_in)) hfreshAnon
        (by
          dsimp only [ValBipolarGuard]; rw [hb₃_ℓ]
          exact ⟨hf₃_ℓ, ⟨m + 1, by simp [valCarrierRk, peelLoanShr, hty_i, hs₃_σ], Nat.lt_succ_self m⟩, trivial⟩)
        (fun h => nomatch h) (fun _ _ => ⟨rfl, rfl⟩)
      -- Now map `resolvePendingLoanProjs ℓ σ_new`!
      -- Notice every active query rank `k` in `Ω_c.set (.unnamed u) ...` for `AbsBlocked` is in `image (insertAbove m)`, so `k ≠ m + 1`!
      let f_res : SAbs → SAbs := fun B => { B with projs := B.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) }
      have hanc_res : ∀ {k : Nat} (B : SAbs), k ≠ m + 1 → AbsAnchorLt R₃ k B → AbsAnchorLt R₃ k (f_res B) := by
        intro k B hne_k ⟨j, hj, hjk⟩
        rcases hj with ⟨ℓ_m, hc, hr⟩ | ⟨s_p, t_p, Rr_p, hp, hr⟩ | ⟨ℓ_p, t_p, Rr_p, hp, hr⟩
        · exact ⟨j, .inl ⟨ℓ_m, hc, hr⟩, hjk⟩
        · exact ⟨j, .inr (.inl ⟨s_p, t_p, Rr_p, List.mem_map.mpr ⟨_, hp, rfl⟩, hr⟩), hjk⟩
        · by_cases hEq_p : ℓ_p == ℓ
          · have heq := beq_iff_eq.mp hEq_p; subst heq
            rw [hb₃_ℓ] at hr; injection hr with hjm; subst hjm
            have hlt' : m + 1 < k := by omega
            exact ⟨m + 1, .inr (.inl ⟨σ_new, t_p, Rr_p, List.mem_map.mpr ⟨_, hp, by simp [LLBCSharp.AbsProj.resolvePendingLoan]⟩, hs₃_σ⟩), hlt'⟩
          · exact ⟨j, .inr (.inr ⟨ℓ_p, t_p, Rr_p, List.mem_map.mpr ⟨_, hp, by simp [LLBCSharp.AbsProj.resolvePendingLoan, hEq_p]⟩, hr⟩), hjk⟩
      have hblk_res : ∀ {B fuel k}, k ≠ m + 1 → B ∈ Ω_c.abs →
          AbsBlocked (AbsAnchorLt R₃) Ω_c.abs fuel k B →
          AbsBlocked (AbsAnchorLt R₃) (Ω_c.abs.map f_res) fuel k (f_res B) := fun hne_k hB hb =>
        hb.congr_map (fun C _ ha => hanc_res C hne_k ha) (fun _ _ _ _ hw => hw) hB
      have hfwd_ne : ∀ {ℓ_f k}, R₃.fwd ℓ_f = some k → k ≠ m + 1 := by
        intro ℓ_f k hk; obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hk; exact insertAbove_ne_succ m j
      have hbwd_ne : ∀ {ℓ_b k}, R₃.bwd ℓ_b = some k → k ≠ m + 1 := by
        intro ℓ_b k hk; obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hk; exact insertAbove_ne_succ m j
      have hV₄ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₃
          ((Ω_c.set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new) := by
        refine {
          wf := hV₃_set.wf, wfCap := (fun h => nomatch h), deadOk := hV₃_set.deadOk,
          exDisj := hV₃_set.exDisj, exMode := hV₃_set.exMode, extMode := hV₃_set.extMode, envOk := hV₃_set.envOk
          absValOk := fun A' hA' v hv => by
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
            rcases hV₃_set.absValOk B hB v hv with h1 | h2 | hsub_v
            · exact .inl h1
            · exact .inr (.inl h2)
            · exact .inr (.inr (hsub_v.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                (fun ℓ_f _ k hk => ⟨k, hk, id, fun ⟨fl, hf⟩ => ⟨fl, hblk_res (hfwd_ne hk) hB hf⟩⟩) v))
          absProjOk := fun A' hA' p' hp' => by
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
            have hp0 := hV₃_set.absProjOk B hB p hp
            cases p with
            | projBorrows s_b _ _ =>
              dsimp only [LLBCSharp.AbsProj.resolvePendingLoan]; intro k hk
              have hs_ne : s_b ≠ σ_new := fun h => by
                subst h; exact hfreshSym (.inr ⟨B, hB, Bool.or_eq_true _ _ |>.mpr
                  (.inr (List.any_eq_true.mpr ⟨_, hp, beq_self_eq_true _⟩))⟩)
              have hk₂ : R₂.sym s_b = some k := by simpa [R₃, RankCtx.setSym, hs_ne] using hk
              obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hk₂
              obtain ⟨fl, hf⟩ := hp0 (insertAbove m j) hk
              exact ⟨fl, hblk_res (insertAbove_ne_succ m j) hB hf⟩
            | pendingProjBorrows ℓ_b _ _ =>
              dsimp only [LLBCSharp.AbsProj.resolvePendingLoan]
              exact ⟨hp0.1, fun k hk => let ⟨h1, h2, fl, hf⟩ := hp0.2 k hk
                ⟨h1, h2, fl, hblk_res (hbwd_ne hk) hB hf⟩⟩
            | pendingProjLoans ℓ_l _ _ =>
              dsimp only [LLBCSharp.AbsProj.resolvePendingLoan]; split <;> trivial
            | projLoans _ _ _ => trivial
          staticOk := fun A' hA' hs => by
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
            obtain ⟨hml, hnn, hpr⟩ := hV₃_set.staticOk B hB hs
            exact ⟨hml, hnn, by simp [hpr]⟩
          extLoanOk := fun ℓ_ext hext => by
            obtain ⟨hpin, hfs⟩ := hV₃_set.extLoanOk ℓ_ext hext
            exact ⟨⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
                obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; exact ⟨B, hB, hm⟩),
              fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
                obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; exact ⟨B, hB, hm⟩),
              hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨f_res B, List.mem_map_of_mem hB, hm⟩⟩, hfs⟩ }
      obtain ⟨R_mid, hV_mid, hpr_mid, hids_mid⟩ := ih hV₄
        (fun s t Rr hp => by
          have hne := hne_projs s t Rr hp
          simp [R₃, RankCtx.setSym, hne, R₂, RankCtx.shift, hprojs₁ s t Rr hp])
        (fun v hv => (((hvs v (.tail _ hv)).of_clear_or_setSym (R₂ := R₁) rfl rfl).of_shift hV₁.wf m).of_clear_or_setSym rfl rfl)
      refine ⟨R_mid, hV_mid, hpr_mid, ?_⟩
      rw [hids_mid]; simp [LLBCSharp.State.resolvePendingLoanProjs, List.map_map, Function.comp_def]
    · have ⟨hb_ℓ, hfd_ℓ⟩ := hsub ℓ (.ignored τ_in) rfl
      have hf_ℓ : R₁.fwd ℓ = none := by
        cases hf : R₁.fwd ℓ with
        | none => rfl
        | some n => exact False.elim (deadLt_false_of_isPlainOrIgnored rfl (hfd_ℓ n hf))
      have hV₂ := hV₁.of_set_unnamed (u := u) (w := .borrowMut ℓ (.symB σ_new τ_in)) hfreshAnon
        (by
          dsimp only [ValBipolarGuard]; rw [hb_ℓ]
          exact ⟨fun _ hn => (nomatch hf_ℓ.symm.trans hn), fun _ => hσ_n⟩)
        (fun h => nomatch h) (fun _ _ => ⟨rfl, rfl⟩)
      have hV₃ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₁
          ((Ω_c.set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new) :=
        hV₂.of_mapAbs_same_rank (fun B => { B with projs := B.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) })
          (fun _ _ => ⟨rfl, rfl, rfl⟩)
          (fun B _ n => or_congr Iff.rfl ⟨fun h => by
              rcases h with ⟨s, t, Rr, hp, hr⟩ | ⟨ℓ', t, Rr, hp, hr⟩
              · obtain ⟨p0, hp0, hEq⟩ := List.mem_map.mp hp
                cases p0 <;> simp [LLBCSharp.AbsProj.resolvePendingLoan] at hEq
                · rcases hEq with ⟨rfl, rfl, rfl⟩; exact .inl ⟨_, _, _, hp0, hr⟩
                · split at hEq <;> simp at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; rw [hσ_n] at hr; cases hr
              · obtain ⟨p0, hp0, hEq⟩ := List.mem_map.mp hp
                cases p0 <;> simp [LLBCSharp.AbsProj.resolvePendingLoan] at hEq
                split at hEq <;> simp at hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; exact .inr ⟨_, _, _, hp0, hr⟩,
            fun h => by
              rcases h with ⟨s, t, Rr, hp0, hr⟩ | ⟨ℓ', t, Rr, hp0, hr⟩
              · exact .inl ⟨s, t, Rr, List.mem_map.mpr ⟨_, hp0, rfl⟩, hr⟩
              · have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne fun he => by rw [he, hb_ℓ] at hr; cases hr
                exact .inr ⟨ℓ', t, Rr, List.mem_map.mpr ⟨_, hp0, by simp [LLBCSharp.AbsProj.resolvePendingLoan, hne]⟩, hr⟩⟩)
          (fun B hB v hv => hV₂.absValOk B hB v hv)
          (fun B hB p' hp' => by
            obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp'
            cases p0 <;> dsimp only [LLBCSharp.AbsProj.resolvePendingLoan]
            · trivial
            · exact hV₂.absProjOk B hB _ hp0
            · split <;> trivial
            · exact hV₂.absProjOk B hB _ hp0)
          (fun B hB hs => let ⟨hml, hnn, hpr⟩ := hV₂.staticOk B hB hs; ⟨hml, hnn, by simp [hpr]⟩)
          (fun ℓ_ext hext => by
            obtain ⟨hpin, _⟩ := hV₂.extLoanOk ℓ_ext hext
            exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
                obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; exact ⟨B, hB, hm⟩),
              fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
                obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; exact ⟨B, hB, hm⟩),
              hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, hm⟩⟩)
      obtain ⟨R_mid, hV_mid, hpr_mid, hids_mid⟩ := ih hV₃ hprojs₁
        (fun v hv => (hvs v (.tail _ hv)).of_clear_or_setSym rfl rfl)
      refine ⟨R_mid, hV_mid, hpr_mid, ?_⟩
      rw [hids_mid]; simp [LLBCSharp.State.resolvePendingLoanProjs, List.map_map, Function.comp_def]

theorem ValidBipolarRank.of_releaseAbsProjs {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω_p : SState} {projs : List SProj} {links : List LLBCSharp.ProjReleaseLink}
    (hrel : LLBCSharp.ReleaseAbsProjsI Ω projs Ω_p links)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hprojs : ∀ σ τ Rr, LLBCSharp.AbsProj.projBorrows σ τ Rr ∈ projs → R.sym σ = none) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω_p ∧
      Ω_p.abs.map LLBCSharp.RegionAbs.absId = Ω.abs.map LLBCSharp.RegionAbs.absId := by
  have hstep : ∀ {Ω₀ : SState} {ancId : LLBCSharp.AbsId} {A_anc : SAbs}
      {σ : SSymId} {τ' : STy} {R' : List LLBCSharp.RegionVar} {pre suf : List SProj},
      ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω₀ →
      Ω₀.findAbs? ancId = some A_anc → Ω₀.UniqueAbsAt ancId →
      A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf → R.sym σ = none →
      ValidBipolarRank allowBot deadVar ex extLoan 0 R (Ω₀.updateAbsProjs ancId (pre ++ suf)) ∧
        (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs.map LLBCSharp.RegionAbs.absId =
          Ω₀.abs.map LLBCSharp.RegionAbs.absId := by
    intro Ω₀ ancId A_anc σ τ' R' pre suf hV₀ hanc huniq hpr hσ
    refine ⟨hV₀.of_mapAbs_same_rank (fun B => if B.absId == ancId then { B with projs := pre ++ suf } else B)
      (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
      (fun B hB n => by
        by_cases hBid : B.absId == ancId
        · have hBeq := eq_of_findAbs?_unique hanc huniq hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte]
          exact or_congr Iff.rfl (or_congr
            ⟨fun ⟨s, t, Rr, hp, hr⟩ => ⟨s, t, Rr, by
                rw [hpr]; rcases List.mem_append.mp hp with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_right _ h2, hr⟩,
             fun ⟨s, t, Rr, hp, hr⟩ => ⟨s, t, Rr, by
                rw [hpr] at hp; rcases List.mem_append.mp hp with h12 | h2
                · rcases List.mem_append.mp h12 with h1 | hmid
                  · exact List.mem_append_left _ h1
                  · simp only [List.mem_singleton, LLBCSharp.AbsProj.projLoans.injEq] at hmid
                    rw [hmid.1, hσ] at hr; cases hr
                · exact List.mem_append_right _ h2, hr⟩⟩
            ⟨fun ⟨ℓ', t, Rr, hp, hr⟩ => ⟨ℓ', t, Rr, by
                rw [hpr]; rcases List.mem_append.mp hp with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_right _ h2, hr⟩,
             fun ⟨ℓ', t, Rr, hp, hr⟩ => ⟨ℓ', t, Rr, by
                rw [hpr] at hp; rcases List.mem_append.mp hp with h12 | h2
                · rcases List.mem_append.mp h12 with h1 | hmid
                  · exact List.mem_append_left _ h1
                  · simp at hmid
                · exact List.mem_append_right _ h2, hr⟩⟩)
        · simp [hBid])
      (fun B hB v hv => by by_cases hBid : B.absId == ancId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hv <;> exact hV₀.absValOk B hB v hv)
      (fun B hB p hp => by
        by_cases hBid : B.absId == ancId
        · have hBeq := eq_of_findAbs?_unique hanc huniq hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte] at hp
          refine hV₀.absProjOk B hB p (by
            rw [hpr]; rcases List.mem_append.mp hp with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact List.mem_append_right _ h2)
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hV₀.absProjOk B hB p hp)
      (fun B hB hs => by
        by_cases hBid : B.absId == ancId
        · have hBeq := eq_of_findAbs?_unique hanc huniq hB (beq_iff_eq.mp hBid); subst hBeq
          have ⟨_, _, hpr_nil⟩ := hV₀.staticOk B hB hs
          rw [hpr_nil] at hpr; simp at hpr
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV₀.staticOk B hB hs)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₀.extLoanOk ℓ_ext hext
        exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'; refine ⟨B, hB, ?_⟩
            by_cases hBid : B.absId == ancId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;> subst hEq <;> exact hm),
          fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'; refine ⟨B, hB, ?_⟩
            by_cases hBid : B.absId == ancId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;> subst hEq <;> exact hm),
          hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by split <;> exact hm⟩⟩),
      by simp [LLBCSharp.State.updateAbsProjs, List.map_map, Function.comp_def]; intro B _; split <;> rfl⟩
  induction hrel with
  | nil _ => exact ⟨hV, rfl⟩
  | projBorrows hanc huniq hpr _ _ _ _ _ _ _ ih =>
    have ⟨hV₁, hids₁⟩ := hstep hV hanc huniq hpr (hprojs _ _ _ (.head _))
    have ⟨hV₂, hids₂⟩ := ih hV₁ (fun s t Rr hp => hprojs s t Rr (.tail _ hp))
    exact ⟨hV₂, hids₂.trans hids₁⟩
  | projBorrowsEmpty hanc huniq hpr _ _ _ _ _ _ _ ih =>
    have ⟨hV₁, hids₁⟩ := hstep hV hanc huniq hpr (hprojs _ _ _ (.head _))
    have ⟨hV₂, hids₂⟩ := ih hV₁ (fun s t Rr hp => hprojs s t Rr (.tail _ hp))
    exact ⟨hV₂, hids₂.trans hids₁⟩

theorem ValidBipolarRank.of_removeWaitsOnAll_absent {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω : SState} {aid : LLBCSharp.AbsId}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (habs : ∀ B ∈ Ω.abs, B.absId ≠ aid) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R (Ω.removeWaitsOnAll aid) := by
  have hblk : ∀ {B fuel n}, B ∈ Ω.abs →
      AbsBlocked (AbsAnchorLt R) Ω.abs fuel n B →
      AbsBlocked (AbsAnchorLt R) (Ω.removeWaitsOnAll aid).abs fuel n (B.removeWaitsOn aid) :=
    fun hB hb => hb.congr_map (f := fun C => C.removeWaitsOn aid) (fun _ _ h => h)
      (fun _ Y _ hY hw => by simpa [LLBCSharp.RegionAbs.removeWaitsOn, habs Y hY] using hw) hB
  refine {
    wf := hV.wf, wfCap := (fun h => nomatch h), deadOk := hV.deadOk, exDisj := hV.exDisj,
    exMode := hV.exMode, extMode := hV.extMode, envOk := hV.envOk
    absValOk := fun A' hA' v hv => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      rcases hV.absValOk B hB v hv with h1 | h2 | hsub
      · exact .inl h1
      · exact .inr (.inl h2)
      · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
          (fun _ _ n hn => ⟨n, hn, id, fun ⟨fl, hf⟩ => ⟨fl, hblk hB hf⟩⟩) v))
    absProjOk := fun A' hA' p hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      have hp0 := hV.absProjOk B hB p hp
      cases p with
      | projBorrows _ _ _ => exact fun n hn => let ⟨fl, hf⟩ := hp0 n hn; ⟨fl, hblk hB hf⟩
      | pendingProjBorrows _ _ _ =>
        exact ⟨hp0.1, fun m hm => let ⟨h1, h2, fl, hf⟩ := hp0.2 m hm; ⟨h1, h2, fl, hblk hB hf⟩⟩
      | _ => trivial
    staticOk := fun A' hA' hs => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; exact hV.staticOk B hB hs
    extLoanOk := fun ℓ_ext hext => by
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      exact ⟨⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; exact ⟨B, hB, hm⟩),
        fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'; exact ⟨B, hB, hm⟩),
        hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, hm⟩⟩, hfs⟩ }

theorem ValidBipolarRank.of_endAbstractionNested_core {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω_mid Ω_p : SState} {A : SAbs}
    {pairs : List (LLBCSharp.Unnamed × SSymId × STy)}
    {nestedPairs : List (LLBCSharp.Unnamed × SLoan × SSymId × STy)}
    {shrPairs : List (LLBCSharp.Unnamed × SLoan × STy)}
    {links : List LLBCSharp.ProjReleaseLink}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hnoLoans : A.hasNoActiveLoans = Bool.true) (hwaits : A.waitsOn = [])
    (hrel : LLBCSharp.ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs)
    (hrelProjs : LLBCSharp.ReleaseAbsProjsI Ω_mid A.projs Ω_p links) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' Ω_p ∧
      ValidBipolarRank allowBot deadVar ex extLoan 0 R' (Ω_p.removeWaitsOnAll A.absId) := by
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  simp only [LLBCSharp.RegionAbs.hasNoActiveLoans, LLBCSharp.RegionAbs.hasNoLoans,
    Bool.and_eq_true, List.all_eq_true] at hnoLoans
  have hnoIn : ∀ n, ¬ absInRk R A n := by
    rintro n (⟨ℓ, hc, _⟩ | ⟨σ, τ, Rr, hp, _⟩ | ⟨ℓ, τ, Rr, hp, _⟩)
    · obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp hc
      rw [containsLoanMut_false_of_hasNoLoans ℓ (hnoLoans.1 v hv)] at hvc; cases hvc
    · have ha := hnoLoans.2 _ hp; simp [LLBCSharp.AbsProj.isActiveProj] at ha
    · have ha := hnoLoans.2 _ hp; simp [LLBCSharp.AbsProj.isActiveProj] at ha
  have hnoBlk : ∀ fuel n, ¬ AbsBlocked (AbsAnchorLt R) Ω.abs fuel n A :=
    fun _ n hb => let ⟨m, hm, _⟩ := AbsBlocked.of_waitsOn_nil hwaits hb; hnoIn m hm
  have hnoExt : ∀ ℓ_ext, extLoan = some ℓ_ext → A.containsBorrowMut ℓ_ext = Bool.false := by
    intro ℓ_ext hext
    have hab : allowBot = Bool.false := hV.extMode (by simp [hext])
    subst hab
    obtain ⟨_, hfs⟩ := hV.extLoanOk ℓ_ext hext
    refine Bool.eq_false_iff.mpr fun hc => ?_
    obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp hc
    rcases hV.absValOk A hA_mem v hv with ⟨ℓ, τ, _, rfl, _, hf, _⟩ | ⟨_, _, _, rfl, _⟩ | hsub
    · simp only [LLBCSharp.Val.containsBorrowMut, LLBCSharp.Val.containsBorrowMut, Bool.or_false, beq_iff_eq] at hvc
      rw [hvc, hf] at hfs; cases hfs
    · simp [LLBCSharp.Val.containsBorrowMut] at hvc
    · rw [valAbsSubGuard_no_ranked_fwd_borrowMut_of_hasNoLoans hnoBlk (hnoLoans.1 v hv) hsub hfs] at hvc; cases hvc
  have hV_rem := hV.of_removeAbs_inactive hA huniq hwaits hnoIn hnoExt
  have hprojs_none : ∀ σ τ Rr, LLBCSharp.AbsProj.projBorrows σ τ Rr ∈ A.projs → R.sym σ = none := by
    intro σ τ Rr hp
    cases hs : R.sym σ with
    | none => rfl
    | some n => obtain ⟨fl, hfb⟩ := hV.absProjOk A hA_mem _ hp n hs; exact False.elim (hnoBlk fl n hfb)
  have hvs_inv : ∀ v ∈ A.vals, EndAbsValInv allowBot R v := by
    intro v hv
    rcases hV.absValOk A hA_mem v hv with h1 | ⟨ℓ, τ, _, rfl, _⟩ | hsub
    · exact .inl h1
    · have hnl := hnoLoans.1 _ hv; simp [LLBCSharp.Val.hasNoLoans] at hnl
    · refine .inr fun ℓ u hEq => ?_
      subst hEq
      exact ⟨hsub.1, fun n hn => (hsub.2.1 n hn).elim id fun ⟨fl, hfb⟩ => False.elim (hnoBlk fl n hfb)⟩
  obtain ⟨R_mid, hV_mid, hpr_mid, hids_mid⟩ := hV_rem.of_releaseAbsValsNested hrel hprojs_none hvs_inv
  obtain ⟨hV_p, hids_p⟩ := hV_mid.of_releaseAbsProjs hrelProjs hpr_mid
  have habs_ne : ∀ B ∈ Ω_p.abs, B.absId ≠ A.absId := by
    intro B hB hEq
    have hmem_id : A.absId ∈ Ω_p.abs.map LLBCSharp.RegionAbs.absId := hEq ▸ List.mem_map_of_mem hB
    rw [hids_p, hids_mid] at hmem_id
    obtain ⟨C, hC, hCid⟩ := List.mem_map.mp hmem_id
    simp [LLBCSharp.State.removeAbs] at hC; exact hC.2 hCid
  exact ⟨R_mid, hV_p, hV_p.of_removeWaitsOnAll_absent habs_ne⟩

/-! #### Remaining `ReorgCoreI` Helpers & `ValidBipolarRank.of_reorg` -/

theorem ValidBipolarRank.of_env_clear_to_bot {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω₁ : SState} {h : SHole} {v : SVal} {τ : STy}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hlook : Ω.lookup h = some v)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hnoDead : valDeadRk allowBot R.fwd v = none)
    (hupd : Ω.update h (.bot τ) = some Ω₁) :
    (∃ y, ex = some y ∧ h = .id (.var y) ∧ Ω₁ (.var y) = some (.bot τ) ∧ Ω₁.abs = Ω.abs) ∨
    ((¬ ∃ y, ex = some y ∧ h = .id (.var y)) ∧
      ValBipolarGuard allowBot R v ∧
      ValidBipolarRank allowBot deadVar ex none 0 R Ω₁) := by
  have habs₁ : Ω₁.abs = Ω.abs := LLBCSharp.State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  by_cases hex_eq : ∃ y, ex = some y ∧ h = .id (.var y)
  · obtain ⟨y, hy, rfl⟩ := hex_eq
    have hget₁ : Ω₁ (.var y) = some (.bot τ) := LLBCSharp.State.lookup_of_update hupd
    exact .inl ⟨y, hy, rfl, hget₁, habs₁⟩
  · have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h; rw [hlook] at hroot
    cases hrt : Ω.lookup (LLBCSharp.Hole.ofRoot h.root) with
    | none => simp [hrt] at hroot
    | some v_rb =>
      rw [hrt, Option.bind_some] at hroot
      have hvh : v_rb.lookup (LLBCSharp.holeToValHole h) = some v := hroot.symm
      obtain ⟨v_rb', hv_upd, hr_upd⟩ :=
        (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt).mp hupd
      cases hrb : h.root with
      | abs aid idx =>
        have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
          intro h0 he; induction h0 with
          | id _ => simp [LLBCSharp.Hole.root] at he
          | abs _ _ => rfl
          | step _ _ ih => exact ih he
        rw [hin hrb] at hnotInAbs; cases hnotInAbs
      | id id₀ =>
        rw [hrb] at hrt hr_upd
        simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update, Option.some.injEq] at hrt hr_upd
        subst hr_upd
        have hnot_dead : ∀ x, deadVar = some x → id₀ = .var x → False := by
          intro x hx rfl
          obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt] at hvd; injection hvd with hEq; subst hEq
          obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdk
          rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
          · rw [h0] at hvh; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh; subst hvh; rw [hnoDead] at hm; cases hm
          · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases v_rb <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
        rcases hV.envOk id₀ v_rb hrt with ⟨x, hx, hid⟩ | ⟨⟨y, hy, rfl⟩, hcar_rb⟩ | hgb_rb
        · exact False.elim (hnot_dead x hx hid)
        · rcases carrierAt_lens v_rb hcar_rb hvh with ⟨hh, _⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
          · have hh' := hh (by rw [holeToValHole_insideBorrowedValue]; exact hnotInBor)
            have hb_eq : h = .id (.var y) := by simpa [hrb, LLBCSharp.Hole.ofRoot] using hole_eq_of_valHole_here hh'
            exact False.elim (hex_eq ⟨y, hy, hb_eq⟩)
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
        · rcases valBipolar_lens v_rb hgb_rb hvh with ⟨hgu, hup⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
          · have hgb_rb' := hup (.bot τ) v_rb' hv_upd (.inl (by rw [holeToValHole_insideBorrowedValue]; exact hnotInBor)) trivial
            refine .inr ⟨hex_eq, hgu, {
              wf := hV.wf, wfCap := (fun h => nomatch h), exDisj := hV.exDisj,
              exMode := hV.exMode, extMode := (fun h => nomatch h)
              deadOk := fun x hx => by
                have hne : (LLBCSharp.Ident.var x == id₀) = Bool.false := beq_false_of_ne fun he => hnot_dead x hx he.symm
                simpa [LLBCSharp.State.set_apply, hne] using hV.deadOk x hx
              envOk := fun id' w' hw' => by
                simp only [LLBCSharp.State.set_apply] at hw'
                by_cases hid : id' == id₀
                · simp only [hid, ↓reduceIte, Option.some.injEq] at hw'; subst hw'; exact .inr (.inr hgb_rb')
                · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hw'; exact hV.envOk id' w' hw'
              absValOk := hV.absValOk, absProjOk := hV.absProjOk, staticOk := hV.staticOk
              extLoanOk := fun _ h => nomatch h }⟩
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib

theorem ValidBipolarRank.deadVar_of_same_abs {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω₁ : SState} {y : LLBCSharp.Var} {τ : STy}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hy : Ω₁ (.var y) = some (.bot τ)) (habs : Ω₁.abs = Ω.abs) :
    DeadVar y Ω₁ :=
  deadVar_of_bot hy
    (fun A hA ℓ' τ' Rr hp => (hV.absProjOk A (habs ▸ hA) (.pendingProjBorrows ℓ' τ' Rr) hp).1)
    (fun A hA hs => ⟨(hV.staticOk A (habs ▸ hA) hs).2.1, (hV.staticOk A (habs ▸ hA) hs).2.2⟩)

theorem ValidBipolarRank.of_expandSymPair {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω Ω₁ : SState} {h : SHole} {σ σ₀ σ₁ : SSymId} {τ₀ τ₁ : STy}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω)
    (hlook : Ω.lookup h = some (.symB σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd : Ω.update h (.pair (LLBCSharp.Val.mkSym σ₀ τ₀) (LLBCSharp.Val.mkSym σ₁ τ₁)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁) := by
  obtain ⟨R, hV, _, hfreshS⟩ := hV₀.trim
  have hσ_none : R.sym σ = none := hV.sym_eq_none_of_lookup_nonMutInt hlook rfl
  have hσ₀_none : R.sym σ₀ = none := hfreshS σ₀ hfresh₀
  have hσ₁_none : R.sym σ₁ = none := hfreshS σ₁ hfresh₁
  have hmk_nl : ∀ s t ℓ, (LLBCSharp.Val.mkSym s t).containsLoanMut ℓ = Bool.false ∧
      (LLBCSharp.Val.mkSym s t).containsLoanShr ℓ = Bool.false ∧
      valHasBorrowRes (LLBCSharp.Val.mkSym s t) = Bool.false := by
    intro s t ℓ; by_cases hb : t.hasBorrows <;>
      simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.containsLoanMut, LLBCSharp.Val.containsLoanShr, valHasBorrowRes]
  have hV_mid := hV.of_hole_update_same_rank hlook hupd huniq
    (.inr fun h => nomatch h)
    (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, IsMutIntRefTy] at hk)
    (fun _ => ⟨valBipolarGuard_mkSym hσ₀_none, valBipolarGuard_mkSym hσ₁_none⟩)
    (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
    (fun _ _ _ _ => ⟨valAbsSubGuard_mkSym hσ₀_none, valAbsSubGuard_mkSym hσ₁_none⟩)
    (fun _ h => nomatch h) (fun _ _ _ h => by rcases h with h | h <;> cases h)
    (fun _ ℓ _ => by simp [LLBCSharp.Val.containsLoanMut, (hmk_nl σ₀ τ₀ ℓ).1, (hmk_nl σ₁ τ₁ ℓ).1])
    (fun _ => by simp [valHasBorrowRes, (hmk_nl σ₀ τ₀ 0).2.2, (hmk_nl σ₁ τ₁ 0).2.2])
    (fun ℓ_ext _ => ⟨by simp [LLBCSharp.Val.containsLoanMut, (hmk_nl σ₀ τ₀ ℓ_ext).1, (hmk_nl σ₁ τ₁ ℓ_ext).1],
      by simp [LLBCSharp.Val.containsLoanShr, (hmk_nl σ₀ τ₀ ℓ_ext).2.1, (hmk_nl σ₁ τ₁ ℓ_ext).2.1],
      fun h => nomatch h⟩)
    (fun _ _ => by simp [valNoNestedLoanMut])
  refine ⟨R, hV_mid.of_flatMapProjs_unranked σ (LLBCSharp.AbsProj.expandSymPair σ σ₀ σ₁ τ₀ τ₁) hσ_none
    (fun p hp => ?_) (fun τ Rr q hq => ?_)⟩
  · cases p with
    | projLoans s t Rr =>
      have hne : (s == σ) = Bool.false := beq_false_of_ne (fun he => hp t Rr (he ▸ rfl))
      cases t <;> simp [LLBCSharp.AbsProj.expandSymPair, hne]
    | _ => rfl
  · cases τ with
    | pair a b =>
      simp only [LLBCSharp.AbsProj.expandSymPair, beq_self_eq_true, ↓reduceIte, List.mem_append] at hq
      rcases hq with hq | hq
      · split at hq <;> simp at hq; subst hq; exact ⟨σ₀, a, Rr, rfl, hσ₀_none⟩
      · split at hq <;> simp at hq; subst hq; exact ⟨σ₁, b, Rr, rfl, hσ₁_none⟩
    | _ =>
      simp only [LLBCSharp.AbsProj.expandSymPair, List.mem_singleton] at hq
      subst hq; exact ⟨σ, _, Rr, rfl, hσ_none⟩

theorem ValidBipolarRank.of_expandSymRef {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω Ω₁ : SState} {h : SHole} {ownerId : LLBCSharp.AbsId} {A_owner : SAbs}
    {ℓ : SLoan} {σ σ₀ : SSymId} {r : LLBCSharp.RegionVar} {τ₀ : STy}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω)
    (hlook : Ω.lookup h = some (.symB σ (.ref r τ₀)))
    (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowShr ℓ τ₀) = some Ω₁) (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner) (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hhasOwn : (A_owner.projs.any fun p => p.isProjLoans && (p.symId == σ) && (r ∈ p.regions)) = Bool.true) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀) := by
  obtain ⟨R, hV, hfreshL, hfreshS⟩ := hV₀.trim
  have hσ_none : R.sym σ = none := hV.sym_eq_none_of_lookup_nonMutInt hlook rfl
  have hσ₀_none : R.sym σ₀ = none := hfreshS σ₀ hfreshSym₀
  have hmk_nl : ∀ l, (LLBCSharp.Val.mkSym σ₀ τ₀).containsLoanMut l = Bool.false ∧
      (LLBCSharp.Val.mkSym σ₀ τ₀).containsLoanShr l = Bool.false ∧
      (LLBCSharp.Val.mkSym σ₀ τ₀).containsBorrowMut l = Bool.false := by
    intro l; by_cases hb : τ₀.hasBorrows <;>
      simp [LLBCSharp.Val.mkSym, hb, LLBCSharp.Val.containsLoanMut, LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.containsBorrowMut]
  have hℓ_ne_ext : ∀ ℓ_ext, extLoan = some ℓ_ext → ℓ ≠ ℓ_ext := fun ℓ_ext hext heq => by
    subst heq; have ⟨_, hfs⟩ := hV.extLoanOk ℓ hext; rw [(hfreshL ℓ hfreshLoan).2] at hfs; cases hfs
  have hV₁ := hV.of_hole_update_same_rank hlook hupd huniq
    (.inr fun h => nomatch h)
    (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, IsMutIntRefTy] at hk)
    (fun _ => trivial) (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
    (fun _ _ _ _ => trivial) (fun _ h => nomatch h)
    (fun _ _ _ h => by rcases h with h | h <;> cases h)
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ => ⟨rfl, rfl, fun h => nomatch h⟩)
    (fun _ _ => rfl)
  have hV₂ := hV₁.of_flatMapProjs_unranked σ (LLBCSharp.AbsProj.expandSymRef σ σ₀ r τ₀) hσ_none
    (fun p hp => by
      cases p with
      | projLoans s t Rr =>
        have hne : (s == σ) = Bool.false := beq_false_of_ne (fun he => hp t Rr (he ▸ rfl))
        cases t <;> simp [LLBCSharp.AbsProj.expandSymRef, hne]
      | _ => rfl)
    (fun τ Rr q hq => by
      cases τ with
      | ref _ t =>
        simp only [LLBCSharp.AbsProj.expandSymRef, beq_self_eq_true, ↓reduceIte] at hq
        split at hq <;> simp at hq; subst hq; exact ⟨σ₀, t, _, rfl, hσ₀_none⟩
      | _ =>
        simp only [LLBCSharp.AbsProj.expandSymRef, List.mem_singleton] at hq
        subst hq; exact ⟨σ, _, Rr, rfl, hσ_none⟩)
  -- Now append `[.loanShr ℓ (.mkSym σ₀ τ₀)]` to `ownerId`!
  have howner_notStatic : A_owner.isStatic = Bool.false := by
    cases hs : A_owner.isStatic; · rfl
    have ⟨_, _, hpr⟩ := hV₁.staticOk A_owner (List.mem_of_find?_eq_some howner) hs
    rw [hpr] at hhasOwn; simp at hhasOwn
  let f_own : SAbs → SAbs := fun B =>
    if B.absId == ownerId then { B with vals := B.vals ++ [.loanShr ℓ (LLBCSharp.Val.mkSym σ₀ τ₀)] } else B
  have hexp_eq : Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀ =
      { Ω₁ with abs := (Ω₁.abs.map (LLBCSharp.RegionAbs.expandSymRef σ σ₀ r τ₀)).map f_own } := by
    simp [LLBCSharp.State.expandSymRefProjs, List.map_map, Function.comp_def, LLBCSharp.RegionAbs.expandSymRef, f_own]
    intro _ _; rfl
  rw [hexp_eq]
  refine ⟨R, hV₂.of_mapAbs_same_rank f_own
    (fun _ _ => by dsimp only [f_own]; split <;> exact ⟨rfl, rfl, rfl⟩)
    (fun B _ n => by
      dsimp only [f_own]
      by_cases hBid : B.absId == ownerId
      · simp only [hBid, ↓reduceIte]
        exact or_congr ⟨fun ⟨l, hc, hr⟩ => ⟨l, by
            simpa [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, (hmk_nl l).1] using hc, hr⟩,
          fun ⟨l, hc, hr⟩ => ⟨l, by
            simp only [LLBCSharp.RegionAbs.containsLoanMut] at hc ⊢; simp [hc], hr⟩⟩ Iff.rfl
      · simp [hBid])
    (fun B hB v hv => by
      dsimp only [f_own] at hv
      by_cases hBid : B.absId == ownerId
      · simp only [hBid, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv0 | rfl
        · exact hV₂.absValOk B hB v hv0
        · exact .inr (.inr (valAbsSubGuard_mkSym hσ₀_none))
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV₂.absValOk B hB v hv)
    (fun B hB p hp => by
      dsimp only [f_own] at hp
      by_cases hBid : B.absId == ownerId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hp <;> exact hV₂.absProjOk B hB p hp)
    (fun B hB hs => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId == ownerId
      · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB₀ (beq_iff_eq.mp hBid); subst hBeq
        change B₀.isStatic = Bool.true at hs; rw [howner_notStatic] at hs; cases hs
      · dsimp only [f_own, LLBCSharp.RegionAbs.expandSymRef]
        simp only [hBid, Bool.false_eq_true, ↓reduceIte]
        exact hV₂.staticOk _ (List.mem_map_of_mem hB₀) hs)
    (fun ℓ_ext hext => by
      obtain ⟨hpin, _⟩ := hV₂.extLoanOk ℓ_ext hext
      exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'; refine ⟨B, hB, ?_⟩
          dsimp only [f_own] at hEq
          by_cases hBid : B.absId == ownerId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;> subst hEq
          · simpa [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, (hmk_nl ℓ_ext).1] using hm
          · exact hm),
        fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'; refine ⟨B, hB, ?_⟩
          dsimp only [f_own] at hEq
          by_cases hBid : B.absId == ownerId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;> subst hEq
          · have hne' : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne (Ne.symm (hℓ_ne_ext ℓ_ext hext))
            simpa [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr, hne', (hmk_nl ℓ_ext).2.1] using hm
          · exact hm),
        hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by
          dsimp only [f_own]
          by_cases hBid : B.absId == ownerId
          · simp only [LLBCSharp.RegionAbs.containsBorrowMut] at hm
            simp [hBid, LLBCSharp.RegionAbs.containsBorrowMut, hm]
          · simp [hBid, hm]⟩⟩)⟩

theorem ValidBipolarRank.of_expandSymRefMutNested {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω Ω₁ : SState} {h : SHole} {ownerId : LLBCSharp.AbsId} {A_owner : SAbs}
    {ℓ : SLoan} {σ σ₀ : SSymId} {r : LLBCSharp.RegionVar} {τ₀ : STy}
    {Rr : List LLBCSharp.RegionVar} {pre suf : List SProj}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hbor : τ₀.hasBorrows = Bool.true)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁) (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner) (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) Rr] ++ suf)
    (hnotAbs : h.insideAbs = Bool.false) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) := by
  obtain ⟨R, hV, hfreshL, hfreshS⟩ := hV₀.trim
  have hnonMutInt : IsMutIntRefTy (.refMut r τ₀) = Bool.false := by
    cases τ₀ <;> simp [IsMutIntRefTy] at *; cases hbor
  have hσ_none : R.sym σ = none := hV.sym_eq_none_of_lookup_nonMutInt hlook hnonMutInt
  have hσ₀_none : R.sym σ₀ = none := hfreshS σ₀ hfreshSym₀
  have hℓ_none : R.bwd ℓ = none ∧ R.fwd ℓ = none := hfreshL ℓ hfreshLoan
  have hℓ_ne_ext : ∀ ℓ_ext, extLoan = some ℓ_ext → ℓ ≠ ℓ_ext := fun ℓ_ext hext heq => by
    subst heq; have ⟨_, hfs⟩ := hV.extLoanOk ℓ hext; rw [hℓ_none.2] at hfs; cases hfs
  have hV₁ := hV.of_hole_update_same_rank hlook hupd huniq
    (.inr fun h => nomatch h)
    (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, hnonMutInt] at hk)
    (fun _ => by dsimp only [ValBipolarGuard]; rw [hℓ_none.1]; exact ⟨fun _ hn => (nomatch hℓ_none.2.symm.trans hn), fun _ => hσ₀_none⟩)
    (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
    (fun h1 => by rw [hnotAbs] at h1; cases h1) (fun _ h => nomatch h)
    (fun h1 => by rw [hnotAbs] at h1; cases h1)
    (fun h1 => by rw [hnotAbs] at h1; cases h1) (fun _ => rfl)
    (fun _ _ => ⟨rfl, rfl, fun h => nomatch h⟩)
    (fun h1 => by rw [hnotAbs] at h1; cases h1)
  have hV₂ := hV₁.of_flatMapProjs_unranked σ (LLBCSharp.AbsProj.expandSymRefMutNested σ σ₀ r) hσ_none
    (fun p hp => by
      cases p with
      | projLoans s t Rr' =>
        have hne : (s == σ) = Bool.false := beq_false_of_ne (fun he => hp t Rr' (he ▸ rfl))
        cases t <;> simp [LLBCSharp.AbsProj.expandSymRefMutNested, hne]
      | _ => rfl)
    (fun τ Rr' q hq => by
      cases τ with
      | refMut _ t =>
        simp only [LLBCSharp.AbsProj.expandSymRefMutNested, beq_self_eq_true, ↓reduceIte] at hq
        split at hq <;> simp at hq
        exact ⟨σ₀, t, Rr', hq.2, hσ₀_none⟩
      | _ =>
        simp only [LLBCSharp.AbsProj.expandSymRefMutNested, List.mem_singleton] at hq
        subst hq; exact ⟨σ, _, Rr', rfl, hσ_none⟩)
  have howner_notStatic : A_owner.isStatic = Bool.false := by
    cases hs : A_owner.isStatic; · rfl
    have ⟨_, _, hpr⟩ := hV₁.staticOk A_owner (List.mem_of_find?_eq_some howner) hs
    rw [hpr] at hprojs; simp at hprojs
  let f_own : SAbs → SAbs := fun B =>
    if B.absId == ownerId then { B with vals := B.vals ++ [.loanMut ℓ τ₀] } else B
  have hexp_eq : Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀ =
      { Ω₁ with abs := (Ω₁.abs.map (LLBCSharp.RegionAbs.expandSymRefMutNested σ σ₀ r)).map f_own } := by
    simp only [LLBCSharp.State.expandSymRefMutNestedProjs, List.map_map, Function.comp_def,
      LLBCSharp.RegionAbs.expandSymRefMutNested, f_own]
    refine congrArg (LLBCSharp.State.mk Ω₁.env) (List.map_congr_left fun B _ => ?_)
    by_cases hBid : B.absId == ownerId <;> simp [hBid]
  rw [hexp_eq]
  refine ⟨R, hV₂.of_mapAbs_same_rank f_own
    (fun _ _ => by dsimp only [f_own]; split <;> exact ⟨rfl, rfl, rfl⟩)
    (fun B _ n => by
      dsimp only [f_own]
      by_cases hBid : B.absId == ownerId
      · simp only [hBid, ↓reduceIte]
        exact or_congr ⟨fun ⟨l, hc, hr⟩ => ⟨l, by
            have hne : (l == ℓ) = Bool.false := beq_false_of_ne fun he => by rw [he, hℓ_none.2] at hr; cases hr
            simpa [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, hne] using hc, hr⟩,
          fun ⟨l, hc, hr⟩ => ⟨l, by simp only [LLBCSharp.RegionAbs.containsLoanMut] at hc ⊢; simp [hc], hr⟩⟩ Iff.rfl
      · simp [hBid])
    (fun B hB v hv => by
      dsimp only [f_own] at hv
      by_cases hBid : B.absId == ownerId
      · simp only [hBid, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv0 | rfl
        · exact hV₂.absValOk B hB v hv0
        · exact .inr (.inr hℓ_none.1)
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV₂.absValOk B hB v hv)
    (fun B hB p hp => by
      dsimp only [f_own] at hp
      by_cases hBid : B.absId == ownerId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hp <;> exact hV₂.absProjOk B hB p hp)
    (fun B hB hs => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId == ownerId
      · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB₀ (beq_iff_eq.mp hBid); subst hBeq
        change B₀.isStatic = Bool.true at hs; rw [howner_notStatic] at hs; cases hs
      · dsimp only [f_own, LLBCSharp.RegionAbs.expandSymRefMutNested]
        simp only [hBid, Bool.false_eq_true, ↓reduceIte]
        exact hV₂.staticOk _ (List.mem_map_of_mem hB₀) hs)
    (fun ℓ_ext hext => by
      obtain ⟨hpin, _⟩ := hV₂.extLoanOk ℓ_ext hext
      have hne' : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne (Ne.symm (hℓ_ne_ext ℓ_ext hext))
      exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'; refine ⟨B, hB, ?_⟩
          dsimp only [f_own] at hEq
          by_cases hBid : B.absId == ownerId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;> subst hEq
          · simpa [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, hne'] using hm
          · exact hm),
        fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'; refine ⟨B, hB, ?_⟩
          dsimp only [f_own] at hEq
          by_cases hBid : B.absId == ownerId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;> subst hEq
          · simpa [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr] using hm
          · exact hm),
        hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by
          dsimp only [f_own]
          by_cases hBid : B.absId == ownerId
          · simp only [LLBCSharp.RegionAbs.containsBorrowMut] at hm
            simp [hBid, LLBCSharp.RegionAbs.containsBorrowMut, hm]
          · simp [hBid, hm]⟩⟩)⟩

theorem ValidBipolarRank.of_expandSymRefMut {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω Ω₁ : SState} {h : SHole} {ownerId : LLBCSharp.AbsId} {A_owner : SAbs}
    {ℓ : SLoan} {σ σ₀ : SSymId} {r : LLBCSharp.RegionVar} {τ₀ : STy}
    {Rr : List LLBCSharp.RegionVar} {pre suf : List SProj}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hfreshLoan : Ω.FreshLoan ℓ) (_hfreshSym₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.sym σ₀ τ₀)) = some Ω₁) (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner) (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) Rr] ++ suf)
    (hnotAbs : h.insideAbs = Bool.false) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R'
      (Ω₁.updateAbs ownerId (A_owner.vals ++ [.loanMut ℓ τ₀]) (pre ++ suf)) := by
  obtain ⟨R, hV, hfreshL, hfreshS⟩ := hV₀.trim
  have hℓ_none : R.bwd ℓ = none ∧ R.fwd ℓ = none := hfreshL ℓ hfreshLoan
  have hℓ_ne_ext : ∀ ℓ_ext, extLoan = some ℓ_ext → ℓ ≠ ℓ_ext := fun ℓ_ext hext heq => by
    subst heq; have ⟨_, hfs⟩ := hV.extLoanOk ℓ hext; rw [hℓ_none.2] at hfs; cases hfs
  have habs₁ : Ω₁.abs = Ω.abs := LLBCSharp.State.update_abs_eq_of_not_insideAbs hnotAbs hupd
  have howner_notStatic : A_owner.isStatic = Bool.false := by
    cases hs : A_owner.isStatic; · rfl
    have ⟨_, _, hpr⟩ := hV.staticOk A_owner (habs₁ ▸ List.mem_of_find?_eq_some howner) hs
    rw [hpr] at hprojs; simp at hprojs
  cases hs_σ : R.sym σ with
  | none =>
    have hV₁ := hV.of_hole_update_same_rank hlook hupd huniq
      (.inr fun h => nomatch h)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, hs_σ] at hk)
      (fun _ => by dsimp only [ValBipolarGuard]; rw [hℓ_none.1]; exact ⟨fun _ hn => (nomatch hℓ_none.2.symm.trans hn), fun _ => trivial⟩)
      (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun h1 => by rw [hnotAbs] at h1; cases h1) (fun _ h => nomatch h)
      (fun h1 => by rw [hnotAbs] at h1; cases h1)
      (fun h1 => by rw [hnotAbs] at h1; cases h1) (fun _ => rfl)
      (fun _ _ => ⟨rfl, rfl, fun h => nomatch h⟩)
      (fun h1 => by rw [hnotAbs] at h1; cases h1)
    refine ⟨R, hV₁.of_mapAbs_same_rank
      (fun B => if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ τ₀], projs := pre ++ suf } else B)
      (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
      (fun B hB k => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte]
          exact or_congr
            ⟨fun ⟨l, hc, hr⟩ => ⟨l, by
                have hne : (l == ℓ) = Bool.false := beq_false_of_ne fun he => by rw [he, hℓ_none.2] at hr; cases hr
                simpa [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, hne] using hc, hr⟩,
             fun ⟨l, hc, hr⟩ => ⟨l, by
                simp only [LLBCSharp.RegionAbs.containsLoanMut] at hc ⊢
                simp [hc], hr⟩⟩
            (or_congr
              ⟨fun ⟨s, t, R', hp, hr⟩ => ⟨s, t, R', by
                  rw [hprojs]; rcases List.mem_append.mp hp with h1 | h2
                  · exact List.mem_append_left _ (List.mem_append_left _ h1)
                  · exact List.mem_append_right _ h2, hr⟩,
               fun ⟨s, t, R', hp, hr⟩ => ⟨s, t, R', by
                  rw [hprojs] at hp; rcases List.mem_append.mp hp with h12 | h2
                  · rcases List.mem_append.mp h12 with h1 | hmid
                    · exact List.mem_append_left _ h1
                    · simp only [List.mem_singleton, LLBCSharp.AbsProj.projLoans.injEq] at hmid
                      rw [hmid.1, hs_σ] at hr; cases hr
                  · exact List.mem_append_right _ h2, hr⟩⟩
              ⟨fun ⟨l, t, R', hp, hr⟩ => ⟨l, t, R', by
                  rw [hprojs]; rcases List.mem_append.mp hp with h1 | h2
                  · exact List.mem_append_left _ (List.mem_append_left _ h1)
                  · exact List.mem_append_right _ h2, hr⟩,
               fun ⟨l, t, R', hp, hr⟩ => ⟨l, t, R', by
                  rw [hprojs] at hp; rcases List.mem_append.mp hp with h12 | h2
                  · rcases List.mem_append.mp h12 with h1 | hmid
                    · exact List.mem_append_left _ h1
                    · simp at hmid
                  · exact List.mem_append_right _ h2, hr⟩⟩)
        · simp [hBid])
      (fun B hB v hv => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
          rcases hv with hv0 | rfl
          · exact hV₁.absValOk B hB v hv0
          · exact .inr (.inr hℓ_none.1)
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV₁.absValOk B hB v hv)
      (fun B hB p hp => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte] at hp
          refine hV₁.absProjOk B hB p (by
            rw [hprojs]; rcases List.mem_append.mp hp with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact List.mem_append_right _ h2)
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hV₁.absProjOk B hB p hp)
      (fun B hB hs => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          rw [howner_notStatic] at hs; cases hs
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV₁.staticOk B hB hs)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₁.extLoanOk ℓ_ext hext
        have hne' : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne (Ne.symm (hℓ_ne_ext ℓ_ext hext))
        exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
            by_cases hBid : B.absId == ownerId
            · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte] at hEq; subst hEq
              exact ⟨B, hB, by simpa [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, hne'] using hm⟩
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
          fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
            by_cases hBid : B.absId == ownerId
            · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte] at hEq; subst hEq
              exact ⟨B, hB, by simpa [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr] using hm⟩
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
          hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by
            by_cases hBid : B.absId == ownerId
            · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [LLBCSharp.RegionAbs.containsBorrowMut] at hm
              simp [hBid, LLBCSharp.RegionAbs.containsBorrowMut, hm]
            · simp [hBid, hm]⟩⟩)⟩
  | some n =>
    have hτ₀_int : τ₀ = .int := by
      cases hmi : IsMutIntRefTy (.refMut r τ₀)
      · rw [hV.sym_eq_none_of_lookup_nonMutInt hlook hmi] at hs_σ; cases hs_σ
      · cases τ₀ <;> simp [IsMutIntRefTy] at hmi; rfl
    subst hτ₀_int
    have ⟨hn_pos, hn_le⟩ := hV.wf.2.2.2 σ n hs_σ
    let R' := R.setFwd ℓ n
    have hwf' : R'.wf := RankCtx.setFwd_wf hV.wf hℓ_none.1 hn_pos hn_le
    have hV' : ValidBipolarRank allowBot deadVar ex extLoan 0 R' Ω :=
      hV.congr_except_loan ℓ hwf'
        ⟨fun l hne => ⟨rfl, by simp [R', RankCtx.setFwd, hne]⟩, fun _ => rfl⟩
        (fun id w hw => Bool.eq_false_iff.mpr fun hc =>
          hfreshLoan (.inl ⟨id, w, hw, containsLoan_of_valUsesRankedLoan hc⟩))
        (fun B hB => Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩))
        (fun ℓ_ext hext => (hℓ_ne_ext ℓ_ext hext).symm)
    have hb'_ℓ : R'.bwd ℓ = none := hℓ_none.1
    have hf'_ℓ : R'.fwd ℓ = some n := by simp [R', RankCtx.setFwd]
    have hs'_σ : R'.sym σ = some n := hs_σ
    have hV₁' := hV'.of_hole_update_same_rank hlook hupd huniq
      (.inr fun h => nomatch h)
      (fun _ m ⟨⟨k, hk, hlt⟩, _⟩ => by
        simp only [valCarrierRk, peelLoanShr, IsMutIntRefTy, ↓reduceIte, hs'_σ, Option.some.injEq] at hk
        subst hk
        exact ⟨⟨n, by simp [valCarrierRk, peelLoanShr, LLBCSharp.Val.ty, hf'_ℓ], hlt⟩, ⟨hb'_ℓ, trivial⟩⟩)
      (fun hg => by simp [ValBipolarGuard, hs'_σ] at hg)
      (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun h1 => by rw [hnotAbs] at h1; cases h1) (fun _ h => nomatch h)
      (fun h1 => by rw [hnotAbs] at h1; cases h1)
      (fun h1 => by rw [hnotAbs] at h1; cases h1) (fun _ => rfl)
      (fun ℓ_ext hext => ⟨by simp [LLBCSharp.Val.containsLoanMut], by simp [LLBCSharp.Val.containsLoanShr],
        fun h => nomatch h⟩)
      (fun h1 => by rw [hnotAbs] at h1; cases h1)
    refine ⟨R', hV₁'.of_mapAbs_same_rank
      (fun B => if B.absId == ownerId then { B with vals := A_owner.vals ++ [.loanMut ℓ .int], projs := pre ++ suf } else B)
      (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
      (fun B hB k => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte]
          constructor
          · rintro (⟨l, hc, hr⟩ | ⟨s, t, R', hp, hr⟩ | ⟨l, t, R', hp, hr⟩)
            · simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_append, List.any_cons, List.any_nil,
                Bool.or_false, Bool.or_eq_true] at hc
              rcases hc with hc0 | hc_ℓ
              · exact .inl ⟨l, hc0, hr⟩
              · simp only [LLBCSharp.Val.containsLoanMut, beq_iff_eq] at hc_ℓ; subst hc_ℓ
                rw [hf'_ℓ] at hr; injection hr with hnk; subst hnk
                exact .inr (.inl ⟨σ, .refMut r .int, Rr, by rw [hprojs]; simp, hs'_σ⟩)
            · exact .inr (.inl ⟨s, t, R', by
                rw [hprojs]; rcases List.mem_append.mp hp with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_right _ h2, hr⟩)
            · exact .inr (.inr ⟨l, t, R', by
                rw [hprojs]; rcases List.mem_append.mp hp with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_right _ h2, hr⟩)
          · rintro (⟨l, hc, hr⟩ | ⟨s, t, R', hp, hr⟩ | ⟨l, t, R', hp, hr⟩)
            · exact .inl ⟨l, by simp only [LLBCSharp.RegionAbs.containsLoanMut] at hc ⊢; simp [hc], hr⟩
            · rw [hprojs] at hp; rcases List.mem_append.mp hp with h12 | h2
              · rcases List.mem_append.mp h12 with h1 | hmid
                · exact .inr (.inl ⟨s, t, R', List.mem_append_left _ h1, hr⟩)
                · simp only [List.mem_singleton, LLBCSharp.AbsProj.projLoans.injEq] at hmid
                  rcases hmid with ⟨rfl, _, _⟩
                  rw [hs'_σ] at hr; injection hr with hnk; subst hnk
                  exact .inl ⟨ℓ, by simp [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut], hf'_ℓ⟩
              · exact .inr (.inl ⟨s, t, R', List.mem_append_right _ h2, hr⟩)
            · rw [hprojs] at hp; rcases List.mem_append.mp hp with h12 | h2
              · rcases List.mem_append.mp h12 with h1 | hmid
                · exact .inr (.inr ⟨l, t, R', List.mem_append_left _ h1, hr⟩)
                · simp at hmid
              · exact .inr (.inr ⟨l, t, R', List.mem_append_right _ h2, hr⟩)
        · simp [hBid])
      (fun B hB v hv => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
          rcases hv with hv0 | rfl
          · exact hV₁'.absValOk B hB v hv0
          · exact .inr (.inr hb'_ℓ)
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV₁'.absValOk B hB v hv)
      (fun B hB p hp => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte] at hp
          refine hV₁'.absProjOk B hB p (by
            rw [hprojs]; rcases List.mem_append.mp hp with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact List.mem_append_right _ h2)
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hV₁'.absProjOk B hB p hp)
      (fun B hB hs => by
        by_cases hBid : B.absId == ownerId
        · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
          rw [howner_notStatic] at hs; cases hs
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV₁'.staticOk B hB hs)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₁'.extLoanOk ℓ_ext hext
        have hne' : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne (Ne.symm (hℓ_ne_ext ℓ_ext hext))
        exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
            by_cases hBid : B.absId == ownerId
            · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte] at hEq; subst hEq
              exact ⟨B, hB, by simpa [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, hne'] using hm⟩
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
          fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
            by_cases hBid : B.absId == ownerId
            · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte] at hEq; subst hEq
              exact ⟨B, hB, by simpa [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr] using hm⟩
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
          hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by
            by_cases hBid : B.absId == ownerId
            · have hBeq := eq_of_findAbs?_unique howner huniqOwner hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [LLBCSharp.RegionAbs.containsBorrowMut] at hm
              simp [hBid, LLBCSharp.RegionAbs.containsBorrowMut, hm]
            · simp [hBid, hm]⟩⟩)⟩

theorem ValidBipolarRank.of_dropStaticLoanMut {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω : SState} {A : SAbs} {ℓ : SLoan} {τ : STy} {pre suf : List SVal}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hA : Ω.findAbs? A.absId = some A) (hstatic : A.isStatic = Bool.true)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf) (huniq : Ω.UniqueAbsAt A.absId) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R (Ω.updateAbsVals A.absId (pre ++ suf)) := by
  have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hℓ_none : R.bwd ℓ = none ∧ R.fwd ℓ = none :=
    (hV.staticOk A hA_mem hstatic).1 ℓ (List.any_eq_true.mpr ⟨.loanMut ℓ τ, by rw [hvals]; simp, by simp [LLBCSharp.Val.containsLoanMut]⟩)
  have hmem_sub : ∀ {w}, w ∈ pre ++ suf → w ∈ A.vals := fun hw => by
    rw [hvals]; rcases List.mem_append.mp hw with h1 | h2
    · exact List.mem_append_left _ (List.mem_append_left _ h1)
    · exact List.mem_append_right _ h2
  refine hV.of_mapAbs_same_rank
    (fun B => if B.absId == A.absId then { B with vals := pre ++ suf } else B)
    (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
    (fun B hB k => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte]
        exact or_congr ⟨fun ⟨l, hc, hr⟩ => ⟨l, by
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hmem_sub hw, hwc⟩, hr⟩,
          fun ⟨l, hc, hr⟩ => ⟨l, by
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
            rw [hvals] at hw; rcases List.mem_append.mp hw with h12 | h2
            · rcases List.mem_append.mp h12 with h1 | hmid
              · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ h1, hwc⟩
              · simp only [List.mem_singleton] at hmid; subst hmid
                simp only [LLBCSharp.Val.containsLoanMut, beq_iff_eq] at hwc; rw [hwc, hℓ_none.2] at hr; cases hr
            · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ h2, hwc⟩, hr⟩⟩ Iff.rfl
      · simp [hBid])
    (fun B hB v hv => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte] at hv; exact hV.absValOk B hB v (hmem_sub hv)
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV.absValOk B hB v hv)
    (fun B hB p hp => by by_cases hBid : B.absId == A.absId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hp <;> exact hV.absProjOk B hB p hp)
    (fun B hB hs => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte]
        obtain ⟨hml0, hnn0, hpr0⟩ := hV.staticOk B hB hs
        exact ⟨fun l hc => hml0 l (let ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; List.any_eq_true.mpr ⟨w, hmem_sub hw, hwc⟩),
          fun w hw => hnn0 w (hmem_sub hw), hpr0⟩
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV.staticOk B hB hs)
    (fun ℓ_ext hext => by
      obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
      exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
          by_cases hBid : B.absId == A.absId
          · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
            simp only [hBid, ↓reduceIte] at hEq; subst hEq
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hm
            exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hmem_sub hw, hwc⟩⟩
          · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
        fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
          by_cases hBid : B.absId == A.absId
          · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
            simp only [hBid, ↓reduceIte] at hEq; subst hEq
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hm
            exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hmem_sub hw, hwc⟩⟩
          · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
        hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by
          by_cases hBid : B.absId == A.absId
          · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
            simp only [hBid, ↓reduceIte]
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hm
            rw [hvals] at hw; rcases List.mem_append.mp hw with h12 | h2
            · rcases List.mem_append.mp h12 with h1 | hmid
              · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ h1, hwc⟩
              · simp only [List.mem_singleton] at hmid; subst hmid; simp [LLBCSharp.Val.containsBorrowMut] at hwc
            · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ h2, hwc⟩
          · simp [hBid, hm]⟩⟩)

theorem containsBorrowMut_false_of_isPlainVal {v : SVal} (ℓ : SLoan)
    (hp : v.isPlainVal = Bool.true) : v.containsBorrowMut ℓ = Bool.false := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.containsBorrowMut]

theorem containsLoanShr_false_of_isPlainVal {v : SVal} (ℓ : SLoan)
    (hp : v.isPlainVal = Bool.true) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.containsLoanShr]

theorem ValidBipolarRank.of_freezeStatic {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω₁ : SState} {h_bor : SHole} {ℓ_leak ℓ_s : SLoan} {v_plain : SVal}
    {A : SAbs} {τ : STy} {pre suf : List SVal}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplainTy : v_plain.hasPlainTy τ = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hA : Ω₁.findAbs? A.absId = some A) (hstatic : A.isStatic = Bool.true)
    (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (huniq : Ω₁.UniqueAbsAt A.absId) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R
      (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)) ∨
    (∃ y, ex = some y ∧ DeadVar y (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf))) := by
  have hpl : v_plain.isPlainVal = Bool.true := isPlainVal_of_hasPlainTy hplainTy
  have hnn_pl : valNoNestedLoanMut (.loanShr ℓ_s v_plain) = Bool.true := by
    change valNoNestedLoanMut v_plain = Bool.true; exact valNoNestedLoanMut_of_isPlainVal hpl
  rcases hV.of_env_clear_to_bot hlook hnotInBor hnotInAbs rfl hupd with
    ⟨y, hy, _, hget₁, habs₁⟩ | ⟨_, _, hV₁⟩
  · refine .inr ⟨y, hy, deadVar_of_bot hget₁
      (fun B' hB' l t Rr hp => by
        obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
        by_cases hBid : B.absId == A.absId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;>
          subst hEq <;> exact (hV.absProjOk B (habs₁ ▸ hB) _ hp).1)
      (fun B' hB' hs => by
        obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
        by_cases hBid : B.absId == A.absId
        · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte] at hEq; subst hEq
          obtain ⟨_, hnn0, hpr0⟩ := hV.staticOk B (habs₁ ▸ hB) hs
          refine ⟨fun w hw => ?_, hpr0⟩
          rcases List.mem_append.mp hw with h12 | h2
          · rcases List.mem_append.mp h12 with h1 | hmid
            · exact hnn0 w (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ h1))
            · simp only [List.mem_singleton] at hmid; exact hmid ▸ hnn_pl
          · exact hnn0 w (by rw [hvals]; exact List.mem_append_right _ h2)
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq
          exact ⟨(hV.staticOk B (habs₁ ▸ hB) hs).2.1, (hV.staticOk B (habs₁ ▸ hB) hs).2.2⟩)⟩
  · have habs₁ : Ω₁.abs = Ω.abs := LLBCSharp.State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
    have hA_mem : A ∈ Ω.abs := habs₁ ▸ List.mem_of_find?_eq_some hA
    have hℓ_none : R.bwd ℓ_leak = none ∧ R.fwd ℓ_leak = none :=
      (hV.staticOk A hA_mem hstatic).1 ℓ_leak (List.any_eq_true.mpr ⟨.loanMut ℓ_leak τ, by rw [hvals]; simp, by simp [LLBCSharp.Val.containsLoanMut]⟩)
    have hpin₁ : ∀ ℓ_ext, extLoan = some ℓ_ext → ExtLoanPin ℓ_ext Ω₁ ∧ (R.fwd ℓ_ext).isSome = Bool.true := by
      intro ℓ_ext hext; obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      have hne_leak : (ℓ_ext == ℓ_leak) = Bool.false := beq_false_of_ne fun he => by rw [he, hℓ_none.2] at hfs; cases hfs
      exact ⟨hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        rfl rfl (fun hc => by simp [LLBCSharp.Val.containsBorrowMut, hne_leak, containsBorrowMut_false_of_isPlainVal ℓ_ext hpl] at hc), hfs⟩
    have hV₁_ext := hV₁.restoreExt hV.extMode hpin₁
    have hmem_sub : ∀ {w}, w ∈ pre ++ suf → w ∈ A.vals := fun hw => by
      rw [hvals]; rcases List.mem_append.mp hw with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    refine .inl (hV₁_ext.of_mapAbs_same_rank
      (fun B => if B.absId == A.absId then { B with vals := pre ++ [.loanShr ℓ_s v_plain] ++ suf } else B)
      (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
      (fun B hB k => by
        by_cases hBid : B.absId == A.absId
        · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte]
          exact or_congr ⟨fun ⟨l, hc, hr⟩ => ⟨l, by
              obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
              rcases List.mem_append.mp hw with h12 | h2
              · rcases List.mem_append.mp h12 with h1 | hmid
                · exact List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_left _ h1), hwc⟩
                · simp only [List.mem_singleton] at hmid; subst hmid
                  simp [LLBCSharp.Val.containsLoanMut, containsLoanMut_false_of_isPlainVal l hpl] at hwc
              · exact List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_right _ h2), hwc⟩, hr⟩,
            fun ⟨l, hc, hr⟩ => ⟨l, by
              obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
              rw [hvals] at hw; rcases List.mem_append.mp hw with h12 | h2
              · rcases List.mem_append.mp h12 with h1 | hmid
                · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ (List.mem_append_left _ h1), hwc⟩
                · simp only [List.mem_singleton] at hmid; subst hmid
                  simp only [LLBCSharp.Val.containsLoanMut, beq_iff_eq] at hwc; rw [hwc, hℓ_none.2] at hr; cases hr
              · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ h2, hwc⟩, hr⟩⟩ Iff.rfl
        · simp [hBid])
      (fun B hB v hv => by
        by_cases hBid : B.absId == A.absId
        · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte] at hv
          rcases List.mem_append.mp hv with h12 | h2
          · rcases List.mem_append.mp h12 with h1 | hmid
            · exact hV₁_ext.absValOk B hB v (hmem_sub (List.mem_append_left _ h1))
            · simp only [List.mem_singleton] at hmid; subst hmid
              exact .inr (.inr (by
                change ValAbsSubGuard allowBot R Ω₁.abs B v_plain
                exact valAbsSubGuard_of_hasNoLoansOrBorrows (hasNoLoansOrBorrows_of_isPlainVal hpl)))
          · exact hV₁_ext.absValOk B hB v (hmem_sub (List.mem_append_right _ h2))
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV₁_ext.absValOk B hB v hv)
      (fun B hB p hp => by by_cases hBid : B.absId == A.absId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hp <;> exact hV₁_ext.absProjOk B hB p hp)
      (fun B hB hs => by
        by_cases hBid : B.absId == A.absId
        · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
          simp only [hBid, ↓reduceIte]
          obtain ⟨hml0, hnn0, hpr0⟩ := hV₁_ext.staticOk B hB hs
          refine ⟨fun l hc => ?_, fun w hw => ?_, hpr0⟩
          · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
            rcases List.mem_append.mp hw with h12 | h2
            · rcases List.mem_append.mp h12 with h1 | hmid
              · exact hml0 l (List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_left _ h1), hwc⟩)
              · simp only [List.mem_singleton] at hmid; subst hmid
                simp [LLBCSharp.Val.containsLoanMut, containsLoanMut_false_of_isPlainVal l hpl] at hwc
            · exact hml0 l (List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_right _ h2), hwc⟩)
          · rcases List.mem_append.mp hw with h12 | h2
            · rcases List.mem_append.mp h12 with h1 | hmid
              · exact hnn0 w (hmem_sub (List.mem_append_left _ h1))
              · simp only [List.mem_singleton] at hmid; exact hmid ▸ hnn_pl
            · exact hnn0 w (hmem_sub (List.mem_append_right _ h2))
        · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV₁_ext.staticOk B hB hs)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₁_ext.extLoanOk ℓ_ext hext
        have hls_bor : Ω.lookup (.step h_bor .borrowMut) = some (.loanShr ℓ_s v_plain) := by
          simp [LLBCSharp.State.lookup, hlook]
        have hne_s : (ℓ_ext == ℓ_s) = Bool.false := beq_false_of_ne fun he => by
          subst he; exact (hV.extLoanOk ℓ_ext hext).1.2.1
            (containsLoanShr_of_lookup hls_bor (by simp [LLBCSharp.Val.containsLoanShr]))
        exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
            by_cases hBid : B.absId == A.absId
            · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte] at hEq; subst hEq
              obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hm
              rcases List.mem_append.mp hw with h12 | h2
              · rcases List.mem_append.mp h12 with h1 | hmid
                · exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_left _ h1), hwc⟩⟩
                · simp only [List.mem_singleton] at hmid; subst hmid
                  simp [LLBCSharp.Val.containsLoanMut, containsLoanMut_false_of_isPlainVal _ hpl] at hwc
              · exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_right _ h2), hwc⟩⟩
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
          fun hc => hpin.2.1 (hc.imp_right fun ⟨A', hA', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hA'
            by_cases hBid : B.absId == A.absId
            · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte] at hEq; subst hEq
              obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hm
              rcases List.mem_append.mp hw with h12 | h2
              · rcases List.mem_append.mp h12 with h1 | hmid
                · exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_left _ h1), hwc⟩⟩
                · simp only [List.mem_singleton] at hmid; subst hmid
                  simp [LLBCSharp.Val.containsLoanShr, hne_s, containsLoanShr_false_of_isPlainVal _ hpl] at hwc
              · exact ⟨B, hB, List.any_eq_true.mpr ⟨w, hmem_sub (List.mem_append_right _ h2), hwc⟩⟩
            · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
          hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by
            by_cases hBid : B.absId == A.absId
            · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
              simp only [hBid, ↓reduceIte]
              obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hm
              rw [hvals] at hw; rcases List.mem_append.mp hw with h12 | h2
              · rcases List.mem_append.mp h12 with h1 | hmid
                · exact List.any_eq_true.mpr ⟨w, List.mem_append_left _ (List.mem_append_left _ h1), hwc⟩
                · simp only [List.mem_singleton] at hmid; subst hmid; simp [LLBCSharp.Val.containsBorrowMut] at hwc
              · exact List.any_eq_true.mpr ⟨w, List.mem_append_right _ h2, hwc⟩
            · simp [hBid, hm]⟩⟩))

/-! #### `splitPendingMutBorrow` & `splitPendingMutBorrowMulti` Helpers -/

mutual
theorem llbc_tyList_containsRegion_false_of_hasBorrows_false (ρ : LeanDev.LLBC.RegionVar) :
    (τs : LeanDev.LLBC.TyList) → τs.hasBorrows = Bool.false → τs.containsRegion ρ = Bool.false
  | .nil, _ => rfl
  | .cons t ts, h => by
    simp only [LeanDev.LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LeanDev.LLBC.TyList.containsRegion, llbc_ty_containsRegion_false_of_hasBorrows_false ρ t h.1,
      llbc_tyList_containsRegion_false_of_hasBorrows_false ρ ts h.2]

theorem llbc_adt_containsRegion_false_of_hasBorrows_false (ρ : LeanDev.LLBC.RegionVar) :
    (s : LeanDev.LLBC.AdtSpec) → s.hasBorrows = Bool.false → s.containsRegion ρ = Bool.false
  | .mk _ args _ _ _ rs _, h => by
    simp only [LeanDev.LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hrs : rs = [] := List.isEmpty_iff.mp h.1
    subst hrs
    simp [LeanDev.LLBC.AdtSpec.containsRegion, llbc_tyList_containsRegion_false_of_hasBorrows_false ρ args h.2]

theorem llbc_ty_containsRegion_false_of_hasBorrows_false (ρ : LeanDev.LLBC.RegionVar) :
    (t : LeanDev.LLBC.Ty) → t.hasBorrows = Bool.false → t.containsRegion ρ = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [LeanDev.LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LeanDev.LLBC.Ty.containsRegion, llbc_ty_containsRegion_false_of_hasBorrows_false ρ a h.1,
      llbc_ty_containsRegion_false_of_hasBorrows_false ρ b h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LeanDev.LLBC.Ty.hasBorrows] at h
  | .unsafeCell a, h => llbc_ty_containsRegion_false_of_hasBorrows_false ρ a h
  | .adt s, h => llbc_adt_containsRegion_false_of_hasBorrows_false ρ s h
end

theorem containsRegion_false_of_hasBorrows_false (ρ : LLBCSharp.RegionVar) :
    (τ : STy) → τ.hasBorrows = Bool.false → τ.containsRegion ρ = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.containsRegion, containsRegion_false_of_hasBorrows_false ρ a h.1,
      containsRegion_false_of_hasBorrows_false ρ b h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell a, h => containsRegion_false_of_hasBorrows_false ρ a h
  | .adt s, h => llbc_adt_containsRegion_false_of_hasBorrows_false ρ s h

theorem containsAnyRegion_false_of_hasBorrows_false (Rr : List LLBCSharp.RegionVar) {τ : STy}
    (h : τ.hasBorrows = Bool.false) : τ.containsAnyRegion Rr = Bool.false := by
  simp only [LLBCSharp.Ty.containsAnyRegion, List.any_eq_false]
  intro ρ _; simp [containsRegion_false_of_hasBorrows_false ρ τ h]

theorem containsAnyRegion_refMut_of_hasBorrows_false (Rr : List LLBCSharp.RegionVar)
    (ρ : LLBCSharp.RegionVar) {τ : STy} (h : τ.hasBorrows = Bool.false) :
    (LLBCSharp.Ty.refMut ρ τ).containsAnyRegion Rr = Rr.contains ρ := by
  refine Bool.eq_iff_iff.mpr ?_
  simp only [LLBCSharp.Ty.containsAnyRegion, LLBCSharp.Ty.containsRegion, List.any_eq_true,
    List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r, hr, rfl | hc⟩
    · exact hr
    · rw [containsRegion_false_of_hasBorrows_false r τ h] at hc; cases hc
  · intro hρ; exact ⟨ρ, hρ, .inl rfl⟩

inductive SplitValShape : SVal → STy → Prop where
  | litBool (b : Bool) : SplitValShape (.lit (.bool b)) .bool
  | litInt (z : Int) : SplitValShape (.lit (.int z)) .int
  | litUnit : SplitValShape (.lit .unit) .unit
  | rawPtr (bi off : Nat) (t₀ t₁ : STy) : SplitValShape (.rawPtr bi off t₀) (.rawPtr t₁)
  | sym {σ : SSymId} {τ : STy} (hnb : τ.hasBorrows = Bool.false) : SplitValShape (.sym σ τ) τ
  | loanMut {ℓ : SLoan} {τ : STy} : SplitValShape (.loanMut ℓ τ) τ
  | borrowMut {ℓ : SLoan} {w : SVal} {ρ' : LLBCSharp.RegionVar} {τ' : STy}
      (hw : SplitValShape w τ') :
      SplitValShape (.borrowMut ℓ w) (.refMut ρ' τ')
  | borrowShr {ℓ : SLoan} {τ_v : STy} {ρ' : LLBCSharp.RegionVar} {τ' : STy} :
      SplitValShape (.borrowShr ℓ τ_v) (.ref ρ' τ')
  | symB {σ : SSymId} {τ : STy} : SplitValShape (.symB σ τ) τ
  | left {w : SVal} {τ₁_v τ₀ τ₁ : STy} (hw : SplitValShape w τ₀) :
      SplitValShape (.left w τ₁_v) (.sum τ₀ τ₁)
  | right {w : SVal} {τ₀_v τ₀ τ₁ : STy} (hw : SplitValShape w τ₁) :
      SplitValShape (.right w τ₀_v) (.sum τ₀ τ₁)
  | pair {v₀ v₁ : SVal} {τ₀ τ₁ : STy} (h₀ : SplitValShape v₀ τ₀) (h₁ : SplitValShape v₁ τ₁) :
      SplitValShape (.pair v₀ v₁) (.pair τ₀ τ₁)

theorem splitValShape_of_argOK (Rr : List LLBCSharp.RegionVar) :
    ∀ {v : SVal} {τ : STy}, LLBCSharp.SplitPendingArgOK Rr v τ = Bool.true → SplitValShape v τ
  | .lit (.bool b), .bool, _ => .litBool b
  | .lit (.int z), .int, _ => .litInt z
  | .lit .unit, .unit, _ => .litUnit
  | .rawPtr bi off t₀, .rawPtr t₁, _ => .rawPtr bi off t₀ t₁
  | .sym _ τ_s, _, h => by
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1 ▸ .sym h.2
  | .loanMut _ τ_r, _, h => by
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1 ▸ .loanMut
  | .borrowMut _ _, .refMut _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true] at h
    exact .borrowMut (splitValShape_of_argOK Rr h.2)
  | .borrowShr _ _, .ref _ _, _ => .borrowShr
  | .symB _ τ_s, _, h => by
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1 ▸ .symB
  | .left _ _, .sum _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true] at h
    exact .left (splitValShape_of_argOK Rr h.2)
  | .right _ _, .sum _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true] at h
    exact .right (splitValShape_of_argOK Rr h.2)
  | .pair _ _, .pair _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOK, Bool.and_eq_true] at h
    exact .pair (splitValShape_of_argOK Rr h.1) (splitValShape_of_argOK Rr h.2)

theorem splitValShape_of_argOKDag (Rr : List LLBCSharp.RegionVar) :
    ∀ {v : SVal} {τ : STy}, LLBCSharp.SplitPendingArgOKDag Rr v τ = Bool.true → SplitValShape v τ
  | .lit (.bool b), .bool, _ => .litBool b
  | .lit (.int z), .int, _ => .litInt z
  | .lit .unit, .unit, _ => .litUnit
  | .rawPtr bi off t₀, .rawPtr t₁, _ => .rawPtr bi off t₀ t₁
  | .sym _ τ_s, _, h => by
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1 ▸ .sym h.2
  | .loanMut _ τ_r, _, h => by
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1 ▸ .loanMut
  | .borrowMut _ _, .refMut _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true] at h
    exact .borrowMut (splitValShape_of_argOKDag Rr h.2)
  | .borrowShr _ _, .ref _ _, _ => .borrowShr
  | .symB _ τ_s, _, h => by
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1 ▸ .symB
  | .left _ _, .sum _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true] at h
    exact .left (splitValShape_of_argOKDag Rr h.2)
  | .right _ _, .sum _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true] at h
    exact .right (splitValShape_of_argOKDag Rr h.2)
  | .pair _ _, .pair _ _, h => by
    simp only [LLBCSharp.SplitPendingArgOKDag, Bool.and_eq_true] at h
    exact .pair (splitValShape_of_argOKDag Rr h.1) (splitValShape_of_argOKDag Rr h.2)

theorem splitPendingByTyDag_snd_nil_of_hasBorrows_false (Rr : List LLBCSharp.RegionVar)
    {v : SVal} {τ : STy} (hs : SplitValShape v τ) (hnb : τ.hasBorrows = Bool.false) :
    (LLBCSharp.splitPendingByTyDag Rr v τ).2 = ([], []) := by
  induction hs with
  | litBool _ | litInt _ | litUnit | rawPtr _ _ _ _ | sym _ => rfl
  | @loanMut _ t => cases t <;> first | rfl | (simp [LLBCSharp.Ty.hasBorrows] at hnb)
  | borrowMut _ | borrowShr => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | @symB _ t => simp [LLBCSharp.splitPendingByTyDag, containsAnyRegion_false_of_hasBorrows_false Rr hnb]
  | left _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    dsimp only [LLBCSharp.splitPendingByTyDag]
    rcases hp : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨_, vs, ps⟩
    have e := ih hnb.1; rw [hp] at e; exact e
  | right _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    dsimp only [LLBCSharp.splitPendingByTyDag]
    rcases hp : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨_, vs, ps⟩
    have e := ih hnb.2; rw [hp] at e; exact e
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    dsimp only [LLBCSharp.splitPendingByTyDag]
    rcases hp₀ : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨o₀, vs₀, ps₀⟩
    rcases hp₁ : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨o₁, vs₁, ps₁⟩
    have e₀ := ih₀ hnb.1; rw [hp₀] at e₀; injection e₀ with ev₀ ep₀
    have e₁ := ih₁ hnb.2; rw [hp₁] at e₁; injection e₁ with ev₁ ep₁
    simp [ev₀, ep₀, ev₁, ep₁]

theorem splitPendingByTy_eq_dag_of_flatMut (Rr : List LLBCSharp.RegionVar)
    {v : SVal} {τ : STy} (hs : SplitValShape v τ) (hfm : τ.flatMut = Bool.true) :
    LLBCSharp.splitPendingByTy Rr v τ = LLBCSharp.splitPendingByTyDag Rr v τ := by
  induction hs with
  | litBool _ | litInt _ | litUnit | rawPtr _ _ _ _ | sym _ | borrowShr | symB => rfl
  | @loanMut _ t =>
    cases t with
    | refMut ρ' t' =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hfm
      simp [LLBCSharp.splitPendingByTy, LLBCSharp.splitPendingByTyDag,
        containsAnyRegion_refMut_of_hasBorrows_false Rr ρ' hfm]
    | _ => rfl
  | @borrowMut _ w ρ' t' hw ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hfm
    have hfm' : t'.flatMut = Bool.true := hasBorrows_false_imp_flatMut hfm
    have heq := ih hfm'
    have hsnd := splitPendingByTyDag_snd_nil_of_hasBorrows_false Rr hw hfm
    dsimp only [LLBCSharp.splitPendingByTy, LLBCSharp.splitPendingByTyDag]
    rw [heq]
    rcases hp : LLBCSharp.splitPendingByTyDag Rr w t' with ⟨wo, ws, ps⟩
    rw [hp] at hsnd; injection hsnd with hws hps; subst hws hps
    split <;> simp
  | left _ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    dsimp only [LLBCSharp.splitPendingByTy, LLBCSharp.splitPendingByTyDag]; rw [ih hfm.1]
  | right _ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    dsimp only [LLBCSharp.splitPendingByTy, LLBCSharp.splitPendingByTyDag]; rw [ih hfm.2]
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    dsimp only [LLBCSharp.splitPendingByTy, LLBCSharp.splitPendingByTyDag]; rw [ih₀ hfm.1, ih₁ hfm.2]

theorem splitValShape_deadLt_inv {allowBot : Bool} {R : RankCtx} {v : SVal} {τ : STy} {n : Nat}
    (hwf : R.wf) (hs : SplitValShape v τ) (hd : DeadLt allowBot R v n) :
    ∃ ℓ_d j, v = .loanMut ℓ_d τ ∧ R.fwd ℓ_d = some j ∧ j < n ∧ R.bwd ℓ_d = none := by
  obtain ⟨j, hj, hlt⟩ := hd
  cases hs with
  | @loanMut ℓ_d =>
    simp only [valDeadRk] at hj
    refine ⟨ℓ_d, j, rfl, hj, hlt, ?_⟩
    cases hb : R.bwd ℓ_d with
    | none => rfl
    | some _ => rw [hwf.1 ℓ_d (by simp [hb])] at hj; cases hj
  | _ => simp [valDeadRk] at hj

theorem splitValShape_no_bwd_borrow_of_hasBorrows_false {allowBot : Bool} {R : RankCtx}
    {v : SVal} {τ : STy} {m : Nat} (hs : SplitValShape v τ) (hnb : τ.hasBorrows = Bool.false) :
    ¬ CarrierAt allowBot R m v := by
  rintro ⟨⟨k, hk, _⟩, _⟩
  cases hs with
  | litBool _ | litInt _ | litUnit | rawPtr _ _ _ _ | sym _ => simp [valCarrierRk, peelLoanShr] at hk
  | loanMut | symB =>
    cases τ <;> simp [LLBCSharp.Ty.hasBorrows] at hnb <;> simp [valCarrierRk, peelLoanShr, IsMutIntRefTy] at hk
  | borrowMut _ | borrowShr => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | left _ | right _ | pair _ _ => simp [valCarrierRk, peelLoanShr] at hk

theorem splitValShape_no_borrowMut_of_hasBorrows_false {v : SVal} {τ : STy} (ℓ : SLoan)
    (hs : SplitValShape v τ) (hnb : τ.hasBorrows = Bool.false) :
    v.containsBorrowMut ℓ = Bool.false := by
  induction hs with
  | borrowMut _ | borrowShr => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | left _ ih => simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb; exact ih hnb.1
  | right _ ih => simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb; exact ih hnb.2
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp [LLBCSharp.Val.containsBorrowMut, ih₀ hnb.1, ih₁ hnb.2]
  | _ => rfl

theorem splitPendingByTyDag_loans_sub (Rr : List LLBCSharp.RegionVar) {v : SVal} {τ : STy}
    (hs : SplitValShape v τ) (l : SLoan) :
    ((LLBCSharp.splitPendingByTyDag Rr v τ).1.containsLoanMut l = Bool.true → v.containsLoanMut l = Bool.true) ∧
    (LLBCSharp.splitPendingByTyDag Rr v τ).1.containsLoanShr l = Bool.false ∧
    (∀ u ∈ (LLBCSharp.splitPendingByTyDag Rr v τ).2.1,
      u.containsLoanMut l = Bool.false ∧ u.containsLoanShr l = Bool.false) ∧
    (∀ p ∈ (LLBCSharp.splitPendingByTyDag Rr v τ).2.2,
      ∀ ℓ' τ' R', p = .pendingProjBorrows ℓ' τ' R' → τ.flatMut = Bool.true → τ'.flatMut = Bool.true) := by
  induction hs with
  | litBool _ | litInt _ | litUnit | rawPtr _ _ _ _ | sym _ =>
    exact ⟨id, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | @loanMut ℓ' t =>
    cases t with
    | refMut ρ' t' =>
      dsimp only [LLBCSharp.splitPendingByTyDag]
      split
      · exact ⟨id, rfl, (fun _ h => nomatch h), fun p hp _ _ _ hEq hfm => by
          simp only [List.mem_singleton] at hp; rw [hp] at hEq; injection hEq with _ h2 _; exact h2 ▸ hfm⟩
      · exact ⟨id, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | _ => exact ⟨id, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | @borrowMut ℓ' w ρ' t' _ ih =>
    dsimp only [LLBCSharp.splitPendingByTyDag]
    rcases hp : LLBCSharp.splitPendingByTyDag Rr w t' with ⟨wo, ws, ps⟩
    rw [hp] at ih
    split
    · refine ⟨fun hc => by simp [LLBCSharp.Val.containsLoanMut, ih.1 hc], ih.2.1,
        fun u hu => ?_, fun p hp ℓ'' τ'' R'' hEq hfm => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hws
        · exact ⟨rfl, rfl⟩
        · exact ih.2.2.1 u hws
      · simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hfm
        exact ih.2.2.2 p hp ℓ'' τ'' R'' hEq (hasBorrows_false_imp_flatMut hfm)
    · refine ⟨fun hc => by simp [LLBCSharp.Val.containsLoanMut] at hc; simp [LLBCSharp.Val.containsLoanMut, ih.1 hc],
        ih.2.1, ih.2.2.1, fun p hp ℓ'' τ'' R'' hEq hfm => ?_⟩
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hfm
      exact ih.2.2.2 p hp ℓ'' τ'' R'' hEq (hasBorrows_false_imp_flatMut hfm)
  | borrowShr =>
    dsimp only [LLBCSharp.splitPendingByTyDag]
    split
    · exact ⟨(fun h => nomatch h), rfl, fun u hu => by simp at hu; subst hu; exact ⟨rfl, rfl⟩, (fun _ h => nomatch h)⟩
    · exact ⟨(fun h => nomatch h), rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | symB =>
    dsimp only [LLBCSharp.splitPendingByTyDag]
    split
    · exact ⟨(fun h => nomatch h), rfl, (fun _ h => nomatch h), fun p hp _ _ _ hEq => by simp at hp; rw [hp] at hEq; cases hEq⟩
    · exact ⟨id, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | left _ ih =>
    dsimp only [LLBCSharp.splitPendingByTyDag]
    rcases hp : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨o₀, vs₀, ps₀⟩
    rw [hp] at ih
    exact ⟨ih.1, ih.2.1, ih.2.2.1, fun p hp ℓ'' τ'' R'' hEq hfm => by
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm; exact ih.2.2.2 p hp ℓ'' τ'' R'' hEq hfm.1⟩
  | right _ ih =>
    dsimp only [LLBCSharp.splitPendingByTyDag]
    rcases hp : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨o₁, vs₁, ps₁⟩
    rw [hp] at ih
    exact ⟨ih.1, ih.2.1, ih.2.2.1, fun p hp ℓ'' τ'' R'' hEq hfm => by
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm; exact ih.2.2.2 p hp ℓ'' τ'' R'' hEq hfm.2⟩
  | pair _ _ ih₀ ih₁ =>
    dsimp only [LLBCSharp.splitPendingByTyDag]
    rcases hp₀ : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨o₀, vs₀, ps₀⟩
    rcases hp₁ : LLBCSharp.splitPendingByTyDag Rr _ _ with ⟨o₁, vs₁, ps₁⟩
    rw [hp₀] at ih₀; rw [hp₁] at ih₁
    refine ⟨fun hc => by
        simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
        exact hc.imp ih₀.1 ih₁.1,
      by simp [LLBCSharp.Val.containsLoanShr, ih₀.2.1, ih₁.2.1],
      fun u hu => (List.mem_append.mp hu).elim (ih₀.2.2.1 u) (ih₁.2.2.1 u),
      fun p hp ℓ'' τ'' R'' hEq hfm => by
        simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
        exact (List.mem_append.mp hp).elim (fun h => ih₀.2.2.2 p h ℓ'' τ'' R'' hEq hfm.1)
          (fun h => ih₁.2.2.2 p h ℓ'' τ'' R'' hEq hfm.2)⟩

theorem splitPendingByTyDag_borrowMut_route (targets : List LLBCSharp.SplitPendingTarget)
    {v : SVal} {τ : STy} (ℓ_ext : SLoan) (hs : SplitValShape v τ) (hfm : τ.flatMut = Bool.true)
    (hbm : v.containsBorrowMut ℓ_ext = Bool.true) :
    (LLBCSharp.splitPendingByTyDag (targets.flatMap LLBCSharp.SplitPendingTarget.R_reg) v τ).1.containsBorrowMut ℓ_ext = Bool.true ∨
    ∃ t ∈ targets, ((LLBCSharp.splitPendingByTyDag t.R_reg v τ).2.1).any (LLBCSharp.Val.containsBorrowMut ℓ_ext) = Bool.true := by
  let R_all := targets.flatMap LLBCSharp.SplitPendingTarget.R_reg
  induction hs with
  | litBool _ | litInt _ | litUnit | rawPtr _ _ _ _ | sym _ | loanMut | borrowShr | symB =>
    simp [LLBCSharp.Val.containsBorrowMut] at hbm
  | @borrowMut ℓ' w ρ' t' hw _ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hfm
    have hnw := splitValShape_no_borrowMut_of_hasBorrows_false ℓ_ext hw hfm
    simp only [LLBCSharp.Val.containsBorrowMut, hnw, Bool.or_false, beq_iff_eq] at hbm; subst hbm
    dsimp only [LLBCSharp.splitPendingByTyDag]
    by_cases hcont : R_all.contains ρ' = Bool.true
    · obtain ⟨t, ht_mem, ht_c⟩ : ∃ t ∈ targets, t.R_reg.contains ρ' = Bool.true := by
        have hmem_ρ := List.contains_iff_mem.mp hcont
        obtain ⟨t, ht, hρt⟩ := List.mem_flatMap.mp hmem_ρ
        exact ⟨t, ht, List.contains_iff_mem.mpr hρt⟩
      refine .inr ⟨t, ht_mem, ?_⟩
      rw [ht_c]; simp [LLBCSharp.Val.containsBorrowMut]
    · simp only [Bool.not_eq_true] at hcont
      refine .inl ?_
      rcases hp : LLBCSharp.splitPendingByTyDag R_all w t' with ⟨wo, ws, ps⟩
      change (if R_all.contains ρ' then (wo, [.borrowMut ℓ_ext (.ignored t')] ++ ws, ps)
        else (.borrowMut ℓ_ext wo, ws, ps)).1.containsBorrowMut ℓ_ext = Bool.true
      rw [hcont]; simp [LLBCSharp.Val.containsBorrowMut]
  | left _ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    rcases ih hfm.1 hbm with h1 | ⟨t, ht, h2⟩
    · refine .inl ?_; dsimp only [LLBCSharp.splitPendingByTyDag]; rcases hp : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₀, _, _⟩
      rw [hp] at h1; exact h1
    · refine .inr ⟨t, ht, ?_⟩; dsimp only [LLBCSharp.splitPendingByTyDag]
      rcases hp : LLBCSharp.splitPendingByTyDag t.R_reg _ _ with ⟨_, vs₀, _⟩; rw [hp] at h2; exact h2
  | right _ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    rcases ih hfm.2 hbm with h1 | ⟨t, ht, h2⟩
    · refine .inl ?_; dsimp only [LLBCSharp.splitPendingByTyDag]; rcases hp : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₁, _, _⟩
      rw [hp] at h1; exact h1
    · refine .inr ⟨t, ht, ?_⟩; dsimp only [LLBCSharp.splitPendingByTyDag]
      rcases hp : LLBCSharp.splitPendingByTyDag t.R_reg _ _ with ⟨_, vs₁, _⟩; rw [hp] at h2; exact h2
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    simp only [LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true] at hbm
    rcases hbm with hb₀ | hb₁
    · rcases ih₀ hfm.1 hb₀ with h1 | ⟨t, ht, h2⟩
      · refine .inl ?_; dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp₀ : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₀, _, _⟩
        rcases hp₁ : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₁, _, _⟩
        rw [hp₀] at h1; simp [LLBCSharp.Val.containsBorrowMut, h1]
      · refine .inr ⟨t, ht, ?_⟩; dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp₀ : LLBCSharp.splitPendingByTyDag t.R_reg _ _ with ⟨_, vs₀, _⟩
        rcases hp₁ : LLBCSharp.splitPendingByTyDag t.R_reg _ _ with ⟨_, vs₁, _⟩
        rw [hp₀] at h2; simp [h2]
    · rcases ih₁ hfm.2 hb₁ with h1 | ⟨t, ht, h2⟩
      · refine .inl ?_; dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp₀ : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₀, _, _⟩
        rcases hp₁ : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₁, _, _⟩
        rw [hp₁] at h1; simp [LLBCSharp.Val.containsBorrowMut, h1]
      · refine .inr ⟨t, ht, ?_⟩; dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp₀ : LLBCSharp.splitPendingByTyDag t.R_reg _ _ with ⟨_, vs₀, _⟩
        rcases hp₁ : LLBCSharp.splitPendingByTyDag t.R_reg _ _ with ⟨_, vs₁, _⟩
        rw [hp₁] at h2; simp [h2]

theorem splitPending_unranked_inv {allowBot : Bool} {R : RankCtx}
    (targets : List LLBCSharp.SplitPendingTarget) {v : SVal} {τ : STy}
    (hwf : R.wf) (hs : SplitValShape v τ) (hfm : τ.flatMut = Bool.true)
    (hgb : ValBipolarGuard allowBot R v) :
    let R_all := targets.flatMap LLBCSharp.SplitPendingTarget.R_reg
    (∀ As A, ValAbsSubGuard allowBot R As A (LLBCSharp.splitPendingByTyDag R_all v τ).1) ∧
    (∀ t ∈ targets,
      (∀ u ∈ (LLBCSharp.splitPendingByTyDag t.R_reg v τ).2.1,
        (∃ ℓ' τ_v, u = .borrowShr ℓ' τ_v) ∨
        (∃ ℓ' τ', u = .borrowMut ℓ' (.ignored τ') ∧ R.bwd ℓ' = none ∧
          (R.fwd ℓ' = none ∨
            ∃ k' ℓ_d j', R.fwd ℓ' = some k' ∧ R.fwd ℓ_d = some j' ∧ j' < k' ∧
              (LLBCSharp.splitPendingByTyDag R_all v τ).1.containsLoanMut ℓ_d = Bool.true))) ∧
      (∀ p ∈ (LLBCSharp.splitPendingByTyDag t.R_reg v τ).2.2,
        (∃ σ' τ', p = .projBorrows σ' τ' t.R_reg ∧ R.sym σ' = none) ∨
        (∃ ℓ' τ', p = .pendingProjBorrows ℓ' τ' t.R_reg ∧ τ'.flatMut = Bool.true ∧ R.bwd ℓ' = none))) := by
  let R_all := targets.flatMap LLBCSharp.SplitPendingTarget.R_reg
  induction hs with
  | litBool _ | litInt _ | litUnit | rawPtr _ _ _ _ | sym _ =>
    exact ⟨fun _ _ => trivial, fun _ _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩
  | @loanMut ℓ' t =>
    refine ⟨fun _ _ => ?_, fun tp _ => ⟨?_, ?_⟩⟩
    · cases t <;> dsimp only [LLBCSharp.splitPendingByTyDag]
      all_goals try exact hgb.1
      split <;> exact hgb.1
    · intro _ hu; cases t with
      | refMut _ _ => dsimp only [LLBCSharp.splitPendingByTyDag] at hu; split at hu <;> nomatch hu
      | _ => nomatch hu
    · intro p hp; cases t with
      | refMut _ _ =>
        dsimp only [LLBCSharp.splitPendingByTyDag] at hp
        split at hp <;> simp at hp; subst hp; exact .inr ⟨ℓ', _, rfl, hfm, hgb.1⟩
      | _ => nomatch hp
  | borrowShr =>
    refine ⟨fun _ _ => by dsimp only [LLBCSharp.splitPendingByTyDag]; split <;> trivial,
      fun _ _ => ⟨fun u hu => by dsimp only [LLBCSharp.splitPendingByTyDag] at hu; split at hu <;> simp at hu; subst hu; exact .inl ⟨_, _, rfl⟩,
        fun _ hp => by dsimp only [LLBCSharp.splitPendingByTyDag] at hp; split at hp <;> nomatch hp⟩⟩
  | @symB σ' t =>
    refine ⟨fun _ _ => ?_, fun tp _ => ⟨?_, ?_⟩⟩
    · dsimp only [LLBCSharp.splitPendingByTyDag]; split
      · trivial
      · exact hgb
    · intro _ hu; dsimp only [LLBCSharp.splitPendingByTyDag] at hu; split at hu <;> nomatch hu
    · intro p hp; dsimp only [LLBCSharp.splitPendingByTyDag] at hp; split at hp <;> simp at hp; subst hp; exact .inl ⟨σ', t, rfl, hgb⟩
  | @borrowMut ℓ' w ρ' t' hw ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hfm
    have hfm' : t'.flatMut = Bool.true := hasBorrows_false_imp_flatMut hfm
    dsimp only [ValBipolarGuard] at hgb
    have hb_none : R.bwd ℓ' = none := by
      cases hb : R.bwd ℓ' with
      | none => rfl
      | some m' =>
        rw [hb] at hgb
        exact False.elim (splitValShape_no_bwd_borrow_of_hasBorrows_false hw hfm ⟨hgb.2.1, hgb.2.2⟩)
    rw [hb_none] at hgb
    cases hf : R.fwd ℓ' with
    | none =>
      have ⟨ih_sub, ih_t⟩ := ih hfm' (hgb.2 hf)
      refine ⟨fun As A => ?_, fun tp htp => ?_⟩
      · dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp : LLBCSharp.splitPendingByTyDag (targets.flatMap LLBCSharp.SplitPendingTarget.R_reg) w t' with ⟨wo, ws, ps⟩
        have hwo : ValAbsSubGuard allowBot R As A wo := by simpa [hp] using ih_sub As A
        split
        · exact hwo
        · exact ⟨hb_none, fun _ hn => (nomatch hf.symm.trans hn), hwo⟩
      · have hsnd := splitPendingByTyDag_snd_nil_of_hasBorrows_false tp.R_reg hw hfm
        dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp : LLBCSharp.splitPendingByTyDag tp.R_reg w t' with ⟨wo, ws, ps⟩
        rw [hp] at hsnd; injection hsnd with hws hps; subst hws hps
        refine ⟨fun u hu => ?_, fun _ h0 => by split at h0 <;> nomatch h0⟩
        split at hu <;> simp at hu; subst hu
        exact .inr ⟨ℓ', t', rfl, hb_none, .inl hf⟩
    | some k' =>
      obtain ⟨ℓ_d, j', rfl, hj', hlt', hb_d⟩ := splitValShape_deadLt_inv hwf hw (hgb.1 k' hf)
      have hsplit_d : ∀ Rr, LLBCSharp.splitPendingByTyDag Rr (.loanMut ℓ_d t') t' = (.loanMut ℓ_d t', [], []) := by
        intro Rr; cases t' <;> first | rfl | (simp [LLBCSharp.Ty.hasBorrows] at hfm)
      refine ⟨fun As A => ?_, fun tp htp => ?_⟩
      · dsimp only [LLBCSharp.splitPendingByTyDag]; rw [hsplit_d]
        split
        · exact hb_d
        · exact ⟨hb_none, fun n hn => by rw [hf] at hn; injection hn with hnk; exact hnk ▸ .inl ⟨j', hj', hlt'⟩, hb_d⟩
      · dsimp only [LLBCSharp.splitPendingByTyDag]; rw [hsplit_d tp.R_reg]
        refine ⟨fun u hu => ?_, fun _ h0 => by split at h0 <;> nomatch h0⟩
        by_cases hcont_t : tp.R_reg.contains ρ' = Bool.true
        · rw [hcont_t] at hu; simp only [↓reduceIte, List.singleton_append, List.mem_singleton] at hu; subst hu
          have hcont_all : (targets.flatMap LLBCSharp.SplitPendingTarget.R_reg).contains ρ' = Bool.true :=
            List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨tp, htp, List.contains_iff_mem.mp hcont_t⟩)
          refine .inr ⟨ℓ', t', rfl, hb_none, .inr ⟨k', ℓ_d, j', hf, hj', hlt', ?_⟩⟩
          rw [hcont_all, hsplit_d]; simp [LLBCSharp.Val.containsLoanMut]
        · rw [Bool.eq_false_iff.mpr hcont_t] at hu; nomatch hu
  | left _ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    have ⟨ih_sub, ih_t⟩ := ih hfm.1 hgb
    refine ⟨fun As A => by
        change ValAbsSubGuard allowBot R As A (let (o₀, _, _) := LLBCSharp.splitPendingByTyDag R_all _ _; .left o₀ _)
        exact ih_sub As A,
      fun tp htp => by
        dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp_all : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₀_all, _, _⟩
        rcases hp_t : LLBCSharp.splitPendingByTyDag tp.R_reg _ _ with ⟨o₀_t, vs₀, ps₀⟩
        have ⟨hu0, hp0⟩ := ih_t tp htp
        rw [hp_t] at hu0 hp0
        refine ⟨fun u hu => (hu0 u hu).imp_right fun ⟨l1, t1, e1, e2, hor⟩ =>
          ⟨l1, t1, e1, e2, hor.imp_right fun ⟨k1, ld, j1, f1, f2, lt1, hc⟩ =>
            ⟨k1, ld, j1, f1, f2, lt1, by simpa [R_all, hp_all, LLBCSharp.Val.containsLoanMut] using hc⟩⟩, hp0⟩⟩
  | right _ ih =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    have ⟨ih_sub, ih_t⟩ := ih hfm.2 hgb
    refine ⟨fun As A => by
        change ValAbsSubGuard allowBot R As A (let (o₁, _, _) := LLBCSharp.splitPendingByTyDag R_all _ _; .right o₁ _)
        exact ih_sub As A,
      fun tp htp => by
        dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp_all : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₁_all, _, _⟩
        rcases hp_t : LLBCSharp.splitPendingByTyDag tp.R_reg _ _ with ⟨o₁_t, vs₁, ps₁⟩
        have ⟨hu0, hp0⟩ := ih_t tp htp
        rw [hp_t] at hu0 hp0
        refine ⟨fun u hu => (hu0 u hu).imp_right fun ⟨l1, t1, e1, e2, hor⟩ =>
          ⟨l1, t1, e1, e2, hor.imp_right fun ⟨k1, ld, j1, f1, f2, lt1, hc⟩ =>
            ⟨k1, ld, j1, f1, f2, lt1, by simpa [R_all, hp_all, LLBCSharp.Val.containsLoanMut] using hc⟩⟩, hp0⟩⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hfm
    have ⟨ih₀_sub, ih₀_t⟩ := ih₀ hfm.1 hgb.1
    have ⟨ih₁_sub, ih₁_t⟩ := ih₁ hfm.2 hgb.2
    refine ⟨fun As A => by
        change ValAbsSubGuard allowBot R As A
          (let (o₀, _, _) := LLBCSharp.splitPendingByTyDag R_all _ _;
           let (o₁, _, _) := LLBCSharp.splitPendingByTyDag R_all _ _; .pair o₀ o₁)
        exact ⟨ih₀_sub As A, ih₁_sub As A⟩,
      fun tp htp => by
        dsimp only [LLBCSharp.splitPendingByTyDag]
        rcases hp₀_all : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₀_all, _, _⟩
        rcases hp₁_all : LLBCSharp.splitPendingByTyDag R_all _ _ with ⟨o₁_all, _, _⟩
        rcases hp₀_t : LLBCSharp.splitPendingByTyDag tp.R_reg _ _ with ⟨o₀_t, vs₀, ps₀⟩
        rcases hp₁_t : LLBCSharp.splitPendingByTyDag tp.R_reg _ _ with ⟨o₁_t, vs₁, ps₁⟩
        have ⟨hu0, hp0⟩ := ih₀_t tp htp; rw [hp₀_t] at hu0 hp0
        have ⟨hu1, hp1⟩ := ih₁_t tp htp; rw [hp₁_t] at hu1 hp1
        refine ⟨fun u hu => ?_, fun p hp => (List.mem_append.mp hp).elim (hp0 p) (hp1 p)⟩
        rcases List.mem_append.mp hu with hu | hu
        · exact (hu0 u hu).imp_right fun ⟨l1, t1, e1, e2, hor⟩ =>
            ⟨l1, t1, e1, e2, hor.imp_right fun ⟨k1, ld, j1, f1, f2, lt1, hc⟩ =>
              ⟨k1, ld, j1, f1, f2, lt1, by
                dsimp only [R_all] at hp₀_all
                rw [hp₀_all] at hc; simp [LLBCSharp.Val.containsLoanMut, hc]⟩⟩
        · exact (hu1 u hu).imp_right fun ⟨l1, t1, e1, e2, hor⟩ =>
            ⟨l1, t1, e1, e2, hor.imp_right fun ⟨k1, ld, j1, f1, f2, lt1, hc⟩ =>
              ⟨k1, ld, j1, f1, f2, lt1, by
                dsimp only [R_all] at hp₁_all
                rw [hp₁_all] at hc; simp [LLBCSharp.Val.containsLoanMut, hc]⟩⟩⟩

theorem valUpdate_containsLoanMut_of_new {ℓ : SLoan} {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (hnew : u'.containsLoanMut ℓ = Bool.true) : v'.containsLoanMut ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [LLBCSharp.Val.containsLoanMut, iha ha' hlook]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [LLBCSharp.Val.containsLoanMut, ihb hb' hlook]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.containsLoanMut]; exact ih hw' hlook
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem valUpdate_containsLoanMut_of_old_ne {ℓ ℓ₀ : SLoan} {v v' : SVal} {τ_in : STy}
    {u' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some (.loanMut ℓ₀ τ_in))
    (hne : ℓ ≠ ℓ₀) (hold : v.containsLoanMut ℓ = Bool.true) :
    v'.containsLoanMut ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [LLBCSharp.Val.lookup] at hlook
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hold
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩
        rcases hold with ha | hb
        · simp [LLBCSharp.Val.containsLoanMut, iha ha' hlook ha]
        · simp [LLBCSharp.Val.containsLoanMut, hb]
      · rcases hupd with ⟨_, hb', rfl⟩
        rcases hold with ha | hb
        · simp [LLBCSharp.Val.containsLoanMut, ha]
        · simp [LLBCSharp.Val.containsLoanMut, ihb hb' hlook hb]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [LLBCSharp.Val.lookup] at hlook
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.containsLoanMut] at hold ⊢; exact ih hw' hlook hold
  | loanMut ℓ' _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.lookup, Option.some.injEq, LLBCSharp.Val.loanMut.injEq] at hlook
      simp only [LLBCSharp.Val.containsLoanMut, beq_iff_eq] at hold; exact False.elim (hne (hold.trans hlook.1))
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook
  | _ => simp [LLBCSharp.Val.containsLoanMut] at hold

theorem find?_eq_some_of_nodup_pipeId {targets : List LLBCSharp.SplitPendingTarget}
    (hnd : (targets.map LLBCSharp.SplitPendingTarget.pipeId).Nodup)
    {t : LLBCSharp.SplitPendingTarget} (ht : t ∈ targets) :
    targets.find? (fun x => x.pipeId == t.pipeId) = some t := by
  induction targets with
  | nil => nomatch ht
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ht with rfl | htl
    · simp [List.find?]
    · have hne : (hd.pipeId == t.pipeId) = Bool.false :=
        beq_false_of_ne fun he => hnd.1 (he ▸ List.mem_map_of_mem htl)
      simp [List.find?, hne, ih hnd.2 htl]

theorem valUpdate_containsBorrowMut_of_new {ℓ : SLoan} {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (hnew : u'.containsBorrowMut ℓ = Bool.true) : v'.containsBorrowMut ℓ = Bool.true := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [LLBCSharp.Val.containsBorrowMut, iha ha' hlook]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [LLBCSharp.Val.containsBorrowMut, ihb hb' hlook]
  | borrowMut ℓ' _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; simp [LLBCSharp.Val.containsBorrowMut, ih hw' hlook]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.containsBorrowMut]; exact ih hw' hlook
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem valUpdate_containsLoanMut_sub {ℓ : SLoan} {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (hnew : u'.containsLoanMut ℓ = Bool.false) (hold : v.containsLoanMut ℓ = Bool.false) :
    v'.containsLoanMut ℓ = Bool.false := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_false_iff] at hold
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [LLBCSharp.Val.containsLoanMut, iha ha' hlook hold.1, hold.2]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [LLBCSharp.Val.containsLoanMut, hold.1, ihb hb' hlook hold.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.containsLoanMut] at hold ⊢; exact ih hw' hlook hold
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem valUpdate_containsLoanShr_sub {ℓ : SLoan} {v u u' v' : SVal} {vh : LLBCSharp.ValHole}
    (hupd : v.update vh u' = some v') (hlook : v.lookup vh = some u)
    (hnew : u'.containsLoanShr ℓ = Bool.false) (hold : v.containsLoanShr ℓ = Bool.false) :
    v'.containsLoanShr ℓ = Bool.false := by
  induction v generalizing vh v' with
  | pair a b iha ihb =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_false_iff] at hold
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      · rcases hupd with ⟨_, ha', rfl⟩; simp [LLBCSharp.Val.containsLoanShr, iha ha' hlook hold.1, hold.2]
      · rcases hupd with ⟨_, hb', rfl⟩; simp [LLBCSharp.Val.containsLoanShr, hold.1, ihb hb' hlook hold.2]
  | loanShr ℓ' _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_false_iff] at hold
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; simp [LLBCSharp.Val.containsLoanShr, hold.1, ih hw' hlook hold.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
      rcases hupd with ⟨_, hw', rfl⟩; dsimp only [LLBCSharp.Val.containsLoanShr] at hold ⊢; exact ih hw' hlook hold
  | _ =>
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; exact hupd ▸ hnew
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem mem_set_self_of_lt {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) (x : α) :
    x ∈ xs.set i x := by
  induction xs generalizing i with
  | nil => cases hi
  | cons _ _ ih =>
    cases i with
    | zero => exact .head _
    | succ _ => exact .tail _ (ih (Nat.lt_of_succ_lt_succ hi))

theorem ValidBipolarRank.of_splitPendingMutBorrowMulti_core {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω₁ Ω₂ : SState} {h_loan h_borrow : SHole}
    {ℓ : SLoan} {τ_in : STy} {v_gb : SVal}
    {targets : List LLBCSharp.SplitPendingTarget}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map LLBCSharp.SplitPendingTarget.pipeId).Nodup)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan
      (LLBCSharp.splitPendingByTyDag (targets.flatMap LLBCSharp.SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hshape : SplitValShape v_gb τ_in) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in) ∨
    (∃ y, ex = some y ∧ DeadVar y (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in)) := by
  let R_all := targets.flatMap LLBCSharp.SplitPendingTarget.R_reg
  let v_outer := (LLBCSharp.splitPendingByTyDag R_all v_gb τ_in).1
  have habs₁ : Ω₁.abs = Ω.abs := LLBCSharp.State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
  have hroot_l := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω h_loan; rw [hloan] at hroot_l
  cases hrl_eq : h_loan.root with
  | id id₀ =>
    have hna : ∀ {h0 : SHole}, h0.root = .id id₀ → h0.insideAbs = Bool.false := by
      intro h0 he; induction h0 with
      | id _ => rfl
      | abs _ _ => simp [LLBCSharp.Hole.root] at he
      | step _ _ ih => exact ih he
    rw [hna hrl_eq] at hloanAbs; cases hloanAbs
  | abs aid_outer idx_outer =>
    have haid_l : ∀ {h0 : SHole}, h0.root = .abs aid_outer idx_outer → h0.absId? = some aid_outer := by
      intro h0 he; induction h0 with
      | id _ => simp [LLBCSharp.Hole.root] at he
      | abs _ _ => simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.abs.injEq] at he; exact he.1 ▸ rfl
      | step _ _ ih => simpa [LLBCSharp.Hole.absId?] using ih he
    have huniqOuter : Ω.UniqueAbsAt aid_outer := by
      simpa [LLBCSharp.Hole.UniqueAbsIn, haid_l hrl_eq] using huniqLoan
    rw [hrl_eq] at hroot_l
    cases hrt_l : Ω.lookup (LLBCSharp.Hole.ofRoot (.abs aid_outer idx_outer)) with
    | none => simp [hrt_l] at hroot_l
    | some v_rl =>
      rw [hrt_l, Option.bind_some] at hroot_l
      have hvh_l : v_rl.lookup (LLBCSharp.holeToValHole h_loan) = some (.loanMut ℓ τ_in) := hroot_l.symm
      have hrt_l₁ : Ω₁.lookup (LLBCSharp.Hole.ofRoot h_loan.root) = some v_rl := by
        rw [hrl_eq]; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.findAbs?] at hrt_l ⊢
        rwa [habs₁]
      obtain ⟨v_rl', hv_upd, hr_upd⟩ := (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt_l₁).mp hupd₂
      rw [hrl_eq] at hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update,
        LLBCSharp.State.findAbs?] at hrt_l hr_upd
      rw [habs₁] at hr_upd
      cases hf_outer : Ω.abs.find? (fun A => A.absId == aid_outer) with
      | none => simp [hf_outer] at hrt_l
      | some A_outer =>
        have hA_outer_id : aid_outer = A_outer.absId :=
          (beq_iff_eq.mp (List.find?_some (p := fun A : SAbs => A.absId == aid_outer) hf_outer)).symm
        subst hA_outer_id
        have hfind_outer : Ω.findAbs? A_outer.absId = some A_outer := hf_outer
        have hA_outer_mem : A_outer ∈ Ω.abs := List.mem_of_find?_eq_some hf_outer
        rw [hf_outer] at hrt_l hr_upd
        dsimp only at hrt_l
        simp at hr_upd
        obtain ⟨hidx_lt, hΩ₂_eq_sym⟩ := hr_upd
        have hΩ₂_eq : Ω₂ = Ω₁.updateAbsVals A_outer.absId (A_outer.vals.set idx_outer v_rl') := hΩ₂_eq_sym.symm
        cases hget_idx : A_outer.vals[idx_outer]? with
        | none => rw [hget_idx] at hrt_l; cases hrt_l
        | some v_rl_check =>
          rw [hget_idx] at hrt_l; injection hrt_l with hveq; subst v_rl_check
          have hv_rl_mem : v_rl ∈ A_outer.vals := List.mem_of_getElem? hget_idx
          let g₁ : SAbs → SAbs := fun B =>
            if B.absId == A_outer.absId then { B with vals := A_outer.vals.set idx_outer v_rl' } else B
          have hΩ₂_abs : Ω₂.abs = Ω.abs.map g₁ := by
            rw [hΩ₂_eq]; simp [LLBCSharp.State.updateAbsVals, habs₁, g₁]
          have hΩ₂_env : Ω₂.env = Ω₁.env := by rw [hΩ₂_eq]; rfl
          let g₂ : SAbs → SAbs := fun C =>
            match targets.find? (fun t => t.pipeId == C.absId) with
            | some t =>
              let (_, pvs, pps) := LLBCSharp.splitPendingByTyDag t.R_reg v_gb τ_in
              { C with
                vals := C.vals ++ pvs
                projs := t.pre_p ++ t.suf_p ++ pps
                noPureShr := C.noPureShr || !LLBCSharp.noShrPipeSymB t.R_reg v_gb }
            | none => C
          let g : SAbs → SAbs := fun B => g₂ (g₁ B)
          have hΩ'_abs : (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).abs = Ω.abs.map g := by
            simp only [LLBCSharp.updateAbsListMulti, hΩ₂_abs, List.map_map, Function.comp_def, g, g₂]
            refine List.map_congr_left fun a _ => ?_
            cases targets.find? (fun t => t.pipeId == (g₁ a).absId) <;> simp [List.append_assoc]
          have hΩ'_env : ∀ id, (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in) id = Ω₁ id := by
            intro id; change Ω₂ id = Ω₁ id; simp [LLBCSharp.State.get?, hΩ₂_env]
          have hg₁_meta : ∀ B, (g₁ B).absId = B.absId ∧ (g₁ B).projs = B.projs ∧
              (g₁ B).waitsOn = B.waitsOn ∧ (g₁ B).isStatic = B.isStatic := fun B => by
            dsimp only [g₁]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
          have hg_meta : ∀ B, (g B).absId = B.absId ∧ (g B).waitsOn = B.waitsOn ∧
              (g B).isStatic = B.isStatic := fun B => by
            dsimp only [g, g₂]; split <;> exact ⟨(hg₁_meta B).1, (hg₁_meta B).2.2.1, (hg₁_meta B).2.2.2⟩
          -- Extract `t₀ ∈ targets` to obtain `hflat : τ_in.flatMut = Bool.true` and `R.bwd ℓ` guard!
          obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ ∈ targets := by
            cases targets with | nil => exact False.elim (htargets_ne rfl) | cons t₀ _ => exact ⟨t₀, .head _⟩
          obtain ⟨A_pipe₀, hfp₀, _, hpr₀, _⟩ := hpipes t₀ ht₀
          obtain ⟨B₀, hB₀, hB₀_eq⟩ := List.mem_map.mp (hΩ₂_abs ▸ List.mem_of_find?_eq_some hfp₀)
          have hp₀_mem : LLBCSharp.AbsProj.pendingProjBorrows ℓ τ_in t₀.R_reg ∈ B₀.projs := by
            rw [← (hg₁_meta B₀).2.1, hB₀_eq, hpr₀]; simp
          have hp₀_guard := hV.absProjOk B₀ hB₀ _ hp₀_mem
          have hflat : τ_in.flatMut = Bool.true := hp₀_guard.1
          -- No static abstraction is touched by `g₁` or `g₂`!
          have houter_notStatic : A_outer.isStatic = Bool.false := by
            cases hs : A_outer.isStatic; · rfl
            have hnn := valNoNestedLoanMut_of_lookup ((hV.staticOk A_outer hA_outer_mem hs).2.1 v_rl hv_rl_mem) hvh_l
            simp [valNoNestedLoanMut, hborTy, LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk hflat] at hnn
          have hpipe_match : ∀ {B : SAbs} {t : LLBCSharp.SplitPendingTarget},
              B ∈ Ω.abs → targets.find? (fun x => x.pipeId == B.absId) = some t →
              t ∈ targets ∧ B.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
              B.waitsOn.contains A_outer.absId = Bool.true ∧ B.isStatic = Bool.false := by
            intro B t hB hft
            have ht : t ∈ targets := List.mem_of_find?_eq_some hft
            have htid : t.pipeId = B.absId :=
              beq_iff_eq.mp (List.find?_some (p := fun x : LLBCSharp.SplitPendingTarget => x.pipeId == B.absId) hft)
            obtain ⟨A_p, hfp, huniqp, hprp, hwp⟩ := hpipes t ht
            have hg₁B_mem : g₁ B ∈ Ω₂.abs := hΩ₂_abs ▸ List.mem_map_of_mem hB
            have hg₁B_eq : g₁ B = A_p := eq_of_findAbs?_unique hfp huniqp hg₁B_mem ((hg₁_meta B).1.trans htid.symm)
            have hB_pr : B.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p := by
              rw [← (hg₁_meta B).2.1, hg₁B_eq, hprp]
            have hB_w : B.waitsOn.contains A_outer.absId = Bool.true := by
              rw [← (hg₁_meta B).2.2.1, hg₁B_eq]; simpa [hrl_eq] using hwp
            have hB_ns : B.isStatic = Bool.false := by
              cases hs : B.isStatic; · rfl
              have ⟨_, _, hnil⟩ := hV.staticOk B hB hs; rw [hnil] at hB_pr; simp at hB_pr
            exact ⟨ht, hB_pr, hB_w, hB_ns⟩
          have hg_static_id : ∀ B ∈ Ω.abs, B.isStatic = Bool.true → g B = B := by
            intro B hB hs
            have hno_outer : (B.absId == A_outer.absId) = Bool.false := beq_false_of_ne fun he => by
              rw [eq_of_findAbs?_unique hfind_outer huniqOuter hB he, houter_notStatic] at hs; cases hs
            have hg₁_id : g₁ B = B := by dsimp only [g₁]; rw [hno_outer]; rfl
            dsimp only [g, g₂]; rw [hg₁_id]
            cases hft : targets.find? (fun x => x.pipeId == B.absId) with
            | none => rfl
            | some t => rw [(hpipe_match hB hft).2.2.2] at hs; cases hs
          -- Clear `h_borrow` in `Ω → Ω₁`!
          rcases hV.of_env_clear_to_bot hbor hnotInBor hnotInAbs rfl hupd₁ with
            ⟨y, hy, _, hget₁, _⟩ | ⟨_, hgb_bor, hV₁⟩
          · refine .inr ⟨y, hy, deadVar_of_bot (by rw [hΩ'_env]; exact hget₁)
              (fun B' hB' l t Rr hp => by
                rw [hΩ'_abs] at hB'
                obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
                dsimp only [g, g₂] at hp
                cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                | none =>
                  rw [hft] at hp; rw [(hg₁_meta B).2.1] at hp
                  exact (hV.absProjOk B hB (.pendingProjBorrows l t Rr) hp).1
                | some tp =>
                  rw [hft] at hp; rw [(hg₁_meta B).1] at hft
                  have ⟨_, hB_pr, _, _⟩ := hpipe_match hB hft
                  rcases List.mem_append.mp hp with h12 | hpps
                  · have hp_B : LLBCSharp.AbsProj.pendingProjBorrows l t Rr ∈ B.projs := by
                      rw [hB_pr]; rcases List.mem_append.mp h12 with h1 | h2
                      · exact List.mem_append_left _ (List.mem_append_left _ h1)
                      · exact List.mem_append_right _ h2
                    exact (hV.absProjOk B hB (.pendingProjBorrows l t Rr) hp_B).1
                  · exact (splitPendingByTyDag_loans_sub tp.R_reg hshape 0).2.2.2 _ hpps l t Rr rfl hflat)
              (fun B' hB' hs => by
                rw [hΩ'_abs] at hB'
                obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
                rw [(hg_meta B).2.2] at hs
                rw [hg_static_id B hB hs]
                exact ⟨(hV.staticOk B hB hs).2.1, (hV.staticOk B hB hs).2.2⟩)⟩
          · -- Uniform `ExtLoanPin` preservation across `Ω → Ω'`!
            have hpin' : ∀ ℓ_ext, extLoan = some ℓ_ext →
                ExtLoanPin ℓ_ext (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in) ∧
                (R.fwd ℓ_ext).isSome = Bool.true := by
              intro ℓ_ext hext; obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
              have hv_look : Ω.lookup (.step h_borrow .borrowMut) = some v_gb := by simp [LLBCSharp.State.lookup, hbor]
              have hv_nlm : v_gb.containsLoanMut ℓ_ext = Bool.false :=
                Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hv_look hc)
              have hv_nls : v_gb.containsLoanShr ℓ_ext = Bool.false :=
                Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hv_look hc)
              have hne_ℓ : ℓ ≠ ℓ_ext := hpin.ne_of_lookup_loanMut hloan
              have hpin₁_no : ¬ Ω₁.containsLoanMut ℓ_ext ∧ ¬ Ω₁.containsLoanShr ℓ_ext :=
                ⟨fun hc => (containsLoanMut_of_update_imp hupd₁ hc).elim hpin.1 (by simp [LLBCSharp.Val.containsLoanMut]),
                 fun hc => (containsLoanShr_of_update_imp hupd₁ hc).elim hpin.2.1 (by simp [LLBCSharp.Val.containsLoanShr])⟩
              have hvo_sub := splitPendingByTyDag_loans_sub R_all hshape ℓ_ext
              have hvo_nlm : v_outer.containsLoanMut ℓ_ext = Bool.false :=
                Bool.eq_false_iff.mpr fun hc => by rw [hvo_sub.1 hc] at hv_nlm; cases hv_nlm
              have hnlm' : ¬ (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).containsLoanMut ℓ_ext := by
                rintro (⟨id, w, hw, hwc⟩ | ⟨B', hB', hbc⟩)
                · rw [hΩ'_env] at hw; exact hpin₁_no.1 (.inl ⟨id, w, hw, hwc⟩)
                · rw [hΩ'_abs] at hB'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
                  have hg₁_nlm : (g₁ B).containsLoanMut ℓ_ext = Bool.false := by
                    dsimp only [g₁]
                    by_cases hBid : B.absId == A_outer.absId
                    · have hBeq := eq_of_findAbs?_unique hfind_outer huniqOuter hB (beq_iff_eq.mp hBid); subst hBeq
                      simp only [hBid, ↓reduceIte, LLBCSharp.RegionAbs.containsLoanMut, List.any_eq_false]
                      intro w hw
                      rcases List.mem_or_eq_of_mem_set hw with hw0 | rfl
                      · exact fun hc => hpin.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw0, hc⟩⟩)
                      · intro hc
                        have hv0 : v_rl.containsLoanMut ℓ_ext = Bool.false :=
                          Bool.eq_false_iff.mpr fun h0 => hpin.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨v_rl, hv_rl_mem, h0⟩⟩)
                        rw [valUpdate_containsLoanMut_sub hv_upd hvh_l hvo_nlm hv0] at hc; cases hc
                    · simp only [hBid, Bool.false_eq_true, ↓reduceIte]
                      exact Bool.eq_false_iff.mpr fun hc => hpin.1 (.inr ⟨B, hB, hc⟩)
                  dsimp only [g, g₂] at hbc
                  cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                  | none => rw [hft, hg₁_nlm] at hbc; cases hbc
                  | some tp =>
                    rw [hft] at hbc
                    simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_append, Bool.or_eq_true] at hbc
                    rcases hbc with h1 | h2
                    · rw [LLBCSharp.RegionAbs.containsLoanMut] at hg₁_nlm; rw [hg₁_nlm] at h1; cases h1
                    · obtain ⟨u, hu, huc⟩ := List.any_eq_true.mp h2
                      rw [((splitPendingByTyDag_loans_sub tp.R_reg hshape ℓ_ext).2.2.1 u hu).1] at huc; cases huc
              have hnls' : ¬ (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).containsLoanShr ℓ_ext := by
                rintro (⟨id, w, hw, hwc⟩ | ⟨B', hB', hbc⟩)
                · rw [hΩ'_env] at hw; exact hpin₁_no.2 (.inl ⟨id, w, hw, hwc⟩)
                · rw [hΩ'_abs] at hB'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
                  have hg₁_nls : (g₁ B).containsLoanShr ℓ_ext = Bool.false := by
                    dsimp only [g₁]
                    by_cases hBid : B.absId == A_outer.absId
                    · have hBeq := eq_of_findAbs?_unique hfind_outer huniqOuter hB (beq_iff_eq.mp hBid); subst hBeq
                      simp only [hBid, ↓reduceIte, LLBCSharp.RegionAbs.containsLoanShr, List.any_eq_false]
                      intro w hw
                      rcases List.mem_or_eq_of_mem_set hw with hw0 | rfl
                      · exact fun hc => hpin.2.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw0, hc⟩⟩)
                      · intro hc
                        have hv0 : v_rl.containsLoanShr ℓ_ext = Bool.false :=
                          Bool.eq_false_iff.mpr fun h0 => hpin.2.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨v_rl, hv_rl_mem, h0⟩⟩)
                        rw [valUpdate_containsLoanShr_sub hv_upd hvh_l hvo_sub.2.1 hv0] at hc; cases hc
                    · simp only [hBid, Bool.false_eq_true, ↓reduceIte]
                      exact Bool.eq_false_iff.mpr fun hc => hpin.2.1 (.inr ⟨B, hB, hc⟩)
                  dsimp only [g, g₂] at hbc
                  cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                  | none => rw [hft, hg₁_nls] at hbc; cases hbc
                  | some tp =>
                    rw [hft] at hbc
                    simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true] at hbc
                    rcases hbc with h1 | h2
                    · rw [LLBCSharp.RegionAbs.containsLoanShr] at hg₁_nls; rw [hg₁_nls] at h1; cases h1
                    · obtain ⟨u, hu, huc⟩ := List.any_eq_true.mp h2
                      rw [((splitPendingByTyDag_loans_sub tp.R_reg hshape ℓ_ext).2.2.1 u hu).2] at huc; cases huc
              refine ⟨⟨hnlm', hnls', ?_⟩, hfs⟩
              have hg₂_bm : ∀ C : SAbs, C.containsBorrowMut ℓ_ext = Bool.true → (g₂ C).containsBorrowMut ℓ_ext = Bool.true := by
                intro C hc; dsimp only [g₂]; split
                · simp only [LLBCSharp.RegionAbs.containsBorrowMut] at hc ⊢; simp [hc]
                · exact hc
              by_cases hvbm : v_gb.containsBorrowMut ℓ_ext = Bool.true
              · rcases splitPendingByTyDag_borrowMut_route targets ℓ_ext hshape hflat hvbm with hvo_bm | ⟨tp, htp, hpv_bm⟩
                · refine .inr ⟨g A_outer, by rw [hΩ'_abs]; exact List.mem_map_of_mem hA_outer_mem, hg₂_bm _ ?_⟩
                  dsimp only [g₁]; simp only [beq_self_eq_true, ↓reduceIte, LLBCSharp.RegionAbs.containsBorrowMut]
                  exact List.any_eq_true.mpr ⟨v_rl', mem_set_self_of_lt hidx_lt v_rl',
                    valUpdate_containsBorrowMut_of_new hv_upd hvh_l hvo_bm⟩
                · obtain ⟨A_p, hfp, _, _, _⟩ := hpipes tp htp
                  obtain ⟨Bp, hBp, hBp_eq⟩ := List.mem_map.mp (hΩ₂_abs ▸ List.mem_of_find?_eq_some hfp)
                  have hpid : A_p.absId = tp.pipeId :=
                    beq_iff_eq.mp (List.find?_some (p := fun x : SAbs => x.absId == tp.pipeId) hfp)
                  have hft : targets.find? (fun x => x.pipeId == (g₁ Bp).absId) = some tp := by
                    rw [hBp_eq, hpid]; exact find?_eq_some_of_nodup_pipeId htargets_nd htp
                  refine .inr ⟨g Bp, by rw [hΩ'_abs]; exact List.mem_map_of_mem hBp, ?_⟩
                  dsimp only [g, g₂]; rw [hft]
                  simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]
                  exact .inr hpv_bm
              · have hpin₁ := hpin.of_update hbor hupd₁ (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
                  rfl rfl (fun hc => by simp [LLBCSharp.Val.containsBorrowMut, hne_ℓ.symm, hvbm] at hc)
                rcases hpin₁.2.2 with ⟨id, w, hw, hwc⟩ | ⟨B, hB, hbc⟩
                · exact .inl ⟨id, w, by rw [hΩ'_env]; exact hw, hwc⟩
                · rw [habs₁] at hB
                  refine .inr ⟨g B, by rw [hΩ'_abs]; exact List.mem_map_of_mem hB, hg₂_bm _ ?_⟩
                  dsimp only [g₁]
                  by_cases hBid : B.absId == A_outer.absId
                  · have hBeq := eq_of_findAbs?_unique hfind_outer huniqOuter hB (beq_iff_eq.mp hBid); subst hBeq
                    simp only [hBid, ↓reduceIte, LLBCSharp.RegionAbs.containsBorrowMut]
                    exact list_any_set_imp hget_idx (valUpdate_containsBorrowMut_imp hv_upd hvh_l (fun h => nomatch h)) hbc
                  · simp [hBid, hbc]
            -- Generic `AbsBlocked` lifter whenever `A_outer`'s `AbsAnchorLt` is preserved!
            have hg_blk_of_outer :
                (∀ q, AbsAnchorLt R q A_outer → AbsAnchorLt R q (g A_outer)) →
                ∀ {B fl q}, B ∈ Ω.abs → AbsBlocked (AbsAnchorLt R) Ω.abs fl q B →
                  AbsBlocked (AbsAnchorLt R) (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).abs fl q (g B) := by
              intro houter_anc B fl q hB hb
              rw [hΩ'_abs]
              refine hb.congr_map (f := g) (fun D hD ⟨j, hj, hlt⟩ => ?_)
                (fun X Y _ _ hw => by rw [(hg_meta X).2.1, (hg_meta Y).1]; exact hw) hB
              by_cases hDid : D.absId == A_outer.absId
              · have hDeq := eq_of_findAbs?_unique hfind_outer huniqOuter hD (beq_iff_eq.mp hDid); subst hDeq
                exact houter_anc q ⟨j, hj, hlt⟩
              · refine ⟨j, ?_, hlt⟩
                have hg₁D : g₁ D = D := by dsimp only [g₁]; simp only [hDid, Bool.false_eq_true, ↓reduceIte]
                dsimp only [g, g₂]; rw [hg₁D]
                cases hft : targets.find? (fun x => x.pipeId == D.absId) with
                | none => exact hj
                | some tp =>
                  have ⟨_, hD_pr, _, _⟩ := hpipe_match hD hft
                  rcases hj with ⟨l, hc, hr⟩ | ⟨s, t, R', hp, hr⟩ | ⟨l, t, R', hp, hr⟩
                  · exact .inl ⟨l, by simp only [LLBCSharp.RegionAbs.containsLoanMut] at hc ⊢; simp [hc], hr⟩
                  · refine .inr (.inl ⟨s, t, R', List.mem_append_left _ ?_, hr⟩)
                    rw [hD_pr] at hp; rcases List.mem_append.mp hp with h12 | h2
                    · rcases List.mem_append.mp h12 with h1 | hmid
                      · exact List.mem_append_left _ h1
                      · simp at hmid
                    · exact List.mem_append_right _ h2
                  · refine .inr (.inr ⟨l, t, R', List.mem_append_left _ ?_, hr⟩)
                    rw [hD_pr] at hp; rcases List.mem_append.mp hp with h12 | h2
                    · rcases List.mem_append.mp h12 with h1 | hmid
                      · exact List.mem_append_left _ h1
                      · simp at hmid
                    · exact List.mem_append_right _ h2
            have houter_anc_of_fwd_none : R.fwd ℓ = none → ∀ q, AbsAnchorLt R q A_outer → AbsAnchorLt R q (g A_outer) := by
              intro hf_none q ⟨j, hj, hlt⟩
              refine ⟨j, ?_, hlt⟩
              have hg₁_in : absInRk R (g₁ A_outer) j := by
                dsimp only [g₁]; simp only [beq_self_eq_true, ↓reduceIte]
                rcases hj with ⟨l, hc, hr⟩ | hpr_j
                · have hne_l : l ≠ ℓ := fun he => by rw [he, hf_none] at hr; cases hr
                  refine .inl ⟨l, ?_, hr⟩
                  exact list_any_set_imp hget_idx (valUpdate_containsLoanMut_of_old_ne hv_upd hvh_l hne_l) hc
                · exact .inr hpr_j
              dsimp only [g, g₂]
              cases hft : targets.find? (fun x => x.pipeId == (g₁ A_outer).absId) with
              | none => exact hg₁_in
              | some tp =>
                rw [(hg₁_meta A_outer).1] at hft
                have ⟨_, hO_pr, _, _⟩ := hpipe_match hA_outer_mem hft
                rcases hg₁_in with ⟨l, hc, hr⟩ | ⟨s, t, R', hp, hr⟩ | ⟨l, t, R', hp, hr⟩
                · exact .inl ⟨l, by simp only [LLBCSharp.RegionAbs.containsLoanMut] at hc ⊢; simp [hc], hr⟩
                · refine .inr (.inl ⟨s, t, R', List.mem_append_left _ ?_, hr⟩)
                  rw [(hg₁_meta A_outer).2.1, hO_pr] at hp
                  rcases List.mem_append.mp hp with h12 | h2
                  · rcases List.mem_append.mp h12 with h1 | hmid
                    · exact List.mem_append_left _ h1
                    · simp at hmid
                  · exact List.mem_append_right _ h2
                · refine .inr (.inr ⟨l, t, R', List.mem_append_left _ ?_, hr⟩)
                  rw [(hg₁_meta A_outer).2.1, hO_pr] at hp
                  rcases List.mem_append.mp hp with h12 | h2
                  · rcases List.mem_append.mp h12 with h1 | hmid
                    · exact List.mem_append_left _ h1
                    · simp at hmid
                  · exact List.mem_append_right _ h2
            -- Now case-split on `R.bwd ℓ` and `R.fwd ℓ`!
            dsimp only [ValBipolarGuard] at hgb_bor
            cases hb_ℓ : R.bwd ℓ with
            | some m =>
              rw [hb_ℓ] at hgb_bor; obtain ⟨hf_ℓ, ⟨k, hk_car, hmk⟩, hinner⟩ := hgb_bor
              have hblk_lift := @hg_blk_of_outer (houter_anc_of_fwd_none hf_ℓ)
              -- In `A_outer`, `v_rl` MUST be `.loanMut ℓ τ_in` at `.here`!
              have hvh_here : LLBCSharp.holeToValHole h_loan = .here := by
                rcases hV.absValOk A_outer hA_outer_mem v_rl hv_rl_mem with
                  ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | hsub_rl
                · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_loan) with h0 | ⟨δ, vh', h1⟩
                  · rw [h0] at hvh_l; cases hvh_l
                  · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh_l; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_l
                    rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
                    · cases hvh_l
                    · rw [LLBCSharp.Val.lookup_prepend] at hvh_l; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hvh_l
                · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_loan) with h0 | ⟨δ, _, h1⟩
                  · exact h0
                  · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh_l; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_l
                · have hb_n := (valAbsSubGuard_lens v_rl hsub_rl hvh_l).1
                  dsimp only [ValAbsSubGuard] at hb_n
                  rw [hb_ℓ] at hb_n; cases hb_n
              have hv_rl'_eq : v_rl' = v_outer := by
                rw [hvh_here] at hv_upd; simp only [LLBCSharp.Val.update, Option.some.injEq] at hv_upd; exact hv_upd.symm
              have ⟨hmi_in, hcont_t₀, _⟩ := hp₀_guard.2 m hb_ℓ
              obtain ⟨ρ₀, hτ_eq⟩ : ∃ ρ₀, τ_in = .refMut ρ₀ .int := by
                cases τ_in <;> simp [IsMutIntRefTy] at hmi_in
                rename_i ρ₀ t_i; cases t_i <;> simp at hmi_in; exact ⟨ρ₀, rfl⟩
              subst hτ_eq
              have hρ₀_t₀ : t₀.R_reg.contains ρ₀ = Bool.true := by
                rwa [containsAnyRegion_refMut_of_hasBorrows_false t₀.R_reg ρ₀ (τ := .int) rfl] at hcont_t₀
              have hρ₀_all : R_all.contains ρ₀ = Bool.true :=
                List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨t₀, ht₀, List.contains_iff_mem.mp hρ₀_t₀⟩)
              have hpipe_blk_k : ∀ {B tp}, B ∈ Ω.abs →
                  targets.find? (fun x => x.pipeId == B.absId) = some tp →
                  ∃ fl, AbsBlocked (AbsAnchorLt R) (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb (.refMut ρ₀ .int)).abs fl k (g B) := by
                intro B tp hB hft
                have ⟨_, hB_pr, _, _⟩ := hpipe_match hB hft
                have hmp : LLBCSharp.AbsProj.pendingProjBorrows ℓ (.refMut ρ₀ .int) tp.R_reg ∈ B.projs := by rw [hB_pr]; simp
                obtain ⟨_, _, fl, hfb⟩ := (hV.absProjOk B hB _ hmp).2 m hb_ℓ
                exact ⟨fl, (hblk_lift hB hfb).mono_anchor_mem
                  (fun _ _ ha => ha.mono_le (Nat.le_of_lt hmk)) (by rw [hΩ'_abs]; exact List.mem_map_of_mem hB)⟩
              -- Inspect the 3 carrier shapes of `hshape : SplitValShape v_gb (.refMut ρ₀ .int)`!
              have hcase1_guards :
                  (∀ A' ∈ (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb (.refMut ρ₀ .int)).abs,
                    ValAbsElemGuard allowBot R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb (.refMut ρ₀ .int)).abs A'
                      (LLBCSharp.splitPendingByTyDag R_all v_gb (.refMut ρ₀ .int)).1) ∧
                  (∀ B tp, B ∈ Ω.abs → targets.find? (fun x => x.pipeId == B.absId) = some tp →
                    (∀ u ∈ (LLBCSharp.splitPendingByTyDag tp.R_reg v_gb (.refMut ρ₀ .int)).2.1,
                      ValAbsElemGuard allowBot R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb (.refMut ρ₀ .int)).abs (g B) u) ∧
                    (∀ p ∈ (LLBCSharp.splitPendingByTyDag tp.R_reg v_gb (.refMut ρ₀ .int)).2.2,
                      AbsProjGuard R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb (.refMut ρ₀ .int)).abs (g B) p)) := by
                cases hshape with
                | sym hnb => cases hnb
                | @loanMut ℓ_c =>
                  simp only [valCarrierRk, peelLoanShr, IsMutIntRefTy, ↓reduceIte] at hk_car
                  have hf_c : R.fwd ℓ_c = none := hV.wf.1 ℓ_c (by simp [hk_car])
                  refine ⟨fun _ _ => .inr (.inl ⟨ℓ_c, .refMut ρ₀ .int, k,
                      by dsimp only [LLBCSharp.splitPendingByTyDag]; split <;> rfl, hk_car, hf_c, rfl⟩),
                    fun B tp hB hft => ⟨(fun _ hu => by
                        dsimp only [LLBCSharp.splitPendingByTyDag] at hu; split at hu <;> simp at hu),
                      (fun p hp => by
                        dsimp only [LLBCSharp.splitPendingByTyDag] at hp
                        by_cases hc : (LLBCSharp.Ty.refMut ρ₀ .int).containsAnyRegion tp.R_reg = Bool.true
                        · rw [hc] at hp; simp only [↓reduceIte, List.mem_singleton] at hp; subst hp
                          exact ⟨rfl, fun m' hm' => by
                            rw [hk_car] at hm'; injection hm' with hmk'; subst hmk'
                            exact ⟨rfl, hc, hpipe_blk_k hB hft⟩⟩
                        · simp [hc] at hp)⟩⟩
                | @symB σ_c =>
                  simp only [valCarrierRk, peelLoanShr, IsMutIntRefTy, ↓reduceIte] at hk_car
                  have hca_all : (LLBCSharp.Ty.refMut ρ₀ .int).containsAnyRegion R_all = Bool.true := by
                    rw [containsAnyRegion_refMut_of_hasBorrows_false R_all ρ₀ rfl]; exact hρ₀_all
                  refine ⟨fun _ _ => .inr (.inr (by
                      dsimp only [LLBCSharp.splitPendingByTyDag]; rw [hca_all]; trivial)),
                    fun B tp hB hft => ⟨(fun _ hu => by
                        dsimp only [LLBCSharp.splitPendingByTyDag] at hu; split at hu <;> simp at hu),
                      (fun p hp => by
                        dsimp only [LLBCSharp.splitPendingByTyDag] at hp
                        split at hp <;> simp at hp; subst hp
                        intro n' hn'; rw [hk_car] at hn'; injection hn' with hnk'; subst hnk'
                        exact hpipe_blk_k hB hft)⟩⟩
                | @borrowMut ℓ_c w _ _ hw =>
                  simp only [valCarrierRk, peelLoanShr] at hk_car
                  by_cases hty_w : (w.ty == .int) = Bool.true
                  · rw [hty_w] at hk_car; simp only [↓reduceIte] at hk_car
                    obtain ⟨hb_c, hgb_w⟩ := hinner
                    have hw_id : ∀ Rr, LLBCSharp.splitPendingByTyDag Rr w .int = (w, [], []) := by
                      intro Rr; cases hw with
                      | litInt _ | sym _ | loanMut => rfl
                      | symB => simp [LLBCSharp.splitPendingByTyDag, LLBCSharp.Ty.containsAnyRegion, LLBCSharp.Ty.containsRegion]
                    have hw_sub : ∀ As A, ValAbsSubGuard allowBot R As A w := by
                      intro As A; cases hw with
                      | litInt _ | sym _ => trivial
                      | loanMut => exact hgb_w.1
                      | symB => exact hgb_w
                    refine ⟨fun _ _ => .inr (.inr (by
                        dsimp only [LLBCSharp.splitPendingByTyDag]
                        rw [hρ₀_all, hw_id R_all]; exact hw_sub _ _)),
                      fun B tp hB hft => ⟨fun u hu => by
                          dsimp only [LLBCSharp.splitPendingByTyDag] at hu
                          rw [hw_id tp.R_reg] at hu; dsimp only at hu
                          split at hu <;> simp at hu; subst hu
                          exact .inr (.inr ⟨hb_c, fun n' hn' => by
                            rw [hk_car] at hn'; injection hn' with hnk'; subst hnk'
                            exact .inr (hpipe_blk_k hB hft), trivial⟩),
                        fun _ hp => by
                          dsimp only [LLBCSharp.splitPendingByTyDag] at hp
                          rw [hw_id tp.R_reg] at hp; dsimp only at hp; split at hp <;> cases hp⟩⟩
                  · simp [hty_w] at hk_car
              refine .inl {
                wf := hV.wf, wfCap := (fun h1 => nomatch h1)
                deadOk := fun x hx => by obtain ⟨vd, hvd, hdk⟩ := hV₁.deadOk x hx; exact ⟨vd, by rw [hΩ'_env]; exact hvd, hdk⟩
                exDisj := hV.exDisj, exMode := hV.exMode, extMode := hV.extMode
                envOk := fun id v hv => by rw [hΩ'_env] at hv; exact hV₁.envOk id v hv
                absValOk := fun A' hA' v hv => by
                  rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                  have hg₁_ok : ∀ w ∈ (g₁ B).vals,
                      ValAbsElemGuard allowBot R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb (.refMut ρ₀ .int)).abs (g B) w := by
                    intro w hw; dsimp only [g₁] at hw
                    by_cases hBid : B.absId == A_outer.absId
                    · have hBeq := eq_of_findAbs?_unique hfind_outer huniqOuter hB (beq_iff_eq.mp hBid); subst hBeq
                      simp only [hBid, ↓reduceIte] at hw
                      rcases List.mem_or_eq_of_mem_set hw with hw0 | rfl
                      · rcases hV.absValOk B hB w hw0 with h1 | h2 | hsub
                        · exact .inl h1
                        · exact .inr (.inl h2)
                        · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                            (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) w))
                      · rw [hv_rl'_eq]; exact hcase1_guards.1 (g B) (by rw [hΩ'_abs]; exact List.mem_map_of_mem hB)
                    · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hw
                      rcases hV.absValOk B hB w hw with h1 | h2 | hsub
                      · exact .inl h1
                      · exact .inr (.inl h2)
                      · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                          (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) w))
                  dsimp only [g, g₂] at hv
                  cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                  | none => rw [hft] at hv; exact hg₁_ok v hv
                  | some tp =>
                    rw [hft] at hv; rw [(hg₁_meta B).1] at hft
                    exact (List.mem_append.mp hv).elim (hg₁_ok v) ((hcase1_guards.2 B tp hB hft).1 v)
                absProjOk := fun A' hA' p hp => by
                  rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                  have hB_old_p : ∀ q ∈ B.projs,
                      AbsProjGuard R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb (.refMut ρ₀ .int)).abs (g B) q := by
                    intro q hq; have hq0 := hV.absProjOk B hB q hq
                    cases q with
                    | projBorrows _ _ _ => exact fun n' hn' => let ⟨fl, hf⟩ := hq0 n' hn'; ⟨fl, hblk_lift hB hf⟩
                    | pendingProjBorrows _ _ _ =>
                      exact ⟨hq0.1, fun m' hm' => let ⟨e1, e2, fl, hf⟩ := hq0.2 m' hm'; ⟨e1, e2, fl, hblk_lift hB hf⟩⟩
                    | _ => trivial
                  dsimp only [g, g₂] at hp
                  cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                  | none => rw [hft, (hg₁_meta B).2.1] at hp; exact hB_old_p p hp
                  | some tp =>
                    rw [hft] at hp; rw [(hg₁_meta B).1] at hft
                    have ⟨_, hB_pr, _, _⟩ := hpipe_match hB hft
                    rcases List.mem_append.mp hp with h12 | hpps
                    · refine hB_old_p p ?_
                      rw [hB_pr]; rcases List.mem_append.mp h12 with h1 | h2
                      · exact List.mem_append_left _ (List.mem_append_left _ h1)
                      · exact List.mem_append_right _ h2
                    · exact (hcase1_guards.2 B tp hB hft).2 p hpps
                staticOk := fun A' hA' hs => by
                  rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                  rw [(hg_meta B).2.2] at hs; rw [hg_static_id B hB hs]; exact hV.staticOk B hB hs
                extLoanOk := hpin' }
            | none =>
              rw [hb_ℓ] at hgb_bor
              -- In `A_outer`, `v_rl` MUST be in Branch 3 (`ValAbsSubGuard`)!
              have hsub_rl : ValAbsSubGuard allowBot R Ω.abs A_outer v_rl := by
                rcases hV.absValOk A_outer hA_outer_mem v_rl hv_rl_mem with
                  ⟨_, _, _, rfl, _⟩ | ⟨_, _, m', rfl, hbm', _⟩ | hsub
                · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_loan) with h0 | ⟨δ, vh', h1⟩
                  · rw [h0] at hvh_l; cases hvh_l
                  · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh_l; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_l
                    rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
                    · cases hvh_l
                    · rw [LLBCSharp.Val.lookup_prepend] at hvh_l; cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hvh_l
                · rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h_loan) with h0 | ⟨δ, _, h1⟩
                  · rw [h0] at hvh_l; simp only [LLBCSharp.Val.lookup, Option.some.injEq, LLBCSharp.Val.loanMut.injEq] at hvh_l
                    rw [hvh_l.1, hb_ℓ] at hbm'; cases hbm'
                  · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh_l; cases δ <;> simp [LLBCSharp.Val.lookup] at hvh_l
                · exact hsub
              cases hf_ℓ : R.fwd ℓ with
              | some n =>
                obtain ⟨ℓ_d, j, rfl, hj, hjn, hb_d⟩ := splitValShape_deadLt_inv hV.wf hshape (hgb_bor.1 n hf_ℓ)
                have hvo_eq :
                    (LLBCSharp.splitPendingByTyDag R_all (.loanMut ℓ_d τ_in) τ_in).1 = .loanMut ℓ_d τ_in := by
                  cases τ_in <;> dsimp only [LLBCSharp.splitPendingByTyDag]
                  all_goals try rfl
                  split <;> rfl
                have hg_outer_d : (g A_outer).containsLoanMut ℓ_d = Bool.true := by
                  have hg₁_d : (g₁ A_outer).containsLoanMut ℓ_d = Bool.true := by
                    dsimp only [g₁]; simp only [beq_self_eq_true, ↓reduceIte, LLBCSharp.RegionAbs.containsLoanMut]
                    exact List.any_eq_true.mpr ⟨v_rl', mem_set_self_of_lt hidx_lt v_rl',
                      valUpdate_containsLoanMut_of_new hv_upd hvh_l (by rw [hvo_eq]; simp [LLBCSharp.Val.containsLoanMut])⟩
                  dsimp only [g, g₂]; split
                  · simp only [LLBCSharp.RegionAbs.containsLoanMut] at hg₁_d ⊢; simp [hg₁_d]
                  · exact hg₁_d
                have houter_anc_2 : ∀ q, AbsAnchorLt R q A_outer → AbsAnchorLt R q (g A_outer) := by
                  intro q ⟨i, hi, hiq⟩
                  rcases hi with ⟨l, hc, hr⟩ | hpr_i
                  · by_cases hle : l = ℓ
                    · subst hle; rw [hf_ℓ] at hr; injection hr with hni; subst hni
                      exact ⟨j, .inl ⟨ℓ_d, hg_outer_d, hj⟩, Nat.lt_trans hjn hiq⟩
                    · have hg₁_l : (g₁ A_outer).containsLoanMut l = Bool.true := by
                        dsimp only [g₁]; simp only [beq_self_eq_true, ↓reduceIte, LLBCSharp.RegionAbs.containsLoanMut]
                        exact list_any_set_imp hget_idx (valUpdate_containsLoanMut_of_old_ne hv_upd hvh_l hle) hc
                      refine ⟨i, .inl ⟨l, ?_, hr⟩, hiq⟩
                      dsimp only [g, g₂]; split
                      · simp only [LLBCSharp.RegionAbs.containsLoanMut] at hg₁_l ⊢; simp [hg₁_l]
                      · exact hg₁_l
                  · refine ⟨i, ?_, hiq⟩
                    dsimp only [g, g₂]
                    cases hft : targets.find? (fun x => x.pipeId == (g₁ A_outer).absId) with
                    | none => dsimp only [absInRk]; rw [(hg₁_meta A_outer).2.1]; exact .inr hpr_i
                    | some tp =>
                      rw [(hg₁_meta A_outer).1] at hft
                      have ⟨_, hO_pr, _, _⟩ := hpipe_match hA_outer_mem hft
                      rcases hpr_i with ⟨s, t, R', hp, hr⟩ | ⟨l, t, R', hp, hr⟩
                      · refine .inr (.inl ⟨s, t, R', List.mem_append_left _ ?_, hr⟩)
                        rw [hO_pr] at hp; rcases List.mem_append.mp hp with h12 | h2
                        · rcases List.mem_append.mp h12 with h1 | hmid
                          · exact List.mem_append_left _ h1
                          · simp at hmid
                        · exact List.mem_append_right _ h2
                      · refine .inr (.inr ⟨l, t, R', List.mem_append_left _ ?_, hr⟩)
                        rw [hO_pr] at hp; rcases List.mem_append.mp hp with h12 | h2
                        · rcases List.mem_append.mp h12 with h1 | hmid
                          · exact List.mem_append_left _ h1
                          · simp at hmid
                        · exact List.mem_append_right _ h2
                have hblk_lift := @hg_blk_of_outer houter_anc_2
                have hsub_rl' : ValAbsSubGuard allowBot R Ω.abs A_outer v_rl' :=
                  (valAbsSubGuard_lens v_rl hsub_rl hvh_l).2 _ v_rl' hv_upd
                    (by rw [hvo_eq]; exact hb_d)
                    (fun n' ⟨m', hm', hlt'⟩ => by
                      simp only [valDeadRk, hf_ℓ, Option.some.injEq] at hm'; subst hm'
                      exact ⟨j, by rw [hvo_eq]; simp [valDeadRk, hj], Nat.lt_trans hjn hlt'⟩)
                refine .inl {
                  wf := hV.wf, wfCap := (fun h1 => nomatch h1)
                  deadOk := fun x hx => by obtain ⟨vd, hvd, hdk⟩ := hV₁.deadOk x hx; exact ⟨vd, by rw [hΩ'_env]; exact hvd, hdk⟩
                  exDisj := hV.exDisj, exMode := hV.exMode, extMode := hV.extMode
                  envOk := fun id v hv => by rw [hΩ'_env] at hv; exact hV₁.envOk id v hv
                  absValOk := fun A' hA' v hv => by
                    rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                    have hg₁_ok : ∀ w ∈ (g₁ B).vals,
                        ValAbsElemGuard allowBot R (LLBCSharp.updateAbsListMulti Ω₂ targets (.loanMut ℓ_d τ_in) τ_in).abs (g B) w := by
                      intro w hw; dsimp only [g₁] at hw
                      by_cases hBid : B.absId == A_outer.absId
                      · have hBeq := eq_of_findAbs?_unique hfind_outer huniqOuter hB (beq_iff_eq.mp hBid); subst hBeq
                        simp only [hBid, ↓reduceIte] at hw
                        rcases List.mem_or_eq_of_mem_set hw with hw0 | rfl
                        · rcases hV.absValOk B hB w hw0 with h1 | h2 | hsub
                          · exact .inl h1
                          · exact .inr (.inl h2)
                          · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                              (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) w))
                        · exact .inr (.inr (hsub_rl'.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                            (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) _))
                      · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hw
                        rcases hV.absValOk B hB w hw with h1 | h2 | hsub
                        · exact .inl h1
                        · exact .inr (.inl h2)
                        · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                            (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) w))
                    dsimp only [g, g₂] at hv
                    cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                    | none => rw [hft] at hv; exact hg₁_ok v hv
                    | some tp =>
                      rw [hft] at hv
                      rcases List.mem_append.mp hv with hv0 | hpvs
                      · exact hg₁_ok v hv0
                      · cases τ_in with
                        | refMut _ _ =>
                          dsimp only [LLBCSharp.splitPendingByTyDag] at hpvs
                          split at hpvs <;> nomatch hpvs
                        | _ => nomatch hpvs
                  absProjOk := fun A' hA' p hp => by
                    rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                    have hB_old_p : ∀ q ∈ B.projs,
                        AbsProjGuard R (LLBCSharp.updateAbsListMulti Ω₂ targets (.loanMut ℓ_d τ_in) τ_in).abs (g B) q := by
                      intro q hq; have hq0 := hV.absProjOk B hB q hq
                      cases q with
                      | projBorrows _ _ _ => exact fun n' hn' => let ⟨fl, hf⟩ := hq0 n' hn'; ⟨fl, hblk_lift hB hf⟩
                      | pendingProjBorrows _ _ _ =>
                        exact ⟨hq0.1, fun m' hm' => let ⟨e1, e2, fl, hf⟩ := hq0.2 m' hm'; ⟨e1, e2, fl, hblk_lift hB hf⟩⟩
                      | _ => trivial
                    dsimp only [g, g₂] at hp
                    cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                    | none => rw [hft, (hg₁_meta B).2.1] at hp; exact hB_old_p p hp
                    | some tp =>
                      rw [hft] at hp; rw [(hg₁_meta B).1] at hft
                      have ⟨_, hB_pr, _, _⟩ := hpipe_match hB hft
                      rcases List.mem_append.mp hp with h12 | hpps
                      · refine hB_old_p p ?_
                        rw [hB_pr]; rcases List.mem_append.mp h12 with h1 | h2
                        · exact List.mem_append_left _ (List.mem_append_left _ h1)
                        · exact List.mem_append_right _ h2
                      · cases τ_in with
                        | refMut _ _ =>
                          dsimp only [LLBCSharp.splitPendingByTyDag] at hpps
                          split at hpps <;> simp at hpps; subst hpps
                          exact ⟨hflat, fun _ hm' => (nomatch hb_d.symm.trans hm')⟩
                        | _ => nomatch hpps
                  staticOk := fun A' hA' hs => by
                    rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                    rw [(hg_meta B).2.2] at hs; rw [hg_static_id B hB hs]; exact hV.staticOk B hB hs
                  extLoanOk := hpin' }
              | none =>
                have hblk_lift := @hg_blk_of_outer (houter_anc_of_fwd_none hf_ℓ)
                have ⟨hvo_sub, ht_inv⟩ := splitPending_unranked_inv targets hV.wf hshape hflat (hgb_bor.2 hf_ℓ)
                have hsub_rl' : ValAbsSubGuard allowBot R Ω.abs A_outer v_rl' :=
                  (valAbsSubGuard_lens v_rl hsub_rl hvh_l).2 v_outer v_rl' hv_upd
                    (hvo_sub Ω.abs A_outer)
                    (fun _ ⟨_, hm', _⟩ => by simp [valDeadRk, hf_ℓ] at hm')
                refine .inl {
                  wf := hV.wf, wfCap := (fun h1 => nomatch h1)
                  deadOk := fun x hx => by obtain ⟨vd, hvd, hdk⟩ := hV₁.deadOk x hx; exact ⟨vd, by rw [hΩ'_env]; exact hvd, hdk⟩
                  exDisj := hV.exDisj, exMode := hV.exMode, extMode := hV.extMode
                  envOk := fun id v hv => by rw [hΩ'_env] at hv; exact hV₁.envOk id v hv
                  absValOk := fun A' hA' v hv => by
                    rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                    have hg₁_ok : ∀ w ∈ (g₁ B).vals,
                        ValAbsElemGuard allowBot R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).abs (g B) w := by
                      intro w hw; dsimp only [g₁] at hw
                      by_cases hBid : B.absId == A_outer.absId
                      · have hBeq := eq_of_findAbs?_unique hfind_outer huniqOuter hB (beq_iff_eq.mp hBid); subst hBeq
                        simp only [hBid, ↓reduceIte] at hw
                        rcases List.mem_or_eq_of_mem_set hw with hw0 | rfl
                        · rcases hV.absValOk B hB w hw0 with h1 | h2 | hsub
                          · exact .inl h1
                          · exact .inr (.inl h2)
                          · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                              (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) w))
                        · exact .inr (.inr (hsub_rl'.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                            (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) _))
                      · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hw
                        rcases hV.absValOk B hB w hw with h1 | h2 | hsub
                        · exact .inl h1
                        · exact .inr (.inl h2)
                        · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
                            (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl, hf⟩ => ⟨fl, hblk_lift hB hf⟩⟩) w))
                    dsimp only [g, g₂] at hv
                    cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                    | none => rw [hft] at hv; exact hg₁_ok v hv
                    | some tp =>
                      rw [hft] at hv; rw [(hg₁_meta B).1] at hft
                      have ⟨htp, _, hB_w, _⟩ := hpipe_match hB hft
                      rcases List.mem_append.mp hv with hv0 | hpvs
                      · exact hg₁_ok v hv0
                      · rcases (ht_inv tp htp).1 v hpvs with ⟨_, _, rfl⟩ | ⟨ℓ', τ', rfl, hb', hf_or⟩
                        · exact .inr (.inr trivial)
                        · rcases hf_or with hf' | ⟨k', ℓ_d, j', hf', hj', hlt', hvo_d⟩
                          · exact .inr (.inr ⟨hb', fun _ hn' => (nomatch hf'.symm.trans hn'), trivial⟩)
                          · refine .inr (.inr ⟨hb', fun n' hn' => ?_, trivial⟩)
                            rw [hf'] at hn'; injection hn' with hnk'; subst hnk'
                            have hg_outer_d : (g A_outer).containsLoanMut ℓ_d = Bool.true := by
                              have hg₁_d : (g₁ A_outer).containsLoanMut ℓ_d = Bool.true := by
                                dsimp only [g₁]; simp only [beq_self_eq_true, ↓reduceIte, LLBCSharp.RegionAbs.containsLoanMut]
                                exact List.any_eq_true.mpr ⟨v_rl', mem_set_self_of_lt hidx_lt v_rl',
                                  valUpdate_containsLoanMut_of_new hv_upd hvh_l hvo_d⟩
                              dsimp only [g, g₂]; split
                              · simp only [LLBCSharp.RegionAbs.containsLoanMut] at hg₁_d ⊢; simp [hg₁_d]
                              · exact hg₁_d
                            refine .inr ⟨1, .inr ⟨g A_outer,
                              by rw [hΩ'_abs]; exact List.mem_map_of_mem hA_outer_mem,
                              by dsimp only; rw [(hg_meta B).2.1, (hg_meta A_outer).1]; exact List.contains_iff_mem.mp hB_w,
                              ⟨j', .inl ⟨ℓ_d, hg_outer_d, hj'⟩, hlt'⟩⟩⟩
                  absProjOk := fun A' hA' p hp => by
                    rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                    have hB_old_p : ∀ q ∈ B.projs,
                        AbsProjGuard R (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).abs (g B) q := by
                      intro q hq; have hq0 := hV.absProjOk B hB q hq
                      cases q with
                      | projBorrows _ _ _ => exact fun n' hn' => let ⟨fl, hf⟩ := hq0 n' hn'; ⟨fl, hblk_lift hB hf⟩
                      | pendingProjBorrows _ _ _ =>
                        exact ⟨hq0.1, fun m' hm' => let ⟨e1, e2, fl, hf⟩ := hq0.2 m' hm'; ⟨e1, e2, fl, hblk_lift hB hf⟩⟩
                      | _ => trivial
                    dsimp only [g, g₂] at hp
                    cases hft : targets.find? (fun x => x.pipeId == (g₁ B).absId) with
                    | none => rw [hft, (hg₁_meta B).2.1] at hp; exact hB_old_p p hp
                    | some tp =>
                      rw [hft] at hp; rw [(hg₁_meta B).1] at hft
                      have ⟨htp, hB_pr, _, _⟩ := hpipe_match hB hft
                      rcases List.mem_append.mp hp with h12 | hpps
                      · refine hB_old_p p ?_
                        rw [hB_pr]; rcases List.mem_append.mp h12 with h1 | h2
                        · exact List.mem_append_left _ (List.mem_append_left _ h1)
                        · exact List.mem_append_right _ h2
                      · rcases (ht_inv tp htp).2 p hpps with ⟨_, _, rfl, hs'⟩ | ⟨_, _, rfl, hfm', hb'⟩
                        · exact fun _ hn' => (nomatch hs'.symm.trans hn')
                        · exact ⟨hfm', fun _ hm' => (nomatch hb'.symm.trans hm')⟩
                  staticOk := fun A' hA' hs => by
                    rw [hΩ'_abs] at hA'; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
                    rw [(hg_meta B).2.2] at hs; rw [hg_static_id B hB hs]; exact hV.staticOk B hB hs
                  extLoanOk := hpin' }

theorem ValidBipolarRank.of_splitPendingMutBorrow {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω₁ Ω₂ : SState} {h_loan h_borrow : SHole}
    {pipeId : LLBCSharp.AbsId} {A_pipe : SAbs}
    {ℓ : SLoan} {τ_in : STy} {v_gb : SVal} {R_reg : List LLBCSharp.RegionVar}
    {pre_p suf_p : List SProj}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hsplitOK : LLBCSharp.SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hwaitsPipe : (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R
      ((Ω₂.updateAbs pipeId
          (A_pipe.vals ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.1)
          (pre_p ++ suf_p ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
        pipeId (A_pipe.noPureShr || !LLBCSharp.noShrPipeSymB R_reg v_gb)) ∨
    (∃ y, ex = some y ∧ DeadVar y
      ((Ω₂.updateAbs pipeId
          (A_pipe.vals ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.1)
          (pre_p ++ suf_p ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
        pipeId (A_pipe.noPureShr || !LLBCSharp.noShrPipeSymB R_reg v_gb))) := by
  let t : LLBCSharp.SplitPendingTarget := ⟨pipeId, R_reg, pre_p, suf_p⟩
  have hshape : SplitValShape v_gb τ_in := splitValShape_of_argOK R_reg hsplitOK
  have hsplit_eq : LLBCSharp.splitPendingByTy R_reg v_gb τ_in = LLBCSharp.splitPendingByTyDag R_reg v_gb τ_in :=
    splitPendingByTy_eq_dag_of_flatMut R_reg hshape hborTy.2
  have hflatMap : ([t].flatMap LLBCSharp.SplitPendingTarget.R_reg) = R_reg := List.append_nil R_reg
  have hupd₂' : Ω₁.update h_loan
      (LLBCSharp.splitPendingByTyDag ([t].flatMap LLBCSharp.SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂ := by
    rwa [hflatMap, ← hsplit_eq]
  have hstate_eq :
      ((Ω₂.updateAbs pipeId
          (A_pipe.vals ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.1)
          (pre_p ++ suf_p ++ (LLBCSharp.splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
        pipeId (A_pipe.noPureShr || !LLBCSharp.noShrPipeSymB R_reg v_gb)) =
      LLBCSharp.updateAbsListMulti Ω₂ [t] v_gb τ_in := by
    rw [hsplit_eq]
    cases Ω₂ with | mk env₂ abs₂ =>
    simp only [LLBCSharp.State.updateAbs, LLBCSharp.State.updateAbsNoPureShr,
      LLBCSharp.updateAbsListMulti, List.map_map, Function.comp_def, LLBCSharp.State.mk.injEq, true_and]
    refine List.map_congr_left fun B hB => ?_
    by_cases hBid : B.absId == pipeId
    · have hBeq := eq_of_findAbs?_unique hpipe huniqPipe hB (beq_iff_eq.mp hBid); subst hBeq
      have hBid' : (pipeId == B.absId) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hBid).symm
      simp [t, List.find?, hBid, hBid']
    · have hBid' : (pipeId == B.absId) = Bool.false :=
        beq_false_of_ne fun he => by simp [he] at hBid
      simp [t, List.find?, hBid, hBid']
  rw [hstate_eq]
  exact hV.of_splitPendingMutBorrowMulti_core (by simp) (by simp)
    hloan hloanAbs hbor hnotInBor hnotInAbs hborTy.1 hupd₁ hupd₂'
    (fun t' ht' => by simp only [List.mem_singleton] at ht'; subst ht'; exact ⟨A_pipe, hpipe, huniqPipe, hpending, hwaitsPipe⟩)
    huniqLoan hshape

theorem ValidBipolarRank.of_reorg {m : LLBCSharp.SymMode} {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω Ω' : SState}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hreorg : LLBCSharp.ReorgCoreI m Ω Ω') :
    (∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' Ω') ∨
    (∃ y, ex = some y ∧ DeadVar y Ω') := by
  induction hreorg generalizing allowBot deadVar ex extLoan R with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ _ hplain_abs huniq hty _ _ _ =>
    exact (hV.of_endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hplain_abs huniq hty).imp_left
      fun hV' => ⟨R, hV'⟩
  | @endSharedReservedBorrow _ _ h _ ℓ v _ hlook hv hnotInBor hnotInAbs _ hupd =>
    obtain ⟨τ_b, hv_or⟩ := hv
    have hnd : valDeadRk allowBot R.fwd v = none := by rcases hv_or with rfl | rfl <;> rfl
    rcases hV.of_env_clear_to_bot hlook hnotInBor hnotInAbs hnd hupd with
      ⟨y, hy, _, hget', habs'⟩ | ⟨_, _, hV₁⟩
    · exact .inr ⟨y, hy, hV.deadVar_of_same_abs hget' habs'⟩
    · refine .inl ⟨R, hV₁.restoreExt hV.extMode fun ℓ_ext hext => ?_⟩
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      exact ⟨hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl rfl
        (by rcases hv_or with rfl | rfl <;> exact fun h => nomatch h), hfs⟩
  | endSharedLoan hlook _ hupd _ huniq _ _ =>
    refine .inl ⟨R, hV.of_hole_update_same_rank hlook hupd huniq (.inr fun _ => .refl _)
      (fun _ _ hc => hc) id (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ _ _ hs => hs) (fun _ h => nomatch h)
      (fun _ _ _ h => by rcases h with h | h <;> cases h)
      (fun _ _ _ => rfl) id
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
        exact ⟨Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hlook hc),
          Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hlook (by simp [LLBCSharp.Val.containsLoanShr, hc])),
          id⟩)
      (fun _ h => h)⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid _ hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ hty =>
    obtain ⟨R', hV', _⟩ := hV.of_activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hty
    exact .inl ⟨R', hV'⟩
  | expandPair _ hlook _ _ _ hupd huniq =>
    refine .inl ⟨R, hV.of_hole_update_same_rank hlook hupd huniq (.inr fun _ => .refl _)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr] at hk)
      (fun _ => ⟨trivial, trivial⟩) (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun _ h => nomatch h)
      (fun _ _ _ h => by rcases h with h | h <;> cases h)
      (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => ⟨rfl, rfl, fun h => nomatch h⟩) (fun _ _ => rfl)⟩
  | expandSymPair _ hlook hfresh₀ hfresh₁ _ hupd huniq _ =>
    exact .inl (hV.of_expandSymPair hlook hfresh₀ hfresh₁ hupd huniq)
  | expandSymRefMut _ hlook _ hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs _ _ hnotAbs =>
    exact .inl (hV.of_expandSymRefMut hlook hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs hnotAbs)
  | expandSymRefMutNested _ hlook hbor _ _ _ _ hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs _ _ _ hnotAbs =>
    exact .inl (hV.of_expandSymRefMutNested hlook hbor hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hprojs hnotAbs)
  | expandSymRef _ hlook _ _ hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn _ =>
    exact .inl (hV.of_expandSymRef hlook hfreshLoan hfreshSym₀ hupd huniq howner huniqOwner hhasOwn)
  | @endAbstraction _ _ _ A _ _ _ _ hA hnoLoans hwaits _ hrel hrelProjs huniq _ =>
    obtain ⟨R', hV', _⟩ := hV.of_endAbstractionNested_core hA huniq hnoLoans hwaits
      (releaseAbsValsNested_of_releaseAbsValsI A.projs hrel) hrelProjs
    exact .inl ⟨R', hV'⟩
  | endAbstractionNested _ hA hnoLoans hwaits hrel hrelProjs huniq _ =>
    obtain ⟨R', _, hV'⟩ := hV.of_endAbstractionNested_core hA huniq hnoLoans hwaits hrel hrelProjs
    exact .inl ⟨R', hV'⟩
  | splitPendingMutBorrow hloan hloanAbs hbor hnotInBor hnotInAbs hborTy _ hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK _ hwaitsPipe =>
    exact (hV.of_splitPendingMutBorrow hloan hloanAbs hbor hnotInBor hnotInAbs hborTy
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hwaitsPipe).imp_left fun hV' => ⟨R, hV'⟩
  | splitPendingMutBorrowMulti hne hnd _ hloan hloanAbs hbor hnotInBor hnotInAbs hborTy _ hupd₁ hupd₂ hpipes huniqLoan hsplitOK _ _ _ =>
    exact (hV.of_splitPendingMutBorrowMulti_core hne hnd hloan hloanAbs hbor hnotInBor hnotInAbs hborTy.1
      hupd₁ hupd₂ hpipes huniqLoan (splitValShape_of_argOKDag _ hsplitOK)).imp_left fun hV' => ⟨R, hV'⟩
  | @dropStaticMut _ _ h_bor ℓ v_plain A τ hlook hnotInBor hnotInAbs hplain hA hstatic hloan _ _ hupd =>
    rcases hV.of_env_clear_to_bot hlook hnotInBor hnotInAbs rfl hupd with
      ⟨y, hy, _, hget', habs'⟩ | ⟨_, _, hV₁⟩
    · exact .inr ⟨y, hy, hV.deadVar_of_same_abs hget' habs'⟩
    · refine .inl ⟨R, hV₁.restoreExt hV.extMode fun ℓ_ext hext => ?_⟩
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      have hℓ_none := (hV.staticOk A hA hstatic).1 ℓ
        (List.any_eq_true.mpr ⟨.loanMut ℓ τ, hloan, by simp [LLBCSharp.Val.containsLoanMut]⟩)
      have hne : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne fun he => by rw [he, hℓ_none.2] at hfs; cases hfs
      exact ⟨hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl rfl
        (fun hc => by simp [LLBCSharp.Val.containsBorrowMut, hne, containsBorrowMut_false_of_isPlainVal ℓ_ext hplain] at hc), hfs⟩
  | dropStaticLoanMut hA hstatic hvals _ _ huniq =>
    exact .inl ⟨R, hV.of_dropStaticLoanMut hA hstatic hvals huniq⟩
  | freezeStatic hlook hnotInBor hnotInAbs hplainTy hupd _ hA hstatic hvals _ _ huniq _ _ =>
    exact (hV.of_freezeStatic hlook hnotInBor hnotInAbs hplainTy hupd hA hstatic hvals huniq).imp_left
      fun hV' => ⟨R, hV'⟩
  | clearStaticAbs hA _ hempty hwaits _ huniq =>
    refine .inl ⟨R, hV.of_removeAbs_inactive hA huniq hwaits
      (fun _ h => by
        rcases h with ⟨_, hc, _⟩ | ⟨_, _, _, hp, _⟩ | ⟨_, _, _, hp, _⟩
        · simp [LLBCSharp.RegionAbs.containsLoanMut, hempty.1] at hc
        · simp [hempty.2] at hp
        · simp [hempty.2] at hp)
      (fun _ _ => by simp [LLBCSharp.RegionAbs.containsBorrowMut, hempty.1])⟩
  | seq _ _ ih₁ ih₂ =>
    rcases ih₁ hV with ⟨R₁, hV₁⟩ | ⟨y, hy, ⟨R₁, hVd₁⟩⟩
    · exact ih₂ hV₁
    · rcases ih₂ hVd₁ with ⟨R₂, hVd₂⟩ | ⟨_, hnone, _⟩
      · exact .inr ⟨y, hy, ⟨R₂, hVd₂⟩⟩
      · cases hnone
  | none => exact .inl ⟨R, hV⟩


end LeanDev.LLBC.PanicUnwind.RejectEngine
