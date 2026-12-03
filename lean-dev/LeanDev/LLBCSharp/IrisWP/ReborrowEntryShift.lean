import LeanDev.LLBCSharp.IrisWP.ReborrowPayloadShift

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

section EntryShift

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem rblg_shift_node_counts {v_r w : Val} {vh : ValHole} {ℓ₁ : Loan}
    (hlook : v_r.lookup vh = some (.loanShr ℓ₁ w)) (hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1) :
    ℓ₁ ∉ w.allLoansShr ∧
    ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ w.allLoansShr) → ¬ ((Val.loanShr ℓ₁ w).countLoanShr ℓ < v_r.countLoanShr ℓ) := by
  have hle : ∀ ℓ, (Val.loanShr ℓ₁ w).countLoanShr ℓ ≤ v_r.countLoanShr ℓ := fun ℓ =>
    val_lookup_countLoanShr_le hlook
  refine ⟨fun hm => ?_, fun ℓ hℓ hlt => ?_⟩
  · have h1 := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    have h2 := hle ℓ₁; have h3 := hcnt ℓ₁
    simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at h2
    omega
  · have h1 : 1 ≤ (Val.loanShr ℓ₁ w).countLoanShr ℓ := by
      rcases hℓ with rfl | hm
      · simp [Val.countLoanShr]
      · have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
        simp only [Val.countLoanShr]; split <;> omega
    have := hcnt ℓ; omega

theorem rblg_entry_shift {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v_r w : Val} {vh : ValHole} {ℓ₁ : Loan}
    (hlook : v_r.lookup vh = some (.loanShr ℓ₁ w)) (hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1)
    (hnd : w.allLoansShr.Nodup) (X : FracMap)
    (hX : ∀ ℓ ∈ w.allLoansShr, ∀ x, X ℓ = some x →
      ∃ g, LE id ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id v_r ⊢
      ∃ q : PosFrac, ⌜LE id ℓ₁ = some q.toShrFrac⌝ ∗
        OwnIdEntry γt L S S_sym ρ uMap bMap FE (fun id' => if id' == id then
          (fun ℓ => if ℓ = ℓ₁ then some (q.addNFrac (embedLoans X w)).toShrFrac
            else if w.containsLoanShr ℓ = Bool.true
              then nfracToOpt (NFrac.sub (optToNFrac (LE id ℓ)) (optToNFrac (X ℓ)))
              else LE id ℓ)
          else LE id') id v_r := by
  obtain ⟨hℓ₁w, hcnt'⟩ := rblg_shift_node_counts hlook hcnt
  have hupd : v_r.update vh (.loanShr ℓ₁ w) = some v_r := Val.update_self_of_lookup hlook
  iintro Hid
  icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  cases hshr : vh.insideSharedValue
  · icases (OwnValLoanFrac.lookup_update_acc hlook hshr) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, %hctx⟩, Hu, Hclose⟩
    dsimp only [OwnValLoanFrac]
    icases Hu with ⟨%q_keep, %q_out, %a, %v_in, %fl_in, %h, #Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    icases (persistent_entails_right (OwnShrPayload.fl_dom (GF := GF) w)) $$ Hpay with ⟨%hdom, Hpay⟩
    have hctx_none : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ w.allLoansShr) → fl_ctx ℓ = none := fun ℓ hℓ => by
      cases hc : fl_ctx ℓ with
      | none => rfl
      | some _ => exact absurd (hctx ℓ (by simp [hc])) (hcnt' ℓ hℓ)
    have hfl_none : ∀ ℓ, ℓ ∉ w.allLoansShr → fl_in ℓ = none := fun ℓ hℓ => by
      cases hc : fl_in ℓ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hc]))) hℓ
    have hLE : ∀ ℓ, LE id ℓ = optQpAdd (optQpAdd (FracMap.single ℓ₁ q_out.toShrFrac ℓ) (fl_in ℓ)) (fl_ctx ℓ) :=
      fun ℓ => by rw [hfl, hflu]; rfl
    have hX' : ∀ ℓ ∈ w.allLoansShr, ∀ x, X ℓ = some x →
        ∃ g, fl_in ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val := fun ℓ hm x hx => by
      have hne1 : ℓ ≠ ℓ₁ := fun he => hℓ₁w (he ▸ hm)
      have hLEℓ : LE id ℓ = fl_in ℓ := by
        rw [hLE ℓ, hctx_none ℓ (.inr hm)]; simp [FracMap.single, hne1]
      rw [← hLEℓ]; exact hX ℓ hm x hx
    icases (OwnShrPayload.shiftIssued (GF := GF) fl_in X w hnd (fun _ _ => rfl) hX') $$ Hpay with
      ⟨%q', %fl_in', ⟨%hqD, %hfl'⟩, Hpay'⟩
    let D : NFrac := embedLoans X w
    have hq1 : (1 : PosFrac) = q' + q_out.addNFrac D := by
      apply Subtype.ext; rw [hq]
      show q_keep.val + q_out.val = q'.val + (q_out.val + D)
      rw [hqD, NFrac.add_assoc, NFrac.add_comm D q_out.val]
    ihave Hw : OwnValLoanFrac (GF := GF) γt L S ρ fb_u
        (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl_in')
        (.loanShr ℓ₁ w) (.loanShr (L ℓ₁) v_in) hu S_sym $$ [Haddr Hpay']
    · dsimp only [OwnValLoanFrac]
      iexists q', q_out.addNFrac D, a, v_in, fl_in'
      isplitl []; · ipureintro; exact ⟨hq1, rfl, hSu, rfl⟩
      isplitl [Haddr]; · iexact Haddr
      · iexact Hpay'
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₁ w) %(.loanShr (L ℓ₁) v_in) %hu %fb_u
      %(FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl_in') %v_r
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    have hhe : hv' = hv := by
      rw [dataValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    have hvle : v_llbc' = v_llbc := by
      rw [← hul, llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    subst hhe; subst hvle
    have hLE1 : LE id ℓ₁ = some q_out.toShrFrac := by
      rw [hLE ℓ₁, hfl_none ℓ₁ hℓ₁w, hctx_none ℓ₁ (.inl rfl)]; simp [FracMap.single]
    have hLE_eq : (fun ℓ => if ℓ = ℓ₁ then some (q_out.addNFrac D).toShrFrac
        else if w.containsLoanShr ℓ = Bool.true
          then nfracToOpt (NFrac.sub (optToNFrac (LE id ℓ)) (optToNFrac (X ℓ)))
          else LE id ℓ) =
        FracMap.add (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl_in') fl_ctx := by
      funext ℓ; rw [FracMap.add_apply, FracMap.add_apply, hfl' ℓ]
      by_cases h1 : ℓ = ℓ₁
      · subst h1
        have hcw : w.containsLoanShr ℓ = Bool.false := by
          cases hc : w.containsLoanShr ℓ with
          | false => rfl | true => exact absurd (Val.mem_allLoansShr_iff.mpr hc) hℓ₁w
        simp [hcw, hctx_none ℓ (.inl rfl), FracMap.single]
      · by_cases hcw : w.containsLoanShr ℓ = Bool.true
        · have hm := Val.mem_allLoansShr_iff.mpr hcw
          have hLEℓ : LE id ℓ = fl_in ℓ := by
            rw [hLE ℓ, hctx_none ℓ (.inr hm)]; simp [FracMap.single, h1]
          simp [h1, hcw, hctx_none ℓ (.inr hm), FracMap.single, hLEℓ]
        · have hfl0 : fl_in ℓ = none := hfl_none ℓ (fun hm => hcw (Val.mem_allLoansShr_iff.mp hm))
          simp [h1, hcw, FracMap.single, hLE ℓ, hfl0]
    iexists q_out
    isplitl []; · ipureintro; exact hLE1
    · iapply (OwnIdEntry_equiv id v_r).mpr
      iexists v_llbc', hv'
      isplitl []; · ipureintro; exact ⟨hvar, hno, hr⟩
      iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hfb, hLE_eq]; iexact Hv'
  · icases (OwnValLoanFrac.lookup_shr_acc hshr hlook) $$ Hv with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, %hctx⟩, Hu, Hclose⟩
    dsimp only [OwnShrPayload]
    icases Hu with ⟨%q_keep, %q_out, %v_in, %fl_in, %h, #Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    icases (persistent_entails_right (OwnShrPayload.fl_dom (GF := GF) w)) $$ Hpay with ⟨%hdom, Hpay⟩
    have hctx_none : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ w.allLoansShr) → fl_ctx ℓ = none := fun ℓ hℓ => by
      cases hc : fl_ctx ℓ with
      | none => rfl
      | some _ => exact absurd (hctx ℓ (by simp [hc])) (hcnt' ℓ hℓ)
    have hfl_none : ∀ ℓ, ℓ ∉ w.allLoansShr → fl_in ℓ = none := fun ℓ hℓ => by
      cases hc : fl_in ℓ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hc]))) hℓ
    have hLE : ∀ ℓ, LE id ℓ = optQpAdd (optQpAdd (FracMap.single ℓ₁ q_out.toShrFrac ℓ) (fl_in ℓ)) (fl_ctx ℓ) :=
      fun ℓ => by rw [hfl, hflu]; rfl
    have hX' : ∀ ℓ ∈ w.allLoansShr, ∀ x, X ℓ = some x →
        ∃ g, fl_in ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val := fun ℓ hm x hx => by
      have hne1 : ℓ ≠ ℓ₁ := fun he => hℓ₁w (he ▸ hm)
      have hLEℓ : LE id ℓ = fl_in ℓ := by
        rw [hLE ℓ, hctx_none ℓ (.inr hm)]; simp [FracMap.single, hne1]
      rw [← hLEℓ]; exact hX ℓ hm x hx
    icases (OwnShrPayload.shiftIssued (GF := GF) fl_in X w hnd (fun _ _ => rfl) hX') $$ Hpay with
      ⟨%q', %fl_in', ⟨%hqD, %hfl'⟩, Hpay'⟩
    let D : NFrac := embedLoans X w
    have hqu : q_u = q' + q_out.addNFrac D := by
      apply Subtype.ext; rw [hq]
      show q_keep.val + q_out.val = q'.val + (q_out.val + D)
      rw [hqD, NFrac.add_assoc, NFrac.add_comm D q_out.val]
    ihave Hw : OwnShrPayload (GF := GF) γt L S ρ q_u a_u fb_u
        (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl_in')
        (.loanShr ℓ₁ w) (.loanShr (L ℓ₁) v_in) hu S_sym $$ [Haddr Hpay']
    · dsimp only [OwnShrPayload]
      iexists q', q_out.addNFrac D, v_in, fl_in'
      isplitl []; · ipureintro; exact ⟨hqu, rfl, hSu, rfl⟩
      isplitl [Haddr]; · iexact Haddr
      · iexact Hpay'
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₁ w) %(.loanShr (L ℓ₁) v_in) %fb_u
      %(FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl_in') %v_r
      %⟨hupd, by rw [hul], by rw [hul], fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %h', Hv'⟩
    obtain ⟨hvl', -, -⟩ := h'
    have hvle : v_llbc' = v_llbc := by
      rw [← hul, llbcVal_update_self_of_lookup hvl] at hvl'; exact (Option.some.inj hvl').symm
    subst hvle
    have hLE1 : LE id ℓ₁ = some q_out.toShrFrac := by
      rw [hLE ℓ₁, hfl_none ℓ₁ hℓ₁w, hctx_none ℓ₁ (.inl rfl)]; simp [FracMap.single]
    have hLE_eq : (fun ℓ => if ℓ = ℓ₁ then some (q_out.addNFrac D).toShrFrac
        else if w.containsLoanShr ℓ = Bool.true
          then nfracToOpt (NFrac.sub (optToNFrac (LE id ℓ)) (optToNFrac (X ℓ)))
          else LE id ℓ) =
        FracMap.add (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl_in') fl_ctx := by
      funext ℓ; rw [FracMap.add_apply, FracMap.add_apply, hfl' ℓ]
      by_cases h1 : ℓ = ℓ₁
      · subst h1
        have hcw : w.containsLoanShr ℓ = Bool.false := by
          cases hc : w.containsLoanShr ℓ with
          | false => rfl | true => exact absurd (Val.mem_allLoansShr_iff.mpr hc) hℓ₁w
        simp [hcw, hctx_none ℓ (.inl rfl), FracMap.single]
      · by_cases hcw : w.containsLoanShr ℓ = Bool.true
        · have hm := Val.mem_allLoansShr_iff.mpr hcw
          have hLEℓ : LE id ℓ = fl_in ℓ := by
            rw [hLE ℓ, hctx_none ℓ (.inr hm)]; simp [FracMap.single, h1]
          simp [h1, hcw, hctx_none ℓ (.inr hm), FracMap.single, hLEℓ]
        · have hfl0 : fl_in ℓ = none := hfl_none ℓ (fun hm => hcw (Val.mem_allLoansShr_iff.mp hm))
          simp [h1, hcw, FracMap.single, hLE ℓ, hfl0]
    iexists q_out
    isplitl []; · ipureintro; exact hLE1
    · iapply (OwnIdEntry_equiv id v_r).mpr
      iexists v_llbc', hv
      isplitl []; · ipureintro; exact ⟨hvar, hno, hr⟩
      iframe Hpt; simp only [beq_self_eq_true, ↓reduceIte]
      rw [hfb, hLE_eq]; iexact Hv'

end EntryShift

end LeanDev.LLBCSharp.IrisWP
