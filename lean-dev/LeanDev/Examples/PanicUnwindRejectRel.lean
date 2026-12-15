import LeanDev.Examples.PanicUnwindRejectReorg

/-!
# Pure Symbolic Borrow-Checker Rejection Engine — `StateRelITree` Preservation (`PanicUnwindRejectRel.lean`)
-/

namespace LeanDev.LLBC.PanicUnwind.RejectEngine

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp LeanDev.LLBCSharp.IrisWP LeanDev.LLBC.PanicUnwindLib
open LeanDev.UnsafeAutomation _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! #### Stage B3-1: `StateRelITree` Preservation Helpers -/

theorem ValidBipolarRank.congr_setSym_fresh {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω : SState} {σ : SSymId} {n : Nat}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hfresh : Ω.FreshSym σ) (hpos : 0 < n) (hle : n ≤ R.bound) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 (R.setSym σ n) Ω :=
  hV.congr (RankCtx.setSym_wf hV.wf hpos hle) (fun h => nomatch h)
    (fun id v hv => ⟨fun _ _ => ⟨rfl, rfl⟩, fun σ' hc => by
      have hne : (σ' == σ) = Bool.false := beq_false_of_ne fun he => hfresh (.inl ⟨id, v, hv, he ▸ hc⟩)
      dsimp only [RankCtx.setSym]; rw [hne]; rfl⟩)
    (fun A hA => ⟨fun _ _ => ⟨rfl, rfl⟩, fun σ' hc => by
      have hne : (σ' == σ) = Bool.false := beq_false_of_ne fun he => hfresh (.inr ⟨A, hA, he ▸ hc⟩)
      dsimp only [RankCtx.setSym]; rw [hne]; rfl⟩)

theorem ValidBipolarRank.of_erase_unnamed {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {R : RankCtx} {Ω : SState} (u : LLBCSharp.Unnamed)
    (hV : ValidBipolarRank allowBot deadVar ex none 0 R Ω) :
    ValidBipolarRank allowBot deadVar ex none 0 R (Ω.erase (.unnamed u)) where
  wf := hV.wf
  wfCap h := nomatch h
  deadOk x hx := by simpa [LLBCSharp.State.erase_apply] using hV.deadOk x hx
  exDisj := hV.exDisj
  exMode := hV.exMode
  extMode := hV.extMode
  envOk id v hv := by
    simp only [LLBCSharp.State.erase_apply] at hv
    by_cases h : id == .unnamed u
    · simp [h] at hv
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hv
      exact hV.envOk id v hv
  absValOk := hV.absValOk
  absProjOk := hV.absProjOk
  staticOk := hV.staticOk
  extLoanOk _ h := nomatch h

theorem ValidBipolarRank.of_pushAbsList_noExt {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {R : RankCtx} {Ω : SState} {As : List SAbs}
    (hV : ValidBipolarRank allowBot deadVar ex none 0 R Ω)
    (hvals : ∀ A ∈ As, ∀ v ∈ A.vals, ValAbsElemGuard allowBot R (Ω.pushAbsList As).abs A v)
    (hprojs : ∀ A ∈ As, ∀ p ∈ A.projs, AbsProjGuard R (Ω.pushAbsList As).abs A p)
    (hstat : ∀ A ∈ As, A.isStatic = Bool.true → StaticAbsUnranked R A) :
    ValidBipolarRank allowBot deadVar ex none 0 R (Ω.pushAbsList As) := by
  have hsub_abs : ∀ B ∈ Ω.abs, B ∈ (Ω.pushAbsList As).abs := fun _ hB => List.mem_append_left As hB
  refine {
    wf := hV.wf, wfCap := (fun h => nomatch h), deadOk := hV.deadOk, exDisj := hV.exDisj,
    exMode := hV.exMode, extMode := hV.extMode, envOk := hV.envOk
    absValOk := fun A hA v hv => by
      rcases List.mem_append.mp hA with hA₀ | hAs
      · rcases hV.absValOk A hA₀ v hv with h1 | h2 | hsub
        · exact .inl h1
        · exact .inr (.inl h2)
        · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
            (fun _ _ n hn => ⟨n, hn, id, fun ⟨fl, hf⟩ => ⟨fl, hf.mono_sublist hsub_abs⟩⟩) v))
      · exact hvals A hAs v hv
    absProjOk := fun A hA p hp => by
      rcases List.mem_append.mp hA with hA₀ | hAs
      · have hp0 := hV.absProjOk A hA₀ p hp
        cases p with
        | projBorrows _ _ _ => exact fun n hn => let ⟨fl, hf⟩ := hp0 n hn; ⟨fl, hf.mono_sublist hsub_abs⟩
        | pendingProjBorrows _ _ _ =>
          exact ⟨hp0.1, fun m hm => let ⟨e1, e2, fl, hf⟩ := hp0.2 m hm; ⟨e1, e2, fl, hf.mono_sublist hsub_abs⟩⟩
        | _ => trivial
      · exact hprojs A hAs p hp
    staticOk := fun A hA hs => (List.mem_append.mp hA).elim (fun h0 => hV.staticOk A h0 hs) (fun h1 => hstat A h1 hs)
    extLoanOk := fun _ h => nomatch h }

theorem ValidBipolarRank.of_pushAbs {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω : SState} {A : SAbs}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω)
    (hvals : ∀ v ∈ A.vals, ValAbsElemGuard allowBot R (Ω.pushAbs A).abs A v)
    (hprojs : ∀ p ∈ A.projs, AbsProjGuard R (Ω.pushAbs A).abs A p)
    (hstat : A.isStatic = Bool.true → StaticAbsUnranked R A)
    (hextA : ∀ ℓ_ext, extLoan = some ℓ_ext →
      A.containsLoanMut ℓ_ext = Bool.false ∧ A.containsLoanShr ℓ_ext = Bool.false) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R (Ω.pushAbs A) := by
  refine (hV.dropExt.of_pushAbsList_noExt (As := [A])
    (fun B hB => by simp only [List.mem_singleton] at hB; exact hB ▸ hvals)
    (fun B hB => by simp only [List.mem_singleton] at hB; exact hB ▸ hprojs)
    (fun B hB => by simp only [List.mem_singleton] at hB; exact hB ▸ hstat)).restoreExt hV.extMode ?_
  intro ℓ_ext hext
  obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
  obtain ⟨hnlm, hnls⟩ := hextA ℓ_ext hext
  refine ⟨⟨fun hc => ?_, fun hc => ?_, hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨B, List.mem_append_left [A] hB, hm⟩⟩, hfs⟩
  · rcases hc with h | ⟨B, hB, hm⟩
    · exact hpin.1 (.inl h)
    · rcases List.mem_append.mp hB with hB₀ | hBA
      · exact hpin.1 (.inr ⟨B, hB₀, hm⟩)
      · simp only [List.mem_singleton] at hBA; rw [hBA, hnlm] at hm; cases hm
  · rcases hc with h | ⟨B, hB, hm⟩
    · exact hpin.2.1 (.inl h)
    · rcases List.mem_append.mp hB with hB₀ | hBA
      · exact hpin.2.1 (.inr ⟨B, hB₀, hm⟩)
      · simp only [List.mem_singleton] at hBA; rw [hBA, hnls] at hm; cases hm

theorem ValidBipolarRank.of_substLoan {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω_l : SState} {ℓ_new ℓ_old : SLoan}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω_l)
    (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' (Ω_l.substLoan ℓ_new ℓ_old) := by
  obtain ⟨R, hV, _, _⟩ := hV₀.trim
  let R' : RankCtx := {
    bwd := fun ℓ => if ℓ == ℓ_new then R.bwd ℓ_old else R.bwd ℓ
    fwd := fun ℓ => if ℓ == ℓ_new then R.fwd ℓ_old else R.fwd ℓ
    sym := R.sym
    bound := R.bound }
  have hwf' : R'.wf := by
    refine ⟨fun ℓ hs => ?_, fun ℓ n hn => ?_, fun ℓ n hn => ?_, hV.wf.2.2.2⟩
    · dsimp only [R'] at hs ⊢; split at hs <;> simp_all [hV.wf.1]
    · dsimp only [R'] at hn; split at hn <;> exact hV.wf.2.1 _ n hn
    · dsimp only [R'] at hn; split at hn <;> exact hV.wf.2.2.1 _ n hn
  have hren_eq : ∀ {ℓ : SLoan}, ℓ ≠ ℓ_new →
      R'.bwd (if ℓ == ℓ_old then ℓ_new else ℓ) = R.bwd ℓ ∧
      R'.fwd (if ℓ == ℓ_old then ℓ_new else ℓ) = R.fwd ℓ := by
    intro ℓ hne; dsimp only [R']
    by_cases h : ℓ == ℓ_old
    · have heq := beq_iff_eq.mp h; subst heq; simp
    · have hne' : (ℓ == ℓ_new) = Bool.false := beq_false_of_ne hne
      simp [h, hne']
  have hpeel_sl : ∀ w : SVal, peelLoanShr (w.substLoan ℓ_new ℓ_old) = (peelLoanShr w).substLoan ℓ_new ℓ_old := by
    intro w; induction w with
    | loanShr _ _ ih => exact ih
    | _ => rfl
  have hdead_sl : ∀ {w : SVal}, w.containsLoan ℓ_new = Bool.false →
      valDeadRk allowBot R'.fwd (w.substLoan ℓ_new ℓ_old) = valDeadRk allowBot R.fwd w := by
    intro w hnl; cases w with
    | loanMut ℓ _ =>
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl
      exact (hren_eq hne).2
    | _ => rfl
  have hcar_sl : ∀ {w : SVal}, w.containsLoan ℓ_new = Bool.false →
      valCarrierRk R' (w.substLoan ℓ_new ℓ_old) = valCarrierRk R w := by
    intro w hnl
    have hnl_p : (peelLoanShr w).containsLoan ℓ_new = Bool.false := by
      induction w with
      | loanShr _ _ ih => exact ih (by simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at hnl; exact hnl.2)
      | _ => exact hnl
    dsimp only [valCarrierRk]; rw [hpeel_sl]
    cases hp : peelLoanShr w <;> rw [hp] at hnl_p <;> dsimp only [LLBCSharp.Val.substLoan]
    · rename_i ℓ _
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl_p
      rw [(hren_eq hne).1]
    · rename_i ℓ _
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl_p
      rw [LLBCSharp.Val.ty_substLoan, (hren_eq hne).2]
  have hbip_sl : ∀ (w : SVal), w.containsLoan ℓ_new = Bool.false →
      (ValBipolarGuard allowBot R w → ValBipolarGuard allowBot R' (w.substLoan ℓ_new ℓ_old)) ∧
      (ValCarrierInnerGuard allowBot R w → ValCarrierInnerGuard allowBot R' (w.substLoan ℓ_new ℓ_old)) := by
    intro w; induction w with
    | borrowMut ℓ u ih =>
      intro hnl
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at hnl
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp at hnl
      have ⟨hb_e, hf_e⟩ := hren_eq hne
      have ihu := ih hnl.2
      refine ⟨fun hg => ?_, fun ⟨hb, hgu⟩ => ⟨by rwa [hb_e], ihu.1 hgu⟩⟩
      dsimp only [LLBCSharp.Val.substLoan, ValBipolarGuard] at hg ⊢
      rw [hb_e, hf_e]
      cases hb : R.bwd ℓ with
      | some m =>
        rw [hb] at hg; obtain ⟨hf, ⟨k, hk, hmk⟩, hin⟩ := hg
        exact ⟨hf, ⟨k, by rw [hcar_sl hnl.2]; exact hk, hmk⟩, ihu.2 hin⟩
      | none =>
        rw [hb] at hg
        exact ⟨fun n hn => let ⟨j, hj, hjn⟩ := hg.1 n hn; ⟨j, by rw [hdead_sl hnl.2]; exact hj, hjn⟩,
          fun hf => ihu.1 (hg.2 hf)⟩
    | loanShr _ u ih =>
      intro hnl; simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at hnl; exact ih hnl.2
    | left u _ ih | right u _ ih =>
      intro hnl; exact ⟨(ih hnl).1, fun _ => trivial⟩
    | pair a b iha ihb =>
      intro hnl; simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at hnl
      exact ⟨fun h => ⟨(iha hnl.1).1 h.1, (ihb hnl.2).1 h.2⟩, fun _ => trivial⟩
    | loanMut ℓ _ | borrowRes ℓ _ =>
      intro hnl
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl
      have ⟨hb_e, hf_e⟩ := hren_eq hne
      exact ⟨fun ⟨hb, hf⟩ => ⟨by rwa [hb_e], by rwa [hf_e]⟩, fun _ => trivial⟩
    | symB _ _ => intro _; exact ⟨id, id⟩
    | _ => intro _; exact ⟨fun _ => trivial, fun _ => trivial⟩
  have hnn_sl : ∀ w : SVal, valNoNestedLoanMut (w.substLoan ℓ_new ℓ_old) = valNoNestedLoanMut w := by
    intro w; induction w <;> simp_all [LLBCSharp.Val.substLoan, valNoNestedLoanMut]
  have hlm_sl : ∀ {w : SVal} {ℓ : SLoan}, w.containsLoanMut ℓ = Bool.true →
      (w.substLoan ℓ_new ℓ_old).containsLoanMut (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
    intro w ℓ hc; induction w with
    | loanMut ℓ' _ =>
      simp only [LLBCSharp.Val.containsLoanMut, beq_iff_eq] at hc; subst hc
      simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsLoanMut]
    | borrowMut _ _ ih | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
      simpa [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsLoanMut] using ih hc
    | pair _ _ iha ihb =>
      simp only [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsLoanMut, Bool.or_eq_true] at hc ⊢
      exact hc.imp iha ihb
    | _ => simp [LLBCSharp.Val.containsLoanMut] at hc
  have hbm_sl_ne : ∀ {w : SVal} {ℓ : SLoan}, ℓ ≠ ℓ_old → w.containsBorrowMut ℓ = Bool.true →
      (w.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = Bool.true := by
    intro w ℓ hne hc; induction w with
    | borrowMut ℓ' u ih =>
      rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
      · simp only [beq_iff_eq] at h1; subst h1
        have hf : (ℓ == ℓ_old) = Bool.false := beq_false_of_ne hne
        simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsBorrowMut, hf]
      · simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsBorrowMut, ih h2]
    | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
      simpa [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsBorrowMut] using ih hc
    | pair _ _ iha ihb =>
      rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
      · simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsBorrowMut, iha h1]
      · simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsBorrowMut, ihb h2]
    | _ => simp [LLBCSharp.Val.containsBorrowMut] at hc
  have hin_sl : ∀ {B : SAbs} {n : Nat}, B ∈ Ω_l.abs → absInRk R B n →
      absInRk R' (B.substLoan ℓ_new ℓ_old) n := by
    intro B n hB hin
    rcases hin with ⟨ℓ, hc, hr⟩ | ⟨σ, τ, Rr, hp, hr⟩ | ⟨ℓ, τ, Rr, hp, hr⟩
    · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      have hne : ℓ ≠ ℓ_new := fun he => hfresh (.inr ⟨B, hB, LLBCSharp.RegionAbs.containsLoan_of_containsLoanMut (he ▸ hc)⟩)
      exact .inl ⟨if ℓ == ℓ_old then ℓ_new else ℓ,
        List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hw, hlm_sl hwc⟩, (hren_eq hne).2.trans hr⟩
    · exact .inr (.inl ⟨σ, τ, Rr, List.mem_map_of_mem (f := LLBCSharp.AbsProj.substLoan ℓ_new ℓ_old) hp, hr⟩)
    · have hne : ℓ ≠ ℓ_new := fun he => hfresh (.inr ⟨B, hB,
        Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, he ▸ hp, beq_self_eq_true _⟩))⟩)
      exact .inr (.inr ⟨if ℓ == ℓ_old then ℓ_new else ℓ, τ, Rr,
        List.mem_map_of_mem (f := LLBCSharp.AbsProj.substLoan ℓ_new ℓ_old) hp,
        (hren_eq hne).1.trans hr⟩)
  have hblk_sl : ∀ {B : SAbs} {fl n : Nat}, B ∈ Ω_l.abs →
      AbsBlocked (AbsAnchorLt R) Ω_l.abs fl n B →
      AbsBlocked (AbsAnchorLt R') (Ω_l.substLoan ℓ_new ℓ_old).abs fl n (B.substLoan ℓ_new ℓ_old) :=
    fun hB hb => hb.congr_map (a₂ := AbsAnchorLt R') (f := LLBCSharp.RegionAbs.substLoan ℓ_new ℓ_old)
      (fun D hD ⟨j, hj, hlt⟩ => ⟨j, hin_sl hD hj, hlt⟩) (fun _ _ _ _ hw => hw) hB
  have hsub_sl : ∀ {B : SAbs}, B ∈ Ω_l.abs → ∀ w : SVal, w.containsLoan ℓ_new = Bool.false →
      ValAbsSubGuard allowBot R Ω_l.abs B w →
      ValAbsSubGuard allowBot R' (Ω_l.substLoan ℓ_new ℓ_old).abs (B.substLoan ℓ_new ℓ_old) (w.substLoan ℓ_new ℓ_old) := by
    intro B hB w; induction w with
    | borrowMut ℓ u ih =>
      intro hnl hsub
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at hnl
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp at hnl
      have ⟨hb_e, hf_e⟩ := hren_eq hne
      refine ⟨hb_e.trans hsub.1, fun n hn => ?_, ih hnl.2 hsub.2.2⟩
      exact (hsub.2.1 n (hf_e.symm.trans hn)).imp
        (fun ⟨j, hj, hlt⟩ => ⟨j, (hdead_sl hnl.2).trans hj, hlt⟩)
        (fun ⟨fl, hfb⟩ => ⟨fl, hblk_sl hB hfb⟩)
    | loanMut ℓ _ =>
      intro hnl hsub
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl
      exact (hren_eq hne).1.trans hsub
    | borrowRes ℓ _ =>
      intro hnl hsub
      have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl
      exact ⟨(hren_eq hne).1.trans hsub.1, (hren_eq hne).2.trans hsub.2⟩
    | symB _ _ => intro _ hsub; exact hsub
    | loanShr _ _ ih =>
      intro hnl hsub; simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at hnl; exact ih hnl.2 hsub
    | left _ _ ih | right _ _ ih => intro hnl hsub; exact ih hnl hsub
    | pair _ _ iha ihb =>
      intro hnl hsub; simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_false_iff] at hnl
      exact ⟨iha hnl.1 hsub.1, ihb hnl.2 hsub.2⟩
    | _ => intro _ _; trivial
  refine ⟨R', {
    wf := hwf', wfCap := (fun h => nomatch h), exDisj := hV.exDisj, exMode := hV.exMode, extMode := hV.extMode
    deadOk := fun x hx => by
      obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx
      have hnl : vd.containsLoan ℓ_new = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hfresh (.inl ⟨.var x, vd, hvd, hc⟩)
      exact ⟨vd.substLoan ℓ_new ℓ_old, by simp [hvd], by rw [hdead_sl hnl]; exact hdk⟩
    envOk := fun id v' hv' => by
      simp only [LLBCSharp.State.substLoan_apply, Option.map_eq_some_iff] at hv'
      obtain ⟨v, hv, rfl⟩ := hv'
      have hnl : v.containsLoan ℓ_new = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hfresh (.inl ⟨id, v, hv, hc⟩)
      rcases hV.envOk id v hv with h1 | ⟨hy, ⟨k, hk, hlt⟩, hin⟩ | hg
      · exact .inl h1
      · exact .inr (.inl ⟨hy, ⟨k, by rw [hcar_sl hnl]; exact hk, hlt⟩, (hbip_sl v hnl).2 hin⟩)
      · exact .inr (.inr ((hbip_sl v hnl).1 hg))
    absValOk := fun A' hA' v' hv' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      have hnl : v.containsLoan ℓ_new = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hfresh (.inr ⟨B, hB, Bool.or_eq_true _ _ |>.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, hc⟩))⟩)
      rcases hV.absValOk B hB v hv with ⟨ℓ, τ, m, rfl, hb, hf, hty⟩ | ⟨ℓ, τ, m, rfl, hb, hf, hty⟩ | hsub
      · have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl
        exact .inl ⟨_, τ, m, rfl, (hren_eq hne).1.trans hb, (hren_eq hne).2.trans hf, hty⟩
      · have hne : ℓ ≠ ℓ_new := fun he => by subst he; simp [LLBCSharp.Val.containsLoan] at hnl
        exact .inr (.inl ⟨_, τ, m, rfl, (hren_eq hne).1.trans hb, (hren_eq hne).2.trans hf, hty⟩)
      · exact .inr (.inr (hsub_sl hB v hnl hsub))
    absProjOk := fun A' hA' p' hp' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      have hp0 := hV.absProjOk B hB p hp
      cases p with
      | projBorrows _ _ _ => exact fun n hn => let ⟨fl, hf⟩ := hp0 n hn; ⟨fl, hblk_sl hB hf⟩
      | pendingProjBorrows ℓ τ Rr =>
        have hne : ℓ ≠ ℓ_new := fun he => hfresh (.inr ⟨B, hB,
          Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, he ▸ hp, beq_self_eq_true _⟩))⟩)
        refine ⟨hp0.1, fun m hm => ?_⟩
        obtain ⟨e1, e2, fl, hf⟩ := hp0.2 m ((hren_eq hne).1.symm.trans hm)
        exact ⟨e1, e2, fl, hblk_sl hB hf⟩
      | _ => trivial
    staticOk := fun A' hA' hs => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨hml, hnn, hpr⟩ := hV.staticOk B hB hs
      refine ⟨fun ℓ' hc' => ?_, fun w' hw' => ?_, by simp [LLBCSharp.RegionAbs.substLoan, hpr]⟩
      · obtain ⟨w', hw', hwc'⟩ := List.any_eq_true.mp hc'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
        rcases LLBCSharp.Val.substLoan_containsLoanMut_imp hwc' with ⟨rfl, hcold⟩ | ⟨hne_old, hcw⟩
        · have h0 := hml ℓ_old (List.any_eq_true.mpr ⟨w, hw, hcold⟩)
          dsimp only [R']; simp [h0.1, h0.2]
        · have hne_new : ℓ' ≠ ℓ_new := fun he => hfresh (.inr ⟨B, hB,
            LLBCSharp.RegionAbs.containsLoan_of_containsLoanMut (List.any_eq_true.mpr ⟨w, hw, he ▸ hcw⟩)⟩)
          have h0 := hml ℓ' (List.any_eq_true.mpr ⟨w, hw, hcw⟩)
          have hbf : (ℓ' == ℓ_new) = Bool.false := beq_false_of_ne hne_new
          dsimp only [R']; simp [hbf, h0.1, h0.2]
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; rw [hnn_sl]; exact hnn w hw
    extLoanOk := fun ℓ_ext hext => by
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      have hne_new : ℓ_ext ≠ ℓ_new := fun he => hfresh (LLBCSharp.State.containsLoan_of_containsBorrowMut (he ▸ hpin.2.2))
      have hne_old : ℓ_ext ≠ ℓ_old := fun he => by
        subst he; rcases hvalid with ⟨hlm, _⟩ | ⟨hls, _⟩
        · exact hpin.1 hlm
        · exact hpin.2.1 hls
      have hbf_new : (ℓ_ext == ℓ_new) = Bool.false := beq_false_of_ne hne_new
      refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, by dsimp only [R']; simp [hbf_new, hfs]⟩
      · rcases hc with ⟨id, w', hw', hwc'⟩ | ⟨A', hA', hbc'⟩
        · simp only [LLBCSharp.State.substLoan_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨w, hw, rfl⟩ := hw'
          rcases LLBCSharp.Val.substLoan_containsLoanMut_imp hwc' with ⟨he, _⟩ | ⟨_, hcw⟩
          · exact hne_new he
          · exact hpin.1 (.inl ⟨id, w, hw, hcw⟩)
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
          obtain ⟨w', hw', hwc'⟩ := List.any_eq_true.mp hbc'
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
          rcases LLBCSharp.Val.substLoan_containsLoanMut_imp hwc' with ⟨he, _⟩ | ⟨_, hcw⟩
          · exact hne_new he
          · exact hpin.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, hcw⟩⟩)
      · rcases hc with ⟨id, w', hw', hwc'⟩ | ⟨A', hA', hbc'⟩
        · simp only [LLBCSharp.State.substLoan_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨w, hw, rfl⟩ := hw'
          rcases LLBCSharp.Val.substLoan_containsLoanShr_imp hwc' with ⟨he, _⟩ | ⟨_, hcw⟩
          · exact hne_new he
          · exact hpin.2.1 (.inl ⟨id, w, hw, hcw⟩)
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
          obtain ⟨w', hw', hwc'⟩ := List.any_eq_true.mp hbc'
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
          rcases LLBCSharp.Val.substLoan_containsLoanShr_imp hwc' with ⟨he, _⟩ | ⟨_, hcw⟩
          · exact hne_new he
          · exact hpin.2.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, hcw⟩⟩)
      · rcases hpin.2.2 with ⟨id, w, hw, hwc⟩ | ⟨B, hB, hbc⟩
        · exact .inl ⟨id, w.substLoan ℓ_new ℓ_old, by simp [hw], hbm_sl_ne hne_old hwc⟩
        · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hbc
          exact .inr ⟨B.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hB,
            List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hw, hbm_sl_ne hne_old hwc⟩⟩ }⟩

theorem ValidBipolarRank.of_substSymB {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω_l : SState} {σ_new σ_old : SSymId}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω_l)
    (hfresh : Ω_l.FreshSym σ_new) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' (Ω_l.substSymB σ_new σ_old) := by
  obtain ⟨R, hV, _, _⟩ := hV₀.trim
  let R' : RankCtx := { R with sym := fun σ => if σ == σ_new then R.sym σ_old else R.sym σ }
  have hwf' : R'.wf := ⟨hV.wf.1, hV.wf.2.1, hV.wf.2.2.1, fun σ n hn => by
    dsimp only [R'] at hn; split at hn <;> exact hV.wf.2.2.2 _ n hn⟩
  have hsren_eq : ∀ {σ : SSymId}, σ ≠ σ_new → R'.sym (if σ == σ_old then σ_new else σ) = R.sym σ := by
    intro σ hne; dsimp only [R']
    by_cases h : σ == σ_old
    · have heq := beq_iff_eq.mp h; subst heq; simp
    · have hbf : (σ == σ_new) = Bool.false := beq_false_of_ne hne
      simp [h, hbf]
  have hloans_sb : ∀ (w : SVal) (ℓ : SLoan),
      (w.substSymB σ_new σ_old).containsLoanMut ℓ = w.containsLoanMut ℓ ∧
      (w.substSymB σ_new σ_old).containsLoanShr ℓ = w.containsLoanShr ℓ ∧
      (w.substSymB σ_new σ_old).containsBorrowMut ℓ = w.containsBorrowMut ℓ ∧
      valNoNestedLoanMut (w.substSymB σ_new σ_old) = valNoNestedLoanMut w ∧
      valDeadRk allowBot R'.fwd (w.substSymB σ_new σ_old) = valDeadRk allowBot R.fwd w := by
    intro w ℓ; induction w <;> simp_all [LLBCSharp.Val.substSymB, LLBCSharp.Val.containsLoanMut,
      LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.containsBorrowMut, valNoNestedLoanMut, valDeadRk, R']
  have hpeel_sb : ∀ w : SVal, peelLoanShr (w.substSymB σ_new σ_old) = (peelLoanShr w).substSymB σ_new σ_old := by
    intro w; induction w with | loanShr _ _ ih => exact ih | _ => rfl
  have hcar_sb : ∀ {w : SVal}, w.containsSym σ_new = Bool.false →
      valCarrierRk R' (w.substSymB σ_new σ_old) = valCarrierRk R w := by
    intro w hns
    have hns_p : (peelLoanShr w).containsSym σ_new = Bool.false := by
      induction w with | loanShr _ _ ih => exact ih hns | _ => exact hns
    dsimp only [valCarrierRk]; rw [hpeel_sb]
    cases hp : peelLoanShr w <;> rw [hp] at hns_p <;> dsimp only [LLBCSharp.Val.substSymB] <;> try rfl
    · rw [LLBCSharp.Val.ty_substSymB]
    · rename_i σ _; have hne : σ ≠ σ_new := fun he => by subst he; simp [LLBCSharp.Val.containsSym] at hns_p
      rw [hsren_eq hne]
  have hbip_sb : ∀ (w : SVal), w.containsSym σ_new = Bool.false →
      (ValBipolarGuard allowBot R w → ValBipolarGuard allowBot R' (w.substSymB σ_new σ_old)) ∧
      (ValCarrierInnerGuard allowBot R w → ValCarrierInnerGuard allowBot R' (w.substSymB σ_new σ_old)) := by
    intro w; induction w with
    | borrowMut ℓ u ih =>
      intro hns; have ihu := ih hns
      refine ⟨fun hg => ?_, fun ⟨hb, hgu⟩ => ⟨hb, ihu.1 hgu⟩⟩
      dsimp only [LLBCSharp.Val.substSymB, ValBipolarGuard] at hg ⊢
      cases hb : R.bwd ℓ with
      | some m =>
        rw [hb] at hg; obtain ⟨hf, ⟨k, hk, hmk⟩, hin⟩ := hg
        exact ⟨hf, ⟨k, by rw [hcar_sb (w := u) hns]; exact hk, hmk⟩, ihu.2 hin⟩
      | none =>
        rw [hb] at hg
        exact ⟨fun n hn => let ⟨j, hj, hjn⟩ := hg.1 n hn; ⟨j, by rw [(hloans_sb u 0).2.2.2.2]; exact hj, hjn⟩,
          fun hf => ihu.1 (hg.2 hf)⟩
    | loanShr _ u ih => intro hns; exact ih hns
    | left u _ ih | right u _ ih => intro hns; exact ⟨(ih hns).1, fun _ => trivial⟩
    | pair a b iha ihb =>
      intro hns; simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at hns
      exact ⟨fun h => ⟨(iha hns.1).1 h.1, (ihb hns.2).1 h.2⟩, fun _ => trivial⟩
    | symB σ _ =>
      intro hns
      have hne : σ ≠ σ_new := fun he => by subst he; simp [LLBCSharp.Val.containsSym] at hns
      exact ⟨fun hs => by dsimp only [LLBCSharp.Val.substSymB, ValBipolarGuard] at hs ⊢; rwa [hsren_eq hne], fun _ => trivial⟩
    | loanMut _ _ | borrowRes _ _ => intro _; exact ⟨id, id⟩
    | _ => intro _; exact ⟨fun _ => trivial, fun _ => trivial⟩
  have hin_sb : ∀ {B : SAbs} {n : Nat}, B ∈ Ω_l.abs → absInRk R B n →
      absInRk R' (B.substSymB σ_new σ_old) n := by
    intro B n hB hin
    rcases hin with ⟨ℓ, hc, hr⟩ | ⟨σ, τ, Rr, hp, hr⟩ | ⟨ℓ, τ, Rr, hp, hr⟩
    · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      exact .inl ⟨ℓ, List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hw, by rwa [(hloans_sb w ℓ).1]⟩, hr⟩
    · have hne : σ ≠ σ_new := fun he => hfresh (.inr ⟨B, hB,
        Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, he ▸ hp, beq_self_eq_true _⟩))⟩)
      exact .inr (.inl ⟨if σ == σ_old then σ_new else σ, τ, Rr,
        List.mem_map_of_mem (f := LLBCSharp.AbsProj.substSymB σ_new σ_old) hp,
        (hsren_eq hne).trans hr⟩)
    · exact .inr (.inr ⟨ℓ, τ, Rr,
        List.mem_map_of_mem (f := LLBCSharp.AbsProj.substSymB σ_new σ_old) hp, hr⟩)
  have hblk_sb : ∀ {B : SAbs} {fl n : Nat}, B ∈ Ω_l.abs →
      AbsBlocked (AbsAnchorLt R) Ω_l.abs fl n B →
      AbsBlocked (AbsAnchorLt R') (Ω_l.substSymB σ_new σ_old).abs fl n (B.substSymB σ_new σ_old) :=
    fun hB hb => hb.congr_map (a₂ := AbsAnchorLt R') (f := LLBCSharp.RegionAbs.substSymB σ_new σ_old)
      (fun D hD ⟨j, hj, hlt⟩ => ⟨j, hin_sb hD hj, hlt⟩) (fun _ _ _ _ hw => hw) hB
  have hsub_sb : ∀ {B : SAbs}, B ∈ Ω_l.abs → ∀ w : SVal, w.containsSym σ_new = Bool.false →
      ValAbsSubGuard allowBot R Ω_l.abs B w →
      ValAbsSubGuard allowBot R' (Ω_l.substSymB σ_new σ_old).abs (B.substSymB σ_new σ_old) (w.substSymB σ_new σ_old) := by
    intro B hB w; induction w with
    | borrowMut ℓ u ih =>
      intro hns hsub
      refine ⟨hsub.1, fun n hn => ?_, ih hns hsub.2.2⟩
      exact (hsub.2.1 n hn).imp
        (fun ⟨j, hj, hlt⟩ => ⟨j, (hloans_sb u 0).2.2.2.2.trans hj, hlt⟩)
        (fun ⟨fl, hfb⟩ => ⟨fl, hblk_sb hB hfb⟩)
    | symB σ _ =>
      intro hns hsub
      have hne : σ ≠ σ_new := fun he => by subst he; simp [LLBCSharp.Val.containsSym] at hns
      exact (hsren_eq hne).trans hsub
    | loanMut _ _ | borrowRes _ _ => intro _ hsub; exact hsub
    | loanShr _ _ ih | left _ _ ih | right _ _ ih => intro hns hsub; exact ih hns hsub
    | pair _ _ iha ihb =>
      intro hns hsub; simp only [LLBCSharp.Val.containsSym, Bool.or_eq_false_iff] at hns
      exact ⟨iha hns.1 hsub.1, ihb hns.2 hsub.2⟩
    | _ => intro _ _; trivial
  refine ⟨R', {
    wf := hwf', wfCap := (fun h => nomatch h), exDisj := hV.exDisj, exMode := hV.exMode, extMode := hV.extMode
    deadOk := fun x hx => by
      obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx
      exact ⟨vd.substSymB σ_new σ_old, by simp [hvd], by rw [(hloans_sb vd 0).2.2.2.2]; exact hdk⟩
    envOk := fun id v' hv' => by
      simp only [LLBCSharp.State.substSymB_apply, Option.map_eq_some_iff] at hv'
      obtain ⟨v, hv, rfl⟩ := hv'
      have hns : v.containsSym σ_new = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hfresh (.inl ⟨id, v, hv, hc⟩)
      rcases hV.envOk id v hv with h1 | ⟨hy, ⟨k, hk, hlt⟩, hin⟩ | hg
      · exact .inl h1
      · exact .inr (.inl ⟨hy, ⟨k, by rw [hcar_sb hns]; exact hk, hlt⟩, (hbip_sb v hns).2 hin⟩)
      · exact .inr (.inr ((hbip_sb v hns).1 hg))
    absValOk := fun A' hA' v' hv' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      have hns : v.containsSym σ_new = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hfresh (.inr ⟨B, hB, Bool.or_eq_true _ _ |>.mpr (.inl (List.any_eq_true.mpr ⟨v, hv, hc⟩))⟩)
      rcases hV.absValOk B hB v hv with ⟨ℓ, τ, m, rfl, hb, hf, hty⟩ | ⟨ℓ, τ, m, rfl, hb, hf, hty⟩ | hsub
      · exact .inl ⟨ℓ, τ, m, rfl, hb, hf, hty⟩
      · exact .inr (.inl ⟨ℓ, τ, m, rfl, hb, hf, hty⟩)
      · exact .inr (.inr (hsub_sb hB v hns hsub))
    absProjOk := fun A' hA' p' hp' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
      have hp0 := hV.absProjOk B hB p hp
      cases p with
      | projBorrows σ τ Rr =>
        have hne : σ ≠ σ_new := fun he => hfresh (.inr ⟨B, hB,
          Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_, he ▸ hp, beq_self_eq_true _⟩))⟩)
        intro n hn; obtain ⟨fl, hf⟩ := hp0 n ((hsren_eq hne).symm.trans hn)
        exact ⟨fl, hblk_sb hB hf⟩
      | pendingProjBorrows _ _ _ =>
        exact ⟨hp0.1, fun m hm => let ⟨e1, e2, fl, hf⟩ := hp0.2 m hm; ⟨e1, e2, fl, hblk_sb hB hf⟩⟩
      | _ => trivial
    staticOk := fun A' hA' hs => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      obtain ⟨hml, hnn, hpr⟩ := hV.staticOk B hB hs
      refine ⟨fun ℓ' hc' => hml ℓ' ?_, fun w' hw' => ?_, by simp [LLBCSharp.RegionAbs.substSymB, hpr]⟩
      · obtain ⟨w', hw', hwc'⟩ := List.any_eq_true.mp hc'
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
        exact List.any_eq_true.mpr ⟨w, hw, by rwa [(hloans_sb w ℓ').1] at hwc'⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; rw [(hloans_sb w 0).2.2.2.1]; exact hnn w hw
    extLoanOk := fun ℓ_ext hext => by
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfs⟩
      · rcases hc with ⟨id, w', hw', hwc'⟩ | ⟨A', hA', hbc'⟩
        · simp only [LLBCSharp.State.substSymB_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨w, hw, rfl⟩ := hw'; rw [(hloans_sb w ℓ_ext).1] at hwc'
          exact hpin.1 (.inl ⟨id, w, hw, hwc'⟩)
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
          obtain ⟨w', hw', hwc'⟩ := List.any_eq_true.mp hbc'
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; rw [(hloans_sb w ℓ_ext).1] at hwc'
          exact hpin.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, hwc'⟩⟩)
      · rcases hc with ⟨id, w', hw', hwc'⟩ | ⟨A', hA', hbc'⟩
        · simp only [LLBCSharp.State.substSymB_apply, Option.map_eq_some_iff] at hw'
          obtain ⟨w, hw, rfl⟩ := hw'; rw [(hloans_sb w ℓ_ext).2.1] at hwc'
          exact hpin.2.1 (.inl ⟨id, w, hw, hwc'⟩)
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
          obtain ⟨w', hw', hwc'⟩ := List.any_eq_true.mp hbc'
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; rw [(hloans_sb w ℓ_ext).2.1] at hwc'
          exact hpin.2.1 (.inr ⟨B, hB, List.any_eq_true.mpr ⟨w, hw, hwc'⟩⟩)
      · rcases hpin.2.2 with ⟨id, w, hw, hwc⟩ | ⟨B, hB, hbc⟩
        · exact .inl ⟨id, w.substSymB σ_new σ_old, by simp [hw], by rwa [(hloans_sb w ℓ_ext).2.2.1]⟩
        · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hbc
          exact .inr ⟨B.substSymB σ_new σ_old, List.mem_map_of_mem hB,
            List.any_eq_true.mpr ⟨_, List.mem_map_of_mem hw, by rwa [(hloans_sb w ℓ_ext).2.2.1]⟩⟩ }⟩

def ReborChoice (allowBot : Bool) (R : RankCtx) (ℓ₀ ℓ₁ : SLoan) (τ : STy) (v_r' : SVal)
    (P : (Nat → Nat) → RankCtx → SVal → Prop) : Prop :=
  (P id R v_r' ∧ ValBipolarGuard allowBot R (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ∨
  (∃ m, m < R.bound ∧
    let R' := (R.shift m).setBwd ℓ₁ (m + 1)
    P (insertAbove m) R' v_r' ∧ ValBipolarGuard allowBot R' (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ∨
  (∃ m, m ≤ R.bound ∧
    let R' := (R.shift m).setFwd ℓ₁ (m + 1)
    P (insertAbove m) R' v_r' ∧ ValBipolarGuard allowBot R' (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))

theorem ReborChoice.mapP {allowBot : Bool} {R : RankCtx} {ℓ₀ ℓ₁ : SLoan} {τ : STy} {v₁ v₂ : SVal}
    {P Q : (Nat → Nat) → RankCtx → SVal → Prop}
    (h1 : P id R v₁ → Q id R v₂)
    (h2 : ∀ m, m < R.bound → P (insertAbove m) ((R.shift m).setBwd ℓ₁ (m + 1)) v₁ →
      Q (insertAbove m) ((R.shift m).setBwd ℓ₁ (m + 1)) v₂)
    (h3 : ∀ m, m ≤ R.bound → P (insertAbove m) ((R.shift m).setFwd ℓ₁ (m + 1)) v₁ →
      Q (insertAbove m) ((R.shift m).setFwd ℓ₁ (m + 1)) v₂) :
    ReborChoice allowBot R ℓ₀ ℓ₁ τ v₁ P → ReborChoice allowBot R ℓ₀ ℓ₁ τ v₂ Q
  | .inl ⟨hp, hbv⟩ => .inl ⟨h1 hp, hbv⟩
  | .inr (.inl ⟨m, hlt, hp, hbv⟩) => .inr (.inl ⟨m, hlt, h2 m hlt hp, hbv⟩)
  | .inr (.inr ⟨m, hle, hp, hbv⟩) => .inr (.inr ⟨m, hle, h3 m hle hp, hbv⟩)

mutual

theorem val_reborrow_mut_bipolar {allowBot : Bool} {R : RankCtx} (hwf : R.wf)
    {ℓ₀ ℓ₁ : SLoan} {v : SVal} {τ : STy}
    (hRℓ₁ : R.bwd ℓ₁ = none ∧ R.fwd ℓ₁ = none)
    (hne₀₁ : ℓ₀ ≠ ℓ₁)
    (hno_v : valUsesRankedLoan ℓ₁ v = Bool.false)
    (hty_v : LLBCSharp.EqUpToRegions v.ty τ) :
    ∀ (v_r v_r' : SVal) (vh : LLBCSharp.ValHole),
      valUsesRankedLoan ℓ₁ v_r = Bool.false →
      ValBipolarGuard allowBot R v_r →
      v_r.lookup vh = some (.borrowMut ℓ₀ v) →
      v_r.update vh (.borrowMut ℓ₁ v) = some v_r' →
      ReborChoice allowBot R ℓ₀ ℓ₁ τ v_r' (fun _ R' w' => ValBipolarGuard allowBot R' w')
  | v_r, v_r', vh, hno_r, hg, hlook, hupd => by
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd
      dsimp only [ValBipolarGuard] at hg
      cases hb₀ : R.bwd ℓ₀ with
      | some m =>
        rw [hb₀] at hg; obtain ⟨hf₀, ⟨k, hk, hmk⟩, hin⟩ := hg
        have hlt : m < R.bound := hwf.2.1 ℓ₀ m hb₀
        have hty_m : IsMutIntRefTy τ = Bool.true := by
          rw [← isMutIntRefTy_of_eqUpToRegions hty_v]; exact isMutIntRefTy_of_carrierAt ⟨⟨k, hk, hmk⟩, hin⟩
        refine .inr (.inl ⟨m, hlt, ?_, ?_⟩)
        · dsimp only [ValBipolarGuard]
          have hb₁ : ((R.shift m).setBwd ℓ₁ (m + 1)).bwd ℓ₁ = some (m + 1) := by simp [RankCtx.setBwd]
          have hf₁ : ((R.shift m).setBwd ℓ₁ (m + 1)).fwd ℓ₁ = none := by simp [RankCtx.setBwd, RankCtx.shift, hRℓ₁.2]
          have hk_sh : valCarrierRk ((R.shift m).setBwd ℓ₁ (m + 1)) v = some (k + 1) := by
            rw [← valCarrierRk_congr_except (RankCtx.agreeExcept_setBwd _ _ _) hno_v, valCarrierRk_shift, hk]
            have hki : insertAbove m k = k + 1 := by dsimp only [insertAbove]; split <;> omega
            simp [hki]
          have hin_sh := (valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setBwd _ _ (m + 1)) v hno_v).2.mp
            ((valBipolar_and_inner_shift allowBot hwf m v).2 hin)
          rw [hb₁]; exact ⟨hf₁, ⟨k + 1, hk_sh, Nat.add_lt_add_right hmk 1⟩, hin_sh⟩
        · dsimp only [ValBipolarGuard]
          have hb₀' : ((R.shift m).setBwd ℓ₁ (m + 1)).bwd ℓ₀ = some m := by
            simp [RankCtx.setBwd, hne₀₁, RankCtx.shift, hb₀, insertAbove]
          have hf₀' : ((R.shift m).setBwd ℓ₁ (m + 1)).fwd ℓ₀ = none := by
            simp [RankCtx.setBwd, RankCtx.shift, hf₀]
          rw [hb₀']; exact ⟨hf₀', ⟨m + 1, by simp [valCarrierRk, peelLoanShr, hty_m, RankCtx.setBwd],
            Nat.lt_succ_self m⟩, trivial⟩
      | none =>
        rw [hb₀] at hg
        cases hf₀ : R.fwd ℓ₀ with
        | some n =>
          rcases hg.1 n hf₀ with ⟨j, hj, hjn⟩
          have hle : j ≤ R.bound := valDeadRk_le_bound hwf hj
          refine .inr (.inr ⟨j, hle, ?_, ?_⟩)
          · dsimp only [ValBipolarGuard]
            have hb₁ : ((R.shift j).setFwd ℓ₁ (j + 1)).bwd ℓ₁ = none := by simp [RankCtx.setFwd, RankCtx.shift, hRℓ₁.1]
            have hf₁ : ((R.shift j).setFwd ℓ₁ (j + 1)).fwd ℓ₁ = some (j + 1) := by simp [RankCtx.setFwd]
            rw [hb₁]; refine ⟨fun _ hn' => ?_, fun hfn => by rw [hf₁] at hfn; cases hfn⟩
            injection hf₁.symm.trans hn' with hEq; subst hEq
            have hj_sh : valDeadRk allowBot (R.shift j).fwd v = some j := by
              cases v <;> simp [valDeadRk] at hj ⊢
              · exact hj
              · simp [RankCtx.shift, hj, insertAbove]
            dsimp only [DeadLt]
            rw [← valDeadRk_congr_except (RankCtx.agreeExcept_setFwd _ _ _) hno_v]
            exact ⟨j, hj_sh, Nat.lt_succ_self j⟩
          · dsimp only [ValBipolarGuard]
            have hb₀' : ((R.shift j).setFwd ℓ₁ (j + 1)).bwd ℓ₀ = none := by simp [RankCtx.setFwd, RankCtx.shift, hb₀]
            have hf₀' : ((R.shift j).setFwd ℓ₁ (j + 1)).fwd ℓ₀ = some (n + 1) := by
              have hni : insertAbove j n = n + 1 := by dsimp only [insertAbove]; split <;> omega
              simp [RankCtx.setFwd, hne₀₁, RankCtx.shift, hf₀, hni]
            rw [hb₀']; refine ⟨fun _ hn' => ?_, fun hfn => by rw [hf₀'] at hfn; cases hfn⟩
            injection hf₀'.symm.trans hn' with hEq; subst hEq
            exact ⟨j + 1, by simp [valDeadRk, RankCtx.setFwd], Nat.add_lt_add_right hjn 1⟩
        | none =>
          have hgv := hg.2 hf₀
          refine .inl ⟨?_, ?_⟩
          · dsimp only [ValBipolarGuard]; rw [hRℓ₁.1]
            exact ⟨fun _ hn => (nomatch hRℓ₁.2.symm.trans hn), fun _ => hgv⟩
          · dsimp only [ValBipolarGuard]; rw [hb₀]
            exact ⟨fun _ hn => (nomatch hf₀.symm.trans hn), fun _ => hRℓ₁⟩
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases v_r with
      | pair a b =>
        simp only [valUsesRankedLoan, Bool.or_eq_false_iff] at hno_r
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd
        · rcases hupd with ⟨a', ha', rfl⟩
          exact (val_reborrow_mut_bipolar hwf hRℓ₁ hne₀₁ hno_v hty_v a a' vh' hno_r.1 hg.1 hlook ha').mapP
            (fun ha => ⟨ha, hg.2⟩)
            (fun m _ ha => ⟨ha, (valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setBwd _ _ _) b hno_r.2).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m b).1 hg.2)⟩)
            (fun m _ ha => ⟨ha, (valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setFwd _ _ _) b hno_r.2).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m b).1 hg.2)⟩)
        · rcases hupd with ⟨b', hb', rfl⟩
          exact (val_reborrow_mut_bipolar hwf hRℓ₁ hne₀₁ hno_v hty_v b b' vh' hno_r.2 hg.2 hlook hb').mapP
            (fun hb => ⟨hg.1, hb⟩)
            (fun m _ hb => ⟨(valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setBwd _ _ _) a hno_r.1).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m a).1 hg.1), hb⟩)
            (fun m _ hb => ⟨(valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setFwd _ _ _) a hno_r.1).1.mp
              ((valBipolar_and_inner_shift allowBot hwf m a).1 hg.1), hb⟩)
      | left w _ | right w _ | loanShr _ w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        exact (val_reborrow_mut_bipolar hwf hRℓ₁ hne₀₁ hno_v hty_v w w' vh' hno_r hg hlook hw').mapP
          id (fun _ _ => id) (fun _ _ => id)
      | borrowMut ℓ_p w =>
        simp only [valUsesRankedLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno_r
        have hne_p : ℓ_p ≠ ℓ₁ := Ne.symm hno_r.1
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        dsimp only [ValBipolarGuard] at hg
        cases hb_p : R.bwd ℓ_p with
        | some m_p =>
          rw [hb_p] at hg; obtain ⟨hf_p, hcr_p, hin_p⟩ := hg
          exact (val_reborrow_mut_carrier hwf hRℓ₁ hne₀₁ hno_v hty_v w w' vh' m_p hno_r.2 ⟨hcr_p, hin_p⟩ hlook hw').mapP
            (fun ⟨hcr', hin'⟩ => by dsimp only [ValBipolarGuard]; rw [hb_p]; exact ⟨hf_p, hcr', hin'⟩)
            (fun m _ ⟨hcr', hin'⟩ => by
              dsimp only [ValBipolarGuard]
              have hb' : ((R.shift m).setBwd ℓ₁ (m + 1)).bwd ℓ_p = some (insertAbove m m_p) := by
                simp [RankCtx.setBwd, hne_p, RankCtx.shift, hb_p]
              rw [hb']; exact ⟨by simp [RankCtx.setBwd, RankCtx.shift, hf_p], hcr', hin'⟩)
            (fun m _ ⟨hcr', hin'⟩ => by
              dsimp only [ValBipolarGuard]
              have hb' : ((R.shift m).setFwd ℓ₁ (m + 1)).bwd ℓ_p = some (insertAbove m m_p) := by
                simp [RankCtx.setFwd, RankCtx.shift, hb_p]
              rw [hb']; exact ⟨by simp [RankCtx.setFwd, hne_p, RankCtx.shift, hf_p], hcr', hin'⟩)
        | none =>
          rw [hb_p] at hg
          cases hf_p : R.fwd ℓ_p with
          | some n_p =>
            rcases hg.1 n_p hf_p with ⟨_, hm, _⟩
            rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₂, _, rfl⟩
            · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; simp [valDeadRk] at hm
            · rw [LLBCSharp.Val.lookup_prepend] at hlook
              cases w <;> simp [valDeadRk] at hm <;> cases δ₂ <;> simp [LLBCSharp.Val.lookup] at hlook
          | none =>
            exact (val_reborrow_mut_bipolar hwf hRℓ₁ hne₀₁ hno_v hty_v w w' vh' hno_r.2 (hg.2 hf_p) hlook hw').mapP
              (fun hgw' => by dsimp only [ValBipolarGuard]; rw [hb_p]; exact ⟨fun _ hn => (nomatch hf_p.symm.trans hn), fun _ => hgw'⟩)
              (fun m _ hgw' => by
                dsimp only [ValBipolarGuard]
                have hb' : ((R.shift m).setBwd ℓ₁ (m + 1)).bwd ℓ_p = none := by simp [RankCtx.setBwd, hne_p, RankCtx.shift, hb_p]
                have hf' : ((R.shift m).setBwd ℓ₁ (m + 1)).fwd ℓ_p = none := by simp [RankCtx.setBwd, RankCtx.shift, hf_p]
                rw [hb']; exact ⟨fun _ hn => (nomatch hf'.symm.trans hn), fun _ => hgw'⟩)
              (fun m _ hgw' => by
                dsimp only [ValBipolarGuard]
                have hb' : ((R.shift m).setFwd ℓ₁ (m + 1)).bwd ℓ_p = none := by simp [RankCtx.setFwd, RankCtx.shift, hb_p]
                have hf' : ((R.shift m).setFwd ℓ₁ (m + 1)).fwd ℓ_p = none := by simp [RankCtx.setFwd, hne_p, RankCtx.shift, hf_p]
                rw [hb']; exact ⟨fun _ hn => (nomatch hf'.symm.trans hn), fun _ => hgw'⟩)
      | _ => cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

theorem val_reborrow_mut_carrier {allowBot : Bool} {R : RankCtx} (hwf : R.wf)
    {ℓ₀ ℓ₁ : SLoan} {v : SVal} {τ : STy}
    (hRℓ₁ : R.bwd ℓ₁ = none ∧ R.fwd ℓ₁ = none)
    (hne₀₁ : ℓ₀ ≠ ℓ₁)
    (hno_v : valUsesRankedLoan ℓ₁ v = Bool.false)
    (hty_v : LLBCSharp.EqUpToRegions v.ty τ) :
    ∀ (v_r v_r' : SVal) (vh : LLBCSharp.ValHole) (m₀ : Nat),
      valUsesRankedLoan ℓ₁ v_r = Bool.false →
      CarrierAt allowBot R m₀ v_r →
      v_r.lookup vh = some (.borrowMut ℓ₀ v) →
      v_r.update vh (.borrowMut ℓ₁ v) = some v_r' →
      ReborChoice allowBot R ℓ₀ ℓ₁ τ v_r' (fun f R' w' => CarrierAt allowBot R' (f m₀) w')
  | v_r, v_r', vh, m₀, hno_r, hcar, hlook, hupd => by
    rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlook hupd
      subst hlook; subst hupd
      obtain ⟨⟨k, hk, hmk⟩, hb₀, hgv⟩ := hcar
      dsimp only [valCarrierRk, peelLoanShr] at hk
      by_cases hty_i : (v.ty == .int) = Bool.true
      · simp only [hty_i, ↓reduceIte] at hk
        have hle : m₀ ≤ R.bound := Nat.le_of_lt (Nat.lt_of_lt_of_le hmk (hwf.2.2.1 ℓ₀ k hk).2)
        refine .inr (.inr ⟨m₀, hle, ?_, ?_⟩)
        · dsimp only
          have him : insertAbove m₀ m₀ = m₀ := by simp [insertAbove]
          rw [him]
          have hgv' := (valBipolar_and_inner_congr_except allowBot (RankCtx.agreeExcept_setFwd _ _ (m₀ + 1)) v hno_v).1.mp
            ((valBipolar_and_inner_shift allowBot hwf m₀ v).1 hgv)
          exact ⟨⟨m₀ + 1, by simp [valCarrierRk, peelLoanShr, hty_i, RankCtx.setFwd], Nat.lt_succ_self m₀⟩,
            by simp [RankCtx.setFwd, RankCtx.shift, hRℓ₁.1], hgv'⟩
        · dsimp only [ValBipolarGuard]
          have hb₀' : ((R.shift m₀).setFwd ℓ₁ (m₀ + 1)).bwd ℓ₀ = none := by simp [RankCtx.setFwd, RankCtx.shift, hb₀]
          have hf₀' : ((R.shift m₀).setFwd ℓ₁ (m₀ + 1)).fwd ℓ₀ = some (k + 1) := by
            have hki : insertAbove m₀ k = k + 1 := by dsimp only [insertAbove]; split <;> omega
            simp [RankCtx.setFwd, hne₀₁, RankCtx.shift, hk, hki]
          rw [hb₀']; refine ⟨fun _ hn' => ?_, fun hfn => by rw [hf₀'] at hfn; cases hfn⟩
          injection hf₀'.symm.trans hn' with hEq; subst hEq
          exact ⟨m₀ + 1, by simp [valDeadRk, RankCtx.setFwd], Nat.add_lt_add_right hmk 1⟩
      · simp [hty_i] at hk
    · rw [LLBCSharp.Val.lookup_prepend] at hlook; rw [LLBCSharp.Val.update_prepend] at hupd
      cases v_r with
      | loanShr _ w =>
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        exact (val_reborrow_mut_carrier hwf hRℓ₁ hne₀₁ hno_v hty_v w w' vh' m₀ hno_r hcar hlook hw').mapP
          id (fun _ _ => id) (fun _ _ => id)
      | borrowMut ℓ_c w =>
        simp only [valUsesRankedLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno_r
        have hne_c : ℓ_c ≠ ℓ₁ := Ne.symm hno_r.1
        cases δ <;> simp [LLBCSharp.Val.lookup] at hlook hupd; rcases hupd with ⟨w', hw', rfl⟩
        obtain ⟨⟨k, hk, hlt⟩, hb_c, hgw⟩ := hcar
        dsimp only [valCarrierRk, peelLoanShr] at hk
        by_cases hty_w : (w.ty == .int) = Bool.true
        · simp only [hty_w, ↓reduceIte] at hk
          have hw_int : w.ty = .int := beq_iff_eq.mp hty_w
          have hu_int : (LLBCSharp.Val.borrowMut ℓ₀ v).ty = .int := ty_eq_int_of_lookup_int hw_int hlook
          simp [LLBCSharp.Val.ty] at hu_int
        · simp [hty_w] at hk
      | pair _ _ | left _ _ | right _ _ =>
        obtain ⟨⟨k, hk, _⟩, _⟩ := hcar; simp [valCarrierRk, peelLoanShr] at hk
      | _ => cases δ <;> simp [LLBCSharp.Val.lookup] at hlook

end

theorem ValidBipolarRank.of_reborrowMutBorrow {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω_l Ω₁ : SState} {h : SHole} {ℓ₀ ℓ₁ : SLoan}
    {v : SVal} {τ : STy} {u : LLBCSharp.Unnamed}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω_l)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = none)
    (hty : LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω_l v) τ)
    (hnotInAbs : h.insideAbs = Bool.false) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R'
      (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
  obtain ⟨R, hV, hfreshL, _⟩ := hV₀.trim
  have hRℓ₁ : R.bwd ℓ₁ = none ∧ R.fwd ℓ₁ = none := hfreshL ℓ₁ hfreshLoan
  have hty_v : LLBCSharp.EqUpToRegions v.ty τ := LLBCSharp.eqUpToRegions_stateValTy_iff.mp hty
  have hne₀₁ : ℓ₀ ≠ ℓ₁ := fun he => hfreshLoan
    (LLBCSharp.State.containsLoan_of_containsBorrowMut (containsBorrowMut_of_lookup hlook (by simp [LLBCSharp.Val.containsBorrowMut, he])))
  have hnoEnv : ∀ id w, Ω_l id = some w → valUsesRankedLoan ℓ₁ w = Bool.false :=
    fun id w hw => valUsesRankedLoan_false_of_containsLoan_false
      (Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id, w, hw, hc⟩))
  have hnoAbs : ∀ A ∈ Ω_l.abs, A.containsLoan ℓ₁ = Bool.false :=
    fun A hA => Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨A, hA, hc⟩)
  have hv_look : Ω_l.lookup (.step h .borrowMut) = some v := by simp [LLBCSharp.State.lookup, hlook]
  have hno_v : valUsesRankedLoan ℓ₁ v = Bool.false :=
    valUsesRankedLoan_false_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc => by
      have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω_l (.step h .borrowMut)
      rw [hv_look] at hroot
      cases hr : (LLBCSharp.Hole.step h .borrowMut).root with
      | id id₀ =>
        rw [hr] at hroot; cases hget : Ω_l id₀ <;> simp [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hget] at hroot
        have aux : ∀ {w : SVal} {vh : LLBCSharp.ValHole}, w.lookup vh = some v → v.containsLoan ℓ₁ = Bool.true → w.containsLoan ℓ₁ = Bool.true := by
          intro w vh hlk hcv; induction w generalizing vh with
          | pair a b iha ihb =>
            rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
            · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hcv
            · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
              · simp [LLBCSharp.Val.containsLoan, iha hlk]
              · simp [LLBCSharp.Val.containsLoan, ihb hlk]
          | borrowMut _ _ ih | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
            rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
            · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hcv
            · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
              simp [LLBCSharp.Val.containsLoan, ih hlk]
          | _ =>
            rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
            · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hcv
            · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
        exact hfreshLoan (.inl ⟨id₀, _, hget, aux hroot.symm hc⟩)
      | abs aid idx =>
        have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
          intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
        have : (LLBCSharp.Hole.step h .borrowMut).insideAbs = Bool.false := hnotInAbs
        rw [hin hr] at this; cases this)
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω_l h; rw [hlook] at hroot
  cases hrt : Ω_l.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt] at hroot
  | some v_r =>
    rw [hrt, Option.bind_some] at hroot
    have hvh : v_r.lookup (LLBCSharp.holeToValHole h) = some (.borrowMut ℓ₀ v) := hroot.symm
    obtain ⟨v_r', hv_upd, hr_upd⟩ := (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt).mp hupd
    cases hr_eq : h.root with
    | abs aid idx =>
      have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
        intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
      rw [hin hr_eq] at hnotInAbs; cases hnotInAbs
    | id id₀ =>
      rw [hr_eq] at hrt hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update, Option.some.injEq] at hrt hr_upd
      subst hr_upd
      have hno_r := hnoEnv id₀ v_r hrt
      have hnot_dead : ∀ x, deadVar = some x → id₀ = .var x → False := by
        intro x hx rfl
        obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt] at hvd; injection hvd with hEq; subst hEq
        obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdk
        rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
        · rw [h0] at hvh; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh; subst hvh; simp [valDeadRk] at hm
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases v_r <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
      have hmk_set : ∀ (R' : RankCtx),
          ValidBipolarRank allowBot deadVar ex none 0 R' Ω_l →
          (((∃ y, ex = some y ∧ id₀ = .var y) ∧ CarrierAt allowBot R' 0 v_r') ∨ ValBipolarGuard allowBot R' v_r') →
          ValBipolarGuard allowBot R' (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) →
          (∀ ℓ', R.fwd ℓ' ≠ none → (R'.fwd ℓ').isSome = Bool.true) →
          ValidBipolarRank allowBot deadVar ex extLoan 0 R'
            ((Ω_l.set id₀ v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
        intro R' hV' hslot hbv hfwd_pres
        have hV₁ : ValidBipolarRank allowBot deadVar ex none 0 R' (Ω_l.set id₀ v_r') := {
          wf := hV'.wf, wfCap := (fun h => nomatch h), exDisj := hV'.exDisj,
          exMode := hV'.exMode, extMode := hV'.extMode
          deadOk := fun x hx => by
            simp only [LLBCSharp.State.set_apply]
            have hne : (LLBCSharp.Ident.var x == id₀) = Bool.false := beq_false_of_ne fun he => hnot_dead x hx he.symm
            simpa [hne] using hV'.deadOk x hx
          envOk := fun id' w' hw' => by
            simp only [LLBCSharp.State.set_apply] at hw'
            by_cases hid : id' == id₀
            · have heq := beq_iff_eq.mp hid; subst heq
              simp only [hid, ↓reduceIte, Option.some.injEq] at hw'; subst hw'; exact .inr hslot
            · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hw'; exact hV'.envOk id' w' hw'
          absValOk := hV'.absValOk, absProjOk := hV'.absProjOk, staticOk := hV'.staticOk
          extLoanOk := fun _ h => nomatch h }
        refine (hV₁.of_set_unnamed hfreshAnon hbv (fun h => nomatch h) (fun _ h => nomatch h)).restoreExt hV.extMode ?_
        intro ℓ_ext hext
        obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
        have hne_ext₁ : ℓ_ext ≠ ℓ₁ := fun he => hfreshLoan (LLBCSharp.State.containsLoan_of_containsBorrowMut (he ▸ hpin.2.2))
        have hbf₁ : (ℓ_ext == ℓ₁) = Bool.false := beq_false_of_ne hne_ext₁
        have hfs' := hfwd_pres ℓ_ext (Option.isSome_iff_ne_none.mp hfs)
        refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfs'⟩
        · have hc₁ := (containsLoanMut_of_update_imp (h := .id (.unnamed u)) rfl hc).elim id
            (fun hw => by simp [LLBCSharp.Val.containsLoanMut, hbf₁] at hw)
          exact (containsLoanMut_of_update_imp hupd hc₁).elim hpin.1
            (fun hw => hpin.1 (containsLoanMut_of_lookup hv_look (by simpa [LLBCSharp.Val.containsLoanMut] using hw)))
        · have hc₁ := (containsLoanShr_of_update_imp (h := .id (.unnamed u)) rfl hc).elim id
            (fun hw => by simp [LLBCSharp.Val.containsLoanShr] at hw)
          exact (containsLoanShr_of_update_imp hupd hc₁).elim hpin.2.1
            (fun hw => hpin.2.1 (containsLoanShr_of_lookup hv_look (by simpa [LLBCSharp.Val.containsLoanShr] using hw)))
        · by_cases heq₀ : ℓ_ext = ℓ₀
          · subst heq₀
            exact .inl ⟨.unnamed u, .borrowMut ℓ_ext (.loanMut ℓ₁ τ),
              by simp [LLBCSharp.State.set_apply], by simp [LLBCSharp.Val.containsBorrowMut]⟩
          · have hbf₀ : (ℓ_ext == ℓ₀) = Bool.false := beq_false_of_ne heq₀
            have hpin₁ := hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
              (Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hv_look (by simpa [LLBCSharp.Val.containsLoanMut] using hc)))
              (Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hv_look (by simpa [LLBCSharp.Val.containsLoanShr] using hc)))
              (fun hc => by
                simp only [LLBCSharp.Val.containsBorrowMut, hbf₀, Bool.false_or] at hc
                simp [LLBCSharp.Val.containsBorrowMut, hc])
            rcases hpin₁.2.2 with ⟨id', w', hget, hc⟩ | habs
            · have hne_u : (id' == .unnamed u) = Bool.false := beq_false_of_ne fun he => by subst he; rw [hfreshAnon] at hget; cases hget
              exact .inl ⟨id', w', by simp [LLBCSharp.State.set_apply, hne_u, hget], hc⟩
            · exact .inr habs
      rcases hV.envOk id₀ v_r hrt with ⟨x, hx, hid⟩ | ⟨hy, hcar_r⟩ | hgb_r
      · exact False.elim (hnot_dead x hx hid)
      · rcases val_reborrow_mut_carrier hV.wf hRℓ₁ hne₀₁ hno_v hty_v v_r v_r' (LLBCSharp.holeToValHole h) 0 hno_r hcar_r hvh hv_upd with
          ⟨hcar', hbv⟩ | ⟨m, hlt, hcar', hbv⟩ | ⟨m, hle, hcar', hbv⟩
        · exact ⟨R, hmk_set R hV.dropExt (.inl ⟨hy, hcar'⟩) hbv (fun _ => Option.isSome_iff_ne_none.mpr)⟩
        · let R' := (R.shift m).setBwd ℓ₁ (m + 1)
          have him : insertAbove m 0 = 0 := by simp [insertAbove]
          rw [him] at hcar'
          have hV'_Ω := (hV.dropExt.shift m).congr_except_loan ℓ₁
            (RankCtx.setBwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ₁.2]) (Nat.add_lt_add_right hlt 1))
            (RankCtx.agreeExcept_setBwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
          exact ⟨R', hmk_set R' hV'_Ω (.inl ⟨hy, hcar'⟩) hbv fun ℓ' hne => by
            obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne; simp [R', RankCtx.setBwd, RankCtx.shift, hn]⟩
        · let R' := (R.shift m).setFwd ℓ₁ (m + 1)
          have him : insertAbove m 0 = 0 := by simp [insertAbove]
          rw [him] at hcar'
          have hV'_Ω := (hV.dropExt.shift m).congr_except_loan ℓ₁
            (RankCtx.setFwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ₁.1])
              (Nat.succ_pos m) (Nat.add_le_add_right hle 1))
            (RankCtx.agreeExcept_setFwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
          exact ⟨R', hmk_set R' hV'_Ω (.inl ⟨hy, hcar'⟩) hbv fun ℓ' hne => by
            obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
            by_cases hEq : ℓ' = ℓ₁ <;> simp [R', RankCtx.setFwd, hEq, RankCtx.shift, hn]⟩
      · rcases val_reborrow_mut_bipolar hV.wf hRℓ₁ hne₀₁ hno_v hty_v v_r v_r' (LLBCSharp.holeToValHole h) hno_r hgb_r hvh hv_upd with
          ⟨hgb', hbv⟩ | ⟨m, hlt, hgb', hbv⟩ | ⟨m, hle, hgb', hbv⟩
        · exact ⟨R, hmk_set R hV.dropExt (.inr hgb') hbv (fun _ => Option.isSome_iff_ne_none.mpr)⟩
        · let R' := (R.shift m).setBwd ℓ₁ (m + 1)
          have hV'_Ω := (hV.dropExt.shift m).congr_except_loan ℓ₁
            (RankCtx.setBwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ₁.2]) (Nat.add_lt_add_right hlt 1))
            (RankCtx.agreeExcept_setBwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
          exact ⟨R', hmk_set R' hV'_Ω (.inr hgb') hbv fun ℓ' hne => by
            obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne; simp [R', RankCtx.setBwd, RankCtx.shift, hn]⟩
        · let R' := (R.shift m).setFwd ℓ₁ (m + 1)
          have hV'_Ω := (hV.dropExt.shift m).congr_except_loan ℓ₁
            (RankCtx.setFwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRℓ₁.1])
              (Nat.succ_pos m) (Nat.add_le_add_right hle 1))
            (RankCtx.agreeExcept_setFwd _ _ _) hnoEnv hnoAbs (fun _ h => nomatch h)
          exact ⟨R', hmk_set R' hV'_Ω (.inr hgb') hbv fun ℓ' hne => by
            obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
            by_cases hEq : ℓ' = ℓ₁ <;> simp [R', RankCtx.setFwd, hEq, RankCtx.shift, hn]⟩

theorem sharedReborrowVal_props {allowBot : Bool} {R : RankCtx} {Ω : SState}
    {v v_k v_f : SVal} {splits : List (SLoan × SLoan)}
    (h : LLBCSharp.SharedReborrowVal Ω v v_k v_f splits) :
    ValBipolarGuard allowBot R v_k ∧ ValBipolarGuard allowBot R v_f ∧
    (∀ As A, ValAbsSubGuard allowBot R As A v_k ∧ ValAbsSubGuard allowBot R As A v_f) ∧
    valCarrierRk R v = none ∧
    valDeadRk allowBot R.fwd v = none ∧
    valNoNestedLoanMut v_k = Bool.true ∧ valNoNestedLoanMut v_f = Bool.true ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false ∧ v_k.containsLoanMut ℓ = Bool.false ∧ v_f.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.containsBorrowMut ℓ = Bool.false ∧ v_k.containsBorrowMut ℓ = Bool.false ∧ v_f.containsBorrowMut ℓ = Bool.false) ∧
    (∀ ℓ, (v_k.containsLoanShr ℓ = Bool.true ∨ v_f.containsLoanShr ℓ = Bool.true) →
      v.containsLoanShr ℓ = Bool.true ∨ ∃ p ∈ splits, p.2 = ℓ) := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ =>
    exact ⟨trivial, trivial, fun _ _ => ⟨trivial, trivial⟩, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, by rintro _ (h | h) <;> cases h⟩
  | @sym u _ _ hplain _ _ _ =>
    have hpeel : ∀ w : SVal, w.isPlainVal = Bool.true → valCarrierRk R w = none ∧ valDeadRk allowBot R.fwd w = none ∧
        (∀ ℓ, w.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, w.containsBorrowMut ℓ = Bool.false) ∧
        (∀ As A, ValAbsSubGuard allowBot R As A w) := by
      intro w hp; refine ⟨valCarrierRk_eq_none_of_isPlainVal hp, ?_, ?_, (fun ℓ => containsBorrowMut_false_of_isPlainVal ℓ hp),
        fun _ _ => valAbsSubGuard_of_hasNoLoansOrBorrows (hasNoLoansOrBorrows_of_isPlainVal hp)⟩
      · cases w <;> simp [LLBCSharp.Val.isPlainVal] at hp <;> rfl
      · intro ℓ; induction w <;> simp_all [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.containsLoanShr]
    obtain ⟨hc, hd, hls, hbm, hsub⟩ := hpeel u hplain
    exact ⟨valBipolarGuard_of_isPlainVal hplain, trivial, fun As A => ⟨hsub As A, trivial⟩,
      hc, hd, valNoNestedLoanMut_of_isPlainVal hplain, rfl,
      fun ℓ => ⟨containsLoanMut_false_of_isPlainVal ℓ hplain, containsLoanMut_false_of_isPlainVal ℓ hplain, rfl⟩,
      fun ℓ => ⟨hbm ℓ, hbm ℓ, rfl⟩,
      fun ℓ hor => hor.elim (fun h1 => by rw [hls ℓ] at h1; cases h1) (fun h2 => by cases h2)⟩
  | left _ _ ih | right _ _ ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.1, by simp [valCarrierRk, peelLoanShr], rfl,
      ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.2⟩
  | pair _ _ _ iha ihb =>
    refine ⟨⟨iha.1, ihb.1⟩, ⟨iha.2.1, ihb.2.1⟩,
      fun As A => ⟨⟨(iha.2.2.1 As A).1, (ihb.2.2.1 As A).1⟩, ⟨(iha.2.2.1 As A).2, (ihb.2.2.1 As A).2⟩⟩,
      rfl, rfl, by simp [valNoNestedLoanMut, iha.2.2.2.2.2.1, ihb.2.2.2.2.2.1],
      by simp [valNoNestedLoanMut, iha.2.2.2.2.2.2.1, ihb.2.2.2.2.2.2.1],
      fun ℓ => by simp [LLBCSharp.Val.containsLoanMut, (iha.2.2.2.2.2.2.2.1 ℓ).1, (ihb.2.2.2.2.2.2.2.1 ℓ).1,
        (iha.2.2.2.2.2.2.2.1 ℓ).2.1, (ihb.2.2.2.2.2.2.2.1 ℓ).2.1, (iha.2.2.2.2.2.2.2.1 ℓ).2.2, (ihb.2.2.2.2.2.2.2.1 ℓ).2.2],
      fun ℓ => by simp [LLBCSharp.Val.containsBorrowMut, (iha.2.2.2.2.2.2.2.2.1 ℓ).1, (ihb.2.2.2.2.2.2.2.2.1 ℓ).1,
        (iha.2.2.2.2.2.2.2.2.1 ℓ).2.1, (ihb.2.2.2.2.2.2.2.2.1 ℓ).2.1, (iha.2.2.2.2.2.2.2.2.1 ℓ).2.2, (ihb.2.2.2.2.2.2.2.2.1 ℓ).2.2],
      fun ℓ hor => ?_⟩
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at hor ⊢
    rcases hor with (ha | hb) | (ha | hb)
    · exact (iha.2.2.2.2.2.2.2.2.2 ℓ (.inl ha)).imp Or.inl fun ⟨p, hp, he⟩ => ⟨p, List.mem_append_left _ hp, he⟩
    · exact (ihb.2.2.2.2.2.2.2.2.2 ℓ (.inl hb)).imp Or.inr fun ⟨p, hp, he⟩ => ⟨p, List.mem_append_right _ hp, he⟩
    · exact (iha.2.2.2.2.2.2.2.2.2 ℓ (.inr ha)).imp Or.inl fun ⟨p, hp, he⟩ => ⟨p, List.mem_append_left _ hp, he⟩
    · exact (ihb.2.2.2.2.2.2.2.2.2 ℓ (.inr hb)).imp Or.inr fun ⟨p, hp, he⟩ => ⟨p, List.mem_append_right _ hp, he⟩
  | loanShr_keep _ ih =>
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, rfl, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.1, fun ℓ hor => ?_⟩
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at hor ⊢
    rcases hor with (hhead | hk) | hf
    · exact .inl (.inl hhead)
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inl hk)).imp_left Or.inr
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inr hf)).imp_left Or.inr
  | loanShr_fresh _ ih =>
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, rfl, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.1, fun ℓ hor => ?_⟩
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true] at hor ⊢
    rcases hor with hk | (hhead | hf)
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inl hk)).imp_left Or.inr
    · exact .inl (.inl hhead)
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inr hf)).imp_left Or.inr
  | loanShr_split_keep _ ih =>
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, rfl, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.1, fun ℓ hor => ?_⟩
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hor ⊢
    rcases hor with (hhead | hk) | (rfl | hf)
    · exact .inl (.inl hhead)
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inl hk)).imp Or.inr fun ⟨p, hp, he⟩ => ⟨p, .tail _ hp, he⟩
    · exact .inr ⟨_, .head _, rfl⟩
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inr hf)).imp Or.inr fun ⟨p, hp, he⟩ => ⟨p, .tail _ hp, he⟩
  | loanShr_split_fresh _ ih =>
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, rfl, ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.1, fun ℓ hor => ?_⟩
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hor ⊢
    rcases hor with (rfl | hk) | (hhead | hf)
    · exact .inr ⟨_, .head _, rfl⟩
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inl hk)).imp Or.inr fun ⟨p, hp, he⟩ => ⟨p, .tail _ hp, he⟩
    · exact .inl (.inl hhead)
    · exact (ih.2.2.2.2.2.2.2.2.2 ℓ (.inr hf)).imp Or.inr fun ⟨p, hp, he⟩ => ⟨p, .tail _ hp, he⟩

theorem ValidBipolarRank.of_rewriteBorrowShr {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {ℓ₀ ℓ₁ : SLoan} {Ω₁ Ω₂ : SState}
    (hrew : LLBCSharp.RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω₁) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω₂ := by
  induction hrew with
  | refl => exact hV
  | step _ hlook hupd huniq ih =>
    exact ih.of_hole_update_same_rank hlook hupd huniq
      (.inr fun h => nomatch h)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr] at hk)
      (fun _ => trivial) (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ _ _ _ => trivial) (fun _ h => nomatch h)
      (fun _ _ _ h => by rcases h with h | h <;> cases h)
      (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => ⟨rfl, rfl, fun h => nomatch h⟩) (fun _ _ => rfl)

theorem ValidBipolarRank.of_rewriteBorrowShrRes {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {ℓ₀ ℓ₁ : SLoan} {Ω₁ Ω₂ : SState}
    (hRℓ₁ : R.bwd ℓ₁ = none ∧ R.fwd ℓ₁ = none)
    (hrew : LLBCSharp.RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω₁) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω₂ := by
  induction hrew with
  | refl => exact hV
  | stepShr _ hlook hupd huniq ih =>
    exact ih.of_hole_update_same_rank hlook hupd huniq
      (.inr fun h => nomatch h)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr] at hk)
      (fun _ => trivial) (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ _ _ _ => trivial) (fun _ h => nomatch h)
      (fun _ _ _ h => by rcases h with h | h <;> cases h)
      (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => ⟨rfl, rfl, fun h => nomatch h⟩) (fun _ _ => rfl)
  | stepRes _ hlook hupd huniq ih =>
    exact ih.of_hole_update_same_rank hlook hupd huniq
      (.inr fun h => nomatch h)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr] at hk)
      (fun _ => hRℓ₁) (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ _ _ _ => hRℓ₁) (fun _ h => nomatch h)
      (fun _ _ _ h => by rcases h with h | h <;> cases h)
      (fun _ _ _ => rfl) (fun h => nomatch h)
      (fun _ _ => ⟨rfl, rfl, fun h => nomatch h⟩) (fun _ _ => rfl)

theorem ValidBipolarRank.of_rewriteBorrowShrList {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {splits : List (SLoan × SLoan)} {Ω₁ Ω₂ : SState}
    (hrew : LLBCSharp.RewriteBorrowShrList splits Ω₁ Ω₂)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω₁) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω₂ := by
  induction hrew with
  | nil => exact hV
  | cons hstep _ ih => exact ih (hV.of_rewriteBorrowShr hstep)

theorem sharedReborrowVal_noBorrowRes {Ω : SState} {v v_k v_f : SVal} {splits : List (SLoan × SLoan)}
    (h : LLBCSharp.SharedReborrowVal Ω v v_k v_f splits) :
    valHasBorrowRes v_k = Bool.false ∧ valHasBorrowRes v_f = Bool.false := by
  have hp_nr : ∀ w : SVal, w.isPlainVal = Bool.true → valHasBorrowRes w = Bool.false := by
    intro w hp; induction w <;> simp_all [LLBCSharp.Val.isPlainVal, valHasBorrowRes]
  induction h with
  | sym hplain _ _ _ => exact ⟨hp_nr _ hplain, rfl⟩
  | _ => simp_all [valHasBorrowRes]

/-! #### Stage B3-2: `ToAbs`, `MergeAbs`, & `ValidBipolarRank.of_stateRelITree` -/

theorem isStatic_false_of_not_contains {rs : List LLBCSharp.RegionVar}
    (h : rs.contains LLBCSharp.staticRegion = Bool.false) :
    (rs == [LLBCSharp.staticRegion]) = Bool.false := by
  cases heq : (rs == [LLBCSharp.staticRegion])
  · rfl
  · have hrs : rs = [LLBCSharp.staticRegion] := beq_iff_eq.mp heq
    rw [hrs] at h; simp [LLBCSharp.staticRegion] at h

theorem toAbs_preserves_loans_and_borrowMut {v : SVal} {As : List SAbs}
    (h : LLBCSharp.ToAbs v As) :
    (∀ A ∈ As, A.isStatic = Bool.false) ∧
    (∀ ℓ, (∃ A ∈ As, A.containsLoanMut ℓ = Bool.true) → v.containsLoanMut ℓ = Bool.true) ∧
    (∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) → v.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, v.containsBorrowMut ℓ = Bool.true → ∃ A ∈ As, A.containsBorrowMut ℓ = Bool.true) := by
  have hnb_bm : ∀ w : SVal, w.hasNoBorrowsOrBot = Bool.true → ∀ ℓ, w.containsBorrowMut ℓ = Bool.false := by
    intro w hw ℓ; induction w <;> simp_all [LLBCSharp.Val.hasNoBorrowsOrBot, LLBCSharp.Val.containsBorrowMut]
  have hn_bm : ∀ w : SVal, w.hasNoLoansOrBorrows = Bool.true → ∀ ℓ, w.containsBorrowMut ℓ = Bool.false := by
    intro w hw ℓ; induction w <;> simp_all [LLBCSharp.Val.hasNoLoansOrBorrows, LLBCSharp.Val.containsBorrowMut]
  induction h with
  | empty hnlb =>
    exact ⟨(fun _ h => nomatch h), (fun _ ⟨_, h, _⟩ => nomatch h), (fun _ ⟨_, h, _⟩ => nomatch h),
      fun ℓ hc => by rw [hn_bm _ hnlb ℓ] at hc; cases hc⟩
  | plain _ _ hplain hns =>
    refine ⟨?_, ?_, ?_, fun ℓ hc => by rw [containsBorrowMut_false_of_isPlainVal ℓ hplain] at hc; cases hc⟩
    · intro A hA; simp only [List.mem_singleton] at hA; subst hA
      exact isStatic_false_of_not_contains hns
    · intro ℓ ⟨A, hA, hc⟩; simp only [List.mem_singleton] at hA; subst hA
      simpa [LLBCSharp.RegionAbs.containsLoanMut] using hc
    · intro ℓ ⟨A, hA, hc⟩; simp only [List.mem_singleton] at hA; subst hA
      simpa [LLBCSharp.RegionAbs.containsLoanShr] using hc
  | sumLeft _ ih | sumRight _ ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩
  | pair _ _ _ ihl ihr =>
    refine ⟨fun A hA => (List.mem_append.mp hA).elim (ihl.1 A) (ihr.1 A),
      fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ hc => ?_⟩
    · simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true]
      exact (List.mem_append.mp hA).imp (fun h0 => ihl.2.1 ℓ ⟨A, h0, hc⟩) (fun h1 => ihr.2.1 ℓ ⟨A, h1, hc⟩)
    · simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true]
      exact (List.mem_append.mp hA).imp (fun h0 => ihl.2.2.1 ℓ ⟨A, h0, hc⟩) (fun h1 => ihr.2.2.1 ℓ ⟨A, h1, hc⟩)
    · rcases Bool.or_eq_true _ _ |>.mp hc with h0 | h1
      · obtain ⟨A, hA, hm⟩ := ihl.2.2.2 ℓ h0; exact ⟨A, List.mem_append_left _ hA, hm⟩
      · obtain ⟨A, hA, hm⟩ := ihr.2.2.2 ℓ h1; exact ⟨A, List.mem_append_right _ hA, hm⟩
  | sharedBorrow _ _ _ _ hns =>
    refine ⟨fun A hA => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun _ hc => by cases hc⟩
    · simp only [List.mem_singleton] at hA; subst hA; exact isStatic_false_of_not_contains hns
    · simp only [List.mem_singleton] at hA; subst hA; simp [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut] at hc
    · simp only [List.mem_singleton] at hA; subst hA; simp [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr] at hc
  | sharedLoan _ _ _ _ hns =>
    refine ⟨fun A hA => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ hc => ?_⟩
    · simp only [List.mem_singleton] at hA; subst hA; exact isStatic_false_of_not_contains hns
    · simp only [List.mem_singleton] at hA; subst hA; simpa [LLBCSharp.RegionAbs.containsLoanMut] using hc
    · simp only [List.mem_singleton] at hA; subst hA; simpa [LLBCSharp.RegionAbs.containsLoanShr] using hc
    · exact ⟨_, List.mem_singleton_self _, by simpa [LLBCSharp.RegionAbs.containsBorrowMut] using hc⟩
  | mutLoan _ _ _ _ hns =>
    refine ⟨fun A hA => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun _ hc => by cases hc⟩
    · simp only [List.mem_singleton] at hA; subst hA; exact isStatic_false_of_not_contains hns
    · simp only [List.mem_singleton] at hA; subst hA; simpa [LLBCSharp.RegionAbs.containsLoanMut] using hc
    · simp only [List.mem_singleton] at hA; subst hA; simp [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr] at hc
  | mutBorrow _ _ hnoBorBot _ _ _ _ hns ih =>
    refine ⟨fun A hA => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ hc => ?_⟩
    · simp only [List.mem_singleton] at hA; subst hA; exact isStatic_false_of_not_contains hns
    · simp only [List.mem_singleton] at hA; subst hA
      simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_cons, LLBCSharp.Val.containsLoanMut,
        Bool.false_or, List.any_flatMap] at hc
      obtain ⟨B, hB, hBc⟩ := List.any_eq_true.mp hc
      exact ih.2.1 ℓ ⟨B, hB, hBc⟩
    · simp only [List.mem_singleton] at hA; subst hA
      simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_cons, LLBCSharp.Val.containsLoanShr,
        Bool.false_or, List.any_flatMap] at hc
      obtain ⟨B, hB, hBc⟩ := List.any_eq_true.mp hc
      exact ih.2.2.1 ℓ ⟨B, hB, hBc⟩
    · simp only [LLBCSharp.Val.containsBorrowMut, hnb_bm _ hnoBorBot ℓ, Bool.or_false] at hc
      exact ⟨_, List.mem_singleton_self _,
        by simp [LLBCSharp.RegionAbs.containsBorrowMut, LLBCSharp.Val.containsBorrowMut, hc]⟩
  | symB _ _ _ _ _ _ hns _ =>
    refine ⟨fun A hA => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun ℓ ⟨A, hA, hc⟩ => ?_, fun _ hc => by cases hc⟩
    · simp only [List.mem_singleton] at hA; subst hA; exact isStatic_false_of_not_contains hns
    · simp only [List.mem_singleton] at hA; subst hA; simp [LLBCSharp.RegionAbs.containsLoanMut] at hc
    · simp only [List.mem_singleton] at hA; subst hA; simp [LLBCSharp.RegionAbs.containsLoanShr] at hc

theorem not_isMutIntRefTy_of_not_nestedMutShapeOk {τ : STy}
    (h : !(τ.hasBorrows && τ.nestedMutShapeOk) = Bool.true) :
    IsMutIntRefTy τ = Bool.false := by
  cases τ with
  | refMut _ a => cases a <;> simp [IsMutIntRefTy] <;> simp [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk] at h
  | _ => rfl

theorem valAbsSubGuard_of_valBipolarGuard_noNested {allowBot : Bool} {R : RankCtx}
    (hwf : R.wf) (As : List SAbs) (A : SAbs) :
    ∀ {w : SVal}, ValBipolarGuard allowBot R w → w.noNestedMutSlots = Bool.true →
      ValAbsSubGuard allowBot R As A w := by
  intro w; induction w with
  | borrowMut ℓ u ih =>
    intro hg hnn
    simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at hnn
    dsimp only [ValBipolarGuard] at hg
    cases hb : R.bwd ℓ with
    | some m =>
      rw [hb] at hg
      have hty := isMutIntRefTy_of_carrierAt ⟨hg.2.1, hg.2.2⟩
      rw [not_isMutIntRefTy_of_not_nestedMutShapeOk hnn.1] at hty; cases hty
    | none =>
      rw [hb] at hg
      refine ⟨hb, fun n hn => .inl (hg.1 n hn), ?_⟩
      cases hf : R.fwd ℓ with
      | some n =>
        obtain ⟨j, hj, _⟩ := hg.1 n hf
        cases u with
        | bot _ => trivial
        | loanMut ℓ_d _ =>
          dsimp only [valDeadRk] at hj
          cases hbd : R.bwd ℓ_d with
          | none => exact hbd
          | some _ => rw [hwf.1 ℓ_d (by simp [hbd])] at hj; cases hj
        | _ => simp [valDeadRk] at hj
      | none => exact ih (hg.2 hf) hnn.2
  | loanMut _ _ => intro hg _; exact hg.1
  | borrowRes _ _ | symB _ _ => intro hg _; exact hg
  | loanShr _ _ ih | left _ _ ih | right _ _ ih => intro hg hnn; exact ih hg hnn
  | pair _ _ iha ihb =>
    intro hg hnn
    simp only [LLBCSharp.Val.noNestedMutSlots, Bool.and_eq_true] at hnn
    exact ⟨iha hg.1 hnn.1, ihb hg.2 hnn.2⟩
  | _ => intro _ _; trivial

theorem toAbs_waitsOn_nil {v : SVal} {As : List SAbs}
    (h : LLBCSharp.ToAbs v As) : ∀ B ∈ As, B.waitsOn = [] := by
  induction h with
  | empty _ => intro _ hB; cases hB
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr => intro B hB; exact (List.mem_append.mp hB).elim (ihl B) (ihr B)
  | _ => intro B hB; rcases List.mem_singleton.mp hB with rfl; rfl

theorem toAbs_nonNested_ok {allowBot : Bool} {R : RankCtx} (hwf : R.wf)
    (FullAs : List SAbs) {v : SVal} {As : List SAbs}
    (htoAbs : LLBCSharp.ToAbs v As)
    (hg : ValBipolarGuard allowBot R v)
    (hnonNested : ∀ A ∈ As, A.vals.all LLBCSharp.Val.noNestedMutSlots = Bool.true) :
    (∀ A ∈ As, ∀ w ∈ A.vals, ValAbsSubGuard allowBot R FullAs A w) ∧
    (∀ A ∈ As, ∀ p ∈ A.projs, AbsProjGuard R FullAs A p) := by
  induction htoAbs with
  | empty _ => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | plain _ _ hplain _ =>
    refine ⟨fun A hA w hw => ?_, fun A hA _ hp => by rcases List.mem_singleton.mp hA with rfl; cases hp⟩
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hw with rfl
    exact valAbsSubGuard_of_hasNoLoansOrBorrows (hasNoLoansOrBorrows_of_isPlainVal hplain)
  | sumLeft _ ih | sumRight _ ih => exact ih hg hnonNested
  | @pair _ _ As_l As_r _ _ _ ihl ihr =>
    have hnn_l : ∀ A ∈ As_l, A.vals.all LLBCSharp.Val.noNestedMutSlots = Bool.true :=
      fun A hA => hnonNested A (List.mem_append_left _ hA)
    have hnn_r : ∀ A ∈ As_r, A.vals.all LLBCSharp.Val.noNestedMutSlots = Bool.true :=
      fun A hA => hnonNested A (List.mem_append_right _ hA)
    exact ⟨fun A hA => (List.mem_append.mp hA).elim ((ihl hg.1 hnn_l).1 A) ((ihr hg.2 hnn_r).1 A),
      fun A hA => (List.mem_append.mp hA).elim ((ihl hg.1 hnn_l).2 A) ((ihr hg.2 hnn_r).2 A)⟩
  | sharedBorrow _ _ _ _ _ =>
    refine ⟨fun A hA w hw => ?_, fun A hA _ hp => by rcases List.mem_singleton.mp hA with rfl; cases hp⟩
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hw with rfl; trivial
  | sharedLoan _ _ _ _ _ | mutLoan _ _ _ _ _ =>
    refine ⟨fun A hA w hw => ?_, fun A hA _ hp => by rcases List.mem_singleton.mp hA with rfl; cases hp⟩
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hw with rfl
    have hall := List.all_eq_true.mp (hnonNested _ (List.mem_singleton_self _))
    exact valAbsSubGuard_of_valBipolarGuard_noNested hwf FullAs _ hg (hall _ (List.mem_singleton_self _))
  | symB _ _ σ _ _ _ _ _ =>
    refine ⟨(fun A hA _ hw => by rcases List.mem_singleton.mp hA with rfl; cases hw),
      fun A hA p hp => ?_⟩
    rcases List.mem_singleton.mp hA with rfl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    intro n hn; rw [hg] at hn; cases hn
  | @mutBorrow ℓ u As_in absId regions τ hnoBorBot hinner _ _ hty _ ih =>
    have hall := List.all_eq_true.mp (hnonNested _ (List.mem_singleton_self _))
    have hnn_head : !(τ.hasBorrows && τ.nestedMutShapeOk) = Bool.true := by
      simpa [LLBCSharp.Val.noNestedMutSlots, LLBCSharp.Val.ty] using hall _ (.head _)
    have hnn_in : ∀ B ∈ As_in, B.vals.all LLBCSharp.Val.noNestedMutSlots = Bool.true := fun B hB =>
      List.all_eq_true.mpr fun w hw => hall w (.tail _ (List.mem_flatMap.mpr ⟨B, hB, hw⟩))
    dsimp only [ValBipolarGuard] at hg
    cases hb : R.bwd ℓ with
    | some m =>
      rw [hb] at hg
      have hty_m := isMutIntRefTy_of_carrierAt ⟨hg.2.1, hg.2.2⟩
      rw [hty, not_isMutIntRefTy_of_not_nestedMutShapeOk hnn_head] at hty_m; cases hty_m
    | none =>
      rw [hb] at hg
      cases hf : R.fwd ℓ with
      | some n =>
        obtain ⟨j, hj, hjn⟩ := hg.1 n hf
        cases u with
        | loanMut ℓ_d τ_d =>
          dsimp only [valDeadRk] at hj
          have hbd : R.bwd ℓ_d = none := by
            cases h0 : R.bwd ℓ_d; · rfl
            rw [hwf.1 ℓ_d (by simp [h0])] at hj; cases hj
          cases hinner with
          | empty h0 => simp [LLBCSharp.Val.hasNoLoansOrBorrows] at h0
          | plain _ _ h0 => simp [LLBCSharp.Val.isPlainVal] at h0
          | mutLoan _ _ _ _ _ =>
            refine ⟨fun A hA w hw => ?_, fun A hA _ hp => ?_⟩
            · rcases List.mem_singleton.mp hA with rfl
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
              rcases hw with rfl | rfl
              · refine ⟨hb, fun n' hn' => ?_, trivial⟩
                injection hf.symm.trans hn' with hEq; subst hEq
                exact .inr ⟨0, j, .inl ⟨ℓ_d, by simp [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut], hj⟩, hjn⟩
              · exact hbd
            · rcases List.mem_singleton.mp hA with rfl; simp at hp
        | _ =>
          cases u <;> simp [LLBCSharp.Val.hasNoBorrowsOrBot] at hnoBorBot <;> simp [valDeadRk] at hj
      | none =>
        have ⟨ih_v, ih_p⟩ := ih (hg.2 hf) hnn_in
        let A_mb : SAbs := {
          absId := absId, regions := regions,
          vals := .borrowMut ℓ (.ignored τ) :: As_in.flatMap LLBCSharp.RegionAbs.vals,
          projs := As_in.flatMap LLBCSharp.RegionAbs.projs }
        have hlift_blk : ∀ {B : SAbs} {fl' n' : Nat}, B ∈ As_in →
            AbsBlocked (AbsAnchorLt R) FullAs fl' n' B →
            AbsAnchorLt R n' A_mb := by
          intro B fl' n' hB hb_in
          obtain ⟨j, hinB, hjn⟩ := AbsBlocked.of_waitsOn_nil (toAbs_waitsOn_nil hinner B hB) hb_in
          refine ⟨j, ?_, hjn⟩
          rcases hinB with ⟨l, hc, hr⟩ | ⟨s, t, Rr, hp, hr⟩ | ⟨l, t, Rr, hp, hr⟩
          · obtain ⟨w0, hw0, hwc⟩ := List.any_eq_true.mp hc
            exact .inl ⟨l, List.any_eq_true.mpr ⟨w0, .tail _ (List.mem_flatMap.mpr ⟨B, hB, hw0⟩), hwc⟩, hr⟩
          · exact .inr (.inl ⟨s, t, Rr, List.mem_flatMap.mpr ⟨B, hB, hp⟩, hr⟩)
          · exact .inr (.inr ⟨l, t, Rr, List.mem_flatMap.mpr ⟨B, hB, hp⟩, hr⟩)
        refine ⟨fun A hA w hw => ?_, fun A hA p hp => ?_⟩
        · rcases List.mem_singleton.mp hA with rfl
          rcases List.mem_cons.mp hw with rfl | hw_in
          · exact ⟨hb, (fun _ hn => nomatch hf.symm.trans hn), trivial⟩
          · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw_in
            exact (ih_v B hB w hwB).mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
              (fun _ _ n' hn' => ⟨n', hn', id, fun ⟨fl', hfb⟩ => ⟨0, hlift_blk hB hfb⟩⟩) w
        · rcases List.mem_singleton.mp hA with rfl
          obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
          have hp0 := ih_p B hB p hpB
          cases p with
          | projBorrows _ _ _ => exact fun n' hn' => let ⟨_, hfb⟩ := hp0 n' hn'; ⟨0, hlift_blk hB hfb⟩
          | pendingProjBorrows _ _ _ =>
            exact ⟨hp0.1, fun m' hm' => let ⟨e1, e2, _, hfb⟩ := hp0.2 m' hm'; ⟨e1, e2, 0, hlift_blk hB hfb⟩⟩
          | _ => trivial

theorem ValidBipolarRank.of_toAbs {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω_l : SState} {u : LLBCSharp.Unnamed} {v : SVal} {As : List SAbs}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω_l)
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : LLBCSharp.ToAbs v As)
    (hnonNested : ∀ A ∈ As, A.vals.all LLBCSharp.Val.noNestedMutSlots = Bool.true) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R ((Ω_l.erase (.unnamed u)).pushAbsList As) := by
  have hg_v : ValBipolarGuard allowBot R v := by
    rcases hV.envOk (.unnamed u) v hlook with ⟨_, _, h⟩ | ⟨⟨_, _, h⟩, _⟩ | hg
    · cases h
    · cases h
    · exact hg
  have ⟨hstat_f, hlm_sub, hls_sub, hbm_pres⟩ := toAbs_preserves_loans_and_borrowMut htoAbs
  let Ω_e := Ω_l.erase (.unnamed u)
  have ⟨hvals_ok, hprojs_ok⟩ := toAbs_nonNested_ok hV.wf (Ω_e.pushAbsList As).abs htoAbs hg_v hnonNested
  refine ((hV.dropExt.of_erase_unnamed u).of_pushAbsList_noExt
    (fun A hA w hw => .inr (.inr (hvals_ok A hA w hw)))
    hprojs_ok
    (fun A hA hs => by rw [hstat_f A hA] at hs; cases hs)).restoreExt hV.extMode ?_
  intro ℓ_ext hext
  obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
  refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfs⟩
  · rcases hc with ⟨id', w', hw', hwc⟩ | ⟨A', hA', hAc⟩
    · simp only [LLBCSharp.State.pushAbsList_apply, LLBCSharp.State.erase_apply] at hw'
      by_cases hid : id' == .unnamed u <;> simp [hid] at hw'
      exact hpin.1 (.inl ⟨id', w', hw', hwc⟩)
    · rcases List.mem_append.mp hA' with hA₀ | hAs
      · exact hpin.1 (.inr ⟨A', hA₀, hAc⟩)
      · exact hpin.1 (.inl ⟨.unnamed u, v, hlook, hlm_sub ℓ_ext ⟨A', hAs, hAc⟩⟩)
  · rcases hc with ⟨id', w', hw', hwc⟩ | ⟨A', hA', hAc⟩
    · simp only [LLBCSharp.State.pushAbsList_apply, LLBCSharp.State.erase_apply] at hw'
      by_cases hid : id' == .unnamed u <;> simp [hid] at hw'
      exact hpin.2.1 (.inl ⟨id', w', hw', hwc⟩)
    · rcases List.mem_append.mp hA' with hA₀ | hAs
      · exact hpin.2.1 (.inr ⟨A', hA₀, hAc⟩)
      · exact hpin.2.1 (.inl ⟨.unnamed u, v, hlook, hls_sub ℓ_ext ⟨A', hAs, hAc⟩⟩)
  · rcases hpin.2.2 with ⟨id', w', hw', hwc⟩ | ⟨B, hB, hBc⟩
    · by_cases hid : id' == .unnamed u
      · have heq := beq_iff_eq.mp hid; subst heq; rw [hlook] at hw'; injection hw' with hEq; subst hEq
        obtain ⟨A, hA, hAc⟩ := hbm_pres ℓ_ext hwc
        exact .inr ⟨A, List.mem_append_right _ hA, hAc⟩
      · exact .inl ⟨id', w', by simp [LLBCSharp.State.erase_apply, hid, hw'], hwc⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hBc⟩

theorem toAbs_plain_flatMap {v : SVal} {As : List SAbs}
    (h : LLBCSharp.ToAbs v As) (hplain : v.isPlainVal = Bool.true) :
    (∀ w ∈ As.flatMap LLBCSharp.RegionAbs.vals, w.hasNoLoansOrBorrows = Bool.true) ∧
    As.flatMap LLBCSharp.RegionAbs.projs = [] := by
  induction h with
  | empty _ => exact ⟨(fun _ h => nomatch h), rfl⟩
  | plain _ _ hp _ =>
    exact ⟨fun w hw => by simp at hw; subst hw; exact hasNoLoansOrBorrows_of_isPlainVal hp, rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hplain
  | pair _ _ _ ihl ihr =>
    simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at hplain
    refine ⟨fun w hw => ?_, by simp [(ihl hplain.1).2, (ihr hplain.2).2]⟩
    rw [List.flatMap_append] at hw
    exact (List.mem_append.mp hw).elim ((ihl hplain.1).1 w) ((ihr hplain.2).1 w)
  | _ => simp [LLBCSharp.Val.isPlainVal] at hplain

theorem toAbs_movable_bipolar {allowBot : Bool} {R : RankCtx}
    (FullAs : List SAbs) (A_dest : SAbs) {v : SVal} {As : List SAbs}
    (htoAbs : LLBCSharp.ToAbs v As)
    (hmove : v.canMove = Bool.true)
    (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true)
    (hnoSymB : v.hasNoSymB = Bool.true)
    (hg : ValBipolarGuard allowBot R v) :
    (∀ w ∈ As.flatMap LLBCSharp.RegionAbs.vals, ValAbsSubGuard allowBot R FullAs A_dest w) ∧
    As.flatMap LLBCSharp.RegionAbs.projs = [] := by
  induction htoAbs with
  | empty _ => exact ⟨(fun _ h => nomatch h), rfl⟩
  | plain _ _ hp _ =>
    exact ⟨fun w hw => by simp at hw; subst hw; exact valAbsSubGuard_of_hasNoLoansOrBorrows (hasNoLoansOrBorrows_of_isPlainVal hp), rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hmove hmutPlain hnoSymB hg
  | pair _ _ _ ihl ihr =>
    simp only [LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor, LLBCSharp.Val.mutBorrowPayloadsPlain,
      LLBCSharp.Val.hasNoSymB, Bool.and_eq_true] at hmove hmutPlain hnoSymB
    have hl := ihl hmove.1 hmutPlain.1 hnoSymB.1 hg.1
    have hr := ihr hmove.2 hmutPlain.2 hnoSymB.2 hg.2
    refine ⟨fun w hw => ?_, by simp [hl.2, hr.2]⟩
    rw [List.flatMap_append] at hw
    exact (List.mem_append.mp hw).elim (hl.1 w) (hr.1 w)
  | sharedBorrow _ _ _ _ _ =>
    exact ⟨fun w hw => by simp at hw; subst hw; trivial, rfl⟩
  | sharedLoan _ _ _ _ _ | mutLoan _ _ _ _ _ =>
    simp [LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor] at hmove
  | symB _ _ _ _ _ _ _ _ =>
    simp [LLBCSharp.Val.hasNoSymB] at hnoSymB
  | @mutBorrow ℓ u As_in _ _ τ _ hinner _ _ _ _ _ =>
    have hplain_u : u.isPlainVal = Bool.true := hmutPlain
    dsimp only [ValBipolarGuard] at hg
    have hb : R.bwd ℓ = none := by
      cases hb0 : R.bwd ℓ; · rfl
      rw [hb0] at hg; obtain ⟨_, hk, _⟩ := hg.2.1
      rw [valCarrierRk_eq_none_of_isPlainVal hplain_u] at hk; cases hk
    rw [hb] at hg
    have hf : R.fwd ℓ = none := by
      cases hf0 : R.fwd ℓ; · rfl
      obtain ⟨_, hj, _⟩ := hg.1 _ hf0
      cases u <;> simp [LLBCSharp.Val.isPlainVal] at hplain_u <;> simp [valDeadRk] at hj
    obtain ⟨hvals_in, hprojs_in⟩ := toAbs_plain_flatMap hinner hplain_u
    refine ⟨fun w hw => ?_, by simpa using hprojs_in⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hw
    rcases hw with rfl | hw_in
    · exact ⟨hb, (fun _ hn => nomatch hf.symm.trans hn), trivial⟩
    · exact valAbsSubGuard_of_hasNoLoansOrBorrows (hvals_in w hw_in)

theorem toAbs_movable_carrier {allowBot : Bool} {R : RankCtx} {m : Nat}
    {v : SVal} {As : List SAbs} {τ : STy}
    (htoAbs : LLBCSharp.ToAbs v As)
    (hmove : v.canMove = Bool.true)
    (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true)
    (hnoSymB : v.hasNoSymB = Bool.true)
    (hcar : CarrierAt allowBot R m v)
    (hty : LLBCSharp.EqUpToRegions v.ty τ) :
    ∃ ℓ_c w k ρ,
      v = .borrowMut ℓ_c w ∧
      w.ty = .int ∧
      w.isPlainVal = Bool.true ∧
      R.bwd ℓ_c = none ∧
      R.fwd ℓ_c = some k ∧
      m < k ∧
      τ = .refMut ρ .int ∧
      IsMutIntRefTy τ = Bool.true ∧
      τ.distinctRegions = [ρ] ∧
      (∃ rest, As.flatMap LLBCSharp.RegionAbs.vals = .borrowMut ℓ_c (.ignored w.ty) :: rest ∧
        ∀ u ∈ rest, u.hasNoLoansOrBorrows = Bool.true) ∧
      As.flatMap LLBCSharp.RegionAbs.projs = [] := by
  obtain ⟨⟨k, hk, hmk⟩, hin⟩ := hcar
  cases v with
  | borrowMut ℓ_c w =>
    have hplain_w : w.isPlainVal = Bool.true := hmutPlain
    dsimp only [valCarrierRk, peelLoanShr] at hk
    by_cases hwi : (w.ty == .int) = Bool.true
    · simp only [hwi, ↓reduceIte] at hk
      have hw_ty : w.ty = .int := beq_iff_eq.mp hwi
      have hτ_eq : ∃ ρ, τ = .refMut ρ .int := by
        have her := LLBCSharp.eqUpToRegions_iff_eraseRegions_eq.mp hty
        cases τ <;> simp [LLBCSharp.Val.ty, hw_ty, LLBCSharp.Ty.eraseRegions] at her
        rename_i ρ a; cases a <;> simp [LLBCSharp.Ty.eraseRegions] at her
        exact ⟨ρ, rfl⟩
      obtain ⟨ρ, rfl⟩ := hτ_eq
      cases htoAbs with
      | empty h0 => simp [LLBCSharp.Val.hasNoLoansOrBorrows] at h0
      | plain _ _ h0 => simp [LLBCSharp.Val.isPlainVal] at h0
      | @mutBorrow _ _ As_in _ _ _ _ hinner _ _ hty_eq _ =>
        subst hty_eq
        obtain ⟨hvals_in, hprojs_in⟩ := toAbs_plain_flatMap hinner hplain_w
        exact ⟨ℓ_c, w, k, ρ, rfl, hw_ty, hplain_w, hin.1, hk, hmk, rfl, rfl, rfl,
          ⟨As_in.flatMap LLBCSharp.RegionAbs.vals, by simp, hvals_in⟩, by simpa using hprojs_in⟩
    · simp [hwi] at hk
  | loanMut _ _ | loanShr _ _ => simp [LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor] at hmove
  | symB _ _ => simp [LLBCSharp.Val.hasNoSymB] at hnoSymB
  | _ => simp [valCarrierRk, peelLoanShr] at hk

theorem ValidBipolarRank.of_toSymbolicWithBorrows {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω_l Ω_mid : SState} {h : SHole} {v : SVal} {σ : SSymId} {τ : STy}
    {absId : LLBCSharp.AbsId} {regions : List LLBCSharp.RegionVar} {As : List SAbs}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω_l)
    (hlook : Ω_l.lookup h = some v)
    (hmove : v.canMove = Bool.true)
    (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hfreshSym : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid)
    (htoAbs : LLBCSharp.ToAbs v As)
    (hty : LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω_l v) τ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnoSymB : v.hasNoSymB = Bool.true)
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = Bool.false) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R'
      (Ω_mid.pushAbs
        { absId := absId
          regions := regions
          vals := As.flatMap LLBCSharp.RegionAbs.vals
          projs := As.flatMap LLBCSharp.RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }) := by
  obtain ⟨R, hV, _, hfreshS⟩ := hV₀.trim
  have hty_v : LLBCSharp.EqUpToRegions v.ty τ := LLBCSharp.eqUpToRegions_stateValTy_iff.mp hty
  have ⟨_, hlm_sub, hls_sub, hbm_pres⟩ := toAbs_preserves_loans_and_borrowMut htoAbs
  let A_new : SAbs := {
    absId := absId, regions := regions, vals := As.flatMap LLBCSharp.RegionAbs.vals,
    projs := As.flatMap LLBCSharp.RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
  have hstat_A : A_new.isStatic = Bool.false := isStatic_false_of_not_contains hnoStaticReg
  have hext_push : ∀ (R' : RankCtx),
      ValidBipolarRank allowBot deadVar ex none 0 R' (Ω_mid.pushAbs A_new) →
      (∀ ℓ', R.fwd ℓ' ≠ none → (R'.fwd ℓ').isSome = Bool.true) →
      ValidBipolarRank allowBot deadVar ex extLoan 0 R' (Ω_mid.pushAbs A_new) := by
    intro R' hV_p hfwd_pres
    refine hV_p.restoreExt hV.extMode fun ℓ_ext hext => ?_
    obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
    have hfs' := hfwd_pres ℓ_ext (Option.isSome_iff_ne_none.mp hfs)
    have hv_nlm : v.containsLoanMut ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hlook hc)
    have hv_nls : v.containsLoanShr ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hlook hc)
    refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfs'⟩
    · rcases hc with henv | ⟨B, hB, hBc⟩
      · exact (containsLoanMut_of_update_imp hupd (.inl henv)).elim hpin.1 (by simp [LLBCSharp.Val.containsLoanMut])
      · rcases List.mem_append.mp hB with hB₀ | hBA
        · exact (containsLoanMut_of_update_imp hupd (.inr ⟨B, hB₀, hBc⟩)).elim hpin.1 (by simp [LLBCSharp.Val.containsLoanMut])
        · simp only [List.mem_singleton] at hBA; subst hBA
          obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hBc
          obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
          rw [hlm_sub ℓ_ext ⟨C, hC, List.any_eq_true.mpr ⟨w, hwC, hwc⟩⟩] at hv_nlm; cases hv_nlm
    · rcases hc with henv | ⟨B, hB, hBc⟩
      · exact (containsLoanShr_of_update_imp hupd (.inl henv)).elim hpin.2.1 (by simp [LLBCSharp.Val.containsLoanShr])
      · rcases List.mem_append.mp hB with hB₀ | hBA
        · exact (containsLoanShr_of_update_imp hupd (.inr ⟨B, hB₀, hBc⟩)).elim hpin.2.1 (by simp [LLBCSharp.Val.containsLoanShr])
        · simp only [List.mem_singleton] at hBA; subst hBA
          obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hBc
          obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
          rw [hls_sub ℓ_ext ⟨C, hC, List.any_eq_true.mpr ⟨w, hwC, hwc⟩⟩] at hv_nls; cases hv_nls
    · by_cases hv_bm : v.containsBorrowMut ℓ_ext = Bool.true
      · obtain ⟨C, hC, hCc⟩ := hbm_pres ℓ_ext hv_bm
        obtain ⟨w, hwC, hwc⟩ := List.any_eq_true.mp hCc
        exact .inr ⟨A_new, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨w, List.mem_flatMap.mpr ⟨C, hC, hwC⟩, hwc⟩⟩
      · have hv_bm_f : v.containsBorrowMut ℓ_ext = Bool.false := Bool.eq_false_iff.mpr hv_bm
        have hpin_m := hpin.of_update hlook hupd huniq rfl rfl (by rw [hv_bm_f]; intro h0; cases h0)
        exact hpin_m.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨B, List.mem_append_left _ hB, hm⟩
  have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω_l h; rw [hlook] at hroot
  cases hrt : Ω_l.lookup (LLBCSharp.Hole.ofRoot h.root) with
  | none => simp [hrt] at hroot
  | some v_r =>
    rw [hrt, Option.bind_some] at hroot
    have hvh : v_r.lookup (LLBCSharp.holeToValHole h) = some v := hroot.symm
    obtain ⟨v_r', hv_upd, hr_upd⟩ := (LLBCSharp.IrisWP.State.update_eq_root_valUpdate_of_lookup hrt).mp hupd
    cases hr_eq : h.root with
    | abs aid idx =>
      have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
        intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
      rw [hin hr_eq] at hnotInAbs; cases hnotInAbs
    | id id₀ =>
      rw [hr_eq] at hrt hr_upd
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, LLBCSharp.State.update, Option.some.injEq] at hrt hr_upd
      have hnot_dead : ∀ x, deadVar = some x → id₀ = .var x → False := by
        intro x hx rfl
        obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt] at hvd; injection hvd with hEq; subst hEq
        obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdk
        rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
        · rw [h0] at hvh; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh; subst hvh
          cases v_r <;> simp [LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor] at hmove <;> simp [valDeadRk] at hm
        · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases v_r <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
      rcases hV.envOk id₀ v_r hrt with ⟨x, hx, hid⟩ | ⟨⟨y, hy, rfl⟩, hcar_r⟩ | hgb_r
      · exact False.elim (hnot_dead x hx hid)
      · rcases carrierAt_lens v_r hcar_r hvh with ⟨hh, _⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
        · have hhere := hh (by rw [holeToValHole_insideBorrowedValue]; exact hnotInBor)
          rw [hhere] at hvh hv_upd
          simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hvh hv_upd
          subst hvh; subst hv_upd; subst hr_upd
          obtain ⟨ℓ_c, w, k, ρ, rfl, _, _, hb_c, hf_c, hk_pos, rfl, hty_m, hdist, ⟨rest, hvals_eq, hrest⟩, hprojs_eq⟩ :=
            toAbs_movable_carrier htoAbs hmove hmutPlain hnoSymB hcar_r hty_v
          let R' := (R.shift 0).setSym σ 1
          have hV'_Ω : ValidBipolarRank allowBot deadVar ex none 0 R' Ω_l :=
            (hV.dropExt.shift 0).congr_setSym_fresh hfreshSym (Nat.succ_pos 0) (by dsimp [RankCtx.shift]; omega)
          have hV'_mid : ValidBipolarRank allowBot deadVar ex none 0 R' (Ω_l.set (.var y) (.symB σ (.refMut ρ .int))) := {
            wf := hV'_Ω.wf, wfCap := (fun h => nomatch h), exDisj := hV'_Ω.exDisj,
            exMode := hV'_Ω.exMode, extMode := hV'_Ω.extMode
            deadOk := fun x hx => by
              have hne : (LLBCSharp.Ident.var x == .var y) = Bool.false := beq_false_of_ne fun he => by
                injection he with hxy; exact hnot_dead x hx (congrArg LLBCSharp.Ident.var hxy.symm)
              simpa [LLBCSharp.State.set_apply, hne] using hV'_Ω.deadOk x hx
            envOk := fun id' w' hw' => by
              simp only [LLBCSharp.State.set_apply] at hw'
              by_cases hid : id' == .var y
              · have heq := beq_iff_eq.mp hid; subst heq
                simp only [hid, ↓reduceIte, Option.some.injEq] at hw'; subst hw'
                exact .inr (.inl ⟨⟨y, hy, rfl⟩, ⟨1, by simp [valCarrierRk, peelLoanShr, hty_m, R', RankCtx.setSym],
                  Nat.succ_pos 0⟩, trivial⟩)
              · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hw'; exact hV'_Ω.envOk id' w' hw'
            absValOk := hV'_Ω.absValOk, absProjOk := hV'_Ω.absProjOk, staticOk := hV'_Ω.staticOk
            extLoanOk := fun _ h => nomatch h }
          have hV'_push := hV'_mid.of_pushAbs (A := A_new)
            (fun u hu => by
              dsimp only [A_new] at hu; rw [hvals_eq] at hu
              rcases List.mem_cons.mp hu with rfl | hrest_u
              · refine .inr (.inr ⟨by simp [R', RankCtx.setSym, RankCtx.shift, hb_c], fun n' hn' => ?_, trivial⟩)
                have hfk : R'.fwd ℓ_c = some (k + 1) := by
                  have hki : insertAbove 0 k = k + 1 := by dsimp [insertAbove]; split <;> omega
                  simp [R', RankCtx.setSym, RankCtx.shift, hf_c, hki]
                injection hfk.symm.trans hn' with hEq; subst hEq
                refine .inr ⟨0, 1, .inr (.inl ⟨σ, .refMut ρ .int, [ρ], ?_, by simp [R', RankCtx.setSym]⟩), by omega⟩
                dsimp only [A_new]; rw [hprojs_eq, hdist]; simp
              · exact .inr (.inr (valAbsSubGuard_of_hasNoLoansOrBorrows (hrest u hrest_u))))
            (fun p hp => by
              dsimp only [A_new] at hp; rw [hprojs_eq, List.nil_append] at hp
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; trivial)
            (fun hs => by rw [hstat_A] at hs; cases hs)
            (fun _ h => nomatch h)
          exact ⟨R', hext_push R' hV'_push fun ℓ' hne => by
            obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
            simp [R', RankCtx.setSym, RankCtx.shift, hn]⟩
        · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
        · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
      · rcases valBipolar_lens v_r hgb_r hvh with ⟨hg_v, hup⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
        · subst hr_upd
          have hσ_none : R.sym σ = none := hfreshS σ hfreshSym
          have hgb_r' := hup (.symB σ τ) v_r' hv_upd (.inl (by rw [holeToValHole_insideBorrowedValue]; exact hnotInBor)) hσ_none
          have hV_mid : ValidBipolarRank allowBot deadVar ex none 0 R (Ω_l.set id₀ v_r') := {
            wf := hV.wf, wfCap := (fun h => nomatch h), exDisj := hV.exDisj,
            exMode := hV.exMode, extMode := (fun h => nomatch h)
            deadOk := fun x hx => by
              have hne : (LLBCSharp.Ident.var x == id₀) = Bool.false := beq_false_of_ne fun he => hnot_dead x hx he.symm
              simpa [LLBCSharp.State.set_apply, hne] using hV.deadOk x hx
            envOk := fun id' w' hw' => by
              simp only [LLBCSharp.State.set_apply] at hw'
              by_cases hid : id' == id₀
              · simp only [hid, ↓reduceIte, Option.some.injEq] at hw'; subst hw'; exact .inr (.inr hgb_r')
              · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hw'; exact hV.envOk id' w' hw'
            absValOk := hV.absValOk, absProjOk := hV.absProjOk, staticOk := hV.staticOk
            extLoanOk := fun _ h => nomatch h }
          obtain ⟨hvals_ok, hprojs_nil⟩ :=
            toAbs_movable_bipolar ((Ω_l.set id₀ v_r').pushAbs A_new).abs A_new htoAbs hmove hmutPlain hnoSymB hg_v
          have hV_push := hV_mid.of_pushAbs (A := A_new)
            (fun u hu => .inr (.inr (hvals_ok u hu)))
            (fun p hp => by
              dsimp only [A_new] at hp; rw [hprojs_nil, List.nil_append] at hp
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; trivial)
            (fun hs => by rw [hstat_A] at hs; cases hs)
            (fun _ h => nomatch h)
          exact ⟨R, hext_push R hV_push fun _ => Option.isSome_iff_ne_none.mpr⟩
        · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
        · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib

theorem ValidBipolarRank.of_joinNestedMutBor {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R₀ : RankCtx} {Ω_l Ω_mid : SState} {h : SHole} {ℓ₀ ℓ_pp : SLoan} {v₀ : SVal}
    {σ_pp : SSymId} {τ_in : STy} {id_outer id_pipe id_main : LLBCSharp.AbsId}
    {regions_outer : List LLBCSharp.RegionVar} {As : List SAbs}
    (hV₀ : ValidBipolarRank allowBot deadVar ex extLoan 0 R₀ Ω_l)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
    (hbor : τ_in.hasBorrows = Bool.true)
    (hflat : τ_in.flatMut = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hmutPlain : v₀.mutBorrowPayloadsPlain = Bool.true)
    (hfreshLoan : Ω_l.FreshLoan ℓ_pp)
    (hfreshSym : Ω_l.FreshSym σ_pp)
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (htoAbs : LLBCSharp.ToAbs v₀ As)
    (hty : LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω_l v₀) τ_in)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnoSymB : v₀.hasNoSymB = Bool.true)
    (hmove : v₀.canMove = Bool.true)
    (hnoStaticReg : regions_outer.contains LLBCSharp.staticRegion = Bool.false)
    (hnoStaticTy : τ_in.containsRegion LLBCSharp.staticRegion = Bool.false) :
    ∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R'
      (((Ω_mid.pushAbs
        { absId := id_outer, regions := regions_outer,
          vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
          projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }).pushAbs
        { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
          projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                   τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
          waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
        { absId := id_main, regions := τ_in.distinctRegions,
          vals := As.flatMap LLBCSharp.RegionAbs.vals,
          projs := As.flatMap LLBCSharp.RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
          waitsOn := [id_pipe], edgeOutTys := [] }) := by
  obtain ⟨R, hV, hfreshL, hfreshS⟩ := hV₀.trim
  have hty_v₀ : LLBCSharp.EqUpToRegions v₀.ty τ_in := LLBCSharp.eqUpToRegions_stateValTy_iff.mp hty
  have hv₀_not_int : (v₀.ty == .int) = Bool.false := Bool.eq_false_iff.mpr fun hi => by
    have ht := ty_eq_int_of_eqUpToRegions ((beq_iff_eq.mp hi ▸ hty_v₀).symm)
    rw [ht] at hbor; cases hbor
  have hne_0pp : ℓ₀ ≠ ℓ_pp := fun he => hfreshLoan
    (LLBCSharp.State.containsLoan_of_containsBorrowMut (containsBorrowMut_of_lookup hlook (by simp [LLBCSharp.Val.containsBorrowMut, he])))
  have ⟨_, hlm_sub, hls_sub, hbm_pres⟩ := toAbs_preserves_loans_and_borrowMut htoAbs
  let A_outer : SAbs := {
    absId := id_outer, regions := regions_outer,
    vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in],
    projs := [], waitsOn := [], edgeOutTys := [(id_pipe, [])] }
  let A_pipe : SAbs := {
    absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
    projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
             τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
    waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }
  let A_main : SAbs := {
    absId := id_main, regions := τ_in.distinctRegions,
    vals := As.flatMap LLBCSharp.RegionAbs.vals,
    projs := As.flatMap LLBCSharp.RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
    waitsOn := [id_pipe], edgeOutTys := [] }
  have hnoStaticDist : τ_in.distinctRegions.contains LLBCSharp.staticRegion = Bool.false := by
    cases hc : τ_in.distinctRegions.contains LLBCSharp.staticRegion; · rfl
    have hm : LLBCSharp.staticRegion ∈ τ_in.allRegions :=
      (LLBCSharp.IrisWP.Ty.mem_distinctRegions τ_in LLBCSharp.staticRegion).mp (List.contains_iff_mem.mp hc)
    rw [← LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false hnoStaticTy] at hm
    simp [LLBCSharp.Ty.nonStaticRegions] at hm
  have hstat_O : A_outer.isStatic = Bool.false := isStatic_false_of_not_contains hnoStaticReg
  have hstat_P : A_pipe.isStatic = Bool.false := isStatic_false_of_not_contains hnoStaticDist
  have hstat_M : A_main.isStatic = Bool.false := isStatic_false_of_not_contains hnoStaticDist
  have hext_push3 : ∀ (R' : RankCtx),
      ValidBipolarRank allowBot deadVar ex none 0 R' (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main) →
      (∀ ℓ', R.fwd ℓ' ≠ none → (R'.fwd ℓ').isSome = Bool.true) →
      ValidBipolarRank allowBot deadVar ex extLoan 0 R' (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main) := by
    intro R' hV_p hfwd_pres
    refine hV_p.restoreExt hV.extMode fun ℓ_ext hext => ?_
    obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
    have hne_ext_pp : ℓ_ext ≠ ℓ_pp := (hpin.ne_of_freshLoan hfreshLoan).symm
    have hbf_pp : (ℓ_ext == ℓ_pp) = Bool.false := beq_false_of_ne hne_ext_pp
    have hv₀_look : Ω_l.lookup (.step h .borrowMut) = some v₀ := by simp [LLBCSharp.State.lookup, hlook]
    have hv₀_nlm : v₀.containsLoanMut ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hv₀_look hc)
    have hv₀_nls : v₀.containsLoanShr ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hv₀_look hc)
    refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfwd_pres ℓ_ext (Option.isSome_iff_ne_none.mp hfs)⟩
    · rcases hc with henv | ⟨B, hB, hBc⟩
      · exact (containsLoanMut_of_update_imp hupd (.inl henv)).elim hpin.1
          (by simp [LLBCSharp.Val.containsLoanMut])
      · simp only [LLBCSharp.State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with ((hB₀ | rfl) | rfl) | rfl
        · exact (containsLoanMut_of_update_imp hupd (.inr ⟨B, hB₀, hBc⟩)).elim hpin.1
            (by simp [LLBCSharp.Val.containsLoanMut])
        · simp [A_outer, LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, hbf_pp] at hBc
        · simp [A_pipe, LLBCSharp.RegionAbs.containsLoanMut] at hBc
        · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hBc
          obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
          rw [hlm_sub ℓ_ext ⟨C, hC, List.any_eq_true.mpr ⟨w, hwC, hwc⟩⟩] at hv₀_nlm; cases hv₀_nlm
    · rcases hc with henv | ⟨B, hB, hBc⟩
      · exact (containsLoanShr_of_update_imp hupd (.inl henv)).elim hpin.2.1
          (by simp [LLBCSharp.Val.containsLoanShr])
      · simp only [LLBCSharp.State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with ((hB₀ | rfl) | rfl) | rfl
        · exact (containsLoanShr_of_update_imp hupd (.inr ⟨B, hB₀, hBc⟩)).elim hpin.2.1
            (by simp [LLBCSharp.Val.containsLoanShr])
        · simp [A_outer, LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr] at hBc
        · simp [A_pipe, LLBCSharp.RegionAbs.containsLoanShr] at hBc
        · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hBc
          obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
          rw [hls_sub ℓ_ext ⟨C, hC, List.any_eq_true.mpr ⟨w, hwC, hwc⟩⟩] at hv₀_nls; cases hv₀_nls
    · by_cases heq₀ : ℓ_ext = ℓ₀
      · subst heq₀
        refine .inr ⟨A_outer, ?_, by simp [A_outer, LLBCSharp.RegionAbs.containsBorrowMut, LLBCSharp.Val.containsBorrowMut]⟩
        simp [LLBCSharp.State.pushAbs]
      · by_cases hv₀_bm : v₀.containsBorrowMut ℓ_ext = Bool.true
        · obtain ⟨C, hC, hCc⟩ := hbm_pres ℓ_ext hv₀_bm
          obtain ⟨w, hwC, hwc⟩ := List.any_eq_true.mp hCc
          refine .inr ⟨A_main, by simp [LLBCSharp.State.pushAbs], ?_⟩
          exact List.any_eq_true.mpr ⟨w, List.mem_flatMap.mpr ⟨C, hC, hwC⟩, hwc⟩
        · have hbf₀ : (ℓ_ext == ℓ₀) = Bool.false := beq_false_of_ne heq₀
          have hv₀_bm_f : v₀.containsBorrowMut ℓ_ext = Bool.false := Bool.eq_false_iff.mpr hv₀_bm
          have hpin_m := hpin.of_update hlook hupd huniq rfl rfl
            (by simp [LLBCSharp.Val.containsBorrowMut, hbf₀, hv₀_bm_f])
          exact hpin_m.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨B, by simp [LLBCSharp.State.pushAbs, hB], hm⟩
  -- Extract `ValBipolarGuard allowBot R (.borrowMut ℓ₀ v₀)` from `hlook`
  have hg_bor : ValBipolarGuard allowBot R (.borrowMut ℓ₀ v₀) := by
    have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω_l h; rw [hlook] at hroot
    cases hrt : Ω_l.lookup (LLBCSharp.Hole.ofRoot h.root) with
    | none => simp [hrt] at hroot
    | some v_r =>
      rw [hrt, Option.bind_some] at hroot
      have hvh : v_r.lookup (LLBCSharp.holeToValHole h) = some (.borrowMut ℓ₀ v₀) := hroot.symm
      cases hr_eq : h.root with
      | abs aid idx =>
        have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
          intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
        rw [hin hr_eq] at hnotInAbs; cases hnotInAbs
      | id id₀ =>
        rw [hr_eq] at hrt; simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hrt
        rcases hV.envOk id₀ v_r hrt with ⟨x, hx, rfl⟩ | ⟨_, hcar_r⟩ | hgb_r
        · obtain ⟨vd, hvd, hdk⟩ := hV.deadOk x hx; rw [hrt] at hvd; injection hvd with hEq; subst hEq
          obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp hdk
          rcases LLBCSharp.Hole.ValHole.cases_head (LLBCSharp.holeToValHole h) with h0 | ⟨δ, _, h1⟩
          · rw [h0] at hvh; simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hvh; subst hvh; simp [valDeadRk] at hm
          · rw [h1, LLBCSharp.Val.lookup_prepend] at hvh; cases v_r <;> simp [valDeadRk] at hm <;> cases δ <;> simp [LLBCSharp.Val.lookup] at hvh
        · rcases carrierAt_lens v_r hcar_r hvh with ⟨_, _, _, ⟨⟨_, hk, _⟩, _⟩, _⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
          · simp [valCarrierRk, peelLoanShr, hv₀_not_int] at hk
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
        · rcases valBipolar_lens v_r hgb_r hvh with ⟨hgu, _⟩ | ⟨hib, _⟩ | ⟨hib, _⟩
          · exact hgu
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
          · rw [holeToValHole_insideBorrowedValue, hnotInBor] at hib; cases hib
  dsimp only [ValBipolarGuard] at hg_bor
  cases hb₀ : R.bwd ℓ₀ with
  | none =>
    rw [hb₀] at hg_bor
    have hf₀ : R.fwd ℓ₀ = none := by
      cases hf : R.fwd ℓ₀; · rfl
      obtain ⟨_, hj, _⟩ := hg_bor.1 _ hf
      cases v₀ <;> simp [LLBCSharp.Val.canMove, LLBCSharp.Val.canTakeMutBor] at hmove <;> simp [valDeadRk] at hj
    have hRpp : R.bwd ℓ_pp = none ∧ R.fwd ℓ_pp = none := hfreshL ℓ_pp hfreshLoan
    have hσ_none : R.sym σ_pp = none := hfreshS σ_pp hfreshSym
    have hV_mid : ValidBipolarRank allowBot deadVar ex none 0 R Ω_mid :=
      hV.dropExt.of_hole_update_same_rank hlook hupd huniq (.inl hnotInBor)
        (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, hv₀_not_int] at hk)
        (fun _ => by
          dsimp only [ValBipolarGuard]; rw [hRpp.1]
          exact ⟨(fun _ hn => nomatch hRpp.2.symm.trans hn), fun _ => hσ_none⟩)
        (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
        (fun h1 => by rw [hnotInAbs] at h1; cases h1) (fun _ h => nomatch h)
        (fun h1 => by rw [hnotInAbs] at h1; cases h1)
        (fun h1 => by rw [hnotInAbs] at h1; cases h1) (fun _ => rfl)
        (fun _ h => nomatch h) (fun h1 => by rw [hnotInAbs] at h1; cases h1)
    have hV₁ := hV_mid.of_pushAbs (A := A_outer)
      (fun u hu => by
        simp only [A_outer, List.mem_cons, List.not_mem_nil, _root_.or_false] at hu
        rcases hu with rfl | rfl
        · exact .inr (.inr ⟨hb₀, (fun _ hn => nomatch hf₀.symm.trans hn), trivial⟩)
        · exact .inr (.inr hRpp.1))
      (fun _ hp => by cases hp)
      (fun hs => by rw [hstat_O] at hs; cases hs) (fun _ h => nomatch h)
    have hV₂ := hV₁.of_pushAbs (A := A_pipe)
      (fun _ hu => by cases hu)
      (fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1; trivial
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp2
          exact ⟨hflat, fun _ hm => by rw [hRpp.1] at hm; cases hm⟩)
      (fun hs => by rw [hstat_P] at hs; cases hs) (fun _ h => nomatch h)
    obtain ⟨hvals_m, hprojs_nil⟩ :=
      toAbs_movable_bipolar (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main).abs A_main
        htoAbs hmove hmutPlain hnoSymB (hg_bor.2 hf₀)
    have hV₃ := hV₂.of_pushAbs (A := A_main)
      (fun u hu => .inr (.inr (hvals_m u hu)))
      (fun p hp => by
        dsimp only [A_main] at hp; rw [hprojs_nil, List.nil_append] at hp
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; trivial)
      (fun hs => by rw [hstat_M] at hs; cases hs) (fun _ h => nomatch h)
    exact ⟨R, hext_push3 R hV₃ fun _ => Option.isSome_iff_ne_none.mpr⟩
  | some m =>
    rw [hb₀] at hg_bor
    obtain ⟨hf₀, hcar_v₀⟩ := hg_bor
    have hm_lt : m < R.bound := hV.wf.2.1 ℓ₀ m hb₀
    obtain ⟨ℓ_c, w, k, ρ, rfl, _, _, hb_c, hf_c, hmk, rfl, hty_m, hdist, ⟨rest, hvals_eq, hrest⟩, hprojs_eq⟩ :=
      toAbs_movable_carrier htoAbs hmove hmutPlain hnoSymB hcar_v₀ hty_v₀
    have hRpp : R.bwd ℓ_pp = none ∧ R.fwd ℓ_pp = none := hfreshL ℓ_pp hfreshLoan
    have hne_cpp : ℓ_c ≠ ℓ_pp := fun he => by subst he; rw [hRpp.2] at hf_c; cases hf_c
    have hnoEnv_pp : ∀ id w', Ω_l id = some w' → valUsesRankedLoan ℓ_pp w' = Bool.false :=
      fun id w' hw' => valUsesRankedLoan_false_of_containsLoan_false
        (Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id, w', hw', hc⟩))
    have hnoAbs_pp : ∀ B ∈ Ω_l.abs, B.containsLoan ℓ_pp = Bool.false :=
      fun B hB => Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩)
    let R₁ := (R.shift m).setBwd ℓ_pp (m + 1)
    have hV₁_Ω : ValidBipolarRank allowBot deadVar ex none 0 R₁ Ω_l :=
      (hV.dropExt.shift m).congr_except_loan ℓ_pp
        (RankCtx.setBwd_wf (RankCtx.shift_wf hV.wf m) (by simp [RankCtx.shift, hRpp.2]) (Nat.add_lt_add_right hm_lt 1))
        (RankCtx.agreeExcept_setBwd _ _ (m + 1)) hnoEnv_pp hnoAbs_pp (fun _ h => nomatch h)
    let R₂ := (R₁.shift (m + 1)).setSym σ_pp (m + 2)
    have hV₂_Ω : ValidBipolarRank allowBot deadVar ex none 0 R₂ Ω_l :=
      (hV₁_Ω.shift (m + 1)).congr_setSym_fresh hfreshSym (by omega)
        (by dsimp [R₁, RankCtx.setBwd, RankCtx.shift]; omega)
    have hb₀_2 : R₂.bwd ℓ₀ = some m := by
      simp [R₂, R₁, RankCtx.setSym, RankCtx.setBwd, hne_0pp, RankCtx.shift, hb₀, insertAbove]
    have hf₀_2 : R₂.fwd ℓ₀ = none := by
      simp [R₂, R₁, RankCtx.setSym, RankCtx.setBwd, RankCtx.shift, hf₀]
    have hb_pp_2 : R₂.bwd ℓ_pp = some (m + 1) := by
      simp [R₂, R₁, RankCtx.setSym, RankCtx.setBwd, RankCtx.shift, insertAbove]
    have hf_pp_2 : R₂.fwd ℓ_pp = none := by
      simp [R₂, R₁, RankCtx.setSym, RankCtx.setBwd, RankCtx.shift, hRpp.2]
    have hσ_2 : R₂.sym σ_pp = some (m + 2) := by simp [R₂, RankCtx.setSym]
    have hb_c_2 : R₂.bwd ℓ_c = none := by
      simp [R₂, R₁, RankCtx.setSym, RankCtx.setBwd, hne_cpp, RankCtx.shift, hb_c]
    have hf_c_2 : R₂.fwd ℓ_c = some (k + 2) := by
      have hk1 : insertAbove m k = k + 1 := by dsimp [insertAbove]; split <;> omega
      have hk2 : insertAbove (m + 1) (k + 1) = k + 2 := by dsimp [insertAbove]; split <;> omega
      simp [R₂, R₁, RankCtx.setSym, RankCtx.setBwd, RankCtx.shift, hf_c, hk1, hk2]
    have hV₂_mid : ValidBipolarRank allowBot deadVar ex none 0 R₂ Ω_mid :=
      hV₂_Ω.of_hole_update_same_rank hlook hupd huniq (.inl hnotInBor)
        (fun _ _ ⟨⟨_, hk0, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr, hv₀_not_int] at hk0)
        (fun _ => by
          dsimp only [ValBipolarGuard]; rw [hb_pp_2]
          exact ⟨hf_pp_2, ⟨m + 2, by simp [valCarrierRk, peelLoanShr, hty_m, hσ_2], Nat.lt_succ_self (m + 1)⟩, trivial⟩)
        (fun _ ⟨_, hm0, _⟩ => by simp [valDeadRk] at hm0)
        (fun h1 => by rw [hnotInAbs] at h1; cases h1) (fun _ h => nomatch h)
        (fun h1 => by rw [hnotInAbs] at h1; cases h1)
        (fun h1 => by rw [hnotInAbs] at h1; cases h1) (fun _ => rfl)
        (fun _ h => nomatch h) (fun h1 => by rw [hnotInAbs] at h1; cases h1)
    have hV_o := hV₂_mid.of_pushAbs (A := A_outer)
      (fun u hu => by
        simp only [A_outer, List.mem_cons, List.not_mem_nil, _root_.or_false] at hu
        rcases hu with rfl | rfl
        · exact .inl ⟨ℓ₀, .refMut ρ .int, m, rfl, hb₀_2, hf₀_2, hty_m⟩
        · exact .inr (.inl ⟨ℓ_pp, .refMut ρ .int, m + 1, rfl, hb_pp_2, hf_pp_2, hty_m⟩))
      (fun _ hp => by cases hp)
      (fun hs => by rw [hstat_O] at hs; cases hs) (fun _ h => nomatch h)
    have hV_p := hV_o.of_pushAbs (A := A_pipe)
      (fun _ hu => by cases hu)
      (fun p hp => by
        dsimp only [A_pipe] at hp; rw [hdist] at hp
        simp only [List.map_cons, List.map_nil, List.singleton_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
        rcases hp with rfl | rfl
        · trivial
        · refine ⟨hflat, fun m' hm' => ?_⟩
          injection hb_pp_2.symm.trans hm' with hEq; subst hEq
          refine ⟨hty_m, by simp [LLBCSharp.Ty.containsAnyRegion, LLBCSharp.Ty.containsRegion],
            0, m, .inr (.inr ⟨ℓ₀, .refMut ρ .int, [ρ], ?_, hb₀_2⟩), Nat.lt_succ_self m⟩
          dsimp only [A_pipe]; rw [hdist]; simp)
      (fun hs => by rw [hstat_P] at hs; cases hs) (fun _ h => nomatch h)
    have hV_m := hV_p.of_pushAbs (A := A_main)
      (fun u hu => by
        dsimp only [A_main] at hu; rw [hvals_eq] at hu
        rcases List.mem_cons.mp hu with rfl | hrest_u
        · refine .inr (.inr ⟨hb_c_2, fun n' hn' => ?_, trivial⟩)
          injection hf_c_2.symm.trans hn' with hEq; subst hEq
          refine .inr ⟨0, m + 2, .inr (.inl ⟨σ_pp, .refMut ρ .int, [ρ], ?_, hσ_2⟩), by omega⟩
          dsimp only [A_main]; rw [hprojs_eq, hdist]; simp
        · exact .inr (.inr (valAbsSubGuard_of_hasNoLoansOrBorrows (hrest u hrest_u))))
      (fun p hp => by
        dsimp only [A_main] at hp; rw [hprojs_eq, List.nil_append] at hp
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; trivial)
      (fun hs => by rw [hstat_M] at hs; cases hs) (fun _ h => nomatch h)
    exact ⟨R₂, hext_push3 R₂ hV_m fun ℓ' hne => by
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne
      simp [R₂, R₁, RankCtx.setSym, RankCtx.setBwd, RankCtx.shift, hn]⟩

theorem mergeAbs_waitsOn_mem_of_mem {A₀ A₁ A : SAbs}
    (h : LLBCSharp.MergeAbs A₀ A₁ A) {w : LLBCSharp.AbsId}
    (hw : w ∈ A₀.waitsOn ∨ w ∈ A₁.waitsOn)
    (hne₀ : w ≠ A₀.absId) (hne₁ : w ≠ A₁.absId) (hneA : w ≠ A.absId) :
    w ∈ A.waitsOn := by
  induction h with
  | union _ _ _ _ _ =>
    rw [LLBCSharp.mem_dedupAbsIdsAux]
    refine ⟨List.mem_filter.mpr ⟨List.mem_append.mpr hw, ?_⟩, List.not_mem_nil⟩
    simp [bne_iff_ne, hne₀, hne₁, hneA]
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ ih => exact ih hw hne₀ hne₁ hneA

theorem mergeAbs_containsLoanMut_lost {A₀ A₁ A : SAbs}
    (h : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : SLoan}
    (hhas : A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true)
    (hlost : A.containsLoanMut ℓ = Bool.false) :
    ∃ τ, LLBCSharp.Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals := by
  induction h with
  | union _ _ _ _ _ =>
    simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_append, Bool.or_eq_false_iff] at hhas hlost
    rcases hhas with h0 | h1
    · rw [hlost.1] at h0; cases h0
    · rw [hlost.2] at h1; cases h1
  | @mutCancel A₀ A₁ A ℓ_c τ_c pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    by_cases heq : ℓ = ℓ_c
    · subst heq; exact ⟨τ_c, by rw [hvals₁]; simp⟩
    · have hbf : (ℓ == ℓ_c) = Bool.false := beq_false_of_ne heq
      have hhas' : ({ A₀ with vals := pre₀ ++ suf₀ } : SAbs).containsLoanMut ℓ = Bool.true ∨
          ({ A₁ with vals := pre₁ ++ suf₁ } : SAbs).containsLoanMut ℓ = Bool.true := by
        rcases hhas with h0 | h1
        · left; simp only [LLBCSharp.RegionAbs.containsLoanMut] at h0 ⊢
          rw [hvals₀] at h0; simpa [LLBCSharp.Val.containsLoanMut, hbf] using h0
        · right; simp only [LLBCSharp.RegionAbs.containsLoanMut] at h1 ⊢
          rw [hvals₁] at h1; simpa [LLBCSharp.Val.containsLoanMut] using h1
      obtain ⟨τ, hm⟩ := ih hhas' hlost
      refine ⟨τ, ?_⟩; rw [hvals₁]
      exact (List.mem_append.mp hm).elim (fun hp => List.mem_append_left _ (List.mem_append_left _ hp))
        (List.mem_append_right _)
  | @sharedCancel A₀ A₁ A ℓ_c τ_c v_c pre₁ suf₁ _ hvals₁ _ ih =>
    have hhas' : A₀.containsLoanMut ℓ = Bool.true ∨
        ({ A₁ with vals := pre₁ ++ suf₁ } : SAbs).containsLoanMut ℓ = Bool.true :=
      hhas.imp_right fun h1 => by
        simp only [LLBCSharp.RegionAbs.containsLoanMut] at h1 ⊢
        rw [hvals₁] at h1; simpa [LLBCSharp.Val.containsLoanMut] using h1
    obtain ⟨τ, hm⟩ := ih hhas' hlost
    refine ⟨τ, ?_⟩; rw [hvals₁]
    exact (List.mem_append.mp hm).elim (fun hp => List.mem_append_left _ (List.mem_append_left _ hp))
      (List.mem_append_right _)
  | projCancel _ _ _ _ _ ih => exact ih hhas hlost

theorem mergeAbs_projLoans_lost {A₀ A₁ A : SAbs}
    (h : LLBCSharp.MergeAbs A₀ A₁ A) {σ : SSymId} {τ : STy} {Rr : List LLBCSharp.RegionVar}
    (hhas : LLBCSharp.AbsProj.projLoans σ τ Rr ∈ A₀.projs ∨ LLBCSharp.AbsProj.projLoans σ τ Rr ∈ A₁.projs)
    (hlost : ∀ τ_a R_a, LLBCSharp.AbsProj.projLoans σ τ_a R_a ∉ A.projs) :
    ∃ τ' R', LLBCSharp.AbsProj.projBorrows σ τ' R' ∈ A₁.projs := by
  induction h with
  | union _ _ _ _ _ =>
    exact False.elim (hlost τ Rr (List.mem_append.mpr hhas))
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih hhas hlost
  | @projCancel A₀ A₁ A σ_c τ_c τ_c' R_c R_c' pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ _ _ ih =>
    by_cases heq : σ = σ_c
    · subst heq; exact ⟨τ_c', R_c', by rw [hprojs₁]; simp⟩
    · have hhas' : LLBCSharp.AbsProj.projLoans σ τ Rr ∈ pre₀ ++ suf₀ ∨
          LLBCSharp.AbsProj.projLoans σ τ Rr ∈ pre₁ ++ suf₁ := by
        rcases hhas with h0 | h1
        · left; rw [hprojs₀] at h0
          rcases List.mem_append.mp h0 with hp0 | hs0
          · rcases List.mem_append.mp hp0 with hp | hmid
            · exact List.mem_append_left _ hp
            · simp only [List.mem_singleton, LLBCSharp.AbsProj.projLoans.injEq] at hmid
              exact False.elim (heq hmid.1)
          · exact List.mem_append_right _ hs0
        · right; rw [hprojs₁] at h1
          rcases List.mem_append.mp h1 with hp1 | hs1
          · rcases List.mem_append.mp hp1 with hp | hmid
            · exact List.mem_append_left _ hp
            · simp at hmid
          · exact List.mem_append_right _ hs1
      obtain ⟨τ', R', hm⟩ := ih hhas' hlost
      refine ⟨τ', R', ?_⟩; rw [hprojs₁]
      exact (List.mem_append.mp hm).elim (fun hp => List.mem_append_left _ (List.mem_append_left _ hp))
        (List.mem_append_right _)

theorem mergeAbs_pendingProjLoans_preserved {A₀ A₁ A : SAbs}
    (h : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : SLoan} {τ : STy} {Rr : List LLBCSharp.RegionVar}
    (hhas : LLBCSharp.AbsProj.pendingProjLoans ℓ τ Rr ∈ A₀.projs ∨
            LLBCSharp.AbsProj.pendingProjLoans ℓ τ Rr ∈ A₁.projs) :
    LLBCSharp.AbsProj.pendingProjLoans ℓ τ Rr ∈ A.projs := by
  induction h with
  | union _ _ _ _ _ => exact List.mem_append.mpr hhas
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih hhas
  | @projCancel A₀ A₁ A _ _ _ _ _ pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ _ _ ih =>
    refine ih (hhas.imp (fun h0 => ?_) (fun h1 => ?_))
    · rw [hprojs₀] at h0; simpa using h0
    · rw [hprojs₁] at h1; simpa using h1

theorem mergeAbs_containsBorrowMut_preserved_of_no_loanMut {A₀ A₁ A : SAbs}
    (h : LLBCSharp.MergeAbs A₀ A₁ A) {ℓ : SLoan}
    (hnoLoan : A₀.containsLoanMut ℓ = Bool.false)
    (hhas : A₀.containsBorrowMut ℓ = Bool.true ∨ A₁.containsBorrowMut ℓ = Bool.true) :
    A.containsBorrowMut ℓ = Bool.true := by
  induction h with
  | union _ _ _ _ _ =>
    simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true]
    exact hhas
  | @mutCancel A₀ A₁ A ℓ_c τ_c pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hne : ℓ ≠ ℓ_c := fun he => by
      subst he; unfold LLBCSharp.RegionAbs.containsLoanMut at hnoLoan
      rw [hvals₀] at hnoLoan; simp [LLBCSharp.Val.containsLoanMut] at hnoLoan
    have hbf : (ℓ == ℓ_c) = Bool.false := beq_false_of_ne hne
    have hno' : ({ A₀ with vals := pre₀ ++ suf₀ } : SAbs).containsLoanMut ℓ = Bool.false := by
      simp only [LLBCSharp.RegionAbs.containsLoanMut] at hnoLoan ⊢
      rw [hvals₀] at hnoLoan; simpa [LLBCSharp.Val.containsLoanMut, hbf] using hnoLoan
    refine ih hno' (hhas.imp (fun h0 => ?_) (fun h1 => ?_))
    · simp only [LLBCSharp.RegionAbs.containsBorrowMut] at h0 ⊢
      rw [hvals₀] at h0; simpa [LLBCSharp.Val.containsBorrowMut] using h0
    · simp only [LLBCSharp.RegionAbs.containsBorrowMut] at h1 ⊢
      rw [hvals₁] at h1; simpa [LLBCSharp.Val.containsBorrowMut, hbf] using h1
  | @sharedCancel A₀ A₁ A _ _ _ pre₁ suf₁ _ hvals₁ _ ih =>
    refine ih hnoLoan (hhas.imp_right fun h1 => ?_)
    simp only [LLBCSharp.RegionAbs.containsBorrowMut] at h1 ⊢
    rw [hvals₁] at h1; simpa [LLBCSharp.Val.containsBorrowMut] using h1
  | projCancel _ _ _ _ _ ih => exact ih hnoLoan hhas

theorem ValidBipolarRank.of_mergeAbs_core {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω_l : SState} {A₀ A₁ A₀_w A_m A_out : SAbs} (rw : SAbs → SAbs)
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (_hne : A₀.absId ≠ A₁.absId)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_out.absId)
    (hmerge : LLBCSharp.MergeAbs A₀_w A₁ A_m)
    (hA₀_w : A₀_w.absId = A₀.absId ∧ A₀_w.regions = A₀.regions ∧ A₀_w.vals = A₀.vals ∧ A₀_w.projs = A₀.projs ∧
      ∀ w ∈ A₀.waitsOn, w ≠ A₁.absId → w ∈ A₀_w.waitsOn)
    (hA_out : A_out.absId = A_m.absId ∧ A_out.regions = A_m.regions ∧ A_out.vals = A_m.vals ∧
      A_out.projs = A_m.projs ∧ A_out.waitsOn = A_m.waitsOn)
    (hrw_meta : ∀ C, (rw C).absId = C.absId ∧ (rw C).regions = C.regions ∧ (rw C).vals = C.vals ∧ (rw C).projs = C.projs)
    (hrw_edge : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      ∀ w ∈ C.waitsOn, (w = A₀.absId ∨ w = A₁.absId → A_out.absId ∈ (rw C).waitsOn) ∧
        (w ≠ A₀.absId → w ≠ A₁.absId → w ∈ (rw C).waitsOn)) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R
      ({ (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId with
        abs := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.map rw) }.pushAbs A_out) := by
  have hA₀_mem : A₀ ∈ Ω_l.abs := List.mem_of_find?_eq_some hA₀
  have hA₁_mem : A₁ ∈ Ω_l.abs := List.mem_of_find?_eq_some hA₁
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  let As' := Ω_rem.abs.map rw ++ [A_out]
  let mapM : SAbs → SAbs := fun X =>
    if X.absId == A₀.absId || X.absId == A₁.absId then A_out else rw X
  have hmem_rem : ∀ {X : SAbs}, X ∈ Ω_l.abs → X.absId ≠ A₀.absId → X.absId ≠ A₁.absId → X ∈ Ω_rem.abs := by
    intro X hX h0 h1; simp [Ω_rem, LLBCSharp.State.removeAbs, hX, h0, h1]
  have hblk_merge : ∀ k {X : SAbs}, X ∈ Ω_l.abs → ∀ {fuel},
      AbsBlocked (AbsAnchorLt R) Ω_l.abs fuel k X →
      ∃ f', AbsBlocked (AbsAnchorLt R) As' f' k (mapM X) := by
    refine AbsReach.of_merge (μ := id)
      (fun X hX => ?_)
      (fun X B hX hB hw => ?_)
      (fun k ih_m X hX ⟨m, hin, hmk⟩ => ?_)
    · dsimp only [mapM]
      by_cases h01 : (X.absId == A₀.absId || X.absId == A₁.absId) = Bool.true
      · simp [h01, As']
      · simp only [h01, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h01
        exact List.mem_append_left _ (List.mem_map_of_mem (hmem_rem hX h01.1 h01.2))
    · dsimp only [mapM]
      by_cases hX01 : (X.absId == A₀.absId || X.absId == A₁.absId) = Bool.true
      · simp only [hX01, ↓reduceIte]
        by_cases hB01 : (B.absId == A₀.absId || B.absId == A₁.absId) = Bool.true
        · simp [hB01]
        · simp only [hB01, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hB01
          have hB_rem := hmem_rem hB hB01.1 hB01.2
          have hne_BA : B.absId ≠ A_out.absId := fun he => hfreshAbs ⟨B, hB_rem, he⟩
          right
          rw [(hrw_meta B).1, hA_out.2.2.2.2]
          refine mergeAbs_waitsOn_mem_of_mem hmerge ?_ (hA₀_w.1.symm ▸ hB01.1) hB01.2 (hA_out.1 ▸ hne_BA)
          rcases Bool.or_eq_true _ _ |>.mp hX01 with hX0 | hX1
          · have hEq := eq_of_findAbs?_unique hA₀ huniq₀ hX (beq_iff_eq.mp hX0); subst hEq
            exact .inl (hA₀_w.2.2.2.2 B.absId hw hB01.2)
          · have hEq := eq_of_findAbs?_unique hA₁ huniq₁ hX (beq_iff_eq.mp hX1); subst hEq
            exact .inr hw
      · simp only [hX01, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hX01
        have hed := hrw_edge X hX hX01.1 hX01.2 B.absId hw
        by_cases hB01 : (B.absId == A₀.absId || B.absId == A₁.absId) = Bool.true
        · simp only [hB01, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq] at hB01
          exact .inr (hed.1 hB01)
        · simp only [hB01, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hB01
          rw [(hrw_meta B).1]
          exact .inr (hed.2 hB01.1 hB01.2)
    · dsimp only [mapM]
      by_cases hX01 : (X.absId == A₀.absId || X.absId == A₁.absId) = Bool.true
      · simp only [hX01, ↓reduceIte]
        have hX_or : X = A₀ ∨ X = A₁ :=
          (Bool.or_eq_true _ _ |>.mp hX01).imp
            (fun h0 => eq_of_findAbs?_unique hA₀ huniq₀ hX (beq_iff_eq.mp h0))
            (fun h1 => eq_of_findAbs?_unique hA₁ huniq₁ hX (beq_iff_eq.mp h1))
        have hmapA₁ : mapM A₁ = A_out := by simp [mapM]
        rcases hin with ⟨ℓ, hc, hr⟩ | ⟨σ, τ, Rr, hp, hr⟩ | ⟨ℓ, τ, Rr, hp, hr⟩
        · by_cases hc_out : A_out.containsLoanMut ℓ = Bool.true
          · exact ⟨0, m, .inl ⟨ℓ, hc_out, hr⟩, hmk⟩
          · have hc_out_f : A_m.containsLoanMut ℓ = Bool.false := by
              have hf := Bool.eq_false_iff.mpr hc_out
              simpa [LLBCSharp.RegionAbs.containsLoanMut, hA_out.2.2.1] using hf
            have hhas01 : A₀_w.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true :=
              hX_or.imp (fun hE => by subst hE; simpa [LLBCSharp.RegionAbs.containsLoanMut, hA₀_w.2.2.1] using hc)
                (fun hE => by subst hE; exact hc)
            obtain ⟨τ_b, hbm₁⟩ := mergeAbs_containsLoanMut_lost hmerge hhas01 hc_out_f
            rcases hV.absValOk A₁ hA₁_mem (.borrowMut ℓ (.ignored τ_b)) hbm₁ with
              ⟨_, _, _, hEq, _, hfn, _⟩ | ⟨_, _, _, hEq, _⟩ | hsub
            · injection hEq with h1 _; subst h1; rw [hr] at hfn; cases hfn
            · cases hEq
            · rcases hsub.2.1 m hr with ⟨_, hj, _⟩ | ⟨fl, hfb⟩
              · simp [valDeadRk] at hj
              · obtain ⟨f', hbf'⟩ := ih_m m hmk A₁ hA₁_mem fl hfb
                rw [hmapA₁] at hbf'
                exact ⟨f', hbf'.mono_anchor (fun _ => AbsAnchorLt.mono_le (Nat.le_of_lt hmk))⟩
        · by_cases hp_ex : ∃ τ_a R_a, LLBCSharp.AbsProj.projLoans σ τ_a R_a ∈ A_out.projs
          · obtain ⟨τ_a, R_a, hp_out⟩ := hp_ex
            exact ⟨0, m, .inr (.inl ⟨σ, τ_a, R_a, hp_out, hr⟩), hmk⟩
          · have hlost : ∀ τ_a R_a, LLBCSharp.AbsProj.projLoans σ τ_a R_a ∉ A_m.projs :=
              fun τ_a R_a hm => hp_ex ⟨τ_a, R_a, hA_out.2.2.2.1 ▸ hm⟩
            have hhas01 : LLBCSharp.AbsProj.projLoans σ τ Rr ∈ A₀_w.projs ∨
                LLBCSharp.AbsProj.projLoans σ τ Rr ∈ A₁.projs :=
              hX_or.imp (fun hE => by subst hE; rwa [hA₀_w.2.2.2.1]) (fun hE => by subst hE; exact hp)
            obtain ⟨τ', R', hpb₁⟩ := mergeAbs_projLoans_lost hmerge hhas01 hlost
            obtain ⟨fl, hfb⟩ := hV.absProjOk A₁ hA₁_mem (.projBorrows σ τ' R') hpb₁ m hr
            obtain ⟨f', hbf'⟩ := ih_m m hmk A₁ hA₁_mem fl hfb
            rw [hmapA₁] at hbf'
            exact ⟨f', hbf'.mono_anchor (fun _ => AbsAnchorLt.mono_le (Nat.le_of_lt hmk))⟩
        · have hhas01 : LLBCSharp.AbsProj.pendingProjLoans ℓ τ Rr ∈ A₀_w.projs ∨
              LLBCSharp.AbsProj.pendingProjLoans ℓ τ Rr ∈ A₁.projs :=
            hX_or.imp (fun hE => by subst hE; rwa [hA₀_w.2.2.2.1]) (fun hE => by subst hE; exact hp)
          have hp_out : LLBCSharp.AbsProj.pendingProjLoans ℓ τ Rr ∈ A_out.projs :=
            hA_out.2.2.2.1 ▸ mergeAbs_pendingProjLoans_preserved hmerge hhas01
          exact ⟨0, m, .inr (.inr ⟨ℓ, τ, Rr, hp_out, hr⟩), hmk⟩
      · simp only [hX01, Bool.false_eq_true, ↓reduceIte]
        have hin' : absInRk R (rw X) m := by
          rcases hin with ⟨ℓ, hc, hr⟩ | ⟨σ, τ, Rr, hp, hr⟩ | ⟨ℓ, τ, Rr, hp, hr⟩
          · exact .inl ⟨ℓ, by simpa [LLBCSharp.RegionAbs.containsLoanMut, (hrw_meta X).2.2.1] using hc, hr⟩
          · exact .inr (.inl ⟨σ, τ, Rr, by rwa [(hrw_meta X).2.2.2], hr⟩)
          · exact .inr (.inr ⟨ℓ, τ, Rr, by rwa [(hrw_meta X).2.2.2], hr⟩)
        exact ⟨0, m, hin', hmk⟩
  refine {
    wf := hV.wf, wfCap := (fun h => nomatch h), deadOk := hV.deadOk, exDisj := hV.exDisj,
    exMode := hV.exMode, extMode := hV.extMode, envOk := hV.envOk
    absValOk := fun B' hB' v hv => by
      change B' ∈ As' at hB'
      rcases List.mem_append.mp hB' with hB_map | hB_out
      · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hB_map
        simp only [Ω_rem, LLBCSharp.State.removeAbs, List.mem_filter, bne_iff_ne] at hB_rem
        obtain ⟨⟨hB_mem, hne0⟩, hne1⟩ := hB_rem
        have hmapB : mapM B = rw B := by dsimp only [mapM]; simp [hne0, hne1]
        rw [(hrw_meta B).2.2.1] at hv
        rcases hV.absValOk B hB_mem v hv with h1 | h2 | hsub
        · exact .inl h1
        · exact .inr (.inl h2)
        · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
            (fun _ _ n hn => ⟨n, hn, id, fun ⟨_, hfb⟩ => hmapB ▸ hblk_merge n hB_mem hfb⟩) v))
      · have hB_eq := List.mem_singleton.mp hB_out; subst B'
        rw [hA_out.2.2.1] at hv
        rcases hmerge.vals_subset hv with hv0 | hv1
        · rw [hA₀_w.2.2.1] at hv0
          have hmap0 : mapM A₀ = A_out := by simp [mapM]
          rcases hV.absValOk A₀ hA₀_mem v hv0 with h1 | h2 | hsub
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
              (fun _ _ n hn => ⟨n, hn, id, fun ⟨_, hfb⟩ => by
                obtain ⟨f', hbf'⟩ := hblk_merge n hA₀_mem hfb; rw [hmap0] at hbf'; exact ⟨f', hbf'⟩⟩) v))
        · have hmap1 : mapM A₁ = A_out := by simp [mapM]
          rcases hV.absValOk A₁ hA₁_mem v hv1 with h1 | h2 | hsub
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr (hsub.mono_blocked (fun _ => id) (fun _ => id) (fun _ => id)
              (fun _ _ n hn => ⟨n, hn, id, fun ⟨_, hfb⟩ => by
                obtain ⟨f', hbf'⟩ := hblk_merge n hA₁_mem hfb; rw [hmap1] at hbf'; exact ⟨f', hbf'⟩⟩) v))
    absProjOk := fun B' hB' p hp => by
      change B' ∈ As' at hB'
      rcases List.mem_append.mp hB' with hB_map | hB_out
      · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hB_map
        simp only [Ω_rem, LLBCSharp.State.removeAbs, List.mem_filter, bne_iff_ne] at hB_rem
        obtain ⟨⟨hB_mem, hne0⟩, hne1⟩ := hB_rem
        have hmapB : mapM B = rw B := by dsimp only [mapM]; simp [hne0, hne1]
        rw [(hrw_meta B).2.2.2] at hp
        have hp0 := hV.absProjOk B hB_mem p hp
        cases p with
        | projBorrows _ _ _ => exact fun n hn => let ⟨_, hfb⟩ := hp0 n hn; hmapB ▸ hblk_merge n hB_mem hfb
        | pendingProjBorrows _ _ _ =>
          exact ⟨hp0.1, fun m hm => let ⟨e1, e2, _, hfb⟩ := hp0.2 m hm; ⟨e1, e2, hmapB ▸ hblk_merge m hB_mem hfb⟩⟩
        | _ => trivial
      · have hB_eq := List.mem_singleton.mp hB_out; subst B'
        rw [hA_out.2.2.2.1] at hp
        rcases hmerge.projs_subset hp with hp0 | hp1
        · rw [hA₀_w.2.2.2.1] at hp0
          have hmap0 : mapM A₀ = A_out := by simp [mapM]
          have hpr := hV.absProjOk A₀ hA₀_mem p hp0
          cases p with
          | projBorrows _ _ _ =>
            intro n hn
            obtain ⟨_, hfb⟩ := hpr n hn; obtain ⟨f', hbf'⟩ := hblk_merge n hA₀_mem hfb
            rw [hmap0] at hbf'; exact ⟨f', hbf'⟩
          | pendingProjBorrows _ _ _ =>
            exact ⟨hpr.1, fun m hm => by
              obtain ⟨e1, e2, _, hfb⟩ := hpr.2 m hm; obtain ⟨f', hbf'⟩ := hblk_merge m hA₀_mem hfb
              rw [hmap0] at hbf'; exact ⟨e1, e2, f', hbf'⟩⟩
          | _ => trivial
        · have hmap1 : mapM A₁ = A_out := by simp [mapM]
          have hpr := hV.absProjOk A₁ hA₁_mem p hp1
          cases p with
          | projBorrows _ _ _ =>
            intro n hn
            obtain ⟨_, hfb⟩ := hpr n hn; obtain ⟨f', hbf'⟩ := hblk_merge n hA₁_mem hfb
            rw [hmap1] at hbf'; exact ⟨f', hbf'⟩
          | pendingProjBorrows _ _ _ =>
            exact ⟨hpr.1, fun m hm => by
              obtain ⟨e1, e2, _, hfb⟩ := hpr.2 m hm; obtain ⟨f', hbf'⟩ := hblk_merge m hA₁_mem hfb
              rw [hmap1] at hbf'; exact ⟨e1, e2, f', hbf'⟩⟩
          | _ => trivial
    staticOk := fun B' hB' hs => by
      change B' ∈ As' at hB'
      rcases List.mem_append.mp hB' with hB_map | hB_out
      · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hB_map
        simp only [Ω_rem, LLBCSharp.State.removeAbs, List.mem_filter] at hB_rem
        have hsB : B.isStatic = Bool.true := by simpa [LLBCSharp.RegionAbs.isStatic, (hrw_meta B).2.1] using hs
        obtain ⟨h1, h2, h3⟩ := hV.staticOk B hB_rem.1.1 hsB
        exact ⟨fun ℓ hc => h1 ℓ (by simpa [LLBCSharp.RegionAbs.containsLoanMut, (hrw_meta B).2.2.1] using hc),
          fun v hv => h2 v (by rwa [(hrw_meta B).2.2.1] at hv), by rw [(hrw_meta B).2.2.2, h3]⟩
      · have hB_eq := List.mem_singleton.mp hB_out; subst B'
        have hs_m : A_m.isStatic = Bool.true := by simpa [LLBCSharp.RegionAbs.isStatic, hA_out.2.1] using hs
        have ⟨hs0_eq, hs1_eq⟩ := hmerge.isStatic_eq
        have hs0 : A₀.isStatic = Bool.true := by simpa [LLBCSharp.RegionAbs.isStatic, hA₀_w.2.1] using hs0_eq.symm.trans hs_m
        have hs1 : A₁.isStatic = Bool.true := hs1_eq.symm.trans hs_m
        obtain ⟨hml0, hnn0, hpr0⟩ := hV.staticOk A₀ hA₀_mem hs0
        obtain ⟨hml1, hnn1, hpr1⟩ := hV.staticOk A₁ hA₁_mem hs1
        refine ⟨fun ℓ hc => ?_, fun v hv => ?_, ?_⟩
        · obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp hc
          rw [hA_out.2.2.1] at hv
          rcases hmerge.vals_subset hv with hv0 | hv1
          · rw [hA₀_w.2.2.1] at hv0; exact hml0 ℓ (List.any_eq_true.mpr ⟨v, hv0, hvc⟩)
          · exact hml1 ℓ (List.any_eq_true.mpr ⟨v, hv1, hvc⟩)
        · rw [hA_out.2.2.1] at hv
          exact (hmerge.vals_subset hv).elim (fun h0 => hnn0 v (hA₀_w.2.2.1 ▸ h0)) (hnn1 v)
        · cases hpr : A_out.projs with
          | nil => rfl
          | cons p ps =>
            have hp_mem : p ∈ A_m.projs := by rw [← hA_out.2.2.2.1, hpr]; exact .head _
            rcases hmerge.projs_subset hp_mem with hp0 | hp1
            · rw [hA₀_w.2.2.2.1, hpr0] at hp0; cases hp0
            · rw [hpr1] at hp1; cases hp1
    extLoanOk := fun ℓ_ext hext => by
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfs⟩
      · rcases hc with henv | ⟨B', hB', hBc⟩
        · exact hpin.1 (.inl henv)
        · rcases List.mem_append.mp hB' with hB_map | hB_out
          · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hB_map
            simp only [LLBCSharp.State.removeAbs, List.mem_filter] at hB_rem
            exact hpin.1 (.inr ⟨B, hB_rem.1.1, by simpa [LLBCSharp.RegionAbs.containsLoanMut, (hrw_meta B).2.2.1] using hBc⟩)
          · rcases List.mem_singleton.mp hB_out with rfl
            obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp hBc
            rw [hA_out.2.2.1] at hv
            rcases hmerge.vals_subset hv with hv0 | hv1
            · rw [hA₀_w.2.2.1] at hv0; exact hpin.1 (.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨v, hv0, hvc⟩⟩)
            · exact hpin.1 (.inr ⟨A₁, hA₁_mem, List.any_eq_true.mpr ⟨v, hv1, hvc⟩⟩)
      · rcases hc with henv | ⟨B', hB', hBc⟩
        · exact hpin.2.1 (.inl henv)
        · rcases List.mem_append.mp hB' with hB_map | hB_out
          · obtain ⟨B, hB_rem, rfl⟩ := List.mem_map.mp hB_map
            simp only [LLBCSharp.State.removeAbs, List.mem_filter] at hB_rem
            exact hpin.2.1 (.inr ⟨B, hB_rem.1.1, by simpa [LLBCSharp.RegionAbs.containsLoanShr, (hrw_meta B).2.2.1] using hBc⟩)
          · rcases List.mem_singleton.mp hB_out with rfl
            obtain ⟨v, hv, hvc⟩ := List.any_eq_true.mp hBc
            rw [hA_out.2.2.1] at hv
            rcases hmerge.vals_subset hv with hv0 | hv1
            · rw [hA₀_w.2.2.1] at hv0; exact hpin.2.1 (.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨v, hv0, hvc⟩⟩)
            · exact hpin.2.1 (.inr ⟨A₁, hA₁_mem, List.any_eq_true.mpr ⟨v, hv1, hvc⟩⟩)
      · rcases hpin.2.2 with henv | ⟨B, hB, hBc⟩
        · exact .inl henv
        · by_cases hB01 : (B.absId == A₀.absId || B.absId == A₁.absId) = Bool.true
          · have hnoLoan0 : A₀_w.containsLoanMut ℓ_ext = Bool.false :=
              Bool.eq_false_iff.mpr fun hc => hpin.1 (.inr ⟨A₀, hA₀_mem,
                by simpa [LLBCSharp.RegionAbs.containsLoanMut, hA₀_w.2.2.1] using hc⟩)
            have hhas_bm : A₀_w.containsBorrowMut ℓ_ext = Bool.true ∨ A₁.containsBorrowMut ℓ_ext = Bool.true := by
              rcases Bool.or_eq_true _ _ |>.mp hB01 with h0 | h1
              · have hEq := eq_of_findAbs?_unique hA₀ huniq₀ hB (beq_iff_eq.mp h0); subst hEq
                exact .inl (by simpa [LLBCSharp.RegionAbs.containsBorrowMut, hA₀_w.2.2.1] using hBc)
              · have hEq := eq_of_findAbs?_unique hA₁ huniq₁ hB (beq_iff_eq.mp h1); subst hEq
                exact .inr hBc
            have hbm_m := mergeAbs_containsBorrowMut_preserved_of_no_loanMut hmerge hnoLoan0 hhas_bm
            exact .inr ⟨A_out, List.mem_append_right _ (List.mem_singleton_self _),
              by simpa [LLBCSharp.RegionAbs.containsBorrowMut, hA_out.2.2.1] using hbm_m⟩
          · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hB01
            exact .inr ⟨rw B, List.mem_append_left _ (List.mem_map_of_mem (hmem_rem hB hB01.1 hB01.2)),
              by simpa [LLBCSharp.RegionAbs.containsBorrowMut, (hrw_meta B).2.2.1] using hBc⟩ }

theorem ValidBipolarRank.of_updateAbsVals_local {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω_l : SState} {A : SAbs} {vals' : List SVal}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω_l)
    (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hvals' : ∀ v ∈ vals', ValAbsElemGuard allowBot R Ω_l.abs A v)
    (hlm_iff : ∀ ℓ, R.fwd ℓ ≠ none → vals'.any (LLBCSharp.Val.containsLoanMut ℓ) = A.containsLoanMut ℓ)
    (hlm_sub : ∀ ℓ, vals'.any (LLBCSharp.Val.containsLoanMut ℓ) = Bool.true → A.containsLoanMut ℓ = Bool.true)
    (hls_sub : ∀ ℓ, vals'.any (LLBCSharp.Val.containsLoanShr ℓ) = Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hbm_pres : ∀ ℓ, A.containsBorrowMut ℓ = Bool.true → vals'.any (LLBCSharp.Val.containsBorrowMut ℓ) = Bool.true)
    (hnn_pres : A.isStatic = Bool.true → ∀ v ∈ vals', valNoNestedLoanMut v = Bool.true) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R (Ω_l.updateAbsVals A.absId vals') := by
  have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
  refine hV.of_mapAbs_same_rank (fun B => if B.absId == A.absId then { B with vals := vals' } else B)
    (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
    (fun B hB n => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte]
        exact or_congr ⟨fun ⟨ℓ, hc, hr⟩ => ⟨ℓ, (hlm_iff ℓ (by simp [hr])).symm.trans hc, hr⟩,
          fun ⟨ℓ, hc, hr⟩ => ⟨ℓ, (hlm_iff ℓ (by simp [hr])).trans hc, hr⟩⟩ Iff.rfl
      · simp [hBid])
    (fun B hB v hv => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte] at hv; exact hvals' v hv
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV.absValOk B hB v hv)
    (fun B hB p hp => by
      by_cases hBid : B.absId == A.absId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hp <;>
        exact hV.absProjOk B hB p hp)
    (fun B hB hs => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte]
        obtain ⟨hml0, _, hpr0⟩ := hV.staticOk B hB hs
        exact ⟨fun ℓ hc => hml0 ℓ (hlm_sub ℓ hc), hnn_pres hs, hpr0⟩
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV.staticOk B hB hs)
    (fun ℓ_ext hext => by
      obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
      refine ⟨fun hc => hpin.1 (hc.imp_right fun ⟨B', hB', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
          by_cases hBid : B.absId == A.absId
          · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
            simp only [hBid, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hlm_sub ℓ_ext hm⟩
          · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
        fun hc => hpin.2.1 (hc.imp_right fun ⟨B', hB', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
          by_cases hBid : B.absId == A.absId
          · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
            simp only [hBid, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hls_sub ℓ_ext hm⟩
          · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq; exact ⟨B, hB, hm⟩),
        hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by
          by_cases hBid : B.absId == A.absId
          · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
            simp [LLBCSharp.RegionAbs.containsBorrowMut, hbm_pres ℓ_ext hm]
          · simp [hBid, hm]⟩⟩)

theorem ValidBipolarRank.of_updateAbsProjs_local {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω_l : SState} {A : SAbs} {projs' : List SProj}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω_l)
    (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hprojs' : ∀ p ∈ projs', AbsProjGuard R Ω_l.abs A p)
    (hrk_iff : ∀ n, absInRk R { A with projs := projs' } n ↔ absInRk R A n)
    (hstat_nil : A.isStatic = Bool.true → projs' = []) :
    ValidBipolarRank allowBot deadVar ex extLoan 0 R (Ω_l.updateAbsProjs A.absId projs') :=
  hV.of_mapAbs_same_rank (fun B => if B.absId == A.absId then { B with projs := projs' } else B)
    (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
    (fun B hB n => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte]; exact hrk_iff n
      · simp [hBid])
    (fun B hB v hv => by
      by_cases hBid : B.absId == A.absId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hv <;>
        exact hV.absValOk B hB v hv)
    (fun B hB p hp => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte] at hp; exact hprojs' p hp
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hp; exact hV.absProjOk B hB p hp)
    (fun B hB hs => by
      by_cases hBid : B.absId == A.absId
      · have hBeq := eq_of_findAbs?_unique hA huniq hB (beq_iff_eq.mp hBid); subst hBeq
        simp only [hBid, ↓reduceIte]
        obtain ⟨h1, h2, _⟩ := hV.staticOk B hB hs; exact ⟨h1, h2, hstat_nil hs⟩
      · simp only [hBid, Bool.false_eq_true, ↓reduceIte]; exact hV.staticOk B hB hs)
    (fun ℓ_ext hext => by
      obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
      exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨B', hB', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
          by_cases hBid : B.absId == A.absId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;>
            subst hEq <;> exact ⟨B, hB, hm⟩),
        fun hc => hpin.2.1 (hc.imp_right fun ⟨B', hB', hm⟩ => by
          obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'
          by_cases hBid : B.absId == A.absId <;> simp only [hBid, ↓reduceIte, Bool.false_eq_true] at hEq <;>
            subst hEq <;> exact ⟨B, hB, hm⟩),
        hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by split <;> exact hm⟩⟩)

theorem ValidBipolarRank.of_stateRelITree {E : LeanDev.ITree.Effect} {Ret : Type}
    {allowBot : Bool} {deadVar ex : Option LLBCSharp.Var} {extLoan : Option SLoan}
    {R : RankCtx} {Ω_l Ω_r : SState} {k_r k_l : LLBCSharp.ContITree E Ret}
    (hV : ValidBipolarRank allowBot deadVar ex extLoan 0 R Ω_l)
    (hrel : LLBCSharp.StateRelITree Ω_l Ω_r k_r k_l) :
    (∃ R', ValidBipolarRank allowBot deadVar ex extLoan 0 R' Ω_r) ∨
    (∃ y, ex = some y ∧ DeadVar y Ω_r) := by
  induction hrel generalizing allowBot deadVar ex extLoan R with
  | refl => exact .inl ⟨R, hV⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ hV with ⟨R₁, hV₁⟩ | ⟨y, hy, ⟨R₁, hVd₁⟩⟩
    · exact ih₂ hV₁
    · rcases ih₂ hVd₁ with ⟨R₂, hVd₂⟩ | ⟨_, hnone, _⟩
      · exact .inr ⟨y, hy, ⟨R₂, hVd₂⟩⟩
      · cases hnone
  | @toSymbolic _ _ _ v _ _ _ _ hlook hplain _ hupd _ _ hty huniq =>
    refine .inl ⟨R, hV.of_hole_update_same_rank hlook hupd huniq
      (.inr fun _ => by rw [← hty]; exact .refl _)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by rw [valCarrierRk_eq_none_of_isPlainVal hplain] at hk; cases hk)
      (fun _ => trivial)
      (fun _ ⟨_, hm, _⟩ => by cases v <;> simp [LLBCSharp.Val.isPlainVal] at hplain <;> simp [valDeadRk] at hm)
      (fun _ _ _ _ => trivial)
      (fun _ hEq => by subst hEq; simp [LLBCSharp.Val.isPlainVal] at hplain)
      (fun _ _ _ hor _ => by rcases hor with rfl | rfl <;> simp [LLBCSharp.Val.isPlainVal] at hplain)
      (fun _ ℓ _ => by simp [LLBCSharp.Val.containsLoanMut, containsLoanMut_false_of_isPlainVal ℓ hplain])
      (fun _ => rfl)
      (fun ℓ_ext _ => ⟨rfl, rfl, fun hc => by rw [containsBorrowMut_false_of_isPlainVal ℓ_ext hplain] at hc; cases hc⟩)
      (fun _ _ => rfl)⟩
  | @moveValue Ω_l Ω₁ h v u τ _ _ hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ _ hnotBot _ =>
    have hnd : valDeadRk allowBot R.fwd v = none := by
      cases v <;> simp [LLBCSharp.Val.isBot, LLBCSharp.Val.hasOuterLoan] at hnotBot hnoOuterLoan <;> rfl
    rcases hV.of_env_clear_to_bot hlook hnotInBor hnotInAbs hnd hupd with
      ⟨y, hy, _, hget₁, habs₁⟩ | ⟨_, hgb_v, hV₁⟩
    · exact .inr ⟨y, hy, hV.deadVar_of_same_abs (by simpa [LLBCSharp.State.set_apply] using hget₁) habs₁⟩
    · refine .inl ⟨R, (hV₁.of_set_unnamed hfresh hgb_v (fun h0 => nomatch h0) (fun _ h0 => nomatch h0)).restoreExt hV.extMode ?_⟩
      intro ℓ_ext hext
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      have hv_nlm : v.containsLoanMut ℓ_ext = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hlook hc)
      have hv_nls : v.containsLoanShr ℓ_ext = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hlook hc)
      refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfs⟩
      · have hc₁ := (containsLoanMut_of_update_imp (h := .id (.unnamed u)) rfl hc).elim id (by simp [hv_nlm])
        exact (containsLoanMut_of_update_imp hupd hc₁).elim hpin.1 (by simp [LLBCSharp.Val.containsLoanMut])
      · have hc₁ := (containsLoanShr_of_update_imp (h := .id (.unnamed u)) rfl hc).elim id (by simp [hv_nls])
        exact (containsLoanShr_of_update_imp hupd hc₁).elim hpin.2.1 (by simp [LLBCSharp.Val.containsLoanShr])
      · by_cases hv_bm : v.containsBorrowMut ℓ_ext = Bool.true
        · exact .inl ⟨.unnamed u, v, by simp [LLBCSharp.State.set_apply], hv_bm⟩
        · have hv_bm_f : v.containsBorrowMut ℓ_ext = Bool.false := Bool.eq_false_iff.mpr hv_bm
          have hpin₁ := hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
            rfl rfl (by rw [hv_bm_f]; intro h0; cases h0)
          rcases hpin₁.2.2 with ⟨id', w', hget, hc⟩ | habs
          · have hne_u : (id' == .unnamed u) = Bool.false := beq_false_of_ne fun he => by subst he; rw [hfresh] at hget; cases hget
            exact .inl ⟨id', w', by simp [LLBCSharp.State.set_apply, hne_u, hget], hc⟩
          · exact .inr habs
  | toAbs hlook htoAbs _ _ hnonNested =>
    exact .inl ⟨R, hV.of_toAbs hlook htoAbs.toToAbs hnonNested⟩
  | @mergeAbs Ω_l A₀ A₁ A _ _ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs _ _ _ _ _ _ hnoWaiter _ _ _ _ _ _ _ _ =>
    have hV' := hV.of_mergeAbs_core (A₀_w := A₀) (A_m := A) (A_out := A) id
      hA₀ hA₁ hne huniq₀ huniq₁ hfreshAbs hmerge.toMergeAbs
      ⟨rfl, rfl, rfl, rfl, fun _ hw _ => hw⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (fun C hC h0 h1 w hw => ⟨fun hor => hor.elim
          (fun he => False.elim ((hnoWaiter C hC h0 h1).1 (he ▸ hw)))
          (fun he => False.elim ((hnoWaiter C hC h0 h1).2 (he ▸ hw))),
        fun _ _ => hw⟩)
    have hstate_eq :
        ({ (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId with
          abs := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.map id) }.pushAbs A) =
        (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
      simp [List.map_id]
    exact .inl ⟨R, hstate_eq ▸ hV'⟩
  | @mergeAbsWaits Ω_l A₀ A₁ A _ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    let rw : SAbs → SAbs := fun C => (C.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId
    have hV' := hV.of_mergeAbs_core (A₀_w := A₀) (A_m := A) (A_out := A) rw
      hA₀ hA₁ hne huniq₀ huniq₁ hfreshAbs hmerge
      ⟨rfl, rfl, rfl, rfl, fun _ hw _ => hw⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (fun C _ _ _ w hw => ⟨fun hor => by
          dsimp only [rw, LLBCSharp.RegionAbs.rewriteWaitsOn]
          rw [List.map_map]
          refine List.mem_map.mpr ⟨w, hw, ?_⟩
          rcases hor with rfl | rfl
          · simp
          · by_cases h0 : A₁.absId = A₀.absId <;> simp [h0],
        fun hne0 hne1 => by
          dsimp only [rw, LLBCSharp.RegionAbs.rewriteWaitsOn]
          rw [List.map_map]
          refine List.mem_map.mpr ⟨w, hw, ?_⟩
          simp [hne0, hne1]⟩)
    have hstate_eq :
        ({ (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId with
          abs := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.map rw) }.pushAbs A) =
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
          A.absId A₁.absId).pushAbs A) := by
      simp [LLBCSharp.State.rewriteWaitsOnAll, List.map_map, Function.comp_def, rw]
    exact .inl ⟨R, hstate_eq ▸ hV'⟩
  | @mergeParentChildWaits Ω_l A₀ A₁ A' _ hA₀ hA₁ hne _ _ _ _ hmerge huniq₀ huniq₁ hfreshAbs _ _ _ _ _ _ _ _ _ _ _ =>
    let A_out : SAbs := { A' with edgeOutTys := A₀.edgeOutTys }
    let rw : SAbs → SAbs := fun C => (C.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId
    have hV' := hV.of_mergeAbs_core (A₀_w := { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId })
      (A_m := A') (A_out := A_out) rw
      hA₀ hA₁ hne huniq₀ huniq₁ hfreshAbs hmerge
      ⟨rfl, rfl, rfl, rfl, fun _ hw hne1 => List.mem_erase_of_ne hne1 |>.mpr hw⟩
      ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (fun C _ _ _ w hw => ⟨fun hor => by
          dsimp only [rw, A_out, LLBCSharp.RegionAbs.rewriteWaitsOn]
          rw [List.map_map]
          refine List.mem_map.mpr ⟨w, hw, ?_⟩
          rcases hor with rfl | rfl
          · simp
          · by_cases h0 : A₁.absId = A₀.absId <;> simp [h0],
        fun hne0 hne1 => by
          dsimp only [rw, LLBCSharp.RegionAbs.rewriteWaitsOn]
          rw [List.map_map]
          refine List.mem_map.mpr ⟨w, hw, ?_⟩
          simp [hne0, hne1]⟩)
    have hstate_eq :
        ({ (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId with
          abs := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.map rw) }.pushAbs A_out) =
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).pushAbs A_out) := by
      simp [LLBCSharp.State.rewriteWaitsOnAll, List.map_map, Function.comp_def, rw]
    exact .inl ⟨R, hstate_eq ▸ hV'⟩
  | @absTaintNoPureShr Ω_l A _ _ _ _ _ _ =>
    refine .inl ⟨R, hV.of_mapAbs_same_rank
      (fun B => if B.absId == A.absId then { B with noPureShr := Bool.true } else B)
      (fun _ _ => by split <;> exact ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ => by split <;> exact Iff.rfl)
      (fun B hB v hv => by by_cases h0 : B.absId == A.absId <;> simp only [h0, ↓reduceIte, Bool.false_eq_true] at hv <;> exact hV.absValOk B hB v hv)
      (fun B hB p hp => by by_cases h0 : B.absId == A.absId <;> simp only [h0, ↓reduceIte, Bool.false_eq_true] at hp <;> exact hV.absProjOk B hB p hp)
      (fun B hB hs => by by_cases h0 : B.absId == A.absId <;> simp only [h0, ↓reduceIte, Bool.false_eq_true] <;> exact hV.staticOk B hB hs)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
        exact ⟨fun hc => hpin.1 (hc.imp_right fun ⟨B', hB', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'; split at hEq <;> subst hEq <;> exact ⟨B, hB, hm⟩),
          fun hc => hpin.2.1 (hc.imp_right fun ⟨B', hB', hm⟩ => by
            obtain ⟨B, hB, hEq⟩ := List.mem_map.mp hB'; split at hEq <;> subst hEq <;> exact ⟨B, hB, hm⟩),
          hpin.2.2.imp_right fun ⟨B, hB, hm⟩ => ⟨_, List.mem_map_of_mem hB, by split <;> exact hm⟩⟩)⟩
  | clearAbs hA hempty hwaits _ huniq =>
    refine .inl ⟨R, hV.of_removeAbs_inactive hA huniq hwaits
      (fun _ hin => by
        rcases hin with ⟨_, hc, _⟩ | ⟨_, _, _, hp, _⟩ | ⟨_, _, _, hp, _⟩
        · simp [LLBCSharp.RegionAbs.containsLoanMut, hempty.1] at hc
        · simp [hempty.2] at hp
        · simp [hempty.2] at hp)
      (fun _ _ => by simp [LLBCSharp.RegionAbs.containsBorrowMut, hempty.1])⟩
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u _ _ hlook hfreshLoan hupd hfreshAnon _ _ _ hnotInAbs hty _ =>
    obtain ⟨R₀, hV₀, hfreshL, _⟩ := hV.trim
    have hRℓ : R₀.bwd ℓ = none ∧ R₀.fwd ℓ = none := hfreshL ℓ hfreshLoan
    have hty_v : LLBCSharp.EqUpToRegions v.ty τ := LLBCSharp.eqUpToRegions_stateValTy_iff.mp hty
    have hnoEnv : ∀ id w, Ω_l id = some w → valUsesRankedLoan ℓ w = Bool.false :=
      fun id w hw => valUsesRankedLoan_false_of_containsLoan_false
        (Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inl ⟨id, w, hw, hc⟩))
    have hnoAbs : ∀ B ∈ Ω_l.abs, B.containsLoan ℓ = Bool.false :=
      fun B hB => Bool.eq_false_iff.mpr fun hc => hfreshLoan (.inr ⟨B, hB, hc⟩)
    have hno_v : valUsesRankedLoan ℓ v = Bool.false :=
      valUsesRankedLoan_false_of_containsLoan_false (Bool.eq_false_iff.mpr fun hc => by
        have hroot := LLBCSharp.IrisWP.State.lookup_eq_root_valLookup Ω_l h; rw [hlook] at hroot
        cases hr : h.root with
        | id id₀ =>
          rw [hr] at hroot; cases hget : Ω_l id₀ <;> simp [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hget] at hroot
          have aux : ∀ {w : SVal} {vh : LLBCSharp.ValHole}, w.lookup vh = some v → w.containsLoan ℓ = Bool.true := by
            intro w vh hlk; induction w generalizing vh with
            | pair a b iha ihb =>
              rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
              · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hc
              · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
                · simp [LLBCSharp.Val.containsLoan, iha hlk]
                · simp [LLBCSharp.Val.containsLoan, ihb hlk]
            | borrowMut _ _ ih | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
              rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
              · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hc
              · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
                simp [LLBCSharp.Val.containsLoan, ih hlk]
            | _ =>
              rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
              · simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; exact hlk ▸ hc
              · rw [LLBCSharp.Val.lookup_prepend] at hlk; cases δ <;> simp [LLBCSharp.Val.lookup] at hlk
          exact hfreshLoan (.inl ⟨id₀, _, hget, aux hroot.symm⟩)
        | abs aid idx =>
          have hin : ∀ {h0 : SHole}, h0.root = .abs aid idx → h0.insideAbs = Bool.true := by
            intro h0 hh; induction h0 with | id _ => simp [LLBCSharp.Hole.root] at hh | abs _ _ => rfl | step _ _ ih => exact ih hh
          rw [hin hr] at hnotInAbs; cases hnotInAbs)
    obtain ⟨R', hV', hbv, hfwd_pres⟩ := hV₀.dropExt.of_insert_mutLoan_env hlook hnotInAbs hupd hRℓ hno_v
      hnoEnv hnoAbs (fun _ => hty_v.symm) hty_v id (fun _ => id) (fun _ => id)
    refine .inl ⟨R', (hV'.of_set_unnamed hfreshAnon hbv (fun h0 => nomatch h0) (fun _ h0 => nomatch h0)).restoreExt hV₀.extMode ?_⟩
    intro ℓ_ext hext
    obtain ⟨hpin, hfs⟩ := hV₀.extLoanOk ℓ_ext hext
    have hne_ext : ℓ_ext ≠ ℓ := (hpin.ne_of_freshLoan hfreshLoan).symm
    have hbf_ext : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne hne_ext
    have hv_nlm : v.containsLoanMut ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hlook hc)
    have hv_nls : v.containsLoanShr ℓ_ext = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hlook hc)
    refine ⟨⟨fun hc => ?_, fun hc => ?_, ?_⟩, hfwd_pres ℓ_ext (Option.isSome_iff_ne_none.mp hfs)⟩
    · have hc₁ := (containsLoanMut_of_update_imp (h := .id (.unnamed u)) rfl hc).elim id
        (by simp [LLBCSharp.Val.containsLoanMut, hv_nlm])
      exact (containsLoanMut_of_update_imp hupd hc₁).elim hpin.1
        (by simp [LLBCSharp.Val.containsLoanMut, hbf_ext])
    · have hc₁ := (containsLoanShr_of_update_imp (h := .id (.unnamed u)) rfl hc).elim id
        (by simp [LLBCSharp.Val.containsLoanShr, hv_nls])
      exact (containsLoanShr_of_update_imp hupd hc₁).elim hpin.2.1
        (by simp [LLBCSharp.Val.containsLoanShr])
    · by_cases hv_bm : v.containsBorrowMut ℓ_ext = Bool.true
      · exact .inl ⟨.unnamed u, .borrowMut ℓ v, by simp [LLBCSharp.State.set_apply],
          by simp [LLBCSharp.Val.containsBorrowMut, hv_bm]⟩
      · have hv_bm_f : v.containsBorrowMut ℓ_ext = Bool.false := Bool.eq_false_iff.mpr hv_bm
        have hpin₁ := hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
          (by simp [LLBCSharp.Val.containsLoanMut, hbf_ext]) rfl (by rw [hv_bm_f]; intro h0; cases h0)
        rcases hpin₁.2.2 with ⟨id', w', hget, hc⟩ | habs
        · have hne_u : (id' == .unnamed u) = Bool.false := beq_false_of_ne fun he => by subst he; rw [hfreshAnon] at hget; cases hget
          exact .inl ⟨id', w', by simp [LLBCSharp.State.set_apply, hne_u, hget], hc⟩
        · exact .inr habs
  | @freshSharedLoan _ _ _ v ℓ _ hlook hfreshLoan hupd _ huniq _ hcan _ hnotInAbs _ =>
    refine .inl ⟨R, hV.of_hole_update_same_rank hlook hupd huniq
      (.inr fun _ => .refl _)
      (fun _ _ hc => hc) id
      (fun _ ⟨_, hm, _⟩ => by cases v <;> simp [LLBCSharp.Val.canTakeImmBor] at hcan <;> simp [valDeadRk] at hm)
      (fun h1 => by rw [hnotInAbs] at h1; cases h1)
      (fun _ hEq => by subst hEq; simp [LLBCSharp.Val.canTakeImmBor] at hcan)
      (fun h1 => by rw [hnotInAbs] at h1; cases h1)
      (fun h1 => by rw [hnotInAbs] at h1; cases h1) id
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
        have hbf : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne (hpin.ne_of_freshLoan hfreshLoan).symm
        exact ⟨Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hlook hc),
          Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hlook
            (by simpa [LLBCSharp.Val.containsLoanShr, hbf] using hc)), id⟩)
      (fun h1 => by rw [hnotInAbs] at h1; cases h1)⟩
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ _ _ hty _ hnotInAbs =>
    exact .inl (hV.of_reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hty hnotInAbs)
  | freshSharedBorrow _ hfreshAnon _ _ =>
    exact .inl ⟨R, hV.of_set_unnamed hfreshAnon trivial (fun h0 => nomatch h0) (fun _ _ => ⟨rfl, rfl⟩)⟩
  | @reborrowSharedLoan _ _ _ _ _ ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions _ _ hlook hpart hfreshLoan _ hupd _ hrew _ _ _ _ huniq hfreshSplits _ _ hrewSplits hnoStaticReg =>
    obtain ⟨R₀, hV₀, hfreshL, _⟩ := hV.trim
    have hRℓ₁ : R₀.bwd ℓ₁ = none ∧ R₀.fwd ℓ₁ = none := hfreshL ℓ₁ hfreshLoan
    have hp := sharedReborrowVal_props (allowBot := allowBot) (R := R₀) hpart
    have hnr := sharedReborrowVal_noBorrowRes hpart
    have hty_eq := hpart.ty_eq
    have hls_ext : ∀ ℓ_ext, extLoan = some ℓ_ext →
        v_keep.containsLoanShr ℓ_ext = Bool.false ∧ v_fresh.containsLoanShr ℓ_ext = Bool.false := by
      intro ℓ_ext hext
      obtain ⟨hpin, _⟩ := hV₀.extLoanOk ℓ_ext hext
      have hv_nls : v.containsLoanShr ℓ_ext = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hlook (by simp [LLBCSharp.Val.containsLoanShr, hc]))
      have hsp_ne : ∀ p ∈ splits, p.2 ≠ ℓ_ext := fun p hmem => hpin.ne_of_freshLoan (hfreshSplits p hmem)
      refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩
      · rcases hp.2.2.2.2.2.2.2.2.2 ℓ_ext (.inl hc) with h1 | ⟨p, hpm, hpe⟩
        · rw [hv_nls] at h1; cases h1
        · exact hsp_ne p hpm hpe
      · rcases hp.2.2.2.2.2.2.2.2.2 ℓ_ext (.inr hc) with h1 | ⟨p, hpm, hpe⟩
        · rw [hv_nls] at h1; cases h1
        · exact hsp_ne p hpm hpe
    have hV₁ := hV₀.of_hole_update_same_rank hlook hupd huniq
      (.inr fun _ => by simp [LLBCSharp.Val.ty, hty_eq.2, LLBCSharp.EqUpToRegions.refl])
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by change valCarrierRk R₀ v = some _ at hk; rw [hp.2.2.2.1] at hk; cases hk)
      (fun _ => hp.2.1) (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ A _ _ => (hp.2.2.1 _ A).2) (fun _ h0 => nomatch h0)
      (fun _ _ _ hor _ => by rcases hor with h0 | h0 <;> cases h0)
      (fun _ ℓ _ => by simp [LLBCSharp.Val.containsLoanMut, (hp.2.2.2.2.2.2.2.1 ℓ).1, (hp.2.2.2.2.2.2.2.1 ℓ).2.2])
      (fun _ => hnr.2)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₀.extLoanOk ℓ_ext hext
        have hbf₁ : (ℓ_ext == ℓ₁) = Bool.false := beq_false_of_ne (hpin.ne_of_freshLoan hfreshLoan).symm
        exact ⟨(hp.2.2.2.2.2.2.2.1 ℓ_ext).2.2,
          by simp [LLBCSharp.Val.containsLoanShr, hbf₁, (hls_ext ℓ_ext hext).2],
          fun hc => by dsimp only [LLBCSharp.Val.containsBorrowMut] at hc; rw [(hp.2.2.2.2.2.2.2.2.1 ℓ_ext).1] at hc; cases hc⟩)
      (fun _ _ => hp.2.2.2.2.2.2.1)
    have hV₂ := hV₁.of_rewriteBorrowShrRes hRℓ₁ hrew
    have hV₃ := hV₂.of_rewriteBorrowShrList hrewSplits
    refine .inl ⟨R₀, hV₃.of_pushAbs
      (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hu
        rcases hu with rfl | rfl
        · exact .inr (.inr trivial)
        · exact .inr (.inr (hp.2.2.1 _ _).1))
      (fun _ hp0 => by cases hp0)
      (fun hs => by dsimp only [LLBCSharp.RegionAbs.isStatic] at hs; simp only [beq_iff_eq] at hs; rw [hs] at hnoStaticReg; simp at hnoStaticReg)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₀.extLoanOk ℓ_ext hext
        have hbf₀ : (ℓ_ext == ℓ₀) = Bool.false := beq_false_of_ne (hpin.ne_of_lookup_loanShr hlook).symm
        exact ⟨by simp [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, (hp.2.2.2.2.2.2.2.1 ℓ_ext).2.1],
          by simp [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr, hbf₀, (hls_ext ℓ_ext hext).1]⟩)⟩
  | absEndSharedLoan _ hlook _ hupd _ huniq _ _ =>
    refine .inl ⟨R, hV.of_hole_update_same_rank hlook hupd huniq
      (.inr fun _ => .refl _)
      (fun _ _ hc => hc) id (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ _ _ hs => hs) (fun _ h0 => nomatch h0)
      (fun _ _ _ hor _ => by rcases hor with h0 | h0 <;> cases h0)
      (fun _ _ _ => rfl) id
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV.extLoanOk ℓ_ext hext
        exact ⟨Bool.eq_false_iff.mpr fun hc => hpin.1 (containsLoanMut_of_lookup hlook hc),
          Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hlook (by simp [LLBCSharp.Val.containsLoanShr, hc])),
          id⟩)
      (fun _ h0 => h0)⟩
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf _ hA hvals _ hdrop _ huniq _ =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun w hw => hV.absValOk A hA_mem w (by rw [hvals]; exact (List.mem_append.mp hw).elim (fun h0 => List.mem_append_left _ (List.mem_append_left _ h0)) (List.mem_append_right _)))
      (fun l _ => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simp [LLBCSharp.Val.containsLoanMut, LLBCSharp.Val.isShrDropVal_containsLoanMut_false hdrop l])
      (fun l hc => by
        unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simp only [List.any_append] at hc ⊢
        rcases Bool.or_eq_true _ _ |>.mp hc with h0 | h1
        · simp [h0]
        · simp [h1])
      (fun l hc => by
        unfold LLBCSharp.RegionAbs.containsLoanShr; rw [hvals]; simp only [List.any_append] at hc ⊢
        rcases Bool.or_eq_true _ _ |>.mp hc with h0 | h1
        · simp [h0]
        · simp [h1])
      (fun l hc => by unfold LLBCSharp.RegionAbs.containsBorrowMut at hc; rw [hvals] at hc; simpa [LLBCSharp.Val.containsBorrowMut, LLBCSharp.Val.isShrDropVal_containsBorrowMut_false hdrop l] using hc)
      (fun hs w hw => (hV.staticOk A hA_mem hs).2.1 w (by rw [hvals]; exact (List.mem_append.mp hw).elim (fun h0 => List.mem_append_left _ (List.mem_append_left _ h0)) (List.mem_append_right _)))⟩
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf _ hA hvals _ huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hsub_mem : ∀ w ∈ pre ++ [.borrowShr ℓ τ₁] ++ suf, w ∈ A.vals := fun w hw => by
      rw [hvals]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw ⊢
      rcases hw with (h0 | rfl) | h1
      · exact .inl (.inl h0)
      · exact .inl (.inr (.inl rfl))
      · exact .inr h1
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun w hw => hV.absValOk A hA_mem w (hsub_mem w hw))
      (fun l _ => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simp [LLBCSharp.Val.containsLoanMut])
      (fun l hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun l hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun l hc => by unfold LLBCSharp.RegionAbs.containsBorrowMut at hc; rw [hvals] at hc; simpa [LLBCSharp.Val.containsBorrowMut] using hc)
      (fun hs w hw => (hV.staticOk A hA_mem hs).2.1 w (hsub_mem w hw))⟩
  | @reborrowSharedBorrow _ _ _ _ _ ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions _ _ hloan hpart hfreshLoan _ hupd hrew _ _ _ huniq hfreshSplits _ _ hrewSplits hnoStaticReg =>
    obtain ⟨R₀, hV₀, hfreshL, _⟩ := hV.trim
    have hp := sharedReborrowVal_props (allowBot := allowBot) (R := R₀) hpart
    have hnr := sharedReborrowVal_noBorrowRes hpart
    have hty_eq := hpart.ty_eq
    have hls_ext : ∀ ℓ_ext, extLoan = some ℓ_ext →
        v_keep.containsLoanShr ℓ_ext = Bool.false ∧ v_fresh.containsLoanShr ℓ_ext = Bool.false := by
      intro ℓ_ext hext
      obtain ⟨hpin, _⟩ := hV₀.extLoanOk ℓ_ext hext
      have hv_nls : v.containsLoanShr ℓ_ext = Bool.false :=
        Bool.eq_false_iff.mpr fun hc => hpin.2.1 (containsLoanShr_of_lookup hloan (by simp [LLBCSharp.Val.containsLoanShr, hc]))
      have hsp_ne : ∀ p ∈ splits, p.2 ≠ ℓ_ext := fun p hmem => hpin.ne_of_freshLoan (hfreshSplits p hmem)
      refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, Bool.eq_false_iff.mpr fun hc => ?_⟩
      · rcases hp.2.2.2.2.2.2.2.2.2 ℓ_ext (.inl hc) with h1 | ⟨p, hpm, hpe⟩
        · rw [hv_nls] at h1; cases h1
        · exact hsp_ne p hpm hpe
      · rcases hp.2.2.2.2.2.2.2.2.2 ℓ_ext (.inr hc) with h1 | ⟨p, hpm, hpe⟩
        · rw [hv_nls] at h1; cases h1
        · exact hsp_ne p hpm hpe
    have hV₁ := hV₀.of_hole_update_same_rank hloan hupd huniq
      (.inr fun _ => by simp [LLBCSharp.Val.ty, hty_eq.1, LLBCSharp.EqUpToRegions.refl])
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by change valCarrierRk R₀ v = some _ at hk; rw [hp.2.2.2.1] at hk; cases hk)
      (fun _ => hp.1) (fun _ ⟨_, hm, _⟩ => by simp [valDeadRk] at hm)
      (fun _ A _ _ => (hp.2.2.1 _ A).1) (fun _ h0 => nomatch h0)
      (fun _ _ _ hor _ => by rcases hor with h0 | h0 <;> cases h0)
      (fun _ ℓ _ => by simp [LLBCSharp.Val.containsLoanMut, (hp.2.2.2.2.2.2.2.1 ℓ).1, (hp.2.2.2.2.2.2.2.1 ℓ).2.1])
      (fun _ => hnr.1)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₀.extLoanOk ℓ_ext hext
        have hbf₀ : (ℓ_ext == ℓ₀) = Bool.false := beq_false_of_ne (hpin.ne_of_lookup_loanShr hloan).symm
        exact ⟨(hp.2.2.2.2.2.2.2.1 ℓ_ext).2.1,
          by simp [LLBCSharp.Val.containsLoanShr, hbf₀, (hls_ext ℓ_ext hext).1],
          fun hc => by dsimp only [LLBCSharp.Val.containsBorrowMut] at hc; rw [(hp.2.2.2.2.2.2.2.2.1 ℓ_ext).1] at hc; cases hc⟩)
      (fun _ _ => hp.2.2.2.2.2.1)
    have hV₂ := hV₁.of_rewriteBorrowShr hrew
    have hV₃ := hV₂.of_rewriteBorrowShrList hrewSplits
    refine .inl ⟨R₀, hV₃.of_pushAbs
      (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hu
        rcases hu with rfl | rfl
        · exact .inr (.inr trivial)
        · exact .inr (.inr (hp.2.2.1 _ _).2))
      (fun _ hp0 => by cases hp0)
      (fun hs => by dsimp only [LLBCSharp.RegionAbs.isStatic] at hs; simp only [beq_iff_eq] at hs; rw [hs] at hnoStaticReg; simp at hnoStaticReg)
      (fun ℓ_ext hext => by
        obtain ⟨hpin, _⟩ := hV₀.extLoanOk ℓ_ext hext
        have hbf₁ : (ℓ_ext == ℓ₁) = Bool.false := beq_false_of_ne (hpin.ne_of_freshLoan hfreshLoan).symm
        exact ⟨by simp [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.Val.containsLoanMut, (hp.2.2.2.2.2.2.2.1 ℓ_ext).2.2],
          by simp [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.Val.containsLoanShr, hbf₁, (hls_ext ℓ_ext hext).2]⟩)⟩
  | @absClearValue Ω_l A v pre suf _ hA hnlb hvals huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hno_v : ∀ l, v.containsLoanMut l = Bool.false ∧ v.containsBorrowMut l = Bool.false := by
      clear hvals
      intro l
      induction v <;> simp_all [LLBCSharp.Val.hasNoLoansOrBorrows, LLBCSharp.Val.containsLoanMut, LLBCSharp.Val.containsBorrowMut]
    have hsub_mem : ∀ w ∈ pre ++ suf, w ∈ A.vals := fun w hw => by
      rw [hvals]; exact (List.mem_append.mp hw).elim (fun h0 => List.mem_append_left _ (List.mem_append_left _ h0)) (List.mem_append_right _)
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun w hw => hV.absValOk A hA_mem w (hsub_mem w hw))
      (fun l _ => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simp [(hno_v l).1])
      (fun l hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun l hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun l hc => by unfold LLBCSharp.RegionAbs.containsBorrowMut at hc; rw [hvals] at hc; simpa [(hno_v l).2] using hc)
      (fun hs w hw => (hV.staticOk A hA_mem hs).2.1 w (hsub_mem w hw))⟩
  | @absClearSymB Ω_l A _ _ pre suf _ hA hvals huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hsub_mem : ∀ w ∈ pre ++ suf, w ∈ A.vals := fun w hw => by
      rw [hvals]; exact (List.mem_append.mp hw).elim (fun h0 => List.mem_append_left _ (List.mem_append_left _ h0)) (List.mem_append_right _)
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun w hw => hV.absValOk A hA_mem w (hsub_mem w hw))
      (fun _ _ => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simp [LLBCSharp.Val.containsLoanMut])
      (fun _ hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun _ hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsBorrowMut at hc; rw [hvals] at hc; simpa [LLBCSharp.Val.containsBorrowMut] using hc)
      (fun hs w hw => (hV.staticOk A hA_mem hs).2.1 w (hsub_mem w hw))⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf _ hA hvals _ _ huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hp_mem : LLBCSharp.Val.pair v₀ v₁ ∈ A.vals := by rw [hvals]; simp
    have hsub_pair : ValAbsSubGuard allowBot R Ω_l.abs A v₀ ∧ ValAbsSubGuard allowBot R Ω_l.abs A v₁ := by
      rcases hV.absValOk A hA_mem (.pair v₀ v₁) hp_mem with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ | hs
      · cases h0
      · cases h0
      · exact hs
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun w hw => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
        rcases hw with (h0 | (rfl | rfl)) | h1
        · exact hV.absValOk A hA_mem w (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ h0))
        · exact .inr (.inr hsub_pair.1)
        · exact .inr (.inr hsub_pair.2)
        · exact hV.absValOk A hA_mem w (by rw [hvals]; exact List.mem_append_right _ h1))
      (fun _ _ => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simp [LLBCSharp.Val.containsLoanMut, Bool.or_assoc])
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simpa [LLBCSharp.Val.containsLoanMut, Bool.or_assoc] using hc)
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsLoanShr; rw [hvals]; simpa [LLBCSharp.Val.containsLoanShr, Bool.or_assoc] using hc)
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsBorrowMut at hc; rw [hvals] at hc; simpa [LLBCSharp.Val.containsBorrowMut, Bool.or_assoc] using hc)
      (fun hs w hw => by
        have hnn_p := (hV.staticOk A hA_mem hs).2.1 (.pair v₀ v₁) hp_mem
        simp only [valNoNestedLoanMut, Bool.and_eq_true] at hnn_p
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
        rcases hw with (h0 | (rfl | rfl)) | h1
        · exact (hV.staticOk A hA_mem hs).2.1 w (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ h0))
        · exact hnn_p.1
        · exact hnn_p.2
        · exact (hV.staticOk A hA_mem hs).2.1 w (by rw [hvals]; exact List.mem_append_right _ h1))⟩
  | @absDeconstructSum Ω_l A w₀ v τ pre suf _ hA hw hvals _ huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hw_mem : w₀ ∈ A.vals := by rw [hvals]; simp
    have hsub_v : ValAbsSubGuard allowBot R Ω_l.abs A v := by
      rcases hV.absValOk A hA_mem w₀ hw_mem with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ | hs
      · rcases hw with rfl | rfl <;> cases h0
      · rcases hw with rfl | rfl <;> cases h0
      · rcases hw with rfl | rfl <;> exact hs
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun u hu => by
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with (h0 | rfl) | h1
        · exact hV.absValOk A hA_mem u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ h0))
        · exact .inr (.inr hsub_v)
        · exact hV.absValOk A hA_mem u (by rw [hvals]; exact List.mem_append_right _ h1))
      (fun _ _ => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; rcases hw with rfl | rfl <;> simp [LLBCSharp.Val.containsLoanMut])
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; rcases hw with rfl | rfl <;> simpa [LLBCSharp.Val.containsLoanMut] using hc)
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsLoanShr; rw [hvals]; rcases hw with rfl | rfl <;> simpa [LLBCSharp.Val.containsLoanShr] using hc)
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsBorrowMut at hc; rw [hvals] at hc; rcases hw with rfl | rfl <;> simpa [LLBCSharp.Val.containsBorrowMut] using hc)
      (fun hs u hu => by
        have hnn_w := (hV.staticOk A hA_mem hs).2.1 w₀ hw_mem
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with (h0 | rfl) | h1
        · exact (hV.staticOk A hA_mem hs).2.1 u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ h0))
        · rcases hw with rfl | rfl <;> exact hnn_w
        · exact (hV.staticOk A hA_mem hs).2.1 u (by rw [hvals]; exact List.mem_append_right _ h1))⟩
  | @anonValue _ _ v _ _ hfreshAnon hclear _ =>
    have hprops : ValBipolarGuard allowBot R v ∧ (∀ ℓ, v.containsLoanMut ℓ = Bool.false ∧ v.containsLoanShr ℓ = Bool.false) := by
      have aux : ∀ (w : SVal), w.isAnonClearable = Bool.true →
          ValBipolarGuard allowBot R w ∧ (∀ ℓ, w.containsLoanMut ℓ = Bool.false ∧ w.containsLoanShr ℓ = Bool.false) := by
        intro w hw; induction w <;> simp_all [LLBCSharp.Val.isAnonClearable, ValBipolarGuard, LLBCSharp.Val.containsLoanMut, LLBCSharp.Val.containsLoanShr]
      exact aux v hclear
    exact .inl ⟨R, hV.of_set_unnamed hfreshAnon hprops.1 (fun h0 => nomatch h0) (fun ℓ_ext _ => hprops.2 ℓ_ext)⟩
  | @absPerm Ω_l A vals' _ hA hperm huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hany_eq : ∀ (p : SVal → Bool), vals'.any p = A.vals.any p := fun p =>
      Bool.eq_iff_iff.mpr ⟨fun h0 => let ⟨w, hw, hp⟩ := List.any_eq_true.mp h0; List.any_eq_true.mpr ⟨w, hperm.mem_iff.mpr hw, hp⟩,
        fun h0 => let ⟨w, hw, hp⟩ := List.any_eq_true.mp h0; List.any_eq_true.mpr ⟨w, hperm.mem_iff.mp hw, hp⟩⟩
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun w hw => hV.absValOk A hA_mem w (hperm.mem_iff.mpr hw))
      (fun l _ => hany_eq _)
      (fun l hc => by rwa [hany_eq] at hc)
      (fun l hc => by rwa [hany_eq] at hc)
      (fun l hc => by rwa [hany_eq])
      (fun hs w hw => (hV.staticOk A hA_mem hs).2.1 w (hperm.mem_iff.mpr hw))⟩
  | @absPermProjs Ω_l A projs' _ hA hperm _ huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    refine .inl ⟨R, hV.of_updateAbsProjs_local hA huniq
      (fun p hp => hV.absProjOk A hA_mem p (hperm.mem_iff.mpr hp))
      (fun _ => or_congr_right (or_congr
        ⟨fun ⟨s, t, Rr, hp, hr⟩ => ⟨s, t, Rr, hperm.mem_iff.mpr hp, hr⟩, fun ⟨s, t, Rr, hp, hr⟩ => ⟨s, t, Rr, hperm.mem_iff.mp hp, hr⟩⟩
        ⟨fun ⟨l, t, Rr, hp, hr⟩ => ⟨l, t, Rr, hperm.mem_iff.mpr hp, hr⟩, fun ⟨l, t, Rr, hp, hr⟩ => ⟨l, t, Rr, hperm.mem_iff.mp hp, hr⟩⟩))
      (fun hs => by have hp0 := (hV.staticOk A hA_mem hs).2.2; rw [hp0] at hperm; exact hperm.nil_eq.symm)⟩
  | substLoan hfresh hvalid =>
    exact .inl (hV.of_substLoan hfresh hvalid)
  | botCongr hlook hupd hty huniq _ =>
    refine .inl ⟨R, hV.of_hole_update_same_rank hlook hupd huniq
      (.inr fun _ => hty.symm)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by simp [valCarrierRk, peelLoanShr] at hk)
      (fun _ => trivial) (fun _ hd => hd)
      (fun _ _ _ _ => trivial) (fun _ h0 => nomatch h0)
      (fun _ _ _ hor _ => by rcases hor with h0 | h0 <;> cases h0)
      (fun _ _ _ => rfl) (fun _ => rfl)
      (fun _ _ => ⟨rfl, rfl, fun h0 => nomatch h0⟩) (fun _ _ => rfl)⟩
  | borrowCongr hv hlook hupd hty huniq _ =>
    refine .inl ⟨R, hV.of_hole_update_same_rank hlook hupd huniq
      (.inr fun h0 => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [LLBCSharp.Val.ty] at h0)
      (fun _ _ ⟨⟨_, hk, _⟩, _⟩ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [valCarrierRk, peelLoanShr] at hk)
      (fun hg => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hg)
      (fun _ ⟨_, hm, _⟩ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [valDeadRk] at hm)
      (fun _ _ _ hs => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hs)
      (fun _ h0 => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h0)
      (fun _ _ _ hor _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hor with h0 | h0 <;> cases h0)
      (fun _ _ _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      (fun h0 => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h0)
      (fun _ _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, fun h0 => nomatch h0⟩)
      (fun _ _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)⟩
  | toSymbolicWithBorrows hlook hmove hmutPlain _ _ hnotInBor hnotInAbs hfreshSym _ hupd htoAbs _ _ hty huniq _ hnoSymB _ _ hnoStaticReg _ =>
    exact .inl (hV.of_toSymbolicWithBorrows hlook hmove hmutPlain hnotInBor hnotInAbs hfreshSym hupd htoAbs hty huniq hnoSymB hnoStaticReg)
  | substSymB _ hfresh _ =>
    exact .inl (hV.of_substSymB hfresh)
  | joinNestedMutBor hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs _ _ _ _ _ _ _ _ hty huniq _ hnoSymB _ _ hmove hnoStaticReg hnoStaticTy =>
    exact .inl (hV.of_joinNestedMutBor hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs hty huniq hnoSymB hmove hnoStaticReg hnoStaticTy)
  | @splitProjLoans Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf _ hA huniq hprojs _ _ _ _ _ _ _ _ =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    refine .inl ⟨R, hV.of_updateAbsProjs_local hA huniq
      (fun p hp => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
        rcases hp with (h0 | (rfl | rfl)) | h1
        · exact hV.absProjOk A hA_mem p (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_left _ h0))
        · trivial
        · trivial
        · exact hV.absProjOk A hA_mem p (by rw [hprojs]; exact List.mem_append_right _ h1))
      (fun _ => or_congr_right (or_congr
        ⟨fun ⟨s, t, Rr, hp, hr⟩ => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
          rcases hp with (h0 | (h0 | h0)) | h1
          · exact ⟨s, t, Rr, by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_left _ h0), hr⟩
          · injection h0 with hs _ _; subst hs; exact ⟨s, τ, Rs, by rw [hprojs]; simp, hr⟩
          · injection h0 with hs _ _; subst hs; exact ⟨s, τ, Rs, by rw [hprojs]; simp, hr⟩
          · exact ⟨s, t, Rr, by rw [hprojs]; exact List.mem_append_right _ h1, hr⟩,
         fun ⟨s, t, Rr, hp, hr⟩ => by
          rw [hprojs] at hp; simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with (h0 | h0) | h1
          · exact ⟨s, t, Rr, List.mem_append_left _ (List.mem_append_left _ h0), hr⟩
          · injection h0 with hs _ _; subst hs; exact ⟨s, τ₁, R₁, by simp, hr⟩
          · exact ⟨s, t, Rr, List.mem_append_right _ h1, hr⟩⟩
        ⟨fun ⟨l, t, Rr, hp, hr⟩ => ⟨l, t, Rr, by
          rw [hprojs]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp ⊢
          rcases hp with (h0 | (h0 | h0)) | h1
          · exact .inl (.inl h0)
          · cases h0
          · cases h0
          · exact .inr h1, hr⟩,
         fun ⟨l, t, Rr, hp, hr⟩ => ⟨l, t, Rr, by
          rw [hprojs] at hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp ⊢
          rcases hp with (h0 | h0) | h1
          · exact .inl (.inl h0)
          · cases h0
          · exact .inr h1, hr⟩⟩))
      (fun hs => by have hp0 := (hV.staticOk A hA_mem hs).2.2; rw [hp0] at hprojs; simp at hprojs)⟩
  | @splitProjBorrows Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf _ hA huniq hprojs _ _ _ _ _ _ _ =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hpb_ok := hV.absProjOk A hA_mem (.projBorrows σ τ Rs) (by rw [hprojs]; simp)
    refine .inl ⟨R, hV.of_updateAbsProjs_local hA huniq
      (fun p hp => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
        rcases hp with (h0 | (rfl | rfl)) | h1
        · exact hV.absProjOk A hA_mem p (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_left _ h0))
        · exact hpb_ok
        · exact hpb_ok
        · exact hV.absProjOk A hA_mem p (by rw [hprojs]; exact List.mem_append_right _ h1))
      (fun _ => or_congr_right (or_congr
        ⟨fun ⟨s, t, Rr, hp, hr⟩ => ⟨s, t, Rr, by
          rw [hprojs]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp ⊢
          rcases hp with (h0 | (h0 | h0)) | h1
          · exact .inl (.inl h0)
          · cases h0
          · cases h0
          · exact .inr h1, hr⟩,
         fun ⟨s, t, Rr, hp, hr⟩ => ⟨s, t, Rr, by
          rw [hprojs] at hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp ⊢
          rcases hp with (h0 | h0) | h1
          · exact .inl (.inl h0)
          · cases h0
          · exact .inr h1, hr⟩⟩
        ⟨fun ⟨l, t, Rr, hp, hr⟩ => ⟨l, t, Rr, by
          rw [hprojs]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp ⊢
          rcases hp with (h0 | (h0 | h0)) | h1
          · exact .inl (.inl h0)
          · cases h0
          · cases h0
          · exact .inr h1, hr⟩,
         fun ⟨l, t, Rr, hp, hr⟩ => ⟨l, t, Rr, by
          rw [hprojs] at hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp ⊢
          rcases hp with (h0 | h0) | h1
          · exact .inl (.inl h0)
          · cases h0
          · exact .inr h1, hr⟩⟩))
      (fun hs => by have hp0 := (hV.staticOk A hA_mem hs).2.2; rw [hp0] at hprojs; simp at hprojs)⟩
  | @dropStaticMut _ _ h_bor ℓ v_plain A τ _ hlook hnotInBor hnotInAbs hplain hA hstatic hloan _ _ hupd =>
    rcases hV.of_env_clear_to_bot hlook hnotInBor hnotInAbs rfl hupd with
      ⟨y, hy, _, hget', habs'⟩ | ⟨_, _, hV₁⟩
    · exact .inr ⟨y, hy, hV.deadVar_of_same_abs hget' habs'⟩
    · refine .inl ⟨R, hV₁.restoreExt hV.extMode fun ℓ_ext hext => ?_⟩
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      have hℓ_none := (hV.staticOk A hA hstatic).1 ℓ
        (List.any_eq_true.mpr ⟨.loanMut ℓ τ, hloan, by simp [LLBCSharp.Val.containsLoanMut]⟩)
      have hne : (ℓ_ext == ℓ) = Bool.false := beq_false_of_ne fun he => by rw [he, hℓ_none.2] at hfs; cases hfs
      exact ⟨hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl rfl
        (by simp [LLBCSharp.Val.containsBorrowMut, hne, containsBorrowMut_false_of_isPlainVal ℓ_ext hplain]), hfs⟩
  | @dropStaticLoanMut Ω_l A ℓ τ pre suf _ hA hstatic hvals _ _ huniq =>
    have hA_mem : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hℓ_none := (hV.staticOk A hA_mem hstatic).1 ℓ
      (by rw [LLBCSharp.RegionAbs.containsLoanMut, hvals]; simp [LLBCSharp.Val.containsLoanMut])
    have hsub_mem : ∀ w ∈ pre ++ suf, w ∈ A.vals := fun w hw => by
      rw [hvals]; exact (List.mem_append.mp hw).elim (fun h0 => List.mem_append_left _ (List.mem_append_left _ h0)) (List.mem_append_right _)
    refine .inl ⟨R, hV.of_updateAbsVals_local hA huniq
      (fun w hw => hV.absValOk A hA_mem w (hsub_mem w hw))
      (fun l hfn => by
        have hbf : (l == ℓ) = Bool.false := beq_false_of_ne fun he => by subst he; exact hfn hℓ_none.2
        unfold LLBCSharp.RegionAbs.containsLoanMut; rw [hvals]; simp [LLBCSharp.Val.containsLoanMut, hbf])
      (fun _ hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun _ hc => by obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc; exact List.any_eq_true.mpr ⟨w, hsub_mem w hw, hwc⟩)
      (fun _ hc => by unfold LLBCSharp.RegionAbs.containsBorrowMut at hc; rw [hvals] at hc; simpa [LLBCSharp.Val.containsBorrowMut] using hc)
      (fun hs w hw => (hV.staticOk A hA_mem hs).2.1 w (hsub_mem w hw))⟩
  | dropStaticShr hlook hnotInBor hnotInAbs _ _ _ hupd =>
    rcases hV.of_env_clear_to_bot hlook hnotInBor hnotInAbs rfl hupd with
      ⟨y, hy, _, hget', habs'⟩ | ⟨_, _, hV₁⟩
    · exact .inr ⟨y, hy, hV.deadVar_of_same_abs hget' habs'⟩
    · refine .inl ⟨R, hV₁.restoreExt hV.extMode fun ℓ_ext hext => ?_⟩
      obtain ⟨hpin, hfs⟩ := hV.extLoanOk ℓ_ext hext
      exact ⟨hpin.of_update hlook hupd (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl rfl
        (fun h0 => nomatch h0), hfs⟩
  | introEmptyAbs _ _ =>
    exact .inl ⟨R, hV.of_pushAbs (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
      (fun _ => ⟨(fun _ h0 => nomatch h0), (fun _ h0 => nomatch h0), rfl⟩)
      (fun _ _ => ⟨rfl, rfl⟩)⟩
  | congr _ _ ih => exact ih hV

/-! #### Stage B4: `ClosedPred` Instances & Shared Symbolic Rejection Helpers -/

def UnrankedClean (Ω : SState) : Prop :=
  ∃ R, ValidBipolarRank Bool.false none none none 0 R Ω

theorem closedPred_validBipolarRank_noEx (allowBot : Bool)
    (deadVar : Option LLBCSharp.Var) (extLoan : Option SLoan) :
    ClosedPred (fun Ω => ∃ R, ValidBipolarRank allowBot deadVar none extLoan 0 R Ω) where
  reorg := fun ⟨_, hV⟩ hr => (hV.of_reorg hr).elim id fun ⟨_, h, _⟩ => nomatch h
  expandLeft := fun ⟨_, hV⟩ he => hV.of_expandSymSum he
  stateRel := fun ⟨_, hV⟩ hs => (hV.of_stateRelITree hs).elim id fun ⟨_, h, _⟩ => nomatch h

theorem closedPred_deadVar (x : LLBCSharp.Var) : ClosedPred (DeadVar x) :=
  closedPred_validBipolarRank_noEx Bool.true (some x) none

theorem closedPred_trapB (ℓ_ext : SLoan) : ClosedPred (TrapB ℓ_ext) :=
  closedPred_validBipolarRank_noEx Bool.false none (some ℓ_ext)

theorem closedPred_unrankedClean : ClosedPred UnrankedClean :=
  closedPred_validBipolarRank_noEx Bool.false none none

theorem closedPred_lockedXP_or_deadP :
    ClosedPred (fun Ω => LockedXP Ω ∨ DeadVar "p" Ω) where
  reorg
    | .inl ⟨_, hV⟩, hr => (hV.of_reorg hr).imp_right fun ⟨_, hEq, hd⟩ => Option.some.inj hEq ▸ hd
    | .inr hd, hr => .inr ((closedPred_deadVar "p").reorg hd hr)
  expandLeft
    | .inl ⟨_, hV⟩, he => .inl (hV.of_expandSymSum he)
    | .inr hd, he => .inr ((closedPred_deadVar "p").expandLeft hd he)
  stateRel
    | .inl ⟨_, hV⟩, hs => (hV.of_stateRelITree hs).imp_right fun ⟨_, hEq, hd⟩ => Option.some.inj hEq ▸ hd
    | .inr hd, hs => .inr ((closedPred_deadVar "p").stateRel hd hs)

theorem resolvePlace_deref_var_mut {Ω : SState} {x : LLBCSharp.Var} {τ : STy} {h : SHole}
    (hres : LLBCSharp.ResolvePlace Ω .mut (.deref (.var x τ)) h) :
    ∃ ℓ v, h = .step (.id (.var x)) .borrowMut ∧ Ω (.var x) = some (.borrowMut ℓ v) := by
  cases hres with
  | derefMutBorrow _ hp hlook =>
    cases hp with
    | sub h0 => cases h0; exact ⟨_, _, rfl, hlook⟩

theorem deadVar_val_shape {x : LLBCSharp.Var} {Ω : SState} (hd : DeadVar x Ω) :
    ∃ v, Ω (.var x) = some v ∧ ((∃ τ, v = .bot τ) ∨ (∃ ℓ τ, v = .loanMut ℓ τ)) := by
  obtain ⟨R, hV⟩ := hd
  obtain ⟨v, hv, hdk⟩ := hV.deadOk x rfl
  cases v <;> simp [valDeadRk] at hdk
  · exact ⟨_, hv, .inl ⟨_, rfl⟩⟩
  · exact ⟨_, hv, .inr ⟨_, _, rfl⟩⟩

theorem deadVar_not_deref_mut {x : LLBCSharp.Var} {τ : STy} {Ω : SState} {h : SHole}
    (hd : DeadVar x Ω) (hres : LLBCSharp.ResolvePlace Ω .mut (.deref (.var x τ)) h) : False := by
  obtain ⟨_, _, _, hbm⟩ := resolvePlace_deref_var_mut hres
  obtain ⟨_, hv, hsh⟩ := deadVar_val_shape hd
  rw [hbm] at hv; injection hv with hEq; subst hEq
  rcases hsh with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem deadVar_not_copy {x : LLBCSharp.Var} {τ : STy} {Ω Ω' : SState} {v : SVal}
    (hd : DeadVar x Ω) (hrv : LLBCSharp.EvalRval .llbcSharp Ω (.op (.copy (.var x τ))) v Ω') : False := by
  cases hrv with
  | op hop =>
    cases hop with
    | copy hrd hcp =>
      cases hrd with
      | mk hres hlook _ =>
        cases hres
        obtain ⟨vd, hvd, hsh⟩ := deadVar_val_shape hd
        simp only [LLBCSharp.State.lookup, hvd, Option.some.injEq] at hlook
        subst hlook
        rcases hsh with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hcp

theorem projOutput_noBorrows_abs_empty {Ω : SState} {τ : STy} {v : SVal}
    {A_out : LLBCSharp.RegionVar → List SVal × List SProj}
    (h : LLBCSharp.ProjOutput Ω τ v A_out) (hno : τ.hasBorrows = Bool.false) (ρ : LLBCSharp.RegionVar) :
    (A_out ρ).1 = [] := by
  induction h with
  | symbolic _ _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hno
    simp [ih₀ hno.1, ih₁ hno.2]
  | shared _ _ _ | sharedUnfold _ _ _ _ _ | «mut» _ _ _ => simp [LLBCSharp.Ty.hasBorrows] at hno
  | symProj hbor _ _ => rw [hno] at hbor; cases hbor

theorem projOutputList_noBorrows_abs_empty {Ω : SState} {τs : List STy} {vs : List SVal}
    {A_out : LLBCSharp.RegionVar → List SVal × List SProj}
    (h : LLBCSharp.ProjOutputList Ω τs vs A_out)
    (hno : ∀ τ ∈ τs, τ.hasBorrows = Bool.false) (ρ : LLBCSharp.RegionVar) :
    (A_out ρ).1 = [] := by
  induction h with
  | nil => rfl
  | cons hh _ _ ih =>
    simp [projOutput_noBorrows_abs_empty hh (hno _ (.head _)) ρ,
      ih (fun τ hτ => hno τ (.tail _ hτ))]

theorem unrankedClean_of_initSym_noBorrows {fd : LLBCSharp.FunDecl}
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List SVal × List SProj}
    {paramVals : List SVal} {Ω₀ : SState}
    (hreg : fd.regions = []) (hno : ∀ τ ∈ fd.params.map Prod.snd, τ.hasBorrows = Bool.false)
    (hinit : LLBCSharp.InitSym fd absIds A_ext paramVals Ω₀) :
    UnrankedClean Ω₀ := by
  have habs_nil : Ω₀.abs = [] := by
    cases hinit with
    | @mk _ A_out_params _ _ _ hlen _ _ hparams _ _ hA_in =>
      have ha : absIds = [] := List.eq_nil_of_length_eq_zero (by simpa [hreg] using hlen)
      have hs : (A_out_params LLBCSharp.staticRegion).1 = [] :=
        projOutputList_noBorrows_abs_empty hparams hno _
      simp [LLBCSharp.FunDecl.initSymState_abs, hA_in, ha, hreg, hs]
    | mkNested hnested =>
      exact False.elim (hnested (by simp [LLBCSharp.FunDecl.nestedInnerRegions, hreg]))
  exact ⟨RankCtx.empty, {
    wf := ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h),
           (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    wfCap := fun h => nomatch h
    deadOk := fun _ h => nomatch h
    exDisj := fun _ _ h _ => nomatch h
    exMode := fun h => nomatch h
    extMode := fun h => nomatch h
    envOk := fun _ v _ => .inr (.inr (valBipolarGuard_empty Bool.false v))
    absValOk := fun _ hA => by rw [habs_nil] at hA; cases hA
    absProjOk := fun _ hA => by rw [habs_nil] at hA; cases hA
    staticOk := fun _ hA => by rw [habs_nil] at hA; cases hA
    extLoanOk := fun _ h => nomatch h }⟩

theorem state_get_with_abs (s : SState) (a : List SAbs) (id : LLBCSharp.Ident) :
    ({ env := s.env, abs := a } : SState) id = s id := rfl

theorem ValidBipolarRank.of_set_var_bipolar {allowBot : Bool}
    {deadVar ex : Option LLBCSharp.Var} {R : RankCtx} {Ω : SState}
    {x : LLBCSharp.Var} {w : SVal}
    (hV : ValidBipolarRank allowBot deadVar ex none 0 R Ω)
    (hnd : deadVar ≠ some x) (_hne : ex ≠ some x)
    (hw : ValBipolarGuard allowBot R w) :
    ValidBipolarRank allowBot deadVar ex none 0 R (Ω.set (.var x) w) where
  wf := hV.wf
  wfCap h := nomatch h
  deadOk d hd := by
    have hne_d : (LLBCSharp.Ident.var d == .var x) = Bool.false :=
      beq_false_of_ne fun he => hnd (LLBCSharp.Ident.var.inj he ▸ hd)
    simpa [LLBCSharp.State.set_apply, hne_d] using hV.deadOk d hd
  exDisj := hV.exDisj
  exMode := hV.exMode
  extMode := hV.extMode
  envOk id v hv := by
    simp only [LLBCSharp.State.set_apply] at hv
    by_cases hid : id == .var x
    · simp only [hid, ↓reduceIte, Option.some.injEq] at hv; subst hv; exact .inr (.inr hw)
    · simp only [hid, Bool.false_eq_true, ↓reduceIte] at hv; exact hV.envOk id v hv
  absValOk := hV.absValOk
  absProjOk := hV.absProjOk
  staticOk := hV.staticOk
  extLoanOk _ h := nomatch h


end LeanDev.LLBC.PanicUnwind.RejectEngine
