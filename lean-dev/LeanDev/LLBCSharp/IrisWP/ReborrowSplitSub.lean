import LeanDev.LLBCSharp.IrisWP.SharedReborrowBase

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

private theorem srv_findSharedLoan_none' {Ω : State} {x x_k x_f : Val}
    {sp_x : List (Loan × Loan)} (hx : SharedReborrowVal Ω x x_k x_f sp_x) {ℓ' : Loan}
    (hnx : ℓ' ∉ x.allLoansShr) (hnsp : ℓ' ∉ sp_x.map Prod.snd) :
    x_k.findSharedLoan? ℓ' = none ∧ x_f.findSharedLoan? ℓ' = none := by
  have hc := srv_loansShr_characterization hx
  refine ⟨rb_findSharedLoan?_none ?_, rb_findSharedLoan?_none ?_⟩
  · cases hcs : x_k.containsLoanShr ℓ' with
    | false => rfl
    | true =>
      rcases hc.2.1 ℓ' hcs with h1 | h2
      · exact absurd h1 hnx
      · exact absurd h2 hnsp
  · cases hcs : x_f.containsLoanShr ℓ' with
    | false => rfl
    | true =>
      rcases hc.2.2.1 ℓ' hcs with h1 | h2
      · exact absurd h1 hnx
      · exact absurd h2 hnsp

private theorem findSharedLoan?_none_of_not_mem {v : Val} {ℓ : Loan}
    (h : ℓ ∉ v.allLoansShr) : v.findSharedLoan? ℓ = none := by
  apply rb_findSharedLoan?_none
  cases hcs : v.containsLoanShr ℓ with
  | false => rfl
  | true => exact absurd (Val.mem_allLoansShr_iff.mpr hcs) h

theorem SharedReborrowVal.eval_bound_split {Ω : State} {ρ ρ' : DataEnv} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    (hnd_v : v.allLoansShr.Nodup) (hnd_sp : (splits.map Prod.snd).Nodup)
    (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    {hv : DataVal} (hev : EvalValData Ω ρ v (some hv)) (hb : SrvBound ρ' v_f hv)
    {ℓ_a ℓ_r : Loan} (hmem : (ℓ_a, ℓ_r) ∈ splits) {w : Val} (hf : v.findSharedLoan? ℓ_a = some w) :
    ∃ w_k w_f sp hv_w, SharedReborrowVal Ω w w_k w_f sp ∧ EvalValData Ω ρ w (some hv_w) ∧
      SrvBound ρ' w_f hv_w ∧
      ((v_k.findSharedLoan? ℓ_a = some w_k ∧ v_f.findSharedLoan? ℓ_r = some w_f) ∨
       (v_f.findSharedLoan? ℓ_a = some w_f ∧ v_k.findSharedLoan? ℓ_r = some w_k)) := by
  induction h generalizing hv with
  | lit _ | rawPtr _ _ _ => nomatch hmem
  | borrowShr _ _ => nomatch hmem
  | sym _ _ _ _ => nomatch hmem
  | left τ _ ih =>
    rcases rb_evalVal_left_inv hev with ⟨hvl, rfl, hevl⟩
    cases hb with | left _ hb' =>
      exact ih hnd_v hnd_sp hdisj_sp hevl hb' hmem hf
  | right τ _ ih =>
    rcases rb_evalVal_right_inv hev with ⟨hvr, rfl, hevr⟩
    cases hb with | right _ hb' =>
      exact ih hnd_v hnd_sp hdisj_sp hevr hb' hmem hf
  | @pair a a_k a_f b b_k b_f sp_a sp_b ha hb_rel hdisj_ab iha ihb =>
    rcases rb_evalVal_pair_inv hev with ⟨hva, hvb, rfl, heva, hevb⟩
    cases hb with | pair hba hbb =>
    have hnd_a : a.allLoansShr.Nodup := (List.nodup_append.mp hnd_v).1
    have hnd_b : b.allLoansShr.Nodup := (List.nodup_append.mp hnd_v).2.1
    have hdisj_v : ∀ x ∈ a.allLoansShr, ∀ y ∈ b.allLoansShr, x ≠ y := (List.nodup_append.mp hnd_v).2.2
    rw [List.map_append, List.nodup_append] at hnd_sp
    rcases List.mem_append.mp hmem with ha_mem | hb_mem
    · have hℓa_a : ℓ_a ∈ a.allLoansShr :=
        (srv_loansShr_characterization ha).2.2.2.mem (List.mem_map.mpr ⟨_, ha_mem, rfl⟩)
      have hℓa_nb : ℓ_a ∉ b.allLoansShr := fun h => hdisj_v _ hℓa_a _ h rfl
      have hdisj_a : ∀ p ∈ sp_a, p.2 ∉ a.allLoansShr := fun p hp h =>
        hdisj_sp p (List.mem_append_left _ hp) (List.mem_append_left _ h)
      have hfa : a.findSharedLoan? ℓ_a = some w := by
        dsimp [Val.findSharedLoan?] at hf
        cases hca : a.findSharedLoan? ℓ_a with
        | some u => rw [hca] at hf; exact hf
        | none =>
          rw [hca, findSharedLoan?_none_of_not_mem hℓa_nb] at hf
          exact absurd hf (by simp)
      rcases iha hnd_a hnd_sp.1 hdisj_a heva hba ha_mem hfa with
        ⟨w_k, w_f, sp, hv_w, hsrv, hevw, hbw, hres⟩
      refine ⟨w_k, w_f, sp, hv_w, hsrv, hevw, hbw, ?_⟩
      rcases hres with ⟨hk, hf'⟩ | ⟨hf', hk⟩
      · exact Or.inl ⟨by simp [Val.findSharedLoan?, hk], by simp [Val.findSharedLoan?, hf']⟩
      · exact Or.inr ⟨by simp [Val.findSharedLoan?, hf'], by simp [Val.findSharedLoan?, hk]⟩
    · have hℓa_b : ℓ_a ∈ b.allLoansShr :=
        (srv_loansShr_characterization hb_rel).2.2.2.mem (List.mem_map.mpr ⟨_, hb_mem, rfl⟩)
      have hℓa_na : ℓ_a ∉ a.allLoansShr := fun h => hdisj_v _ h _ hℓa_b rfl
      have hℓa_nspa : ℓ_a ∉ sp_a.map Prod.snd := fun h => by
        rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
        exact hdisj_sp p (List.mem_append_left _ hp) (List.mem_append_right _ hℓa_b)
      have hℓr_na : ℓ_r ∉ a.allLoansShr := fun h =>
        hdisj_sp _ (List.mem_append_right _ hb_mem) (List.mem_append_left _ h)
      have hℓr_nspa : ℓ_r ∉ sp_a.map Prod.snd := fun h =>
        hnd_sp.2.2 _ h _ (List.mem_map.mpr ⟨_, hb_mem, rfl⟩) rfl
      have hdisj_b : ∀ p ∈ sp_b, p.2 ∉ b.allLoansShr := fun p hp h =>
        hdisj_sp p (List.mem_append_right _ hp) (List.mem_append_right _ h)
      have hfb : b.findSharedLoan? ℓ_a = some w := by
        simpa [Val.findSharedLoan?, findSharedLoan?_none_of_not_mem hℓa_na] using hf
      rcases ihb hnd_b hnd_sp.2.1 hdisj_b hevb hbb hb_mem hfb with
        ⟨w_k, w_f, sp, hv_w, hsrv, hevw, hbw, hres⟩
      have ha_a := srv_findSharedLoan_none' ha hℓa_na hℓa_nspa
      have ha_r := srv_findSharedLoan_none' ha hℓr_na hℓr_nspa
      refine ⟨w_k, w_f, sp, hv_w, hsrv, hevw, hbw, ?_⟩
      rcases hres with ⟨hk, hf'⟩ | ⟨hf', hk⟩
      · exact Or.inl ⟨by simp [Val.findSharedLoan?, ha_a.1, hk],
                      by simp [Val.findSharedLoan?, ha_r.2, hf']⟩
      · exact Or.inr ⟨by simp [Val.findSharedLoan?, ha_a.2, hf'],
                      by simp [Val.findSharedLoan?, ha_r.1, hk]⟩
  | @loanShr_keep ℓ w0 wk0 wf0 sp hinner ih =>
    cases hev with | loanShr _ hevw0 =>
    have hnd := List.nodup_cons.mp (by simpa [Val.allLoansShr] using hnd_v)
    have hdisj' : ∀ p ∈ sp, p.2 ∉ w0.allLoansShr := fun p hp h =>
      hdisj_sp p hp (by simp [Val.allLoansShr, h])
    have hℓa_w : ℓ_a ∈ w0.allLoansShr :=
      (srv_loansShr_characterization hinner).2.2.2.mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    have hne_a : ℓ ≠ ℓ_a := fun h => hnd.1 (h ▸ hℓa_w)
    have hne_r : ℓ ≠ ℓ_r := fun h => hdisj_sp _ hmem (by simp [Val.allLoansShr, h])
    have hf' : w0.findSharedLoan? ℓ_a = some w := by
      simpa [Val.findSharedLoan?, hne_a] using hf
    rcases ih hnd.2 hnd_sp hdisj' hevw0 hb hmem hf' with
      ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, hres⟩
    refine ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, ?_⟩
    rcases hres with ⟨hk, hf''⟩ | ⟨hf'', hk⟩
    · exact Or.inl ⟨by simpa [Val.findSharedLoan?, hne_a] using hk, hf''⟩
    · exact Or.inr ⟨hf'', by simpa [Val.findSharedLoan?, hne_r] using hk⟩
  | @loanShr_fresh ℓ w0 wk0 wf0 sp hinner ih =>
    cases hev with | loanShr _ hevw0 =>
    cases hb with | loanShr _ hbw0 =>
    have hnd := List.nodup_cons.mp (by simpa [Val.allLoansShr] using hnd_v)
    have hdisj' : ∀ p ∈ sp, p.2 ∉ w0.allLoansShr := fun p hp h =>
      hdisj_sp p hp (by simp [Val.allLoansShr, h])
    have hℓa_w : ℓ_a ∈ w0.allLoansShr :=
      (srv_loansShr_characterization hinner).2.2.2.mem (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    have hne_a : ℓ ≠ ℓ_a := fun h => hnd.1 (h ▸ hℓa_w)
    have hne_r : ℓ ≠ ℓ_r := fun h => hdisj_sp _ hmem (by simp [Val.allLoansShr, h])
    have hf' : w0.findSharedLoan? ℓ_a = some w := by
      simpa [Val.findSharedLoan?, hne_a] using hf
    rcases ih hnd.2 hnd_sp hdisj' hevw0 hbw0 hmem hf' with
      ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, hres⟩
    refine ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, ?_⟩
    rcases hres with ⟨hk, hf''⟩ | ⟨hf'', hk⟩
    · exact Or.inl ⟨hk, by simpa [Val.findSharedLoan?, hne_r] using hf''⟩
    · exact Or.inr ⟨by simpa [Val.findSharedLoan?, hne_a] using hf'', hk⟩
  | @loanShr_split_keep ℓ₀ ℓ₁ w0 wk0 wf0 sp hinner ih =>
    cases hev with | loanShr _ hevw0 =>
    cases hb with | loanShr _ hbw0 =>
    rcases List.mem_cons.mp hmem with h_eq | hmem'
    · cases h_eq
      have hw : w0 = w := by simpa [Val.findSharedLoan?] using hf
      subst hw
      exact ⟨wk0, wf0, sp, hv, hinner, hevw0, hbw0,
        Or.inl ⟨by simp [Val.findSharedLoan?], by simp [Val.findSharedLoan?]⟩⟩
    · have hnd := List.nodup_cons.mp (by simpa [Val.allLoansShr] using hnd_v)
      simp only [List.map_cons, List.nodup_cons] at hnd_sp
      have hdisj' : ∀ p ∈ sp, p.2 ∉ w0.allLoansShr := fun p hp h =>
        hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, h])
      have hℓa_w : ℓ_a ∈ w0.allLoansShr :=
        (srv_loansShr_characterization hinner).2.2.2.mem (List.mem_map.mpr ⟨_, hmem', rfl⟩)
      have hne_0a : ℓ₀ ≠ ℓ_a := fun h => hnd.1 (h ▸ hℓa_w)
      have hne_0r : ℓ₀ ≠ ℓ_r := fun h =>
        hdisj_sp _ (List.mem_cons_of_mem _ hmem') (by simp [Val.allLoansShr, h])
      have hne_1a : ℓ₁ ≠ ℓ_a := fun h =>
        hdisj_sp _ List.mem_cons_self (by simp [Val.allLoansShr, h ▸ hℓa_w])
      have hne_1r : ℓ₁ ≠ ℓ_r := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hmem', rfl⟩)
      have hf' : w0.findSharedLoan? ℓ_a = some w := by
        simpa [Val.findSharedLoan?, hne_0a] using hf
      rcases ih hnd.2 hnd_sp.2 hdisj' hevw0 hbw0 hmem' hf' with
        ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, hres⟩
      refine ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, ?_⟩
      rcases hres with ⟨hk, hf''⟩ | ⟨hf'', hk⟩
      · exact Or.inl ⟨by simpa [Val.findSharedLoan?, hne_0a] using hk,
                      by simpa [Val.findSharedLoan?, hne_1r] using hf''⟩
      · exact Or.inr ⟨by simpa [Val.findSharedLoan?, hne_1a] using hf'',
                      by simpa [Val.findSharedLoan?, hne_0r] using hk⟩
  | @loanShr_split_fresh ℓ₀ ℓ₁ w0 wk0 wf0 sp hinner ih =>
    cases hev with | loanShr _ hevw0 =>
    cases hb with | loanShr _ hbw0 =>
    rcases List.mem_cons.mp hmem with h_eq | hmem'
    · cases h_eq
      have hw : w0 = w := by simpa [Val.findSharedLoan?] using hf
      subst hw
      exact ⟨wk0, wf0, sp, hv, hinner, hevw0, hbw0,
        Or.inr ⟨by simp [Val.findSharedLoan?], by simp [Val.findSharedLoan?]⟩⟩
    · have hnd := List.nodup_cons.mp (by simpa [Val.allLoansShr] using hnd_v)
      simp only [List.map_cons, List.nodup_cons] at hnd_sp
      have hdisj' : ∀ p ∈ sp, p.2 ∉ w0.allLoansShr := fun p hp h =>
        hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, h])
      have hℓa_w : ℓ_a ∈ w0.allLoansShr :=
        (srv_loansShr_characterization hinner).2.2.2.mem (List.mem_map.mpr ⟨_, hmem', rfl⟩)
      have hne_0a : ℓ₀ ≠ ℓ_a := fun h => hnd.1 (h ▸ hℓa_w)
      have hne_0r : ℓ₀ ≠ ℓ_r := fun h =>
        hdisj_sp _ (List.mem_cons_of_mem _ hmem') (by simp [Val.allLoansShr, h])
      have hne_1a : ℓ₁ ≠ ℓ_a := fun h =>
        hdisj_sp _ List.mem_cons_self (by simp [Val.allLoansShr, h ▸ hℓa_w])
      have hne_1r : ℓ₁ ≠ ℓ_r := fun h => hnd_sp.1 (h ▸ List.mem_map.mpr ⟨_, hmem', rfl⟩)
      have hf' : w0.findSharedLoan? ℓ_a = some w := by
        simpa [Val.findSharedLoan?, hne_0a] using hf
      rcases ih hnd.2 hnd_sp.2 hdisj' hevw0 hbw0 hmem' hf' with
        ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, hres⟩
      refine ⟨w_k, w_f, sp', hv_w, hsrv, hevw, hbw, ?_⟩
      rcases hres with ⟨hk, hf''⟩ | ⟨hf'', hk⟩
      · exact Or.inl ⟨by simpa [Val.findSharedLoan?, hne_1a] using hk,
                      by simpa [Val.findSharedLoan?, hne_0r] using hf''⟩
      · exact Or.inr ⟨by simpa [Val.findSharedLoan?, hne_0a] using hf'',
                      by simpa [Val.findSharedLoan?, hne_1r] using hk⟩

end LeanDev.LLBCSharp.IrisWP
