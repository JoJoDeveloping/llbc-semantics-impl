import LeanDev.LLBCSharp.IrisWP.ReborrowPayloadFresh
import LeanDev.LLBCSharp.IrisWP.ReborrowPayloadShift
import LeanDev.LLBCSharp.IrisWP.ReborrowEvalTransport
import LeanDev.LLBCSharp.IrisWP.ReborrowEntryShift
import LeanDev.LLBCSharp.IrisWP.ReborrowAbsRebalance
import LeanDev.LLBCSharp.IrisWP.ReborrowSplitSub

/-!
# General soundness of `Le-Reborrow-SharedLoan` (`StateRelReborrowLoan`)

Soundness of `StateRelITree.reborrowSharedLoan` for arbitrary `SharedReborrowVal Ω_l v v_keep v_fresh splits`
(nested shared loans inside the reborrowed value, including split loans).

Design (see `wave3_rbloan_plan.md`):
- `L' := L ∘ origLoan ℓ₀ ℓ₁ splits`, `S' := S ∘ origLoan ℓ₀ ℓ₁ splits` (fresh `ℓ₁`/`ℓ_r` alias `ℓ₀`/`ℓ_a`);
- the fresh abstraction `A = {borrow^s ℓ₁, loan^s ℓ₀ v_keep}` requires `ℓ₀ ↦ r` plus the tokens `Gk` of the
  nested loans of `v_keep`, and returns them as one `ℓ₁`-token `r + embedLoans Gk v_keep`
  (`shrValCellsN_embedLoans_equiv`);
- the physical side (`ℓ₁` node) issues `q_out₀ + embedLoans Gk v_keep`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

/-- Extension of `r : ShrFrac` by a non-negative fraction vector `D`. -/
def ShrFrac.addN (r : ShrFrac) (D : NFrac) : ShrFrac :=
  ⟨r.val + D, by
    obtain ⟨p, hp⟩ := r.property
    refine ⟨p, ?_⟩
    have := (D.fn p).property
    simp only [NFrac.add_fn, Qnn.add_val]
    grind⟩

@[simp] theorem ShrFrac.addN_val (r : ShrFrac) (D : NFrac) : (r.addN D).val = r.val + D := rfl

/-! ### Pure facts on `SharedReborrowVal` loans and node replacement -/

/-- Every nested loan of `v` survives on the keep or on the fresh side. -/
theorem srv_loans_cover {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    ∀ ℓ, v.containsLoanShr ℓ = Bool.true →
      v_k.containsLoanShr ℓ = Bool.true ∨ v_f.containsLoanShr ℓ = Bool.true := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => intro ℓ hc; exact .inl hc
  | @sym w _ _ hplain _ _ _ => intro ℓ hc; exact .inl hc
  | left _ _ ih | right _ _ ih => intro ℓ hc; exact ih ℓ (by simpa [Val.containsLoanShr] using hc)
  | pair _ _ _ iha ihb =>
    intro ℓ hc
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    rcases hc with hc | hc
    · rcases iha ℓ hc with h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
    · rcases ihb ℓ hc with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)
  | loanShr_keep _ ih | loanShr_split_keep _ ih =>
    intro ℓ hc
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    rcases hc with hc | hc
    · exact .inl (.inl hc)
    · rcases ih ℓ hc with h | h
      · exact .inl (.inr h)
      · first | exact .inr h | exact .inr (.inr h)
  | loanShr_fresh _ ih | loanShr_split_fresh _ ih =>
    intro ℓ hc
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
    rcases hc with hc | hc
    · exact .inr (.inl hc)
    · rcases ih ℓ hc with h | h
      · first | exact .inl h | exact .inl (.inr h)
      · exact .inr (.inr h)

/-- The keep and the fresh side of a `SharedReborrowVal` share no loan. -/
theorem srv_loans_disjoint {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hnd : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr) :
    ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → v_f.containsLoanShr ℓ = Bool.false := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => intro ℓ hc; simp [Val.containsLoanShr] at hc
  | @sym w _ _ hplain _ _ _ =>
    intro ℓ hc
    have := Val.allLoansShr_eq_nil_of_isPlainVal hplain
    rw [← Val.mem_allLoansShr_iff, this] at hc; cases hc
  | left _ _ ih | right _ _ ih =>
    intro ℓ hc; exact ih (by simpa [Val.allLoansShr] using hnd) hnd_sp
      (fun p hp => by simpa [Val.allLoansShr] using hdisj_sp p hp) ℓ (by simpa [Val.containsLoanShr] using hc)
  | @pair a a_k a_f b b_k b_f sa sb ha hb _ iha ihb =>
    intro ℓ hc
    simp only [Val.allLoansShr, List.nodup_append] at hnd
    simp only [List.map_append, List.nodup_append] at hnd_sp
    have hds_a : ∀ p ∈ sa, p.2 ∉ a.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_append_left _ hp) (by simp [Val.allLoansShr, hm])
    have hds_b : ∀ p ∈ sb, p.2 ∉ b.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_append_right _ hp) (by simp [Val.allLoansShr, hm])
    obtain ⟨-, hka, hfa, -⟩ := srv_loansShr_characterization ha
    obtain ⟨-, hkb, hfb, -⟩ := srv_loansShr_characterization hb
    -- loans of `a`-side and `b`-side images are disjoint
    have hsep : ∀ x y, (x ∈ a.allLoansShr ∨ x ∈ sa.map Prod.snd) →
        (y ∈ b.allLoansShr ∨ y ∈ sb.map Prod.snd) → x ≠ y := by
      rintro x y (hx | hx) (hy | hy) rfl
      · exact hnd.2.2 x hx x hy rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact hdisj_sp p (List.mem_append_right _ hp) (by simp [Val.allLoansShr, hx])
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hdisj_sp p (List.mem_append_left _ hp) (by simp [Val.allLoansShr, hy])
      · exact hnd_sp.2.2 _ hx _ hy rfl
    simp only [Val.containsLoanShr, Bool.or_eq_true, Bool.or_eq_false_iff] at hc ⊢
    rcases hc with hc | hc
    · refine ⟨iha hnd.1 hnd_sp.1 hds_a ℓ hc, ?_⟩
      cases hbf : b_f.containsLoanShr ℓ with
      | false => rfl
      | true => exact absurd rfl (hsep ℓ ℓ (hka ℓ hc) (hfb ℓ hbf))
    · refine ⟨?_, ihb hnd.2.1 hnd_sp.2.1 hds_b ℓ hc⟩
      cases haf : a_f.containsLoanShr ℓ with
      | false => rfl
      | true => exact absurd rfl (hsep ℓ ℓ (hfa ℓ haf) (hkb ℓ hc))
  | @loanShr_keep ℓ' w w_k w_f sp hin ih =>
    intro ℓ hc
    simp only [Val.allLoansShr, List.nodup_cons] at hnd
    obtain ⟨-, -, hfw, -⟩ := srv_loansShr_characterization hin
    have hds : ∀ p ∈ sp, p.2 ∉ w.allLoansShr := fun p hp hm =>
      hdisj_sp p hp (by simp [Val.allLoansShr, hm])
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc
    · cases hf : w_f.containsLoanShr ℓ with
      | false => rfl
      | true =>
        rcases hfw ℓ hf with hm | hm
        · exact absurd hm hnd.1
        · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
          exact absurd (by simp [Val.allLoansShr, hpe]) (hdisj_sp p hp)
    · exact ih hnd.2 hnd_sp hds ℓ hc
  | @loanShr_fresh ℓ' w w_k w_f sp hin ih =>
    intro ℓ hc
    simp only [Val.allLoansShr, List.nodup_cons] at hnd
    obtain ⟨-, hkw, -, -⟩ := srv_loansShr_characterization hin
    have hds : ∀ p ∈ sp, p.2 ∉ w.allLoansShr := fun p hp hm =>
      hdisj_sp p hp (by simp [Val.allLoansShr, hm])
    have hne : ℓ ≠ ℓ' := by
      rintro rfl
      rcases hkw ℓ hc with hm | hm
      · exact hnd.1 hm
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        exact hdisj_sp p hp (by simp [Val.allLoansShr, hpe])
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hne, ih hnd.2 hnd_sp hds ℓ hc⟩
  | @loanShr_split_keep ℓ_a ℓ_r w w_k w_f sp hin ih =>
    intro ℓ hc
    simp only [Val.allLoansShr, List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons] at hnd_sp
    obtain ⟨-, hkw, hfw, -⟩ := srv_loansShr_characterization hin
    have hr : ℓ_r ∉ ℓ_a :: w.allLoansShr := by
      have := hdisj_sp (ℓ_a, ℓ_r) List.mem_cons_self; simpa [Val.allLoansShr] using this
    have hds : ∀ p ∈ sp, p.2 ∉ w.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hm])
    have hds' : ∀ p ∈ sp, p.2 ≠ ℓ_a := fun p hp he =>
      hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, he])
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    rcases hc with rfl | hc
    · refine ⟨fun he => hr (he ▸ List.mem_cons_self), ?_⟩
      cases hf : w_f.containsLoanShr ℓ with
      | false => rfl
      | true =>
        rcases hfw ℓ hf with hm | hm
        · exact absurd hm hnd.1
        · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; exact absurd hpe (hds' p hp)
    · refine ⟨fun he => ?_, ih hnd.2 hnd_sp.2 hds ℓ hc⟩
      subst he
      rcases hkw ℓ hc with hm | hm
      · exact hr (List.mem_cons_of_mem _ hm)
      · exact hnd_sp.1 hm
  | @loanShr_split_fresh ℓ_a ℓ_r w w_k w_f sp hin ih =>
    intro ℓ hc
    simp only [Val.allLoansShr, List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons] at hnd_sp
    obtain ⟨-, hkw, hfw, -⟩ := srv_loansShr_characterization hin
    have hr : ℓ_r ∉ ℓ_a :: w.allLoansShr := by
      have := hdisj_sp (ℓ_a, ℓ_r) List.mem_cons_self; simpa [Val.allLoansShr] using this
    have hds : ∀ p ∈ sp, p.2 ∉ w.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hm])
    have hds' : ∀ p ∈ sp, p.2 ≠ ℓ_a := fun p hp he =>
      hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, he])
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    simp only [Val.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    rcases hc with rfl | hc
    · refine ⟨fun he => hr (he ▸ List.mem_cons_self), ?_⟩
      cases hf : w_f.containsLoanShr ℓ with
      | false => rfl
      | true =>
        rcases hfw ℓ hf with hm | hm
        · exact absurd (List.mem_cons_of_mem _ hm) hr
        · exact absurd hm hnd_sp.1
    · refine ⟨fun he => ?_, ih hnd.2 hnd_sp.2 hds ℓ hc⟩
      subst he
      rcases hkw ℓ hc with hm | hm
      · exact hnd.1 hm
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; exact hds' p hp hpe

/-- Both images of a `SharedReborrowVal` have duplicate-free nested loans. -/
theorem srv_images_nodup {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) (hnd : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr) :
    v_k.allLoansShr.Nodup ∧ v_f.allLoansShr.Nodup := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨by simp [Val.allLoansShr], by simp [Val.allLoansShr]⟩
  | @sym w _ _ hplain _ _ _ =>
    exact ⟨by rw [Val.allLoansShr_eq_nil_of_isPlainVal hplain]; simp, by simp [Val.allLoansShr]⟩
  | left _ _ ih | right _ _ ih =>
    simpa [Val.allLoansShr] using ih (by simpa [Val.allLoansShr] using hnd) hnd_sp
      (fun p hp => by simpa [Val.allLoansShr] using hdisj_sp p hp)
  | @pair a a_k a_f b b_k b_f sa sb ha hb _ iha ihb =>
    simp only [Val.allLoansShr, List.nodup_append] at hnd
    simp only [List.map_append, List.nodup_append] at hnd_sp
    have hds_a : ∀ p ∈ sa, p.2 ∉ a.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_append_left _ hp) (by simp [Val.allLoansShr, hm])
    have hds_b : ∀ p ∈ sb, p.2 ∉ b.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_append_right _ hp) (by simp [Val.allLoansShr, hm])
    obtain ⟨-, hka, hfa, -⟩ := srv_loansShr_characterization ha
    obtain ⟨-, hkb, hfb, -⟩ := srv_loansShr_characterization hb
    have hsep : ∀ x y, (x ∈ a.allLoansShr ∨ x ∈ sa.map Prod.snd) →
        (y ∈ b.allLoansShr ∨ y ∈ sb.map Prod.snd) → x ≠ y := by
      rintro x y (hx | hx) (hy | hy) rfl
      · exact hnd.2.2 x hx x hy rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact hdisj_sp p (List.mem_append_right _ hp) (by simp [Val.allLoansShr, hx])
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hdisj_sp p (List.mem_append_left _ hp) (by simp [Val.allLoansShr, hy])
      · exact hnd_sp.2.2 _ hx _ hy rfl
    obtain ⟨ka, fa⟩ := iha hnd.1 hnd_sp.1 hds_a
    obtain ⟨kb, fb⟩ := ihb hnd.2.1 hnd_sp.2.1 hds_b
    simp only [Val.allLoansShr, List.nodup_append]
    refine ⟨⟨ka, kb, fun x hx y hy => hsep x y (hka x (Val.mem_allLoansShr_iff.mp hx))
      (hkb y (Val.mem_allLoansShr_iff.mp hy))⟩, ⟨fa, fb, fun x hx y hy => hsep x y
      (hfa x (Val.mem_allLoansShr_iff.mp hx)) (hfb y (Val.mem_allLoansShr_iff.mp hy))⟩⟩
  | @loanShr_keep ℓ' w w_k w_f sp hin ih | @loanShr_fresh ℓ' w w_k w_f sp hin ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd ⊢
    obtain ⟨-, hkw, hfw, -⟩ := srv_loansShr_characterization hin
    have hds : ∀ p ∈ sp, p.2 ∉ w.allLoansShr := fun p hp hm =>
      hdisj_sp p hp (by simp [Val.allLoansShr, hm])
    have hnot : ∀ x, (x ∈ w.allLoansShr ∨ x ∈ sp.map Prod.snd) → x ≠ ℓ' := by
      rintro x (hx | hx) rfl
      · exact hnd.1 hx
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hx
        exact hdisj_sp p hp (by simp [Val.allLoansShr, hpe])
    obtain ⟨hk, hf⟩ := ih hnd.2 hnd_sp hds
    first
      | exact ⟨⟨fun hm => hnot ℓ' (hkw ℓ' (Val.mem_allLoansShr_iff.mp hm)) rfl, hk⟩, hf⟩
      | exact ⟨hk, ⟨fun hm => hnot ℓ' (hfw ℓ' (Val.mem_allLoansShr_iff.mp hm)) rfl, hf⟩⟩
  | @loanShr_split_keep ℓ_a ℓ_r w w_k w_f sp hin ih | @loanShr_split_fresh ℓ_a ℓ_r w w_k w_f sp hin ih =>
    simp only [Val.allLoansShr, List.nodup_cons] at hnd ⊢
    simp only [List.map_cons, List.nodup_cons] at hnd_sp
    obtain ⟨-, hkw, hfw, -⟩ := srv_loansShr_characterization hin
    have hr : ℓ_r ∉ ℓ_a :: w.allLoansShr := by
      have := hdisj_sp (ℓ_a, ℓ_r) List.mem_cons_self; simpa [Val.allLoansShr] using this
    have hds : ∀ p ∈ sp, p.2 ∉ w.allLoansShr := fun p hp hm =>
      hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hm])
    have hnot_a : ∀ x, (x ∈ w.allLoansShr ∨ x ∈ sp.map Prod.snd) → x ≠ ℓ_a := by
      rintro x (hx | hx) rfl
      · exact hnd.1 hx
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hx
        exact hdisj_sp p (List.mem_cons_of_mem _ hp) (by simp [Val.allLoansShr, hpe])
    have hnot_r : ∀ x, (x ∈ w.allLoansShr ∨ x ∈ sp.map Prod.snd) → x ≠ ℓ_r := by
      rintro x (hx | hx) rfl
      · exact hr (List.mem_cons_of_mem _ hx)
      · exact hnd_sp.1 hx
    obtain ⟨hk, hf⟩ := ih hnd.2 hnd_sp.2 hds
    first
      | exact ⟨⟨fun hm => hnot_a ℓ_a (hkw ℓ_a (Val.mem_allLoansShr_iff.mp hm)) rfl, hk⟩,
          ⟨fun hm => hnot_r ℓ_r (hfw ℓ_r (Val.mem_allLoansShr_iff.mp hm)) rfl, hf⟩⟩
      | exact ⟨⟨fun hm => hnot_r ℓ_r (hkw ℓ_r (Val.mem_allLoansShr_iff.mp hm)) rfl, hk⟩,
          ⟨fun hm => hnot_a ℓ_a (hfw ℓ_a (Val.mem_allLoansShr_iff.mp hm)) rfl, hf⟩⟩

/-- A nested shared loan of a value found at a hole is a shared loan of the state. -/
theorem rblg_cls_of_lookup {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hcon : v.containsLoanShr ℓ = Bool.true) :
    Ω.containsLoanShr ℓ := by
  induction h generalizing v with
  | id i => exact Or.inl ⟨i, v, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind,
        List.any_eq_true.mpr ⟨v, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ' u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ' u₀ hp; cases hlook; exact ih hp (by simp [Val.containsLoanShr, hcon])

/-- A value found at a hole has at most one occurrence of a uniquely-owned shared loan. -/
theorem rblg_cnt_le_one {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) (hlook : Ω.lookup h = some u)
    (huniq : h.UniqueAbsIn Ω) : u.countLoanShr ℓ ≤ 1 := by
  obtain ⟨Ω', hupd, _⟩ := State.update_lookup_self hlook u
  obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hf hin
    have := hamo.1 id v₀ hv₀; omega
  | true =>
    obtain ⟨_, hle, _⟩ := ht hin
    have := hamo.2.2.1; omega

/-- A shared loan outside the replaced sub-value survives a hole update. -/
theorem val_containsLoanShr_update_keep {v v' w w' : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some w) (hvu : v.update vh w' = some v')
    (hc : v.containsLoanShr ℓ = Bool.true) (hw : w.containsLoanShr ℓ = Bool.false) :
    v'.containsLoanShr ℓ = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; rw [hc] at hw; cases hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; rw [hc] at hw; cases hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩
      all_goals exact (by simpa [Val.containsLoanShr] using
        (ih hvl hup (by simpa [Val.containsLoanShr] using hc)))
  | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; rw [hc] at hw; cases hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩
      all_goals simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc ⊢
      all_goals rcases hc with hc | hc
      all_goals first | exact .inl hc | exact .inr (ih hvl hup hc)
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; rw [hc] at hw; cases hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · exact .inl (ih₀ hvl hup hc)
        · exact .inr hc
      · rcases hvu with ⟨z₁', hup, rfl⟩
        simp only [Val.containsLoanShr, Bool.or_eq_true] at hc ⊢
        rcases hc with hc | hc
        · exact .inl hc
        · exact .inr (ih₁ hvl hup hc)


section NewAbs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- The fresh abstraction `{borrow^s ℓ₁ τ, loan^s ℓ₀ v_k}` of a general shared-loan reborrow: its backward
    function is the unit closure; it requires the `ℓ₀`-token `r` and the tokens `Gk` of the nested loans of
    `v_k`, and returns one `ℓ₁`-token `r + embedLoans Gk v_k` (`ℓ₁` interpreted like `ℓ₀`) together with
    the captured bag `fA` for the borrows inside `v_k`. -/
theorem rblg_newAbs_entry {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {fA Gk : FracMap} {lsA : List Loan} {ℓ₀ ℓ₁ : Loan} {r : ShrFrac} {v_k : Val}
    {u_s : LLBC.Val} {hv_s : DataVal} {absId : AbsId} {regions : List RegionVar} {τ : Ty}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hback : ρ.getBack absId = some (fun _ => LeanDev.ITree.ITree.ret []))
    (hlsA : lsA.Nodup) (hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ lsA)
    (hnb : valNoBorrowMutNode v_k = Bool.true) (hm : ValMatchesLLBCShr L S ρ.vars v_k u_s hv_s S_sym)
    (hnd : v_k.allLoansShr.Nodup) (hℓ₀ : ℓ₀ ∉ v_k.allLoansShr)
    (hGk : ∀ ℓ, (Gk ℓ).isSome = Bool.true → ℓ ∈ v_k.allLoansShr)
    (hcbr : ∀ ℓ, (FracMap.add (FracMap.single ℓ₁ (r.addN (embedLoans Gk v_k))) fA ℓ).isSome =
      RegionAbs.containsTopBorrowShrRes ℓ { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] })
    (hmut : regionAbsLoanMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] } = [])
    (hbor : regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] } = []) :
    TriplesAddrAgree (GF := GF) L S (valShrTriples (.loanShr ℓ₀ v_k)) ∗ shrTokBag γt L S fA lsA ⊢
      OwnAbsEntry γt E L S S_sym ρ (FracMap.add (FracMap.single ℓ₀ r) Gk)
        (FracMap.add (FracMap.single ℓ₁ (r.addN (embedLoans Gk v_k))) fA)
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] } := by
  have hnl : RegionAbs.numLoansMut { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] } = 0 := by
    rw [← regionAbsLoanMutTys_length, hmut]; rfl
  have hnb' : RegionAbs.numBorrowsMut { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] } = 0 := by
    rw [← regionAbsBorrowMutTys_length, hbor]; rfl
  iintro ⟨#Hag, HA⟩
  dsimp only [OwnAbsEntry]
  isplitl []
  · iapply (TriplesAddrAgree.mono (R := valShrTriples (.loanShr ℓ₀ v_k)) fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hT.elim
      · exact hT) $$ Hag
  iexists (fun _ => LeanDev.ITree.ITree.ret []), [], iprop(emp), iprop(emp)
  isplitl []
  · ipureintro; refine ⟨hback, fun ℓ h => ?_⟩
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
    simp only [RegionAbs.containsLoanShr, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      Val.containsLoanShr]
    rcases h with h | h
    · have : ℓ = ℓ₀ := by
        by_cases he : ℓ = ℓ₀
        · exact he
        · simp [FracMap.single, he] at h
      subst this; right; simp
    · right; simp only [beq_iff_eq]; right; exact Val.mem_allLoansShr_iff.mp (hGk ℓ h)
  isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
  isplitl []; · ipureintro; trivial
  isplitl []; · ipureintro; trivial
  iapply (InterpAbs.of_det_noProjs rfl hcbr (Or.inl hnl))
  iintro %loanHVs %hlen
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hnl])
  subst hnil
  iexists []
  isplitl []
  · ipureintro; exact ⟨by rw [hnb']; rfl, fun Φ_fail Ψ => by
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]⟩
  iintro %ls_in ⟨%hls_in, %hcov_in⟩ _ Hbag _
  icases (shrTokBag_add γt L S (FracMap.single ℓ₀ r) Gk ls_in).mp $$ Hbag with ⟨H0, HG⟩
  have hmem : ℓ₀ ∈ ls_in := hcov_in ℓ₀ (by
    rw [FracMap.add_apply, mrg_optQpAdd_isSome]; simp [FracMap.single])
  ihave Htok := (shrTokBag_single (GF := GF) hmem hls_in).mp $$ H0
  ihave Htok0 : (∃ (a_pl : PL.Addr) (u_pl : LLBC.Val) (hv' : DataVal), ⌜S ℓ₀ = some (u_pl, hv')⌝ ∗
      shrLoanTokFrac γt (L ℓ₀) r u_pl ∗ (L ℓ₀ ↦addr a_pl)) $$ [Htok]
  · dsimp only [optShrTok]; iexact Htok
  icases Htok0 with ⟨%a_pl, %u_pl, %hv', %hS', Hshr, #Haddr⟩
  rw [hS₀] at hS'; simp only [Option.some.injEq, Prod.mk.injEq] at hS'
  obtain ⟨rfl, rfl⟩ := hS'
  icases (shrLoanTokFrac_addr_equiv (GF := GF) (γt := γt) (a := a_pl)).mp $$ [Hshr] with ⟨_, Hc0⟩
  · iframe Haddr Hshr
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L) (S := S)
      (R := valShrTriples (.loanShr ℓ₀ v_k)) hS₀) $$ [Hag Haddr]
  · iframe Hag Haddr
  ihave #HN := (NodesAddrAgree.transfer (GF := GF) (L := L) (L' := L) (a := a_pl) (u := u_s)
      (N := fun ℓ p => valShrTriples (.loanShr ℓ₀ v_k) ℓ₀ p ℓ) (N' := valShrNodes v_k)
      fun ℓ' p h => ⟨ℓ', .inl ⟨rfl, h⟩, rfl⟩) $$ HN0
  have hcovG : ∀ ℓ, (Gk ℓ).isSome = Bool.true → ℓ ∈ ls_in := fun ℓ h =>
    hcov_in ℓ (by rw [FracMap.add_apply, mrg_optQpAdd_isSome, h, Bool.or_true])
  ihave HG' := (shrTokBag_relist (GF := GF) (L := L) (S := S) hls_in hnd hcovG hGk).mp $$ HG
  ihave HL := (shrTokBag_eq_bigSepL (GF := GF) (γt := γt) (L := L) (S := S) Gk v_k.allLoansShr).mp $$ HG'
  icases (shrValCellsN_embedLoans_equiv (GF := GF) (γt := γt) Gk v_k hnb hm) $$ HN with ⟨_, Hmpr⟩
  ihave Hc1 := Hmpr $$ HL
  ihave Hc := (shrValCellsN_add (GF := GF) γt r.val (embedLoans Gk v_k) a_pl u_s).mpr $$ [Hc0 Hc1]
  · iframe Hc0 Hc1
  have hS₁ : S ℓ₁ = some (u_s, hv_s) := hSℓ.trans hS₀
  ihave #Haddr₁ : L ℓ₁ ↦addr a_pl $$ []
  · rw [hLℓ]; iexact Haddr
  icases optShrTok_cells_equiv (GF := GF) γt L S ℓ₁ a_pl u_s hv_s (some (r.addN (embedLoans Gk v_k)))
    $$ Haddr₁ %hS₁ with ⟨_, Hmk⟩
  ihave Hc' : shrValCellsN (GF := GF) γt (optToNFrac (some (r.addN (embedLoans Gk v_k)))) a_pl u_s $$ [Hc]
  · rw [optToNFrac_some, ShrFrac.addN_val]; iexact Hc
  ihave Htok₁ := Hmk $$ Hc'
  icases (rb_bag_deposit (γt := γt) ℓ₁ (r.addN (embedLoans Gk v_k)) hlsA hcovA) $$ [Htok₁ HA] with
    ⟨%ls', ⟨%h1, %h2⟩, Hout⟩
  · iframe Htok₁ HA
  imodintro; iexists ls'
  isplitl []; · ipureintro; exact ⟨h1, h2⟩
  isplitl []
  · rw [hbor]; dsimp only [absMutBorrowOutputs]; ipureintro; trivial
  · iexact Hout

/-- Combine two bags into one bag over the merged list. -/
theorem rblg_bag_combine {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {f M : FracMap} {ls ks : List Loan}
    (hls : ls.Nodup) (hks : ks.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls)
    (hM : ∀ ℓ, (M ℓ).isSome = Bool.true → ℓ ∈ ks) :
    shrTokBag (GF := GF) γt L S f ls ∗ shrTokBag γt L S M ks ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (FracMap.add f M ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗
        shrTokBag γt L S (FracMap.add f M) ls' := by
  let ls' := ks ++ ls.filter (fun ℓ => !(ks.contains ℓ))
  have hnd' : ls'.Nodup := by
    refine List.nodup_append.mpr ⟨hks, hls.filter _, fun a ha b hb heq => ?_⟩
    subst heq
    have := (List.mem_filter.mp hb).2
    simp [ha] at this
  have hin : ∀ ℓ, ℓ ∈ ls → ℓ ∈ ls' := fun ℓ h => by
    by_cases hk : ℓ ∈ ks
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simp [hk]⟩)
  iintro ⟨Hf, HM⟩
  iexists ls'
  isplitl []
  · ipureintro; refine ⟨hnd', fun ℓ h => ?_⟩
    rw [FracMap.add_apply, mrg_optQpAdd_isSome, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hin ℓ (hcov ℓ h)
    · exact List.mem_append_left _ (hM ℓ h)
  iapply (shrTokBag_add γt L S f M ls').mpr
  isplitl [Hf]
  · iapply (shrTokBag_relist (L := L) (S := S) hls hnd' hcov fun ℓ h => hin ℓ (hcov ℓ h)).mp $$ Hf
  · iapply (shrTokBag_relist (L := L) (S := S) hks hnd' hM fun ℓ h => List.mem_append_left _ (hM ℓ h)).mp $$ HM

/-- Requirement conversion for an abstraction whose node `loan^s ℓ₀ v` became `loan^s ℓ₁ v_f`
    (`ℓ₁` interpreted like `ℓ₀`) while the nested loans of `v_k` moved out: the new `ℓ₁`-token
    `g ℓ₀ + embedLoans M v_k` yields the old `ℓ₀`-token and the tokens `M` of the moved loans. -/
theorem rblg_abs_conv {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {a₀ : PL.Addr} {u_s : LLBC.Val}
    {hv_s : DataVal} (hS₀ : S ℓ₀ = some (u_s, hv_s)) {v_k : Val}
    (hnb : valNoBorrowMutNode v_k = Bool.true) (hm : ValMatchesLLBCShr L S ρ v_k u_s hv_s S_sym)
    (hnd : v_k.allLoansShr.Nodup) (hℓ₀k : ℓ₀ ∉ v_k.allLoansShr) (hℓ₁k : ℓ₁ ∉ v_k.allLoansShr)
    {g g' M : FracMap}
    (hM : ∀ ℓ, M ℓ = if ℓ ∈ v_k.allLoansShr then g ℓ else none)
    (hg'₁ : g' ℓ₁ = optQpAdd (g ℓ₀) (nfracToOpt (embedLoans M v_k)))
    (hg'₀ : g' ℓ₀ = none) (hg₁ : g ℓ₁ = none) (hg'k : ∀ ℓ ∈ v_k.allLoansShr, g' ℓ = none)
    (hg'o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → ℓ ∉ v_k.allLoansShr → g' ℓ = g ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ NodesAddrAgree L a₀ u_s (valShrNodes v_k) ⊢@{IProp GF}
      ∀ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g' ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ -∗
        shrTokBag γt L S g' ls' ={E}=∗
          ∃ ls, ⌜ls.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls⌝ ∗ shrTokBag γt L S g ls := by
  iintro ⟨#Haddr, #HN⟩ %ls' ⟨%hls', %hcov'⟩ Hbag
  icases (shrTokBag_extract_opt γt L S ℓ₁ hls' hcov') $$ Hbag with ⟨Htok₁, Hrest⟩
  have hS₁ : S ℓ₁ = some (u_s, hv_s) := hSℓ.trans hS₀
  ihave #Haddr₁ : L ℓ₁ ↦addr a₀ $$ []
  · rw [hLℓ]; iexact Haddr
  icases optShrTok_cells_equiv (GF := GF) γt L S ℓ₁ a₀ u_s hv_s (g' ℓ₁) $$ Haddr₁ %hS₁ with ⟨Hc₁, _⟩
  ihave Hc := Hc₁ $$ Htok₁
  rw [hg'₁, optToNFrac_add, optToNFrac_nfracToOpt]
  icases (shrValCellsN_add (GF := GF) γt (optToNFrac (g ℓ₀)) (embedLoans M v_k) a₀ u_s).mp $$ Hc with ⟨Hc0, HcM⟩
  icases optShrTok_cells_equiv (GF := GF) γt L S ℓ₀ a₀ u_s hv_s (g ℓ₀) $$ Haddr %hS₀ with ⟨_, Hmk₀⟩
  ihave Htok₀ := Hmk₀ $$ Hc0
  icases (shrValCellsN_embedLoans_equiv (GF := GF) (γt := γt) M v_k hnb hm) $$ HN with ⟨Hmp, _⟩
  ihave HL := Hmp $$ HcM
  ihave HMbag := (shrTokBag_eq_bigSepL (GF := GF) (γt := γt) (L := L) (S := S) M v_k.allLoansShr).mpr $$ HL
  let g₁ : FracMap := fun ℓ' => if ℓ' == ℓ₁ then none else g' ℓ'
  let g₂ : FracMap := fun ℓ' => if ℓ' == ℓ₀ then g ℓ₀ else g₁ ℓ'
  have hg₂no : (fun ℓ' => if ℓ' == ℓ₀ then none else g₂ ℓ') = g₁ := funext fun ℓ' => by
    by_cases h0 : ℓ' = ℓ₀
    · subst h0; simp [g₂, g₁, hg'₀]
    · simp [g₂, h0]
  have hcov₁ : ∀ ℓ', ℓ' ≠ ℓ₀ → (g₂ ℓ').isSome = Bool.true → ℓ' ∈ ls' := fun ℓ' h0 hs => by
    simp only [g₂, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, g₁] at hs
    split at hs
    · simp at hs
    · exact hcov' ℓ' hs
  ihave Hrest' : shrTokBag (GF := GF) γt L S (fun ℓ' => if ℓ' == ℓ₀ then none else g₂ ℓ') ls' $$ [Hrest]
  · rw [hg₂no]; iexact Hrest
  icases (shrTokBag_deposit_opt γt L S (f := g₂) ℓ₀ hls' hcov₁) $$ [Htok₀ Hrest'] with ⟨⟨%hnd₂, %hcov₂⟩, Hbag₂⟩
  · simp only [g₂, beq_self_eq_true, ↓reduceIte]; iframe Htok₀ Hrest'
  icases (rblg_bag_combine (L := L) (S := S) (f := g₂) (M := M) hnd₂ hnd hcov₂ (fun ℓ h => by
      rw [hM ℓ] at h; split at h
      · assumption
      · simp at h)) $$ [Hbag₂ HMbag] with ⟨%ls, ⟨%hls, %hcov⟩, Hfin⟩
  · iframe Hbag₂ HMbag
  have hgeq : FracMap.add g₂ M = g := funext fun ℓ' => by
    rw [FracMap.add_apply, hM ℓ']
    by_cases h0 : ℓ' = ℓ₀
    · subst h0; simp [g₂, hℓ₀k]
    · by_cases h1 : ℓ' = ℓ₁
      · subst h1; simp [g₂, g₁, h0, hℓ₁k, hg₁]
      · by_cases hk : ℓ' ∈ v_k.allLoansShr
        · simp [g₂, g₁, h0, h1, hk, hg'k ℓ' hk]
        · simp [g₂, g₁, h0, h1, hk, hg'o ℓ' h0 h1 hk]
  rw [hgeq] at hcov
  imodintro; iexists ls
  isplitl []; · ipureintro; exact ⟨hls, hcov⟩
  rw [← hgeq]; iexact Hfin

/-- Fresh split copies are interpreted like their sources. -/
theorem rblg_L_origSplit {α : Type _} {L : Loan → α} {splits : List (Loan × Loan)}
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (ℓ : Loan) : L (origSplit splits ℓ) = L ℓ := by
  induction splits with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, r⟩
    simp only [origSplit]
    split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; exact (hLs (a, ℓ) List.mem_cons_self).symm
    · exact ih (fun q hq => hLs q (List.mem_cons_of_mem _ hq))

/-- Count facts at the shared-loan node `loan^s ℓ₀ v` of a value with unique shared loans. -/
theorem rblg_node_counts {v_r v : Val} {vh : ValHole} {ℓ₀ : Loan}
    (hlook : v_r.lookup vh = some (.loanShr ℓ₀ v)) (hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1) :
    ℓ₀ ∉ v.allLoansShr ∧
    ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → ¬ ((Val.loanShr ℓ₀ v).countLoanShr ℓ < v_r.countLoanShr ℓ) := by
  have hle : ∀ ℓ, (Val.loanShr ℓ₀ v).countLoanShr ℓ ≤ v_r.countLoanShr ℓ := fun ℓ =>
    val_lookup_countLoanShr_le hlook
  refine ⟨fun hm => ?_, fun ℓ hℓ hlt => ?_⟩
  · have h1 := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    have h2 := hle ℓ₀; have h3 := hcnt ℓ₀
    simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at h2
    omega
  · have h1 : 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := by
      rcases hℓ with rfl | hm
      · simp [Val.countLoanShr]
      · have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
        simp only [Val.countLoanShr]; split <;> omega
    have := hcnt ℓ; omega

/-- Environment-entry node replacement `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` (stage 1): the payload is transformed
    along `SharedReborrowVal` (`OwnShrPayload.srvFresh`), the moved wrappers are removed from the LLBC
    value (`LLBC.Iris.ghost_update_inside_loanShr`), and `ℓ₁` issues `q_out₀ + embedLoans (movedOnly ..) v_k`. -/
theorem rblg_entry_node {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v_r v_r' v v_k v_f : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan}
    {Ω_s : State} {splits : List (Loan × Loan)} {u_s : LLBC.Val} {hv_s : DataVal}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hbound : SrvBound ρ v_f hv_s) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hlook : v_r.lookup vh = some (.loanShr ℓ₀ v)) (hupd : v_r.update vh (.loanShr ℓ₁ v_f) = some v_r')
    (hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1) (G : FracMap) (hG : ∀ ℓ ∈ v.allLoansShr, LE id ℓ = G ℓ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id v_r -∗
      LLBC.Iris.LUpd γt E iprop(
        ∃ (q : PosFrac) (c fl' : FracMap) (a₀ : PL.Addr),
          ⌜LE id ℓ₀ = some q.toShrFrac ∧
           (∀ ℓ, fl' ℓ = if v_f.containsLoanShr ℓ = Bool.true then G (splitRen splits ℓ) else none) ∧
           (∀ ℓ, (c ℓ).isSome = Bool.true → (Val.loanShr ℓ₀ v).countLoanShr ℓ < v_r.countLoanShr ℓ) ∧
           (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ∉ v.allLoansShr → LE id ℓ = c ℓ)⌝ ∗
          (L ℓ₀ ↦addr a₀) ∗ TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
          OwnIdEntry γt L S S_sym ρ uMap bMap FE
            (fun id' => if id' == id then FracMap.add (FracMap.add (FracMap.single ℓ₁
              (q.addNFrac (embedLoans (movedOnly v_f splits G) v_k)).toShrFrac) fl') c else LE id') id v_r') := by
  obtain ⟨hℓ₀v, hcnt'⟩ := rblg_node_counts hlook hcnt
  iintro Hid
  icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  have hbot : v_r'.isBot = v_r.isBot := val_isBot_eq_of_update hlook hupd rfl
  have hno' : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r' = Bool.true := fun hn => by
    have := valHasNoBorrowMutAndLoans_of_lookup (hno hn) hlook
    simp [valHasNoBorrowMutAndLoans] at this
  cases hshr : vh.insideSharedValue
  · icases (OwnValLoanFrac.lookup_update_acc hlook hshr) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, %hctx⟩, Hu, Hclose⟩
    dsimp only [OwnValLoanFrac]
    icases Hu with ⟨%q_keep, %q_out, %a, %v_in, %fl_in, %h, #Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    have hu_eq : hu = hv_s := by
      have := hSu.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hu
    icases (persistent_entails_right (OwnShrPayload.addrAgree (GF := GF) v)) $$ Hpay with
      ⟨⟨#HN, #HT⟩, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.isLLBC (GF := GF))) $$ Hpay with ⟨%hllbc, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.fl_dom (GF := GF) v)) $$ Hpay with ⟨%hdom, Hpay⟩
    have hctx_none : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → fl_ctx ℓ = none := fun ℓ hℓ => by
      cases hc : fl_ctx ℓ with
      | none => rfl
      | some _ => exact absurd (hctx ℓ (by simp [hc])) (hcnt' ℓ hℓ)
    have hfl_none : ∀ ℓ, ℓ ∉ v.allLoansShr → fl_in ℓ = none := fun ℓ hℓ => by
      cases hc : fl_in ℓ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hc]))) hℓ
    have hLE : ∀ ℓ, LE id ℓ = optQpAdd (optQpAdd (FracMap.single ℓ₀ q_out.toShrFrac ℓ) (fl_in ℓ)) (fl_ctx ℓ) :=
      fun ℓ => by rw [hfl, hflu]; rfl
    have hG' : ∀ ℓ ∈ v.allLoansShr, fl_in ℓ = G ℓ := fun ℓ hm => by
      have hne0 : ℓ ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hm)
      rw [← hG ℓ hm, hLE ℓ, hctx_none ℓ (.inr hm)]
      simp [FracMap.single, hne0]
    icases (OwnShrPayload.srvFresh (GF := GF) hpart hnd_v hnd_sp hdisj_sp hLs hSs G hbound hG') $$ Hpay with
      ⟨%q', %fl', %u', ⟨%hqD, %hfl', %hstrip, %hsz, %hllbc'⟩, Hpay'⟩
    let D : NFrac := embedLoans (movedOnly v_f splits G) v_k
    have hq1 : (1 : PosFrac) = q' + q_out.addNFrac D := by
      apply Subtype.ext
      rw [hq]
      show q_keep.val + q_out.val = q'.val + (q_out.val + D)
      rw [hqD, NFrac.add_assoc, NFrac.add_comm D q_out.val]
    have hllbc_in : v_in.isLLBC = Bool.true := hllbc
    ihave Hw : OwnValLoanFrac (GF := GF) γt L S ρ fb_u
        (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl')
        (.loanShr ℓ₁ v_f) (.loanShr (L ℓ₁) u') hv_s S_sym $$ [Haddr Hpay']
    · dsimp only [OwnValLoanFrac]
      iexists q', q_out.addNFrac D, a, u', fl'
      isplitl []
      · ipureintro; exact ⟨hq1, rfl, by rw [hSℓ, hstrip]; exact hSu, rfl⟩
      isplitl [Haddr]
      · rw [hLℓ]; iexact Haddr
      · iexact Hpay'
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₁ v_f) %(.loanShr (L ℓ₁) u') %hv_s %fb_u
      %(FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl') %v_r'
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    have hhe : hv' = hv := by
      rw [dataValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    subst hhe
    rw [hul] at hvl
    have hvl'' : v_llbc.update (toLLBCValHole vh) (.loanShr (L ℓ₀) u') = some v_llbc' := by
      rw [← hLℓ]; exact hvl'
    ihave Hpt' : LLBC.Iris.LUpd γt E (optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id) v_llbc') $$ [Hpt]
    · cases idRtLoc? uMap bMap id with
      | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
      | some loc =>
        dsimp only [optPointsToLoc]
        iapply (LLBC.Iris.ghost_update_inside_loanShr hvl hvl'' (hllbc' hllbc_in) hsz) $$ Hpt
    unfold LLBC.Iris.LUpd
    iintro Hth
    imod Hpt' $$ Hth with ⟨Hth, Hpt'⟩
    imodintro
    iframe Hth
    iexists q_out, fl_ctx, fl', a
    isplitl []
    · ipureintro
      refine ⟨?_, hfl', hctx, fun ℓ h0 hm => ?_⟩
      · rw [hLE ℓ₀, hfl_none ℓ₀ hℓ₀v, hctx_none ℓ₀ (.inl rfl)]; simp [FracMap.single]
      · rw [hLE ℓ, hfl_none ℓ hm]; simp [FracMap.single, h0]
    isplitl []; · iexact Haddr
    isplitl []
    · iapply (TriplesAddrAgree.union (R := valShrTriples (.loanShr ℓ₀ v))
        (R₁ := fun ℓs p ℓ => ℓs = ℓ₀ ∧ valShrNodes v ℓ p) (R₂ := valShrTriples v) (fun _ _ _ h => h))
      isplitl []
      · iapply (TriplesAddrAgree.of_node hSu); iframe Haddr HN
      · iexact HT
    · iapply (OwnIdEntry_equiv id v_r').mpr
      iexists v_llbc', hv'
      isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
      iframe Hpt'; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfb]; iexact Hv'
  · icases (OwnValLoanFrac.lookup_shr_acc hshr hlook) $$ Hv with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, %hctx⟩, Hu, Hclose⟩
    dsimp only [OwnShrPayload]
    icases Hu with ⟨%q_keep, %q_out, %v_in, %fl_in, %h, #Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    have hu_eq : hu = hv_s := by
      have := hSu.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hu
    icases (persistent_entails_right (OwnShrPayload.addrAgree (GF := GF) v)) $$ Hpay with
      ⟨⟨#HN, #HT⟩, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.isLLBC (GF := GF))) $$ Hpay with ⟨%hllbc, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.fl_dom (GF := GF) v)) $$ Hpay with ⟨%hdom, Hpay⟩
    have hctx_none : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → fl_ctx ℓ = none := fun ℓ hℓ => by
      cases hc : fl_ctx ℓ with
      | none => rfl
      | some _ => exact absurd (hctx ℓ (by simp [hc])) (hcnt' ℓ hℓ)
    have hfl_none : ∀ ℓ, ℓ ∉ v.allLoansShr → fl_in ℓ = none := fun ℓ hℓ => by
      cases hc : fl_in ℓ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hc]))) hℓ
    have hLE : ∀ ℓ, LE id ℓ = optQpAdd (optQpAdd (FracMap.single ℓ₀ q_out.toShrFrac ℓ) (fl_in ℓ)) (fl_ctx ℓ) :=
      fun ℓ => by rw [hfl, hflu]; rfl
    have hG' : ∀ ℓ ∈ v.allLoansShr, fl_in ℓ = G ℓ := fun ℓ hm => by
      have hne0 : ℓ ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hm)
      rw [← hG ℓ hm, hLE ℓ, hctx_none ℓ (.inr hm)]
      simp [FracMap.single, hne0]
    icases (OwnShrPayload.srvFresh (GF := GF) hpart hnd_v hnd_sp hdisj_sp hLs hSs G hbound hG') $$ Hpay with
      ⟨%q', %fl', %u', ⟨%hqD, %hfl', %hstrip, %hsz, %hllbc'⟩, Hpay'⟩
    let D : NFrac := embedLoans (movedOnly v_f splits G) v_k
    have hqu : q_u = q' + q_out.addNFrac D := by
      apply Subtype.ext
      rw [hq]
      show q_keep.val + q_out.val = q'.val + (q_out.val + D)
      rw [hqD, NFrac.add_assoc, NFrac.add_comm D q_out.val]
    have hllbc_in : v_in.isLLBC = Bool.true := hllbc
    ihave Hw : OwnShrPayload (GF := GF) γt L S ρ q_u a_u fb_u
        (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl')
        (.loanShr ℓ₁ v_f) (.loanShr (L ℓ₁) u') hv_s S_sym $$ [Haddr Hpay']
    · dsimp only [OwnShrPayload]
      iexists q', q_out.addNFrac D, u', fl'
      isplitl []
      · ipureintro; exact ⟨hqu, rfl, by rw [hSℓ, hstrip]; exact hSu, rfl⟩
      isplitl [Haddr]
      · rw [hLℓ]; iexact Haddr
      · iexact Hpay'
    have hsz' : (LLBC.Val.loanShr (L ℓ₁) u').sizeof = u_llbc.sizeof := by
      rw [hul]; simp only [LLBC.Val.sizeof, hsz]
    have hstrip' : (LLBC.Val.loanShr (L ℓ₁) u').stripShrLoans = u_llbc.stripShrLoans := by
      rw [hul]; simp only [LLBC.Val.stripShrLoans, hstrip]
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₁ v_f) %(.loanShr (L ℓ₁) u') %fb_u
      %(FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl') %v_r'
      %⟨hupd, hsz', hstrip', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %h', Hv'⟩
    obtain ⟨hvl', -, -⟩ := h'
    rw [hul] at hvl
    have hvl'' : v_llbc.update (toLLBCValHole vh) (.loanShr (L ℓ₀) u') = some v_llbc' := by
      rw [← hLℓ]; exact hvl'
    ihave Hpt' : LLBC.Iris.LUpd γt E (optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id) v_llbc') $$ [Hpt]
    · cases idRtLoc? uMap bMap id with
      | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
      | some loc =>
        dsimp only [optPointsToLoc]
        iapply (LLBC.Iris.ghost_update_inside_loanShr hvl hvl'' (hllbc' hllbc_in) hsz) $$ Hpt
    unfold LLBC.Iris.LUpd
    iintro Hth
    imod Hpt' $$ Hth with ⟨Hth, Hpt'⟩
    imodintro
    iframe Hth
    iexists q_out, fl_ctx, fl', a_u
    isplitl []
    · ipureintro
      refine ⟨?_, hfl', hctx, fun ℓ h0 hm => ?_⟩
      · rw [hLE ℓ₀, hfl_none ℓ₀ hℓ₀v, hctx_none ℓ₀ (.inl rfl)]; simp [FracMap.single]
      · rw [hLE ℓ, hfl_none ℓ hm]; simp [FracMap.single, h0]
    isplitl []; · iexact Haddr
    isplitl []
    · iapply (TriplesAddrAgree.union (R := valShrTriples (.loanShr ℓ₀ v))
        (R₁ := fun ℓs p ℓ => ℓs = ℓ₀ ∧ valShrNodes v ℓ p) (R₂ := valShrTriples v) (fun _ _ _ h => h))
      isplitl []
      · iapply (TriplesAddrAgree.of_node hSu); iframe Haddr HN
      · iexact HT
    · iapply (OwnIdEntry_equiv id v_r').mpr
      iexists v_llbc', hv
      isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
      iframe Hpt'; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfb]; iexact Hv'

/-- Replacing the node `u` (which contains `ℓ`) by a value `w` without `ℓ` leaves no `ℓ` in the state. -/
theorem rblg_zero_of_update {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hpos : 1 ≤ u.countLoanShr ℓ) (hw : w.countLoanShr ℓ = 0) : ¬ Ω'.containsLoanShr ℓ := by
  refine isZeroOf_countLoanShr_iff.mp ?_
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  obtain ⟨hfalse, htrue⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hv₀_le := hcnt id v₀ hv₀
    refine ⟨fun id' z hg => ?_, ?_⟩
    · by_cases heq_id : id' = id
      · subst heq_id; rw [State.set_self] at hg; injection hg with hz; subst hz; omega
      · rw [State.set_ne Ω v₀' heq_id] at hg
        exact hpair id id' v₀ z (Ne.symm heq_id) hv₀ hg (by omega)
    · simp only [State.set_abs]
      cases hc : absSumCnt (Val.countLoanShr ℓ) Ω.abs with
      | zero => rfl
      | succ n => exact absurd ⟨⟨id, v₀, hv₀, by omega⟩, by omega⟩ hcross
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have hget_eq : ∀ id, Ω' id = Ω id := fun id => by simp [State.get?, henv]
    refine ⟨fun id z hg => ?_, by omega⟩
    rw [hget_eq] at hg
    cases hc : z.countLoanShr ℓ with
    | zero => rfl
    | succ n => exact absurd ⟨⟨id, z, hg, by omega⟩, by omega⟩ hcross

/-- The loan-fraction domain of every environment entry. -/
theorem rblg_env_loanFrac_dom {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {env : Env} :
    ([∗map] id ↦ w ∈ env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id w) ⊢
      ([∗map] id ↦ w ∈ env, OwnIdEntry γt L S S_sym ρ uMap bMap FE LE id w) ∗
      ⌜∀ id w, Iris.Std.PartialMap.get? (M := StateF) env id = some w →
        ∀ ℓ, (LE id ℓ).isSome = w.containsLoanShr ℓ⌝ := by
  have hmono : ∀ {id w}, Iris.Std.PartialMap.get? (M := StateF) env id = some w →
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id w ⊢
        OwnIdEntry γt L S S_sym ρ uMap bMap FE LE id w ∗ ⌜∀ ℓ, (LE id ℓ).isSome = w.containsLoanShr ℓ⌝ := by
    intro id w _
    have h : OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id w ⊢
        ⌜∀ ℓ, (LE id ℓ).isSome = w.containsLoanShr ℓ⌝ := by
      cases id with
      | var x =>
        dsimp only [OwnIdEntry, OwnVarEntry]; iintro ⟨%_, %_, %_, _, _, Hv⟩
        iapply OwnValLoanFrac.frac_loan_isSome_iff $$ Hv
      | unnamed u =>
        dsimp only [OwnIdEntry, OwnAnonEntry]; cases uMap u with
        | some _ => iintro ⟨%_, %_, _, _, Hv⟩; iapply OwnValLoanFrac.frac_loan_isSome_iff $$ Hv
        | none => iintro ⟨%_, %_, _, Hv⟩; iapply OwnValLoanFrac.frac_loan_isSome_iff $$ Hv
    exact (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp
  refine (BI.BigSepM.bigSepM_mono hmono).trans ?_
  rw [BI.BigSepM.bigSepM_sep_eq]
  exact BI.sep_mono_right <| BI.BigSepM.bigSepM_pure_intro.trans <| BI.pure_mono fun hall id w hg =>
    hall id w hg

/-- A shared loan of an updated value comes from the new node or from the old value. -/
theorem rblg_cls_of_update {v v' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hc : v'.containsLoanShr ℓ = Bool.true) :
    w.containsLoanShr ℓ = Bool.true ∨ v.containsLoanShr ℓ = Bool.true := by
  cases hw : w.containsLoanShr ℓ
  · cases hu : u.containsLoanShr ℓ
    · exact .inr (by rw [← rb_val_containsLoanShr_of_update hvl hvu (hw.trans hu.symm)]; exact hc)
    · exact .inr (rbl_val_cls_of_lookup hvl hu)
  · exact .inl rfl

/-- `some (q + D) = some q + D` on optional fractions. -/
theorem rblg_some_addNFrac (q : PosFrac) (D : NFrac) :
    some (q.addNFrac D).toShrFrac = optQpAdd (some q.toShrFrac) (nfracToOpt D) := by
  apply optToNFrac_inj
  rw [optToNFrac_add, optToNFrac_nfracToOpt]; rfl

/-- `x + D₁ ≤ x + D₂` for `D₁ ≤ D₂`. -/
theorem rblg_optQpLe_addN {x : Option ShrFrac} {D₁ D₂ : NFrac} (h : D₁.le D₂) :
    optQpLe (optQpAdd x (nfracToOpt D₁)) (optQpAdd x (nfracToOpt D₂)) := by
  refine (optQpLe_iff_nfrac _ _).mpr ?_
  rw [optToNFrac_add, optToNFrac_add, optToNFrac_nfracToOpt, optToNFrac_nfracToOpt]
  exact NFrac.le_add_mono (NFrac.le_refl _) h

/-- `RblgRen` preserves `ValMatchesLLBCShr` once fresh loans are interpreted like their sources. -/
theorem RblgRen.valMatchesLLBC {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    {u_s : LLBC.Val} {hv_s : DataVal}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hp : ∀ p ∈ pairs, L p.2 = L p.1 ∧ S p.2 = S p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hSℓ : S ℓ₁ = S ℓ₀) (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hbound : SrvBound ρ v_f hv_s)
    {w w' : Val} (h : RblgRen ℓ₀ ℓ₁ pairs v v_f w w') :
    ∀ {u : LLBC.Val} {hv : DataVal}, ValMatchesLLBCShr L S ρ w u hv S_sym → ValMatchesLLBCShr L S ρ w' u hv S_sym := by
  induction h with
  | refl => exact id
  | shr hm τ | res hm τ =>
    intro u hv hm'; obtain ⟨u_s', hu, hs⟩ := hm'
    obtain ⟨hL, hS⟩ := hp _ hm
    exact ⟨u_s', by rw [hL]; exact hu, by rw [hS]; exact hs⟩
  | node hrew =>
    intro u hv hm
    obtain ⟨hs, hmv⟩ := hm
    have hhv : hv = hv_s := by
      have := hs.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hhv
    exact ⟨by rw [hSℓ]; exact hs, ValMatchesLLBCShr.of_valRewrites hp hrew
      (SharedReborrowVal.valMatches_fresh hpart hbound (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) hSs hmv)⟩
  | pair _ _ ih₀ ih₁ =>
    intro u hv hm; obtain ⟨u₀, u₁, hv₀, hv₁, hu, hhv, h₀, h₁⟩ := hm
    exact ⟨u₀, u₁, hv₀, hv₁, hu, hhv, ih₀ h₀, ih₁ h₁⟩
  | left τ _ ih | right τ _ ih =>
    intro u hv hm; obtain ⟨u₀, τ', hv₀, hu, hsz, hhv, h₀⟩ := hm
    exact ⟨u₀, τ', hv₀, hu, hsz, hhv, ih h₀⟩
  | borrowMut ℓ _ ih =>
    intro u hv hm; obtain ⟨u₀, hu, h₀⟩ := hm; exact ⟨u₀, hu, ih h₀⟩
  | loanShr ℓ _ ih =>
    intro u hv hm; obtain ⟨hs, h₀⟩ := hm; exact ⟨hs, ih h₀⟩

end NewAbs

/-- `some (r + D) = some r + D` inside a total sum. -/
theorem rblg_total_addN (P T F : Option ShrFrac) (r : ShrFrac) (D : NFrac) :
    optQpAdd P (optQpAdd T (optQpAdd (some (r.addN D)) F)) =
      optQpAdd (optQpAdd P (optQpAdd T (optQpAdd (some r) F))) (nfracToOpt D) := by
  apply srQv_inj; intro p
  simp only [srQv_add]
  have hD : srQv (nfracToOpt D) p = (D.fn p).val := by simp [srQv]
  have hr : srQv (some (r.addN D)) p = srQv (some r) p + (D.fn p).val := by
    simp [srQv, ShrFrac.addN_val, NFrac.add_fn, Qnn.add_val]
  rw [hD, hr]; grind

/-- A contained shared loan is found. -/
theorem rblg_find_of_cls {z : Val} {ℓ : Loan} (hc : z.containsLoanShr ℓ = Bool.true) :
    ∃ w, z.findSharedLoan? ℓ = some w := by
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanShr] at hc
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simp only [Val.containsLoanShr] at hc; simpa [Val.findSharedLoan?] using ih hc
  | loanShr ℓ₂ a ih =>
    simp only [Val.findSharedLoan?]
    split
    · exact ⟨_, rfl⟩
    · rename_i hne
      simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
      exact ih (hc.resolve_left fun h => hne (by simp [h]))
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?]
    cases ha : a.findSharedLoan? ℓ with
    | some x => exact ⟨x, rfl⟩
    | none =>
      simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · obtain ⟨x, hx⟩ := iha hc; rw [hx] at ha; cases ha
      · exact ihb hc

/-- `x ≤ y → x + z ≤ y + z` on optional fractions. -/
theorem rblg_optQpLe_add_right {x y z : Option ShrFrac} (h : optQpLe x y) :
    optQpLe (optQpAdd x z) (optQpAdd y z) := by
  refine (optQpLe_iff_nfrac _ _).mpr ?_
  rw [optToNFrac_add, optToNFrac_add]
  exact NFrac.le_add_mono ((optQpLe_iff_nfrac _ _).mp h) (NFrac.le_refl _)

/-! ### Borrow-renaming transport (`ValRewrites`) between states -/

theorem rblg_vr_lookup {pairs : List (Loan × Loan)} {x y : Val} (hr : ValRewrites pairs x y) :
    ∀ {vh : ValHole} {z : Val}, x.lookup vh = some z → ∃ z', y.lookup vh = some z' ∧ ValRewrites pairs z z' := by
  intro vh
  induction vh with
  | here => intro z hl; cases hl; exact ⟨y, rfl, hr⟩
  | step vh δ ih =>
    intro z hl
    cases hx : x.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hx] at hl
    | some z₀ =>
      obtain ⟨z₀', hy, hr₀⟩ := ih hx
      cases δ <;> cases hr₀ <;> simp only [Val.lookup, hx, hy] at hl ⊢ <;>
        (cases hl <;> exact ⟨_, rfl, by assumption⟩)

theorem rblg_vr_embedLoans {pairs : List (Loan × Loan)} (F : FracMap) {x y : Val} (hr : ValRewrites pairs x y) :
    embedLoans F y = embedLoans F x := by
  induction hr with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _
  | borrowShr_rew _ _ | borrowRes_rew _ _ => rfl
  | pair _ _ iha ihb => simp only [embedLoans, iha, ihb]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [embedLoans, ih]

theorem rblg_vr_allLoansShr {pairs : List (Loan × Loan)} {x y : Val} (hr : ValRewrites pairs x y) :
    y.allLoansShr = x.allLoansShr := by
  induction hr with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _
  | borrowShr_rew _ _ | borrowRes_rew _ _ => rfl
  | pair _ _ iha ihb => simp only [Val.allLoansShr, iha, ihb]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [Val.allLoansShr, ih]

theorem rblg_vr_find {pairs : List (Loan × Loan)} {x y : Val} (hr : ValRewrites pairs x y) (ℓ : Loan) :
    (x.findSharedLoan? ℓ = none ∧ y.findSharedLoan? ℓ = none) ∨
    ∃ z z', x.findSharedLoan? ℓ = some z ∧ y.findSharedLoan? ℓ = some z' ∧ ValRewrites pairs z z' := by
  induction hr with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _
  | borrowShr_rew _ _ | borrowRes_rew _ _ => exact .inl ⟨rfl, rfl⟩
  | @pair a₁ b₁ a₂ b₂ ha hb iha ihb =>
    simp only [Val.findSharedLoan?]
    rcases iha with ⟨h1, h2⟩ | ⟨z, z', h1, h2, hz⟩
    · rw [h1, h2]; simpa using ihb
    · rw [h1, h2]; exact .inr ⟨z, z', rfl, rfl, hz⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => simpa [Val.findSharedLoan?] using ih
  | @loanShr ℓ' v₁ v₂ hv ih =>
    simp only [Val.findSharedLoan?]
    split
    · exact .inr ⟨v₁, v₂, rfl, rfl, hv⟩
    · exact ih


/-- Optional values related by `ValRewrites`. -/
def rbvOptRel (pairs : List (Loan × Loan)) : Option Val → Option Val → Prop
  | none, none => True
  | some x, some x' => ValRewrites pairs x x'
  | _, _ => False

/-- Entrywise `ValRewrites` between two states (borrow renaming only). -/
structure RbvStRen (pairs : List (Loan × Loan)) (Ωa Ωb : State) : Prop where
  env : ∀ id, rbvOptRel pairs (Ωa id) (Ωb id)
  abs : List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (ValRewrites pairs) A.vals B.vals)
    Ωa.abs Ωb.abs

theorem RbvStRen.refl (pairs : List (Loan × Loan)) (Ω : State) : RbvStRen pairs Ω Ω := by
  refine ⟨fun id => ?_, ?_⟩
  · cases Ω id with
    | none => trivial
    | some x => exact rb_valRewrites_refl pairs x
  · have key : ∀ As : List RegionAbs, List.Forall₂ (fun A B => A.absId = B.absId ∧
        List.Forall₂ (ValRewrites pairs) A.vals B.vals) As As := by
      intro As
      induction As with
      | nil => exact .nil
      | cons A As ih =>
        refine .cons ⟨rfl, ?_⟩ ih
        have : ∀ vs : List Val, List.Forall₂ (ValRewrites pairs) vs vs := by
          intro vs; induction vs with
          | nil => exact .nil
          | cons w ws ihw => exact .cons (rb_valRewrites_refl pairs w) ihw
        exact this A.vals
    exact key Ω.abs

theorem RbvStRen.trans_rbStRen {pairs : List (Loan × Loan)} {ℓ_a ℓ_r : Loan} {Ωa Ωb Ωc : State}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1) (hm : (ℓ_a, ℓ_r) ∈ pairs)
    (h₁ : RbvStRen pairs Ωa Ωb) (h₂ : RbStRen ℓ_a ℓ_r Ωb Ωc) : RbvStRen pairs Ωa Ωc := by
  refine ⟨fun id => ?_, ?_⟩
  · have e1 := h₁.env id; have e2 := h₂.env id
    cases ha : Ωa id <;> cases hb : Ωb id <;> cases hc : Ωc id <;>
      simp only [ha, hb, hc, rbvOptRel, rbOptRel] at e1 e2 ⊢
    exact rb_valRewrites_trans hdisj e1 (rb_valRewrites_of_rbRen hm e2)
  · have key : ∀ {Aa Ab Ac : List RegionAbs},
        List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (ValRewrites pairs) A.vals B.vals) Aa Ab →
        List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ_a ℓ_r) A.vals B.vals) Ab Ac →
        List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (ValRewrites pairs) A.vals B.vals) Aa Ac := by
      intro Aa Ab Ac ha hb
      induction ha generalizing Ac with
      | nil => cases hb; exact .nil
      | cons hab _ ih =>
        cases hb with
        | cons hbc t =>
          refine .cons ⟨hab.1.trans hbc.1, ?_⟩ (ih t)
          have kv : ∀ {xs ys zs : List Val}, List.Forall₂ (ValRewrites pairs) xs ys →
              List.Forall₂ (RbRen ℓ_a ℓ_r) ys zs → List.Forall₂ (ValRewrites pairs) xs zs := by
            intro xs ys zs h1 h2
            induction h1 generalizing zs with
            | nil => cases h2; exact .nil
            | cons hxy _ ihv =>
              cases h2 with
              | cons hyz t2 => exact .cons (rb_valRewrites_trans hdisj hxy (rb_valRewrites_of_rbRen hm hyz)) (ihv t2)
          exact kv hab.2 hbc.2
    exact key h₁.abs h₂.abs

theorem RbvStRen.trans_rewriteList {pairs sub : List (Loan × Loan)} {Ωa Ωb Ωc : State}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    (hsub : ∀ p ∈ sub, p ∈ pairs) (hrew : RewriteBorrowShrList sub Ωb Ωc)
    (hnd : (Ωb.abs.map RegionAbs.absId).Nodup)
    (h₁ : RbvStRen pairs Ωa Ωb) : RbvStRen pairs Ωa Ωc := by
  induction hrew generalizing Ωa with
  | nil => exact h₁
  | @cons ℓ_a ℓ_r rest Ω₀ Ω₁ Ω₂ hstep _ ih =>
    have hst := RbStRen.of_rewrite (rb_rewriteBorrowShr_toRes hstep) hnd
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by
      have heq : ∀ {xs ys : List RegionAbs},
          List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (RbRen ℓ_a ℓ_r) A.vals B.vals) xs ys →
          ys.map RegionAbs.absId = xs.map RegionAbs.absId := fun h2 => by
        induction h2 with | nil => rfl | cons h' _ ih' => simp [h'.1, ih']
      rw [heq hst.abs]; exact hnd
    exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd₁
      (h₁.trans_rbStRen hdisj (hsub _ List.mem_cons_self) hst)


theorem rbv_forall₂_mem_left {α β : Type _} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | [], [], .nil, _, hx => absurd hx (List.not_mem_nil)
  | _ :: _, _ :: _, .cons h t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hr⟩ := rbv_forall₂_mem_left t x hx; exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

theorem rbv_forall₂_mem_right {α β : Type _} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], .nil, _, hy => absurd hy (List.not_mem_nil)
  | _ :: _, _ :: _, .cons h t, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, hr⟩ := rbv_forall₂_mem_right t y hy; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem rbv_forall₂_listSumCnt {pairs : List (Loan × Loan)} {cnt : Val → Nat}
    (hc : ∀ x y, ValRewrites pairs x y → cnt y = cnt x) : ∀ {xs ys : List Val},
    List.Forall₂ (ValRewrites pairs) xs ys → listSumCnt cnt ys = listSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    simp only [listSumCnt, List.map_cons, List.sum_cons] at *
    rw [hc _ _ h]; have := rbv_forall₂_listSumCnt hc t; simp only [listSumCnt] at this; omega

theorem rbv_absSumCnt_eq {pairs : List (Loan × Loan)} {cnt : Val → Nat}
    (hc : ∀ x y, ValRewrites pairs x y → cnt y = cnt x) : ∀ {xs ys : List RegionAbs},
    List.Forall₂ (fun A B => A.absId = B.absId ∧ List.Forall₂ (ValRewrites pairs) A.vals B.vals) xs ys →
    absSumCnt cnt ys = absSumCnt cnt xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by
    rw [absSumCnt_cons, absSumCnt_cons, rbv_forall₂_listSumCnt hc h.2, rbv_absSumCnt_eq hc t]

theorem rbv_forall₂_any_eq {pairs : List (Loan × Loan)} {P : Val → Bool}
    (hP : ∀ x y, ValRewrites pairs x y → P y = P x) : ∀ {xs ys : List Val},
    List.Forall₂ (ValRewrites pairs) xs ys → ys.any P = xs.any P
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp [hP _ _ h, rbv_forall₂_any_eq hP t]

theorem RbvStRen.env_fwd {pairs : List (Loan × Loan)} {Ωa Ωb : State} (h : RbvStRen pairs Ωa Ωb)
    {id : Ident} {w : Val} (hg : Ωa id = some w) : ∃ w', Ωb id = some w' ∧ ValRewrites pairs w w' := by
  have := h.env id; rw [hg] at this
  cases hb : Ωb id with
  | none => rw [hb] at this; exact this.elim
  | some w' => rw [hb] at this; exact ⟨w', rfl, this⟩

theorem RbvStRen.env_bwd {pairs : List (Loan × Loan)} {Ωa Ωb : State} (h : RbvStRen pairs Ωa Ωb)
    {id : Ident} {w' : Val} (hg : Ωb id = some w') : ∃ w, Ωa id = some w ∧ ValRewrites pairs w w' := by
  have := h.env id; rw [hg] at this
  cases ha : Ωa id with
  | none => rw [ha] at this; exact this.elim
  | some w => rw [ha] at this; exact ⟨w, rfl, this⟩

theorem RbvStRen.contains_iff {pairs : List (Loan × Loan)} {Ωa Ωb : State} (h : RbvStRen pairs Ωa Ωb)
    {P : Val → Bool} (hP : ∀ x y, ValRewrites pairs x y → P y = P x) :
    ((∃ id w, Ωb id = some w ∧ P w = Bool.true) ∨ (∃ A ∈ Ωb.abs, A.vals.any P = Bool.true)) ↔
    ((∃ id w, Ωa id = some w ∧ P w = Bool.true) ∨ (∃ A ∈ Ωa.abs, A.vals.any P = Bool.true)) := by
  constructor
  · rintro (⟨id, w', hg, hp⟩ | ⟨B, hB, hp⟩)
    · obtain ⟨w, hga, hr⟩ := h.env_bwd hg; exact .inl ⟨id, w, hga, by rw [← hP _ _ hr]; exact hp⟩
    · obtain ⟨A, hA, _, hr⟩ := rbv_forall₂_mem_right h.abs B hB
      exact .inr ⟨A, hA, by rw [← rbv_forall₂_any_eq hP hr]; exact hp⟩
  · rintro (⟨id, w, hg, hp⟩ | ⟨A, hA, hp⟩)
    · obtain ⟨w', hgb, hr⟩ := h.env_fwd hg; exact .inl ⟨id, w', hgb, by rw [hP _ _ hr]; exact hp⟩
    · obtain ⟨B, hB, _, hr⟩ := rbv_forall₂_mem_left h.abs A hA
      exact .inr ⟨B, hB, by rw [rbv_forall₂_any_eq hP hr]; exact hp⟩

theorem RbvStRen.atMostOne {pairs : List (Loan × Loan)} {Ωa Ωb : State} (h : RbvStRen pairs Ωa Ωb)
    {cnt : Val → Nat} (hc : ∀ x y, ValRewrites pairs x y → cnt y = cnt x)
    (ha : AtMostOneOf cnt Ωa) : AtMostOneOf cnt Ωb := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  refine ⟨fun id w hg => ?_, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => ?_, ?_, ?_⟩
  · obtain ⟨w₀, hga, hr⟩ := h.env_bwd hg; rw [hc _ _ hr]; exact h1 id w₀ hga
  · obtain ⟨u₁, hga₁, hr₁⟩ := h.env_bwd hg₁; obtain ⟨u₂, hga₂, hr₂⟩ := h.env_bwd hg₂
    rw [hc _ _ hr₂]; exact h2 id₁ id₂ u₁ u₂ hne hga₁ hga₂ (by rw [← hc _ _ hr₁]; exact hpos)
  · rw [rbv_absSumCnt_eq hc h.abs]; exact h3
  · rintro ⟨⟨id, w, hg, hpos⟩, habs⟩
    obtain ⟨w₀, hga, hr⟩ := h.env_bwd hg
    exact h4 ⟨⟨id, w₀, hga, by rw [← hc _ _ hr]; exact hpos⟩, by rw [← rbv_absSumCnt_eq hc h.abs]; exact habs⟩

theorem RbvStRen.atMostOne_bwd {pairs : List (Loan × Loan)} {Ωa Ωb : State} (h : RbvStRen pairs Ωa Ωb)
    {cnt : Val → Nat} (hc : ∀ x y, ValRewrites pairs x y → cnt y = cnt x)
    (hb : AtMostOneOf cnt Ωb) : AtMostOneOf cnt Ωa := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨fun id w hg => ?_, fun id₁ id₂ w₁ w₂ hne hg₁ hg₂ hpos => ?_, ?_, ?_⟩
  · obtain ⟨w', hgb, hr⟩ := h.env_fwd hg; rw [← hc _ _ hr]; exact h1 id w' hgb
  · obtain ⟨u₁, hgb₁, hr₁⟩ := h.env_fwd hg₁; obtain ⟨u₂, hgb₂, hr₂⟩ := h.env_fwd hg₂
    rw [← hc _ _ hr₂]; exact h2 id₁ id₂ u₁ u₂ hne hgb₁ hgb₂ (by rw [hc _ _ hr₁]; exact hpos)
  · rw [← rbv_absSumCnt_eq hc h.abs]; exact h3
  · rintro ⟨⟨id, w, hg, hpos⟩, habs⟩
    obtain ⟨w', hgb, hr⟩ := h.env_fwd hg
    exact h4 ⟨⟨id, w', hgb, by rw [hc _ _ hr]; exact hpos⟩, by rw [rbv_absSumCnt_eq hc h.abs]; exact habs⟩

theorem RbvStRen.findSharedLoanVal? {pairs : List (Loan × Loan)} {Ωa Ωb : State}
    (h : RbvStRen pairs Ωa Ωb) {ℓ : Loan} (hua : AtMostOneOf (Val.countLoanShr ℓ) Ωa) :
    rbvOptRel pairs (Ωa.findSharedLoanVal? ℓ) (Ωb.findSharedLoanVal? ℓ) := by
  have hub := h.atMostOne (fun x y hr => (rb_valRewrites_props hr).2.2.2.2.2.1 ℓ) hua
  have fwd : ∀ w, Ωa.findSharedLoanVal? ℓ = some w →
      ∃ w', Ωb.findSharedLoanVal? ℓ = some w' ∧ ValRewrites pairs w w' := fun w hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hua).mp hf with ⟨id, z, hg, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
    · obtain ⟨z', hgb, hr⟩ := h.env_fwd hg
      rcases rblg_vr_find hr ℓ with ⟨h1, -⟩ | ⟨y, y', h1, h2, hy⟩
      · rw [hz] at h1; cases h1
      · rw [hz] at h1; cases h1
        exact ⟨y', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inl ⟨id, z', hgb, h2⟩), hy⟩
    · obtain ⟨B, hB, _, hvals⟩ := rbv_forall₂_mem_left h.abs A hA
      obtain ⟨z', hz'_mem, hr⟩ := rbv_forall₂_mem_left hvals z hz_mem
      rcases rblg_vr_find hr ℓ with ⟨h1, -⟩ | ⟨y, y', h1, h2, hy⟩
      · rw [hz] at h1; cases h1
      · rw [hz] at h1; cases h1
        exact ⟨y', (State.findSharedLoanVal?_eq_some_iff hub).mpr (.inr ⟨B, hB, z', hz'_mem, h2⟩), hy⟩
  have bwd : ∀ w', Ωb.findSharedLoanVal? ℓ = some w' → ∃ w, Ωa.findSharedLoanVal? ℓ = some w := fun w' hf => by
    rcases (State.findSharedLoanVal?_eq_some_iff hub).mp hf with ⟨id, z', hg, hz⟩ | ⟨B, hB, z', hz_mem, hz⟩
    · obtain ⟨z, hga, hr⟩ := h.env_bwd hg
      rcases rblg_vr_find hr ℓ with ⟨-, h2⟩ | ⟨y, y', h1, h2, hy⟩
      · rw [hz] at h2; cases h2
      · exact ⟨y, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inl ⟨id, z, hga, h1⟩)⟩
    · obtain ⟨A, hA, _, hvals⟩ := rbv_forall₂_mem_right h.abs B hB
      obtain ⟨z, hz_mem', hr⟩ := rbv_forall₂_mem_right hvals z' hz_mem
      rcases rblg_vr_find hr ℓ with ⟨-, h2⟩ | ⟨y, y', h1, h2, hy⟩
      · rw [hz] at h2; cases h2
      · exact ⟨y, (State.findSharedLoanVal?_eq_some_iff hua).mpr (.inr ⟨A, hA, z, hz_mem', h1⟩)⟩
  cases hfa : Ωa.findSharedLoanVal? ℓ with
  | none =>
    cases hfb : Ωb.findSharedLoanVal? ℓ with
    | none => trivial
    | some w' => obtain ⟨w, hw⟩ := bwd w' hfb; rw [hfa] at hw; cases hw
  | some w =>
    obtain ⟨w', hfb, hr⟩ := fwd w hfa; rw [hfb]; exact hr


/-- Exchange of the fractions of the two names of each split pair. -/
def swapMap : List (Loan × Loan) → FracMap → FracMap
  | [], _ => fun _ => none
  | (a, r) :: rest, G => fun ℓ => if ℓ = a then G r else if ℓ = r then G a else swapMap rest G ℓ

theorem swapMap_none {splits : List (Loan × Loan)} {G : FracMap} {ℓ : Loan}
    (h1 : ℓ ∉ splits.map Prod.fst) (h2 : ℓ ∉ splits.map Prod.snd) : swapMap splits G ℓ = none := by
  induction splits with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, r⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    simp only [swapMap, h1.1, h2.1, ↓reduceIte]
    exact ih h1.2 h2.2

theorem swapMap_pair {splits : List (Loan × Loan)} {G : FracMap}
    (hnd_fst : (splits.map Prod.fst).Nodup) (hnd_snd : (splits.map Prod.snd).Nodup)
    (hdisj : ∀ p₁ ∈ splits, ∀ p₂ ∈ splits, p₁.2 ≠ p₂.1) {p : Loan × Loan} (hp : p ∈ splits) :
    swapMap splits G p.1 = G p.2 ∧ swapMap splits G p.2 = G p.1 := by
  induction splits with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q rest ih =>
    rcases q with ⟨a, r⟩
    simp only [List.map_cons, List.nodup_cons] at hnd_fst hnd_snd
    have hdisj' : ∀ p₁ ∈ rest, ∀ p₂ ∈ rest, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
      hdisj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hne : r ≠ a := hdisj _ List.mem_cons_self _ List.mem_cons_self
      simp [swapMap, hne]
    · have h1a : p.1 ≠ a := fun e => hnd_fst.1 (e ▸ List.mem_map.mpr ⟨_, hp', rfl⟩)
      have h1r : p.1 ≠ r := fun e => hdisj _ List.mem_cons_self p (List.mem_cons_of_mem _ hp') e.symm
      have h2a : p.2 ≠ a := fun e => hdisj p (List.mem_cons_of_mem _ hp') _ List.mem_cons_self e
      have h2r : p.2 ≠ r := fun e => hnd_snd.1 (e ▸ List.mem_map.mpr ⟨_, hp', rfl⟩)
      simpa [swapMap, h1a, h1r, h2a, h2r] using ih hnd_fst.2 hnd_snd.2 hdisj' hp'

section FracNone
variable {hlc : HasLC} {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCGS hlc GF]

theorem rblg_env_frac_none_all {γt : LeanDev.LLBC.ThreadId} {L : Loan → LeanDev.LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LeanDev.LLBC.Unnamed} {bMap : Var → Option LeanDev.PL.BlockId}
    {FE LE : Ident → FracMap} {env : Env} {P : Loan → Prop}
    (hnot : ∀ id w ℓ, Iris.Std.PartialMap.get? (M := StateF) env id = some w → P ℓ →
      w.containsBorrowShrRes ℓ = Bool.false) :
    ([∗map] id ↦ w ∈ env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id w) ⊢
      ([∗map] id ↦ w ∈ env, OwnIdEntry γt L S S_sym ρ uMap bMap FE LE id w) ∗
      ⌜∀ ℓ, P ℓ → foldEnvFrac env FE ℓ = none⌝ := by
  have hmono : ∀ {id w}, Iris.Std.PartialMap.get? (M := StateF) env id = some w →
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id w ⊢
        OwnIdEntry γt L S S_sym ρ uMap bMap FE LE id w ∗ ⌜∀ ℓ, P ℓ → FE id ℓ = none⌝ := by
    intro id w hget
    have key : ∀ (f : FracMap), (∀ ℓ, (f ℓ).isSome = valContainsBorrowShrRes ℓ w) →
        ∀ ℓ, P ℓ → f ℓ = none := fun f hiff ℓ hP => by
      have := hiff ℓ; rw [valContainsBorrowShrRes_eq, hnot id w ℓ hget hP] at this
      cases hf : f ℓ <;> simp_all
    have h : OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id w ⊢ ⌜∀ ℓ, P ℓ → FE id ℓ = none⌝ := by
      cases id with
      | var x =>
        dsimp only [OwnIdEntry, OwnVarEntry]; iintro ⟨%_, %_, %_, _, _, Hv⟩
        icases OwnValLoanFrac.frac_bor_isSome_iff $$ Hv with %hiff
        ipureintro; exact key _ hiff
      | unnamed u =>
        dsimp only [OwnIdEntry, OwnAnonEntry]; cases uMap u with
        | some _ =>
          iintro ⟨%_, %_, _, _, Hv⟩; icases OwnValLoanFrac.frac_bor_isSome_iff $$ Hv with %hiff
          ipureintro; exact key _ hiff
        | none =>
          iintro ⟨%_, %_, _, Hv⟩; icases OwnValLoanFrac.frac_bor_isSome_iff $$ Hv with %hiff
          ipureintro; exact key _ hiff
    exact (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp
  refine (BI.BigSepM.bigSepM_mono hmono).trans ?_
  rw [BI.BigSepM.bigSepM_sep_eq]
  exact BI.sep_mono_right <| BI.BigSepM.bigSepM_pure_intro.trans <| BI.pure_mono fun hall ℓ hP =>
    foldEnvFrac_eq_none_of_forall fun id w hg => hall id w hg ℓ hP

end FracNone

theorem rblg_listSum_pos {cnt : Val → Nat} : ∀ {vs : List Val} {z : Val}, z ∈ vs → 1 ≤ cnt z →
    1 ≤ listSumCnt cnt vs
  | [], _, hz, _ => absurd hz List.not_mem_nil
  | w :: ws, z, hz, hc => by
    rcases List.mem_cons.mp hz with rfl | hz
    · simp only [listSumCnt, List.map_cons, List.sum_cons]; omega
    · have := rblg_listSum_pos (cnt := cnt) hz hc
      simp only [listSumCnt, List.map_cons, List.sum_cons] at this ⊢; omega

theorem rblg_absSum_pos {cnt : Val → Nat} : ∀ {As : List RegionAbs} {A : RegionAbs} {z : Val},
    A ∈ As → z ∈ A.vals → 1 ≤ cnt z → 1 ≤ absSumCnt cnt As
  | [], _, _, hA, _, _ => absurd hA List.not_mem_nil
  | B :: Bs, A, z, hA, hz, hc => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp hA with rfl | hA
    · have := rblg_listSum_pos hz hc; omega
    · have := rblg_absSum_pos hA hz hc; omega

theorem rblg_absSum_pos' {cnt : Val → Nat} : ∀ {As : List RegionAbs} {A : RegionAbs},
    A ∈ As → 1 ≤ listSumCnt cnt A.vals → 1 ≤ absSumCnt cnt As
  | [], _, hA, _ => absurd hA List.not_mem_nil
  | B :: Bs, A, hA, hc => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp hA with rfl | hA
    · omega
    · have := rblg_absSum_pos' hA hc; omega

theorem rblg_absSum_two {cnt : Val → Nat} : ∀ {As : List RegionAbs} {A₁ A₂ : RegionAbs},
    A₁ ∈ As → A₂ ∈ As → A₁.absId ≠ A₂.absId → 1 ≤ listSumCnt cnt A₁.vals → 1 ≤ listSumCnt cnt A₂.vals →
    2 ≤ absSumCnt cnt As
  | [], _, _, h1, _, _, _, _ => absurd h1 List.not_mem_nil
  | B :: Bs, A₁, A₂, h1, h2, hne, c1, c2 => by
    rw [absSumCnt_cons]
    rcases List.mem_cons.mp h1 with e1 | m1 <;> rcases List.mem_cons.mp h2 with e2 | m2
    · exact absurd (by rw [e1, e2]) hne
    · subst e1; have := rblg_absSum_pos' m2 c2; omega
    · subst e2; have := rblg_absSum_pos' m1 c1; omega
    · have := rblg_absSum_two m1 m2 hne c1 c2
      have := Nat.zero_le (listSumCnt cnt B.vals); omega

/-- A uniquely-owned shared loan found at an environment hole is not in any abstraction. -/
theorem rblg_env_hole_no_abs {Ω : State} {h : Hole} {u : Val} {ℓ : Loan} (hia : h.insideAbs = Bool.false)
    (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω) (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω)
    (hpos : 1 ≤ u.countLoanShr ℓ) : ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.false := by
  intro A hA
  obtain ⟨Ω', hupd, _⟩ := State.update_lookup_self hlook u
  obtain ⟨hf, -⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
  obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hf hia
  cases hc : A.containsLoanShr ℓ
  · rfl
  · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    have h1 := rblg_absSum_pos hA hz ((Val.containsLoanShr_iff_countLoanShr_pos).mp hzc)
    exact absurd ⟨⟨id, v₀, hv₀, by omega⟩, h1⟩ hamo.2.2.2

/-- A uniquely-owned shared loan found at an abstraction hole is in no environment entry. -/
theorem rblg_abs_hole_no_env {Ω : State} {h : Hole} {u : Val} {ℓ : Loan} (hia : h.insideAbs = Bool.true)
    (hlook : Ω.lookup h = some u) (huniq : h.UniqueAbsIn Ω) (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω)
    (hpos : 1 ≤ u.countLoanShr ℓ) : ∀ id w, Ω id = some w → w.containsLoanShr ℓ = Bool.false := by
  intro id w hg
  obtain ⟨Ω', hupd, _⟩ := State.update_lookup_self hlook u
  obtain ⟨-, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
  obtain ⟨_, hle, _⟩ := ht hia
  cases hc : w.containsLoanShr ℓ
  · rfl
  · exact absurd ⟨⟨id, w, hg, (Val.containsLoanShr_iff_countLoanShr_pos).mp hc⟩, by omega⟩ hamo.2.2.2

/-- Two abstractions holding the same uniquely-owned shared loan coincide (by identifier). -/
theorem rblg_abs_same {Ω : State} {ℓ : Loan} (hamo : AtMostOneOf (Val.countLoanShr ℓ) Ω)
    {A₁ A₂ : RegionAbs} (h₁ : A₁ ∈ Ω.abs) (h₂ : A₂ ∈ Ω.abs)
    (c₁ : A₁.containsLoanShr ℓ = Bool.true) (c₂ : A₂.containsLoanShr ℓ = Bool.true) :
    A₁.absId = A₂.absId := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨z₁, hz₁, hc₁⟩ := List.any_eq_true.mp c₁
  obtain ⟨z₂, hz₂, hc₂⟩ := List.any_eq_true.mp c₂
  have h2 := rblg_absSum_two (cnt := Val.countLoanShr ℓ) h₁ h₂ hne
    (rblg_listSum_pos hz₁ ((Val.containsLoanShr_iff_countLoanShr_pos).mp hc₁))
    (rblg_listSum_pos hz₂ ((Val.containsLoanShr_iff_countLoanShr_pos).mp hc₂))
  have h1 := hamo.2.2.1
  omega

theorem rblg_srQv_le {x y : Option ShrFrac} (h : optQpLe x y) (p : List LLBC.ValStep) :
    srQv x p ≤ srQv y p :=
  (optQpLe_iff_nfrac x y).mp h p

theorem rblg_min_split (F a b : Option ShrFrac) (h : optQpLe F (optQpAdd a b)) :
    optQpLe (optQpSub F b) a ∧ optQpLe (optQpSub F (optQpSub F b)) b ∧
    optQpAdd (optQpSub F b) (optQpSub F (optQpSub F b)) = F := by
  refine ⟨optQpLe_of_srQv_le fun p => ?_, optQpLe_of_srQv_le fun p => ?_, srQv_inj fun p => ?_⟩
  all_goals
    have h1 := rblg_srQv_le h p
    rw [srQv_add] at h1
    have hs := srQv_sub_cases F b p
    have hs2 := srQv_sub_cases F (optQpSub F b) p
    have hl := srQv_sub_le F b p
    have hl2 := srQv_sub_le F (optQpSub F b) p
    have n1 := srQv_nonneg a p
    have n2 := srQv_nonneg b p
    have n3 := srQv_nonneg F p
    have n4 := srQv_nonneg (optQpSub F b) p
    have n5 := srQv_nonneg (optQpSub F (optQpSub F b)) p
  · rcases hs with h2 | h2 <;> rw [h2] <;> grind
  · rcases hs with h2 | h2 <;> rcases hs2 with h3 | h3 <;> grind
  · rw [srQv_add]; rcases hs with h2 | h2 <;> rcases hs2 with h3 | h3 <;> grind
theorem rblg_strict {a b c : Option ShrFrac} {q : PosFrac} (hc : optQpAdd a b = c)
    (hb : optQpLe (some q.toShrFrac) b) :
    ∀ x, a = some x → ∃ g, c = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val := by
  intro x hx
  subst hx
  cases hcb : b with
  | none => rw [hcb] at hb; exact hb.elim
  | some y =>
    refine ⟨x + y, by rw [← hc, hcb]; rfl, fun p => ?_⟩
    have h1 := rblg_srQv_le hb p
    rw [hcb] at h1
    have h2 := q.property p
    have h3 : srQv (some (x + y)) p = srQv (some x) p + srQv (some y) p := srQv_add (some x) (some y) p
    simp only [srQv, optToNFrac_some] at h1 h3 ⊢
    show (x.val.fn p).val < ((x + y).val.fn p).val
    have : srQv (some q.toShrFrac) p = (q.val.fn p).val := rfl
    simp only [srQv, optToNFrac_some] at this
    grind

theorem rblg_sub_eq {a b c : Option ShrFrac} (hc : optQpAdd a b = c) : optQpSub c b = a := by
  apply srQv_inj; intro p
  have h1 := congrArg (fun z => srQv z p) hc
  simp only [srQv_add] at h1
  have hs := srQv_sub_cases c b p
  have hl := srQv_sub_le c b p
  have n1 := srQv_nonneg a p
  rcases hs with h2 | h2 <;> rw [h2] at hl ⊢ <;> grind

theorem rblg_orient_names {rest : List (Loan × Loan)} (f : Loan × Loan → Loan × Loan)
    (hf : ∀ p, f p = (p.1, p.2) ∨ f p = (p.2, p.1)) {x : Loan}
    (hx : x ∈ (rest.map f).map Prod.fst ∨ x ∈ (rest.map f).map Prod.snd) :
    x ∈ rest.map Prod.fst ∨ x ∈ rest.map Prod.snd := by
  rcases hx with hx | hx
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rcases hf r with h | h <;> rw [h]
    · exact .inl (List.mem_map_of_mem hr)
    · exact .inr (List.mem_map_of_mem hr)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rcases hf r with h | h <;> rw [h]
    · exact .inr (List.mem_map_of_mem hr)
    · exact .inl (List.mem_map_of_mem hr)

theorem rblg_orient_nodup {splits : List (Loan × Loan)} (f : Loan × Loan → Loan × Loan)
    (hf : ∀ p, f p = (p.1, p.2) ∨ f p = (p.2, p.1))
    (hnd_fst : (splits.map Prod.fst).Nodup) (hnd_snd : (splits.map Prod.snd).Nodup)
    (hdisj : ∀ p₁ ∈ splits, ∀ p₂ ∈ splits, p₁.2 ≠ p₂.1) :
    ((splits.map f).map Prod.fst).Nodup ∧ ((splits.map f).map Prod.snd).Nodup := by
  induction splits with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd_fst hnd_snd ⊢
    have hdisj' : ∀ p₁ ∈ rest, ∀ p₂ ∈ rest, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
      hdisj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
    obtain ⟨ih1, ih2⟩ := ih hnd_fst.2 hnd_snd.2 hdisj'
    have hp1 : p.1 ∉ rest.map Prod.fst ∧ p.1 ∉ rest.map Prod.snd := ⟨hnd_fst.1, fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      exact hdisj q (List.mem_cons_of_mem _ hq) p List.mem_cons_self hqe⟩
    have hp2 : p.2 ∉ rest.map Prod.fst ∧ p.2 ∉ rest.map Prod.snd := ⟨fun hm => by
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      exact hdisj p List.mem_cons_self q (List.mem_cons_of_mem _ hq) hqe.symm, hnd_snd.1⟩
    have hnot : ∀ x, (x = p.1 ∨ x = p.2) → x ∉ (rest.map f).map Prod.fst ∧ x ∉ (rest.map f).map Prod.snd := by
      intro x hx
      refine ⟨fun hm => ?_, fun hm => ?_⟩ <;>
      · rcases rblg_orient_names f hf (by first | exact .inl hm | exact .inr hm) with h | h <;>
          rcases hx with rfl | rfl
        · exact hp1.1 h
        · exact hp2.1 h
        · exact hp1.2 h
        · exact hp2.2 h
    rcases hf p with h | h <;> rw [h]
    · exact ⟨⟨(hnot p.1 (.inl rfl)).1, ih1⟩, ⟨(hnot p.2 (.inr rfl)).2, ih2⟩⟩
    · exact ⟨⟨(hnot p.2 (.inr rfl)).1, ih1⟩, ⟨(hnot p.1 (.inl rfl)).2, ih2⟩⟩

section Stage2

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Stage 2 (environment case): shift the issued fractions `X` of the nested loans of the `ℓ₁`-node of
    entry `id_r` into `ℓ₁` (`rblg_entry_shift`), as an environment-level statement on folded fractions. -/
theorem rblg_stage2_env {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {Ω : State} {id_r : Ident} {v_r w : Val} {vh : ValHole} {ℓ₁ : Loan}
    (hget : Ω id_r = some v_r) (hlook : v_r.lookup vh = some (.loanShr ℓ₁ w))
    (hu : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω) (hnd : w.allLoansShr.Nodup) (X : FracMap)
    (hX : ∀ ℓ ∈ w.allLoansShr, ∀ x, X ℓ = some x →
      ∃ g, LE id_r ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val) :
    ([∗map] id ↦ u ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id u) ⊢
      ∃ LE₃, ⌜foldEnvFrac Ω.env LE₃ ℓ₁ =
          optQpAdd (foldEnvFrac Ω.env LE ℓ₁) (nfracToOpt (embedLoans X w)) ∧
        (∀ ℓ, w.containsLoanShr ℓ = Bool.true → foldEnvFrac Ω.env LE₃ ℓ =
          nfracToOpt (NFrac.sub (optToNFrac (foldEnvFrac Ω.env LE ℓ)) (optToNFrac (X ℓ)))) ∧
        (∀ ℓ, ℓ ≠ ℓ₁ → w.containsLoanShr ℓ = Bool.false → foldEnvFrac Ω.env LE₃ ℓ = foldEnvFrac Ω.env LE ℓ)⌝ ∗
      [∗map] id ↦ u ∈ Ω.env, OwnIdEntry γt L S S_sym ρ uMap bMap FE LE₃ id u := by
  have hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => (hu ℓ).1 id_r v_r hget
  have hother : ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ∀ id u, id ≠ id_r → Ω id = some u →
      u.containsLoanShr ℓ = Bool.false := fun ℓ hw id u hne' hg => by
    have h1 : 1 ≤ v_r.countLoanShr ℓ := (Val.containsLoanShr_iff_countLoanShr_pos).mp
      (rbl_val_cls_of_lookup hlook (by simp [Val.containsLoanShr, hw]))
    have h2 := (hu ℓ).2.1 id_r id v_r u (Ne.symm hne') hget hg h1
    cases hc : u.containsLoanShr ℓ
    · rfl
    · have := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc; omega
  iintro Henv
  icases (rblg_env_loanFrac_dom (GF := GF) (env := Ω.env)) $$ Henv with ⟨Henv, %hdom⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
  icases (rblg_entry_shift (GF := GF) hlook hcnt hnd X hX) $$ Hid with ⟨%q, %hq, Hid'⟩
  let new : FracMap := fun ℓ => if ℓ = ℓ₁ then some (q.addNFrac (embedLoans X w)).toShrFrac
    else if w.containsLoanShr ℓ = Bool.true
      then nfracToOpt (NFrac.sub (optToNFrac (LE id_r ℓ)) (optToNFrac (X ℓ))) else LE id_r ℓ
  have hR : ∀ f : Ident → FracMap, (∀ id, id ≠ id_r → f id = LE id) →
      foldEnvFrac Ω.env f = FracMap.add (f id_r)
        (foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE) := fun f hf => by
    rw [foldEnvFrac_delete f hget]
    congr 1
    refine foldEnvFrac_congr fun id u hg => ?_
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg; split at hg
    · cases hg
    · rename_i hne_id; exact hf id fun he => hne_id (by subst he; rfl)
  have hfold₃ := hR (fun id' => if id' == id_r then new else LE id') fun id h => by
    simp [beq_false_of_ne h]
  have hfold := hR LE fun _ _ => rfl
  have hRw : ∀ ℓ, w.containsLoanShr ℓ = Bool.true →
      foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ = none := fun ℓ hw =>
    foldEnvFrac_eq_none_of_forall fun id u hg => by
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg; split at hg
      · cases hg
      · rename_i hne_id
        have hne' : id ≠ id_r := fun he => hne_id (by subst he; rfl)
        have hd := hdom id u hg ℓ
        rw [hother ℓ hw id u hne' hg] at hd
        cases hl : LE id ℓ
        · rfl
        · rw [hl] at hd; cases hd
  iexists (fun id' => if id' == id_r then new else LE id')
  isplitl []
  · ipureintro
    have hw₁ : w.containsLoanShr ℓ₁ = Bool.false := by
      cases hc : w.containsLoanShr ℓ₁
      · rfl
      · have h2 := hcnt ℓ₁
        have h3 : (Val.loanShr ℓ₁ w).countLoanShr ℓ₁ ≤ v_r.countLoanShr ℓ₁ := val_lookup_countLoanShr_le hlook
        have h4 := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc
        simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at h3; omega
    refine ⟨?_, fun ℓ hw => ?_, fun ℓ h1 hw => ?_⟩
    · rw [hfold₃, hfold, FracMap.add_apply, FracMap.add_apply, hq]
      simp only [beq_self_eq_true, ↓reduceIte, new]
      apply optToNFrac_inj
      simp only [optToNFrac_add, optToNFrac_some, optToNFrac_nfracToOpt]
      show (q.val + embedLoans X w) + _ = (q.val + _) + embedLoans X w
      rw [NFrac.add_assoc, NFrac.add_comm (embedLoans X w), ← NFrac.add_assoc]
    · have h1 : ℓ ≠ ℓ₁ := fun he => by rw [he, hw₁] at hw; cases hw
      rw [hfold₃, hfold, FracMap.add_apply, FracMap.add_apply, hRw ℓ hw]
      simp only [beq_self_eq_true, ↓reduceIte, new, h1, hw, optQpAdd_none_right]
    · rw [hfold₃, hfold, FracMap.add_apply, FracMap.add_apply]
      simp only [beq_self_eq_true, ↓reduceIte, new, h1, hw, Bool.false_eq_true]
  · iapply (BI.BigSepM.bigSepM_delete (M := StateF) hget).2
    isplitl [Hid']; · iexact Hid'
    iapply (BI.BigSepM.bigSepM_mono fun {id' u'} hdel => ?_) $$ Hrest
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
    · cases hdel
    · rename_i hne_id
      have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
      exact OwnIdEntry.congr_frac rfl (by simp [beq_false_of_ne hne'])

end Stage2

section MainGeneral

variable {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
  [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem srv_containsSym_false {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) {σ : SymId}
    (hcon : Ω.containsSym σ) (hv : v.containsSym σ = Bool.false) :
    v_k.containsSym σ = Bool.false ∧ v_f.containsSym σ = Bool.false := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨hv, hv⟩
  | @sym _ σ' _ _ hfresh =>
    refine ⟨hv, ?_⟩
    have hne : σ ≠ σ' := fun he => by subst he; exact hfresh hcon
    simp [Val.containsSym, hne]
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hv
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv ⊢
    exact ⟨⟨(iha hv.1).1, (ihb hv.2).1⟩, ⟨(iha hv.1).2, (ihb hv.2).2⟩⟩

private theorem valRewrites_containsSym {pairs : List (Loan × Loan)} {x y : Val}
    (hr : ValRewrites pairs x y) (σ : SymId) : y.containsSym σ = x.containsSym σ := by
  induction hr with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _
  | borrowShr_keep _ _ | borrowRes_keep _ _ | borrowShr_rew _ _ | borrowRes_rew _ _ => rfl
  | pair _ _ iha ihb => simp [Val.containsSym, iha, ihb]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih

theorem extSymCtxPin_reborrow {S_sym_ext S_sym : SymCtx} {Ω_l Ω₁ Ω₃ : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_upd : Loan} {v v_keep v_fresh v_upd : Val}
    {splits : List (Loan × Loan)} {A_new : RegionAbs}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω_l)
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfind_v : Ω_l.findSharedLoanVal? ℓ₀ = some v)
    (hupd : Ω_l.update h_loan (.loanShr ℓ_upd v_upd) = some Ω₁)
    (hupd_sub : v_upd = v_fresh ∨ v_upd = v_keep)
    (hrbv : RbvStRen ((ℓ₀, ℓ₁) :: splits) Ω₁ Ω₃)
    (hprojs_id₃ : Ω₃.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)))
    (hprojs_new : A_new.projs = [])
    (hvals_new : ∀ w ∈ A_new.vals, ∀ σ,
      (∃ B ∈ Ω_l.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω_l.containsValsSym σ → w.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym (Ω₃.pushAbs A_new) := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  have hcon : Ω_l.containsSym σ := .inr ⟨B, hB, by
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩
  have hv_f : v.containsSym σ = Bool.false :=
    Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_findSharedLoanVal? hfind_v hc)
  obtain ⟨hk_f, hf_f⟩ := srv_containsSym_false hpart hcon hv_f
  have hm_id : (B.absId, B.projs) ∈ Ω_l.abs.map (fun A => (A.absId, A.projs)) :=
    List.mem_map_of_mem hB
  rw [← hprojs_id₃] at hm_id
  rcases List.mem_map.mp hm_id with ⟨B', hB', hB'eq⟩
  have hp' : AbsProj.projBorrows σ τ R ∈ B'.projs := (Prod.mk.inj hB'eq).2 ▸ hp
  refine ⟨⟨B', by simp [State.pushAbs, hB'], τ, R, hp'⟩, ?_, fun hc => ?_, hS⟩
  · intro C hC p hpc hpl
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have hmC : (C.absId, C.projs) ∈ Ω₃.abs.map (fun A => (A.absId, A.projs)) :=
        List.mem_map_of_mem hC
      rw [hprojs_id₃] at hmC
      rcases List.mem_map.mp hmC with ⟨C₀, hC₀, hC₀eq⟩
      exact hnopl C₀ hC₀ p ((Prod.mk.inj hC₀eq).2 ▸ hpc) hpl
    · rw [hprojs_new] at hpc; cases hpc
  · have hnv₁ : ¬ Ω₁.containsValsSym σ := fun hc₁ => by
      rcases EnvStateITree.containsValsSym_of_update hupd hc₁ with hwc | hΩc
      · rcases hupd_sub with rfl | rfl
        · simp [Val.containsSym, hf_f] at hwc
        · simp [Val.containsSym, hk_f] at hwc
      · exact hnv hΩc
    apply hnv₁
    rcases hc with ⟨id, w', hg', hcw'⟩ | ⟨C', hC', hcw'⟩
    · have hopt := hrbv.env id
      change rbvOptRel ((ℓ₀, ℓ₁) :: splits) (Ω₁ id) (Ω₃ id) at hopt
      change Ω₃ id = some w' at hg'
      cases hg₁ : Ω₁ id with
      | none => simp [hg₁, hg', rbvOptRel] at hopt
      | some w =>
        simp only [hg₁, hg', rbvOptRel] at hopt
        exact .inl ⟨id, w, hg₁, (valRewrites_containsSym hopt σ).symm.trans hcw'⟩
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC'
      rcases hC' with hC' | rfl
      · obtain ⟨C, hC, _, hvals⟩ := rbv_forall₂_mem_right hrbv.abs C' hC'
        simp only [RegionAbs.containsValsSym, List.any_eq_true] at hcw'
        rcases hcw' with ⟨w', hw', hcw'⟩
        obtain ⟨w, hw, hr⟩ := rbv_forall₂_mem_right hvals w' hw'
        exact .inr ⟨C, hC, List.any_eq_true.mpr ⟨w, hw, (valRewrites_containsSym hr σ).symm.trans hcw'⟩⟩
      · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hcw'
        rcases hcw' with ⟨w, hw, hcw⟩
        exact absurd hcw (by simp [hvals_new w hw σ ⟨B, hB, τ, R, hp⟩ hnv])

end MainGeneral

end LeanDev.LLBCSharp.IrisWP
