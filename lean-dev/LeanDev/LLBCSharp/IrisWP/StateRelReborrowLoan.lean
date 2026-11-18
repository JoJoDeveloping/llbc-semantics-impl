import LeanDev.LLBCSharp.IrisWP.ReborrowPayloadFresh
import LeanDev.LLBCSharp.IrisWP.ReborrowPayloadShift
import LeanDev.LLBCSharp.IrisWP.ReborrowEvalTransport
import LeanDev.LLBCSharp.IrisWP.ReborrowEntryShift
import LeanDev.LLBCSharp.IrisWP.ReborrowAbsRebalance
import LeanDev.LLBCSharp.IrisWP.ReborrowSplitSub

/-!
# General soundness of `Le-Reborrow-SharedLoan` (`StateRelReborrowLoan`)

Soundness of `StateRelHLLC.reborrowSharedLoan` for arbitrary `SharedReborrowVal Ω_l v v_keep v_fresh splits`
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
  | lit _ | borrowShr _ _ => intro ℓ hc; exact .inl hc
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
  | lit _ | borrowShr _ _ => intro ℓ hc; simp [Val.containsLoanShr] at hc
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
  | lit _ | borrowShr _ _ => exact ⟨by simp [Val.allLoansShr], by simp [Val.allLoansShr]⟩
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
theorem rblg_newAbs_entry {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {fA Gk : FracMap} {lsA : List Loan} {ℓ₀ ℓ₁ : Loan} {r : ShrFrac} {v_k : Val}
    {u_s : LLBC.Val} {hv_s : HLLC.Val} {absId : AbsId} {regions : List RegionVar} {τ : Ty}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hback : ρ.lookup? (backVar absId) = some (.lam (tmpVar 0) (.val (.lit .unit))))
    (hlsA : lsA.Nodup) (hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ lsA)
    (hnb : valNoBorrowMutNode v_k = Bool.true) (hm : ValMatchesLLBC L S ρ v_k u_s hv_s)
    (hnd : v_k.allLoansShr.Nodup) (hℓ₀ : ℓ₀ ∉ v_k.allLoansShr)
    (hGk : ∀ ℓ, (Gk ℓ).isSome = Bool.true → ℓ ∈ v_k.allLoansShr)
    (hcbr : ∀ ℓ, (FracMap.add (FracMap.single ℓ₁ (r.addN (embedLoans Gk v_k))) fA ℓ).isSome =
      RegionAbs.containsBorrowShrRes ℓ { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k] })
    (hmut : regionAbsLoanMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k] } = [])
    (hbor : regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k] } = []) :
    TriplesAddrAgree (GF := GF) L S (valShrTriples (.loanShr ℓ₀ v_k)) ∗ shrTokBag L S fA lsA ⊢
      OwnAbsEntry E prog_hllc L S ρ (FracMap.add (FracMap.single ℓ₀ r) Gk)
        (FracMap.add (FracMap.single ℓ₁ (r.addN (embedLoans Gk v_k))) fA)
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k] } := by
  have hnl : RegionAbs.numLoansMut { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k] } = 0 := by
    rw [← regionAbsLoanMutTys_length, hmut]; rfl
  have hnb' : RegionAbs.numBorrowsMut { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k] } = 0 := by
    rw [← regionAbsBorrowMutTys_length, hbor]; rfl
  iintro ⟨#Hag, HA⟩
  dsimp only [OwnAbsEntry, InterpAbs]
  isplitl []
  · iapply (TriplesAddrAgree.mono (R := valShrTriples (.loanShr ℓ₀ v_k)) fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact hT.elim
      · exact hT) $$ Hag
  iexists (.lam (tmpVar 0) (.val (.lit .unit))), []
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
  isplitl []; · ipureintro; exact hcbr
  iintro %loanHVs %hlen
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hnl])
  subst hnil
  iexists []
  isplitl []
  · ipureintro; exact ⟨by rw [hnb']; rfl, fun Ψ => wp_app_toAbsUnitClosure _ _ Ψ⟩
  iintro %ls_in ⟨%hls_in, %hcov_in⟩ _ Hbag _
  icases (shrTokBag_add L S (FracMap.single ℓ₀ r) Gk ls_in).mp $$ Hbag with ⟨H0, HG⟩
  have hmem : ℓ₀ ∈ ls_in := hcov_in ℓ₀ (by
    rw [FracMap.add_apply, mrg_optQpAdd_isSome]; simp [FracMap.single])
  ihave Htok := (shrTokBag_single (GF := GF) hmem hls_in).mp $$ H0
  ihave Htok0 : (∃ (a_pl : PL.Addr) (u_pl : LLBC.Val) (hv' : HLLC.Val), ⌜S ℓ₀ = some (u_pl, hv')⌝ ∗
      shrLoanTokFrac (L ℓ₀) r u_pl ∗ (L ℓ₀ ↦addr a_pl)) $$ [Htok]
  · dsimp only [optShrTok]; iexact Htok
  icases Htok0 with ⟨%a_pl, %u_pl, %hv', %hS', Hshr, #Haddr⟩
  rw [hS₀] at hS'; simp only [Option.some.injEq, Prod.mk.injEq] at hS'
  obtain ⟨rfl, rfl⟩ := hS'
  icases (shrLoanTokFrac_addr_equiv (GF := GF) (a := a_pl)).mp $$ [Hshr] with ⟨_, Hc0⟩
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
  ihave HL := (shrTokBag_eq_bigSepL (GF := GF) (L := L) (S := S) Gk v_k.allLoansShr).mp $$ HG'
  icases (shrValCellsN_embedLoans_equiv (GF := GF) Gk v_k hnb hm) $$ HN with ⟨_, Hmpr⟩
  ihave Hc1 := Hmpr $$ HL
  ihave Hc := (shrValCellsN_add (GF := GF) r.val (embedLoans Gk v_k) a_pl u_s).mpr $$ [Hc0 Hc1]
  · iframe Hc0 Hc1
  have hS₁ : S ℓ₁ = some (u_s, hv_s) := hSℓ.trans hS₀
  ihave #Haddr₁ : L ℓ₁ ↦addr a_pl $$ []
  · rw [hLℓ]; iexact Haddr
  icases optShrTok_cells_equiv (GF := GF) L S ℓ₁ a_pl u_s hv_s (some (r.addN (embedLoans Gk v_k)))
    $$ Haddr₁ %hS₁ with ⟨_, Hmk⟩
  ihave Hc' : shrValCellsN (GF := GF) (optToNFrac (some (r.addN (embedLoans Gk v_k)))) a_pl u_s $$ [Hc]
  · rw [optToNFrac_some, ShrFrac.addN_val]; iexact Hc
  ihave Htok₁ := Hmk $$ Hc'
  icases (rb_bag_deposit ℓ₁ (r.addN (embedLoans Gk v_k)) hlsA hcovA) $$ [Htok₁ HA] with
    ⟨%ls', ⟨%h1, %h2⟩, Hout⟩
  · iframe Htok₁ HA
  imodintro; iexists ls'
  isplitl []; · ipureintro; exact ⟨h1, h2⟩
  isplitl []
  · rw [hbor]; dsimp only [absMutBorrowOutputs]; ipureintro; trivial
  · iexact Hout

/-- Combine two bags into one bag over the merged list. -/
theorem rblg_bag_combine {L : Loan → LLBC.Loan} {S : ShrCtx} {f M : FracMap} {ls ks : List Loan}
    (hls : ls.Nodup) (hks : ks.Nodup) (hcov : ∀ ℓ, (f ℓ).isSome = Bool.true → ℓ ∈ ls)
    (hM : ∀ ℓ, (M ℓ).isSome = Bool.true → ℓ ∈ ks) :
    shrTokBag (GF := GF) L S f ls ∗ shrTokBag L S M ks ⊢
      ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (FracMap.add f M ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗
        shrTokBag L S (FracMap.add f M) ls' := by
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
  iapply (shrTokBag_add L S f M ls').mpr
  isplitl [Hf]
  · iapply (shrTokBag_relist (L := L) (S := S) hls hnd' hcov fun ℓ h => hin ℓ (hcov ℓ h)).mp $$ Hf
  · iapply (shrTokBag_relist (L := L) (S := S) hks hnd' hM fun ℓ h => List.mem_append_left _ (hM ℓ h)).mp $$ HM

/-- Requirement conversion for an abstraction whose node `loan^s ℓ₀ v` became `loan^s ℓ₁ v_f`
    (`ℓ₁` interpreted like `ℓ₀`) while the nested loans of `v_k` moved out: the new `ℓ₁`-token
    `g ℓ₀ + embedLoans M v_k` yields the old `ℓ₀`-token and the tokens `M` of the moved loans. -/
theorem rblg_abs_conv {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {a₀ : PL.Addr} {u_s : LLBC.Val}
    {hv_s : HLLC.Val} (hS₀ : S ℓ₀ = some (u_s, hv_s)) {v_k : Val}
    (hnb : valNoBorrowMutNode v_k = Bool.true) (hm : ValMatchesLLBC L S ρ v_k u_s hv_s)
    (hnd : v_k.allLoansShr.Nodup) (hℓ₀k : ℓ₀ ∉ v_k.allLoansShr) (hℓ₁k : ℓ₁ ∉ v_k.allLoansShr)
    {g g' M : FracMap}
    (hM : ∀ ℓ, M ℓ = if ℓ ∈ v_k.allLoansShr then g ℓ else none)
    (hg'₁ : g' ℓ₁ = optQpAdd (g ℓ₀) (nfracToOpt (embedLoans M v_k)))
    (hg'₀ : g' ℓ₀ = none) (hg₁ : g ℓ₁ = none) (hg'k : ∀ ℓ ∈ v_k.allLoansShr, g' ℓ = none)
    (hg'o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → ℓ ∉ v_k.allLoansShr → g' ℓ = g ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ NodesAddrAgree L a₀ u_s (valShrNodes v_k) ⊢@{IProp GF}
      ∀ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g' ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ -∗
        shrTokBag L S g' ls' ={E}=∗
          ∃ ls, ⌜ls.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls⌝ ∗ shrTokBag L S g ls := by
  iintro ⟨#Haddr, #HN⟩ %ls' ⟨%hls', %hcov'⟩ Hbag
  icases (shrTokBag_extract_opt L S ℓ₁ hls' hcov') $$ Hbag with ⟨Htok₁, Hrest⟩
  have hS₁ : S ℓ₁ = some (u_s, hv_s) := hSℓ.trans hS₀
  ihave #Haddr₁ : L ℓ₁ ↦addr a₀ $$ []
  · rw [hLℓ]; iexact Haddr
  icases optShrTok_cells_equiv (GF := GF) L S ℓ₁ a₀ u_s hv_s (g' ℓ₁) $$ Haddr₁ %hS₁ with ⟨Hc₁, _⟩
  ihave Hc := Hc₁ $$ Htok₁
  rw [hg'₁, optToNFrac_add, optToNFrac_nfracToOpt]
  icases (shrValCellsN_add (GF := GF) (optToNFrac (g ℓ₀)) (embedLoans M v_k) a₀ u_s).mp $$ Hc with ⟨Hc0, HcM⟩
  icases optShrTok_cells_equiv (GF := GF) L S ℓ₀ a₀ u_s hv_s (g ℓ₀) $$ Haddr %hS₀ with ⟨_, Hmk₀⟩
  ihave Htok₀ := Hmk₀ $$ Hc0
  icases (shrValCellsN_embedLoans_equiv (GF := GF) M v_k hnb hm) $$ HN with ⟨Hmp, _⟩
  ihave HL := Hmp $$ HcM
  ihave HMbag := (shrTokBag_eq_bigSepL (GF := GF) (L := L) (S := S) M v_k.allLoansShr).mpr $$ HL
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
  ihave Hrest' : shrTokBag (GF := GF) L S (fun ℓ' => if ℓ' == ℓ₀ then none else g₂ ℓ') ls' $$ [Hrest]
  · rw [hg₂no]; iexact Hrest
  icases (shrTokBag_deposit_opt L S (f := g₂) ℓ₀ hls' hcov₁) $$ [Htok₀ Hrest'] with ⟨⟨%hnd₂, %hcov₂⟩, Hbag₂⟩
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

/-- Node replacement `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` inside an abstraction for a split-free
    `SharedReborrowVal`: the abstraction now requires at `ℓ₁` its old `ℓ₀`-requirement plus the embedded
    requirements of the nested loans of `v_k` that moved out (`rblg_abs_conv`). -/
theorem rblg_abs_node_m1 {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {FR FO : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀)
    (hSℓ : S ℓ₁ = S ℓ₀) {Ω Ω' Ω_s : State} {h : Hole} {v v_k v_f : Val} {a₀ : PL.Addr}
    {u_s : LLBC.Val} {hv_s : HLLC.Val}
    (hpart : SharedReborrowVal Ω_s v v_k v_f []) (hnd_v : v.allLoansShr.Nodup)
    (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hm_k : ValMatchesLLBC L S ρ v_k u_s hv_s)
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some (.loanShr ℓ₀ v))
    (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω'.containsLoanShr ℓ₀) (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₁v : ℓ₁ ∉ v.allLoansShr)
    (hmoved : ∀ ℓ ∈ v_k.allLoansShr, ¬ Ω'.containsLoanShr ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ OwnAbsList (GF := GF) E prog_hllc L S ρ FR FO Ω.abs ⊢
      ∃ FR', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ B ∈ Ω'.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₁ ∧ B₀.containsLoanShr ℓ = Bool.true ∧ FR' B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', ℓ' ∈ v_k.allLoansShr → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR' B.absId ℓ₁ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B₀.absId ℓ' else none) v_k)))))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        OwnAbsList E prog_hllc L S ρ FR' FO Ω'.abs := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  subst hΩ'; subst hBid
  obtain ⟨hlm_v, hbm_v, -, -, hlm_f, hbm_f, -, -, -⟩ := SharedReborrowVal.noMut hpart
  have hty := (SharedReborrowVal.ty_eq hpart).2
  obtain ⟨-, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hk_v : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr := fun ℓ h =>
    (hk_loans ℓ h).resolve_right (by simp)
  have hf_v : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr := fun ℓ h =>
    (hf_loans ℓ h).resolve_right (by simp)
  have hdisj := srv_loans_disjoint hpart hnd_v (by simp) (by simp)
  have hcover := srv_loans_cover hpart
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₁ v_f)
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by simp [activeLoanMutTys, hlm_v, hlm_f]))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by simp [activeBorrowMutTys, hbm_v, hbm_f])
        (by simp [Val.ty, hty]))
  have hbshr : ∀ ℓ, B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ := fun ℓ =>
    list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu
      (by simp [Val.containsBorrowShrRes, (SharedReborrowVal.borrows hpart ℓ).2]))
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hB'₁ : B'.containsLoanShr ℓ₁ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr])⟩
  have hB₀ : B.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr])⟩
  have hkB : ∀ ℓ', ℓ' ∈ v_k.allLoansShr → B.containsLoanShr ℓ' = Bool.true := fun ℓ' hk =>
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rbl_val_cls_of_lookup hvl (by
      simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp (hk_v ℓ' (Val.mem_allLoansShr_iff.mp hk))])⟩
  have hkeep : ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ → ℓ ∉ v_k.allLoansShr →
      B'.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h0 hk
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    by_cases hji : j = idx
    · subst hji
      rw [hidx] at hj; cases hj
      refine List.any_eq_true.mpr ⟨v_r', hmem_set, ?_⟩
      cases hw : (Val.loanShr ℓ₀ v).containsLoanShr ℓ with
      | false => exact val_containsLoanShr_update_keep hvl hvu hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h0
        · rcases hcover ℓ hw with hk' | hf'
          · exact absurd (Val.mem_allLoansShr_iff.mpr hk') hk
          · exact rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr, hf'])
    · refine List.any_eq_true.mpr ⟨z, List.mem_of_getElem? (i := j) ?_, hzc⟩
      simp only [B', List.getElem?_set_ne (Ne.symm hji)]; exact hj
  have hsub' : ∀ ℓ, B'.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ → B.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h1
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
    · exact List.any_eq_true.mpr ⟨z, hz, hzc⟩
    · rw [hz_eq] at hzc
      refine List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, ?_⟩
      cases hw : (Val.loanShr ℓ₁ v_f).containsLoanShr ℓ with
      | false =>
        have hback : v_r'.update (holeToValHole h) (.loanShr ℓ₀ v) = some v_r := by
          rw [Val.update_idem hvu]; exact Val.update_self_of_lookup hvl
        exact val_containsLoanShr_update_keep hlk'' hback hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h1
        · exact rbl_val_cls_of_lookup hvl (by
            simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp (hf_v ℓ hw)])
  have hB'mem : B' ∈ (Ω.updateAbsVals B.absId (B.vals.set idx v_r')).abs := by
    simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B']⟩
  have hk_notB' : ∀ ℓ ∈ v_k.allLoansShr, B'.containsLoanShr ℓ = Bool.false := fun ℓ hk => by
    cases hc : B'.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd (.inr ⟨B', hB'mem, hc⟩) (hmoved ℓ hk)
  have hfix : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → splitRen [] ℓ = ℓ := fun _ _ => rfl
  obtain ⟨hskf, hskk⟩ := SharedReborrowVal.shrSkel hpart (by simp) (by simp)
  have hnb_k := (SharedReborrowVal.noBorrowMutVal hpart).2.1
  have hk_nd : v_k.allLoansShr.Nodup := (srv_images_nodup hpart hnd_v (by simp) (by simp)).1
  have hℓ₀k : ℓ₀ ∉ v_k.allLoansShr := fun hm => hℓ₀v (hk_v ℓ₀ (Val.mem_allLoansShr_iff.mp hm))
  have hℓ₁k : ℓ₁ ∉ v_k.allLoansShr := fun hm => hℓ₁v (hk_v ℓ₁ (Val.mem_allLoansShr_iff.mp hm))
  have hrel_nodes : ∀ ℓ p, valShrNodes v_k ℓ p → NestedShrTriple B.vals ℓ₀ p ℓ := fun ℓ p hn =>
    ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ (.inl ⟨rfl, hskk.1 ℓ p hn⟩)⟩
  iintro ⟨#Haddr, Habs⟩
  icases (OwnAbsList.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntry.extract_dom $$ HB with ⟨HB, %⟨hdomq, _⟩⟩
  icases OwnAbsEntry.addrAgree $$ HB with ⟨#Hag, HB⟩
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L) (S := S) (R := NestedShrTriple B.vals)
      hS₀) $$ [Hag Haddr]
  · iframe Hag Haddr
  ihave #HN := (NodesAddrAgree.transfer (GF := GF) (L := L) (L' := L) (a := a₀) (u := u_s)
      (N := fun ℓ p => NestedShrTriple B.vals ℓ₀ p ℓ) (N' := valShrNodes v_k)
      fun ℓ' p h => ⟨ℓ', hrel_nodes ℓ' p h, rfl⟩) $$ HN0
  have hq₁ : FR B.absId ℓ₁ = none := by
    cases hq : FR B.absId ℓ₁ with
    | none => rfl
    | some _ =>
      exact absurd (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr (hdomq ℓ₁ (by simp [hq]))⟩) hfr₁
  let M : FracMap := fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B.absId ℓ' else none
  let qr' : FracMap := fun ℓ => if ℓ = ℓ₁ then optQpAdd (FR B.absId ℓ₀) (nfracToOpt (embedLoans M v_k))
    else if ℓ = ℓ₀ ∨ ℓ ∈ v_k.allLoansShr then none else FR B.absId ℓ
  have hlshr' : ∀ ℓ, (qr' ℓ).isSome = Bool.true → B'.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h1 : ℓ = ℓ₁
    · subst h1; exact hB'₁
    · by_cases h0k : ℓ = ℓ₀ ∨ ℓ ∈ v_k.allLoansShr
      · simp [qr', h1, h0k] at hs
      · simp only [qr', h1, h0k, ↓reduceIte] at hs
        exact hkeep ℓ (hdomq ℓ hs) (fun h => h0k (.inl h)) (fun h => h0k (.inr h))
  ihave Hconv := rblg_abs_conv (GF := GF) (E := E) (ρ := ρ) hne hLℓ hSℓ hS₀ hnb_k hm_k hk_nd hℓ₀k hℓ₁k
    (g := FR B.absId) (g' := qr') (M := M) (fun ℓ => rfl) (by simp [qr'])
    (by simp [qr', Ne.symm hne]) hq₁ (fun ℓ hk => by
      have h1 : ℓ ≠ ℓ₁ := fun he => hℓ₁k (he ▸ hk)
      simp [qr', h1, hk])
    (fun ℓ h0 h1 hk => by simp [qr', h0, h1, hk]) $$ [Haddr HN]
  · iframe Haddr HN
  have hvr_ne1 : ∀ ℓ, v_r.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    subst he
    exact hfr₁ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
      (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
  have hvf_ne1 : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    subst he; exact hℓ₁v (hf_v ℓ hc)
  have hren : ShrSkelLeR (fun x => if x = ℓ₁ then ℓ₀ else x) v_r' v_r := by
    refine ShrSkelLeR.of_update (fun ℓ hc => by simp [hvr_ne1 ℓ hc]) hvl hvu ⟨fun ℓ p hn => ?_, fun ℓs p ℓ hT => ?_⟩
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · simp only [↓reduceIte]; exact .inl ⟨rfl, rfl⟩
      · simp only [hvf_ne1 ℓ (valShrNodes_containsLoanShr hn), ↓reduceIte]
        exact .inr (hskf.1 ℓ p hn)
    · rcases hT with ⟨rfl, hn⟩ | hT
      · simp only [↓reduceIte, hvf_ne1 ℓ (valShrNodes_containsLoanShr hn)]
        exact .inl ⟨rfl, hskf.1 ℓ p hn⟩
      · obtain ⟨h1, h2⟩ := valShrTriples_containsLoanShr hT
        simp only [hvf_ne1 ℓs h1, hvf_ne1 ℓ h2, ↓reduceIte]
        exact .inr (hskf.2 ℓs p ℓ hT)
  have hLr : ∀ x, L (if x = ℓ₁ then ℓ₀ else x) = L x := fun x => by by_cases hx : x = ℓ₁ <;> simp [hx, hLℓ]
  have hSr : ∀ x, S (if x = ℓ₁ then ℓ₀ else x) = S x := fun x => by by_cases hx : x = ℓ₁ <;> simp [hx, hSℓ]
  ihave HB' := (OwnAbsEntry.precompose_req (A := B) (A' := B') (q_req' := qr') rfl hmut hbor hbshr hlshr'
    (htrip := fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
      · exact ⟨ℓs, ℓ, ⟨z, hz, hT⟩, rfl, rfl, rfl⟩
      · rw [hz_eq] at hT
        exact ⟨_, _, ⟨v_r, List.mem_of_getElem? hidx, hren.2 ℓs p ℓ hT⟩,
          (hLr ℓs).symm, (hLr ℓ).symm, (hSr ℓs).symm⟩))
    $$ Hconv HB
  iexists (fun a => if a == B.absId then qr' else FR a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC]
    · intro C hC ℓ hcl
      simp only [State.updateAbsVals, List.mem_map] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      by_cases hCB : C₀.absId = B.absId
      · have hC₀B : C₀ = B := abs_eq_of_nodup_absId hnd hC₀ hB hCB
        subst hC₀B
        simp only [beq_self_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, ?_⟩
        by_cases h1 : ℓ = ℓ₁
        · subst h1; exact .inr ⟨rfl, hB₀, hkB, by simp [qr', M]⟩
        · have h0 : ℓ ≠ ℓ₀ := by
            rintro rfl
            exact hno₀ (.inr ⟨B', hB'mem, hcl⟩)
          have hk : ℓ ∉ v_k.allLoansShr := fun hk => by rw [hk_notB' ℓ hk] at hcl; cases hcl
          exact .inl ⟨h1, hsub' ℓ hcl h1, by simp [qr', h0, h1, hk]⟩
      · simp only [beq_false_of_ne hCB, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, .inl ⟨fun he => ?_, hcl, rfl⟩⟩
        exact hfr₁ (he ▸ .inr ⟨C₀, hC₀, RegionAbs.containsLoan_of_containsLoanShr hcl⟩)
  isplitl []
  · iapply (TriplesAddrAgree.mono (R := NestedShrTriple B.vals) fun ℓs p ℓ hT =>
      ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ hT⟩) $$ Hag
  · simp only [State.updateAbsVals]
    iapply (OwnAbsList.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
    isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
    iapply (OwnAbsList.congr_fracs (fun C hC => ?_) fun _ _ => rfl) $$ Hrest
    have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
    simp [hne_C]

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

/-- Node replacement `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` inside an abstraction for a general
    `SharedReborrowVal` (stage 1): the abstraction now requires at `ℓ₁` its old `ℓ₀`-requirement plus the
    embedded requirements of the nested loans of `v_k` that moved out (`rblg_abs_conv`); the fresh split
    copies in `v_f` are required at `none`. -/
theorem rblg_abs_node {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {FR FO : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀)
    (hSℓ : S ℓ₁ = S ℓ₀) {Ω Ω' Ω_s : State} {h : Hole} {v v_k v_f : Val} {a₀ : PL.Addr}
    {u_s : LLBC.Val} {hv_s : HLLC.Val}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hm_k : ValMatchesLLBC L S ρ v_k u_s hv_s)
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some (.loanShr ℓ₀ v))
    (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω'.containsLoanShr ℓ₀) (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₁v : ℓ₁ ∉ v.allLoansShr)
    (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd) (hℓ₁sp : ℓ₁ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hmoved : ∀ ℓ ∈ v_k.allLoansShr, ¬ Ω'.containsLoanShr ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ OwnAbsList (GF := GF) E prog_hllc L S ρ FR FO Ω.abs ⊢
      ∃ FR', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ B ∈ Ω'.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₁ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
                FR' B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR' B.absId ℓ₁ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B₀.absId ℓ' else none) v_k)))))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        OwnAbsList E prog_hllc L S ρ FR' FO Ω'.abs := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  subst hΩ'; subst hBid
  obtain ⟨hlm_v, hbm_v, -, -, hlm_f, hbm_f, -, -, -⟩ := SharedReborrowVal.noMut hpart
  have hty := (SharedReborrowVal.ty_eq hpart).2
  obtain ⟨-, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hk_v : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hk_loans
  have hf_v : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hf_loans
  have hdisj := srv_loans_disjoint hpart hnd_v hnd_sp hdisj_sp
  have hcover := srv_loans_cover hpart
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₁ v_f)
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by simp [activeLoanMutTys, hlm_v, hlm_f]))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by simp [activeBorrowMutTys, hbm_v, hbm_f])
        (by simp [Val.ty, hty]))
  have hbshr : ∀ ℓ, B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ := fun ℓ =>
    list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu
      (by simp [Val.containsBorrowShrRes, (SharedReborrowVal.borrows hpart ℓ).2]))
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hB'₁ : B'.containsLoanShr ℓ₁ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr])⟩
  have hB₀ : B.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr])⟩
  have hkeep : ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ → ℓ ∉ v_k.allLoansShr →
      B'.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h0 hk
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    by_cases hji : j = idx
    · subst hji
      rw [hidx] at hj; cases hj
      refine List.any_eq_true.mpr ⟨v_r', hmem_set, ?_⟩
      cases hw : (Val.loanShr ℓ₀ v).containsLoanShr ℓ with
      | false => exact val_containsLoanShr_update_keep hvl hvu hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h0
        · rcases hcover ℓ hw with hk' | hf'
          · exact absurd (Val.mem_allLoansShr_iff.mpr hk') hk
          · exact rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr, hf'])
    · refine List.any_eq_true.mpr ⟨z, List.mem_of_getElem? (i := j) ?_, hzc⟩
      simp only [B', List.getElem?_set_ne (Ne.symm hji)]; exact hj
  have hsub' : ∀ ℓ, B'.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ → ℓ ∉ splits.map Prod.snd →
      B.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h1 hns
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
    · exact List.any_eq_true.mpr ⟨z, hz, hzc⟩
    · rw [hz_eq] at hzc
      refine List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, ?_⟩
      cases hw : (Val.loanShr ℓ₁ v_f).containsLoanShr ℓ with
      | false =>
        have hback : v_r'.update (holeToValHole h) (.loanShr ℓ₀ v) = some v_r := by
          rw [Val.update_idem hvu]; exact Val.update_self_of_lookup hvl
        exact val_containsLoanShr_update_keep hlk'' hback hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h1
        · exact rbl_val_cls_of_lookup hvl (by
            simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp ((hf_v ℓ hw).resolve_right hns)])
  have hB'mem : B' ∈ (Ω.updateAbsVals B.absId (B.vals.set idx v_r')).abs := by
    simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B']⟩
  have hk_notB' : ∀ ℓ ∈ v_k.allLoansShr, B'.containsLoanShr ℓ = Bool.false := fun ℓ hk => by
    cases hc : B'.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd (.inr ⟨B', hB'mem, hc⟩) (hmoved ℓ hk)
  obtain ⟨hskf, hskk⟩ := SharedReborrowVal.shrSkel hpart hnd_sp hdisj_sp
  have hnb_k := (SharedReborrowVal.noBorrowMutVal hpart).2.1
  have hk_nd : v_k.allLoansShr.Nodup := (srv_images_nodup hpart hnd_v hnd_sp hdisj_sp).1
  have hℓ₀k : ℓ₀ ∉ v_k.allLoansShr := fun hm => (hk_v ℓ₀ (Val.mem_allLoansShr_iff.mp hm)).elim hℓ₀v hℓ₀sp
  have hℓ₁k : ℓ₁ ∉ v_k.allLoansShr := fun hm => (hk_v ℓ₁ (Val.mem_allLoansShr_iff.mp hm)).elim hℓ₁v hℓ₁sp
  have hrel_nodes : ∀ ℓ p, valShrNodes v_k ℓ p → NestedShrTriple B.vals ℓ₀ p (splitRen splits ℓ) :=
    fun ℓ p hn =>
    ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ (.inl ⟨rfl, hskk.1 ℓ p hn⟩)⟩
  iintro ⟨#Haddr, Habs⟩
  icases (OwnAbsList.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntry.extract_dom $$ HB with ⟨HB, %⟨hdomq, _⟩⟩
  icases OwnAbsEntry.addrAgree $$ HB with ⟨#Hag, HB⟩
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L) (S := S) (R := NestedShrTriple B.vals)
      hS₀) $$ [Hag Haddr]
  · iframe Hag Haddr
  ihave #HN := (NodesAddrAgree.transfer (GF := GF) (L := L) (L' := L) (a := a₀) (u := u_s)
      (N := fun ℓ p => NestedShrTriple B.vals ℓ₀ p ℓ) (N' := valShrNodes v_k)
      fun ℓ' p h => ⟨splitRen splits ℓ', hrel_nodes ℓ' p h, (rblg_L_origSplit hLs ℓ').symm⟩) $$ HN0
  have hq₁ : FR B.absId ℓ₁ = none := by
    cases hq : FR B.absId ℓ₁ with
    | none => rfl
    | some _ =>
      exact absurd (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr (hdomq ℓ₁ (by simp [hq]))⟩) hfr₁
  let M : FracMap := fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B.absId ℓ' else none
  let qr' : FracMap := fun ℓ => if ℓ = ℓ₁ then optQpAdd (FR B.absId ℓ₀) (nfracToOpt (embedLoans M v_k))
    else if ℓ = ℓ₀ ∨ ℓ ∈ v_k.allLoansShr then none else FR B.absId ℓ
  have hlshr' : ∀ ℓ, (qr' ℓ).isSome = Bool.true → B'.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h1 : ℓ = ℓ₁
    · subst h1; exact hB'₁
    · by_cases h0k : ℓ = ℓ₀ ∨ ℓ ∈ v_k.allLoansShr
      · simp [qr', h1, h0k] at hs
      · simp only [qr', h1, h0k, ↓reduceIte] at hs
        exact hkeep ℓ (hdomq ℓ hs) (fun h => h0k (.inl h)) (fun h => h0k (.inr h))
  ihave Hconv := rblg_abs_conv (GF := GF) (E := E) (ρ := ρ) hne hLℓ hSℓ hS₀ hnb_k hm_k hk_nd hℓ₀k hℓ₁k
    (g := FR B.absId) (g' := qr') (M := M) (fun ℓ => rfl) (by simp [qr'])
    (by simp [qr', Ne.symm hne]) hq₁ (fun ℓ hk => by
      have h1 : ℓ ≠ ℓ₁ := fun he => hℓ₁k (he ▸ hk)
      simp [qr', h1, hk])
    (fun ℓ h0 h1 hk => by simp [qr', h0, h1, hk]) $$ [Haddr HN]
  · iframe Haddr HN
  have hvr_ne1 : ∀ ℓ, v_r.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    subst he
    exact hfr₁ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
      (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
  have hvf_ne1 : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    subst he; exact (hf_v ℓ hc).elim hℓ₁v hℓ₁sp
  have hvr_nsp : ∀ ℓ, v_r.containsLoanShr ℓ = Bool.true → ℓ ∉ splits.map Prod.snd := fun ℓ hc hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact hfr_sp p hp (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
      (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
  have hren : ShrSkelLeR (fun x => if x = ℓ₁ then ℓ₀ else splitRen splits x) v_r' v_r := by
    refine ShrSkelLeR.of_update (fun ℓ hc => by
        simp [hvr_ne1 ℓ hc, origSplit_eq_self_of_not_mem (hvr_nsp ℓ hc)]) hvl hvu
      ⟨fun ℓ p hn => ?_, fun ℓs p ℓ hT => ?_⟩
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · simp only [↓reduceIte]; exact .inl ⟨rfl, rfl⟩
      · simp only [hvf_ne1 ℓ (valShrNodes_containsLoanShr hn), ↓reduceIte]
        exact .inr (hskf.1 ℓ p hn)
    · rcases hT with ⟨rfl, hn⟩ | hT
      · simp only [↓reduceIte, hvf_ne1 ℓ (valShrNodes_containsLoanShr hn)]
        exact .inl ⟨rfl, hskf.1 ℓ p hn⟩
      · obtain ⟨h1, h2⟩ := valShrTriples_containsLoanShr hT
        simp only [hvf_ne1 ℓs h1, hvf_ne1 ℓ h2, ↓reduceIte]
        exact .inr (hskf.2 ℓs p ℓ hT)
  have hLr : ∀ x, L (if x = ℓ₁ then ℓ₀ else splitRen splits x) = L x := fun x => by
    by_cases hx : x = ℓ₁
    · simp [hx, hLℓ]
    · simp only [hx, ↓reduceIte]; exact rblg_L_origSplit hLs x
  have hSr : ∀ x, S (if x = ℓ₁ then ℓ₀ else splitRen splits x) = S x := fun x => by
    by_cases hx : x = ℓ₁
    · simp [hx, hSℓ]
    · simp only [hx, ↓reduceIte]; exact rblg_L_origSplit hSs x
  ihave HB' := (OwnAbsEntry.precompose_req (A := B) (A' := B') (q_req' := qr') rfl hmut hbor hbshr hlshr'
    (htrip := fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
      · exact ⟨ℓs, ℓ, ⟨z, hz, hT⟩, rfl, rfl, rfl⟩
      · rw [hz_eq] at hT
        exact ⟨_, _, ⟨v_r, List.mem_of_getElem? hidx, hren.2 ℓs p ℓ hT⟩,
          (hLr ℓs).symm, (hLr ℓ).symm, (hSr ℓs).symm⟩))
    $$ Hconv HB
  iexists (fun a => if a == B.absId then qr' else FR a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC]
    · intro C hC ℓ hcl
      simp only [State.updateAbsVals, List.mem_map] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      by_cases hCB : C₀.absId = B.absId
      · have hC₀B : C₀ = B := abs_eq_of_nodup_absId hnd hC₀ hB hCB
        subst hC₀B
        simp only [beq_self_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, ?_⟩
        by_cases h1 : ℓ = ℓ₁
        · subst h1; exact .inr ⟨rfl, hB₀, hdomq, by simp [qr', M]⟩
        · have h0 : ℓ ≠ ℓ₀ := by
            rintro rfl
            exact hno₀ (.inr ⟨B', hB'mem, hcl⟩)
          have hk : ℓ ∉ v_k.allLoansShr := fun hk => by rw [hk_notB' ℓ hk] at hcl; cases hcl
          refine .inl ⟨h1, ?_, by simp [qr', h0, h1, hk]⟩
          by_cases hs : ℓ ∈ splits.map Prod.snd
          · exact .inr hs
          · exact .inl (hsub' ℓ hcl h1 hs)
      · simp only [beq_false_of_ne hCB, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, .inl ⟨fun he => ?_, .inl hcl, rfl⟩⟩
        exact hfr₁ (he ▸ .inr ⟨C₀, hC₀, RegionAbs.containsLoan_of_containsLoanShr hcl⟩)
  isplitl []
  · iapply (TriplesAddrAgree.mono (R := NestedShrTriple B.vals) fun ℓs p ℓ hT =>
      ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ hT⟩) $$ Hag
  · simp only [State.updateAbsVals]
    iapply (OwnAbsList.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
    isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
    iapply (OwnAbsList.congr_fracs (fun C hC => ?_) fun _ _ => rfl) $$ Hrest
    have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
    simp [hne_C]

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
    value (`llbcInv_update_inside_loanShr`), and `ℓ₁` issues `q_out₀ + embedLoans (movedOnly ..) v_k`. -/
theorem rblg_entry_node {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E) {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v_r v_r' v v_k v_f : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan}
    {Ω_s : State} {splits : List (Loan × Loan)} {u_s : LLBC.Val} {hv_s : HLLC.Val}
    (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hbound : SrvBound ρ v_f hv_s) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hlook : v_r.lookup vh = some (.loanShr ℓ₀ v)) (hupd : v_r.update vh (.loanShr ℓ₁ v_f) = some v_r')
    (hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1) (G : FracMap) (hG : ∀ ℓ ∈ v.allLoansShr, LE id ℓ = G ℓ) :
    LLBC.Iris.LLBCInv ∗ OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id v_r ={E}=∗
      ∃ (q : PosFrac) (c fl' : FracMap) (a₀ : PL.Addr),
        ⌜LE id ℓ₀ = some q.toShrFrac ∧
         (∀ ℓ, fl' ℓ = if v_f.containsLoanShr ℓ = Bool.true then G (splitRen splits ℓ) else none) ∧
         (∀ ℓ, (c ℓ).isSome = Bool.true → (Val.loanShr ℓ₀ v).countLoanShr ℓ < v_r.countLoanShr ℓ) ∧
         (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ∉ v.allLoansShr → LE id ℓ = c ℓ)⌝ ∗
        (L ℓ₀ ↦addr a₀) ∗ TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        OwnIdEntry L S ρ uMap bMap FE
          (fun id' => if id' == id then FracMap.add (FracMap.add (FracMap.single ℓ₁
            (q.addNFrac (embedLoans (movedOnly v_f splits G) v_k)).toShrFrac) fl') c else LE id') id v_r' := by
  obtain ⟨hℓ₀v, hcnt'⟩ := rblg_node_counts hlook hcnt
  iintro ⟨#Hinv, Hid⟩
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
    ihave Hw : OwnValLoanFrac (GF := GF) L S ρ fb_u
        (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl')
        (.loanShr ℓ₁ v_f) (.loanShr (L ℓ₁) u') hv_s $$ [Haddr Hpay']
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
      rw [hllcValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    subst hhe
    rw [hul] at hvl
    have hvl'' : v_llbc.update (toLLBCValHole vh) (.loanShr (L ℓ₀) u') = some v_llbc' := by
      rw [← hLℓ]; exact hvl'
    ihave Hpt' : |={E}=> optPointsToLoc (GF := GF) (idRtLoc? uMap bMap id) v_llbc' $$ [Hpt]
    · cases idRtLoc? uMap bMap id with
      | none => dsimp only [optPointsToLoc]; imodintro; ipureintro; trivial
      | some loc =>
        dsimp only [optPointsToLoc]
        iapply (LLBC.Iris.llbcInv_update_inside_loanShr hsub hvl hvl'' (hllbc' hllbc_in) hsz) $$ Hinv Hpt
    imod Hpt'
    imodintro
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
    ihave Hw : OwnShrPayload (GF := GF) L S ρ q_u a_u fb_u
        (FracMap.add (FracMap.single ℓ₁ (q_out.addNFrac D).toShrFrac) fl')
        (.loanShr ℓ₁ v_f) (.loanShr (L ℓ₁) u') hv_s $$ [Haddr Hpay']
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
    ihave Hpt' : |={E}=> optPointsToLoc (GF := GF) (idRtLoc? uMap bMap id) v_llbc' $$ [Hpt]
    · cases idRtLoc? uMap bMap id with
      | none => dsimp only [optPointsToLoc]; imodintro; ipureintro; trivial
      | some loc =>
        dsimp only [optPointsToLoc]
        iapply (LLBC.Iris.llbcInv_update_inside_loanShr hsub hvl hvl'' (hllbc' hllbc_in) hsz) $$ Hinv Hpt
    imod Hpt'
    imodintro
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
theorem rblg_env_loanFrac_dom {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {env : Env} :
    ([∗map] id ↦ w ∈ env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w) ⊢
      ([∗map] id ↦ w ∈ env, OwnIdEntry L S ρ uMap bMap FE LE id w) ∗
      ⌜∀ id w, Iris.Std.PartialMap.get? (M := StateF) env id = some w →
        ∀ ℓ, (LE id ℓ).isSome = w.containsLoanShr ℓ⌝ := by
  have hmono : ∀ {id w}, Iris.Std.PartialMap.get? (M := StateF) env id = some w →
      OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w ⊢
        OwnIdEntry L S ρ uMap bMap FE LE id w ∗ ⌜∀ ℓ, (LE id ℓ).isSome = w.containsLoanShr ℓ⌝ := by
    intro id w _
    have h : OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w ⊢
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

/-- Node update `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` (split-free `SharedReborrowVal`) at an environment or an
    abstraction hole: `ℓ₁` gains exactly `embedLoans Gk v_k` (environment) resp. at most that much over the
    old `ℓ₀`-requirement (abstraction); every other surviving loan keeps its fraction. -/
theorem rblg_node_update_m1 {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E) {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {FR FO : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω₁ Ω_s : State} {h : Hole} {v v_k v_f : Val} {u_s : LLBC.Val} {hv_s : HLLC.Val} {a₀ : PL.Addr}
    (hpart : SharedReborrowVal Ω_s v v_k v_f []) (hnd_v : v.allLoansShr.Nodup)
    (hbound : SrvBound ρ v_f hv_s) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hm_k : ValMatchesLLBC L S ρ v_k u_s hv_s)
    (hlook : Ω.lookup h = some (.loanShr ℓ₀ v)) (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω₁)
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω₁.containsLoanShr ℓ₀) (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₁v : ℓ₁ ∉ v.allLoansShr)
    (hu : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω) (Gk : FracMap)
    (hGk_e : ∀ ℓ ∈ v_k.allLoansShr, (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      foldEnvFrac Ω.env LE ℓ = Gk ℓ)
    (hGk_a : ∀ B ∈ Ω.abs, ∀ ℓ ∈ v_k.allLoansShr, B.containsLoanShr ℓ = Bool.true →
      optQpLe (FR B.absId ℓ) (Gk ℓ)) :
    LLBC.Iris.LLBCInv ∗ (L ℓ₀ ↦addr a₀) ∗
      ([∗map] id ↦ w ∈ Ω.env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w) ∗
      OwnAbsList E prog_hllc L S ρ FR FO Ω.abs ={E}=∗
    ∃ LE₁ FR₁, ⌜Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
        (∀ ℓ, (∃ id w, Ω₁ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
          (ℓ ≠ ℓ₁ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) ∧
            foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE ℓ) ∨
          (ℓ = ℓ₁ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ₀ = Bool.true) ∧
            foldEnvFrac Ω₁.env LE₁ ℓ₁ =
              optQpAdd (foldEnvFrac Ω.env LE ℓ₀) (nfracToOpt (embedLoans Gk v_k)))) ∧
        (∀ B ∈ Ω₁.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
          ((ℓ ≠ ℓ₁ ∧ B₀.containsLoanShr ℓ = Bool.true ∧ FR₁ B.absId ℓ = FR B₀.absId ℓ) ∨
           (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
             optQpLe (FR₁ B.absId ℓ₁) (optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans Gk v_k))))))⌝ ∗
      TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
      ([∗map] id ↦ w ∈ Ω₁.env, OwnIdEntry L S ρ uMap bMap FE LE₁ id w) ∗
      OwnAbsList E prog_hllc L S ρ FR₁ FO Ω₁.abs := by
  have huniq : h.UniqueAbsIn Ω := State.AllUniqueAbs.uniqueAbsIn hnd h
  obtain ⟨-, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hf_v : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr := fun ℓ h =>
    (hf_loans ℓ h).resolve_right (by simp)
  have hk_v : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr := fun ℓ h =>
    (hk_loans ℓ h).resolve_right (by simp)
  have hdisj := srv_loans_disjoint hpart hnd_v (by simp) (by simp)
  have hfr : ∀ ℓ, Ω.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfr₁ (he ▸ h)
  have hvf₁ : v_f.containsLoanShr ℓ₁ = Bool.false := by
    cases hc : v_f.containsLoanShr ℓ₁
    · rfl
    · exact absurd (hf_v ℓ₁ hc) hℓ₁v
  have hpos : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hmoved : ∀ ℓ ∈ v.allLoansShr, v_f.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnf => rblg_zero_of_update (hu ℓ) hlook hupd huniq (hpos ℓ hm) (by
      have hne1 : ℓ ≠ ℓ₁ := fun he => hℓ₁v (he ▸ hm)
      have : ¬ 1 ≤ v_f.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
      simp only [Val.countLoanShr, beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id_r, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ₁
    have hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => (hu ℓ).1 id_r v_r hget
    obtain ⟨-, hcnt'⟩ := rblg_node_counts hvl hcnt
    have hr_cont : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → v_r.containsLoanShr ℓ = Bool.true := fun ℓ hℓ =>
      rbl_val_cls_of_lookup hvl (by
        rcases hℓ with rfl | hm
        · simp [Val.containsLoanShr]
        · simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])
    have hother : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → ∀ id w, id ≠ id_r → Ω id = some w →
        w.containsLoanShr ℓ = Bool.false := fun ℓ hℓ id w hne' hg => by
      have h1 : 1 ≤ v_r.countLoanShr ℓ := (Val.containsLoanShr_iff_countLoanShr_pos).mp (hr_cont ℓ hℓ)
      have h2 := (hu ℓ).2.1 id_r id v_r w (Ne.symm hne') hget hg h1
      cases hc : w.containsLoanShr ℓ
      · rfl
      · have := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc; omega
    iintro ⟨#Hinv, #Haddr, Henv, Habs⟩
    icases (rblg_env_loanFrac_dom (GF := GF) (env := Ω.env)) $$ Henv with ⟨Henv, %hdom⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    ihave Hres := (rblg_entry_node (GF := GF) hsub hLℓ hSℓ (splits := []) (fun _ h => by simp at h)
      (fun _ h => by simp at h) hpart hnd_v (by simp) (fun _ h => by simp at h) hbound hS₀ hvl hvu hcnt
      (LE id_r) (fun _ _ => rfl)) $$ [Hinv Hid]
    · isplitl []; · iexact Hinv
      iexact Hid
    imod Hres
    icases Hres with ⟨%q, %c, %fl', %a₀', ⟨%hLE₀, %hfl', %hc, %hc_o⟩, _, #Hag, Hid'⟩
    let new : FracMap := FracMap.add (FracMap.add (FracMap.single ℓ₁
      (q.addNFrac (embedLoans (movedOnly v_f [] (LE id_r)) v_k)).toShrFrac) fl') c
    ihave Henv₁ : [∗map] id ↦ w ∈ (Ω.set id_r v_r').env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE
        (fun id' => if id' == id_r then new else LE id') id w $$ [Hid' Hrest]
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
      isplitl [Hid']; · iexact Hid'
      iapply (BI.BigSepM.bigSepM_mono fun {id' w''} hdel => ?_) $$ Hrest
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
      · cases hdel
      · rename_i hne_id
        have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
        exact OwnIdEntry.congr_frac rfl (by simp [beq_false_of_ne hne'])
    have hset := foldEnvFrac_set_of_some LE new (w := v_r') hget
    simp only at hset
    have hdel := foldEnvFrac_delete LE hget
    have hR : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr ∨ ℓ = ℓ₁) →
        foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ = none := fun ℓ hℓ =>
      foldEnvFrac_eq_none_of_forall fun id w hg => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg; split at hg
        · cases hg
        · rename_i hne_id
          have hne' : id ≠ id_r := fun he => hne_id (by subst he; rfl)
          have hd := hdom id w hg ℓ
          have hwc : w.containsLoanShr ℓ = Bool.false := by
            rcases hℓ with h0 | hm | h1
            · exact hother ℓ (.inl h0) id w hne' hg
            · exact hother ℓ (.inr hm) id w hne' hg
            · subst h1
              cases hc' : w.containsLoanShr ℓ
              · rfl
              · exact absurd rfl (hfr ℓ (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc'⟩))
          rw [hwc] at hd
          cases hl : LE id ℓ
          · rfl
          · rw [hl] at hd; cases hd
    have hLEr₁ : LE id_r ℓ₁ = none := by
      have hd := hdom id_r v_r hget ℓ₁
      have hwc : v_r.containsLoanShr ℓ₁ = Bool.false := by
        cases hc' : v_r.containsLoanShr ℓ₁
        · rfl
        · exact absurd rfl (hfr ℓ₁ (.inl ⟨id_r, v_r, hget, Val.containsLoan_of_containsLoanShr hc'⟩))
      rw [hwc] at hd
      cases hl : LE id_r ℓ₁
      · rfl
      · rw [hl] at hd; cases hd
    have hc_none : ∀ ℓ ∈ v.allLoansShr, c ℓ = none := fun ℓ hm => by
      cases hcl : c ℓ with
      | none => rfl
      | some _ => exact absurd (hc ℓ (by simp [hcl])) (hcnt' ℓ (.inr hm))
    have hD : embedLoans (movedOnly v_f [] (LE id_r)) v_k = embedLoans Gk v_k := embedLoans_congr fun ℓ hk => by
      simp only [movedOnly, hdisj ℓ hk, List.map_nil, List.not_mem_nil, or_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [← hGk_e ℓ (Val.mem_allLoansShr_iff.mpr hk) ⟨id_r, v_r, hget, hr_cont ℓ (.inr (hk_v ℓ hk))⟩, hdel,
        FracMap.add_apply,
        hR ℓ (.inr (.inl (hk_v ℓ hk))), optQpAdd_none_right]
    have hfold₁ : ∀ ℓ, foldEnvFrac (Ω.set id_r v_r').env (fun id' => if id' == id_r then new else LE id') ℓ =
        optQpAdd (new ℓ) (foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ) :=
      fun ℓ => by dsimp only [State.set]; rw [hset]; rfl
    imodintro
    iexists (fun id' => if id' == id_r then new else LE id'), FR
    isplitl []
    · ipureintro
      refine ⟨rfl, fun ℓ ⟨id, w, hg, hcw⟩ => ?_, fun B hB ℓ hcl => ?_⟩
      · have hcl₁ : (Ω.set id_r v_r').containsLoanShr ℓ := .inl ⟨id, w, hg, hcw⟩
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hno₀ (he ▸ hcl₁)
        by_cases h1 : ℓ = ℓ₁
        · subst h1
          refine .inr ⟨rfl, ⟨id_r, v_r, hget, hr_cont ℓ₀ (.inl rfl)⟩, ?_⟩
          rw [hfold₁, hR ℓ (.inr (.inr rfl)), hdel, FracMap.add_apply, hR ℓ₀ (.inl rfl), hLE₀]
          simp only [new, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte, hfl', hvf₁,
            Bool.false_eq_true, optQpAdd_none_right, ← hc_o ℓ hne hℓ₁v, hLEr₁, hD]
          exact rblg_some_addNFrac q _
        · refine .inl ⟨h1, ?_, ?_⟩
          · by_cases hid : id = id_r
            · subst hid
              rw [State.set_self] at hg; cases hg
              rcases rblg_cls_of_update hvl hvu hcw with hw | hw
              · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                rcases hw with hw | hw
                · exact absurd hw h1
                · exact ⟨id, v_r, hget, hr_cont ℓ (.inr (hf_v ℓ hw))⟩
              · exact ⟨id, v_r, hget, hw⟩
            · rw [State.set_ne Ω v_r' hid] at hg; exact ⟨id, w, hg, hcw⟩
          · rw [hfold₁, hdel, FracMap.add_apply]
            congr 1
            simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h1, ↓reduceIte,
              optQpAdd_none_left, hfl']
            cases hvf : v_f.containsLoanShr ℓ
            · have hnv : ℓ ∉ v.allLoansShr := fun hm => hmoved ℓ hm hvf hcl₁
              simp only [Bool.false_eq_true, ↓reduceIte, optQpAdd_none_left]
              exact (hc_o ℓ hℓ0 hnv).symm
            · simp only [↓reduceIte, hc_none ℓ (hf_v ℓ hvf), optQpAdd_none_right]; rfl
      · exact ⟨B, hB, rfl, .inl ⟨fun he => hfr ℓ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hcl⟩) he,
          hcl, rfl⟩⟩
    isplitl []; · iexact Hag
    isplitl [Henv₁]; · iexact Henv₁
    · dsimp only [State.set]; iexact Habs
  | true =>
    have hmk : ∀ ℓ ∈ v_k.allLoansShr, ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm =>
      hmoved ℓ (hk_v ℓ (Val.mem_allLoansShr_iff.mp hm)) (hdisj ℓ (Val.mem_allLoansShr_iff.mp hm))
    iintro ⟨#Hinv, #Haddr, Henv, Habs⟩
    icases (rblg_abs_node_m1 (E := E) (prog_hllc := prog_hllc) (ρ := ρ) (FR := FR) (FO := FO) hne hLℓ hSℓ
      hpart hnd_v hS₀ hm_k hia hlook hupd hnd hfr₁ hno₀ hℓ₀v hℓ₁v hmk) $$ [Haddr Habs] with
      ⟨%FR₁, ⟨%henv, %hids, %hNA⟩, #Hag, Habs₁⟩
    · isplitl []; · iexact Haddr
      iexact Habs
    imodintro
    iexists LE, FR₁
    isplitl []
    · ipureintro
      refine ⟨hids, fun ℓ ⟨id, w, hg, hc⟩ => ?_, fun B hB ℓ hcl => ?_⟩
      · have hg' : Ω id = some w := by
          change Iris.Std.PartialMap.get? (M := StateF) Ω₁.env id = some w at hg
          rw [henv] at hg; exact hg
        exact .inl ⟨fun he => hfr ℓ (.inl ⟨id, w, hg', Val.containsLoan_of_containsLoanShr hc⟩) he,
          ⟨id, w, hg', hc⟩, by rw [henv]⟩
      · obtain ⟨B₀, hB₀, hid, hcase⟩ := hNA B hB ℓ hcl
        refine ⟨B₀, hB₀, hid, ?_⟩
        rcases hcase with h' | ⟨rfl, hc₀, hkB, hfr₁'⟩
        · exact .inl h'
        · refine .inr ⟨rfl, hc₀, ?_⟩
          rw [hfr₁']
          exact rblg_optQpLe_addN (embedLoans_mono fun ℓ' hk => by
            have hm := Val.mem_allLoansShr_iff.mpr hk
            simp only [hm, ↓reduceIte]
            exact hGk_a B₀ hB₀ ℓ' hm (hkB ℓ' hm))
    isplitl []; · iexact Hag
    rw [henv]; iframe Henv Habs₁

/-- Stage 1 of a general shared-loan reborrow: node update `loan^s ℓ₀ v ↦ loan^s ℓ₁ v_f` at an environment
    or an abstraction hole. In the environment case `ℓ₁` gains exactly `embedLoans Gk v_k` (`Gk` = moved
    loans only) and the fresh split copies issue the fraction of their source; in the abstraction case the
    requirement at `ℓ₁` is the old `ℓ₀`-requirement plus the embedded requirements of `v_k`. -/
theorem rblg_node_update {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E) {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {FR FO : AbsId → FracMap} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω₁ Ω_s : State} {h : Hole} {v v_k v_f : Val} {u_s : LLBC.Val} {hv_s : HLLC.Val} {a₀ : PL.Addr}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hbound : SrvBound ρ v_f hv_s) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hm_k : ValMatchesLLBC L S ρ v_k u_s hv_s)
    (hlook : Ω.lookup h = some (.loanShr ℓ₀ v)) (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω₁)
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω₁.containsLoanShr ℓ₀) (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₁v : ℓ₁ ∉ v.allLoansShr)
    (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd) (hℓ₁sp : ℓ₁ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hu : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω) (Gk : FracMap)
    (hGk_sp : ∀ ℓ, ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd → Gk ℓ = none)
    (hGk_e : ∀ ℓ ∈ v_k.allLoansShr, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
      (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) → foldEnvFrac Ω.env LE ℓ = Gk ℓ) :
    LLBC.Iris.LLBCInv ∗ (L ℓ₀ ↦addr a₀) ∗
      ([∗map] id ↦ w ∈ Ω.env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w) ∗
      OwnAbsList E prog_hllc L S ρ FR FO Ω.abs ={E}=∗
    ∃ LE₁ FR₁, ⌜Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
        (∀ ℓ, (∃ id w, Ω₁ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
          (ℓ ≠ ℓ₁ ∧ ℓ ∉ splits.map Prod.snd ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) ∧
            foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE ℓ) ∨
          (ℓ = ℓ₁ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ₀ = Bool.true) ∧
            foldEnvFrac Ω₁.env LE₁ ℓ₁ =
              optQpAdd (foldEnvFrac Ω.env LE ℓ₀) (nfracToOpt (embedLoans Gk v_k))) ∨
          (ℓ ∈ splits.map Prod.snd ∧
            (∃ id w, Ω id = some w ∧ w.containsLoanShr (splitRen splits ℓ) = Bool.true) ∧
            foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))) ∧
        (∀ B ∈ Ω₁.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
          ((ℓ ≠ ℓ₁ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
              FR₁ B.absId ℓ = FR B₀.absId ℓ) ∨
           (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
             (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
             FR₁ B.absId ℓ₁ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
               (fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B₀.absId ℓ' else none) v_k))))) ∧
        (h.insideAbs = Bool.false → ∃ id_r v_r' vh, Ω₁ id_r = some v_r' ∧
          v_r'.lookup vh = some (.loanShr ℓ₁ v_f) ∧ FR₁ = FR ∧
          ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true →
            LE₁ id_r ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))⌝ ∗
      TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
      ([∗map] id ↦ w ∈ Ω₁.env, OwnIdEntry L S ρ uMap bMap FE LE₁ id w) ∗
      OwnAbsList E prog_hllc L S ρ FR₁ FO Ω₁.abs := by
  have huniq : h.UniqueAbsIn Ω := State.AllUniqueAbs.uniqueAbsIn hnd h
  obtain ⟨hsp_char, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hf_v : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hf_loans
  have hk_v : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hk_loans
  have hdisj := srv_loans_disjoint hpart hnd_v hnd_sp hdisj_sp
  have hfr : ∀ ℓ, Ω.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfr₁ (he ▸ h)
  have hfr_sp' : ∀ ℓ, ℓ ∈ splits.map Prod.snd → ¬ Ω.containsLoan ℓ := fun ℓ hm hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hfr_sp p hp hc
  have hsrc : ∀ ℓ, ℓ ∈ splits.map Prod.snd → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    rw [show splitRen splits p.2 = p.1 from origSplit_eq_of_mem hnd_sp hp]; exact (hsp_char p hp).1
  have hren_v : ∀ ℓ, ℓ ∈ v.allLoansShr → splitRen splits ℓ = ℓ := fun ℓ hm =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
  have hvf₁ : v_f.containsLoanShr ℓ₁ = Bool.false := by
    cases hc : v_f.containsLoanShr ℓ₁
    · rfl
    · exact False.elim ((hf_v ℓ₁ hc).elim hℓ₁v hℓ₁sp)
  have hpos : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hz_vf : ∀ ℓ, ℓ ≠ ℓ₁ → v_f.containsLoanShr ℓ = Bool.false → (Val.loanShr ℓ₁ v_f).countLoanShr ℓ = 0 :=
    fun ℓ hne1 hnf => by
      have : ¬ 1 ≤ v_f.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
      simp only [Val.countLoanShr, beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hmoved : ∀ ℓ ∈ v.allLoansShr, v_f.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnf => rblg_zero_of_update (hu ℓ) hlook hupd huniq (hpos ℓ hm)
      (hz_vf ℓ (fun he => hℓ₁v (he ▸ hm)) hnf)
  have hmoved_sp : ∀ ℓ ∈ splits.map Prod.snd, v_f.containsLoanShr ℓ = Bool.false →
      ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm hnf => by
    have hz : IsZeroOf (Val.countLoanShr ℓ) Ω := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfr_sp' ℓ hm (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hz hlook
      hupd huniq ?_)
    rw [hz_vf ℓ (fun he => hℓ₁sp (he ▸ hm)) hnf]; exact Nat.zero_le _
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id_r, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ₁
    have hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => (hu ℓ).1 id_r v_r hget
    obtain ⟨-, hcnt'⟩ := rblg_node_counts hvl hcnt
    obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₁ v_f)
    rw [hvu] at hupd''; cases hupd''
    have hr_cont : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → v_r.containsLoanShr ℓ = Bool.true := fun ℓ hℓ =>
      rbl_val_cls_of_lookup hvl (by
        rcases hℓ with rfl | hm
        · simp [Val.containsLoanShr]
        · simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])
    have hother : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → ∀ id w, id ≠ id_r → Ω id = some w →
        w.containsLoanShr ℓ = Bool.false := fun ℓ hℓ id w hne' hg => by
      have h1 : 1 ≤ v_r.countLoanShr ℓ := (Val.containsLoanShr_iff_countLoanShr_pos).mp (hr_cont ℓ hℓ)
      have h2 := (hu ℓ).2.1 id_r id v_r w (Ne.symm hne') hget hg h1
      cases hc : w.containsLoanShr ℓ
      · rfl
      · have := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc; omega
    have hfresh_cls : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) → ∀ id w, Ω id = some w →
        w.containsLoanShr ℓ = Bool.false := fun ℓ hℓ id w hg => by
      cases hc : w.containsLoanShr ℓ
      · rfl
      · have hcl : Ω.containsLoan ℓ := .inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩
        rcases hℓ with rfl | hm
        · exact absurd rfl (hfr ℓ hcl)
        · exact absurd hcl (hfr_sp' ℓ hm)
    iintro ⟨#Hinv, #Haddr, Henv, Habs⟩
    icases (rblg_env_loanFrac_dom (GF := GF) (env := Ω.env)) $$ Henv with ⟨Henv, %hdom⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    ihave Hres := (rblg_entry_node (GF := GF) hsub hLℓ hSℓ hLs hSs hpart hnd_v hnd_sp hdisj_sp hbound hS₀
      hvl hvu hcnt (LE id_r) (fun _ _ => rfl)) $$ [Hinv Hid]
    · isplitl []; · iexact Hinv
      iexact Hid
    imod Hres
    icases Hres with ⟨%q, %c, %fl', %a₀', ⟨%hLE₀, %hfl', %hc, %hc_o⟩, _, #Hag, Hid'⟩
    let new : FracMap := FracMap.add (FracMap.add (FracMap.single ℓ₁
      (q.addNFrac (embedLoans (movedOnly v_f splits (LE id_r)) v_k)).toShrFrac) fl') c
    ihave Henv₁ : [∗map] id ↦ w ∈ (Ω.set id_r v_r').env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE
        (fun id' => if id' == id_r then new else LE id') id w $$ [Hid' Hrest]
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
      isplitl [Hid']; · iexact Hid'
      iapply (BI.BigSepM.bigSepM_mono fun {id' w''} hdel => ?_) $$ Hrest
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
      · cases hdel
      · rename_i hne_id
        have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
        exact OwnIdEntry.congr_frac rfl (by simp [beq_false_of_ne hne'])
    have hset := foldEnvFrac_set_of_some LE new (w := v_r') hget
    simp only at hset
    have hdel := foldEnvFrac_delete LE hget
    have hR : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr ∨ ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) →
        foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ = none := fun ℓ hℓ =>
      foldEnvFrac_eq_none_of_forall fun id w hg => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg; split at hg
        · cases hg
        · rename_i hne_id
          have hne' : id ≠ id_r := fun he => hne_id (by subst he; rfl)
          have hd := hdom id w hg ℓ
          have hwc : w.containsLoanShr ℓ = Bool.false := by
            rcases hℓ with h0 | hm | h1 | hs
            · exact hother ℓ (.inl h0) id w hne' hg
            · exact hother ℓ (.inr hm) id w hne' hg
            · exact hfresh_cls ℓ (.inl h1) id w hg
            · exact hfresh_cls ℓ (.inr hs) id w hg
          rw [hwc] at hd
          cases hl : LE id ℓ
          · rfl
          · rw [hl] at hd; cases hd
    have hLEr_fresh : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) → LE id_r ℓ = none := fun ℓ hℓ => by
      have hd := hdom id_r v_r hget ℓ
      rw [hfresh_cls ℓ hℓ id_r v_r hget] at hd
      cases hl : LE id_r ℓ
      · rfl
      · rw [hl] at hd; cases hd
    have hc_none : ∀ ℓ, (ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) → c ℓ = none := fun ℓ hℓ => by
      rcases hℓ with hm | hs
      · cases hcl : c ℓ with
        | none => rfl
        | some _ => exact absurd (hc ℓ (by simp [hcl])) (hcnt' ℓ (.inr hm))
      · have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀sp (he ▸ hs)
        have hnv : ℓ ∉ v.allLoansShr := fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
        rw [← hc_o ℓ h0 hnv]; exact hLEr_fresh ℓ (.inr hs)
    have hfoldv : ∀ ℓ ∈ v.allLoansShr, foldEnvFrac Ω.env LE ℓ = LE id_r ℓ := fun ℓ hm => by
      rw [hdel, FracMap.add_apply, hR ℓ (.inr (.inl hm)), optQpAdd_none_right]
    have hD : embedLoans (movedOnly v_f splits (LE id_r)) v_k = embedLoans Gk v_k :=
      embedLoans_congr fun ℓ hk => by
        by_cases hsp : ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
        · rw [hGk_sp ℓ hsp]
          have hc' : v_f.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.fst ∨
              ℓ ∈ splits.map Prod.snd := .inr hsp
          simp only [movedOnly, hc', ↓reduceIte]
        · have hf : ℓ ∉ splits.map Prod.fst := fun h' => hsp (.inl h')
          have hs : ℓ ∉ splits.map Prod.snd := fun h' => hsp (.inr h')
          have hm : ℓ ∈ v.allLoansShr := (hk_v ℓ hk).resolve_right hs
          simp only [movedOnly, hdisj ℓ hk, hf, hs, Bool.false_eq_true, or_false, ↓reduceIte]
          rw [← hGk_e ℓ (Val.mem_allLoansShr_iff.mpr hk) hf hs ⟨id_r, v_r, hget, hr_cont ℓ (.inr hm)⟩,
            hfoldv ℓ hm]
    have hfold₁ : ∀ ℓ, foldEnvFrac (Ω.set id_r v_r').env (fun id' => if id' == id_r then new else LE id') ℓ =
        optQpAdd (new ℓ) (foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ) :=
      fun ℓ => by dsimp only [State.set]; rw [hset]; rfl
    have hnew_vf : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → new ℓ = LE id_r (splitRen splits ℓ) := fun ℓ hcf => by
      have h1 : ℓ ≠ ℓ₁ := fun he => by rw [he, hvf₁] at hcf; cases hcf
      simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h1, ↓reduceIte, optQpAdd_none_left,
        hfl', hcf, hc_none ℓ (hf_v ℓ hcf), optQpAdd_none_right]
    have hsv : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hcf =>
      (hf_v ℓ hcf).elim (fun hm => (hren_v ℓ hm).symm ▸ hm) (hsrc ℓ)
    imodintro
    iexists (fun id' => if id' == id_r then new else LE id'), FR
    isplitl []
    · ipureintro
      refine ⟨rfl, fun ℓ ⟨id, w, hg, hcw⟩ => ?_, fun B hB ℓ hcl => ?_, fun _ => ?_⟩
      · have hcl₁ : (Ω.set id_r v_r').containsLoanShr ℓ := .inl ⟨id, w, hg, hcw⟩
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hno₀ (he ▸ hcl₁)
        have hsrc_id : (id = id_r ∧ w = v_r') ∨ (id ≠ id_r ∧ Ω id = some w) := by
          by_cases hid : id = id_r
          · subst hid; rw [State.set_self] at hg; cases hg; exact .inl ⟨rfl, rfl⟩
          · rw [State.set_ne Ω v_r' hid] at hg; exact .inr ⟨hid, hg⟩
        by_cases h1 : ℓ = ℓ₁
        · subst h1
          refine .inr (.inl ⟨rfl, ⟨id_r, v_r, hget, hr_cont ℓ₀ (.inl rfl)⟩, ?_⟩)
          rw [hfold₁, hR ℓ (.inr (.inr (.inl rfl))), hdel, FracMap.add_apply, hR ℓ₀ (.inl rfl), hLE₀]
          simp only [new, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte, hfl', hvf₁,
            Bool.false_eq_true, optQpAdd_none_right, ← hc_o ℓ hne hℓ₁v, hLEr_fresh ℓ (.inl rfl), hD]
          exact rblg_some_addNFrac q _
        · by_cases hs : ℓ ∈ splits.map Prod.snd
          · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
            · have hvf : v_f.containsLoanShr ℓ = Bool.true := by
                rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact hw.resolve_left h1
                · rw [hfresh_cls ℓ (.inr hs) id v_r hget] at hw; cases hw
              refine .inr (.inr ⟨hs, ⟨id, v_r, hget, hr_cont _ (.inr (hsrc ℓ hs))⟩, ?_⟩)
              rw [hfold₁, hR ℓ (.inr (.inr (.inr hs))), optQpAdd_none_right, hnew_vf ℓ hvf,
                hfoldv _ (hsrc ℓ hs)]
            · rw [hfresh_cls ℓ (.inr hs) id w hg'] at hcw; cases hcw
          · refine .inl ⟨h1, hs, ?_, ?_⟩
            · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
              · rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact ⟨id, v_r, hget, hr_cont ℓ (.inr ((hf_v ℓ (hw.resolve_left h1)).resolve_right hs))⟩
                · exact ⟨id, v_r, hget, hw⟩
              · exact ⟨id, w, hg', hcw⟩
            · rw [hfold₁, hdel, FracMap.add_apply]
              congr 1
              cases hvf : v_f.containsLoanShr ℓ
              · have hnv : ℓ ∉ v.allLoansShr := fun hm => hmoved ℓ hm hvf hcl₁
                simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h1, ↓reduceIte,
                  optQpAdd_none_left, hfl', hvf, Bool.false_eq_true]
                exact (hc_o ℓ hℓ0 hnv).symm
              · rw [hnew_vf ℓ hvf, hren_v ℓ ((hf_v ℓ hvf).resolve_right hs)]
      · exact ⟨B, hB, rfl, .inl ⟨fun he => hfr ℓ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hcl⟩) he,
          .inl hcl, rfl⟩⟩
      · refine ⟨id_r, v_r', holeToValHole h, State.set_self Ω id_r v_r', hlk'', rfl, fun ℓ hcf => ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hnew_vf ℓ hcf, hfoldv _ (hsv ℓ hcf)]
    isplitl []; · iexact Hag
    isplitl [Henv₁]; · iexact Henv₁
    · dsimp only [State.set]; iexact Habs
  | true =>
    have hmk : ∀ ℓ ∈ v_k.allLoansShr, ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm => by
      have hkc := Val.mem_allLoansShr_iff.mp hm
      rcases hk_v ℓ hkc with hv' | hs
      · exact hmoved ℓ hv' (hdisj ℓ hkc)
      · exact hmoved_sp ℓ hs (hdisj ℓ hkc)
    iintro ⟨#Hinv, #Haddr, Henv, Habs⟩
    icases (rblg_abs_node (E := E) (prog_hllc := prog_hllc) (ρ := ρ) (FR := FR) (FO := FO) hne hLℓ hSℓ
      hpart hnd_v hnd_sp hdisj_sp hLs hSs hS₀ hm_k hia hlook hupd hnd hfr₁ hno₀ hℓ₀v hℓ₁v hℓ₀sp hℓ₁sp hfr_sp
      hmk) $$ [Haddr Habs] with ⟨%FR₁, ⟨%henv, %hids, %hNA⟩, #Hag, Habs₁⟩
    · isplitl []; · iexact Haddr
      iexact Habs
    imodintro
    iexists LE, FR₁
    isplitl []
    · ipureintro
      refine ⟨hids, fun ℓ ⟨id, w, hg, hc⟩ => ?_, hNA, fun h' => by cases h'⟩
      have hg' : Ω id = some w := by
        change Iris.Std.PartialMap.get? (M := StateF) Ω₁.env id = some w at hg
        rw [henv] at hg; exact hg
      have hcl : Ω.containsLoan ℓ := .inl ⟨id, w, hg', Val.containsLoan_of_containsLoanShr hc⟩
      exact .inl ⟨fun he => hfr ℓ hcl he, fun hs => hfr_sp' ℓ hs hcl, ⟨id, w, hg', hc⟩, by rw [henv]⟩
    isplitl []; · iexact Hag
    rw [henv]; iframe Henv Habs₁

/-- `RblgRen` preserves `ValMatchesLLBC` once fresh loans are interpreted like their sources. -/
theorem RblgRen.valMatchesLLBC {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    {u_s : LLBC.Val} {hv_s : HLLC.Val}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hp : ∀ p ∈ pairs, L p.2 = L p.1 ∧ S p.2 = S p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hSℓ : S ℓ₁ = S ℓ₀) (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hbound : SrvBound ρ v_f hv_s)
    {w w' : Val} (h : RblgRen ℓ₀ ℓ₁ pairs v v_f w w') :
    ∀ {u : LLBC.Val} {hv : HLLC.Val}, ValMatchesLLBC L S ρ w u hv → ValMatchesLLBC L S ρ w' u hv := by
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
    exact ⟨by rw [hSℓ]; exact hs, ValMatchesLLBC.of_valRewrites hp hrew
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

/-- Borrows of a nested shared-loan payload are borrows of the enclosing value. -/
theorem rblg_cbr_of_find {z w : Val} {ℓ ℓ' : Loan} (hf : z.findSharedLoan? ℓ = some w)
    (hc : w.containsBorrowShrRes ℓ' = Bool.true) : z.containsBorrowShrRes ℓ' = Bool.true := by
  induction z with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    simp only [Val.findSharedLoan?] at hf; simpa [Val.containsBorrowShrRes] using ih hf
  | loanShr ℓ₂ a ih =>
    simp only [Val.findSharedLoan?] at hf
    split at hf
    · cases hf; simpa [Val.containsBorrowShrRes] using hc
    · simpa [Val.containsBorrowShrRes] using ih hf
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?] at hf
    cases ha : a.findSharedLoan? ℓ with
    | some x => rw [ha] at hf; cases hf; simp [Val.containsBorrowShrRes, iha ha]
    | none => rw [ha] at hf; simp [Val.containsBorrowShrRes, ihb hf]

/-- A contained shared loan is found. -/
theorem rblg_find_of_cls {z : Val} {ℓ : Loan} (hc : z.containsLoanShr ℓ = Bool.true) :
    ∃ w, z.findSharedLoan? ℓ = some w := by
  induction z with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _
  | borrowShr_rew _ _ | borrowRes_rew _ _ => rfl
  | pair _ _ iha ihb => simp only [embedLoans, iha, ihb]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [embedLoans, ih]

theorem rblg_vr_allLoansShr {pairs : List (Loan × Loan)} {x y : Val} (hr : ValRewrites pairs x y) :
    y.allLoansShr = x.allLoansShr := by
  induction hr with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _
  | borrowShr_rew _ _ | borrowRes_rew _ _ => rfl
  | pair _ _ iha ihb => simp only [Val.allLoansShr, iha, ihb]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [Val.allLoansShr, ih]

theorem rblg_vr_find {pairs : List (Loan × Loan)} {x y : Val} (hr : ValRewrites pairs x y) (ℓ : Loan) :
    (x.findSharedLoan? ℓ = none ∧ y.findSharedLoan? ℓ = none) ∨
    ∃ z z', x.findSharedLoan? ℓ = some z ∧ y.findSharedLoan? ℓ = some z' ∧ ValRewrites pairs z z' := by
  induction hr with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _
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

theorem rblg_env_frac_none_all {L : Loan → LeanDev.LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LeanDev.LLBC.Unnamed} {bMap : Var → Option LeanDev.PL.BlockId}
    {FE LE : Ident → FracMap} {env : Env} {P : Loan → Prop}
    (hnot : ∀ id w ℓ, Iris.Std.PartialMap.get? (M := StateF) env id = some w → P ℓ →
      w.containsBorrowShrRes ℓ = Bool.false) :
    ([∗map] id ↦ w ∈ env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w) ⊢
      ([∗map] id ↦ w ∈ env, OwnIdEntry L S ρ uMap bMap FE LE id w) ∗
      ⌜∀ ℓ, P ℓ → foldEnvFrac env FE ℓ = none⌝ := by
  have hmono : ∀ {id w}, Iris.Std.PartialMap.get? (M := StateF) env id = some w →
      OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w ⊢
        OwnIdEntry L S ρ uMap bMap FE LE id w ∗ ⌜∀ ℓ, P ℓ → FE id ℓ = none⌝ := by
    intro id w hget
    have key : ∀ (f : FracMap), (∀ ℓ, (f ℓ).isSome = valContainsBorrowShrRes ℓ w) →
        ∀ ℓ, P ℓ → f ℓ = none := fun f hiff ℓ hP => by
      have := hiff ℓ; rw [valContainsBorrowShrRes_eq, hnot id w ℓ hget hP] at this
      cases hf : f ℓ <;> simp_all
    have h : OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id w ⊢ ⌜∀ ℓ, P ℓ → FE id ℓ = none⌝ := by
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

theorem rblg_abs_frac_none_all {E : CoPset} {prog_hllc : LeanDev.HLLC.Prog}
    {L : Loan → LeanDev.LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {FR FO : AbsId → FracMap} {abs : List RegionAbs} {P : Loan → Prop}
    (hnot : ∀ A ∈ abs, ∀ ℓ, P ℓ → A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ FR FO abs ⊢
      OwnAbsList E prog_hllc L S ρ FR FO abs ∗ ⌜∀ ℓ, P ℓ → foldAbsFrac abs FO ℓ = none⌝ := by
  dsimp only [OwnAbsList]
  have hmono : ∀ {k A}, abs[k]? = some A →
      OwnAbsEntry (GF := GF) E prog_hllc L S ρ (FR A.absId) (FO A.absId) A ⊢
        OwnAbsEntry E prog_hllc L S ρ (FR A.absId) (FO A.absId) A ∗ ⌜∀ ℓ, P ℓ → FO A.absId ℓ = none⌝ :=
    fun {k A} hget => by
    have hnone : OwnAbsEntry (GF := GF) E prog_hllc L S ρ (FR A.absId) (FO A.absId) A ⊢
        ⌜∀ ℓ, P ℓ → FO A.absId ℓ = none⌝ := by
      unfold OwnAbsEntry InterpAbs
      iintro ⟨_, %v_back, %rawHeld, _, _, %hfout, _⟩
      ipureintro
      intro ℓ hP
      have hfs := hfout ℓ
      rw [hnot A (List.mem_of_getElem? hget) ℓ hP] at hfs
      cases h : FO A.absId ℓ <;> simp_all
    exact (BI.and_intro .rfl hnone).trans BI.persistent_and_sep_mp
  refine (BI.BigSepL.bigSepL_mono hmono).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans ?_
  refine BI.sep_mono_right <| BI.BigSepL.bigSepL_pure_intro.trans <| BI.pure_mono fun hall ℓ hP => ?_
  refine foldAbsFrac_eq_none_of_forall fun A hmem => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact hall k A (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩) ℓ hP

theorem rblg_abs_req_dom {E : CoPset} {prog_hllc : LeanDev.HLLC.Prog}
    {L : Loan → LeanDev.LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {FR FO : AbsId → FracMap} {abs : List RegionAbs} :
    OwnAbsList (GF := GF) E prog_hllc L S ρ FR FO abs ⊢
      OwnAbsList E prog_hllc L S ρ FR FO abs ∗
      ⌜∀ B ∈ abs, ∀ ℓ, (FR B.absId ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true⌝ := by
  dsimp only [OwnAbsList]
  have hmono : ∀ {k : Nat} {A : RegionAbs}, abs[k]? = some A →
      OwnAbsEntry (GF := GF) E prog_hllc L S ρ (FR A.absId) (FO A.absId) A ⊢
        OwnAbsEntry E prog_hllc L S ρ (FR A.absId) (FO A.absId) A ∗
        ⌜∀ ℓ, (FR A.absId ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ := fun {k A} _ => by
    iintro HA
    icases OwnAbsEntry.extract_dom $$ HA with ⟨HA, %⟨hd, _⟩⟩
    iframe HA; ipureintro; exact hd
  refine (BI.BigSepL.bigSepL_mono hmono).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans ?_
  refine BI.sep_mono_right <| BI.BigSepL.bigSepL_pure_intro.trans <| BI.pure_mono fun hall B hB => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hB
  exact hall k B (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩)

end FracNone

section MainM1

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Split-free case (`splits = []`, arbitrary nested shared loans in `v`) of `Le-Reborrow-SharedLoan` under
    Option A: the node `loan^s ℓ₀ v` becomes `loan^s ℓ₁ v_fresh` (`ℓ₁` interpreted like `ℓ₀`), the nested loans
    kept in `v_keep` move into the fresh abstraction `{borrow^s ℓ₁, loan^s ℓ₀ v_keep}`, whose `ℓ₁`-borrow
    carries `r + embedLoans Gk v_keep`. -/
theorem stateRel_reborrowSharedLoan_m1 {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E) {prog_hllc : HLLC.Prog}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {ρ : HLLCEnv} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {k_r e_v : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁) (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (he : HoleOrValToExprHLLC Ω_l h_loan v e_v)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l) (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) (hsplits : splits = []) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  have hrel := StateRelHLLC.reborrowSharedLoan (k_r := .val (.lit .unit)) (regions := regions)
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq hfreshSplits
    hneSplits hnodupSplits hrewSplits
  subst hsplits
  have hΩ3 : Ω₂ = Ω₃ := by cases hrewSplits; rfl
  subst Ω₃
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ₀) hlook
    (hwf.wf.allUniqueAbs.uniqueAbsIn h_loan)
  have hcs₀ : Ω_l.containsLoanShr ℓ₀ := rb_cls_of_find hfind_v
  have hfr : ∀ ℓ, Ω_l.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfreshLoan (he ▸ h)
  have hne : ℓ₁ ≠ ℓ₀ := fun he => hfr ℓ₀ (State.containsLoan_of_containsLoanShr hcs₀) he.symm
  have hno₁ : v.containsBorrowShrRes ℓ₁ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (containsLoan_of_findSharedLoanVal? hfind_v
        (.inr (rb_containsLoan_of_cbr hc))))
  have hns_v : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
    hf (EnvState.containsSym_of_findSharedLoanVal? hfind_v hc)
  obtain ⟨hgk_b, hgf_b, hgk_lm, -, -, -, -, -, -, -, -, -, -, -⟩ := srv_general_props hpart
  obtain ⟨hv_lmt, hv_bmt, hk_lmt, hk_bmt, -, -, -, -, hv_mut⟩ := SharedReborrowVal.noMut hpart
  obtain ⟨-, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hk_v : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr := fun ℓ h =>
    (hk_loans ℓ h).resolve_right (by simp)
  have hf_v : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr := fun ℓ h =>
    (hf_loans ℓ h).resolve_right (by simp)
  have hdisj := srv_loans_disjoint hpart hnodupInner (by simp) (by simp)
  obtain ⟨hnd_k, -⟩ := srv_images_nodup hpart hnodupInner (by simp) (by simp)
  have hv_cls : ∀ ℓ ∈ v.allLoansShr, Ω_l.containsLoanShr ℓ := fun ℓ hm =>
    rblg_cls_of_lookup hlook (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])
  have hv_ne₁ : ∀ ℓ ∈ v.allLoansShr, ℓ ≠ ℓ₁ := fun ℓ hm =>
    hfr ℓ (State.containsLoan_of_containsLoanShr (hv_cls ℓ hm))
  have hℓ₁v : ℓ₁ ∉ v.allLoansShr := fun hm => hv_ne₁ ℓ₁ hm rfl
  have hℓ₀v : ℓ₀ ∉ v.allLoansShr := fun hm => by
    have h1 := rblg_cnt_le_one (hwf.uniqueLoanShr ℓ₀) hlook huniq
    have h2 := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at h1
    omega
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
    %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  obtain ⟨p₀, hp₀⟩ := optFracIsPos_iff.mp (hpool_res ℓ₀ hcs₀)
  have htot₀ : (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
      (foldAbsFrac Ω_l.abs fracsOut)) ℓ₀).isSome = Bool.true := by
    rw [FracMap.add_apply, hp₀]
    cases FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₀ <;> rfl
  obtain ⟨⟨u_pl, hv_s⟩, hS₀⟩ := Option.isSome_iff_exists.mp (hS ℓ₀ htot₀)
  have hqt₀ : qTargets ℓ₀ = none := by
    cases hq : qTargets ℓ₀ with
    | none => rfl
    | some q => exact absurd hcs₀ (hqt ℓ₀ q hq).2.1
  obtain ⟨w_s, hfw, hev_w⟩ := hagree ℓ₀ u_pl hv_s hqt₀ hS₀
  have hev_v : EvalVal Ω_l ρ v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
  obtain ⟨u₁, hv₁, hS₁, hns_u, hm_v⟩ := hval ℓ₀ v hfind_v
  have hS₁' := hS₁.symm.trans hS₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hS₁'
  obtain ⟨e1, e2⟩ := hS₁'
  subst u₁; subst hv₁
  have hnoself : v.containsBorrowShrRes ℓ₀ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₀
    · rfl
    · exact (rb_evalVal_noSelf hfind_v hc hev_v hc).elim
  have hvf₀ : v_fresh.containsBorrowShrRes ℓ₀ = Bool.false := by rw [hgf_b]; exact hnoself
  icases (freshSharedBorrow_wp_prep (E := E) (prog := prog_hllc) hlook he hev_v hS₀) $$ Henv with
    ⟨Henv, %Hwp_ev⟩
  let clo : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
  let ρ' : HLLCEnv := (bindValSymsEnv v_fresh hv_s ρ).set (backVar absId) clo
  have hfresh_vf := rb_srv_fresh_syms hpart
  have hρ_sym : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ hnf => by
    simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
    refine lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ' hσ' heq => hnf ?_
    rw [symVar_inj.mp heq]; exact hfresh_vf σ' (rb_mem_allSyms_iff.mp hσ')
  have hbound : SrvBound ρ' v_fresh hv_s :=
    (srv_bound_bind hpart hev_v ρ).mono fun σ _ => by
      simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
  have hnoTmp' : ρ'.NoTmpVars :=
    HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_bindValSymsEnv _ _ hnoTmp) (backVar_ne_tmpVar absId) clo
  have hwp_eq : HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
      (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ =
      HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
    rw [wp_substMany_bindValSyms Hwp_ev (rb_srv_valLiveAgree_fresh hpart hev_v)
      (fun σ hσ => rb_holeOrVal_hasVar_freshSym hlook he (hfresh_vf σ (rb_mem_allSyms_iff.mp hσ)) hns_v) Φ]
    exact wp_substMany_letIn_val _ _ _ _ Φ
  ihave Hwp' : HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ $$ [Hwp]
  · rw [← hwp_eq]; iexact Hwp
  have hnb_env : ∀ id w, Iris.Std.PartialMap.get? (M := StateF) Ω_l.env id = some w →
      w.containsBorrowShrRes ℓ₁ = Bool.false := fun id w hg => by
    cases hc : w.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (.inl ⟨id, w, hg, rb_containsLoan_of_cbr hc⟩))
  have hnb_abs : ∀ B ∈ Ω_l.abs, B.containsBorrowShrRes ℓ₁ = Bool.false := fun B hB => by
    cases hc : B.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (.inr ⟨B, hB, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩))
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ₁) hnb_env) $$ Henv with ⟨Henv, %hTe⟩
  icases (bigSepL_OwnAbsEntry_frac_none (ℓ := ℓ₁) hnb_abs) $$ Habs with ⟨Habs, %hTa⟩
  have hT₁ : FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₁ = none := by
    rw [FracMap.add_apply, hTe, hTa]; rfl
  let L' : Loan → LLBC.Loan := fun ℓ => if ℓ = ℓ₁ then L ℓ₀ else L ℓ
  let S' : ShrCtx := S.put ℓ₁ (S ℓ₀)
  have hL'_ne : ∀ ℓ, ℓ ≠ ℓ₁ → L' ℓ = L ℓ := fun ℓ h => by simp [L', h]
  have hL'₁ : L' ℓ₁ = L' ℓ₀ := by simp [L']
  have hS'_ne : ∀ ℓ, ℓ ≠ ℓ₁ → S' ℓ = S ℓ := fun ℓ h => ShrCtx.put_ne S (S ℓ₀) h
  have hS'₁ : S' ℓ₁ = S' ℓ₀ := by rw [hS'_ne ℓ₀ hne.symm]; exact ShrCtx.put_self S ℓ₁ (S ℓ₀)
  have hS'₀ : S' ℓ₀ = some (u_pl, hv_s) := by rw [hS'_ne ℓ₀ hne.symm]; exact hS₀
  have hidρ : ∀ id, ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := fun id => by
    simp only [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_backVar id absId, ↓reduceIte]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ _ => identToHLLC_ne_symVar id σ
  have hback : ∀ B ∈ Ω_l.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B hB => by
    have hne' : backVar B.absId ≠ backVar absId := fun h => hfreshAbs ⟨B, hB, backVar_inj.mp h⟩
    simp only [ρ', HLLCEnv.lookup?_set, hne', ↓reduceIte]
    exact HLLCEnv.lookup?_bindValSymsEnv_backVar _ _ _ _
  ihave Henv' : ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) L' S' ρ' uMap bMap fracsEnv loanFracsEnv id w)
    $$ [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_l.env) fun {id w} hget =>
      (OwnIdEntry.congr_env (fun _ => hidρ id)
        fun σ hc => (hρ_sym σ fun hf => hf (.inl ⟨id, w, hget, hc⟩)).symm).trans
      ((OwnIdEntry.congr_loanMap fun ℓ hc => hL'_ne ℓ (hfr ℓ (.inl ⟨id, w, hget, hc⟩))).trans
      (OwnIdEntry.congr_shrCtx fun ℓ hc => hS'_ne ℓ (hfr ℓ (.inl ⟨id, w, hget, hc⟩))))) $$ Henv
  ihave Habs' : OwnAbsList (GF := GF) E prog_hllc L' S' ρ' fracsReq fracsOut Ω_l.abs $$ [Habs]
  · iapply ((OwnAbsList.congr_env hback).trans ((OwnAbsList.congr_loanMap fun B hB ℓ hc =>
      hL'_ne ℓ (hfr ℓ (.inr ⟨B, hB, hc⟩))).trans (OwnAbsList.congr_shrCtx fun B hB ℓ hc =>
      hS'_ne ℓ (hfr ℓ (.inr ⟨B, hB, hc⟩))))) $$ Habs
  -- the `ℓ₀`-address from the pool token
  have hmem₀ : ℓ₀ ∈ ls_pool := hcov ℓ₀ (by rw [hp₀]; rfl)
  icases (shrTokBag_extract_single L S hp₀ hmem₀ hls).1 $$ Hpool with ⟨Htok₀, Hpool⟩
  ihave Htok₀' : (∃ (a_pl : PL.Addr) (u' : LLBC.Val) (hv' : HLLC.Val), ⌜S ℓ₀ = some (u', hv')⌝ ∗
      shrLoanTokFrac (L ℓ₀) p₀.toShrFrac u' ∗ (L ℓ₀ ↦addr a_pl)) $$ [Htok₀]
  · dsimp only [optShrTok]; iexact Htok₀
  icases Htok₀' with ⟨%a₀, %u', %hv', %hS', Hshr₀, #Haddr₀⟩
  ihave Hpool := (shrTokBag_extract_single L S hp₀ hmem₀ hls).2 $$ [Hshr₀ Hpool]
  · isplitl [Hshr₀]
    · dsimp only [optShrTok]; iexists a₀, u', hv'; iframe Hshr₀ Haddr₀; ipureintro; exact hS'
    · iexact Hpool
  ihave #Haddr₀' : L' ℓ₀ ↦addr a₀ $$ []
  · rw [hL'_ne ℓ₀ hne.symm]; iexact Haddr₀
  -- requirements of the moved loans: their full totals
  let ftot : FracMap := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut))
  let Gk : FracMap := fun ℓ => if ℓ ∈ v_keep.allLoansShr then ftot ℓ else none
  have hGk_e : ∀ ℓ ∈ v_keep.allLoansShr, (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      foldEnvFrac Ω_l.env loanFracsEnv ℓ = Gk ℓ := fun ℓ hm hex => by
    simp only [Gk, hm, ↓reduceIte]; exact (hshr_e ℓ hex).symm
  have hGk_a : ∀ B ∈ Ω_l.abs, ∀ ℓ ∈ v_keep.allLoansShr, B.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsReq B.absId ℓ) (Gk ℓ) := fun B hB ℓ hm hc => by
    simp only [Gk, hm, ↓reduceIte]; exact hshr_a ℓ B hB hc
  obtain ⟨hmk, hmf, hsubk, hsubf⟩ := srv_valMatches_both (L' := L') (S' := S') (ρ' := ρ') hpart
    (fun ℓ hc =>
      have h1 : ℓ ≠ ℓ₁ := fun he => by rw [he, hno₁] at hc; cases hc
      ⟨hL'_ne ℓ h1, hS'_ne ℓ h1⟩)
    (fun ℓ hm => hS'_ne ℓ (hv_ne₁ ℓ hm)) (fun _ h => by simp at h)
    (fun σ hc => hρ_sym σ (hns_v σ hc)) hm_v hbound
  ihave Hres := (rblg_node_update_m1 (GF := GF) hsub (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap)
      (FE := fracsEnv) (LE := loanFracsEnv) (FR := fracsReq) (FO := fracsOut) hne hL'₁ hS'₁ hpart hnodupInner
      hbound hS'₀ hmk hlook hupd hnd hfreshLoan hnoLoanShr hℓ₀v hℓ₁v hwf.uniqueLoanShr Gk hGk_e hGk_a)
    $$ [Hinv Haddr₀' Henv' Habs']
  · isplitl []; · iexact Hinv
    isplitl []; · iexact Haddr₀'
    isplitl [Henv']; · iexact Henv'
    iexact Habs'
  imod Hres
  icases Hres with ⟨%LE₁, %FR₁, ⟨%hids₁, %hNE, %hNA⟩, #Hag, Henv₁, Habs₁⟩
  have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by rw [hids₁]; exact hnd
  icases (rb_rewrite_steps (GF := GF) (E := E) (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap)
      (LE := LE₁) (FR := FR₁) hne hL'₁ hS'₁ hrew fracsEnv fracsOut hnd₁) $$ [Henv₁ Habs₁] with
    ⟨%FE', %FO', ⟨%hids₂, %hacct⟩, Henv₂, Habs₂⟩
  · isplitl [Henv₁]
    · iexact Henv₁
    · iexact Habs₁
  rw [rb_update_foldEnv hlook hupd fracsEnv, rb_foldAbs_of_ids hids₁] at hacct
  have hp₀_half : p₀.toShrFrac.half = p₀.half.toShrFrac := Subtype.ext rfl
  let fA : FracMap := fun ℓ => if v.containsBorrowShrRes ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none
  let pool₃ : FracMap := fun ℓ => if ℓ = ℓ₀ then some p₀.toShrFrac.half else if ℓ = ℓ₁ then some p₀.toShrFrac.half
    else if v.containsBorrowShrRes ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ
  icases (rb_pool_prep (GF := GF) (L' := L') (S' := S') (fA := fA) (pool₃ := pool₃)
      (c := fun ℓ => v.containsBorrowShrRes ℓ) hne hls hcov hp₀ hnoself hno₁ hL'_ne hL'₁ hS'_ne hS'₁
      (fun _ => rfl) (fun _ => rfl)) $$ Hpool with ⟨⟨%ls₃, ⟨%hls₃, %hcov₃⟩, Hpool₃⟩, HfA⟩
  obtain ⟨r, hr⟩ : ∃ r, optQpAdd (some p₀.toShrFrac.half)
      (FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ₀) = some r := by
    cases FracMap.add (foldEnvFrac Ω₂.env FE') (foldAbsFrac Ω₂.abs FO') ℓ₀ with
    | none => exact ⟨_, rfl⟩
    | some _ => exact ⟨_, rfl⟩
  have hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    refine hcov ℓ ?_
    simp only [fA] at h; split at h
    · simpa using h
    · cases h
  have hpool_b : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → (f_pool ℓ).isSome = Bool.true :=
    fun ℓ h => (hpool_res ℓ (hwf.sharedLoansBorrowsHaveLoan ℓ₀ v ℓ hfind_v h)).isSome
  let D : NFrac := embedLoans Gk v_keep
  have hcbrA : ∀ ℓ, (FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA ℓ).isSome =
      RegionAbs.containsBorrowShrRes ℓ { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } := fun ℓ => by
    rw [FracMap.isSome_add]
    by_cases h1 : ℓ = ℓ₁
    · subst h1; simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
    · have hb : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne h1
      cases hc : v.containsBorrowShrRes ℓ
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, fA, hb, hc, hgk_b ℓ]
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, fA, hb, hc, hpool_b ℓ hc, hgk_b ℓ]
  have hmutA : regionAbsLoanMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } = [] := by
    simp [regionAbsLoanMutTys, activeLoanMutTys, hk_lmt]
  have hborA : regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } = [] := by
    simp [regionAbsBorrowMutTys, activeBorrowMutTys, hk_bmt]
  obtain ⟨-, hskel_k⟩ := SharedReborrowVal.shrSkel hpart (by simp) (by simp)
  ihave #HagK : TriplesAddrAgree (GF := GF) L' S' (valShrTriples (.loanShr ℓ₀ v_keep)) $$ [Hag]
  · iapply (TriplesAddrAgree.mono (R := valShrTriples (.loanShr ℓ₀ v)) fun ℓs p ℓ hT => ?_) $$ Hag
    rcases hT with ⟨rfl, hn⟩ | hT
    · exact .inl ⟨rfl, hskel_k.1 ℓ p hn⟩
    · exact .inr (hskel_k.2 ℓs p ℓ hT)
  have hGk_dom : ∀ ℓ, (Gk ℓ).isSome = Bool.true → ℓ ∈ v_keep.allLoansShr := fun ℓ h => by
    simp only [Gk] at h; split at h
    · assumption
    · simp at h
  have hℓ₀k : ℓ₀ ∉ v_keep.allLoansShr := fun hm => hℓ₀v (hk_v ℓ₀ (Val.mem_allLoansShr_iff.mp hm))
  ihave HA := (rblg_newAbs_entry (E := E) (prog_hllc := prog_hllc) (ρ := ρ') (L := L') (S := S')
      (absId := absId) (regions := regions) (τ := v_fresh.ty) (r := r) (Gk := Gk) (fA := fA)
      hL'₁ hS'₁ hS'₀ (by simp [ρ', clo, HLLCEnv.lookup?_set]) hls hcovA
      (SharedReborrowVal.noBorrowMutVal hpart).2.1 hmk hnd_k hℓ₀k hGk_dom hcbrA hmutA hborA) $$ [HagK HfA]
  · isplitl []; · iexact HagK
    iexact HfA
  have hst₁₂ : RbStRen ℓ₀ ℓ₁ Ω₁ Ω₂ := RbStRen.of_rewrite hrew hnd₁
  have hdisjP : ∀ p₁ ∈ [(ℓ₀, ℓ₁)], ∀ p₂ ∈ [(ℓ₀, ℓ₁)], p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ => by
    simp only [List.mem_singleton] at h₁ h₂; subst h₁; subst h₂; exact hne
  have hst : RblgStRen ℓ₀ ℓ₁ [(ℓ₀, ℓ₁)] v v_fresh Ω_l Ω₂ :=
    (RblgStRen.of_step (.node (rb_valRewrites_refl _ _)) hlook hupd hnd).trans_rbStRen hdisjP
      (List.mem_singleton_self _) hst₁₂
  have hne_abs : ∀ B ∈ Ω₂.abs, B.absId ≠ absId := fun B hB he => by
    have hm : B.absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map_of_mem hB
    rw [hids₂, hids₁] at hm
    obtain ⟨B₀, hB₀, hB₀id⟩ := List.mem_map.mp hm
    exact hfreshAbs ⟨B₀, hB₀, hB₀id.trans he⟩
  let FR'' : AbsId → FracMap := fun a => if a == absId then FracMap.add (FracMap.single ℓ₀ r) Gk else FR₁ a
  let FO'' : AbsId → FracMap := fun a =>
    if a == absId then FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA else FO' a
  have hfold := rb_core_fold (Ω₂ := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (FE' := FE') (FO' := FO') (FO'' := FO'') (pool₃ := pool₃)
    (fNew := FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA) (fun B hB => by simp [FO'', hne_abs B hB]) (by simp [FO''])
  obtain ⟨htot, htot₁, htot₀⟩ := rbl_core_total (f_pool := f_pool) (pool₃ := pool₃) (fA := fA)
    (c := fun ℓ => v.containsBorrowShrRes ℓ) hne hp₀ hnoself hno₁ (fun _ => rfl) (fun _ => rfl) hacct hT₁ hr
  have hsingle_ne : ∀ (x : ShrFrac) ℓ, ℓ ≠ ℓ₁ → FracMap.single ℓ₁ x ℓ = none := fun x ℓ h => by
    simp [FracMap.single, h]
  have htot' : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ →
      FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE') (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ =
      ftot ℓ := fun ℓ h0 h1 => by
    have := htot ℓ h0 h1
    rw [hfold ℓ]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ h1] at this ⊢; exact this
  have htot₁' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE') (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ₁ =
      optQpAdd (ftot ℓ₀) (nfracToOpt D) := by
    rw [hfold ℓ₁]
    simp only [FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte] at htot₁ ⊢
    rw [rblg_total_addN, htot₁]; rfl
  have htot₀' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE') (foldAbsFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ₀ = some r := by
    have := htot₀
    rw [hfold ℓ₀]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ₀ hne.symm] at this ⊢; exact this
  have hwf' := rblg_wf (regions := regions) hwf hrel hst hpart hlook hev_v hbound hρ_sym
  have hu₂ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₂ := fun ℓ => rb_atMostOne_of_pushAbs (hwf'.uniqueLoanShr ℓ)
  have hu₁ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := fun ℓ =>
    hst₁₂.atMostOne_bwd (fun x y hr => RbRen.countLoanShr hr ℓ) (hu₂ ℓ)
  have hcls₂₀ : ¬ Ω₂.containsLoanShr ℓ₀ := fun h => hnoLoanShr
    ((hst₁₂.contains_iff (P := fun w => w.containsLoanShr ℓ₀) (fun x y hr => (RbRen.props hr).1 ℓ₀)).mp h)
  have hf2₀ : Ω₂.findSharedLoanVal? ℓ₀ = none := by
    cases hf : Ω₂.findSharedLoanVal? ℓ₀ with
    | none => rfl
    | some w => exact absurd (rb_cls_of_find hf) hcls₂₀
  have fo₀ : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ₀ = some v_keep :=
    rb_find_pushAbs_some hf2₀ (by simp only [List.findSome?_cons, Val.findSharedLoan?, beq_self_eq_true, ↓reduceIte])
  have hk_none : ∀ ℓ, ℓ ∉ v.allLoansShr → v_keep.containsLoanShr ℓ = Bool.false := fun ℓ hnv => by
    cases hc : v_keep.containsLoanShr ℓ
    · rfl
    · exact absurd (hk_v ℓ hc) hnv
  have hv_ne₀ : ∀ ℓ ∈ v.allLoansShr, ℓ ≠ ℓ₀ := fun ℓ hm he => hℓ₀v (he ▸ hm)
  have hf1₁ : Ω₁.findSharedLoanVal? ℓ₁ = some v_fresh :=
    State.findSharedLoanVal?_of_lookup_loanShr (hu₁ ℓ₁) (State.lookup_of_update hupd)
      (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
  have hf2₁ : Ω₂.findSharedLoanVal? ℓ₁ = some v_fresh := by
    have hrel₁ := hst₁₂.findSharedLoanVal? (hu₁ ℓ₁)
    rw [hf1₁] at hrel₁
    cases hf : Ω₂.findSharedLoanVal? ℓ₁ with
    | none => rw [hf] at hrel₁; exact hrel₁.elim
    | some w => rw [hf] at hrel₁; rw [rb_rbRen_eq_of_noBor hrel₁ hvf₀]
  have fo₁ : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ₁ = some v_fresh := by
    rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne),
      rb_findSharedLoan?_none (hk_none ℓ₁ hℓ₁v)])]
    exact hf2₁
  have fo_o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → ℓ ∉ v.allLoansShr →
      rblgOptRel ℓ₀ ℓ₁ [(ℓ₀, ℓ₁)] v v_fresh (Ω_l.findSharedLoanVal? ℓ) ((Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ) := fun ℓ h0 h1 hnv => by
    rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0),
      rb_findSharedLoan?_none (hk_none ℓ hnv)])]
    exact RblgStRen.findSharedLoanVal? hpart hst (by simp [h0]) (by simp [h1]) h0 h1 hnv (by simp)
      (hwf.uniqueLoanShr ℓ)
  have hcls₂_k : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ¬ Ω₂.containsLoanShr ℓ := fun ℓ hk h => by
    have hm := hk_v ℓ hk
    have hpos : 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := by
      have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
      simp only [Val.countLoanShr]; split <;> omega
    have hz : (Val.loanShr ℓ₁ v_fresh).countLoanShr ℓ = 0 := by
      have hnf := hdisj ℓ hk
      have : ¬ 1 ≤ v_fresh.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
      simp only [Val.countLoanShr, beq_false_of_ne (hv_ne₁ ℓ hm)]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    exact rblg_zero_of_update (hwf.uniqueLoanShr ℓ) hlook hupd huniq hpos hz
      ((hst₁₂.contains_iff (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (RbRen.props hr).1 ℓ)).mp h)
  have fo_k : ∀ ℓ w_k, v_keep.findSharedLoan? ℓ = some w_k →
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ = some w_k := fun ℓ w_k hf => by
    have hk := val_containsLoanShr_of_findSharedLoan? hf
    have hn2 : Ω₂.findSharedLoanVal? ℓ = none := by
      cases h2 : Ω₂.findSharedLoanVal? ℓ with
      | none => rfl
      | some _ => exact absurd (rb_cls_of_find h2) (hcls₂_k ℓ hk)
    exact rb_find_pushAbs_some hn2 (by
      simp only [List.findSome?_cons, Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hv_ne₀ ℓ (hk_v ℓ hk))),
        Bool.false_eq_true, ↓reduceIte, hf])
  have fo_f : ∀ ℓ w_f, v_fresh.findSharedLoan? ℓ = some w_f →
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ = some w_f := fun ℓ w_f hf => by
    have hc := val_containsLoanShr_of_findSharedLoan? hf
    have hm := hf_v ℓ hc
    have hf1 : Ω₁.findSharedLoanVal? ℓ = some w_f :=
      State.findSharedLoanVal?_of_lookup (hu₁ ℓ) (State.lookup_of_update hupd)
        (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
        (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hv_ne₁ ℓ hm)), hf])
    have hf2 : Ω₂.findSharedLoanVal? ℓ = some w_f := by
      have hrel₁ := hst₁₂.findSharedLoanVal? (hu₁ ℓ)
      rw [hf1] at hrel₁
      cases h2 : Ω₂.findSharedLoanVal? ℓ with
      | none => rw [h2] at hrel₁; exact hrel₁.elim
      | some w =>
        rw [h2] at hrel₁
        have hnb : w_f.containsBorrowShrRes ℓ₀ = Bool.false := by
          cases hb : w_f.containsBorrowShrRes ℓ₀
          · rfl
          · rw [rblg_cbr_of_find hf hb] at hvf₀; cases hvf₀
        rw [rb_rbRen_eq_of_noBor hrel₁ hnb]
    have hkn : v_keep.containsLoanShr ℓ = Bool.false := by
      cases hk : v_keep.containsLoanShr ℓ
      · rfl
      · rw [hdisj ℓ hk] at hc; cases hc
    rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hv_ne₀ ℓ hm)),
      rb_findSharedLoan?_none hkn])]
    exact hf2
  have hcls_bwd : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ →
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ h0 h1 h => by
    by_cases hv : ℓ ∈ v.allLoansShr
    · exact hv_cls ℓ hv
    · rcases (rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsLoanShr ℓ)).mp h with h' | h'
      · exact (hst.contains_iff (P := fun w => w.containsLoanShr ℓ)
          (fun x y hr => (RblgRen.props hpart hr).1 ℓ (by simp [h0]) (by simp [h1]) h0 h1 hv (by simp))).mp h'
      · simp [Val.containsLoanShr, beq_false_of_ne h0, hk_none ℓ hv] at h'
  have hclm : ∀ ℓ, (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := fun ℓ h => by
    rcases (rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsLoanMut ℓ)).mp h with h' | h'
    · exact (hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
        (fun x y hr => (RblgRen.props hpart hr).2.1 ℓ)).mp h'
    · simp [Val.containsLoanMut, hgk_lm ℓ, (hv_mut ℓ).1] at h'
  have hcbr : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → Ω_l.containsBorrowShrRes ℓ →
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsBorrowShrRes ℓ := fun ℓ h0 h1 h =>
    (rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsBorrowShrRes ℓ)).mpr
      (.inl ((hst.contains_iff (P := fun w => w.containsBorrowShrRes ℓ)
        (fun x y hr => (RblgRen.props hpart hr).2.2.1 ℓ (by simp [h0]) (by simp [h1]))).mpr h))
  have hcl : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → Ω_l.containsLoan ℓ →
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsLoan ℓ := fun ℓ h0 h1 h => by
    by_cases hv : ℓ ∈ v.allLoansShr
    · rcases srv_loans_cover hpart ℓ (Val.mem_allLoansShr_iff.mp hv) with hk | hf
      · obtain ⟨w, hw⟩ := rblg_find_of_cls hk
        exact containsLoan_of_findSharedLoanVal? (fo_k ℓ w hw) (.inl rfl)
      · obtain ⟨w, hw⟩ := rblg_find_of_cls hf
        exact containsLoan_of_findSharedLoanVal? (fo_f ℓ w hw) (.inl rfl)
    · exact (rb_pushAbs_contains (Ω := Ω₂) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsLoan ℓ)).mpr
        (.inl ((hst.contains_iff (P := fun w => w.containsLoan ℓ)
          (fun x y hr => (RblgRen.props hpart hr).2.2.2.2.1 ℓ (by simp [h0]) (by simp [h1]) h0 h1 hv
            (by simp))).mpr h))
  have hv_loans : ∀ ℓ, v.containsLoan ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc =>
    hfr ℓ (containsLoan_of_findSharedLoanVal? hfind_v (.inr hc))
  have hfind_tr : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv? : Option HLLC.Val},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ [(ℓ₀, ℓ₁)]) → Ω_l.findSharedLoanVal? ℓ_s = some w → EvalVal Ω_l ρ w hv? →
      ∃ w_d, (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ_d = some w_d ∧
        (RblgRen ℓ₀ ℓ₁ [(ℓ₀, ℓ₁)] v v_fresh w w_d ∨
         ∃ w_k w_f sp, SharedReborrowVal Ω_l w w_k w_f sp ∧
           (ValRewrites [(ℓ₀, ℓ₁)] w_k w_d ∨
            (∃ hv, hv? = some hv ∧ SrvBound ρ' w_f hv ∧ ValRewrites [(ℓ₀, ℓ₁)] w_f w_d))) := by
    intro ℓ_s ℓ_d w hv? hor hf hev
    rcases hor with heq | hp
    · rw [← heq] at hf
      by_cases h0 : ℓ_d = ℓ₀
      · rw [h0] at hf ⊢
        have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
        subst hwv
        exact ⟨v_keep, fo₀, .inr ⟨v_keep, v_fresh, [], hpart, .inl (rb_valRewrites_refl _ _)⟩⟩
      · have h1 : ℓ_d ≠ ℓ₁ := hfr ℓ_d (containsLoan_of_findSharedLoanVal? hf (.inl rfl))
        by_cases hv : ℓ_d ∈ v.allLoansShr
        · obtain ⟨w', hw'⟩ := rblg_find_of_cls (Val.mem_allLoansShr_iff.mp hv)
          have hfl : Ω_l.findSharedLoanVal? ℓ_d = some w' :=
            State.findSharedLoanVal?_of_lookup (hwf.uniqueLoanShr ℓ_d) hlook huniq
              (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0), hw'])
          have hww : w = w' := Option.some.inj (hf.symm.trans hfl)
          subst hww
          obtain ⟨w_k, w_f, sp, hv_w, hsrv, hev_w', hb_f, hcase⟩ :=
            SharedReborrowVal.eval_bound_sub hpart hnodupInner (by simp) (by simp) hev_v hbound hw'
          rcases hcase with ⟨hk, -⟩ | ⟨hfr', -⟩ | ⟨ℓ_r, hmem, -⟩ | ⟨ℓ_r, hmem, -⟩
          · exact ⟨w_k, fo_k ℓ_d w_k hk, .inr ⟨w_k, w_f, sp, hsrv, .inl (rb_valRewrites_refl _ _)⟩⟩
          · exact ⟨w_f, fo_f ℓ_d w_f hfr', .inr ⟨w_k, w_f, sp, hsrv,
              .inr ⟨hv_w, EvalVal.det hev hev_w', hb_f, rb_valRewrites_refl _ _⟩⟩⟩
          · simp at hmem
          · simp at hmem
        · have hrelf := fo_o ℓ_d h0 h1 hv
          rw [hf] at hrelf
          cases hfo : (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ_d with
          | none => rw [hfo] at hrelf; exact hrelf.elim
          | some w' => rw [hfo] at hrelf; exact ⟨w', rfl, .inl hrelf⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hp
      rw [hp.1] at hf; rw [hp.2]
      have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
      subst hwv
      exact ⟨v_fresh, fo₁, .inr ⟨v_keep, v_fresh, [], hpart,
        .inr ⟨hv_s, EvalVal.det hev hev_v, hbound, rb_valRewrites_refl _ _⟩⟩⟩
  imodintro
  iexists ρ'
  isplitl []
  · ipureintro; exact hwf'
  isplitr [Hwp']
  · iexists L', S', uMap, FE', LE₁, FR'', FO'', pool₃, ls₃
    isplitl []
    · ipureintro
      refine ⟨hnoTmp', ?_, hls₃, hcov₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [State.pushAbs]
        rw [List.map_append, List.map_singleton, List.nodup_append, hids₂, hids₁]
        refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
        exact hfreshAbs ⟨B, hB, heq⟩
      · intro ℓ h
        by_cases h0 : ℓ = ℓ₀
        · simp only [pool₃, h0, ↓reduceIte, hp₀_half]; exact optFracIsPos_some_toShrFrac p₀.half
        · by_cases h1 : ℓ = ℓ₁
          · subst h1; simp only [pool₃, hne, ↓reduceIte, hp₀_half]; exact optFracIsPos_some_toShrFrac p₀.half
          · have hs := hpool_res ℓ (hcls_bwd ℓ h0 h1 h)
            simp only [pool₃, h0, h1, ↓reduceIte]
            split
            · exact optFracIsPos_map_half hs
            · exact hs
      · intro ℓ hex
        obtain ⟨id, w, hg, hc⟩ := hex
        obtain ⟨w₀, hg₀, hr⟩ := hst₁₂.env_bwd (show Ω₂ id = some w from hg)
        have hc₀ : w₀.containsLoanShr ℓ = Bool.true := by rw [← (RbRen.props hr).1 ℓ]; exact hc
        have hℓ0 : ℓ ≠ ℓ₀ := by rintro rfl; exact hnoLoanShr (.inl ⟨id, w₀, hg₀, hc₀⟩)
        have hfe₂ : foldEnvFrac (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env LE₁ ℓ = foldEnvFrac Ω₁.env LE₁ ℓ := by
          dsimp only [State.pushAbs]; rw [rb_rewrite_foldEnv hrew LE₁]
        rcases hNE ℓ ⟨id, w₀, hg₀, hc₀⟩ with ⟨hℓ1, hexl, hfe⟩ | ⟨rfl, hexl, hfe⟩
        · exact (htot' ℓ hℓ0 hℓ1).trans ((hshr_e ℓ hexl).trans (hfe₂.trans hfe).symm)
        · exact htot₁'.trans ((congrArg (fun x => optQpAdd x (nfracToOpt D)) (hshr_e ℓ₀ hexl)).trans
            (hfe₂.trans hfe).symm)
      · intro ℓ B hB hc
        dsimp only [State.pushAbs] at hB
        rcases List.mem_append.mp hB with hB | hB
        · obtain ⟨B₁, hB₁, hid₁, hvals⟩ := rb_forall₂_mem_left hst₁₂.abs B hB
          have hc₁ : B₁.containsLoanShr ℓ = Bool.true :=
            (rb_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (RbRen.props hr).1 ℓ)
              hvals).symm.trans hc
          have hℓ0 : ℓ ≠ ℓ₀ := by rintro rfl; exact hnoLoanShr (.inr ⟨B₁, hB₁, hc₁⟩)
          simp only [FR'', beq_false_of_ne (hne_abs B hB), Bool.false_eq_true, ↓reduceIte]
          rw [← hid₁]
          obtain ⟨B₀, hB₀, hid₀, hcase⟩ := hNA B₁ hB₁ ℓ hc₁
          rcases hcase with ⟨hℓ1, hc₀, hfr₀⟩ | ⟨rfl, hc₀, hfr₀⟩
          · rw [hfr₀, htot' ℓ hℓ0 hℓ1]; exact hshr_a ℓ B₀ hB₀ hc₀
          · rw [htot₁']
            exact optQpLe_trans hfr₀ (rblg_optQpLe_add_right (hshr_a ℓ₀ B₀ hB₀ hc₀))
        · rw [List.mem_singleton] at hB; subst B
          by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            have hGk₀ : Gk ℓ₀ = none := by simp only [Gk, hℓ₀k, ↓reduceIte]
            rw [htot₀']
            simp only [FR'', beq_self_eq_true, ↓reduceIte, FracMap.add_apply, FracMap.single_apply, hGk₀,
              optQpAdd_none_right]
            exact optQpLe_refl _
          · have hkc : v_keep.containsLoanShr ℓ = Bool.true := by
              simpa [RegionAbs.containsLoanShr, Val.containsLoanShr, beq_false_of_ne hℓ0] using hc
            have hm := Val.mem_allLoansShr_iff.mpr hkc
            have hℓ1 : ℓ ≠ ℓ₁ := hv_ne₁ ℓ (hk_v ℓ hkc)
            rw [htot' ℓ hℓ0 hℓ1]
            simp only [FR'', ↓reduceIte, FracMap.add_apply, FracMap.single_apply, beq_iff_eq,
              hℓ0, optQpAdd_none_left, Gk, hm]
            exact optQpLe_refl _
      · intro ℓ q hq
        obtain ⟨hcb, hncs, hft⟩ := hqt ℓ q hq
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_containsBorrowShrRes_state hcb)
        exact ⟨hcbr ℓ hℓ0 hℓ1 hcb, fun h => hncs (hcls_bwd ℓ hℓ0 hℓ1 h),
          (htot' ℓ hℓ0 hℓ1).trans hft⟩
      · intro ℓ hs
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ; rw [hS'₁, hS'₀]; rfl
        · rw [hS'_ne ℓ hℓ1]
          by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ; rw [hS₀]; rfl
          · exact hS ℓ (by have h' := hs; rw [htot' ℓ hℓ0 hℓ1] at h'; exact h')
      · intro ℓ v_shr hf
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [fo₁] at hf
          have hvv : v_shr = v_fresh := (Option.some.inj hf).symm
          subst v_shr
          exact ⟨u_pl, hv_s, by rw [hS'₁, hS'₀], hns_u, hmf⟩
        · by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            rw [fo₀] at hf
            have hvv : v_shr = v_keep := (Option.some.inj hf).symm
            subst v_shr
            exact ⟨u_pl, hv_s, hS'₀, hns_u, hmk⟩
          · by_cases hv : ℓ ∈ v.allLoansShr
            · rcases srv_loans_cover hpart ℓ (Val.mem_allLoansShr_iff.mp hv) with hk | hfc
              · obtain ⟨w, hw⟩ := rblg_find_of_cls hk
                rw [fo_k ℓ w hw] at hf; cases hf
                exact hsubk ℓ _ hw
              · obtain ⟨w, hw⟩ := rblg_find_of_cls hfc
                rw [fo_f ℓ w hw] at hf; cases hf
                exact hsubf ℓ _ hw
            · have hrelf := fo_o ℓ hℓ0 hℓ1 hv
              rw [hf] at hrelf
              cases hfl : Ω_l.findSharedLoanVal? ℓ with
              | none => rw [hfl] at hrelf; exact hrelf.elim
              | some w =>
                rw [hfl] at hrelf
                obtain ⟨u, hv', hSℓ, hnsu, hmw⟩ := hval ℓ w hfl
                refine ⟨u, hv', by rw [hS'_ne ℓ hℓ1]; exact hSℓ, hnsu, ?_⟩
                have hm1 : ValMatchesLLBC L' S' ρ' w u hv' :=
                  ValMatchesLLBC.congr_env (fun σ hc => (hρ_sym σ (not_freshSym_of_findSharedLoanVal? hfl hc)).symm)
                    (ValMatchesLLBC.congr_shrCtx (fun ℓ' hc =>
                      (hS'_ne ℓ' (hfr ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc)))).symm)
                    (ValMatchesLLBC.congr_loanMap (fun ℓ' hc =>
                      (hL'_ne ℓ' (hfr ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc)))).symm) hmw))
                exact RblgRen.valMatchesLLBC hpart (fun p hp => by
                    simp only [List.mem_singleton] at hp; subst hp; exact ⟨hL'₁, hS'₁⟩)
                  (fun _ h => by simp at h) hS'₁ hS'₀ hbound hrelf hm1
      · intro ℓ u hv hq hSℓ
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [hS'₁, hS'₀] at hSℓ
          simp only [Option.some.injEq, Prod.mk.injEq] at hSℓ
          obtain ⟨-, rfl⟩ := hSℓ
          exact ⟨v_fresh, fo₁, ((rblg_evalVal_transport hpart hev_v hbound hfind_tr hρ_sym hns_v hev_v).2
            v_keep v_fresh [] hpart).2 hv_s rfl hbound v_fresh (rb_valRewrites_refl _ _)⟩
        · rw [hS'_ne ℓ hℓ1] at hSℓ
          obtain ⟨w, hfw', hew⟩ := hagree ℓ u hv hq hSℓ
          have hns_w : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
            hf (EnvState.containsSym_of_findSharedLoanVal? hfw' hc)
          obtain ⟨w_d, hfd, hcase⟩ := hfind_tr (.inl rfl) hfw' hew
          refine ⟨w_d, hfd, ?_⟩
          have ht := rblg_evalVal_transport hpart hev_v hbound hfind_tr hρ_sym hns_w hew
          rcases hcase with hr | ⟨w_k, w_f, sp, hsrv, hr | ⟨hv', hhv, hb, hr⟩⟩
          · exact ht.1 w_d hr
          · exact (ht.2 w_k w_f sp hsrv).1 w_d hr
          · cases hhv; exact (ht.2 w_k w_f sp hsrv).2 _ rfl hb w_d hr
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl₀, hncs, hncm, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl₀
        exact ⟨hcl ℓ hℓ0 hℓ1 hcl₀, fun h => hncs (hcls_bwd ℓ hℓ0 hℓ1 h), fun h => hncm (hclm ℓ h),
          by rw [hL'_ne ℓ hℓ1]; exact hLeq⟩
      · intro ℓ us hSe
        obtain ⟨hqs, hSeq⟩ := hS_ext ℓ us hSe
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hqs
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (containsLoan_of_containsBorrowShrRes_state (hqt ℓ q hq).1)
        exact ⟨hqs, by rw [hS'_ne ℓ hℓ1]; exact hSeq⟩
    isplitl []; · iexact Hinv
    isplitl [Henv₂]
    · dsimp only [State.pushAbs]; iexact Henv₂
    isplitl [Habs₂ HA]
    · dsimp only [State.pushAbs]
      iapply (OwnAbsList.pushAbs Ω₂.abs _).mpr
      isplitl [Habs₂]
      · iapply (OwnAbsList.congr_fracs (fun B hB => by simp [FR'', hne_abs B hB])
          (fun B hB => by simp [FO'', hne_abs B hB])) $$ Habs₂
      · simp only [FR'', FO'', beq_self_eq_true, ↓reduceIte]; iexact HA
    · iexact Hpool₃
  · iexact Hwp'

end MainM1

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
theorem rblg_stage2_env {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {Ω : State} {id_r : Ident} {v_r w : Val} {vh : ValHole} {ℓ₁ : Loan}
    (hget : Ω id_r = some v_r) (hlook : v_r.lookup vh = some (.loanShr ℓ₁ w))
    (hu : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω) (hnd : w.allLoansShr.Nodup) (X : FracMap)
    (hX : ∀ ℓ ∈ w.allLoansShr, ∀ x, X ℓ = some x →
      ∃ g, LE id_r ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val) :
    ([∗map] id ↦ u ∈ Ω.env, OwnIdEntry (GF := GF) L S ρ uMap bMap FE LE id u) ⊢
      ∃ LE₃, ⌜foldEnvFrac Ω.env LE₃ ℓ₁ =
          optQpAdd (foldEnvFrac Ω.env LE ℓ₁) (nfracToOpt (embedLoans X w)) ∧
        (∀ ℓ, w.containsLoanShr ℓ = Bool.true → foldEnvFrac Ω.env LE₃ ℓ =
          nfracToOpt (NFrac.sub (optToNFrac (foldEnvFrac Ω.env LE ℓ)) (optToNFrac (X ℓ)))) ∧
        (∀ ℓ, ℓ ≠ ℓ₁ → w.containsLoanShr ℓ = Bool.false → foldEnvFrac Ω.env LE₃ ℓ = foldEnvFrac Ω.env LE ℓ)⌝ ∗
      [∗map] id ↦ u ∈ Ω.env, OwnIdEntry L S ρ uMap bMap FE LE₃ id u := by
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

/-- Stage 2 (abstraction case): rebalance the requirement of abstraction `B` between its `ℓ₁`-node and its
    split copies (`rblg_abs_rebalance`), keeping all other abstractions. -/
theorem rblg_stage2_abs {E : CoPset} {prog_hllc : HLLC.Prog} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {FR FO : AbsId → FracMap} {abs : List RegionAbs} {B : RegionAbs}
    (hnd : (abs.map RegionAbs.absId).Nodup) (hB : B ∈ abs) {ℓ₁ : Loan}
    {a₁ : PL.Addr} {u_s : LLBC.Val} {hv_s : HLLC.Val} (hS₁ : S ℓ₁ = some (u_s, hv_s)) {v_k : Val}
    (hnb : valNoBorrowMutNode v_k = Bool.true) (hm : ValMatchesLLBC L S ρ v_k u_s hv_s)
    (hnd_k : v_k.allLoansShr.Nodup) (hℓ₁k : ℓ₁ ∉ v_k.allLoansShr)
    (xs : List (Loan × Loan))
    (hxs_A : ∀ p ∈ xs, p.1 ∈ v_k.allLoansShr) (hxs_X : ∀ p ∈ xs, p.2 ∉ v_k.allLoansShr ∧ p.2 ≠ ℓ₁)
    (hxs_nd₁ : (xs.map Prod.fst).Nodup) (hxs_nd₂ : (xs.map Prod.snd).Nodup)
    (hxs_LS : ∀ p ∈ xs, L p.2 = L p.1 ∧ S p.2 = S p.1)
    {Y : Option ShrFrac} {K K' g : FracMap}
    (hK : ∀ ℓ, ℓ ∉ xs.map Prod.fst → K' ℓ = K ℓ)
    (hbal : ∀ p ∈ xs, optQpAdd (K p.1) (g p.2) = optQpAdd (K' p.1) (FR B.absId p.2))
    (hg₁ : g ℓ₁ = optQpAdd Y (nfracToOpt (embedLoans K v_k)))
    (hg'₁ : FR B.absId ℓ₁ = optQpAdd Y (nfracToOpt (embedLoans K' v_k)))
    (hgo : ∀ ℓ, ℓ ≠ ℓ₁ → ℓ ∉ xs.map Prod.snd → FR B.absId ℓ = g ℓ)
    (hdom : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ xs.map Prod.snd) → (g ℓ).isSome = Bool.true →
      B.containsLoanShr ℓ = Bool.true) :
    (L ℓ₁ ↦addr a₁) ∗ NodesAddrAgree L a₁ u_s (valShrNodes v_k) ∗
      OwnAbsList (GF := GF) E prog_hllc L S ρ FR FO abs ⊢
      OwnAbsList E prog_hllc L S ρ (fun a => if a == B.absId then g else FR a) FO abs := by
  iintro ⟨#Haddr, #HN, Habs⟩
  icases (OwnAbsList.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntry.extract_dom $$ HB with ⟨HB, %⟨hdB, _⟩⟩
  have hdom' : ∀ ℓ, (g ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h : ℓ = ℓ₁ ∨ ℓ ∈ xs.map Prod.snd
    · exact hdom ℓ h hs
    · have h1 : ℓ ≠ ℓ₁ := fun he => h (.inl he)
      have h2 : ℓ ∉ xs.map Prod.snd := fun hm => h (.inr hm)
      rw [← hgo ℓ h1 h2] at hs; exact hdB ℓ hs
  ihave Hconv := rblg_abs_rebalance (GF := GF) (E := E) (ρ := ρ) hS₁ hnb hm hnd_k hℓ₁k xs hxs_A hxs_X
    hxs_nd₁ hxs_nd₂ hxs_LS (g := g) (g' := FR B.absId) hK hbal hg₁ hg'₁
    (fun ℓ h1 h2 => (hgo ℓ h1 h2)) $$ [Haddr HN]
  · iframe Haddr HN
  ihave HB' := (OwnAbsEntry.precompose_req (A := B) (A' := B) (q_req' := g) rfl rfl rfl (fun _ => rfl) hdom')
    $$ Hconv HB
  iapply (OwnAbsList.focus_abs hnd hB).2
  isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
  iapply (OwnAbsList.congr_fracs (fun C hC => ?_) fun _ _ => rfl) $$ Hrest
  have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
  simp [hne_C]

end Stage2

section MainGeneral

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- General soundness of `Le-Reborrow-SharedLoan` under Option A (arbitrary nested shared loans in `v`,
    including split loans): the node `loan^s ℓ₀ v` becomes `loan^s ℓ₁ v_fresh` (`ℓ₁` interpreted like `ℓ₀`,
    split copies like their sources), the loans kept in `v_keep` move into the fresh abstraction
    `{borrow^s ℓ₁, loan^s ℓ₀ v_keep}`, whose `ℓ₁`-borrow carries `r + embedLoans Gk v_keep`. -/
theorem stateRel_reborrowSharedLoan_general {E : CoPset} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {prog_hllc : HLLC.Prog} {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {ρ : HLLCEnv} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {k_r e_v : HLLC.Expr} {Φ : HLLC.Iris.Post GF}
    (hwf : ReorgWF Ω_l ρ) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁) (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (he : HoleOrValToExprHLLC Ω_l h_loan v e_v)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l) (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) :
    ⊢ OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_l ρ -∗
      HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
        (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ ={E}=∗
      ∃ ρ', ⌜ReorgWF (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ρ'⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ρ' ∗
        HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
  have hrel := StateRelHLLC.reborrowSharedLoan (k_r := .val (.lit .unit)) (regions := regions)
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq hfreshSplits
    hneSplits hnodupSplits hrewSplits
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ₀) hlook
    (hwf.wf.allUniqueAbs.uniqueAbsIn h_loan)
  have hcs₀ : Ω_l.containsLoanShr ℓ₀ := rb_cls_of_find hfind_v
  have hfr : ∀ ℓ, Ω_l.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfreshLoan (he ▸ h)
  have hne : ℓ₁ ≠ ℓ₀ := fun he => hfr ℓ₀ (State.containsLoan_of_containsLoanShr hcs₀) he.symm
  have hfr_sp : ∀ p ∈ splits, ¬ Ω_l.containsLoan p.2 := hfreshSplits
  have hfr_sp' : ∀ ℓ, ℓ ∈ splits.map Prod.snd → ¬ Ω_l.containsLoan ℓ := fun ℓ hm hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hfr_sp p hp hc
  have hno₁ : v.containsBorrowShrRes ℓ₁ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (containsLoan_of_findSharedLoanVal? hfind_v
        (.inr (rb_containsLoan_of_cbr hc))))
  have hno_sp : ∀ ℓ ∈ splits.map Prod.snd, v.containsBorrowShrRes ℓ = Bool.false := fun ℓ hm => by
    cases hc : v.containsBorrowShrRes ℓ
    · rfl
    · exact absurd (containsLoan_of_findSharedLoanVal? hfind_v (.inr (rb_containsLoan_of_cbr hc))) (hfr_sp' ℓ hm)
  have hns_v : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
    hf (EnvState.containsSym_of_findSharedLoanVal? hfind_v hc)
  obtain ⟨hgk_b, hgf_b, hgk_lm, -, -, -, -, -, -, -, -, -, -, -⟩ := srv_general_props hpart
  obtain ⟨hv_lmt, hv_bmt, hk_lmt, hk_bmt, -, -, -, -, hv_mut⟩ := SharedReborrowVal.noMut hpart
  obtain ⟨hsp_char, hk_v, hf_v, hsub_fst⟩ := srv_loansShr_characterization hpart
  have hv_cls : ∀ ℓ ∈ v.allLoansShr, Ω_l.containsLoanShr ℓ := fun ℓ hm =>
    rblg_cls_of_lookup hlook (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])
  have hv_ne₁ : ∀ ℓ ∈ v.allLoansShr, ℓ ≠ ℓ₁ := fun ℓ hm =>
    hfr ℓ (State.containsLoan_of_containsLoanShr (hv_cls ℓ hm))
  have hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr := fun p hp hm =>
    hfr_sp p hp (State.containsLoan_of_containsLoanShr (hv_cls p.2 hm))
  have hdisj := srv_loans_disjoint hpart hnodupInner hnodupSplits hdisj_sp
  obtain ⟨hnd_k, hnd_f⟩ := srv_images_nodup hpart hnodupInner hnodupSplits hdisj_sp
  have hℓ₁v : ℓ₁ ∉ v.allLoansShr := fun hm => hv_ne₁ ℓ₁ hm rfl
  have hℓ₀v : ℓ₀ ∉ v.allLoansShr := fun hm => by
    have h1 := rblg_cnt_le_one (hwf.uniqueLoanShr ℓ₀) hlook huniq
    have h2 := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at h1
    omega
  have hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd := fun hm =>
    hfr_sp' ℓ₀ hm (State.containsLoan_of_containsLoanShr hcs₀)
  have hℓ₁sp : ℓ₁ ∉ splits.map Prod.snd := fun hm => by
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; exact hneSplits p hp hpe
  have hfst_v : ∀ ℓ ∈ splits.map Prod.fst, ℓ ∈ v.allLoansShr := fun ℓ hm => hsub_fst.subset hm
  have hnd_fst : (splits.map Prod.fst).Nodup := hsub_fst.nodup hnodupInner
  have hP_fst : (((ℓ₀, ℓ₁) :: splits).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons]; exact ⟨fun hm => hℓ₀v (hfst_v ℓ₀ hm), hnd_fst⟩
  have hP_snd : (((ℓ₀, ℓ₁) :: splits).map Prod.snd).Nodup := by
    simp only [List.map_cons, List.nodup_cons]; exact ⟨hℓ₁sp, hnodupSplits⟩
  have hP_disj : ∀ p₁ ∈ (ℓ₀, ℓ₁) :: splits, ∀ p₂ ∈ (ℓ₀, ℓ₁) :: splits, p₁.2 ≠ p₂.1 := by
    intro p₁ h₁ p₂ h₂ he
    have hfresh₁ : ¬ Ω_l.containsLoan p₁.2 := by
      rcases List.mem_cons.mp h₁ with rfl | h₁
      · exact hfreshLoan
      · exact hfr_sp p₁ h₁
    have hin₂ : Ω_l.containsLoan p₂.1 := by
      rcases List.mem_cons.mp h₂ with rfl | h₂
      · exact State.containsLoan_of_containsLoanShr hcs₀
      · exact State.containsLoan_of_containsLoanShr (hv_cls _ (hfst_v _ (List.mem_map_of_mem h₂)))
    exact hfresh₁ (he ▸ hin₂)
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, Hst⟩ Hwp
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnoTmp, %hnd, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
    %hL_ext, %hS_ext⟩, #Hinv, Henv, Habs, Hpool⟩
  obtain ⟨p₀, hp₀⟩ := optFracIsPos_iff.mp (hpool_res ℓ₀ hcs₀)
  have htot₀ : (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
      (foldAbsFrac Ω_l.abs fracsOut)) ℓ₀).isSome = Bool.true := by
    rw [FracMap.add_apply, hp₀]
    cases FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₀ <;> rfl
  obtain ⟨⟨u_pl, hv_s⟩, hS₀⟩ := Option.isSome_iff_exists.mp (hS ℓ₀ htot₀)
  have hqt₀ : qTargets ℓ₀ = none := by
    cases hq : qTargets ℓ₀ with
    | none => rfl
    | some q => exact absurd hcs₀ (hqt ℓ₀ q hq).2.1
  obtain ⟨w_s, hfw, hev_w⟩ := hagree ℓ₀ u_pl hv_s hqt₀ hS₀
  have hev_v : EvalVal Ω_l ρ v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
  obtain ⟨u₁, hv₁, hS₁, hns_u, hm_v⟩ := hval ℓ₀ v hfind_v
  have hS₁' := hS₁.symm.trans hS₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hS₁'
  obtain ⟨e1, e2⟩ := hS₁'
  subst u₁; subst hv₁
  have hnoself : v.containsBorrowShrRes ℓ₀ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₀
    · rfl
    · exact (rb_evalVal_noSelf hfind_v hc hev_v hc).elim
  have hvf₀ : v_fresh.containsBorrowShrRes ℓ₀ = Bool.false := by rw [hgf_b]; exact hnoself
  icases (freshSharedBorrow_wp_prep (E := E) (prog := prog_hllc) hlook he hev_v hS₀) $$ Henv with
    ⟨Henv, %Hwp_ev⟩
  let clo : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))
  let ρ' : HLLCEnv := (bindValSymsEnv v_fresh hv_s ρ).set (backVar absId) clo
  have hfresh_vf := rb_srv_fresh_syms hpart
  have hρ_sym : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ hnf => by
    simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
    refine lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ' hσ' heq => hnf ?_
    rw [symVar_inj.mp heq]; exact hfresh_vf σ' (rb_mem_allSyms_iff.mp hσ')
  have hbound : SrvBound ρ' v_fresh hv_s :=
    (srv_bound_bind hpart hev_v ρ).mono fun σ _ => by
      simp only [ρ', HLLCEnv.lookup?_set, symVar_ne_backVar σ absId, ↓reduceIte]
  have hnoTmp' : ρ'.NoTmpVars :=
    HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_bindValSymsEnv _ _ hnoTmp) (backVar_ne_tmpVar absId) clo
  have hwp_eq : HLLC.Iris.wp E prog_hllc ((bindValSyms v_fresh e_v
      (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r)).substMany ρ) Φ =
      HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ := by
    rw [wp_substMany_bindValSyms Hwp_ev (rb_srv_valLiveAgree_fresh hpart hev_v)
      (fun σ hσ => rb_holeOrVal_hasVar_freshSym hlook he (hfresh_vf σ (rb_mem_allSyms_iff.mp hσ)) hns_v) Φ]
    exact wp_substMany_letIn_val _ _ _ _ Φ
  ihave Hwp' : HLLC.Iris.wp E prog_hllc (k_r.substMany ρ') Φ $$ [Hwp]
  · rw [← hwp_eq]; iexact Hwp
  have hfreshP : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) → ¬ Ω_l.containsLoan ℓ := fun ℓ hℓ => by
    rcases hℓ with rfl | hm
    · exact hfreshLoan
    · exact hfr_sp' ℓ hm
  icases (rblg_env_frac_none_all (GF := GF) (P := fun ℓ => ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd)
      (fun id w ℓ hg hP => by
        cases hc : w.containsBorrowShrRes ℓ
        · rfl
        · exact absurd (.inl ⟨id, w, hg, rb_containsLoan_of_cbr hc⟩) (hfreshP ℓ hP))) $$ Henv with
    ⟨Henv, %hTe⟩
  icases (rblg_abs_frac_none_all (GF := GF) (P := fun ℓ => ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd)
      (fun B hB ℓ hP => by
        cases hc : B.containsBorrowShrRes ℓ
        · rfl
        · exact absurd (.inr ⟨B, hB, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩) (hfreshP ℓ hP)))
    $$ Habs with ⟨Habs, %hTa⟩
  have hT_none : ∀ p ∈ (ℓ₀, ℓ₁) :: splits,
      FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) p.2 = none := fun p hp => by
    have hP : p.2 = ℓ₁ ∨ p.2 ∈ splits.map Prod.snd := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl rfl
      · exact .inr (List.mem_map_of_mem hp)
    rw [FracMap.add_apply, hTe p.2 hP, hTa p.2 hP]; rfl
  let L' : Loan → LLBC.Loan := fun ℓ => L (origLoan ℓ₀ ℓ₁ splits ℓ)
  let S' : ShrCtx := fun ℓ => S (origLoan ℓ₀ ℓ₁ splits ℓ)
  have horig_nf : ∀ ℓ, Ω_l.containsLoan ℓ → origLoan ℓ₀ ℓ₁ splits ℓ = ℓ := fun ℓ hc =>
    origLoan_eq_self_of_not_fresh hfreshLoan hfreshSplits (fun hf => hf hc)
  have hL'_ne : ∀ ℓ, Ω_l.containsLoan ℓ → L' ℓ = L ℓ := fun ℓ hc => by simp only [L', horig_nf ℓ hc]
  have hS'_ne : ∀ ℓ, Ω_l.containsLoan ℓ → S' ℓ = S ℓ := fun ℓ hc => by simp only [S', horig_nf ℓ hc]
  have hcl₀ : Ω_l.containsLoan ℓ₀ := State.containsLoan_of_containsLoanShr hcs₀
  have horig₁ : origLoan ℓ₀ ℓ₁ splits ℓ₁ = ℓ₀ := by simp [origLoan]
  have horig₀ : origLoan ℓ₀ ℓ₁ splits ℓ₀ = ℓ₀ := horig_nf ℓ₀ hcl₀
  have hL'₁ : L' ℓ₁ = L' ℓ₀ := by simp only [L', horig₁, horig₀]
  have hS'₁ : S' ℓ₁ = S' ℓ₀ := by simp only [S', horig₁, horig₀]
  have hS'₀ : S' ℓ₀ = some (u_pl, hv_s) := by simp only [S', horig₀]; exact hS₀
  have horig_sp : ∀ p ∈ splits, origLoan ℓ₀ ℓ₁ splits p.2 = p.1 ∧ origLoan ℓ₀ ℓ₁ splits p.1 = p.1 := by
    rintro ⟨a, r⟩ hp
    obtain ⟨h1, h2, -⟩ := origLoan_splits_mem hnodupSplits hfreshLoan hfreshSplits hneSplits hp
      (fun hf => hf (State.containsLoan_of_containsLoanShr (hv_cls _ (hsp_char _ hp).1)))
    exact ⟨h1, h2⟩
  have hL'sp : ∀ p ∈ splits, L' p.2 = L' p.1 := fun p hp => by
    simp only [L', (horig_sp p hp).1, (horig_sp p hp).2]
  have hS'sp : ∀ p ∈ splits, S' p.2 = S' p.1 := fun p hp => by
    simp only [S', (horig_sp p hp).1, (horig_sp p hp).2]
  have horig_other : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd → origLoan ℓ₀ ℓ₁ splits ℓ = ℓ := fun ℓ hℓ => by
    simp only [List.map_cons, List.mem_cons, not_or] at hℓ
    simp only [origLoan, beq_false_of_ne hℓ.1, Bool.false_eq_true, ↓reduceIte]
    exact origSplit_eq_self_of_not_mem hℓ.2
  have hidρ : ∀ id, ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := fun id => by
    simp only [ρ', HLLCEnv.lookup?_set, identToHLLC_ne_backVar id absId, ↓reduceIte]
    exact lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ fun σ _ => identToHLLC_ne_symVar id σ
  have hback : ∀ B ∈ Ω_l.abs, ρ'.lookup? (backVar B.absId) = ρ.lookup? (backVar B.absId) := fun B hB => by
    have hne' : backVar B.absId ≠ backVar absId := fun h => hfreshAbs ⟨B, hB, backVar_inj.mp h⟩
    simp only [ρ', HLLCEnv.lookup?_set, hne', ↓reduceIte]
    exact HLLCEnv.lookup?_bindValSymsEnv_backVar _ _ _ _
  ihave Henv' : ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) L' S' ρ' uMap bMap fracsEnv loanFracsEnv id w)
    $$ [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_l.env) fun {id w} hget =>
      (OwnIdEntry.congr_env (fun _ => hidρ id)
        fun σ hc => (hρ_sym σ fun hf => hf (.inl ⟨id, w, hget, hc⟩)).symm).trans
      ((OwnIdEntry.congr_loanMap fun ℓ hc => hL'_ne ℓ (.inl ⟨id, w, hget, hc⟩)).trans
      (OwnIdEntry.congr_shrCtx fun ℓ hc => hS'_ne ℓ (.inl ⟨id, w, hget, hc⟩)))) $$ Henv
  ihave Habs' : OwnAbsList (GF := GF) E prog_hllc L' S' ρ' fracsReq fracsOut Ω_l.abs $$ [Habs]
  · iapply ((OwnAbsList.congr_env hback).trans ((OwnAbsList.congr_loanMap fun B hB ℓ hc =>
      hL'_ne ℓ (.inr ⟨B, hB, hc⟩)).trans (OwnAbsList.congr_shrCtx fun B hB ℓ hc =>
      hS'_ne ℓ (.inr ⟨B, hB, hc⟩)))) $$ Habs
  have hmem₀ : ℓ₀ ∈ ls_pool := hcov ℓ₀ (by rw [hp₀]; rfl)
  icases (shrTokBag_extract_single L S hp₀ hmem₀ hls).1 $$ Hpool with ⟨Htok₀, Hpool⟩
  ihave Htok₀' : (∃ (a_pl : PL.Addr) (u' : LLBC.Val) (hv' : HLLC.Val), ⌜S ℓ₀ = some (u', hv')⌝ ∗
      shrLoanTokFrac (L ℓ₀) p₀.toShrFrac u' ∗ (L ℓ₀ ↦addr a_pl)) $$ [Htok₀]
  · dsimp only [optShrTok]; iexact Htok₀
  icases Htok₀' with ⟨%a₀, %u', %hv', %hS', Hshr₀, #Haddr₀⟩
  ihave Hpool := (shrTokBag_extract_single L S hp₀ hmem₀ hls).2 $$ [Hshr₀ Hpool]
  · isplitl [Hshr₀]
    · dsimp only [optShrTok]; iexists a₀, u', hv'; iframe Hshr₀ Haddr₀; ipureintro; exact hS'
    · iexact Hpool
  ihave #Haddr₀' : L' ℓ₀ ↦addr a₀ $$ []
  · rw [hL'_ne ℓ₀ hcl₀]; iexact Haddr₀
  let ftot : FracMap := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut))
  let Gkm : FracMap := fun ℓ =>
    if ℓ ∈ v_keep.allLoansShr ∧ ℓ ∉ splits.map Prod.fst ∧ ℓ ∉ splits.map Prod.snd then ftot ℓ else none
  have hGkm_sp : ∀ ℓ, ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd → Gkm ℓ = none := fun ℓ h => by
    simp only [Gkm, ite_eq_right_iff]; rintro ⟨-, h1, h2⟩; rcases h with h | h <;> contradiction
  have hGkm_e : ∀ ℓ ∈ v_keep.allLoansShr, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
      (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      foldEnvFrac Ω_l.env loanFracsEnv ℓ = Gkm ℓ := fun ℓ hm hf hs hex => by
    simp only [Gkm, hm, hf, hs, not_false_eq_true, and_self, ↓reduceIte]; exact (hshr_e ℓ hex).symm
  have hv_bor_cl : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_l.containsLoan ℓ := fun ℓ hc =>
    containsLoan_of_findSharedLoanVal? hfind_v (.inr (rb_containsLoan_of_cbr hc))
  obtain ⟨hmk, hmf, hsubk, hsubf⟩ := srv_valMatches_both (L' := L') (S' := S') (ρ' := ρ') hpart
    (fun ℓ hc => ⟨hL'_ne ℓ (hv_bor_cl ℓ hc), hS'_ne ℓ (hv_bor_cl ℓ hc)⟩)
    (fun ℓ hm => hS'_ne ℓ (State.containsLoan_of_containsLoanShr (hv_cls ℓ hm)))
    (fun p hp => by simp only [S', (horig_sp p hp).1])
    (fun σ hc => hρ_sym σ (hns_v σ hc)) hm_v hbound
  icases (rblg_abs_req_dom (GF := GF)) $$ Habs' with ⟨Habs', %hreqdom⟩
  ihave Hres := (rblg_node_update (GF := GF) hsub (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap)
      (FE := fracsEnv) (LE := loanFracsEnv) (FR := fracsReq) (FO := fracsOut) hne hL'₁ hS'₁ hpart hnodupInner
      hnodupSplits hdisj_sp hL'sp hS'sp hbound hS'₀ hmk hlook hupd hnd hfreshLoan hnoLoanShr hℓ₀v hℓ₁v hℓ₀sp
      hℓ₁sp hfr_sp hwf.uniqueLoanShr Gkm hGkm_sp hGkm_e) $$ [Hinv Haddr₀' Henv' Habs']
  · isplitl []; · iexact Hinv
    isplitl []; · iexact Haddr₀'
    isplitl [Henv']; · iexact Henv'
    iexact Habs'
  imod Hres
  icases Hres with ⟨%LE₁, %FR₁, ⟨%hids₁, %hNE, %hNA, %hXenv⟩, #Hag, Henv₁, Habs₁⟩
  have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by rw [hids₁]; exact hnd
  icases (rb_rewrite_steps (GF := GF) (E := E) (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap)
      (LE := LE₁) (FR := FR₁) hne hL'₁ hS'₁ hrew fracsEnv fracsOut hnd₁) $$ [Henv₁ Habs₁] with
    ⟨%FE₂, %FO₂, ⟨%hids₂, %hacct₁⟩, Henv₂, Habs₂⟩
  · isplitl [Henv₁]
    · iexact Henv₁
    · iexact Habs₁
  rw [rb_update_foldEnv hlook hupd fracsEnv, rb_foldAbs_of_ids hids₁] at hacct₁
  have hnd₂ : (Ω₂.abs.map RegionAbs.absId).Nodup := by rw [hids₂]; exact hnd₁
  icases (rb_rewrite_list_steps (GF := GF) (E := E) (prog_hllc := prog_hllc) (uMap := uMap) (bMap := bMap)
      (LE := LE₁) (FR := FR₁) hrewSplits
      (fun p hp => ⟨hP_disj p (List.mem_cons_of_mem _ hp) p (List.mem_cons_of_mem _ hp), hL'sp p hp, hS'sp p hp⟩)
      FE₂ FO₂ hnd₂) $$ [Henv₂ Habs₂] with ⟨%FE₃, %FO₃, ⟨%hids₃, %hLEf, %hacct₂⟩, Henv₃, Habs₃⟩
  · isplitl [Henv₂]
    · iexact Henv₂
    · iexact Habs₂
  have hacct := rbAcctList.cons hacct₁ hacct₂
  have hnd₃ : (Ω₃.abs.map RegionAbs.absId).Nodup := by rw [hids₃]; exact hnd₂
  have hp₀_half : p₀.toShrFrac.half = p₀.half.toShrFrac := Subtype.ext rfl
  let c : Loan → Bool := fun ℓ => v.containsBorrowShrRes ℓ
  let fA : FracMap := fun ℓ => if v.containsBorrowShrRes ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else none
  have hc_snd : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, c p.2 = Bool.false := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hno₁
    · exact hno_sp p.2 (List.mem_map_of_mem hp)
  have hp_fst : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, (f_pool p.1).isSome = Bool.true := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hp₀]; rfl
    · exact (hpool_res p.1 (hv_cls _ (hfst_v _ (List.mem_map_of_mem hp)))).isSome
  have hLP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, L' p.2 = L' p.1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hL'₁
    · exact hL'sp p hp
  have hSP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, S' p.2 = S' p.1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hS'₁
    · exact hS'sp p hp
  icases (rblg_pool_prep (GF := GF) (L' := L') (S' := S') (fA := fA) (pairs := (ℓ₀, ℓ₁) :: splits) (c := c)
      hls hcov hP_fst hP_snd hP_disj hp_fst hc_snd (fun ℓ h => by simp only [L', horig_other ℓ h]) hLP
      (fun ℓ h => by simp only [S', horig_other ℓ h]) hSP (fun _ => rfl)) $$ Hpool with
    ⟨⟨%ls₃, ⟨%hls₃, %hcov₃⟩, Hpool₃⟩, HfA⟩
  let pool₃ : FracMap := splitPoolMap c ((ℓ₀, ℓ₁) :: splits) f_pool
  let T₃ : FracMap := FracMap.add (foldEnvFrac Ω₃.env FE₃) (foldAbsFrac Ω₃.abs FO₃)
  obtain ⟨r, hr⟩ : ∃ r, optQpAdd (some p₀.toShrFrac.half) (T₃ ℓ₀) = some r := by
    cases T₃ ℓ₀ with
    | none => exact ⟨_, rfl⟩
    | some _ => exact ⟨_, rfl⟩
  let Gk : FracMap := fun ℓ =>
    if ℓ ∈ v_keep.allLoansShr then optQpAdd (pool₃ ℓ) (optQpAdd (T₃ ℓ) (fA ℓ)) else none
  let D : NFrac := embedLoans Gk v_keep
  have hst₁₂ : RbStRen ℓ₀ ℓ₁ Ω₁ Ω₂ := RbStRen.of_rewrite hrew hnd₁
  have hst : RblgStRen ℓ₀ ℓ₁ ((ℓ₀, ℓ₁) :: splits) v v_fresh Ω_l Ω₃ :=
    ((RblgStRen.of_step (.node (rb_valRewrites_refl _ _)) hlook hupd hnd).trans_rbStRen hP_disj
      List.mem_cons_self hst₁₂).trans_rewriteList hP_disj (fun p hp => List.mem_cons_of_mem _ hp) hrewSplits hnd₂
  have hne_abs : ∀ B ∈ Ω₃.abs, B.absId ≠ absId := fun B hB he => by
    have hm : B.absId ∈ Ω₃.abs.map RegionAbs.absId := List.mem_map_of_mem hB
    rw [hids₃, hids₂, hids₁] at hm
    obtain ⟨B₀, hB₀, hB₀id⟩ := List.mem_map.mp hm
    exact hfreshAbs ⟨B₀, hB₀, hB₀id.trans he⟩
  let FO'' : AbsId → FracMap := fun a =>
    if a == absId then FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA else FO₃ a
  have hfold := rb_core_fold (Ω₂ := Ω₃) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (FE' := FE₃) (FO' := FO₃) (FO'' := FO'') (pool₃ := pool₃)
    (fNew := FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA) (fun B hB => by simp [FO'', hne_abs B hB])
    (by simp [FO''])
  obtain ⟨htot, htot₁, htot₀, htot_sp⟩ := rblg_total (f_pool := f_pool) (pool₃ := pool₃) (fA := fA)
    (T := FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) (T' := T₃)
    (p₀ := p₀.toShrFrac) (c := c) hP_fst hP_snd hP_disj hp₀ hnoself hc_snd (fun _ => rfl) rfl hacct hT_none hr
  have hsingle_ne : ∀ (x : ShrFrac) ℓ, ℓ ≠ ℓ₁ → FracMap.single ℓ₁ x ℓ = none := fun x ℓ h => by
    simp [FracMap.single, h]
  have hnt : ∀ ℓ, ℓ ≠ ℓ₁ → FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ = optQpAdd (pool₃ ℓ) (optQpAdd (T₃ ℓ) (fA ℓ)) := fun ℓ h1 => by
    rw [hfold ℓ]; simp only [FracMap.add_apply, hsingle_ne _ ℓ h1, optQpAdd_none_left]; rfl
  have htot' : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ = ftot ℓ := fun ℓ h0 h1 => by
    have hne1 : ℓ ≠ ℓ₁ := fun e => h1 (e ▸ List.mem_cons_self)
    have := htot ℓ h0 h1
    rw [hfold ℓ]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ hne1] at this ⊢; exact this
  have htot₁' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ₁ = optQpAdd (ftot ℓ₀) (nfracToOpt D) := by
    rw [hfold ℓ₁]
    simp only [T₃, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte] at htot₁ ⊢
    rw [rblg_total_addN, htot₁]; rfl
  have htot₀' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ₀ = some r := by
    have := htot₀
    rw [hfold ℓ₀]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ₀ hne.symm] at this ⊢; exact this
  have hsp_ne₁ : ∀ p ∈ splits, p.1 ≠ ℓ₁ ∧ p.2 ≠ ℓ₁ := fun p hp =>
    ⟨fun e => hv_ne₁ p.1 (hfst_v _ (List.mem_map_of_mem hp)) e, hneSplits p hp⟩
  have htot_sp' : ∀ p ∈ splits, optQpAdd (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) p.1) (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) p.2) = ftot p.1 := fun p hp => by
    have := htot_sp p hp
    rw [hfold p.1, hfold p.2]
    simp only [FracMap.add_apply, hsingle_ne _ p.1 (hsp_ne₁ p hp).1, hsingle_ne _ p.2 (hsp_ne₁ p hp).2]
      at this ⊢
    exact this
  have hGk_nt : ∀ ℓ ∈ v_keep.allLoansShr, Gk ℓ = FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO'')) ℓ := fun ℓ hm => by
    have hne1 : ℓ ≠ ℓ₁ := fun he => by
      rcases hk_v ℓ (Val.mem_allLoansShr_iff.mp hm) with h | h
      · exact hv_ne₁ ℓ h he
      · exact hℓ₁sp (he ▸ h)
    rw [hnt ℓ hne1]; simp only [Gk, hm, ↓reduceIte]
  have hwf' := rblg_wf (regions := regions) hwf hrel hst hpart hlook hev_v hbound hρ_sym
  have hu₃ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₃ := fun ℓ => rb_atMostOne_of_pushAbs (hwf'.uniqueLoanShr ℓ)
  have hrbv : RbvStRen ((ℓ₀, ℓ₁) :: splits) Ω₁ Ω₃ :=
    ((RbvStRen.refl _ Ω₁).trans_rbStRen hP_disj List.mem_cons_self hst₁₂).trans_rewriteList hP_disj
      (fun p hp => List.mem_cons_of_mem _ hp) hrewSplits hnd₂
  have hsp_disj : ∀ p₁ ∈ splits, ∀ p₂ ∈ splits, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
    hP_disj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
  let X : FracMap := swapMap splits Gk
  have hX_pair : ∀ p ∈ splits, X p.1 = Gk p.2 ∧ X p.2 = Gk p.1 := fun p hp =>
    swapMap_pair hnd_fst hnodupSplits hsp_disj hp
  let Gks : FracMap := fun ℓ => if ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd then Gk ℓ else none
  have hembX : embedLoans X v_fresh = embedLoans Gks v_keep := by
    refine embedLoans_eq_of_splits hpart hnodupInner (fun ℓ hm hf => ⟨?_, ?_⟩) (fun p hp => ?_)
    · have hs : ℓ ∉ splits.map Prod.snd := fun hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
      exact swapMap_none hf hs
    · have hs : ℓ ∉ splits.map Prod.snd := fun hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
      simp only [Gks, hf, hs, or_self, ↓reduceIte]
    · have h1 : p.1 ∈ splits.map Prod.fst := List.mem_map_of_mem hp
      have h2 : p.2 ∈ splits.map Prod.snd := List.mem_map_of_mem hp
      simp only [Gks, h1, h2, true_or, or_true, ↓reduceIte]
      exact hX_pair p hp
  have hD_split : D = embedLoans Gkm v_keep + embedLoans Gks v_keep := by
    rw [← embedLoans_add]
    refine embedLoans_congr fun ℓ hk => ?_
    have hm := Val.mem_allLoansShr_iff.mpr hk
    rw [FracMap.add_apply]
    by_cases hsp : ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
    · rw [hGkm_sp ℓ hsp]; simp only [Gks, hsp, ↓reduceIte, optQpAdd_none_left]
    · have hf : ℓ ∉ splits.map Prod.fst := fun h' => hsp (.inl h')
      have hs : ℓ ∉ splits.map Prod.snd := fun h' => hsp (.inr h')
      have hv' : ℓ ∈ v.allLoansShr := (hk_v ℓ hk).resolve_right hs
      have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
      have h1 : ℓ ≠ ℓ₁ := hv_ne₁ ℓ hv'
      simp only [Gks, hf, hs, or_self, ↓reduceIte, optQpAdd_none_right, Gkm, hm, not_false_eq_true, and_self]
      rw [hGk_nt ℓ hm]
      exact htot' ℓ (by simp [h0, hf]) (by simp [h1, hs])
  have hLEf' : foldEnvFrac Ω₃.env LE₁ = foldEnvFrac Ω₁.env LE₁ := hLEf.trans (rb_rewrite_foldEnv hrew LE₁)
  have hpos_node : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hmovedv : ∀ ℓ ∈ v.allLoansShr, v_fresh.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnf => rblg_zero_of_update (hwf.uniqueLoanShr ℓ) hlook hupd huniq (hpos_node ℓ hm) (by
      have hne1 : ℓ ≠ ℓ₁ := hv_ne₁ ℓ hm
      have : ¬ 1 ≤ v_fresh.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
      simp only [Val.countLoanShr, beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hpool3_pos : ∀ p ∈ splits, optFracIsPos (pool₃ p.1) ∧ optFracIsPos (pool₃ p.2) := fun p hp => by
    have hpm := List.mem_cons_of_mem (ℓ₀, ℓ₁) hp
    have hmp := splitPairsOnly_mem_pair
      (f := fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) hP_fst hP_snd hP_disj hpm
    have hpos1 : optFracIsPos (f_pool p.1) := hpool_res p.1 (hv_cls _ (hfst_v _ (List.mem_map_of_mem hp)))
    have hpos0 : optFracIsPos ((fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) p.1) := by
      simp only; split
      · exact optFracIsPos_map_half hpos1
      · exact hpos1
    refine ⟨?_, ?_⟩
    · show optFracIsPos (splitPairsOnly _ _ p.1); rw [hmp.1]; exact optFracIsPos_map_half hpos0
    · show optFracIsPos (splitPairsOnly _ _ p.2); rw [hmp.2]; exact optFracIsPos_map_half hpos0
  have hNT_pos : ∀ p ∈ splits, (∃ q : PosFrac, optQpLe (some q.toShrFrac) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) p.1)) ∧
      (∃ q : PosFrac, optQpLe (some q.toShrFrac) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) p.2)) := fun p hp => by
    obtain ⟨h1, h2⟩ := hpool3_pos p hp
    obtain ⟨q1, hq1⟩ := optFracIsPos_iff.mp h1
    obtain ⟨q2, hq2⟩ := optFracIsPos_iff.mp h2
    refine ⟨⟨q1, ?_⟩, ⟨q2, ?_⟩⟩
    · rw [hnt p.1 (hsp_ne₁ p hp).1, ← hq1]; exact optQpLe_add_left _ _
    · rw [hnt p.2 (hsp_ne₁ p hp).2, ← hq2]; exact optQpLe_add_left _ _
  obtain ⟨-, hskel_k⟩ := SharedReborrowVal.shrSkel hpart hnodupSplits hdisj_sp
  ihave #HagK : TriplesAddrAgree (GF := GF) L' S' (valShrTriples (.loanShr ℓ₀ v_keep)) $$ [Hag]
  · iapply (TriplesAddrAgree.transfer (L := L') (L' := L') (S := S') (S' := S')
      (R := valShrTriples (.loanShr ℓ₀ v)) fun ℓs p ℓ hT => ?_) $$ Hag
    rcases hT with ⟨rfl, hn⟩ | hT
    · exact ⟨ℓs, splitRen splits ℓ, .inl ⟨rfl, hskel_k.1 ℓ p hn⟩, rfl, (rblg_L_origSplit hL'sp ℓ).symm, rfl⟩
    · exact ⟨splitRen splits ℓs, splitRen splits ℓ, .inr (hskel_k.2 ℓs p ℓ hT),
        (rblg_L_origSplit hL'sp ℓs).symm, (rblg_L_origSplit hL'sp ℓ).symm, (rblg_L_origSplit hS'sp ℓs).symm⟩
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L') (S := S')
      (R := valShrTriples (.loanShr ℓ₀ v_keep)) hS'₀) $$ [HagK Haddr₀']
  · iframe HagK Haddr₀'
  ihave #HNk := (NodesAddrAgree.transfer (GF := GF) (L := L') (L' := L') (a := a₀) (u := u_pl)
      (N := fun ℓ p => valShrTriples (.loanShr ℓ₀ v_keep) ℓ₀ p ℓ) (N' := valShrNodes v_keep)
      fun ℓ' p h => ⟨ℓ', .inl ⟨rfl, h⟩, rfl⟩) $$ HN0
  ihave #Haddr₁ : L' ℓ₁ ↦addr a₀ $$ []
  · rw [hL'₁]; iexact Haddr₀'
  have hmoved_sp : ∀ ℓ ∈ splits.map Prod.snd, v_fresh.containsLoanShr ℓ = Bool.false →
      ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm hnf => by
    have hz : IsZeroOf (Val.countLoanShr ℓ) Ω_l := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfr_sp' ℓ hm (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hz hlook
      hupd huniq ?_)
    have hne1 : ℓ ≠ ℓ₁ := fun he => hℓ₁sp (he ▸ hm)
    have : ¬ 1 ≤ v_fresh.countLoanShr ℓ := fun h1 => by
      rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
    simp only [Val.countLoanShr, beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hren_v : ∀ ℓ, ℓ ∈ v.allLoansShr → splitRen splits ℓ = ℓ := fun ℓ hm =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
  have hsplit_side : ∀ p ∈ splits, (v_keep.containsLoanShr p.1 = Bool.true ∧ v_fresh.containsLoanShr p.2 = Bool.true)
      ∨ (v_keep.containsLoanShr p.2 = Bool.true ∧ v_fresh.containsLoanShr p.1 = Bool.true) :=
    fun p hp => (hsp_char p hp).2
  ihave Hst2 : ∃ (LE₃ : Ident → FracMap) (FR₃ : AbsId → FracMap),
      ⌜(∀ ℓ, (∃ id w, Ω₃ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
          foldEnvFrac Ω₃.env LE₃ ℓ = (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) ℓ) ∧
       (∀ B ∈ Ω₃.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → optQpLe (FR₃ B.absId ℓ) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) ℓ))⌝ ∗
      ([∗map] id ↦ w ∈ Ω₃.env, OwnIdEntry (GF := GF) L' S' ρ' uMap bMap FE₃ LE₃ id w) ∗
      OwnAbsList (GF := GF) E prog_hllc L' S' ρ' FR₃ FO₃ Ω₃.abs $$ [Henv₃ Habs₃]
  · cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_r, v_r', vh, hget₁, hlk₁, hFR₁, hLE₁x⟩ := hXenv hia
      obtain ⟨v_r₃, hget₃, hvr⟩ := hrbv.env_fwd hget₁
      obtain ⟨w₃', hlk₃, hw₃⟩ := rblg_vr_lookup hvr hlk₁
      obtain ⟨w₃, rfl, hvf₃⟩ : ∃ w₃, w₃' = .loanShr ℓ₁ w₃ ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) v_fresh w₃ := by
        cases hw₃; exact ⟨_, rfl, by assumption⟩
      have hcw₃ : ∀ ℓ, w₃.containsLoanShr ℓ = v_fresh.containsLoanShr ℓ := (rb_valRewrites_props hvf₃).2.1
      have hnd_w₃ : w₃.allLoansShr.Nodup := by rw [rblg_vr_allLoansShr hvf₃]; exact hnd_f
      obtain ⟨id₀, v_r, v_r'', _, hget, hvl, -, -⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      have hexv : ∀ ℓ ∈ v.allLoansShr, ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true := fun ℓ hm =>
        ⟨id₀, v_r, hget, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])⟩
      have hsrc_v : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hc => by
        rcases hf_v ℓ hc with hm | hs
        · rw [hren_v ℓ hm]; exact hm
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq]
          exact (hsp_char q hq).1
      have hLE₁f : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → LE₁ id_r ℓ = ftot (splitRen splits ℓ) :=
        fun ℓ hc => (hLE₁x ℓ hc).trans (hshr_e _ (hexv _ (hsrc_v ℓ hc))).symm
      have hGk_some : ∀ ℓ x, Gk ℓ = some x → ℓ ∈ v_keep.allLoansShr := fun ℓ x h => by
        simp only [Gk] at h; split at h
        · assumption
        · cases h
      have hXlt : ∀ ℓ ∈ w₃.allLoansShr, ∀ x, X ℓ = some x →
          ∃ g, LE₁ id_r ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val := fun ℓ hm x hx => by
        have hcf : v_fresh.containsLoanShr ℓ = Bool.true := by
          rw [← hcw₃]; exact Val.mem_allLoansShr_iff.mp hm
        rw [hLE₁f ℓ hcf]
        by_cases hs : ℓ ∈ splits.map Prod.snd
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq]
          rw [(hX_pair q hq).2] at hx
          have hk := hGk_some _ _ hx
          rw [hGk_nt _ hk] at hx
          obtain ⟨qq, hqq⟩ := (hNT_pos q hq).2
          exact rblg_strict (htot_sp' q hq) hqq x hx
        · by_cases hf : ℓ ∈ splits.map Prod.fst
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
            rw [show splitRen splits q.1 = q.1 from origSplit_eq_self_of_not_mem hs]
            rw [(hX_pair q hq).1] at hx
            have hk := hGk_some _ _ hx
            rw [hGk_nt _ hk] at hx
            obtain ⟨qq, hqq⟩ := (hNT_pos q hq).1
            exact rblg_strict ((optQpAdd_comm _ _).trans (htot_sp' q hq)) hqq x hx
          · have : X ℓ = none := swapMap_none hf hs
            rw [this] at hx; cases hx
      icases (rblg_stage2_env (GF := GF) (Ω := Ω₃) hget₃ hlk₃ hu₃ hnd_w₃ X hXlt) $$ Henv₃ with
        ⟨%LE₃, ⟨%hf₁, %hfw, %hfo⟩, Henv₃'⟩
      iexists LE₃, FR₁
      isplitl []
      · ipureintro
        refine ⟨fun ℓ ⟨id, w, hg, hc⟩ => ?_, fun B hB ℓ hc => ?_⟩
        · obtain ⟨w₁, hg₁, hr₁⟩ := hrbv.env_bwd hg
          have hc₁ : w₁.containsLoanShr ℓ = Bool.true := by rw [← (rb_valRewrites_props hr₁).2.1 ℓ]; exact hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inl ⟨id, w₁, hg₁, hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          rcases hNE ℓ ⟨id, w₁, hg₁, hc₁⟩ with ⟨hℓ1, hns, hexl, hfe⟩ | ⟨rfl, hexl, hfe⟩ | ⟨hs, hexl, hfe⟩
          · have hft : foldEnvFrac Ω_l.env loanFracsEnv ℓ = ftot ℓ := (hshr_e ℓ hexl).symm
            cases hw : w₃.containsLoanShr ℓ
            · have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hmovedv ℓ (hfst_v ℓ hf)
                (by rw [← hcw₃]; exact hw) hcl₁
              rw [hfo ℓ hℓ1 hw, hLEf', hfe, hft]
              exact (htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])).symm
            · rw [hfw ℓ hw, hLEf', hfe, hft]
              by_cases hf : ℓ ∈ splits.map Prod.fst
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
                have hcf : v_fresh.containsLoanShr q.1 = Bool.true := by rw [← hcw₃]; exact hw
                have hk2 : q.2 ∈ v_keep.allLoansShr := by
                  rcases hsplit_side q hq with ⟨hk1, -⟩ | ⟨hk2, -⟩
                  · rw [hdisj q.1 hk1] at hcf; cases hcf
                  · exact Val.mem_allLoansShr_iff.mpr hk2
                rw [(hX_pair q hq).1, hGk_nt _ hk2]
                exact rblg_sub_eq (htot_sp' q hq)
              · rw [show X ℓ = none from swapMap_none hf hns, optToNFrac_none]
                have : nfracToOpt (NFrac.sub (optToNFrac (ftot ℓ)) 0) = ftot ℓ := by
                  have h' := optQpSub_none_right (ftot ℓ); simp only [optQpSub, optToNFrac_none] at h'; exact h'
                rw [this]; exact (htot' ℓ (by simp [hℓ0, hf]) (by simp [hℓ1, hns])).symm
          · rw [hf₁, hLEf', hfe, htot₁', hD_split, rblg_vr_embedLoans X hvf₃, hembX,
              show foldEnvFrac Ω_l.env loanFracsEnv ℓ₀ = ftot ℓ₀ from (hshr_e ℓ₀ hexl).symm]
            apply optToNFrac_inj
            simp only [optToNFrac_add, optToNFrac_nfracToOpt, NFrac.add_assoc]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
            have hcf : v_fresh.containsLoanShr q.2 = Bool.true := by
              cases hcf' : v_fresh.containsLoanShr q.2
              · exact absurd hcl₁ (hmoved_sp q.2 hs hcf')
              · rfl
            have hk1 : q.1 ∈ v_keep.allLoansShr := by
              rcases hsplit_side q hq with ⟨hk1, -⟩ | ⟨hk2, -⟩
              · exact Val.mem_allLoansShr_iff.mpr hk1
              · rw [hdisj q.2 hk2] at hcf; cases hcf
            have hren : splitRen splits q.2 = q.1 := origSplit_eq_of_mem hnodupSplits hq
            rw [hren] at hfe hexl
            rw [hfw q.2 (by rw [hcw₃]; exact hcf), hLEf', hfe,
              show foldEnvFrac Ω_l.env loanFracsEnv q.1 = ftot q.1 from (hshr_e q.1 hexl).symm,
              (hX_pair q hq).2, hGk_nt _ hk1]
            exact rblg_sub_eq ((optQpAdd_comm _ _).trans (htot_sp' q hq))
        · obtain ⟨B₁, hB₁, hid₁, hvals⟩ := rbv_forall₂_mem_right hrbv.abs B hB
          have hc₁ : B₁.containsLoanShr ℓ = Bool.true :=
            (rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ)
              (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ) hvals).symm.trans hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inr ⟨B₁, hB₁, hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          rw [← hid₁]
          obtain ⟨B₀, hB₀, hid₀, hcase⟩ := hNA B₁ hB₁ ℓ hc₁
          rcases hcase with ⟨hℓ1, hcs, hfr₀⟩ | ⟨rfl, hc₀, -, -⟩
          · rw [hfr₀]
            rcases hcs with hc₀ | hs
            · have hns : ℓ ∉ splits.map Prod.snd := fun hs =>
                hfr_sp' ℓ hs (.inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr hc₀⟩)
              have hnf : ℓ ∉ splits.map Prod.fst := fun hf => by
                rw [rblg_env_hole_no_abs hia hlook huniq (hwf.uniqueLoanShr ℓ) (hpos_node ℓ (hfst_v ℓ hf)) B₀
                  hB₀] at hc₀
                cases hc₀
              rw [htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])]
              exact hshr_a ℓ B₀ hB₀ hc₀
            · have : fracsReq B₀.absId ℓ = none := by
                cases hq : fracsReq B₀.absId ℓ with
                | none => rfl
                | some _ =>
                  exact absurd (.inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr
                    (hreqdom B₀ hB₀ ℓ (by simp [hq]))⟩) (hfr_sp' ℓ hs)
              rw [this]; trivial
          · exfalso
            have := rblg_env_hole_no_abs hia hlook huniq (hwf.uniqueLoanShr ℓ₀) (by simp [Val.countLoanShr]) B₀ hB₀
            rw [this] at hc₀; cases hc₀
      isplitl [Henv₃']; · iexact Henv₃'
      · iexact Habs₃
    | true =>
      obtain ⟨bid, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have hB : B ∈ Ω_l.abs := List.mem_of_find?_eq_some hfind
      have hBid : B.absId = bid := by simpa using List.find?_some hfind
      obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h_loan) hvl (.loanShr ℓ₁ v_fresh)
      rw [hvu] at hupd''; cases hupd''
      let B₁ : RegionAbs := { B with vals := B.vals.set idx v_r' }
      have hB₁ : B₁ ∈ Ω₁.abs := by
        rw [hΩ₁]; simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B₁, hBid]⟩
      have hmem_set : v_r' ∈ B₁.vals := List.mem_of_getElem? (i := idx) (by
        simp [B₁, (List.getElem?_eq_some_iff.mp hidx).1])
      have hB₁c : ∀ ℓ, (Val.loanShr ℓ₁ v_fresh).containsLoanShr ℓ = Bool.true →
          B₁.containsLoanShr ℓ = Bool.true := fun ℓ hc =>
        List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' hc⟩
      obtain ⟨B₃, hB₃, hid₃, hvals₃⟩ := rbv_forall₂_mem_left hrbv.abs B₁ hB₁
      have hB₃c : ∀ ℓ, B₃.containsLoanShr ℓ = B₁.containsLoanShr ℓ := fun ℓ =>
        rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ)
          hvals₃
      obtain ⟨B₀, hB₀, hid₀, hcase₀⟩ := hNA B₁ hB₁ ℓ₁ (hB₁c ℓ₁ (by simp [Val.containsLoanShr]))
      have hB₀B : B₀ = B := abs_eq_of_nodup_absId hnd hB₀ hB (by rw [hid₀])
      subst hB₀B
      obtain ⟨-, hc₀, hdom₀, hFR₁ℓ₁⟩ := hcase₀.resolve_left (fun h => h.1 rfl)
      let orient : Loan × Loan → Loan × Loan := fun p =>
        if v_keep.containsLoanShr p.1 = Bool.true then (p.1, p.2) else (p.2, p.1)
      have horient : ∀ p, orient p = (p.1, p.2) ∨ orient p = (p.2, p.1) := fun p => by
        simp only [orient]; split
        · exact .inl rfl
        · exact .inr rfl
      obtain ⟨hxs_nd₁, hxs_nd₂⟩ := rblg_orient_nodup orient horient hnd_fst hnodupSplits hsp_disj
      have horient_kf : ∀ p ∈ splits, v_keep.containsLoanShr (orient p).1 = Bool.true ∧
          v_fresh.containsLoanShr (orient p).2 = Bool.true := fun p hp => by
        simp only [orient]
        rcases hsplit_side p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨?_, ?_⟩ <;> simp [h1, h2]
        · have : v_keep.containsLoanShr p.1 = Bool.false := by
            cases hk : v_keep.containsLoanShr p.1
            · rfl
            · rw [hdisj p.1 hk] at h2; cases h2
          refine ⟨?_, ?_⟩ <;> simp [this, h1, h2]
      have hren1 : ∀ p ∈ splits, splitRen splits p.1 = p.1 := fun p hp =>
        origSplit_eq_self_of_not_mem fun hs => by
          obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hs; exact hsp_disj q hq p hp hqe
      have hren2 : ∀ p ∈ splits, splitRen splits p.2 = p.1 := fun p hp => origSplit_eq_of_mem hnodupSplits hp
      have horient_src : ∀ p ∈ splits, splitRen splits (orient p).1 = p.1 ∧ splitRen splits (orient p).2 = p.1 :=
        fun p hp => by
          rcases horient p with h | h <;> rw [h]
          · exact ⟨hren1 p hp, hren2 p hp⟩
          · exact ⟨hren2 p hp, hren1 p hp⟩
      have horient_swap : ∀ p ∈ splits, ∀ G : FracMap, swapMap splits G (orient p).1 = G (orient p).2 :=
        fun p hp G => by
          rcases horient p with h | h <;> rw [h]
          · exact (swapMap_pair hnd_fst hnodupSplits hsp_disj hp).1
          · exact (swapMap_pair hnd_fst hnodupSplits hsp_disj hp).2
      have hkf_ne : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ∉ v_keep.allLoansShr := fun ℓ hf hm => by
        rw [hdisj ℓ (Val.mem_allLoansShr_iff.mp hm)] at hf; cases hf
      have hname_ne₁ : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) → ℓ ≠ ℓ₁ := fun ℓ hn he => by
        subst he
        rcases hn with hf | hs
        · exact hv_ne₁ _ (hfst_v _ hf) rfl
        · exact hℓ₁sp hs
      have hxs_A : ∀ q ∈ splits.map orient, q.1 ∈ v_keep.allLoansShr := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact Val.mem_allLoansShr_iff.mpr (horient_kf p hp).1
      have hxs_X : ∀ q ∈ splits.map orient, q.2 ∉ v_keep.allLoansShr ∧ q.2 ≠ ℓ₁ := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        refine ⟨hkf_ne _ (horient_kf p hp).2, hname_ne₁ _ ?_⟩
        rcases horient p with h | h <;> rw [h]
        · exact .inr (List.mem_map_of_mem hp)
        · exact .inl (List.mem_map_of_mem hp)
      have hxs_LS : ∀ q ∈ splits.map orient, L' q.2 = L' q.1 ∧ S' q.2 = S' q.1 := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        rcases horient p with h | h <;> rw [h]
        · exact ⟨hL'sp p hp, hS'sp p hp⟩
        · exact ⟨(hL'sp p hp).symm, (hS'sp p hp).symm⟩
      have hname_k : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) →
          ℓ ∈ v_keep.allLoansShr → ℓ ∈ (splits.map orient).map Prod.fst := fun ℓ hn hk => by
        have key : ∀ p ∈ splits, (ℓ = p.1 ∨ ℓ = p.2) → ℓ ∈ (splits.map orient).map Prod.fst := fun p hp he => by
          refine List.mem_map.mpr ⟨orient p, List.mem_map_of_mem hp, ?_⟩
          have hkk := (horient_kf p hp).1; have hff := (horient_kf p hp).2
          rcases horient p with h | h <;> rw [h] at hkk hff ⊢ <;> rcases he with rfl | rfl
          · rfl
          · exact absurd hk (hkf_ne _ hff)
          · exact absurd hk (hkf_ne _ hff)
          · rfl
        rcases hn with hf | hs
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact key p hp (.inl rfl)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact key p hp (.inr rfl)
      have hname_f : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) →
          ℓ ∉ v_keep.allLoansShr → ℓ ∈ (splits.map orient).map Prod.snd := fun ℓ hn hk => by
        have key : ∀ p ∈ splits, (ℓ = p.1 ∨ ℓ = p.2) → ℓ ∈ (splits.map orient).map Prod.snd := fun p hp he => by
          refine List.mem_map.mpr ⟨orient p, List.mem_map_of_mem hp, ?_⟩
          have hkk := (horient_kf p hp).1
          rcases horient p with h | h <;> rw [h] at hkk ⊢ <;> rcases he with rfl | rfl
          · exact absurd (Val.mem_allLoansShr_iff.mpr hkk) hk
          · rfl
          · rfl
          · exact absurd (Val.mem_allLoansShr_iff.mpr hkk) hk
        rcases hn with hf | hs
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact key p hp (.inl rfl)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact key p hp (.inr rfl)
      have hB₁id : B₁.absId = B₀.absId := rfl
      have hFR_le : ∀ ℓ, optQpLe (fracsReq B₀.absId ℓ) (ftot ℓ) := fun ℓ => by
        cases hq : fracsReq B₀.absId ℓ with
        | none => trivial
        | some _ => rw [← hq]; exact hshr_a ℓ B₀ hB₀ (hdom₀ ℓ (by simp [hq]))
      have hFR_snd : ∀ ℓ ∈ splits.map Prod.snd, fracsReq B₀.absId ℓ = none := fun ℓ hs => by
        cases hq : fracsReq B₀.absId ℓ with
        | none => rfl
        | some _ => exact absurd (.inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr
            (hdom₀ ℓ (by simp [hq]))⟩) (hfr_sp' ℓ hs)
      have hFR₁_f : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → FR₁ B₁.absId ℓ = fracsReq B₀.absId ℓ := fun ℓ hf => by
        have hcB : B₁.containsLoanShr ℓ = Bool.true := hB₁c ℓ (by simp [Val.containsLoanShr, hf])
        obtain ⟨B₀', hB₀', hid', hcase'⟩ := hNA B₁ hB₁ ℓ hcB
        have hne1 : ℓ ≠ ℓ₁ := fun he => by
          rcases hf_v ℓ hf with h | h
          · exact hv_ne₁ ℓ h he
          · exact hℓ₁sp (he ▸ h)
        have hB' : B₀' = B₀ := abs_eq_of_nodup_absId hnd hB₀' hB₀ (by rw [hid'])
        subst hB'
        rcases hcase' with ⟨-, -, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h hne1
      let M : FracMap := fun ℓ' => if ℓ' ∈ v_keep.allLoansShr then fracsReq B₀.absId ℓ' else none
      let K : FracMap := fun ℓ =>
        if ℓ ∈ v_keep.allLoansShr ∧ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd)
        then optQpSub (fracsReq B₀.absId (splitRen splits ℓ)) (swapMap splits (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) ℓ) else M ℓ
      let gnew : FracMap := fun ℓ =>
        if ℓ = ℓ₁ then optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans K v_keep))
        else if (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_keep.allLoansShr then
          optQpSub (fracsReq B₀.absId (splitRen splits ℓ))
            (optQpSub (fracsReq B₀.absId (splitRen splits ℓ)) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) ℓ))
        else FR₁ B₃.absId ℓ
      have hname_of : ∀ p ∈ splits, ((orient p).1 ∈ splits.map Prod.fst ∨ (orient p).1 ∈ splits.map Prod.snd) ∧
          ((orient p).2 ∈ splits.map Prod.fst ∨ (orient p).2 ∈ splits.map Prod.snd) := fun p hp => by
        rcases horient p with h | h <;> rw [h]
        · exact ⟨.inl (List.mem_map_of_mem hp), .inr (List.mem_map_of_mem hp)⟩
        · exact ⟨.inr (List.mem_map_of_mem hp), .inl (List.mem_map_of_mem hp)⟩
      have hsum_p : ∀ p ∈ splits, optQpLe (fracsReq B₀.absId p.1)
          (optQpAdd ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).2)) := fun p hp => by
        have h' : optQpAdd ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).2) = ftot p.1 := by
          rcases horient p with h | h <;> rw [h]
          · exact htot_sp' p hp
          · exact (optQpAdd_comm _ _).trans (htot_sp' p hp)
        rw [h']; exact hFR_le p.1
      have hK : ∀ ℓ, ℓ ∉ (splits.map orient).map Prod.fst → M ℓ = K ℓ := fun ℓ hn => by
        have hnot : ¬ (ℓ ∈ v_keep.allLoansShr ∧ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd)) :=
          fun h' => hn (hname_k ℓ h'.2 h'.1)
        simp only [K]
        split
        · next h' => exact absurd h' hnot
        · rfl
      have hbal : ∀ q ∈ splits.map orient,
          optQpAdd (K q.1) (gnew q.2) = optQpAdd (M q.1) (FR₁ B₃.absId q.2) := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have hkm : (orient p).1 ∈ v_keep.allLoansShr := Val.mem_allLoansShr_iff.mpr (horient_kf p hp).1
        have hfm : (orient p).2 ∉ v_keep.allLoansShr := hkf_ne _ (horient_kf p hp).2
        have hne2 : (orient p).2 ≠ ℓ₁ := hname_ne₁ _ (hname_of p hp).2
        have hK1 : K (orient p).1 = optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).2) := by
          simp only [K, hkm, (hname_of p hp).1, and_self, ↓reduceIte, (horient_src p hp).1,
            horient_swap p hp]
        have hg2 : gnew (orient p).2 =
            optQpSub (fracsReq B₀.absId p.1) (optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).2)) := by
          simp only [gnew, hne2, (hname_of p hp).2, hfm, not_false_eq_true, and_self, ↓reduceIte,
            (horient_src p hp).2]
        have hM1 : M (orient p).1 = fracsReq B₀.absId (orient p).1 := by simp only [M, hkm, ↓reduceIte]
        have hF2 : FR₁ B₃.absId (orient p).2 = fracsReq B₀.absId (orient p).2 := by
          rw [← hid₃]; exact hFR₁_f _ (horient_kf p hp).2
        rw [hK1, hg2, (rblg_min_split _ _ _ (hsum_p p hp)).2.2, hM1, hF2]
        have hsnd : fracsReq B₀.absId p.2 = none := hFR_snd p.2 (List.mem_map_of_mem hp)
        rcases horient p with h | h <;> simp only [h, hsnd, optQpAdd_none_left, optQpAdd_none_right]
      have hg'₁ : FR₁ B₃.absId ℓ₁ = optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans M v_keep)) := by
        rw [← hid₃]; exact hFR₁ℓ₁
      have hg₁ : gnew ℓ₁ = optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans K v_keep)) := by
        simp only [gnew, ↓reduceIte]
      have hgo : ∀ ℓ, ℓ ≠ ℓ₁ → ℓ ∉ (splits.map orient).map Prod.snd → FR₁ B₃.absId ℓ = gnew ℓ :=
        fun ℓ h1 h2 => by
          have hnot : ¬ ((ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_keep.allLoansShr) :=
            fun h' => h2 (hname_f ℓ h'.1 h'.2)
          simp only [gnew, h1, ↓reduceIte]
          split
          · next h' => exact absurd h' hnot
          · rfl
      have hdom : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ (splits.map orient).map Prod.snd) → (gnew ℓ).isSome = Bool.true →
          B₃.containsLoanShr ℓ = Bool.true := fun ℓ hℓ _ => by
        rw [hB₃c]
        rcases hℓ with rfl | hs
        · exact hB₁c _ (by simp [Val.containsLoanShr])
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact hB₁c _ (by simp [Val.containsLoanShr, (horient_kf p hp).2])
      have hℓ₁k : ℓ₁ ∉ v_keep.allLoansShr := fun hm => by
        rcases hk_v ℓ₁ (Val.mem_allLoansShr_iff.mp hm) with h | h
        · exact hℓ₁v h
        · exact hℓ₁sp h
      have hK_or : ∀ p ∈ splits, K (orient p).1 = optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).2) :=
        fun p hp => by
          simp only [K, Val.mem_allLoansShr_iff.mpr (horient_kf p hp).1, (hname_of p hp).1, and_self,
            ↓reduceIte, (horient_src p hp).1, horient_swap p hp]
      have hg_or : ∀ p ∈ splits, gnew (orient p).2 =
          optQpSub (fracsReq B₀.absId p.1) (optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) (orient p).2)) :=
        fun p hp => by
          simp only [gnew, hname_ne₁ _ (hname_of p hp).2, (hname_of p hp).2, hkf_ne _ (horient_kf p hp).2,
            not_false_eq_true, and_self, ↓reduceIte, (horient_src p hp).2]
      have hB₀v : ∀ ℓ ∈ v.allLoansShr, B₀.containsLoanShr ℓ = Bool.true := fun ℓ hm =>
        List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
          rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])⟩
      ihave Habs₄ := (rblg_stage2_abs (GF := GF) (E := E) (prog_hllc := prog_hllc) (ρ := ρ') (FR := FR₁)
          (FO := FO₃) hnd₃ hB₃ (hS'₁.trans hS'₀) (SharedReborrowVal.noBorrowMutVal hpart).2.1 hmk hnd_k hℓ₁k
          (splits.map orient) hxs_A hxs_X hxs_nd₁ hxs_nd₂ hxs_LS (Y := fracsReq B₀.absId ℓ₀) hK hbal hg₁ hg'₁
          hgo hdom) $$ [Habs₃]
      · isplitl []; · iexact Haddr₁
        isplitl []; · iexact HNk
        iexact Habs₃
      iexists LE₁, (fun a => if a == B₃.absId then gnew else FR₁ a)
      isplitl []
      · ipureintro
        refine ⟨fun ℓ ⟨id, w, hg, hc⟩ => ?_, fun B' hB' ℓ hc => ?_⟩
        · obtain ⟨w₁, hg₁, hr₁⟩ := hrbv.env_bwd hg
          have hc₁ : w₁.containsLoanShr ℓ = Bool.true := by rw [← (rb_valRewrites_props hr₁).2.1 ℓ]; exact hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inl ⟨id, w₁, hg₁, hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          have hnoenv : ∀ ℓ', 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ' →
              ¬ ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ' = Bool.true := fun ℓ' hpos ⟨id', w', hg', hc'⟩ => by
            rw [rblg_abs_hole_no_env hia hlook huniq (hwf.uniqueLoanShr ℓ') hpos id' w' hg'] at hc'; cases hc'
          rcases hNE ℓ ⟨id, w₁, hg₁, hc₁⟩ with ⟨hℓ1, hns, hexl, hfe⟩ | ⟨-, hexl, -⟩ | ⟨hs, hexl, -⟩
          · have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hnoenv ℓ (hpos_node ℓ (hfst_v ℓ hf)) hexl
            rw [hLEf', hfe, show foldEnvFrac Ω_l.env loanFracsEnv ℓ = ftot ℓ from (hshr_e ℓ hexl).symm]
            exact (htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])).symm
          · exact absurd hexl (hnoenv ℓ₀ (by simp [Val.countLoanShr]))
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
            rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq] at hexl
            exact absurd hexl (hnoenv q.1 (hpos_node q.1 (hsp_char q hq).1))
        · obtain ⟨B₁', hB₁', hid₁', hvals'⟩ := rbv_forall₂_mem_right hrbv.abs B' hB'
          have hc₁ : B₁'.containsLoanShr ℓ = Bool.true :=
            (rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ)
              (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ) hvals').symm.trans hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inr ⟨B₁', hB₁', hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          obtain ⟨B₀', hB₀', hid₀', hcase⟩ := hNA B₁' hB₁' ℓ hc₁
          have hnk : ℓ ∉ v_keep.allLoansShr := fun hk => by
            have hnf : v_fresh.containsLoanShr ℓ = Bool.false := by
              cases h' : v_fresh.containsLoanShr ℓ
              · rfl
              · exact absurd hk (hkf_ne ℓ h')
            rcases hk_v ℓ (Val.mem_allLoansShr_iff.mp hk) with hv' | hs
            · exact hmovedv ℓ hv' hnf hcl₁
            · exact hmoved_sp ℓ hs hnf hcl₁
          have hother : ℓ ≠ ℓ₁ → ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
              optQpLe (FR₁ B'.absId ℓ) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).env FE₃) (foldAbsFrac (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).abs FO''))) ℓ) := fun hℓ1 hnf hns => by
            rw [← hid₁']
            rcases hcase with ⟨-, hcs, hfr₀⟩ | ⟨h1, -⟩
            · rw [hfr₀, htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])]
              exact hshr_a ℓ B₀' hB₀' (hcs.resolve_right hns)
            · exact absurd h1 hℓ1
          by_cases hBB : B'.absId = B₃.absId
          · simp only [hBB, beq_self_eq_true, ↓reduceIte]
            by_cases h1 : ℓ = ℓ₁
            · rw [h1, hg₁, htot₁']
              refine optQpLe_trans (rblg_optQpLe_add_right (hFR_le ℓ₀))
                (rblg_optQpLe_addN (embedLoans_mono (F := K) (G := Gk) fun ℓ' hk' => ?_))
              have hkm : ℓ' ∈ v_keep.allLoansShr := Val.mem_allLoansShr_iff.mpr hk'
              rw [hGk_nt ℓ' hkm]
              by_cases hn : ℓ' ∈ splits.map Prod.fst ∨ ℓ' ∈ splits.map Prod.snd
              · obtain ⟨q, hq, hq1⟩ := List.mem_map.mp (hname_k ℓ' hn hkm)
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                subst hq1
                rw [hK_or p hp]; exact (rblg_min_split _ _ _ (hsum_p p hp)).1
              · have hf : ℓ' ∉ splits.map Prod.fst := fun h' => hn (.inl h')
                have hs : ℓ' ∉ splits.map Prod.snd := fun h' => hn (.inr h')
                have hv' : ℓ' ∈ v.allLoansShr := (hk_v ℓ' hk').resolve_right hs
                have h0 : ℓ' ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
                have h1' : ℓ' ≠ ℓ₁ := hv_ne₁ ℓ' hv'
                have hKM : K ℓ' = fracsReq B₀.absId ℓ' := by
                  simp only [K, M, hkm, hf, hs, or_self, and_false, ↓reduceIte]
                rw [hKM, htot' ℓ' (by simp [h0, hf]) (by simp [h1', hs])]
                exact hFR_le ℓ'
            · by_cases hX : (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_keep.allLoansShr
              · obtain ⟨q, hq, hq2⟩ := List.mem_map.mp (hname_f ℓ hX.1 hX.2)
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                subst hq2
                rw [hg_or p hp]; exact (rblg_min_split _ _ _ (hsum_p p hp)).2.1
              · have hn : ¬ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) := fun h' => hX ⟨h', hnk⟩
                rw [← hgo ℓ h1 (fun h' => hn (rblg_orient_names orient horient (.inr h'))), ← hBB]
                exact hother h1 (fun h' => hn (.inl h')) (fun h' => hn (.inr h'))
          · simp only [beq_false_of_ne hBB, Bool.false_eq_true, ↓reduceIte]
            have hsame : ∀ ℓ', B₀'.containsLoanShr ℓ' = Bool.true → B₀.containsLoanShr ℓ' = Bool.true → False :=
              fun ℓ' c₁ c₂ => hBB (by
                rw [← hid₁', ← hid₀', rblg_abs_same (hwf.uniqueLoanShr ℓ') hB₀' hB₀ c₁ c₂]; exact hid₃)
            by_cases h1 : ℓ = ℓ₁
            · rcases hcase with ⟨h1', -⟩ | ⟨-, hc₀', -, -⟩
              · exact absurd h1 h1'
              · exact (hsame ℓ₀ hc₀' hc₀).elim
            · by_cases hf : ℓ ∈ splits.map Prod.fst
              · rcases hcase with ⟨-, hcs, -⟩ | ⟨h1', -⟩
                · have hns : ℓ ∉ splits.map Prod.snd := fun hs => by
                    obtain ⟨q₁, hq₁, he₁⟩ := List.mem_map.mp hf
                    obtain ⟨q₂, hq₂, he₂⟩ := List.mem_map.mp hs
                    exact hsp_disj q₂ hq₂ q₁ hq₁ (he₂.trans he₁.symm)
                  exact (hsame ℓ (hcs.resolve_right hns) (hB₀v ℓ (hfst_v ℓ hf))).elim
                · exact absurd h1' h1
              · by_cases hs : ℓ ∈ splits.map Prod.snd
                · rw [← hid₁']
                  rcases hcase with ⟨-, -, hfr₀⟩ | ⟨h1', -⟩
                  · have hnone : fracsReq B₀'.absId ℓ = none := by
                      cases hq : fracsReq B₀'.absId ℓ with
                      | none => rfl
                      | some _ =>
                        exact absurd (.inr ⟨B₀', hB₀', RegionAbs.containsLoan_of_containsLoanShr
                          (hreqdom B₀' hB₀' ℓ (by simp [hq]))⟩) (hfr_sp' ℓ hs)
                    rw [hfr₀, hnone]; trivial
                  · exact absurd h1' h1
                · exact hother h1 hf hs
      isplitl [Henv₃]; · iexact Henv₃
      · iexact Habs₄
  icases Hst2 with ⟨%LE₃, %FR₃, ⟨%hE3, %hA3⟩, Henv₄, Habs₄⟩
  have hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    refine hcov ℓ ?_
    simp only [fA] at h; split at h
    · simpa using h
    · cases h
  have hpool_b : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → (f_pool ℓ).isSome = Bool.true :=
    fun ℓ h => (hpool_res ℓ (hwf.sharedLoansBorrowsHaveLoan ℓ₀ v ℓ hfind_v h)).isSome
  have hcbrA : ∀ ℓ, (FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA ℓ).isSome =
      RegionAbs.containsBorrowShrRes ℓ { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } := fun ℓ => by
    rw [FracMap.isSome_add]
    by_cases h1 : ℓ = ℓ₁
    · rw [h1]; simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
    · have hb : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne h1
      cases hc : v.containsBorrowShrRes ℓ
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, fA, hb, hc, hgk_b ℓ]
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes, fA, hb, hc, hpool_b ℓ hc, hgk_b ℓ]
  have hmutA : regionAbsLoanMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } = [] := by
    simp [regionAbsLoanMutTys, activeLoanMutTys, hk_lmt]
  have hborA : regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } = [] := by
    simp [regionAbsBorrowMutTys, activeBorrowMutTys, hk_bmt]
  have hGk_dom : ∀ ℓ, (Gk ℓ).isSome = Bool.true → ℓ ∈ v_keep.allLoansShr := fun ℓ h => by
    simp only [Gk] at h; split at h
    · assumption
    · simp at h
  have hℓ₀k : ℓ₀ ∉ v_keep.allLoansShr := fun hm => by
    rcases hk_v ℓ₀ (Val.mem_allLoansShr_iff.mp hm) with h | h
    · exact hℓ₀v h
    · exact hℓ₀sp h
  ihave HA := (rblg_newAbs_entry (E := E) (prog_hllc := prog_hllc) (ρ := ρ') (L := L') (S := S')
      (absId := absId) (regions := regions) (τ := v_fresh.ty) (r := r) (Gk := Gk) (fA := fA)
      hL'₁ hS'₁ hS'₀ (by simp [ρ', clo, HLLCEnv.lookup?_set]) hls hcovA
      (SharedReborrowVal.noBorrowMutVal hpart).2.1 hmk hnd_k hℓ₀k hGk_dom hcbrA hmutA hborA) $$ [HagK HfA]
  · isplitl []; · iexact HagK
    iexact HfA
  let FR'' : AbsId → FracMap := fun a => if a == absId then FracMap.add (FracMap.single ℓ₀ r) Gk else FR₃ a
  have hu₁ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := fun ℓ =>
    hrbv.atMostOne_bwd (fun x y hr => (rb_valRewrites_props hr).2.2.2.2.2.1 ℓ) (hu₃ ℓ)
  have hcls₃₀ : ¬ Ω₃.containsLoanShr ℓ₀ := fun h => hnoLoanShr
    ((hrbv.contains_iff (P := fun w => w.containsLoanShr ℓ₀) (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ₀)).mp h)
  have hf3₀ : Ω₃.findSharedLoanVal? ℓ₀ = none := by
    cases hf : Ω₃.findSharedLoanVal? ℓ₀ with
    | none => rfl
    | some w => exact absurd (rb_cls_of_find hf) hcls₃₀
  have fo₀ : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ₀ = some v_keep :=
    rb_find_pushAbs_some hf3₀ (by simp only [List.findSome?_cons, Val.findSharedLoan?, beq_self_eq_true, ↓reduceIte])
  have hk_none : ∀ ℓ, ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → v_keep.containsLoanShr ℓ = Bool.false :=
    fun ℓ hnv hns => by
      cases hc : v_keep.containsLoanShr ℓ
      · rfl
      · exact absurd (hk_v ℓ hc) (fun h => h.elim hnv hns)
  have hf1₁ : Ω₁.findSharedLoanVal? ℓ₁ = some v_fresh :=
    State.findSharedLoanVal?_of_lookup_loanShr (hu₁ ℓ₁) (State.lookup_of_update hupd)
      (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
  obtain ⟨w₁f, hf3₁, hvr₁⟩ : ∃ w, Ω₃.findSharedLoanVal? ℓ₁ = some w ∧
      ValRewrites ((ℓ₀, ℓ₁) :: splits) v_fresh w := by
    have hrel₁ := hrbv.findSharedLoanVal? (hu₁ ℓ₁)
    rw [hf1₁] at hrel₁
    cases hf : Ω₃.findSharedLoanVal? ℓ₁ with
    | none => rw [hf] at hrel₁; exact hrel₁.elim
    | some w => rw [hf] at hrel₁; exact ⟨w, rfl, hrel₁⟩
  have fo₁ : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ₁ = some w₁f := by
    rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne),
      rb_findSharedLoan?_none (hk_none ℓ₁ hℓ₁v hℓ₁sp)])]
    exact hf3₁
  have hPf : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ∉ splits.map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst :=
    fun ℓ h0 hf => by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨h0, hf⟩
  have hPs : ∀ ℓ, ℓ ≠ ℓ₁ → ℓ ∉ splits.map Prod.snd → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd :=
    fun ℓ h1 hs => by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨h1, hs⟩
  have hPf' : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ≠ ℓ₀ ∧ ℓ ∉ splits.map Prod.fst :=
    fun ℓ h => by simp only [List.map_cons, List.mem_cons, not_or] at h; exact h
  have hPs' : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd → ℓ ≠ ℓ₁ ∧ ℓ ∉ splits.map Prod.snd :=
    fun ℓ h => by simp only [List.map_cons, List.mem_cons, not_or] at h; exact h
  have fo_o : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      ℓ ∉ v.allLoansShr →
      rblgOptRel ℓ₀ ℓ₁ ((ℓ₀, ℓ₁) :: splits) v v_fresh (Ω_l.findSharedLoanVal? ℓ)
        ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ) := fun ℓ hf hs hnv => by
    obtain ⟨h0, -⟩ := hPf' ℓ hf
    obtain ⟨h1, hns⟩ := hPs' ℓ hs
    rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0),
      rb_findSharedLoan?_none (hk_none ℓ hnv hns)])]
    exact RblgStRen.findSharedLoanVal? hpart hst hf hs h0 h1 hnv hns (hwf.uniqueLoanShr ℓ)
  have hcls₃_k : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ¬ Ω₃.containsLoanShr ℓ := fun ℓ hk h => by
    have h1 := (hrbv.contains_iff (P := fun w => w.containsLoanShr ℓ)
      (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ)).mp h
    have hnf : v_fresh.containsLoanShr ℓ = Bool.false := hdisj ℓ hk
    rcases hk_v ℓ hk with hv' | hs
    · exact hmovedv ℓ hv' hnf h1
    · exact hmoved_sp ℓ hs hnf h1
  have hk_ne₀ : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ := fun ℓ hk he =>
    hℓ₀k (he ▸ Val.mem_allLoansShr_iff.mpr hk)
  have fo_k : ∀ ℓ w_k, v_keep.findSharedLoan? ℓ = some w_k →
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ = some w_k := fun ℓ w_k hf => by
    have hk := val_containsLoanShr_of_findSharedLoan? hf
    have hn3 : Ω₃.findSharedLoanVal? ℓ = none := by
      cases h3 : Ω₃.findSharedLoanVal? ℓ with
      | none => rfl
      | some _ => exact absurd (rb_cls_of_find h3) (hcls₃_k ℓ hk)
    exact rb_find_pushAbs_some hn3 (by
      simp only [List.findSome?_cons, Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hk_ne₀ ℓ hk)),
        Bool.false_eq_true, ↓reduceIte, hf])
  have hf_ne₁ : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    rcases hf_v ℓ hc with h | h
    · exact hv_ne₁ ℓ h he
    · exact hℓ₁sp (he ▸ h)
  have hf_ne₀ : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ := fun ℓ hc he => by
    rcases hf_v ℓ hc with h | h
    · exact hℓ₀v (he ▸ h)
    · exact hℓ₀sp (he ▸ h)
  have fo_f : ∀ ℓ w_f, v_fresh.findSharedLoan? ℓ = some w_f →
      ∃ w₃, (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ = some w₃ ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) w_f w₃ :=
    fun ℓ w_f hf => by
      have hc := val_containsLoanShr_of_findSharedLoan? hf
      have hf1 : Ω₁.findSharedLoanVal? ℓ = some w_f :=
        State.findSharedLoanVal?_of_lookup (hu₁ ℓ) (State.lookup_of_update hupd)
          (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
          (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hf_ne₁ ℓ hc)), hf])
      have hrel₁ := hrbv.findSharedLoanVal? (hu₁ ℓ)
      rw [hf1] at hrel₁
      have hkn : v_keep.containsLoanShr ℓ = Bool.false := by
        cases hk : v_keep.containsLoanShr ℓ
        · rfl
        · rw [hdisj ℓ hk] at hc; cases hc
      rw [rb_find_pushAbs_none (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hf_ne₀ ℓ hc)),
        rb_findSharedLoan?_none hkn])]
      cases h3 : Ω₃.findSharedLoanVal? ℓ with
      | none => rw [h3] at hrel₁; exact hrel₁.elim
      | some w => rw [h3] at hrel₁; exact ⟨w, rfl, hrel₁⟩
  have hcls_bwd : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hf hs h => by
    obtain ⟨h0, -⟩ := hPf' ℓ hf
    obtain ⟨h1, hns⟩ := hPs' ℓ hs
    by_cases hv : ℓ ∈ v.allLoansShr
    · exact hv_cls ℓ hv
    · rcases (rb_pushAbs_contains (Ω := Ω₃) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsLoanShr ℓ)).mp h with h' | h'
      · exact (hst.contains_iff (P := fun w => w.containsLoanShr ℓ)
          (fun x y hr => (RblgRen.props hpart hr).1 ℓ hf hs h0 h1 hv hns)).mp h'
      · simp [Val.containsLoanShr, beq_false_of_ne h0, hk_none ℓ hv hns] at h'
  have hclm : ∀ ℓ, (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := fun ℓ h => by
    rcases (rb_pushAbs_contains (Ω := Ω₃) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsLoanMut ℓ)).mp h with h' | h'
    · exact (hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
        (fun x y hr => (RblgRen.props hpart hr).2.1 ℓ)).mp h'
    · simp [Val.containsLoanMut, hgk_lm ℓ, (hv_mut ℓ).1] at h'
  have hcbr : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      Ω_l.containsBorrowShrRes ℓ → (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsBorrowShrRes ℓ := fun ℓ hf hs h =>
    (rb_pushAbs_contains (Ω := Ω₃) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsBorrowShrRes ℓ)).mpr
      (.inl ((hst.contains_iff (P := fun w => w.containsBorrowShrRes ℓ)
        (fun x y hr => (RblgRen.props hpart hr).2.2.1 ℓ hf hs)).mpr h))
  have hcl : ∀ ℓ, ¬ Ω_l.containsLoanShr ℓ → Ω_l.containsLoan ℓ → (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).containsLoan ℓ :=
    fun ℓ hns' h => by
      have hnv : ℓ ∉ v.allLoansShr := fun hv => hns' (hv_cls ℓ hv)
      have h0 : ℓ ≠ ℓ₀ := fun he => hns' (he ▸ hcs₀)
      have h1 : ℓ ≠ ℓ₁ := hfr ℓ h
      have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs h
      have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hnv (hfst_v ℓ hf)
      exact (rb_pushAbs_contains (Ω := Ω₃) (A := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) (P := fun w => w.containsLoan ℓ)).mpr
        (.inl ((hst.contains_iff (P := fun w => w.containsLoan ℓ)
          (fun x y hr => (RblgRen.props hpart hr).2.2.2.2.1 ℓ (hPf ℓ h0 hnf) (hPs ℓ h1 hns) h0 h1 hnv hns)).mpr h))
  have hc_fst : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, Ω_l.containsLoanShr p.1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hcs₀
    · exact hv_cls _ (hfst_v _ (List.mem_map_of_mem hp'))
  have hpos_fst : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, optFracIsPos (f_pool p.1) := fun p hp =>
    hpool_res p.1 (hc_fst p hp)
  have hpoolP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, optFracIsPos (pool₃ p.1) ∧ optFracIsPos (pool₃ p.2) := fun p hp => by
    have hmp := splitPairsOnly_mem_pair
      (f := fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) hP_fst hP_snd hP_disj hp
    have hpos0 : optFracIsPos ((fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) p.1) := by
      simp only; split
      · exact optFracIsPos_map_half (hpos_fst p hp)
      · exact hpos_fst p hp
    refine ⟨?_, ?_⟩
    · show optFracIsPos (splitPairsOnly _ _ p.1); rw [hmp.1]; exact optFracIsPos_map_half hpos0
    · show optFracIsPos (splitPairsOnly _ _ p.2); rw [hmp.2]; exact optFracIsPos_map_half hpos0
  have hft_some : ∀ ℓ, Ω_l.containsLoanShr ℓ → (ftot ℓ).isSome = Bool.true := fun ℓ hc => by
    obtain ⟨q, hq⟩ := optFracIsPos_iff.mp (hpool_res ℓ hc)
    show (FracMap.add f_pool _ ℓ).isSome = Bool.true
    rw [FracMap.add_apply, hq]
    cases FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ <;> rfl
  have hLSP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, L' p.2 = L' p.1 ∧ S' p.2 = S' p.1 := fun p hp => ⟨hLP p hp, hSP p hp⟩
  have hfl_v : ∀ ℓ' w', ℓ' ∈ v.allLoansShr → v.findSharedLoan? ℓ' = some w' →
      Ω_l.findSharedLoanVal? ℓ' = some w' := fun ℓ' w' hv' hw' => by
    have h0 : ℓ' ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
    exact State.findSharedLoanVal?_of_lookup (hwf.uniqueLoanShr ℓ') hlook huniq
      (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0), hw'])
  have hfind_tr : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv? : Option HLLC.Val},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ (ℓ₀, ℓ₁) :: splits) → Ω_l.findSharedLoanVal? ℓ_s = some w →
      EvalVal Ω_l ρ w hv? →
      ∃ w_d, (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ_d = some w_d ∧
        (RblgRen ℓ₀ ℓ₁ ((ℓ₀, ℓ₁) :: splits) v v_fresh w w_d ∨
         ∃ w_k w_f sp, SharedReborrowVal Ω_l w w_k w_f sp ∧
           (ValRewrites ((ℓ₀, ℓ₁) :: splits) w_k w_d ∨
            (∃ hv, hv? = some hv ∧ SrvBound ρ' w_f hv ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) w_f w_d))) := by
    intro ℓ_s ℓ_d w hv? hor hf hev
    rcases hor with heq | hp
    · rw [← heq] at hf
      by_cases h0 : ℓ_d = ℓ₀
      · rw [h0] at hf ⊢
        have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
        subst hwv
        exact ⟨v_keep, fo₀, .inr ⟨v_keep, v_fresh, splits, hpart, .inl (rb_valRewrites_refl _ _)⟩⟩
      · by_cases hv : ℓ_d ∈ v.allLoansShr
        · obtain ⟨w', hw'⟩ := rblg_find_of_cls (Val.mem_allLoansShr_iff.mp hv)
          have hww : w = w' := Option.some.inj (hf.symm.trans (hfl_v ℓ_d w' hv hw'))
          subst hww
          obtain ⟨w_k, w_f, sp, hv_w, hsrv, hev_w', hb_f, hcase⟩ :=
            SharedReborrowVal.eval_bound_sub hpart hnodupInner hnodupSplits hdisj_sp hev_v hbound hw'
          rcases hcase with ⟨hk, -⟩ | ⟨hfr', -⟩ | ⟨ℓ_r, -, hk, -, -, -⟩ | ⟨ℓ_r, -, hfr', -, -, -⟩
          · exact ⟨w_k, fo_k ℓ_d w_k hk, .inr ⟨w_k, w_f, sp, hsrv, .inl (rb_valRewrites_refl _ _)⟩⟩
          · obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ_d w_f hfr'
            exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inr ⟨hv_w, EvalVal.det hev hev_w', hb_f, hvr⟩⟩⟩
          · exact ⟨w_k, fo_k ℓ_d w_k hk, .inr ⟨w_k, w_f, sp, hsrv, .inl (rb_valRewrites_refl _ _)⟩⟩
          · obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ_d w_f hfr'
            exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inr ⟨hv_w, EvalVal.det hev hev_w', hb_f, hvr⟩⟩⟩
        · have hcl' := containsLoan_of_findSharedLoanVal? hf (.inl rfl)
          have h1 : ℓ_d ≠ ℓ₁ := hfr ℓ_d hcl'
          have hns : ℓ_d ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ_d hs hcl'
          have hnf : ℓ_d ∉ splits.map Prod.fst := fun hf' => hv (hfst_v ℓ_d hf')
          have hrelf := fo_o ℓ_d (hPf ℓ_d h0 hnf) (hPs ℓ_d h1 hns) hv
          rw [hf] at hrelf
          cases hfo : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ_d with
          | none => rw [hfo] at hrelf; exact hrelf.elim
          | some w' => rw [hfo] at hrelf; exact ⟨w', rfl, .inl hrelf⟩
    · rcases List.mem_cons.mp hp with hp0 | hps
      · simp only [Prod.mk.injEq] at hp0
        rw [hp0.1] at hf; rw [hp0.2]
        have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
        subst hwv
        exact ⟨w₁f, fo₁, .inr ⟨v_keep, v_fresh, splits, hpart,
          .inr ⟨hv_s, EvalVal.det hev hev_v, hbound, hvr₁⟩⟩⟩
      · have hvs : ℓ_s ∈ v.allLoansShr := hfst_v ℓ_s (List.mem_map_of_mem hps)
        obtain ⟨w', hw'⟩ := rblg_find_of_cls (Val.mem_allLoansShr_iff.mp hvs)
        have hww : w = w' := Option.some.inj (hf.symm.trans (hfl_v ℓ_s w' hvs hw'))
        subst hww
        obtain ⟨w_k, w_f, sp, hv_w, hsrv, hev_w', hb_f, hcase⟩ :=
          SharedReborrowVal.eval_bound_split hpart hnodupInner hnodupSplits hdisj_sp hev_v hbound hps hw'
        rcases hcase with ⟨-, hfr'⟩ | ⟨-, hk⟩
        · obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ_d w_f hfr'
          exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inr ⟨hv_w, EvalVal.det hev hev_w', hb_f, hvr⟩⟩⟩
        · exact ⟨w_k, fo_k ℓ_d w_k hk, .inr ⟨w_k, w_f, sp, hsrv, .inl (rb_valRewrites_refl _ _)⟩⟩
  have hagree_tr : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv : HLLC.Val},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ (ℓ₀, ℓ₁) :: splits) → Ω_l.findSharedLoanVal? ℓ_s = some w →
      EvalVal Ω_l ρ w (some hv) →
      ∃ w_d, (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findSharedLoanVal? ℓ_d = some w_d ∧ EvalVal (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) ρ' w_d (some hv) := by
    intro ℓ_s ℓ_d w hv hor hfw' hew
    have hns_w : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
      hf (EnvState.containsSym_of_findSharedLoanVal? hfw' hc)
    obtain ⟨w_d, hfd, hcase⟩ := hfind_tr hor hfw' hew
    refine ⟨w_d, hfd, ?_⟩
    have ht := rblg_evalVal_transport hpart hev_v hbound hfind_tr hρ_sym hns_w hew
    rcases hcase with hr | ⟨w_k, w_f, sp, hsrv, hr | ⟨hv', hhv, hb, hr⟩⟩
    · exact ht.1 w_d hr
    · exact (ht.2 w_k w_f sp hsrv).1 w_d hr
    · cases hhv; exact (ht.2 w_k w_f sp hsrv).2 _ rfl hb w_d hr
  imodintro
  iexists ρ'
  isplitl []
  · ipureintro; exact hwf'
  isplitr [Hwp']
  · iexists L', S', uMap, FE₃, LE₃, FR'', FO'', pool₃, ls₃
    isplitl []
    · ipureintro
      refine ⟨hnoTmp', ?_, hls₃, hcov₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [State.pushAbs]
        rw [List.map_append, List.map_singleton, List.nodup_append, hids₃, hids₂, hids₁]
        refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
        exact hfreshAbs ⟨B, hB, heq⟩
      · intro ℓ h
        by_cases hfs : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hfs; exact (hpoolP p hp).1
        · by_cases hsn : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.snd
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn; exact (hpoolP p hp).2
          · exact splitPoolMap_isPos hpos_fst (hpool_res ℓ (hcls_bwd ℓ hfs hsn h))
      · intro ℓ hex
        obtain ⟨id, w, hg, hc⟩ := hex
        exact (hE3 ℓ ⟨id, w, hg, hc⟩).symm
      · intro ℓ B hB hc
        dsimp only [State.pushAbs] at hB
        rcases List.mem_append.mp hB with hB | hB
        · simp only [FR'', beq_false_of_ne (hne_abs B hB), Bool.false_eq_true, ↓reduceIte]
          exact hA3 B hB ℓ hc
        · rw [List.mem_singleton] at hB; subst B
          by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            have hGk₀ : Gk ℓ₀ = none := by simp only [Gk, hℓ₀k, ↓reduceIte]
            rw [htot₀']
            simp only [FR'', beq_self_eq_true, ↓reduceIte, FracMap.add_apply, FracMap.single_apply, hGk₀,
              optQpAdd_none_right]
            exact optQpLe_refl _
          · have hkc : v_keep.containsLoanShr ℓ = Bool.true := by
              simpa [RegionAbs.containsLoanShr, Val.containsLoanShr, beq_false_of_ne hℓ0] using hc
            have hm := Val.mem_allLoansShr_iff.mpr hkc
            rw [← hGk_nt ℓ hm]
            simp only [FR'', ↓reduceIte, FracMap.add_apply, FracMap.single_apply, beq_iff_eq,
              hℓ0, optQpAdd_none_left]
            exact optQpLe_refl _
      · intro ℓ q hq
        obtain ⟨hcb, hncs, hft⟩ := hqt ℓ q hq
        have hcl' := containsLoan_of_containsBorrowShrRes_state hcb
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl'
        have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hncs (hv_cls ℓ (hfst_v ℓ hf))
        have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs hcl'
        exact ⟨hcbr ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) hcb,
          fun h => hncs (hcls_bwd ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) h),
          (htot' ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns)).trans hft⟩
      · intro ℓ hs
        by_cases hsn : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.snd
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn
          rw [hSP p hp, hS'_ne p.1 (State.containsLoan_of_containsLoanShr (hc_fst p hp))]
          exact hS p.1 (hft_some p.1 (hc_fst p hp))
        · rw [show S' ℓ = S ℓ by simp only [S', horig_other ℓ hsn]]
          by_cases hfs : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.fst
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hfs
            exact hS p.1 (hft_some p.1 (hc_fst p hp))
          · exact hS ℓ (by have h' := hs; rw [htot' ℓ hfs hsn] at h'; exact h')
      · intro ℓ v_shr hf
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [fo₁] at hf
          have hvv : v_shr = w₁f := (Option.some.inj hf).symm
          subst v_shr
          exact ⟨u_pl, hv_s, by rw [hS'₁, hS'₀], hns_u, ValMatchesLLBC.of_valRewrites hLSP hvr₁ hmf⟩
        · by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            rw [fo₀] at hf
            have hvv : v_shr = v_keep := (Option.some.inj hf).symm
            subst v_shr
            exact ⟨u_pl, hv_s, hS'₀, hns_u, hmk⟩
          · cases hkc : v_keep.containsLoanShr ℓ
            · cases hfc : v_fresh.containsLoanShr ℓ
              · have hnv : ℓ ∉ v.allLoansShr := fun hv => by
                  rcases srv_loans_cover hpart ℓ (Val.mem_allLoansShr_iff.mp hv) with h' | h'
                  · rw [hkc] at h'; cases h'
                  · rw [hfc] at h'; cases h'
                have hns : ℓ ∉ splits.map Prod.snd := fun hs => by
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
                  rcases hsplit_side p hp with ⟨-, h'⟩ | ⟨h', -⟩
                  · rw [hfc] at h'; cases h'
                  · rw [hkc] at h'; cases h'
                have hnf : ℓ ∉ splits.map Prod.fst := fun hf' => hnv (hfst_v ℓ hf')
                have hrelf := fo_o ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) hnv
                rw [hf] at hrelf
                cases hfl : Ω_l.findSharedLoanVal? ℓ with
                | none => rw [hfl] at hrelf; exact hrelf.elim
                | some w =>
                  rw [hfl] at hrelf
                  obtain ⟨u, hv', hSℓ, hnsu, hmw⟩ := hval ℓ w hfl
                  have hcl₀ : Ω_l.containsLoan ℓ := containsLoan_of_findSharedLoanVal? hfl (.inl rfl)
                  refine ⟨u, hv', by rw [hS'_ne ℓ hcl₀]; exact hSℓ, hnsu, ?_⟩
                  have hm1 : ValMatchesLLBC L' S' ρ' w u hv' :=
                    ValMatchesLLBC.congr_env (fun σ hc => (hρ_sym σ (not_freshSym_of_findSharedLoanVal? hfl hc)).symm)
                      (ValMatchesLLBC.congr_shrCtx (fun ℓ' hc =>
                        (hS'_ne ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc))).symm)
                      (ValMatchesLLBC.congr_loanMap (fun ℓ' hc =>
                        (hL'_ne ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc))).symm) hmw))
                  exact RblgRen.valMatchesLLBC hpart hLSP hS'sp hS'₁ hS'₀ hbound hrelf hm1
              · obtain ⟨w, hw⟩ := rblg_find_of_cls hfc
                obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ w hw
                rw [hfo] at hf; cases hf
                obtain ⟨u, hv', hSℓ, hnsu, hmw⟩ := hsubf ℓ w hw
                exact ⟨u, hv', hSℓ, hnsu, ValMatchesLLBC.of_valRewrites hLSP hvr hmw⟩
            · obtain ⟨w, hw⟩ := rblg_find_of_cls hkc
              rw [fo_k ℓ w hw] at hf; cases hf
              exact hsubk ℓ _ hw
      · intro ℓ u hv hq hSℓ
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [hS'₁, hS'₀] at hSℓ
          simp only [Option.some.injEq, Prod.mk.injEq] at hSℓ
          obtain ⟨-, rfl⟩ := hSℓ
          exact hagree_tr (ℓ_s := ℓ₀) (ℓ_d := ℓ₁) (.inr List.mem_cons_self) hfind_v hev_v
        · by_cases hsn : ℓ ∈ splits.map Prod.snd
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn
            have hcs1 := hc_fst p (List.mem_cons_of_mem _ hp)
            rw [hS'sp p hp, hS'_ne p.1 (State.containsLoan_of_containsLoanShr hcs1)] at hSℓ
            have hq1 : qTargets p.1 = none := by
              cases hq' : qTargets p.1 with
              | none => rfl
              | some q => exact absurd hcs1 (hqt p.1 q hq').2.1
            obtain ⟨w, hfw', hew⟩ := hagree p.1 u hv hq1 hSℓ
            exact hagree_tr (ℓ_s := p.1) (ℓ_d := p.2) (.inr (List.mem_cons_of_mem _ hp)) hfw' hew
          · rw [show S' ℓ = S ℓ by simp only [S', horig_other ℓ (hPs ℓ hℓ1 hsn)]] at hSℓ
            obtain ⟨w, hfw', hew⟩ := hagree ℓ u hv hq hSℓ
            exact hagree_tr (.inl rfl) hfw' hew
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl₀, hncs, hncm, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl₀
        have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hncs (hv_cls ℓ (hfst_v ℓ hf))
        have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs hcl₀
        exact ⟨hcl ℓ hncs hcl₀, fun h => hncs (hcls_bwd ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) h),
          fun h => hncm (hclm ℓ h), by rw [hL'_ne ℓ hcl₀]; exact hLeq⟩
      · intro ℓ us hSe
        obtain ⟨hqs, hSeq⟩ := hS_ext ℓ us hSe
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hqs
        have hcl' : Ω_l.containsLoan ℓ := containsLoan_of_containsBorrowShrRes_state (hqt ℓ q hq).1
        exact ⟨hqs, by rw [hS'_ne ℓ hcl']; exact hSeq⟩
    isplitl []; · iexact Hinv
    isplitl [Henv₄]
    · dsimp only [State.pushAbs]; iexact Henv₄
    isplitl [Habs₄ HA]
    · dsimp only [State.pushAbs]
      iapply (OwnAbsList.pushAbs Ω₃.abs _).mpr
      isplitl [Habs₄]
      · iapply (OwnAbsList.congr_fracs (fun B hB => by simp [FR'', hne_abs B hB])
          (fun B hB => by simp [FO'', hne_abs B hB])) $$ Habs₄
      · simp only [FR'', FO'', beq_self_eq_true, ↓reduceIte]; iexact HA
    · iexact Hpool₃
  · iexact Hwp'

end MainGeneral

end LeanDev.LLBCSharp.IrisWP
