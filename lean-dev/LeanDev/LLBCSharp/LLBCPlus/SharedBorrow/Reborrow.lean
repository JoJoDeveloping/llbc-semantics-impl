import LeanDev.LLBCSharp.LLBCPlus.SharedBorrow.FreshLoan

open Std

namespace LeanDev.LLBCSharp

theorem ToAbs.exists_slot_loanShr_priv {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As)
    {B : RegionAbs} (hB : B ∈ As)
    {idx : Nat} {u : Val} (hu : B.vals[idx]? = some u)
    {vh : ValHole} {ℓ_b : Loan} {w_r : Val}
    (hlook : u.lookup vh = some (.loanShr ℓ_b w_r)) :
    ∃ vh_v, v.lookup vh_v = some (.loanShr ℓ_b w_r) ∧
      ∀ {w'_r u'}, u.update vh (.loanShr ℓ_b w'_r) = some u' →
        w'_r.hasNoBorrowsOrBot = w_r.hasNoBorrowsOrBot →
        w'_r.sizeof = w_r.sizeof →
        w'_r.ty = w_r.ty →
        ∃ v', v.update vh_v (.loanShr ℓ_b w'_r) = some v' ∧
          ToAbs v' (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx u' } else C)) := by
  induction hto generalizing B idx u vh with
  | empty _ => nomatch hB
  | plain _ _ hplain =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      have hcon := Val.containsLoan_of_lookup hlook
        (by simp [Val.containsLoan] : (Val.loanShr ℓ_b w_r).containsLoan ℓ_b = Bool.true)
      rw [Val.containsLoan_false_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainVal_priv hplain) ℓ_b] at hcon
      cases hcon
  | @sumLeft _ τ_r _ _ ih =>
    obtain ⟨vh_v, hlk, hup⟩ := ih hB hu hlook
    refine ⟨Hole.ValHole.prepend .left vh_v, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
      fun hu' hnb hsz hty_w => ?_⟩
    obtain ⟨v'', hv'', hto'⟩ := hup hu' hnb hsz hty_w
    exact ⟨.left v'' τ_r, by rw [Val.update_prepend]; simpa [Val.update] using hv'', ToAbs.sumLeft hto'⟩
  | @sumRight _ τ_l _ _ ih =>
    obtain ⟨vh_v, hlk, hup⟩ := ih hB hu hlook
    refine ⟨Hole.ValHole.prepend .right vh_v, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
      fun hu' hnb hsz hty_w => ?_⟩
    obtain ⟨v'', hv'', hto'⟩ := hup hu' hnb hsz hty_w
    exact ⟨.right v'' τ_l, by rw [Val.update_prepend]; simpa [Val.update] using hv'', ToAbs.sumRight hto'⟩
  | @pair v_l v_r As_l As_r hl hr hdisj ihl ihr =>
    rcases List.mem_append.mp hB with hBl | hBr
    · obtain ⟨vh_l, hlk, hup⟩ := ihl hBl hu hlook
      have hnot_r : B.absId ∉ As_r.map RegionAbs.absId := hdisj B.absId (List.mem_map_of_mem hBl)
      refine ⟨Hole.ValHole.prepend .fst vh_l, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
        fun hu' hnb hsz hty_w => ?_⟩
      obtain ⟨v'_l, hv'_l, hto_l⟩ := hup hu' hnb hsz hty_w
      refine ⟨.pair v'_l v_r, by rw [Val.update_prepend]; simpa [Val.update] using hv'_l, ?_⟩
      rw [List.map_append, RegionAbs.map_set_vals_eq_self_priv hnot_r]
      exact ToAbs.pair hto_l hr (by rwa [RegionAbs.map_absId_set_vals_priv])
    · obtain ⟨vh_r, hlk, hup⟩ := ihr hBr hu hlook
      have hnot_l : B.absId ∉ As_l.map RegionAbs.absId := fun hm => hdisj B.absId hm (List.mem_map_of_mem hBr)
      refine ⟨Hole.ValHole.prepend .snd vh_r, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk,
        fun hu' hnb hsz hty_w => ?_⟩
      obtain ⟨v'_r, hv'_r, hto_r⟩ := hup hu' hnb hsz hty_w
      refine ⟨.pair v_l v'_r, by rw [Val.update_prepend]; simpa [Val.update] using hv'_r, ?_⟩
      rw [List.map_append, RegionAbs.map_set_vals_eq_self_priv hnot_l]
      exact ToAbs.pair hl hto_r (by rwa [RegionAbs.map_absId_set_vals_priv])
  | sharedBorrow _ _ ℓ' =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook; cases hEq
  | sharedLoan absId regions ℓ' v_s =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook
        rcases hlook with ⟨rfl, rfl⟩
        refine ⟨.here, rfl, fun {w'_r u'} hupd _ _ _ => ?_⟩
        simp only [Val.update, Option.some.injEq] at hupd; subst hupd
        refine ⟨.loanShr ℓ' w'_r, rfl, ?_⟩
        simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_zero]
        exact ToAbs.sharedLoan absId regions ℓ' w'_r
      · rw [Val.lookup_prepend] at hlook
        cases δ <;> simp only [Val.lookup] at hlook <;> try contradiction
        refine ⟨Hole.ValHole.prepend .loanShr vh', by rw [Val.lookup_prepend]; exact hlook,
          fun {w'_r u'} hupd _ _ _ => ?_⟩
        rw [Val.update_prepend] at hupd
        obtain ⟨v'_s, hvs_upd, _⟩ := Val.update_lookup_self v_s vh' hlook (.loanShr ℓ_b w'_r)
        dsimp only [Val.update] at hupd; rw [hvs_upd] at hupd; injection hupd with hu'_eq; subst hu'_eq
        refine ⟨.loanShr ℓ' v'_s, by rw [Val.update_prepend]; simp [hvs_upd], ?_⟩
        simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_zero]
        exact ToAbs.sharedLoan absId regions ℓ' v'_s
  | mutLoan _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | succ _ => simp at hu
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hlook; cases hEq
  | @mutBorrow ℓ' v_in As_in absId regions τ' hnoBorBot hinner hnotMem hsize hty ih =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu; subst hu
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hlook
      · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> simp [Val.lookup] at hlook
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ') hlook; cases hEq
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hu
      obtain ⟨B_in, hB_in, j, hBj, hset_flat⟩ := RegionAbs.flatMap_vals_getElem?_set_priv hinner.nodup_absId hu
      obtain ⟨vh_in, hlk_in, hup_in⟩ := ih hB_in hBj hlook
      refine ⟨Hole.ValHole.prepend .borrowMut vh_in, by rw [Val.lookup_prepend]; simpa [Val.lookup] using hlk_in,
        fun {w'_r u'} hu' hnoBorBot_w hsz_w hty_w => ?_⟩
      obtain ⟨v'_in, hup_v, hto_in⟩ := hup_in hu' hnoBorBot_w hsz_w hty_w
      have hnoBorBot' : v'_in.hasNoBorrowsOrBot = Bool.true := by
        rw [val_congr_of_lookup_update_priv (f := Val.hasNoBorrowsOrBot)
          (by intro a a' h; simp [Val.hasNoBorrowsOrBot, h]) hlk_in hup_v hnoBorBot_w]
        exact hnoBorBot
      have hty' : v'_in.ty = τ' := by
        rw [val_congr_of_lookup_update_priv (f := Val.ty)
          (by intro a a' h; simp [Val.ty, h]) hlk_in hup_v hty_w]
        exact hty
      refine ⟨.borrowMut ℓ' v'_in, by rw [Val.update_prepend]; simpa [Val.update] using hup_v, ?_⟩
      simp only [List.map_singleton, beq_self_eq_true, ↓reduceIte, List.set_cons_succ, ← hset_flat u']
      exact ToAbs.mutBorrow absId regions hnoBorBot' hto_in
        (by rwa [RegionAbs.map_absId_set_vals_priv])
        ((Val.update_sizeof_eq hlk_in hup_v hsz_w).trans hsize)
        hty'

theorem State.findAbs?_pushAbsList_of_ne_priv {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hne : ∀ B ∈ As, absId ≠ B.absId) :
    (Ω.pushAbsList As).findAbs? absId = Ω.findAbs? absId := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append]
  cases h : Ω.abs.find? (fun B => B.absId == absId) with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun B hB hEq => hne B hB (eq_of_beq hEq).symm

theorem State.lookup_pushAbsList_of_ne_absId_priv {Ω : State} {As : List RegionAbs} {h : Hole}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    (Ω.pushAbsList As).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs absId _ =>
    have hne_id : ∀ B ∈ As, absId ≠ B.absId := fun B hB e => hne B hB (congrArg some e)
    simp only [State.lookup, State.findAbs?_pushAbsList_of_ne_priv hne_id]
  | step h' δ ih =>
    cases δ <;> simp only [State.lookup, ih hne]

theorem State.updateAbsVals_pushAbsList_of_ne_priv {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hne : ∀ B ∈ As, absId ≠ B.absId) (vals' : List Val) :
    (Ω.pushAbsList As).updateAbsVals absId vals' = (Ω.updateAbsVals absId vals').pushAbsList As := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals, State.pushAbsList, List.map_append]
    congr 1
    exact RegionAbs.map_set_vals_eq_self_priv fun hm =>
      let ⟨B, hB, hid⟩ := List.mem_map.mp hm
      hne B hB hid.symm

theorem State.update_pushAbsList_of_ne_absId_priv {Ω : State} {As : List RegionAbs} {h : Hole} {w : Val}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    (Ω.pushAbsList As).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbsList As) := by
  induction h generalizing w with
  | id _ => rfl
  | abs absId idx =>
    have hne_id : ∀ B ∈ As, absId ≠ B.absId := fun B hB e => hne B hB (congrArg some e)
    simp only [State.update, State.findAbs?_pushAbsList_of_ne_priv hne_id]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A =>
      by_cases hidx : idx < A.vals.length
      · simp only [hidx, ↓reduceIte, Option.map_some, State.updateAbsVals_pushAbsList_of_ne_priv hne_id]
      · simp only [hidx, ↓reduceIte, Option.map_none]
  | step h' δ ih =>
    have hlook := State.lookup_pushAbsList_of_ne_absId_priv (Ω := Ω) (As := As) (h := h') hne
    cases δ <;> simp only [State.update, hlook]
    all_goals split <;> simp [ih hne]

theorem State.findAbs?_pushAbsList_of_mem_priv {Ω : State} {As : List RegionAbs} {B : RegionAbs}
    (hfresh : Ω.FreshAbsId B.absId) (hnodup : (As.map RegionAbs.absId).Nodup) (hB : B ∈ As) :
    (Ω.pushAbsList As).findAbs? B.absId = some B := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append]
  have hnone : Ω.abs.find? (fun C => C.absId == B.absId) = none :=
    List.find?_eq_none.mpr fun C hC hEq => hfresh ⟨C, hC, eq_of_beq hEq⟩
  rw [hnone, Option.none_or]
  induction As with
  | nil => nomatch hB
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hB with rfl | hB_tl
    · simp [List.find?]
    · have hne : (A.absId == B.absId) = Bool.false :=
        beq_false_of_ne fun e => hnodup.1 (e ▸ List.mem_map_of_mem hB_tl)
      simp [List.find?, hne, ih hnodup.2 hB_tl]

theorem State.updateAbsVals_pushAbsList_of_fresh_priv {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hfresh : Ω.FreshAbsId absId) (vals' : List Val) :
    (Ω.pushAbsList As).updateAbsVals absId vals' =
      Ω.pushAbsList (As.map (fun C => if C.absId == absId then { C with vals := vals' } else C)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals, State.pushAbsList, List.map_append]
    congr 1
    exact RegionAbs.map_set_vals_eq_self_priv fun hm =>
      let ⟨C, hC, hid⟩ := List.mem_map.mp hm
      hfresh ⟨C, hC, hid⟩

theorem State.set_var_erase_unnamed_pushAbsList_priv
    (Ω : State) (u₀ : Unnamed) (As : List RegionAbs) (x : Var) (w : Val) :
    ((Ω.erase (.unnamed u₀)).pushAbsList As).set (.var x) w =
      (((Ω.set (.var x) w).erase (.unnamed u₀)).pushAbsList As) := by
  apply State.ext
  · intro id'
    simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
    by_cases h₁ : id' == .var x <;> by_cases h₂ : id' == .unnamed u₀
    · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
    · simp [h₁, h₂]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  · rfl

theorem sharedBorrow_toAbs
    {Ω_l Ω'_r : State} {u₀ : Unnamed} {v_u : Val} {As : List RegionAbs}
    {p : Place} {h_r : Hole} {v_r v'_r : Val} {ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hu : Ω_l (.unnamed u₀) = some v_u)
    (hto : ToAbs v_u As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hres_r : ResolvePlace ((Ω_l.erase (.unnamed u₀)).pushAbsList As) .imm p h_r)
    (hlook_r : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep ((Ω_l.erase (.unnamed u₀)).pushAbsList As) v_r v'_r ℓ_r)
    (hupd_r : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hrel := StateRel.toAbs hu hto hnodup hfresh
  have hΩ_r := hrel.preserves_wf hΩ_l
  refine sharedBorrow_reduce_to_loanShr hΩ_l hrel (immStepRel_toAbs hu hto) hres_r hlook_r himm_r hloan_r hupd_r ?_
  intro p₀ h₀_r ℓ_b w_r vh rfl hlook₀_r hlook_vh hlift
  by_cases hnotInAs : ∀ B ∈ As, h₀_r.absId? ≠ some B.absId
  · have hlook_e : (Ω_l.erase (.unnamed u₀)).lookup h₀_r = some (.loanShr ℓ_b w_r) := by
      rwa [State.lookup_pushAbsList_of_ne_absId_priv hnotInAs] at hlook₀_r
    have hne_root : h₀_r.root ≠ .id (.unnamed u₀) := by
      intro hr
      obtain ⟨vh₀, heq⟩ := Hole.exists_root_append h₀_r
      rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup])] at hlook_e
      cases hlook_e
    have hlook₀_l : Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
      rwa [State.lookup_erase_ne_root_priv Ω_l hne_root] at hlook_e
    have hres_l : ResolvePlace Ω_l .imm p ((h₀_r.step .loanShr).append vh) := by
      rcases hlift with ⟨_, _, _, hsame⟩ | ⟨_, ⟨rfl, _⟩, hany⟩
      · exact hsame ℓ_b hlook₀_l
      · exact hany h₀_r hlook₀_l
    refine finish_sharedBorrow_loanShr_pair hΩ_l hΩ_r hlook₀_l hlook₀_r hlook_vh hres_l himm_r hloan_r hupd_r 0 ?_
    intro ℓ w'_r Ω_a Ω_b x hupd_a hupd_b _ _ _
    rw [State.update_pushAbsList_of_ne_absId_priv hnotInAs,
        State.update_erase_ne_root_priv _ _ hne_root, hupd_a] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    rw [State.set_var_erase_unnamed_pushAbsList_priv]
    have hu_a : Ω_a (.unnamed u₀) = some v_u := by
      rw [State.update_apply_ne_root hupd_a hne_root, hu]
    exact StateRel.toAbs
      (by rw [State.set_ne _ _ (fun e => by cases e), hu_a])
      hto hnodup (fun A hA => ((hfresh A hA).of_update_priv hupd_a).set (.var x) (.borrowShr ℓ v_r.ty))
  · rcases State.decompose_lookup hlook₀_r with
      ⟨_, _, vh₀, rfl, _, _⟩ | ⟨aId, idx_r, A', u_slot, vh₀, rfl, hfind, hget_r, hsub_r⟩
    · exact False.elim (hnotInAs fun _ _ h => by rw [Hole.absId?_append'] at h; cases h)
    · have hex : ∃ B ∈ As, B.absId = aId :=
        Classical.byContradiction fun hall => hnotInAs fun B hB h =>
          hall ⟨B, hB, (Option.some.inj ((Hole.absId?_append' (.abs aId idx_r) vh₀).symm.trans h)).symm⟩
      obtain ⟨B, hB_mem, rfl⟩ := hex
      have hfreshB_e : (Ω_l.erase (.unnamed u₀)).FreshAbsId B.absId :=
        fun ⟨C, hC, hid⟩ => hfresh B hB_mem ⟨C, hC, hid⟩
      rw [State.findAbs?_pushAbsList_of_mem_priv hfreshB_e hnodup hB_mem] at hfind
      injection hfind with hEq_A; subst hEq_A
      obtain ⟨vh_v, hv_look, hv_upd_fn⟩ := ToAbs.exists_slot_loanShr_priv hto hB_mem hget_r hsub_r
      have hroot_u : Ω_l.lookup (.id (.unnamed u₀)) = some v_u := hu
      have hlook₀_l : Ω_l.lookup ((Hole.id (.unnamed u₀)).append vh_v) = some (.loanShr ℓ_b w_r) := by
        rw [State.lookup_append hroot_u vh_v, hv_look]
      have hres_l : ResolvePlace Ω_l .imm p ((((Hole.id (.unnamed u₀)).append vh_v).step .loanShr).append vh) := by
        rcases hlift with ⟨_, hnotAbs₀, _⟩ | ⟨_, ⟨rfl, _⟩, hany⟩
        · rw [Hole.insideAbs_append] at hnotAbs₀; cases hnotAbs₀
        · exact hany _ hlook₀_l
      refine finish_sharedBorrow_loanShr_pair hΩ_l hΩ_r hlook₀_l hlook₀_r hlook_vh hres_l himm_r hloan_r hupd_r 0 ?_
      intro ℓ w'_r Ω_a Ω_b x hupd_a hupd_b _ _ hcases
      have ⟨hnb_w, hsz_w, hty_w⟩ :
          w'_r.hasNoBorrowsOrBot = w_r.hasNoBorrowsOrBot ∧
          w'_r.sizeof = w_r.sizeof ∧ w'_r.ty = w_r.ty := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_upd, _⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨val_congr_of_lookup_update_priv (f := Val.hasNoBorrowsOrBot)
            (by intro a a' h; simp [Val.hasNoBorrowsOrBot, h]) hlook_vh hw_upd rfl,
            Val.update_sizeof_eq hlook_vh hw_upd rfl,
            val_congr_of_lookup_update_priv (f := Val.ty)
              (by intro a a' h; simp [Val.ty, h]) hlook_vh hw_upd rfl⟩
      obtain ⟨u'_slot, hu'_upd, _⟩ := Val.update_lookup_self u_slot vh₀ hsub_r (.loanShr ℓ_b w'_r)
      obtain ⟨v'_u, hv'_upd, hto'⟩ := hv_upd_fn hu'_upd hnb_w hsz_w hty_w
      rw [State.update_append hroot_u vh_v hv'_upd] at hupd_a
      simp only [State.update, Option.some.injEq] at hupd_a; subst hupd_a
      have hroot_r : ((Ω_l.erase (.unnamed u₀)).pushAbsList As).lookup (.abs B.absId idx_r) = some u_slot := by
        simp [State.lookup, State.findAbs?_pushAbsList_of_mem_priv hfreshB_e hnodup hB_mem, hget_r]
      have hlt_r : idx_r < B.vals.length := (List.getElem?_eq_some_iff.mp hget_r).1
      rw [State.update_append hroot_r vh₀ hu'_upd] at hupd_b
      simp only [State.update, State.findAbs?_pushAbsList_of_mem_priv hfreshB_e hnodup hB_mem,
        hlt_r, ↓reduceIte, State.updateAbsVals_pushAbsList_of_fresh_priv hfreshB_e, Option.some.injEq] at hupd_b
      subst hupd_b
      rw [State.set_set_comm Ω_l v'_u (.borrowShr ℓ v_r.ty) (fun e => by cases e),
          State.set_var_erase_unnamed_pushAbsList_priv]
      have herase : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).set (.unnamed u₀) v'_u).erase (.unnamed u₀) =
          (Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).erase (.unnamed u₀) :=
        State.ext (fun y => by by_cases hy : y = .unnamed u₀ <;> simp [hy]) rfl
      rw [← herase]
      refine StateRel.toAbs (State.set_self _ _ _) hto'
        (by rwa [RegionAbs.map_absId_set_vals_priv]) (fun A hA ⟨C, hC, hid⟩ => ?_)
      have hmem : A.absId ∈ As.map RegionAbs.absId := by
        rw [← RegionAbs.map_absId_set_vals_priv As B.absId (B.vals.set idx_r u'_slot)]
        exact List.mem_map_of_mem hA
      obtain ⟨A₀, hA₀, hA₀_id⟩ := List.mem_map.mp hmem
      exact hfresh A₀ hA₀ ⟨C, hC, hid.trans hA₀_id.symm⟩

theorem list_lift_cancel_idx_priv {α : Type} (pre suf : List α) (c : α) {j : Nat} {u : α}
    (hj : (pre ++ suf)[j]? = some u) :
    ∃ (j' : Nat) (pre_f suf_f : α → List α),
      (pre ++ [c] ++ suf)[j']? = some u ∧
      ∀ u', (pre ++ [c] ++ suf).set j' u' = pre_f u' ++ [c] ++ suf_f u' ∧
            (pre ++ suf).set j u' = pre_f u' ++ suf_f u' := by
  by_cases hlt : j < pre.length
  · rw [List.getElem?_append_left hlt] at hj
    refine ⟨j, fun u' => pre.set j u', fun _ => suf, ?_, fun u' => ⟨?_, List.set_append_left _ _ hlt⟩⟩
    · rw [List.append_assoc, List.getElem?_append_left hlt, hj]
    · rw [List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
  · have hle : pre.length ≤ j := by omega
    rw [List.getElem?_append_right hle] at hj
    have hle' : (pre ++ [c]).length ≤ j + 1 := by simp; omega
    have hsub : (j + 1) - (pre ++ [c]).length = j - pre.length := by simp
    refine ⟨j + 1, fun _ => pre, fun u' => suf.set (j - pre.length) u', ?_,
      fun u' => ⟨?_, List.set_append_right _ _ hle⟩⟩
    · rw [List.getElem?_append_right hle', hsub, hj]
    · rw [List.set_append_right _ _ hle', hsub]

theorem MergeAbs.exists_slot_loanShr_priv {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A)
    {idx : Nat} {u : Val} (hu : A.vals[idx]? = some u)
    {vh : ValHole} {ℓ_b : Loan} {w_r : Val}
    (hlook : u.lookup vh = some (.loanShr ℓ_b w_r)) :
    (∃ idx₀, A₀.vals[idx₀]? = some u ∧
      ∀ {w'_r u'}, u.update vh (.loanShr ℓ_b w'_r) = some u' →
        MergeAbs { A₀ with vals := A₀.vals.set idx₀ u' } A₁ { A with vals := A.vals.set idx u' }) ∨
    (∃ idx₁, A₁.vals[idx₁]? = some u ∧
      ∀ {w'_r u'}, u.update vh (.loanShr ℓ_b w'_r) = some u' →
        MergeAbs A₀ { A₁ with vals := A₁.vals.set idx₁ u' } { A with vals := A.vals.set idx u' }) := by
  induction hmerge with
  | union A₀ A₁ absId =>
    by_cases hlt : idx < A₀.vals.length
    · rw [List.getElem?_append_left hlt] at hu
      refine Or.inl ⟨idx, hu, fun {w'_r u'} _ => ?_⟩
      simpa only [List.set_append_left _ _ hlt] using
        MergeAbs.union { A₀ with vals := A₀.vals.set idx u' } A₁ absId
    · have hle : A₀.vals.length ≤ idx := by omega
      rw [List.getElem?_append_right hle] at hu
      refine Or.inr ⟨idx - A₀.vals.length, hu, fun {w'_r u'} _ => ?_⟩
      simpa only [List.set_append_right _ _ hle] using
        MergeAbs.union A₀ { A₁ with vals := A₁.vals.set (idx - A₀.vals.length) u' } absId
  | mutCancel hvals₀ hvals₁ _ ih =>
    rcases ih hu with ⟨idx₀, hu₀, hm₀⟩ | ⟨idx₁, hu₁, hm₁⟩
    · obtain ⟨j', pre_f, suf_f, hj', hset⟩ := list_lift_cancel_idx_priv _ _ _ hu₀
      refine Or.inl ⟨j', by rw [hvals₀]; exact hj', fun {w'_r u'} hu' => ?_⟩
      obtain ⟨hs₁, hs₂⟩ := hset u'
      simp only [hvals₀, hs₁]
      exact MergeAbs.mutCancel (A₀ := { absId := _, regions := _, vals := pre_f u' ++ _ ++ suf_f u' })
        rfl hvals₁ (by simpa only [hs₂] using hm₀ hu')
    · obtain ⟨j', pre_f, suf_f, hj', hset⟩ := list_lift_cancel_idx_priv _ _ _ hu₁
      refine Or.inr ⟨j', by rw [hvals₁]; exact hj', fun {w'_r u'} hu' => ?_⟩
      obtain ⟨hs₁, hs₂⟩ := hset u'
      simp only [hvals₁, hs₁]
      exact MergeAbs.mutCancel (A₁ := { absId := _, regions := _, vals := pre_f u' ++ _ ++ suf_f u' })
        hvals₀ rfl (by simpa only [hs₂] using hm₁ hu')
  | sharedCancel hloan hvals₁ _ ih =>
    rcases ih hu with ⟨idx₀, hu₀, hm₀⟩ | ⟨idx₁, hu₁, hm₁⟩
    · refine Or.inl ⟨idx₀, hu₀, fun {w'_r u'} hupd => ?_⟩
      have hlen := (List.getElem?_eq_some_iff.mp hu₀).1
      obtain ⟨idx_loan, hidx_loan⟩ := List.mem_iff_getElem?.mp hloan
      by_cases heq : idx₀ = idx_loan
      · subst heq
        rw [hidx_loan] at hu₀; injection hu₀ with hu_eq; subst hu_eq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp only [Val.lookup, Val.update, Option.some.injEq, Val.loanShr.injEq] at hlook hupd
          rcases hlook with ⟨rfl, rfl⟩; subst hupd
          exact MergeAbs.sharedCancel (List.mem_of_getElem? (List.getElem?_set_self hlen)) hvals₁ (hm₀ rfl)
        · rw [Val.lookup_prepend] at hlook
          cases δ <;> simp only [Val.lookup] at hlook <;> try contradiction
          have hupd₀ := hupd
          rw [Val.update_prepend] at hupd
          obtain ⟨v'_in, hv_upd, _⟩ := Val.update_lookup_self _ vh' hlook (.loanShr ℓ_b w'_r)
          dsimp only [Val.update] at hupd; rw [hv_upd] at hupd; injection hupd with hu'_eq; subst hu'_eq
          exact MergeAbs.sharedCancel (List.mem_of_getElem? (List.getElem?_set_self hlen)) hvals₁ (hm₀ hupd₀)
      · exact MergeAbs.sharedCancel
          (List.mem_of_getElem? (by rw [List.getElem?_set_ne heq, hidx_loan])) hvals₁ (hm₀ hupd)
    · obtain ⟨j', pre_f, suf_f, hj', hset⟩ := list_lift_cancel_idx_priv _ _ _ hu₁
      refine Or.inr ⟨j', by rw [hvals₁]; exact hj', fun {w'_r u'} hu' => ?_⟩
      obtain ⟨hs₁, hs₂⟩ := hset u'
      rw [hvals₁, hs₁]
      exact MergeAbs.sharedCancel hloan rfl (by simpa only [hs₂] using hm₁ hu')

theorem State.removeAbs_updateAbsVals_self_priv (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').removeAbs absId = Ω.removeAbs absId := by
  cases Ω with | mk env abs =>
  simp only [State.removeAbs, State.updateAbsVals, State.mk.injEq, true_and, bne]
  induction abs with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons]
    cases h : A.absId == absId <;> simp only [↓reduceIte, Bool.false_eq_true, List.filter_cons, h, Bool.not_true, Bool.not_false, ih]

theorem absId?_ne_of_lookup_removeAbs_priv {Ω : State} {h : Hole} {w : Val} {absId : AbsId}
    (hl : (Ω.removeAbs absId).lookup h = some w) :
    h.absId? ≠ some absId := by
  intro heq
  rcases State.decompose_lookup hl with ⟨_, _, vh, rfl, _, _⟩ | ⟨a, idx, _, _, vh, rfl, hfind, _, _⟩
  · rw [Hole.absId?_append'] at heq; cases heq
  · rw [Hole.absId?_append'] at heq; injection heq with hEq; subst hEq
    rw [State.findAbs?_removeAbs_self] at hfind; cases hfind

theorem list_any_set_eq_of_eq_priv {α : Type} {f : α → Bool} {L : List α} {idx : Nat} {u u' : α}
    (hget : L[idx]? = some u) (hfu : f u' = f u) :
    (L.set idx u').any f = L.any f := by
  induction L generalizing idx with
  | nil => simp at hget
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; simp [List.any_cons, hfu]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hget
      simp [List.any_cons, ih hget]

theorem regionAbs_flags_set_loanShr_priv (A : RegionAbs) {idx : Nat} {u u' w_r w'_r : Val}
    {vh : ValHole} {ℓ_b ℓ : Loan}
    (hget : A.vals[idx]? = some u)
    (hlook : u.lookup vh = some (.loanShr ℓ_b w_r))
    (hupd : u.update vh (.loanShr ℓ_b w'_r) = some u')
    (hbor : ∀ ℓ', w'_r.containsBorrowShrRes ℓ' = w_r.containsBorrowShrRes ℓ')
    (hlm : ∀ ℓ', w'_r.containsLoanMut ℓ' = w_r.containsLoanMut ℓ')
    (hln : ∀ ℓ', ℓ' ≠ ℓ → w'_r.containsLoan ℓ' = w_r.containsLoan ℓ') :
    let A' : RegionAbs := { A with vals := A.vals.set idx u' }
    (∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ') ∧
    (∀ ℓ', A'.containsLoanMut ℓ' = A.containsLoanMut ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → A'.containsLoan ℓ' = A.containsLoan ℓ') :=
  ⟨fun ℓ' => list_any_set_eq_of_eq_priv hget <|
      val_congr_of_lookup_update_priv (f := Val.containsBorrowShrRes ℓ')
        (by intro a a' h; simp [Val.containsBorrowShrRes, h]) hlook hupd (by simp [Val.containsBorrowShrRes, hbor ℓ']),
   fun ℓ' => list_any_set_eq_of_eq_priv hget <|
      val_congr_of_lookup_update_priv (f := Val.containsLoanMut ℓ')
        (by intro a a' h; simp [Val.containsLoanMut, h]) hlook hupd (by simp [Val.containsLoanMut, hlm ℓ']),
   fun ℓ' hne => list_any_set_eq_of_eq_priv hget <|
      val_congr_of_lookup_update_priv (f := Val.containsLoan ℓ')
        (by intro a a' h; simp [Val.containsLoan, h]) hlook hupd (by simp [Val.containsLoan, hln ℓ' hne])⟩

theorem sharedBorrow_mergeAbs_outside
    {Ω_l Ω'_r : State} {A₀ A₁ A : RegionAbs} {p : Place} {h₀_r : Hole}
    {ℓ_b ℓ_r : Loan} {w_r v_r v'_r : Val} {vh : ValHole}
    (hΩ_l : Ω_l.WF) (hΩ_r : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).WF)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne_abs : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hne_A : h₀_r.absId? ≠ some A.absId)
    (hlook₀_r : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h₀_r = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
    (hres_fn : Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_r) →
      ResolvePlace Ω_l .imm p ((h₀_r.step .loanShr).append vh))
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) v_r v'_r ℓ_r)
    (hupd_r : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update ((h₀_r.step .loanShr).append vh) v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hne_list : ∀ B ∈ [A], h₀_r.absId? ≠ some B.absId := fun B hB => (List.mem_singleton.mp hB) ▸ hne_A
  have hlook_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h₀_r = some (.loanShr ℓ_b w_r) := by
    rw [← State.lookup_pushAbsList_of_ne_absId_priv (As := [A]) hne_list]; exact hlook₀_r
  have hne₁ : h₀_r.absId? ≠ some A₁.absId := absId?_ne_of_lookup_removeAbs_priv hlook_rem
  have hlook_rem₀ : (Ω_l.removeAbs A₀.absId).lookup h₀_r = some (.loanShr ℓ_b w_r) := by
    rwa [State.lookup_removeAbs_ne_absId _ _ hne₁] at hlook_rem
  have hne₀ : h₀_r.absId? ≠ some A₀.absId := absId?_ne_of_lookup_removeAbs_priv hlook_rem₀
  have hlook₀_l : Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
    rwa [State.lookup_removeAbs_ne_absId _ _ hne₀] at hlook_rem₀
  refine finish_sharedBorrow_loanShr_pair hΩ_l hΩ_r hlook₀_l hlook₀_r hlook_vh
    (hres_fn hlook₀_l) himm_r hloan_r hupd_r 0 ?_
  intro ℓ w'_r Ω_a Ω_b x hupd_a hupd_b _ _ hcases
  have hupd_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).update h₀_r (.loanShr ℓ_b w'_r) =
      some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
    rw [State.update_removeAbs_ne_absId _ _ _ hne₁, State.update_removeAbs_ne_absId _ _ _ hne₀, hupd_a]; rfl
  rw [show (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) =
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbsList [A] from rfl,
      State.update_pushAbsList_of_ne_absId_priv (As := [A]) hne_list, hupd_rem] at hupd_b
  injection hupd_b with hEq_b; subst hEq_b
  have hA₀_a : (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)).findAbs? A₀.absId = some A₀ :=
    (State.findAbs?_update_ne_absId hne₀ hupd_a).trans hA₀
  have hA₁_a : (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)).findAbs? A₁.absId = some A₁ :=
    (State.findAbs?_update_ne_absId hne₁ hupd_a).trans hA₁
  refine StateRel.mergeAbs hA₀_a hA₁_a hne_abs hmerge
    ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq₀.of_update hupd_a))
    ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq₁.of_update hupd_a))
    ((hfreshAbs.of_update_priv hupd_rem).set (.var x) (.borrowShr ℓ v_r.ty)) ?_ ?_
  · intro ℓ' h₁ h₂
    have hno_rem : ¬ ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
      rcases hcases with ⟨_, rfl, _⟩ | ⟨hw_upd, _, hfl_l, _⟩
      · exact hnoDupShr ℓ' h₁ h₂
      · have hne_ℓ : ℓ' ≠ ℓ := fun e => hfl_l (e ▸ State.containsLoan_of_containsBorrowShrRes_priv
          (Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, h₁⟩))
        have hstep_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup (h₀_r.step .loanShr) = some w_r := by
          simp [State.lookup, hlook_rem]
        have hlk_vh_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup ((h₀_r.step .loanShr).append vh) = some v_r := by
          rw [State.lookup_append hstep_rem vh, hlook_vh]
        have hup_vh_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).update ((h₀_r.step .loanShr).append vh) (.loanShr ℓ v_r) =
            some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
          rw [State.update_append hstep_rem vh hw_upd]; simpa [State.update, hlook_rem] using hupd_rem
        exact State.not_containsLoanShr_of_update_loanShr_ne (hnoDupShr ℓ' h₁ h₂) hlk_vh_rem hne_ℓ hup_vh_rem
    exact State.not_containsLoanShr_set_of_false hno_rem (.var x) rfl
  · intro ℓ' h₁ h₂
    obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ' h₁ h₂
    have hne_ℓ_fn : Ω_l.FreshLoan ℓ → ℓ' ≠ ℓ := fun hfl_l e =>
      hfl_l (e ▸ Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, RegionAbs.containsLoan_of_containsLoanMut h₁⟩)
    rcases hcases with ⟨_, hEq_a, _, w₀, rfl⟩ | ⟨hw_upd, _, hfl_l, _⟩
    · subst hEq_a
      have hne_ℓ : ℓ' ≠ ℓ := fun e => by
        have hstep_l : Ω_a.lookup (h₀_r.step .loanShr) = some w_r := by simp [State.lookup, hlook₀_l]
        have hlk_vr : Ω_a.lookup ((h₀_r.step .loanShr).append vh) = some (.loanShr ℓ w₀) := by
          rw [State.lookup_append hstep_l vh, hlook_vh]
        have hshr_l : Ω_a.containsLoanShr ℓ :=
          (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.of_lookup hlk_vr (by simp [Val.treeSum, fLoanShr]))
        exact (hΩ_l.noMixedLoans ℓ hshr_l).1 (e ▸ Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, h₁⟩)
      exact ⟨State.FreshLoan.set_of_false hfl_rem (.var x) (by simp [Val.containsLoan, hne_ℓ]), hA_no⟩
    · have hne_ℓ := hne_ℓ_fn hfl_l
      have hstep_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup (h₀_r.step .loanShr) = some w_r := by
        simp [State.lookup, hlook_rem]
      have hlk_vh_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup ((h₀_r.step .loanShr).append vh) = some v_r := by
        rw [State.lookup_append hstep_rem vh, hlook_vh]
      have hup_vh_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).update ((h₀_r.step .loanShr).append vh) (.loanShr ℓ v_r) =
          some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
        rw [State.update_append hstep_rem vh hw_upd]; simpa [State.update, hlook_rem] using hupd_rem
      exact ⟨State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne hfl_rem hlk_vh_rem hne_ℓ hup_vh_rem)
        (.var x) (by simp [Val.containsLoan, hne_ℓ]), hA_no⟩

theorem sharedBorrow_mergeAbs
    {Ω_l Ω'_r : State} {A₀ A₁ A : RegionAbs} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne_abs : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hres_r : ResolvePlace (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) .imm p h_r)
    (hlook_r : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) v_r v'_r ℓ_r)
    (hupd_r : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hrel := StateRel.mergeAbs hA₀ hA₁ hne_abs hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  have hΩ_r := hrel.preserves_wf hΩ_l
  refine sharedBorrow_reduce_to_loanShr hΩ_l hrel (immStepRel_mergeAbs hA₀ hA₁ hmerge) hres_r hlook_r himm_r hloan_r hupd_r ?_
  intro p₀ h₀_r ℓ_b w_r vh rfl hlook₀_r hlook_vh hlift
  by_cases habs_eq : h₀_r.absId? = some A.absId
  · rcases State.decompose_lookup hlook₀_r with
      ⟨_, _, vh₀, rfl, _, _⟩ | ⟨aId, idx_r, A', u_slot, vh₀, rfl, hfind, hget_r, hsub_r⟩
    · rw [Hole.absId?_append'] at habs_eq; cases habs_eq
    · rw [Hole.absId?_append'] at habs_eq; injection habs_eq with hEq_a; subst hEq_a
      have hfind_A : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).findAbs? A.absId = some A :=
        State.findAbs?_pushAbsList_of_mem_priv (As := [A]) hfreshAbs (by simp) (List.mem_singleton_self _)
      rw [hfind_A] at hfind; injection hfind with hEq_A; subst hEq_A
      have hex_slot :
          ∃ (absId_s : AbsId) (idx_s : Nat) (A_s : RegionAbs) (mkA₀ mkA₁ : Val → RegionAbs),
            Ω_l.findAbs? absId_s = some A_s ∧ A_s.vals[idx_s]? = some u_slot ∧
            (∀ u', (mkA₀ u').absId = A₀.absId ∧ (mkA₁ u').absId = A₁.absId ∧
              (Ω_l.updateAbsVals absId_s (A_s.vals.set idx_s u')).findAbs? A₀.absId = some (mkA₀ u') ∧
              (Ω_l.updateAbsVals absId_s (A_s.vals.set idx_s u')).findAbs? A₁.absId = some (mkA₁ u') ∧
              ((Ω_l.updateAbsVals absId_s (A_s.vals.set idx_s u')).removeAbs A₀.absId).removeAbs A₁.absId =
                (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) ∧
            (∀ {w'_r u'}, u_slot.update vh₀ (.loanShr ℓ_b w'_r) = some u' →
              MergeAbs (mkA₀ u') (mkA₁ u') { A with vals := A.vals.set idx_r u' }) ∧
            (∀ {w'_r u'}, u_slot.update vh₀ (.loanShr ℓ_b w'_r) = some u' →
              (∀ ℓ', w'_r.containsBorrowShrRes ℓ' = w_r.containsBorrowShrRes ℓ') →
              (∀ ℓ', w'_r.containsLoanMut ℓ' = w_r.containsLoanMut ℓ') →
              (∀ ℓ', (mkA₁ u').containsBorrowShrRes ℓ' = A₁.containsBorrowShrRes ℓ') ∧
              (∀ ℓ', (mkA₀ u').containsLoanMut ℓ' = A₀.containsLoanMut ℓ')) := by
        rcases MergeAbs.exists_slot_loanShr_priv hmerge hget_r hsub_r with
          ⟨idx₀, hget₀, hm₀⟩ | ⟨idx₁, hget₁, hm₁⟩
        · exact ⟨A₀.absId, idx₀, A₀, fun u' => { A₀ with vals := A₀.vals.set idx₀ u' }, fun _ => A₁,
            hA₀, hget₀,
            fun u' => ⟨rfl, rfl, State.findAbs?_updateAbsVals_self hA₀ _,
              (State.findAbs?_updateAbsVals_ne Ω_l hne_abs.symm _).trans hA₁,
              congrArg (·.removeAbs A₁.absId) (State.removeAbs_updateAbsVals_self_priv _ _ _)⟩,
            hm₀, fun hu' _ hlm => ⟨fun _ => rfl, fun ℓ' => list_any_set_eq_of_eq_priv hget₀ <|
              val_congr_of_lookup_update_priv (f := Val.containsLoanMut ℓ')
                (by intro a a' h; simp [Val.containsLoanMut, h]) hsub_r hu' (by simp [Val.containsLoanMut, hlm ℓ'])⟩⟩
        · exact ⟨A₁.absId, idx₁, A₁, fun _ => A₀, fun u' => { A₁ with vals := A₁.vals.set idx₁ u' },
            hA₁, hget₁,
            fun u' => ⟨rfl, rfl, (State.findAbs?_updateAbsVals_ne Ω_l hne_abs _).trans hA₀,
              State.findAbs?_updateAbsVals_self hA₁ _,
              by rw [← State.removeAbs_updateAbsVals, State.removeAbs_updateAbsVals_self_priv]⟩,
            hm₁, fun hu' hbor _ => ⟨fun ℓ' => list_any_set_eq_of_eq_priv hget₁ <|
              val_congr_of_lookup_update_priv (f := Val.containsBorrowShrRes ℓ')
                (by intro a a' h; simp [Val.containsBorrowShrRes, h]) hsub_r hu' (by simp [Val.containsBorrowShrRes, hbor ℓ']),
              fun _ => rfl⟩⟩
      obtain ⟨absId_s, idx_s, A_s, mkA₀, mkA₁, hA_s, hget_s, hstate_fn, hm_fn, hflags_fn⟩ := hex_slot
      have hroot_l : Ω_l.lookup (.abs absId_s idx_s) = some u_slot := by simp [State.lookup, hA_s, hget_s]
      have hlook₀_l : Ω_l.lookup ((Hole.abs absId_s idx_s).append vh₀) = some (.loanShr ℓ_b w_r) := by
        rw [State.lookup_append hroot_l vh₀, hsub_r]
      have hres_l : ResolvePlace Ω_l .imm p ((((Hole.abs absId_s idx_s).append vh₀).step .loanShr).append vh) := by
        rcases hlift with ⟨_, hnotAbs₀, _⟩ | ⟨_, ⟨rfl, _⟩, hany⟩
        · rw [Hole.insideAbs_append] at hnotAbs₀; cases hnotAbs₀
        · exact hany _ hlook₀_l
      refine finish_sharedBorrow_loanShr_pair hΩ_l hΩ_r hlook₀_l hlook₀_r hlook_vh hres_l himm_r hloan_r hupd_r 0 ?_
      intro ℓ w'_r Ω_a Ω_b x hupd_a hupd_b _ _ hcases
      obtain ⟨u'_slot, hu'_upd, _⟩ := Val.update_lookup_self u_slot vh₀ hsub_r (.loanShr ℓ_b w'_r)
      have hlt_s : idx_s < A_s.vals.length := (List.getElem?_eq_some_iff.mp hget_s).1
      have hupd_a_eq : Ω_l.update ((Hole.abs absId_s idx_s).append vh₀) (.loanShr ℓ_b w'_r) =
          some (Ω_l.updateAbsVals absId_s (A_s.vals.set idx_s u'_slot)) := by
        rw [State.update_append hroot_l vh₀ hu'_upd]; simp [State.update, hA_s, hlt_s]
      rw [hupd_a_eq] at hupd_a; injection hupd_a with hEq_a; subst hEq_a
      have hroot_r : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup (.abs A.absId idx_r) = some u_slot := by
        simp [State.lookup, hfind_A, hget_r]
      have hlt_r : idx_r < A.vals.length := (List.getElem?_eq_some_iff.mp hget_r).1
      rw [State.update_append hroot_r vh₀ hu'_upd] at hupd_b
      simp only [State.update, hfind_A, hlt_r, ↓reduceIte, Option.some.injEq] at hupd_b
      rw [show (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) =
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbsList [A] from rfl,
          State.updateAbsVals_pushAbsList_of_fresh_priv hfreshAbs] at hupd_b
      simp only [List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte] at hupd_b
      subst hupd_b
      obtain ⟨hid₀, hid₁, hfind₀', hfind₁', hrem_eq⟩ := hstate_fn u'_slot
      have ⟨hbor_w, hlm_w, hln_w⟩ :
          (∀ ℓ', w'_r.containsBorrowShrRes ℓ' = w_r.containsBorrowShrRes ℓ') ∧
          (∀ ℓ', w'_r.containsLoanMut ℓ' = w_r.containsLoanMut ℓ') ∧
          (∀ ℓ', ℓ' ≠ ℓ → w'_r.containsLoan ℓ' = w_r.containsLoan ℓ') := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_upd, _⟩
        · exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
        · exact ⟨fun ℓ' => val_congr_of_lookup_update_priv (f := Val.containsBorrowShrRes ℓ')
              (by intro a a' h; simp [Val.containsBorrowShrRes, h]) hlook_vh hw_upd rfl,
            fun ℓ' => val_congr_of_lookup_update_priv (f := Val.containsLoanMut ℓ')
              (by intro a a' h; simp [Val.containsLoanMut, h]) hlook_vh hw_upd rfl,
            fun ℓ' hne => val_congr_of_lookup_update_priv (f := Val.containsLoan ℓ')
              (by intro a a' h; simp [Val.containsLoan, h]) hlook_vh hw_upd (by simp [Val.containsLoan, hne])⟩
      obtain ⟨hA₁_bor, hA₀_lm⟩ := hflags_fn hu'_upd hbor_w hlm_w
      obtain ⟨hA_bor, hA_lm, hA_ln⟩ := regionAbs_flags_set_loanShr_priv A (ℓ := ℓ) hget_r hsub_r hu'_upd hbor_w hlm_w hln_w
      have hrem_set : (((Ω_l.updateAbsVals absId_s (A_s.vals.set idx_s u'_slot)).set (.var x) (.borrowShr ℓ v_r.ty)).removeAbs
          (mkA₀ u'_slot).absId).removeAbs (mkA₁ u'_slot).absId =
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).set (.var x) (.borrowShr ℓ v_r.ty) := by
        rw [hid₀, hid₁]; exact congrArg (fun S => State.set S (.var x) (.borrowShr ℓ v_r.ty)) hrem_eq
      have hgoal_eq : ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbsList
          [{ A with vals := A.vals.set idx_r u'_slot }]).set (.var x) (.borrowShr ℓ v_r.ty)) =
          ((((Ω_l.updateAbsVals absId_s (A_s.vals.set idx_s u'_slot)).set (.var x) (.borrowShr ℓ v_r.ty)).removeAbs
            (mkA₀ u'_slot).absId).removeAbs (mkA₁ u'_slot).absId).pushAbs { A with vals := A.vals.set idx_r u'_slot } := by
        rw [hrem_set]; rfl
      rw [hgoal_eq]
      refine StateRel.mergeAbs (by rw [hid₀]; exact hfind₀') (by rw [hid₁]; exact hfind₁')
        (by rw [hid₀, hid₁]; exact hne_abs) (hm_fn hu'_upd)
        (by rw [hid₀]; exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq₀.of_update hupd_a_eq))
        (by rw [hid₁]; exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq₁.of_update hupd_a_eq))
        (by rw [hrem_set]; exact hfreshAbs.set (.var x) (.borrowShr ℓ v_r.ty)) ?_ ?_
      · intro ℓ' h₁ h₂
        rw [hA₁_bor] at h₁; rw [hA_bor] at h₂; rw [hrem_set]
        exact State.not_containsLoanShr_set_of_false (hnoDupShr ℓ' h₁ h₂) (.var x) rfl
      · intro ℓ' h₁ h₂
        rw [hA₀_lm] at h₁; rw [hA_lm] at h₂; rw [hrem_set]
        obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ' h₁ h₂
        have hne_ℓ : ℓ' ≠ ℓ := by
          rcases hcases with ⟨_, hEq_Ω, _, w₀, rfl⟩ | ⟨_, _, hfl_l, _⟩
          · intro e
            have hstep_l : Ω_l.lookup (((Hole.abs absId_s idx_s).append vh₀).step .loanShr) = some w_r := by
              simp [State.lookup, hlook₀_l]
            have hlk_vr : Ω_l.lookup ((((Hole.abs absId_s idx_s).append vh₀).step .loanShr).append vh) = some (.loanShr ℓ w₀) := by
              rw [State.lookup_append hstep_l vh, hlook_vh]
            have hshr_l : Ω_l.containsLoanShr ℓ :=
              (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
                (State.AnyValTree.of_lookup hlk_vr (by simp [Val.treeSum, fLoanShr]))
            exact (hΩ_l.noMixedLoans ℓ hshr_l).1 (e ▸ Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, h₁⟩)
          · exact fun e => hfl_l (e ▸ Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, RegionAbs.containsLoan_of_containsLoanMut h₁⟩)
        exact ⟨State.FreshLoan.set_of_false hfl_rem (.var x) (by simp [Val.containsLoan, hne_ℓ]),
          (hA_ln ℓ' hne_ℓ).trans hA_no⟩
  · exact sharedBorrow_mergeAbs_outside hΩ_l hΩ_r hA₀ hA₁ hne_abs hmerge huniq₀ huniq₁
      hfreshAbs hnoDupShr hnoDupMut habs_eq hlook₀_r hlook_vh
      (fun hl => by
        rcases hlift with ⟨_, _, _, hsame⟩ | ⟨_, ⟨rfl, _⟩, hany⟩
        · exact hsame ℓ_b hl
        · exact hany h₀_r hl)
      himm_r hloan_r hupd_r

theorem ResolvePlace.unwrap_freshSharedLoan_priv
    {Ω_l Ω_r : State} {p : Place} {h₀ h_r : Hole} {u : Val} {ℓ₀ : Loan}
    (hlook₀ : Ω_l.lookup h₀ = some u)
    (hfreshLoan : Ω_l.FreshLoan ℓ₀)
    (hupd : Ω_l.update h₀ (.loanShr ℓ₀ u) = some Ω_r)
    (hres : ResolvePlace Ω_r .imm p h_r) :
    (¬ h₀.IsPrefixOf h_r ∧ ResolvePlace Ω_l .imm p h_r) ∨
    (h_r = h₀ ∧ ResolvePlace Ω_l .imm p h₀) ∨
    (∃ vh, h_r = (h₀.step .loanShr).append vh ∧ ResolvePlace Ω_l .imm p (h₀.append vh)) := by
  have hlook₀_r : Ω_r.lookup h₀ = some (.loanShr ℓ₀ u) := State.lookup_of_update hupd
  have hlook_sub : ∀ vh, Ω_r.lookup ((h₀.step .loanShr).append vh) = Ω_l.lookup (h₀.append vh) :=
    fun vh => State.lookup_append_congr (by simp [State.lookup, hlook₀_r, hlook₀]) vh
  have hclass : ∀ {R : Hole → Prop} {h' : Hole} (δ : ValStep),
      ¬ h₀.IsPrefixOf h' → R (h'.step δ) →
      (¬ h₀.IsPrefixOf (h'.step δ) ∧ R (h'.step δ)) ∨ (h'.step δ = h₀ ∧ R h₀) := by
    intro R h' δ hnp hR
    by_cases heq : h'.step δ = h₀
    · exact Or.inr ⟨heq, heq ▸ hR⟩
    · refine Or.inl ⟨fun hp => ?_, hR⟩
      obtain ⟨vh, hvh⟩ := Hole.isPrefixOf_iff_append.mp hp
      cases vh with
      | here => exact heq hvh
      | step vh' _ => cases hvh; exact hnp (Hole.isPrefixOf_iff_append.mpr ⟨vh', rfl⟩)
  refine @ResolvePlace.rec Ω_r
    (fun k p h_r _ => k = .imm →
      (¬ h₀.IsPrefixOf h_r ∧ ResolvePlace Ω_l .imm p h_r) ∨
      (h_r = h₀ ∧ ResolvePlace Ω_l .imm p h₀) ∨
      (∃ vh, h_r = (h₀.step .loanShr).append vh ∧ ResolvePlace Ω_l .imm p (h₀.append vh)))
    (fun k p h_r _ => k = .imm →
      (¬ h₀.IsPrefixOf h_r ∧ ResolvePlaceIn Ω_l .imm p h_r) ∨
      (h_r = h₀ ∧ ResolvePlaceIn Ω_l .imm p h₀) ∨
      (∃ vh, h_r = (h₀.step .loanShr).append vh ∧ ResolvePlaceIn Ω_l .imm p (h₀.append vh)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h_r hres rfl
  · intro _ x _ hdom_r _
    have hdom_l : Ω_l.inDom x := by
      simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom_r ⊢
      rwa [← State.update_eq_none_iff hlook₀ hupd (.var x)]
    by_cases hp : h₀.IsPrefixOf (.id (.var x))
    · obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      cases vh <;> cases heq
      exact Or.inr (Or.inl ⟨rfl, .base hdom_l⟩)
    · exact Or.inl ⟨hp, .base hdom_l⟩
  · intro _ _ h' v₀ v₁ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨rfl, _⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', v₁', hlook_l, _⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).1 v₀ v₁ hlook
      exact (hclass .fst hnp (ResolvePlace.projPairFst hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inl)
    · rw [hlook₀_r] at hlook; cases hlook
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inr ⟨vh.step .fst, rfl, .projPairFst hp_l hlook⟩)
  · intro _ _ h' v₀ v₁ _ hlook hfst ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨rfl, _⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', v₁', hlook_l, hsz⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).1 v₀ v₁ hlook
      exact (hclass .snd hnp (ResolvePlace.projPairSnd hp_l hlook_l (hsz.trans hfst))).elim Or.inl (Or.inr ∘ Or.inl)
    · rw [hlook₀_r] at hlook; cases hlook
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inr ⟨vh.step .snd, rfl, .projPairSnd hp_l hlook hfst⟩)
  · intro _ _ h' v₀ τ₁ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨rfl, _⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', hlook_l⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).2.1 v₀ τ₁ hlook
      exact (hclass .left hnp (ResolvePlace.projSumLeft hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inl)
    · rw [hlook₀_r] at hlook; cases hlook
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inr ⟨vh.step .left, rfl, .projSumLeft hp_l hlook⟩)
  · intro _ _ h' v₁ τ₀ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨rfl, _⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₁', hlook_l⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).2.2.1 v₁ τ₀ hlook
      exact (hclass .right hnp (ResolvePlace.projSumRight hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inl)
    · rw [hlook₀_r] at hlook; cases hlook
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inr ⟨vh.step .right, rfl, .projSumRight hp_l hlook⟩)
  · intro _ _ h' ℓ v₀ _ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨rfl, _⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨ℓ', v₀', hlook_l⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).2.2.2 ℓ v₀ hlook
      exact (hclass .borrowMut hnp (ResolvePlace.derefMutBorrow (Or.inl rfl) hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inl)
    · rw [hlook₀_r] at hlook; cases hlook
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inr ⟨vh.step .borrowMut, rfl, .derefMutBorrow (Or.inl rfl) hp_l hlook⟩)
  · intro p' h_bor h_loan ℓ τ w _ hlook_bor hlook_loan ih hk
    have ⟨h_bor_l, hp_bor_l, hlook_bor_l⟩ : ∃ h_bor_l, ResolvePlaceIn Ω_l .imm p' h_bor_l ∧ Ω_l.lookup h_bor_l = some (.borrowShr ℓ τ) := by
      rcases ih hk with ⟨hnp, hp_l⟩ | ⟨rfl, _⟩ | ⟨vh, rfl, hp_l⟩
      · have hdisj : h₀.Disjoint h_bor := ⟨hnp, fun hp₂ => by
          obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
          rw [State.lookup_append hlook_bor vh] at hlook₀_r
          obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook₀_r
          cases hEq⟩
        exact ⟨h_bor, hp_l, by rw [← State.lookup_of_update_disjoint hdisj hupd, hlook_bor]⟩
      · rw [hlook₀_r] at hlook_bor; cases hlook_bor
      · rw [hlook_sub vh] at hlook_bor; exact ⟨h₀.append vh, hp_l, hlook_bor⟩
    have hne_ℓ : ℓ ≠ ℓ₀ := hfreshLoan.ne_of_containsBorrowShrRes
      (State.containsBorrowShrRes_of_lookup_any hlook_bor_l (by simp [Val.containsBorrowShrRes]))
    by_cases hp : h₀.IsPrefixOf h_loan
    · obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ, vh, rfl⟩
      · rw [Hole.append_here, hlook₀_r] at hlook_loan
        cases hlook_loan; exact False.elim (hne_ℓ rfl)
      · rw [Hole.append_prepend] at hlook_loan ⊢
        cases δ with
        | loanShr =>
          rw [hlook_sub vh] at hlook_loan
          exact Or.inr (Or.inr ⟨vh, rfl, .derefSharedBorrow hp_bor_l hlook_bor_l hlook_loan⟩)
        | fst | snd | left | right | borrowMut =>
          rw [State.lookup_append_none (by simp [State.lookup, hlook₀_r]) vh] at hlook_loan
          cases hlook_loan
    · obtain ⟨w', hlook_loan_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook₀ hupd hp hlook_loan
      exact Or.inl ⟨hp, .derefSharedBorrow hp_bor_l hlook_bor_l hlook_loan_l⟩
  · intro _ _ _ _ ih hk
    rcases ih hk with ⟨hnp, h_l⟩ | ⟨rfl, h_l⟩ | ⟨vh, rfl, h_l⟩
    · exact Or.inl ⟨hnp, .sub h_l⟩
    · exact Or.inr (Or.inl ⟨rfl, .sub h_l⟩)
    · exact Or.inr (Or.inr ⟨vh, rfl, .sub h_l⟩)
  · intro _ h' ℓ v₀ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨rfl, hp_l⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', hlook_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook₀ hupd hnp hlook
      exact (hclass .loanShr hnp (ResolvePlaceIn.sharedLoan hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr ⟨.here, rfl, hp_l⟩)
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inr ⟨vh.step .loanShr, rfl, .sharedLoan hp_l hlook⟩)

theorem sharedBorrow_freshSharedLoan_not_prefix_priv
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h₀ h_r : Hole} {u v_r v'_r : Val} {ℓ₀ ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hΩ_r : Ω_r.WF)
    (hlook₀ : Ω_l.lookup h₀ = some u)
    (hfreshLoan : Ω_l.FreshLoan ℓ₀)
    (hupd : Ω_l.update h₀ (.loanShr ℓ₀ u) = some Ω_r)
    (hnotLoanShr : ∀ ℓ' w, u ≠ .loanShr ℓ' w)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h₀ ≠ .step h' .loanShr)
    (hcan : u.canTakeImmBor = Bool.true)
    (hnp₀ : ¬ h₀.IsPrefixOf h_r)
    (hres_l : ResolvePlace Ω_l .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  by_cases hp : h_r.IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact False.elim (hnp₀ (Hole.isPrefixOf_refl _))
    · obtain ⟨v_l, hlook_l⟩ : ∃ v_l, Ω_l.lookup h_r = some v_l := by
        cases h : Ω_l.lookup h_r with
        | none => rw [State.lookup_append_none h] at hlook₀; cases hlook₀
        | some v_l => exact ⟨v_l, rfl⟩
      obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
      have hlook_r' : Ω_r.lookup h_r = some v_r' := State.lookup_of_update hΩ_upd
      rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
      have hvl_sub : v_l.lookup (Hole.ValHole.prepend δ₀ vh') = some u := by
        rw [← State.lookup_append hlook_l, hlook₀]
      have himm_l : v_l.canTakeImmBor = Bool.true := by
        rw [← val_congr_of_lookup_update_priv (f := Val.canTakeImmBor)
          (by intro a a' h; simp [Val.canTakeImmBor, h]) hvl_sub hv_upd (by simp [Val.canTakeImmBor, hcan])]
        exact himm_r
      have hty_eq : v_r'.ty = v_l.ty :=
        val_congr_of_lookup_update_priv (f := Val.ty)
          (by intro a a' h; simp [Val.ty, h]) hvl_sub hv_upd rfl
      have houter := Val.outerLoanShr?_of_update_prepend hv_upd
      rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · cases v_l with
        | loanShr ℓ_l w_l =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at houter; subst houter
          rw [State.update_self_of_lookup_uniqueAbsIn (hΩ_r.allUniqueAbs.uniqueAbsIn h_r) hlook_r'] at hupd_r
          injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn (hΩ_l.allUniqueAbs.uniqueAbsIn h_r) hlook_l
          have hne_0r : ℓ₀ ≠ ℓ_r := fun e => by
            subst e; have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
            simp [Val.containsLoan] at hc
          refine ⟨h_r, .loanShr ℓ_r w_l, .loanShr ℓ_r w_l, ℓ_r, Ω_l, hres_l, hlook_l, himm_l,
            Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
          rw [hty_eq]
          have hne := State.root_ne_id_of_lookup_of_eq_none hlook₀ hx_l
          exact StateRel.freshSharedLoan
            (by rw [State.lookup_set_ne_root _ _ hne, hlook₀])
            (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_0r]))
            (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
            hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
            hnotStepShr hcan
        | _ => simp [Val.outerLoanShr?] at houter
      · have hnot_l : ∀ ℓ' w, v_l ≠ .loanShr ℓ' w := by
          rintro ℓ' w rfl; cases v_r' with
          | loanShr ℓ'' w'' => exact hnot_r ℓ'' w'' rfl
          | _ => simp [Val.outerLoanShr?] at houter
        obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
          finish_sharedLoan_fresh (mkBor := fun ℓ => .borrowShr ℓ v_l.ty)
            (fun ℓ ℓ' => by simp [Val.substLoan]) (fun ℓ ℓ' hne => by simp [Val.containsLoan, hne])
            (fun _ _ => rfl) (fun _ _ => rfl) hlook_l hnot_l hlook_r' hfresh_r hupd_r (ℓ₀ + 1)
            (fun ℓ _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _ => by
              have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt hle
              obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
                State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
              rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
              rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
              rw [hlook₀] at hlook_w
              have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
              have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
              have huniq_w : ((h_r.step .loanShr).append (Hole.ValHole.prepend δ₀ vh')).UniqueAbsIn Ω'_l :=
                (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
              exact StateRel.freshSharedLoan (by rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
                (State.FreshLoan.set_of_false (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_0ℓ hupd_ℓ_l)
                  (.var x) (by simp [Val.containsLoan, hne_0ℓ]))
                (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
                hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
                (Hole.append_prepend_ne_step_loanShr hnotStepShr _) hcan)
        exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l, hty_eq ▸ hval⟩
  · have hdisj : h₀.Disjoint h_r := ⟨hnp₀, hp⟩
    have hlook_eq : Ω_r.lookup h_r = Ω_l.lookup h_r := State.lookup_of_update_disjoint hdisj hupd
    have hlook_l : Ω_l.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
    refine finish_sharedBorrow_same_hole hΩ_l hΩ_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r (ℓ₀ + 1) ?_
    intro ℓ w Ω_a Ω_b x hupd_a hupd_b hlook_a _ _ hx_a _ hcases
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook₀]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_a : Ω_a.FreshLoan ℓ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, hle, _, _⟩
      · exact hfreshLoan
      · exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
    have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
      subst e; have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
      simp [Val.containsLoan] at hc
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    exact StateRel.freshSharedLoan (by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [Val.containsLoan, hne_0ℓ]))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
      hnotStepShr hcan

theorem sharedBorrow_freshSharedLoan
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h₀ h_r : Hole} {u v_r v'_r : Val} {ℓ₀ ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hΩ_r : Ω_r.WF)
    (hlook₀ : Ω_l.lookup h₀ = some u)
    (hfreshLoan : Ω_l.FreshLoan ℓ₀)
    (hupd : Ω_l.update h₀ (.loanShr ℓ₀ u) = some Ω_r)
    (hnotLoanShr : ∀ ℓ' w, u ≠ .loanShr ℓ' w)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h₀ ≠ .step h' .loanShr)
    (hcan : u.canTakeImmBor = Bool.true)
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hlook₀_r : Ω_r.lookup h₀ = some (.loanShr ℓ₀ u) := State.lookup_of_update hupd
  rcases ResolvePlace.unwrap_freshSharedLoan_priv hlook₀ hfreshLoan hupd hres_r with
    ⟨hnp₀, hres_l⟩ | ⟨heq_r, hres_l⟩ | ⟨vh, rfl, hres_l⟩
  · exact sharedBorrow_freshSharedLoan_not_prefix_priv hΩ_l hΩ_r hlook₀ hfreshLoan hupd
      hnotLoanShr huniq hnotStepShr hcan hnp₀ hres_l hlook_r himm_r hloan_r hupd_r
  · subst h_r
    rw [hlook₀_r] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, heq_r, rfl⟩ | ⟨hnot_r, _, _⟩
    · injection heq_r with hℓ_eq _; subst hℓ_eq
      rw [State.update_self_of_lookup_uniqueAbsIn (hΩ_r.allUniqueAbs.uniqueAbsIn h₀) hlook₀_r] at hupd_r
      injection hupd_r with hEq; subst hEq
      exact ⟨h₀, u, .loanShr ℓ₀ u, ℓ₀, Ω_r, hres_l, hlook₀, hcan,
        Or.inr ⟨hnotLoanShr, hfreshLoan, rfl⟩, hupd, ValStateRel.refl _ _⟩
    · exact False.elim (hnot_r ℓ₀ u rfl)
  · have hlook_step_r : Ω_r.lookup (h₀.step .loanShr) = some u := by simp [State.lookup, hlook₀_r]
    have hlook_l : Ω_l.lookup (h₀.append vh) = some v_r := by
      rw [← State.lookup_append_congr (hlook_step_r.trans hlook₀.symm) vh, hlook_r]
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · rw [Hole.append_here] at hres_r
      exact False.elim (ResolvePlace.ne_step_loanShr_of_not_loanShr hres_r hlook_step_r hnotLoanShr)
    · rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · rw [State.update_self_of_lookup_uniqueAbsIn (hΩ_r.allUniqueAbs.uniqueAbsIn _) hlook_r] at hupd_r
        injection hupd_r with hEq; subst hEq
        have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn (hΩ_l.allUniqueAbs.uniqueAbsIn _) hlook_l
        have hne_0r : ℓ₀ ≠ ℓ_r := fun e => by
          subst e; have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
          simp [Val.containsLoan] at hc
        refine ⟨_, _, _, ℓ_r, Ω_l, hres_l, hlook_l, himm_r, Or.inl ⟨w_r, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
        have hne := State.root_ne_id_of_lookup_of_eq_none hlook₀ hx_l
        exact StateRel.freshSharedLoan (by rw [State.lookup_set_ne_root _ _ hne, hlook₀])
          (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_0r]))
          (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl) hnotLoanShr ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
          hnotStepShr hcan
      · obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
          finish_sharedLoan_fresh (mkBor := fun ℓ => .borrowShr ℓ v_r.ty)
            (fun ℓ ℓ' => by simp [Val.substLoan]) (fun ℓ ℓ' hne => by simp [Val.containsLoan, hne])
            (fun _ _ => rfl) (fun _ _ => rfl) hlook_l hnot_r hlook_r hfresh_r hupd_r (ℓ₀ + 1)
            (fun ℓ _ _ hle Ω_a Ω_b hupd_a hupd_b x hx_l _ => by
              have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt hle
              obtain ⟨u', hu'_upd, hΩ_a⟩ := State.update_append_inv hlook₀ (Hole.ValHole.prepend δ₀ vh') hupd_a
              obtain ⟨u'', hu''_upd, hΩ_b⟩ := State.update_append_inv hlook_step_r (Hole.ValHole.prepend δ₀ vh') hupd_b
              rw [hu'_upd] at hu''_upd; injection hu''_upd with hEq_u; subst hEq_u
              simp only [State.update, hlook₀_r, State.update_idem hupd] at hΩ_b
              have hupd_ab : Ω_a.update h₀ (.loanShr ℓ₀ u') = some Ω_b := by rw [State.update_idem hΩ_a, hΩ_b]
              have hlook_a₀ : Ω_a.lookup h₀ = some u' := State.lookup_of_update hΩ_a
              have hx_a : Ω_a (.var x) = none := (State.update_eq_none_iff hlook_l hupd_a (.var x)).mpr hx_l
              have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
              have hu_sub : u.lookup (Hole.ValHole.prepend δ₀ vh') = some v_r := by
                rw [← State.lookup_append hlook₀, hlook_l]
              have hcan_u' : u'.canTakeImmBor = Bool.true := by
                rw [val_congr_of_lookup_update_priv (f := Val.canTakeImmBor)
                  (by intro a a' h; simp [Val.canTakeImmBor, h]) hu_sub hu'_upd (by simp [Val.canTakeImmBor, himm_r])]
                exact hcan
              have hnot_u' : ∀ ℓ' w, u' ≠ .loanShr ℓ' w := by
                have ho := Val.outerLoanShr?_of_update_prepend hu'_upd
                rintro ℓ' w rfl; cases u with
                | loanShr ℓ'' w'' => exact hnotLoanShr ℓ'' w'' rfl
                | _ => simp [Val.outerLoanShr?] at ho
              exact StateRel.freshSharedLoan (by rw [State.lookup_set_ne_root _ _ hne, hlook_a₀])
                (State.FreshLoan.set_of_false (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_0ℓ hupd_a)
                  (.var x) (by simp [Val.containsLoan, hne_0ℓ]))
                (by rw [State.update_set_ne_root _ _ _ hne, hupd_ab]; rfl)
                hnot_u' ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
                hnotStepShr hcan_u')
        exact ⟨_, v_r, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_r, hloan_l, hupd_l, hval⟩

theorem RewriteBorrowShr.lookup_preserve_priv
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    (∀ x, Ω₂.inDom x → Ω₁.inDom x) ∧
    (∀ {h : Hole} {v₂ : Val}, Ω₂.lookup h = some v₂ →
      ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.sizeof = v₂.sizeof ∧ v₁.canTakeImmBor = v₂.canTakeImmBor ∧
        v₁.outerLoanShr? = v₂.outerLoanShr? ∧
        (∀ a b, v₂ = .pair a b → ∃ a' b', v₁ = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, v₂ = .left a τ → ∃ a', v₁ = .left a' τ) ∧
        (∀ b τ, v₂ = .right b τ → ∃ b', v₁ = .right b' τ) ∧
        (∀ ℓ a, v₂ = .borrowMut ℓ a → ∃ a', v₁ = .borrowMut ℓ a') ∧
        (∀ ℓ a, v₂ = .loanShr ℓ a → ∃ a', v₁ = .loanShr ℓ a') ∧
        (∀ ℓ τ, v₂ = .borrowShr ℓ τ → v₁ = .borrowShr ℓ τ ∨ (ℓ = ℓ₁ ∧ v₁ = .borrowShr ℓ₀ τ))) :=
  hrew.lookup_preserve

theorem ResolvePlace.unwrap_rewriteBorrowShr_split_priv
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h_loan h_r : Hole} {u : Val} {p : Place}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook₁_loan : Ω₁.lookup h_loan = some (.loanShr ℓ₀ (.loanShr ℓ₁ u)))
    (huniq₁_ℓ₁ : ∀ {h' : Hole} {w' : Val}, Ω₁.lookup h' = some (.loanShr ℓ₁ w') → h' = h_loan.step .loanShr)
    (hres : ResolvePlace Ω₂ .imm p h_r) :
    ResolvePlace Ω₁ .imm p h_r ∨ (h_r = h_loan.step .loanShr ∧ ResolvePlace Ω₁ .imm p h_loan) := by
  obtain ⟨hdom, hlk⟩ := hrew.lookup_preserve_priv
  refine @ResolvePlace.rec Ω₂
    (fun k p h_r _ => k = .imm →
      ResolvePlace Ω₁ .imm p h_r ∨ (h_r = h_loan.step .loanShr ∧ ResolvePlace Ω₁ .imm p h_loan))
    (fun k p h_r _ => k = .imm → ResolvePlaceIn Ω₁ .imm p h_r)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h_r hres rfl
  · intro _ x _ hdom_r _; exact Or.inl (.base (hdom x hdom_r))
  · intro _ _ _ _ _ _ hlook ih hk
    obtain ⟨_, hlook₁, _, _, _, hpr, _⟩ := hlk hlook; obtain ⟨_, _, rfl, _⟩ := hpr _ _ rfl
    exact Or.inl (.projPairFst (ih hk) hlook₁)
  · intro _ _ _ _ _ _ hlook hfst ih hk
    obtain ⟨_, hlook₁, _, _, _, hpr, _⟩ := hlk hlook; obtain ⟨_, _, rfl, hsz⟩ := hpr _ _ rfl
    exact Or.inl (.projPairSnd (ih hk) hlook₁ (hsz.trans hfst))
  · intro _ _ _ _ _ _ hlook ih hk
    obtain ⟨_, hlook₁, _, _, _, _, hl, _⟩ := hlk hlook; obtain ⟨_, rfl⟩ := hl _ _ rfl
    exact Or.inl (.projSumLeft (ih hk) hlook₁)
  · intro _ _ _ _ _ _ hlook ih hk
    obtain ⟨_, hlook₁, _, _, _, _, _, hr, _⟩ := hlk hlook; obtain ⟨_, rfl⟩ := hr _ _ rfl
    exact Or.inl (.projSumRight (ih hk) hlook₁)
  · intro _ _ _ _ _ _ _ hlook ih hk
    obtain ⟨_, hlook₁, _, _, _, _, _, _, hbm, _⟩ := hlk hlook; obtain ⟨_, rfl⟩ := hbm _ _ rfl
    exact Or.inl (.derefMutBorrow (Or.inl rfl) (ih hk) hlook₁)
  · intro _ _ _ _ _ _ _ hlook_bor hlook_loan ih hk
    obtain ⟨_, hlook_bor₁, _, _, _, _, _, _, _, _, hbor⟩ := hlk hlook_bor
    obtain ⟨_, hlook_loan₁, _, _, _, _, _, _, _, hls, _⟩ := hlk hlook_loan
    obtain ⟨_, rfl⟩ := hls _ _ rfl
    rcases hbor _ _ rfl with rfl | ⟨rfl, rfl⟩
    · exact Or.inl (.derefSharedBorrow (ih hk) hlook_bor₁ hlook_loan₁)
    · exact Or.inr ⟨huniq₁_ℓ₁ hlook_loan₁, .derefSharedBorrow (ih hk) hlook_bor₁ hlook₁_loan⟩
  · intro _ _ _ _ ih hk
    rcases ih hk with h₁ | ⟨rfl, h₁⟩
    · exact .sub h₁
    · exact .sharedLoan (.sub h₁) hlook₁_loan
  · intro _ _ _ _ _ hlook ih hk
    obtain ⟨_, hlook₁, _, _, _, _, _, _, _, hls, _⟩ := hlk hlook; obtain ⟨_, rfl⟩ := hls _ _ rfl
    exact .sharedLoan (ih hk) hlook₁

/-- `hasNoBorrows` is preserved when a `.loanShr ℓ_b w_r` sub-value is replaced by
`.loanShr ℓ_b w'_r` where `w'_r` is `w_r` with (at most) one extra `.loanShr` wrapper inserted. -/
theorem hasNoBorrows_of_loanShr_update_priv {u u' w_r w'_r : Val} {vh : ValHole} {ℓ_b ℓ : Loan}
    (hlook : u.lookup vh = some (.loanShr ℓ_b w_r))
    (hupd : u.update vh (.loanShr ℓ_b w'_r) = some u')
    (hw : w'_r = w_r ∨ ∃ vh' u_sub, w_r.lookup vh' = some u_sub ∧ w_r.update vh' (.loanShr ℓ u_sub) = some w'_r)
    (hplain : u.hasNoBorrows = Bool.true) :
    u'.hasNoBorrows = Bool.true := by
  have hw_eq : w'_r.hasNoBorrows = w_r.hasNoBorrows := by
    rcases hw with rfl | ⟨vh', u_sub, hlk, hup⟩
    · rfl
    · exact val_congr_of_lookup_update_priv (f := Val.hasNoBorrows)
        (by intro a a' h; simp [Val.hasNoBorrows, h]) hlk hup (by simp [Val.hasNoBorrows])
  rw [val_congr_of_lookup_update_priv (f := Val.hasNoBorrows)
    (by intro a a' h; simp [Val.hasNoBorrows, h]) hlook hupd (by simp [Val.hasNoBorrows, hw_eq])]
  exact hplain

theorem sharedBorrow_absDeconstructPair
    {Ω_l Ω'_r : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hres_r : ResolvePlace (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) .imm p h_r)
    (hlook_r : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) v_r v'_r ℓ_r)
    (hupd_r : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hrel_step : StateRel Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) :=
    StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  refine sharedBorrow_updateAbsVals_slot_rel hΩ_l hA hrel_step
    (immStepRel_absDeconstructPair hA hvals) And.left hres_r hlook_r himm_r hloan_r hupd_r ?_ ?_
  · intro _ _ _ _ ℓ Ω_a x _ hupd_a _ hA_a _
    exact StateRel.absDeconstructPair hA_a hvals hplain₀ hplain₁
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  · intro idx_r v₀_r vh₀ ℓ_b w_r hget_r hsub_r
    by_cases hlt : idx_r < pre.length
    · have hget_pre : pre[idx_r]? = some v₀_r := by
        rw [List.append_assoc, List.getElem?_append_left hlt] at hget_r; exact hget_r
      have hget_l : A.vals[idx_r]? = some v₀_r := by
        rw [hvals, List.append_assoc, List.getElem?_append_left hlt, hget_pre]
      refine ⟨idx_r, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
      intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ _
      rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
      have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).findAbs? A.absId =
          some { A with vals := A.vals.set idx_r v₀'_l } :=
        State.findAbs?_updateAbsVals_self hA _
      have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).UniqueAbsAt A.absId := by
        rw [← State.set_updateAbsVals]
        exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
      have hvals' : A.vals.set idx_r v₀'_l = (pre.set idx_r v₀'_l) ++ [.pair v₀ v₁] ++ suf := by
        rw [hvals, List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
      have hrhs' : (pre ++ [v₀, v₁] ++ suf).set idx_r v₀'_l = (pre.set idx_r v₀'_l) ++ [v₀, v₁] ++ suf := by
        rw [List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
      rw [hrhs']
      simpa only [State.updateAbsVals_updateAbsVals] using
        StateRel.absDeconstructPair (A := { A with vals := A.vals.set idx_r v₀'_l })
          hA' hvals' hplain₀ hplain₁ huniq'
    · by_cases heq0 : idx_r = pre.length
      · subst heq0
        have hmid : (pre ++ [v₀, v₁] ++ suf)[pre.length]? = some v₀ := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [hmid] at hget_r; injection hget_r with hEq_v; subst hEq_v
        have hget_l : A.vals[pre.length]? = some (.pair v₀ v₁) := by
          rw [hvals, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        refine ⟨pre.length, .pair v₀ v₁, Hole.ValHole.prepend .fst vh₀, hget_l,
          by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub_r, ?_⟩
        intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ ⟨hw, _⟩
        rw [Val.update_prepend] at hv₀'_l
        dsimp only at hv₀'_l
        rw [hv₀'_r] at hv₀'_l
        simp only [Option.map_some, Option.some.injEq] at hv₀'_l
        subst hv₀'_l
        have hplain₀' : v₀'_r.hasNoBorrows = Bool.true :=
          hasNoBorrows_of_loanShr_update_priv hsub_r hv₀'_r hw hplain₀
        have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.pair v₀'_r v₁))).findAbs? A.absId =
            some { A with vals := A.vals.set pre.length (.pair v₀'_r v₁) } :=
          State.findAbs?_updateAbsVals_self hA _
        have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.pair v₀'_r v₁))).UniqueAbsAt A.absId := by
          rw [← State.set_updateAbsVals]
          exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
        have hvals' : A.vals.set pre.length (.pair v₀'_r v₁) = pre ++ [.pair v₀'_r v₁] ++ suf := by
          rw [hvals, List.append_assoc, List.set_append_right _ _ (Nat.le_refl _)]; simp
        have hrhs' : (pre ++ [v₀, v₁] ++ suf).set pre.length v₀'_r = pre ++ [v₀'_r, v₁] ++ suf := by
          rw [List.append_assoc, List.set_append_right _ _ (Nat.le_refl _)]; simp
        rw [hrhs']
        simpa only [State.updateAbsVals_updateAbsVals] using
          StateRel.absDeconstructPair (A := { A with vals := A.vals.set pre.length (.pair v₀'_r v₁) })
            hA' hvals' hplain₀' hplain₁ huniq'
      · by_cases heq1 : idx_r = pre.length + 1
        · subst heq1
          have hmid : (pre ++ [v₀, v₁] ++ suf)[pre.length + 1]? = some v₁ := by
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_succ _)]; simp
          rw [hmid] at hget_r; injection hget_r with hEq_v; subst hEq_v
          have hget_l : A.vals[pre.length]? = some (.pair v₀ v₁) := by
            rw [hvals, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          refine ⟨pre.length, .pair v₀ v₁, Hole.ValHole.prepend .snd vh₀, hget_l,
            by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub_r, ?_⟩
          intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ ⟨hw, _⟩
          rw [Val.update_prepend] at hv₀'_l
          dsimp only at hv₀'_l
          rw [hv₀'_r] at hv₀'_l
          simp only [Option.map_some, Option.some.injEq] at hv₀'_l
          subst hv₀'_l
          have hplain₁' : v₀'_r.hasNoBorrows = Bool.true :=
            hasNoBorrows_of_loanShr_update_priv hsub_r hv₀'_r hw hplain₁
          have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.pair v₀ v₀'_r))).findAbs? A.absId =
              some { A with vals := A.vals.set pre.length (.pair v₀ v₀'_r) } :=
            State.findAbs?_updateAbsVals_self hA _
          have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.pair v₀ v₀'_r))).UniqueAbsAt A.absId := by
            rw [← State.set_updateAbsVals]
            exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
          have hvals' : A.vals.set pre.length (.pair v₀ v₀'_r) = pre ++ [.pair v₀ v₀'_r] ++ suf := by
            rw [hvals, List.append_assoc, List.set_append_right _ _ (Nat.le_refl _)]; simp
          have hrhs' : (pre ++ [v₀, v₁] ++ suf).set (pre.length + 1) v₀'_r = pre ++ [v₀, v₀'_r] ++ suf := by
            rw [List.append_assoc, List.set_append_right _ _ (Nat.le_succ _)]; simp
          rw [hrhs']
          simpa only [State.updateAbsVals_updateAbsVals] using
            StateRel.absDeconstructPair (A := { A with vals := A.vals.set pre.length (.pair v₀ v₀'_r) })
              hA' hvals' hplain₀ hplain₁' huniq'
        · obtain ⟨j, rfl⟩ : ∃ j, idx_r = j + 1 := ⟨idx_r - 1, by omega⟩
          have hge_r : (pre ++ [v₀, v₁]).length ≤ j + 1 := by simp; omega
          have hget_suf : suf[(j + 1) - (pre ++ [v₀, v₁]).length]? = some v₀_r := by
            rwa [List.getElem?_append_right hge_r] at hget_r
          have hge_l : (pre ++ [Val.pair v₀ v₁]).length ≤ j := by simp; omega
          have hsub_eq : j - (pre ++ [Val.pair v₀ v₁]).length = (j + 1) - (pre ++ [v₀, v₁]).length := by
            simp
          have hget_l : A.vals[j]? = some v₀_r := by
            rw [hvals, List.getElem?_append_right hge_l, hsub_eq, hget_suf]
          refine ⟨j, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
          intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ _
          rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
          have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set j v₀'_l)).findAbs? A.absId =
              some { A with vals := A.vals.set j v₀'_l } :=
            State.findAbs?_updateAbsVals_self hA _
          have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set j v₀'_l)).UniqueAbsAt A.absId := by
            rw [← State.set_updateAbsVals]
            exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
          have hvals' : A.vals.set j v₀'_l =
              pre ++ [Val.pair v₀ v₁] ++ (suf.set ((j + 1) - (pre ++ [v₀, v₁]).length) v₀'_l) := by
            rw [hvals, List.set_append_right _ _ hge_l, hsub_eq]
          have hrhs' : (pre ++ [v₀, v₁] ++ suf).set (j + 1) v₀'_l =
              pre ++ [v₀, v₁] ++ (suf.set ((j + 1) - (pre ++ [v₀, v₁]).length) v₀'_l) :=
            List.set_append_right _ _ hge_r
          rw [hrhs']
          simpa only [State.updateAbsVals_updateAbsVals] using
            StateRel.absDeconstructPair (A := { A with vals := A.vals.set j v₀'_l })
              hA' hvals' hplain₀ hplain₁ huniq'

theorem sharedBorrow_absDeconstructSum
    {Ω_l Ω'_r : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hA : Ω_l.findAbs? A.absId = some A)
    (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hres_r : ResolvePlace (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) .imm p h_r)
    (hlook_r : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) v_r v'_r ℓ_r)
    (hupd_r : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hrel_step : StateRel Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) :=
    StateRel.absDeconstructSum hA hw hvals hplain huniq
  refine sharedBorrow_updateAbsVals_slot_rel hΩ_l hA hrel_step
    (immStepRel_absDeconstructSum hA hw hvals) And.left hres_r hlook_r himm_r hloan_r hupd_r ?_ ?_
  · intro _ _ _ _ ℓ Ω_a x _ hupd_a _ hA_a _
    exact StateRel.absDeconstructSum hA_a hw hvals hplain
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
  · intro idx_r v₀_r vh₀ ℓ_b w_r hget_r hsub_r
    by_cases hlt : idx_r < pre.length
    · have hget_pre : pre[idx_r]? = some v₀_r := by
        rw [List.append_assoc, List.getElem?_append_left hlt] at hget_r; exact hget_r
      have hget_l : A.vals[idx_r]? = some v₀_r := by
        rw [hvals, List.append_assoc, List.getElem?_append_left hlt, hget_pre]
      refine ⟨idx_r, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
      intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ _
      rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
      have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).findAbs? A.absId =
          some { A with vals := A.vals.set idx_r v₀'_l } :=
        State.findAbs?_updateAbsVals_self hA _
      have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).UniqueAbsAt A.absId := by
        rw [← State.set_updateAbsVals]
        exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
      have hvals' : A.vals.set idx_r v₀'_l = (pre.set idx_r v₀'_l) ++ [w] ++ suf := by
        rw [hvals, List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
      have hrhs' : (pre ++ [v] ++ suf).set idx_r v₀'_l = (pre.set idx_r v₀'_l) ++ [v] ++ suf := by
        rw [List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
      rw [hrhs']
      simpa only [State.updateAbsVals_updateAbsVals] using
        StateRel.absDeconstructSum (A := { A with vals := A.vals.set idx_r v₀'_l })
          hA' hw hvals' hplain huniq'
    · by_cases heq0 : idx_r = pre.length
      · subst heq0
        have hmid : (pre ++ [v] ++ suf)[pre.length]? = some v := by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [hmid] at hget_r; injection hget_r with hEq_v; subst hEq_v
        have hget_l : A.vals[pre.length]? = some w := by
          rw [hvals, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
        have hrhs' : ∀ v' : Val, (pre ++ [v] ++ suf).set pre.length v' = pre ++ [v'] ++ suf := by
          intro v'; rw [List.append_assoc, List.set_append_right _ _ (Nat.le_refl _)]; simp
        rcases hw with rfl | rfl
        · refine ⟨pre.length, .left v τ, Hole.ValHole.prepend .left vh₀, hget_l,
            by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub_r, ?_⟩
          intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ ⟨hw, _⟩
          rw [Val.update_prepend] at hv₀'_l
          dsimp only at hv₀'_l
          rw [hv₀'_r] at hv₀'_l
          simp only [Option.map_some, Option.some.injEq] at hv₀'_l
          subst hv₀'_l
          have hplain' : v₀'_r.hasNoBorrows = Bool.true :=
            hasNoBorrows_of_loanShr_update_priv hsub_r hv₀'_r hw hplain
          have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.left v₀'_r τ))).findAbs? A.absId =
              some { A with vals := A.vals.set pre.length (.left v₀'_r τ) } :=
            State.findAbs?_updateAbsVals_self hA _
          have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.left v₀'_r τ))).UniqueAbsAt A.absId := by
            rw [← State.set_updateAbsVals]
            exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
          have hvals' : A.vals.set pre.length (.left v₀'_r τ) = pre ++ [.left v₀'_r τ] ++ suf := by
            rw [hvals, List.append_assoc, List.set_append_right _ _ (Nat.le_refl _)]; simp
          rw [hrhs']
          simpa only [State.updateAbsVals_updateAbsVals] using
            StateRel.absDeconstructSum (A := { A with vals := A.vals.set pre.length (.left v₀'_r τ) })
              hA' (Or.inl rfl) hvals' hplain' huniq'
        · refine ⟨pre.length, .right v τ, Hole.ValHole.prepend .right vh₀, hget_l,
            by rw [Val.lookup_prepend]; simpa [Val.lookup] using hsub_r, ?_⟩
          intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ ⟨hw, _⟩
          rw [Val.update_prepend] at hv₀'_l
          dsimp only at hv₀'_l
          rw [hv₀'_r] at hv₀'_l
          simp only [Option.map_some, Option.some.injEq] at hv₀'_l
          subst hv₀'_l
          have hplain' : v₀'_r.hasNoBorrows = Bool.true :=
            hasNoBorrows_of_loanShr_update_priv hsub_r hv₀'_r hw hplain
          have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.right v₀'_r τ))).findAbs? A.absId =
              some { A with vals := A.vals.set pre.length (.right v₀'_r τ) } :=
            State.findAbs?_updateAbsVals_self hA _
          have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set pre.length (.right v₀'_r τ))).UniqueAbsAt A.absId := by
            rw [← State.set_updateAbsVals]
            exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
          have hvals' : A.vals.set pre.length (.right v₀'_r τ) = pre ++ [.right v₀'_r τ] ++ suf := by
            rw [hvals, List.append_assoc, List.set_append_right _ _ (Nat.le_refl _)]; simp
          rw [hrhs']
          simpa only [State.updateAbsVals_updateAbsVals] using
            StateRel.absDeconstructSum (A := { A with vals := A.vals.set pre.length (.right v₀'_r τ) })
              hA' (Or.inr rfl) hvals' hplain' huniq'
      · obtain ⟨j, rfl⟩ : ∃ j, idx_r = j + 1 := ⟨idx_r - 1, by omega⟩
        have hge_r : (pre ++ [v]).length ≤ j + 1 := by simp; omega
        have hget_suf : suf[(j + 1) - (pre ++ [v]).length]? = some v₀_r := by
          rwa [List.getElem?_append_right hge_r] at hget_r
        have hge_l : (pre ++ [w]).length ≤ j + 1 := by simp; omega
        have hsub_eq : (j + 1) - (pre ++ [w]).length = (j + 1) - (pre ++ [v]).length := by simp
        have hget_l : A.vals[j + 1]? = some v₀_r := by
          rw [hvals, List.getElem?_append_right hge_l, hsub_eq, hget_suf]
        refine ⟨j + 1, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
        intro v₀'_l v₀'_r w'_r ℓ x hv₀'_l hv₀'_r _ hupd_a _ _
        rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
        have hA' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (j + 1) v₀'_l)).findAbs? A.absId =
            some { A with vals := A.vals.set (j + 1) v₀'_l } :=
          State.findAbs?_updateAbsVals_self hA _
        have huniq' : ((Ω_l.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (j + 1) v₀'_l)).UniqueAbsAt A.absId := by
          rw [← State.set_updateAbsVals]
          exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
        have hvals' : A.vals.set (j + 1) v₀'_l =
            pre ++ [w] ++ (suf.set ((j + 1) - (pre ++ [v]).length) v₀'_l) := by
          rw [hvals, List.set_append_right _ _ hge_l, hsub_eq]
        have hrhs' : (pre ++ [v] ++ suf).set (j + 1) v₀'_l =
            pre ++ [v] ++ (suf.set ((j + 1) - (pre ++ [v]).length) v₀'_l) :=
          List.set_append_right _ _ hge_r
        rw [hrhs']
        simpa only [State.updateAbsVals_updateAbsVals] using
          StateRel.absDeconstructSum (A := { A with vals := A.vals.set (j + 1) v₀'_l })
            hA' hw hvals' hplain huniq'

/-- Hole pull-back across `absEndSharedLoan` (`Ω_r = Ω_l[h₀ ← v]` where `Ω_l(h₀) = loanˢ ℓ v`):
an `imm` resolution in `Ω_r` is, in `Ω_l`, either at the same hole (when `h₀` is not a prefix),
or one `.loanShr` step deeper (when `h_r` lies under `h₀`), or — only when `h_r = h₀` was reached
by a projection rule — at `h₀` itself (where `Ω_l` holds the outer `loanˢ ℓ`). -/
theorem ResolvePlace.unwrap_absEndSharedLoan_priv
    {Ω_l Ω_r : State} {p : Place} {h₀ h_r : Hole} {v : Val} {ℓ : Loan}
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ v))
    (hupd : Ω_l.update h₀ v = some Ω_r)
    (hres : ResolvePlace Ω_r .imm p h_r) :
    (¬ h₀.IsPrefixOf h_r ∧ ResolvePlace Ω_l .imm p h_r) ∨
    (∃ vh, h_r = h₀.append vh ∧ ResolvePlace Ω_l .imm p ((h₀.step .loanShr).append vh)) ∨
    (h_r = h₀ ∧ ResolvePlace Ω_l .imm p h₀) := by
  have hlook₀_r : Ω_r.lookup h₀ = some v := State.lookup_of_update hupd
  have hlook_sub : ∀ vh, Ω_r.lookup (h₀.append vh) = Ω_l.lookup ((h₀.step .loanShr).append vh) :=
    fun vh => State.lookup_append_congr (by simp [State.lookup, hlook₀_r, hlook₀]) vh
  have hclass : ∀ {R : Hole → Prop} {h' : Hole} (δ : ValStep),
      ¬ h₀.IsPrefixOf h' → R (h'.step δ) →
      (¬ h₀.IsPrefixOf (h'.step δ) ∧ R (h'.step δ)) ∨ (h'.step δ = h₀ ∧ R h₀) := by
    intro R h' δ hnp hR
    by_cases heq : h'.step δ = h₀
    · exact Or.inr ⟨heq, heq ▸ hR⟩
    · refine Or.inl ⟨fun hp => ?_, hR⟩
      obtain ⟨vh, hvh⟩ := Hole.isPrefixOf_iff_append.mp hp
      cases vh with
      | here => exact heq hvh
      | step vh' _ => cases hvh; exact hnp (Hole.isPrefixOf_iff_append.mpr ⟨vh', rfl⟩)
  refine @ResolvePlace.rec Ω_r
    (fun k p h_r _ => k = .imm →
      (¬ h₀.IsPrefixOf h_r ∧ ResolvePlace Ω_l .imm p h_r) ∨
      (∃ vh, h_r = h₀.append vh ∧ ResolvePlace Ω_l .imm p ((h₀.step .loanShr).append vh)) ∨
      (h_r = h₀ ∧ ResolvePlace Ω_l .imm p h₀))
    (fun k p h_r _ => k = .imm →
      (¬ h₀.IsPrefixOf h_r ∧ ResolvePlaceIn Ω_l .imm p h_r) ∨
      (∃ vh, h_r = h₀.append vh ∧ ResolvePlaceIn Ω_l .imm p ((h₀.step .loanShr).append vh)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h_r hres rfl
  · intro _ x _ hdom_r _
    have hdom_l : Ω_l.inDom x := by
      simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom_r ⊢
      rwa [← State.update_eq_none_iff hlook₀ hupd (.var x)]
    by_cases hp : h₀.IsPrefixOf (.id (.var x))
    · obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      cases vh <;> cases heq
      exact Or.inr (Or.inr ⟨rfl, .base hdom_l⟩)
    · exact Or.inl ⟨hp, .base hdom_l⟩
  · intro _ _ h' v₀ v₁ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', v₁', hlook_l, _⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).1 v₀ v₁ hlook
      exact (hclass .fst hnp (ResolvePlace.projPairFst hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inr)
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inl ⟨vh.step .fst, rfl, .projPairFst hp_l hlook⟩)
  · intro _ _ h' v₀ v₁ _ hlook hfst ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', v₁', hlook_l, hsz⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).1 v₀ v₁ hlook
      exact (hclass .snd hnp (ResolvePlace.projPairSnd hp_l hlook_l (hsz.trans hfst))).elim Or.inl (Or.inr ∘ Or.inr)
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inl ⟨vh.step .snd, rfl, .projPairSnd hp_l hlook hfst⟩)
  · intro _ _ h' v₀ τ₁ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', hlook_l⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).2.1 v₀ τ₁ hlook
      exact (hclass .left hnp (ResolvePlace.projSumLeft hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inr)
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inl ⟨vh.step .left, rfl, .projSumLeft hp_l hlook⟩)
  · intro _ _ h' v₁ τ₀ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₁', hlook_l⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).2.2.1 v₁ τ₀ hlook
      exact (hclass .right hnp (ResolvePlace.projSumRight hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inr)
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inl ⟨vh.step .right, rfl, .projSumRight hp_l hlook⟩)
  · intro _ _ h' ℓ' v₀ _ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨ℓ'', v₀', hlook_l⟩ := (State.lookup_update_of_not_isPrefixOf hlook₀ hupd rfl hnp).2.2.2 ℓ' v₀ hlook
      exact (hclass .borrowMut hnp (ResolvePlace.derefMutBorrow (Or.inl rfl) hp_l hlook_l)).elim Or.inl (Or.inr ∘ Or.inr)
    · rw [hlook_sub vh] at hlook; exact Or.inr (Or.inl ⟨vh.step .borrowMut, rfl, .derefMutBorrow (Or.inl rfl) hp_l hlook⟩)
  · intro p' h_bor h_loan ℓ' τ' w _ hlook_bor hlook_loan ih hk
    have ⟨h_bor_l, hp_bor_l, hlook_bor_l⟩ : ∃ h_bor_l, ResolvePlaceIn Ω_l .imm p' h_bor_l ∧ Ω_l.lookup h_bor_l = some (.borrowShr ℓ' τ') := by
      rcases ih hk with ⟨hnp, hp_l⟩ | ⟨vh, rfl, hp_l⟩
      · have hdisj : h₀.Disjoint h_bor := ⟨hnp, fun hp₂ => by
          obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
          rw [State.lookup_append hlook_bor vh] at hlook₀_r
          obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook₀_r
          exact hnp (Hole.isPrefixOf_refl _)⟩
        exact ⟨h_bor, hp_l, by rw [← State.lookup_of_update_disjoint hdisj hupd, hlook_bor]⟩
      · rw [hlook_sub vh] at hlook_bor; exact ⟨(h₀.step .loanShr).append vh, hp_l, hlook_bor⟩
    by_cases hp : h₀.IsPrefixOf h_loan
    · obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [hlook_sub vh₀] at hlook_loan
      exact Or.inr (Or.inl ⟨vh₀, rfl, .derefSharedBorrow hp_bor_l hlook_bor_l hlook_loan⟩)
    · obtain ⟨w', hlook_loan_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook₀ hupd hp hlook_loan
      exact Or.inl ⟨hp, .derefSharedBorrow hp_bor_l hlook_bor_l hlook_loan_l⟩
  · intro _ _ _ _ ih hk
    rcases ih hk with ⟨hnp, h_l⟩ | ⟨vh, rfl, h_l⟩ | ⟨rfl, h_l⟩
    · exact Or.inl ⟨hnp, .sub h_l⟩
    · exact Or.inr ⟨vh, rfl, .sub h_l⟩
    · exact Or.inr ⟨.here, rfl, .sharedLoan (.sub h_l) hlook₀⟩
  · intro _ h' ℓ' v₀ _ hlook ih hk
    rcases ih hk with ⟨hnp, hp_l⟩ | ⟨vh, rfl, hp_l⟩
    · obtain ⟨v₀', hlook_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook₀ hupd hnp hlook
      rcases hclass .loanShr hnp (ResolvePlaceIn.sharedLoan hp_l hlook_l) with h | ⟨heq, hIn⟩
      · exact Or.inl h
      · exact Or.inr ⟨.here, heq, .sharedLoan hIn hlook₀⟩
    · rw [hlook_sub vh] at hlook; exact Or.inr ⟨vh.step .loanShr, rfl, .sharedLoan hp_l hlook⟩

/-- Closing step shared by all `absEndSharedLoan` sub-cases: once the two post-states are again
related by ending the (possibly rewrapped) dead loan `ℓ` at `h₀`, adding `x ↦ borrowˢ ℓ'` with
`ℓ' ≠ ℓ` preserves the relation. -/
theorem absEndSharedLoan_post_rel_priv
    {Ω_a Ω_b : State} {h₀ : Hole} {ℓ ℓ' : Loan} {τ_bor : Ty} {v' : Val} {x : Var}
    (hinAbs : h₀.insideAbs = Bool.true)
    (hlook_a : Ω_a.lookup h₀ = some (.loanShr ℓ v'))
    (hnoBor_a : ¬ Ω_a.containsBorrowShrRes ℓ)
    (hupd_ab : Ω_a.update h₀ v' = some Ω_b)
    (hfl_b : Ω_b.FreshLoan ℓ)
    (huniq_a : h₀.UniqueAbsIn Ω_a)
    (hne : ℓ' ≠ ℓ)
    (hx_a : Ω_a (.var x) = none) :
    StateRel (Ω_a.set (.var x) (.borrowShr ℓ' τ_bor)) (Ω_b.set (.var x) (.borrowShr ℓ' τ_bor)) := by
  have hne_root := State.root_ne_id_of_lookup_of_eq_none hlook_a hx_a
  exact StateRel.absEndSharedLoan hinAbs
    (by rw [State.lookup_set_ne_root _ _ hne_root, hlook_a])
    (State.not_containsBorrowShrRes_set_of_false hnoBor_a (.var x)
      (by simp [Val.containsBorrowShrRes, Ne.symm hne]))
    (by rw [State.update_set_ne_root _ _ _ hne_root, hupd_ab]; rfl)
    (State.FreshLoan.set_of_false hfl_b (.var x) (by simp [Val.containsLoan, Ne.symm hne]))
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_a)

/-- **Open corner** (full analysis in `AI/stacked_loanshr_corner.md`; summary in
`AI/shared_borrow_preserves_plan.md` §3).
`Ω_l` holds a dead outer loan `loanˢ ℓ` directly wrapping a live `loanˢ ℓ_r w₀` at `h₀` (a stack, as
created by `splitSharedLoan` / the reborrow rules), and `p` resolves to `h₀` by a *projection* rule in
both states. The right-hand `&p` reuses `ℓ_r`, the left-hand `&p` is forced by `SharedLoanStep` to reuse
the outer `ℓ`. The required post-relation `Ω_l[x ↦ borrowˢ ℓ] ≤ Ω_r[x ↦ borrowˢ ℓ_r]` is **not derivable**
whenever `ℓ_r` has another borrower: every `StateRel` rule keeps the loans borrowed by two distinct
environment variables distinct (renamings always target fresh loans, no rule merges loans). It is
derivable when `ℓ_r` has no other borrower (`absEndSharedLoan` on `ℓ_r`, then `substLoan ℓ_r ℓ`). -/
theorem sharedBorrow_absEndSharedLoan_stacked_priv
    {Ω_l Ω_r : State} {p : Place} {h₀ : Hole} {ℓ ℓ_r : Loan} {τ_l τ_r : Ty} {w₀ : Val}
    (hΩ_l : Ω_l.WF)
    (_hinAbs : h₀.insideAbs = Bool.true)
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ (.loanShr ℓ_r w₀)))
    (_hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (_hupd : Ω_l.update h₀ (.loanShr ℓ_r w₀) = some Ω_r)
    (_hfreshLoan : Ω_r.FreshLoan ℓ)
    (_huniq : h₀.UniqueAbsIn Ω_l)
    (_hres_l : ResolvePlace Ω_l .imm p h₀) :
    ValStateRel (.borrowShr ℓ τ_l) Ω_l (.borrowShr ℓ_r τ_r) Ω_r := by
  exact False.elim (hΩ_l.noStackedLoanShr.not_lookup_stacked hlook₀)

theorem sharedBorrow_absEndSharedLoan_not_prefix_priv
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h₀ h_r : Hole} {v v_r v'_r : Val} {ℓ ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hΩ_r : Ω_r.WF)
    (hinAbs : h₀.insideAbs = Bool.true)
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h₀ v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hnp₀ : ¬ h₀.IsPrefixOf h_r)
    (hres_l : ResolvePlace Ω_l .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  by_cases hp : h_r.IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact False.elim (hnp₀ (Hole.isPrefixOf_refl _))
    · obtain ⟨v_l, hlook_l⟩ : ∃ v_l, Ω_l.lookup h_r = some v_l := by
        cases h : Ω_l.lookup h_r with
        | none => rw [State.lookup_append_none h] at hlook₀; cases hlook₀
        | some v_l => exact ⟨v_l, rfl⟩
      obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
      have hlook_r' : Ω_r.lookup h_r = some v_r' := State.lookup_of_update hΩ_upd
      rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
      have hvl_sub : v_l.lookup (Hole.ValHole.prepend δ₀ vh') = some (.loanShr ℓ v) := by
        rw [← State.lookup_append hlook_l, hlook₀]
      have himm_l : v_l.canTakeImmBor = Bool.true := by
        rw [← val_congr_of_lookup_update_priv (f := Val.canTakeImmBor)
          (by intro a a' h; simp [Val.canTakeImmBor, h]) hvl_sub hv_upd (by simp [Val.canTakeImmBor])]
        exact himm_r
      have hty_eq : v_r'.ty = v_l.ty :=
        val_congr_of_lookup_update_priv (f := Val.ty)
          (by intro a a' h; simp [Val.ty, h]) hvl_sub hv_upd rfl
      have hinAbs_r : h_r.insideAbs = Bool.true := by rwa [Hole.insideAbs_append_eq] at hinAbs
      have houter := Val.outerLoanShr?_of_update_prepend hv_upd
      rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · cases v_l with
        | loanShr ℓ_l w_l =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at houter; subst houter
          rw [State.update_self_of_lookup_uniqueAbsIn (hΩ_r.allUniqueAbs.uniqueAbsIn h_r) hlook_r'] at hupd_r
          injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn (hΩ_l.allUniqueAbs.uniqueAbsIn h_r) hlook_l
          have hne_r : ℓ_r ≠ ℓ := fun e => by
            subst e; have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_r'
            simp [Val.containsLoan] at hc
          exact ⟨h_r, .loanShr ℓ_r w_l, .loanShr ℓ_r w_l, ℓ_r, Ω_l, hres_l, hlook_l, himm_l,
            Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => by
              rw [hty_eq]
              exact absEndSharedLoan_post_rel_priv hinAbs hlook₀ hnoBor hupd hfreshLoan huniq hne_r hx_l⟩
        | _ => simp [Val.outerLoanShr?] at houter
      · have hnot_l : ∀ ℓ' w, v_l ≠ .loanShr ℓ' w := by
          rintro ℓ' w rfl; cases v_r' with
          | loanShr ℓ'' w'' => exact hnot_r ℓ'' w'' rfl
          | _ => simp [Val.outerLoanShr?] at houter
        obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
          finish_sharedLoan_fresh (mkBor := fun ℓ => .borrowShr ℓ v_l.ty)
            (fun ℓ ℓ' => by simp [Val.substLoan]) (fun ℓ ℓ' hne => by simp [Val.containsLoan, hne])
            (fun _ _ => rfl) (fun _ _ => rfl) hlook_l hnot_l hlook_r' hfresh_r hupd_r (ℓ + 1)
            (fun ℓ' _ _ hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hx_l _ => by
              have hne_ℓ : ℓ ≠ ℓ' := Nat.ne_of_lt hle
              obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
                State.wrapLoanShr_prefix_lookup_update ℓ' hlook_l hupd_ℓ_l hupd
              rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
              rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
              rw [hlook₀] at hlook_w
              have hx'_l : Ω'_l (.var x) = none := (State.update_eq_none_iff hlook_l hupd_ℓ_l (.var x)).mpr hx_l
              have huniq_w : ((h_r.step .loanShr).append (Hole.ValHole.prepend δ₀ vh')).UniqueAbsIn Ω'_l :=
                (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
              have hinAbs_w : ((h_r.step .loanShr).append (Hole.ValHole.prepend δ₀ vh')).insideAbs = Bool.true := by
                rw [Hole.insideAbs_append_eq]; exact hinAbs_r
              exact absEndSharedLoan_post_rel_priv hinAbs_w hlook_w
                (State.not_containsBorrowShrRes_of_update_loanShr hnoBor hlook_l hupd_ℓ_l)
                hupd_w_step
                (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_r' hne_ℓ hupd_ℓ_r)
                huniq_w hne_ℓ.symm hx'_l)
        exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l, by rwa [hty_eq]⟩
  · have hdisj : h₀.Disjoint h_r := ⟨hnp₀, hp⟩
    have hlook_eq : Ω_r.lookup h_r = Ω_l.lookup h_r := State.lookup_of_update_disjoint hdisj hupd
    have hlook_l : Ω_l.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
    refine finish_sharedBorrow_same_hole hΩ_l hΩ_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r (ℓ + 1) ?_
    intro ℓ' w Ω_a Ω_b x hupd_a hupd_b _ hlook_b _ hx_a _ hcases
    have hlook_a_h₀ : Ω_a.lookup h₀ = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook₀]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_b : Ω_b.FreshLoan ℓ := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hle, _, _⟩
      · exact hfreshLoan
      · exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_r (Nat.ne_of_lt hle) hupd_b
    have hne_ℓ' : ℓ' ≠ ℓ := fun e => by
      subst e; have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_b hlook_b
      simp [Val.containsLoan] at hc
    have hnoBor_a : ¬ Ω_a.containsBorrowShrRes ℓ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _, _, _⟩
      · exact hnoBor
      · exact State.not_containsBorrowShrRes_of_update_loanShr hnoBor hlook_l hupd_a
    exact absEndSharedLoan_post_rel_priv hinAbs hlook_a_h₀ hnoBor_a h₁ hfl_b (huniq.of_update hupd_a) hne_ℓ' hx_a

theorem sharedBorrow_absEndSharedLoan
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h₀ h_r : Hole} {v v_r v'_r : Val} {ℓ ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hΩ_r : Ω_r.WF)
    (hinAbs : h₀.insideAbs = Bool.true)
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_l.update h₀ v = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ)
    (huniq : h₀.UniqueAbsIn Ω_l)
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hlook₀_r : Ω_r.lookup h₀ = some v := State.lookup_of_update hupd
  have hlook_step_l : Ω_l.lookup (h₀.step .loanShr) = some v := by simp [State.lookup, hlook₀]
  rcases ResolvePlace.unwrap_absEndSharedLoan_priv hlook₀ hupd hres_r with
    ⟨hnp₀, hres_l⟩ | ⟨vh, rfl, hres_l⟩ | ⟨rfl, hres_l⟩
  · exact sharedBorrow_absEndSharedLoan_not_prefix_priv hΩ_l hΩ_r hinAbs hlook₀ hnoBor hupd hfreshLoan huniq
      hnp₀ hres_l hlook_r himm_r hloan_r hupd_r
  · -- `h_r` lies under the ended loan: the left hole is one `.loanShr` step deeper.
    have hlook_l : Ω_l.lookup ((h₀.step .loanShr).append vh) = some v_r :=
      (State.lookup_append_congr (hlook_step_l.trans hlook₀_r.symm) vh).trans hlook_r
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn (hΩ_r.allUniqueAbs.uniqueAbsIn _) hlook_r] at hupd_r
      injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn (hΩ_l.allUniqueAbs.uniqueAbsIn _) hlook_l
      have hne_r : ℓ_r ≠ ℓ := fun e => by
        subst e; have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_r
        simp [Val.containsLoan] at hc
      exact ⟨_, _, _, ℓ_r, Ω_l, hres_l, hlook_l, himm_r, Or.inl ⟨w_r, rfl, rfl⟩, hupd_self_l, fun x hx_l _ =>
        absEndSharedLoan_post_rel_priv hinAbs hlook₀ hnoBor hupd hfreshLoan huniq hne_r hx_l⟩
    · obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
        finish_sharedLoan_fresh (mkBor := fun ℓ => .borrowShr ℓ v_r.ty)
          (fun ℓ ℓ' => by simp [Val.substLoan]) (fun ℓ ℓ' hne => by simp [Val.containsLoan, hne])
          (fun _ _ => rfl) (fun _ _ => rfl) hlook_l hnot_r hlook_r hfresh_r hupd_r (ℓ + 1)
          (fun ℓ' _ _ hle Ω_a Ω_b hupd_a hupd_b x hx_l _ => by
            have hne_ℓ : ℓ ≠ ℓ' := Nat.ne_of_lt hle
            obtain ⟨v', hv'_upd, hΩ_a⟩ := State.update_append_inv hlook_step_l vh hupd_a
            obtain ⟨v'', hv''_upd, hΩ_b⟩ := State.update_append_inv hlook₀_r vh hupd_b
            rw [hv'_upd] at hv''_upd; injection hv''_upd with hEq_v; subst hEq_v
            have hΩ_a' : Ω_l.update h₀ (.loanShr ℓ v') = some Ω_a := by
              simpa [State.update, hlook₀] using hΩ_a
            have hupd_ab : Ω_a.update h₀ v' = some Ω_b := by
              rw [State.update_idem hΩ_a', ← State.update_idem hupd, hΩ_b]
            exact absEndSharedLoan_post_rel_priv hinAbs (State.lookup_of_update hΩ_a')
              (State.not_containsBorrowShrRes_of_update_loanShr hnoBor hlook_l hupd_a) hupd_ab
              (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_r hne_ℓ hupd_b)
              (huniq.of_update hupd_a) hne_ℓ.symm
              ((State.update_eq_none_iff hlook_l hupd_a (.var x)).mpr hx_l))
      exact ⟨_, v_r, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_r, hloan_l, hupd_l, hval⟩
  · -- `h_r = h₀` reached by a projection (`h₀` is substituted by `h_r`): the left value is the outer `loanˢ ℓ v`, reused as is.
    rw [hlook₀_r] at hlook_r; injection hlook_r with hveq; subst hveq
    have himm_l : (Val.loanShr ℓ v).canTakeImmBor = Bool.true := by
      simpa [Val.canTakeImmBor] using himm_r
    have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq hlook₀
    rcases hloan_r with ⟨w₀, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn (hΩ_r.allUniqueAbs.uniqueAbsIn h_r) hlook₀_r] at hupd_r
      injection hupd_r with hEq; subst hEq
      exact ⟨h_r, _, _, ℓ, Ω_l, hres_l, hlook₀, himm_l, Or.inl ⟨_, rfl, rfl⟩, hupd_self_l,
        sharedBorrow_absEndSharedLoan_stacked_priv hΩ_l hinAbs hlook₀ hnoBor hupd hfreshLoan huniq hres_l⟩
    · refine ⟨h_r, _, _, ℓ, Ω_l, hres_l, hlook₀, himm_l, Or.inl ⟨_, rfl, rfl⟩, hupd_self_l, fun x hx_l _ => ?_⟩
      have hupd_ℓ : Ω_r.update h_r (.loanShr ℓ v) = some Ω_l := by
        rw [State.update_idem hupd, hupd_self_l]
      by_cases heq : ℓ_r = ℓ
      · subst heq
        rw [hupd_ℓ] at hupd_r; injection hupd_r with hEq; subst hEq
        exact StateRel.refl _
      · have hfl_l : Ω_l.FreshLoan ℓ_r := State.freshLoan_of_update_loanShr_ne hfresh_r hlook₀_r heq hupd_ℓ
        have hshr : Ω_l.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hlook₀ (by simp [Val.treeSum, fLoanShr]))
        obtain ⟨hnlm, hnbm⟩ := hΩ_l.noMixedLoans ℓ hshr
        have hne_root := State.root_ne_id_of_lookup_of_eq_none hlook₀ hx_l
        have hlook_set : (Ω_l.set (.var x) (.borrowShr ℓ v.ty)).lookup h_r = some (.loanShr ℓ v) := by
          rw [State.lookup_set_ne_root _ _ hne_root, hlook₀]
        have hvalid : (Ω_l.set (.var x) (.borrowShr ℓ v.ty)).ValidSubstLoan ℓ :=
          Or.inr ⟨(State.containsLoanShr_iff_anyValTree _ ℓ).mpr
              (State.AnyValTree.of_lookup hlook_set (by simp [Val.treeSum, fLoanShr])),
            State.not_containsLoanMut_set_of_false hnlm (.var x) rfl,
            State.not_containsBorrowMut_set_of_false hnbm (.var x) rfl⟩
        have hstep := StateRel.substLoan (ℓ_new := ℓ_r) (ℓ_old := ℓ)
          (State.FreshLoan.set_of_false hfl_l (.var x) (by simp [Val.containsLoan, heq])) hvalid
        rw [State.substLoan_set_comm,
          State.substLoan_of_update_loanShr_fresh hfreshLoan hlook₀_r hupd_ℓ hupd_r] at hstep
        simpa [Val.substLoan, Val.ty] using hstep

theorem reborrowSharedBorrow_post_rel_priv
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {x : Var}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hx_l : Ω_l (.var x) = none)
    (hne_1 : ℓ₁ ≠ ℓ)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ) :
    StateRel (Ω_l.set (.var x) (.borrowShr ℓ τ_bor))
      ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).set (.var x) (.borrowShr ℓ τ_bor)) := by
  have hne := State.root_ne_id_of_lookup_of_eq_none hloan hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  rw [State.set_pushAbs_comm]
  refine StateRel.reborrowSharedBorrow (regions := regions)
    (by rw [State.lookup_set_ne_root _ _ hne, hloan])
    (hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => rfl)
    (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1]))
    hfreshAbs
    (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ τ_bor))
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
      (by simp [Val.containsLoan, hne_splits p hp]))
    hneSplits
    hnodupSplits
    (hrewSplits.set_ne_root hx₂ (.borrowShr ℓ τ_bor))
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

theorem reborrowSharedLoan_post_rel_priv
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {x : Var}
    (hΩ_l : Ω_l.WF)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hx_l : Ω_l (.var x) = none)
    (hne_1 : ℓ₁ ≠ ℓ)
    (_hne_0 : ℓ₀ ≠ ℓ)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ) :
    StateRel (Ω_l.set (.var x) (.borrowShr ℓ τ_bor))
      ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).set (.var x) (.borrowShr ℓ τ_bor)) := by
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hlook_set : (Ω_l.set (.var x) (.borrowShr ℓ τ_bor)).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_set_ne_root _ _ hne, hlook]
  have hpart_set : SharedReborrowVal (Ω_l.set (.var x) (.borrowShr ℓ τ_bor)) v v_keep v_fresh splits :=
    hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => rfl
  have hupd_set : (Ω_l.set (.var x) (.borrowShr ℓ τ_bor)).update h_loan (.loanShr ℓ₁ v_fresh) =
      some (Ω₁.set (.var x) (.borrowShr ℓ τ_bor)) := by
    rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
  have hnoLS_set : ¬ (Ω₁.set (.var x) (.borrowShr ℓ τ_bor)).containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) rfl
  have hnoMixed_set : (Ω_l.set (.var x) (.borrowShr ℓ τ_bor)).NoMixedLoans :=
    hΩ_l.noMixedLoans.set_of_no_loans (.var x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hrew_set := hrew.set_ne_root hx₁ (.borrowShr ℓ τ_bor)
  rw [State.set_pushAbs_comm]
  refine StateRel.reborrowSharedLoan (regions := regions)
    hlook_set hpart_set
    (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1]))
    (hfreshAbs.set (.var x) (.borrowShr ℓ τ_bor))
    hupd_set hnoLS_set hrew_set
    (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
      hlook_set hpart_set hupd_set hnoLS_set hrew_set))
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
      (by simp [Val.containsLoan, hne_splits p hp]))
    hneSplits
    hnodupSplits
    (hrewSplits.set_ne_root hx₂ (.borrowShr ℓ τ_bor))
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

theorem Val.PathLiftIn.refl {w : Val} {vh : ValHole} {u : Val}
    (hlook : w.lookup vh = some u) : Val.PathLiftIn w w vh vh := by
  induction vh generalizing u with
  | here => exact .of_path .here
  | step vh' δ ih =>
    cases δ with
    | fst =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      exact .of_path (.projPairFst (ih heq) heq heq)
    | snd =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      exact .of_path (.projPairSnd (ih heq) heq heq rfl)
    | left =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      exact .of_path (.projSumLeft (ih heq) heq heq)
    | right =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      exact .of_path (.projSumRight (ih heq) heq heq)
    | borrowMut =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i ℓ v₀ heq
      exact .of_path (.derefMutBorrow (ih heq) heq heq)
    | loanShr =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i ℓ v₀ heq
      exact .step_loanShr (ih heq) heq heq

theorem Val.PathLift.refl_of_not_loanShr {w : Val} {vh : ValHole} {u : Val}
    (hlook : w.lookup vh = some u) (hnot : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) :
    Val.PathLift w w vh vh := by
  cases vh with
  | here => exact .here
  | step vh' δ =>
    cases δ with
    | fst =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      exact .projPairFst (Val.PathLiftIn.refl heq) heq heq
    | snd =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      exact .projPairSnd (Val.PathLiftIn.refl heq) heq heq rfl
    | left =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      exact .projSumLeft (Val.PathLiftIn.refl heq) heq heq
    | right =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      exact .projSumRight (Val.PathLiftIn.refl heq) heq heq
    | borrowMut =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i ℓ v₀ heq
      exact .derefMutBorrow (Val.PathLiftIn.refl heq) heq heq
    | loanShr =>
      exact False.elim (hnot vh' .loanShr rfl rfl)

theorem Val.PathLiftIn.of_hsub {w_l w_r : Val} {vh : ValHole} {u_r : Val}
    (hlook : w_r.lookup vh = some u_r)
    (hsub : ∀ {vh' : ValHole} {u_r' : Val}, (∃ vh_suf, vh = vh'.append vh_suf) →
      w_r.lookup vh' = some u_r' →
      ∃ u_l, w_l.lookup vh' = some u_l ∧ u_l.sizeof = u_r'.sizeof ∧
        u_l.canTakeImmBor = u_r'.canTakeImmBor ∧ u_l.outerLoanShr? = u_r'.outerLoanShr? ∧
        (∀ a b, u_r' = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, u_r' = .left a τ → ∃ a', u_l = .left a' τ) ∧
        (∀ b τ, u_r' = .right b τ → ∃ b', u_l = .right b' τ) ∧
        (∀ ℓ a, u_r' = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
        (∀ ℓ a, u_r' = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a')) :
    Val.PathLiftIn w_l w_r vh vh := by
  induction vh generalizing u_r with
  | here => exact .of_path .here
  | step vh' δ ih =>
    have hsub' : ∀ {vh'' : ValHole} {u_r' : Val}, (∃ vh_suf, vh' = vh''.append vh_suf) →
        w_r.lookup vh'' = some u_r' →
        ∃ u_l, w_l.lookup vh'' = some u_l ∧ u_l.sizeof = u_r'.sizeof ∧
          u_l.canTakeImmBor = u_r'.canTakeImmBor ∧ u_l.outerLoanShr? = u_r'.outerLoanShr? ∧
          (∀ a b, u_r' = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
          (∀ a τ, u_r' = .left a τ → ∃ a', u_l = .left a' τ) ∧
          (∀ b τ, u_r' = .right b τ → ∃ b', u_l = .right b' τ) ∧
          (∀ ℓ a, u_r' = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
          (∀ ℓ a, u_r' = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a') := by
      intro vh'' u_r'' ⟨vh_suf, heq⟩
      exact hsub ⟨vh_suf.step δ, by rw [heq]; rfl⟩
    cases δ with
    | fst =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      obtain ⟨u_l, hlook_l, _, _, _, hpr, _⟩ := hsub ⟨.step .here .fst, rfl⟩ heq
      obtain ⟨a', b', heq_l, _⟩ := hpr v₀ v₁ rfl
      subst heq_l
      exact .of_path (.projPairFst (ih heq hsub') heq hlook_l)
    | snd =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      obtain ⟨u_l, hlook_l, _, _, _, hpr, _⟩ := hsub ⟨.step .here .snd, rfl⟩ heq
      obtain ⟨a', b', heq_l, hsz⟩ := hpr v₀ v₁ rfl
      subst heq_l
      exact .of_path (.projPairSnd (ih heq hsub') heq hlook_l hsz)
    | left =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      obtain ⟨u_l, hlook_l, _, _, _, _, hl, _⟩ := hsub ⟨.step .here .left, rfl⟩ heq
      obtain ⟨a', heq_l⟩ := hl v₀ τ rfl
      subst heq_l
      exact .of_path (.projSumLeft (ih heq hsub') heq hlook_l)
    | right =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      obtain ⟨u_l, hlook_l, _, _, _, _, _, hr, _⟩ := hsub ⟨.step .here .right, rfl⟩ heq
      obtain ⟨b', heq_l⟩ := hr v₀ τ rfl
      subst heq_l
      exact .of_path (.projSumRight (ih heq hsub') heq hlook_l)
    | borrowMut =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i ℓ v₀ heq
      obtain ⟨u_l, hlook_l, _, _, _, _, _, _, hbm, _⟩ := hsub ⟨.step .here .borrowMut, rfl⟩ heq
      obtain ⟨a', heq_l⟩ := hbm ℓ v₀ rfl
      subst heq_l
      exact .of_path (.derefMutBorrow (ih heq hsub') heq hlook_l)
    | loanShr =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i ℓ v₀ heq
      obtain ⟨u_l, hlook_l, _, _, _, _, _, _, _, hls⟩ := hsub ⟨.step .here .loanShr, rfl⟩ heq
      obtain ⟨a', heq_l⟩ := hls ℓ v₀ rfl
      subst heq_l
      exact .step_loanShr (ih heq hsub') heq hlook_l

theorem Val.PathLift.of_hsub_of_not_loanShr {w_l w_r : Val} {vh : ValHole} {u_r : Val}
    (hlook : w_r.lookup vh = some u_r) (hnot : ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr)
    (hsub : ∀ {vh' : ValHole} {u_r' : Val}, (∃ vh_suf, vh = vh'.append vh_suf) →
      w_r.lookup vh' = some u_r' →
      ∃ u_l, w_l.lookup vh' = some u_l ∧ u_l.sizeof = u_r'.sizeof ∧
        u_l.canTakeImmBor = u_r'.canTakeImmBor ∧ u_l.outerLoanShr? = u_r'.outerLoanShr? ∧
        (∀ a b, u_r' = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
        (∀ a τ, u_r' = .left a τ → ∃ a', u_l = .left a' τ) ∧
        (∀ b τ, u_r' = .right b τ → ∃ b', u_l = .right b' τ) ∧
        (∀ ℓ a, u_r' = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
        (∀ ℓ a, u_r' = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a')) :
    Val.PathLift w_l w_r vh vh := by
  cases vh with
  | here => exact .here
  | step vh' δ =>
    have hsub' : ∀ {vh'' : ValHole} {u_r' : Val}, (∃ vh_suf, vh' = vh''.append vh_suf) →
        w_r.lookup vh'' = some u_r' →
        ∃ u_l, w_l.lookup vh'' = some u_l ∧ u_l.sizeof = u_r'.sizeof ∧
          u_l.canTakeImmBor = u_r'.canTakeImmBor ∧ u_l.outerLoanShr? = u_r'.outerLoanShr? ∧
          (∀ a b, u_r' = .pair a b → ∃ a' b', u_l = .pair a' b' ∧ a'.sizeof = a.sizeof) ∧
          (∀ a τ, u_r' = .left a τ → ∃ a', u_l = .left a' τ) ∧
          (∀ b τ, u_r' = .right b τ → ∃ b', u_l = .right b' τ) ∧
          (∀ ℓ a, u_r' = .borrowMut ℓ a → ∃ a', u_l = .borrowMut ℓ a') ∧
          (∀ ℓ a, u_r' = .loanShr ℓ a → ∃ a', u_l = .loanShr ℓ a') := by
      intro vh'' u_r'' ⟨vh_suf, heq⟩
      exact hsub ⟨vh_suf.step δ, by rw [heq]; rfl⟩
    cases δ with
    | fst =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      obtain ⟨u_l, hlook_l, _, _, _, hpr, _⟩ := hsub ⟨.step .here .fst, rfl⟩ heq
      obtain ⟨a', b', heq_l, _⟩ := hpr v₀ v₁ rfl
      subst heq_l
      exact .projPairFst (Val.PathLiftIn.of_hsub heq hsub') heq hlook_l
    | snd =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ v₁ heq
      obtain ⟨u_l, hlook_l, _, _, _, hpr, _⟩ := hsub ⟨.step .here .snd, rfl⟩ heq
      obtain ⟨a', b', heq_l, hsz⟩ := hpr v₀ v₁ rfl
      subst heq_l
      exact .projPairSnd (Val.PathLiftIn.of_hsub heq hsub') heq hlook_l hsz
    | left =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      obtain ⟨u_l, hlook_l, _, _, _, _, hl, _⟩ := hsub ⟨.step .here .left, rfl⟩ heq
      obtain ⟨a', heq_l⟩ := hl v₀ τ rfl
      subst heq_l
      exact .projSumLeft (Val.PathLiftIn.of_hsub heq hsub') heq hlook_l
    | right =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i v₀ τ heq
      obtain ⟨u_l, hlook_l, _, _, _, _, _, hr, _⟩ := hsub ⟨.step .here .right, rfl⟩ heq
      obtain ⟨b', heq_l⟩ := hr v₀ τ rfl
      subst heq_l
      exact .projSumRight (Val.PathLiftIn.of_hsub heq hsub') heq hlook_l
    | borrowMut =>
      dsimp [Val.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i ℓ v₀ heq
      obtain ⟨u_l, hlook_l, _, _, _, _, _, _, hbm, _⟩ := hsub ⟨.step .here .borrowMut, rfl⟩ heq
      obtain ⟨a', heq_l⟩ := hbm ℓ v₀ rfl
      subst heq_l
      exact .derefMutBorrow (Val.PathLiftIn.of_hsub heq hsub') heq hlook_l
    | loanShr =>
      exact False.elim (hnot vh' .loanShr rfl rfl)

theorem ValHole.not_endsWithLoanShr_of_resolvePlace
    {Ω : State} {p : Place} {h₀ h_r : Hole} {vh : ValHole} {u : Val}
    (heq : h_r = (h₀.step .loanShr).append vh)
    (hres : ResolvePlace Ω .imm p h_r)
    (hlook : (Ω.lookup h_r) = some u)
    (hnotLoan : ∀ ℓ w, u ≠ .loanShr ℓ w) :
    ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr := by
  intro vh' δ hvh_eq
  rintro rfl
  subst hvh_eq heq
  rw [Hole.append_step] at hres hlook
  exact ResolvePlace.ne_step_loanShr_of_not_loanShr hres hlook hnotLoan

theorem ValHole.not_endsWithLoanShr_of_lookup_resolvePlace
    {Ω : State} (hwf : Ω.WF) {p : Place} {h₀ h_r : Hole} {vh : ValHole} {u : Val}
    (heq : h_r = (h₀.step .loanShr).append vh)
    (hres : ResolvePlace Ω .imm p h_r)
    (hlook : (Ω.lookup h_r) = some u) :
    ∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr := by
  intro vh' δ hvh_eq
  rintro rfl
  subst hvh_eq heq
  rw [Hole.append_step] at hres hlook
  by_cases hloan : ∃ ℓ w, u = .loanShr ℓ w
  · obtain ⟨ℓ, w, rfl⟩ := hloan
    exact hwf.noStackedLoanShr.ne_step_loanShr_of_lookup_loanShr hlook _ rfl
  · exact ResolvePlace.ne_step_loanShr_of_not_loanShr hres hlook (fun ℓ w heq => hloan ⟨ℓ, w, heq⟩)

private theorem State.lookup_ty_eq_of_update_atomic_priv
    {Ω_a Ω_b : State} {h_b h : Hole} {b₀ b₁ v_b : Val}
    (hlook_b : Ω_a.lookup h_b = some b₀) (hupd_b : Ω_a.update h_b b₁ = some Ω_b)
    (hatom₁ : b₁.IsAtomic) (hty_b : b₁.ty = b₀.ty)
    (hlook₂ : Ω_b.lookup h = some v_b) :
    ∃ v_a, Ω_a.lookup h = some v_a ∧ v_a.ty = v_b.ty := by
  have hlook_b' := State.lookup_of_update hupd_b
  by_cases hp : h_b.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_b' vh] at hlook₂
    obtain ⟨rfl, rfl⟩ := Val.lookup_eq_of_isAtomic hatom₁ hlook₂
    exact ⟨b₀, by simpa using hlook_b, hty_b.symm⟩
  · by_cases hp' : h.IsPrefixOf h_b
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hp (Hole.isPrefixOf_refl _))
      · cases ha : Ω_a.lookup h with
        | none => rw [State.lookup_append_none ha] at hlook_b; cases hlook_b
        | some v_a =>
          obtain ⟨v_b', hv_upd, hΩ_upd⟩ := State.update_append_inv ha (Hole.ValHole.prepend δ₀ vh') hupd_b
          rw [State.lookup_of_update hΩ_upd] at hlook₂; injection hlook₂ with hEq; subst hEq
          have hva_sub : v_a.lookup (Hole.ValHole.prepend δ₀ vh') = some b₀ := by
            rw [← State.lookup_append ha, hlook_b]
          exact ⟨v_a, rfl, (Val.ty_of_update hva_sub hv_upd hty_b).symm⟩
    · rw [State.lookup_of_update_disjoint ⟨hp, hp'⟩ hupd_b] at hlook₂
      exact ⟨v_b, hlook₂, rfl⟩

private theorem RewriteBorrowShr.lookup_ty_eq_priv
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.ty = v₂.ty := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, rfl⟩
  | step _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hty_a⟩ :=
      State.lookup_ty_eq_of_update_atomic_priv hlook_b hupd_b (Val.isAtomic_borrowShr ℓ₁) rfl hlook₂
    obtain ⟨v₁, hlook₁, hty₁⟩ := ih hlook_a
    exact ⟨v₁, hlook₁, hty₁.trans hty_a⟩

private theorem RewriteBorrowShrRes.lookup_ty_eq_priv
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h : Hole} {v₂ : Val}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hlook₂ : Ω₂.lookup h = some v₂) :
    ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.ty = v₂.ty := by
  induction hrew generalizing v₂ with
  | refl => exact ⟨v₂, hlook₂, rfl⟩
  | stepShr _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hty_a⟩ :=
      State.lookup_ty_eq_of_update_atomic_priv hlook_b hupd_b (Val.isAtomic_borrowShr ℓ₁) rfl hlook₂
    obtain ⟨v₁, hlook₁, hty₁⟩ := ih hlook_a
    exact ⟨v₁, hlook₁, hty₁.trans hty_a⟩
  | stepRes _ hlook_b hupd_b _ ih =>
    obtain ⟨v_a, hlook_a, hty_a⟩ :=
      State.lookup_ty_eq_of_update_atomic_priv hlook_b hupd_b (Val.isAtomic_borrowRes ℓ₁) rfl hlook₂
    obtain ⟨v₁, hlook₁, hty₁⟩ := ih hlook_a
    exact ⟨v₁, hlook₁, hty₁.trans hty_a⟩

private theorem RewriteBorrowShrList.lookup_ty_eq_priv
    {splits : List (Loan × Loan)} {Ω₂ Ω₃ : State} {h : Hole} {v₃ : Val}
    (hrew : RewriteBorrowShrList splits Ω₂ Ω₃) (hlook₃ : Ω₃.lookup h = some v₃) :
    ∃ v₂, Ω₂.lookup h = some v₂ ∧ v₂.ty = v₃.ty := by
  induction hrew generalizing v₃ with
  | nil _ => exact ⟨v₃, hlook₃, rfl⟩
  | cons hstep _ ih =>
    obtain ⟨v_b, hlook_b, hty_b⟩ := ih hlook₃
    obtain ⟨v_a, hlook_a, hty_a⟩ := hstep.lookup_ty_eq_priv hlook_b
    exact ⟨v_a, hlook_a, hty_a.trans hty_b⟩

private theorem State.lookup_ty_eq_of_update_loanShr_pos_priv
    {Ω_l Ω₁ : State} {h_loan h_r : Hole} {ℓ₀ ℓ' : Loan} {v v' v_l v₁ : Val}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hupd : Ω_l.update h_loan (.loanShr ℓ' v') = some Ω₁)
    (hty_v : v'.ty = v.ty)
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan))
    (hlook_l : Ω_l.lookup h_r = some v_l)
    (hlook₁ : Ω₁.lookup h_r = some v₁) :
    v_l.ty = v₁.ty := by
  rcases hpos with hdisj | ⟨hp', hne⟩
  · rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l] at hlook₁
    injection hlook₁ with hEq; subst hEq; rfl
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · exact False.elim (hne rfl)
    · obtain ⟨v₁', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
      rw [State.lookup_of_update hΩ_upd] at hlook₁; injection hlook₁ with hEq; subst hEq
      have hvl_sub : v_l.lookup (Hole.ValHole.prepend δ₀ vh') = some (.loanShr ℓ₀ v) := by
        rw [← State.lookup_append hlook_l, hlook_loan]
      exact (Val.ty_of_update hvl_sub hv_upd (by simp [Val.ty, hty_v])).symm

theorem sharedBorrow_reborrowSharedBorrow_outside_priv
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup h_r
      = some v_r)
    (_himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).update h_r v'_r
      = some Ω'_r)
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan))
    (hnotNew : h_r.absId? ≠ some absId)
    (hres_l : ResolvePlace Ω_l .imm p h_r)
    (hlook_l : Ω_l.lookup h_r = some v_l)
    (himm_l : v_l.canTakeImmBor = Bool.true) :
    ∃ h_l v_l' v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l' ∧
      v_l'.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l' v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l'.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hrel := StateRel.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  have huniq_l : h_r.UniqueAbsIn Ω_l := hΩ_l.allUniqueAbs.uniqueAbsIn h_r
  have huniq_r : h_r.UniqueAbsIn (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) :=
    (hrel.preserves_wf hΩ_l).allUniqueAbs.uniqueAbsIn h_r
  have hlook_r_base : Ω_r.lookup h_r = some v_r :=
    (State.lookup_pushAbs_of_absId?_ne hnotNew).symm.trans hlook_r
  obtain ⟨v₂, hlook₂, hty₂⟩ := hrewSplits.lookup_ty_eq_priv hlook_r_base
  obtain ⟨v₁, hlook₁, hty₁⟩ := hrew.lookup_ty_eq_priv hlook₂
  have hty_eq : v_l.ty = v_r.ty :=
    (State.lookup_ty_eq_of_update_loanShr_pos_priv hloan hupd hpart.ty_eq.1 hpos hlook_l hlook₁).trans
      (hty₁.trans hty₂)
  obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
    shrResBorrow_reborrowSharedBorrow_pos_priv true (τ_bor := v_l.ty) hpos hnotNew huniq_l huniq_r
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits hlook_l hlook_r hloan_r hupd_r
  exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l, hty_eq ▸ hval⟩

theorem sharedBorrow_reborrowSharedLoan_outside_priv
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {p : Place} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (_himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r)
    (hpos : h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan))
    (hnotNew : h_r.absId? ≠ some absId)
    (hres_l : ResolvePlace Ω_l .imm p h_r)
    (hlook_l : Ω_l.lookup h_r = some v_l)
    (himm_l : v_l.canTakeImmBor = Bool.true) :
    ∃ h_l v_l' v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l' ∧
      v_l'.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l' v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l'.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hrel := StateRel.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  have huniq_l : h_r.UniqueAbsIn Ω_l := hΩ_l.allUniqueAbs.uniqueAbsIn h_r
  have huniq_r : h_r.UniqueAbsIn (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) :=
    (hrel.preserves_wf hΩ_l).allUniqueAbs.uniqueAbsIn h_r
  have hlook_r_base : Ω₃.lookup h_r = some v_r :=
    (State.lookup_pushAbs_of_absId?_ne hnotNew).symm.trans hlook_r
  obtain ⟨v₂, hlook₂, hty₂⟩ := hrewSplits.lookup_ty_eq_priv hlook_r_base
  obtain ⟨v₁, hlook₁, hty₁⟩ := hrew.lookup_ty_eq_priv hlook₂
  have hty_eq : v_l.ty = v_r.ty :=
    (State.lookup_ty_eq_of_update_loanShr_pos_priv hlook hupd hpart.ty_eq.2 hpos hlook_l hlook₁).trans
      (hty₁.trans hty₂)
  obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
    shrResBorrow_reborrowSharedLoan_pos_priv true (τ_bor := v_l.ty) hpos hnotNew huniq_l huniq_r hΩ_l.noMixedLoans
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits hlook_l hlook_r hloan_r hupd_r
  exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l, hty_eq ▸ hval⟩

theorem reborrowSharedBorrow_post_rel_split_priv
    {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {x : Var}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hmem : (ℓ_a, ℓ_r) ∈ splits)
    (hx_l : Ω_l (.var x) = none)
    (hne_1 : ℓ₁ ≠ ℓ_a)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ_a) :
    StateRel (Ω_l.set (.var x) (.borrowShr ℓ_a τ_bor))
      ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).set (.var x) (.borrowShr ℓ_r τ_bor)) := by
  have hne := State.root_ne_id_of_lookup_of_eq_none hloan hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  rw [State.set_pushAbs_comm]
  refine StateRel.reborrowSharedBorrow (regions := regions)
    (by rw [State.lookup_set_ne_root _ _ hne, hloan])
    (hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => rfl)
    (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1]))
    hfreshAbs
    (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
    (hrew.set_ne_root hx₁ (.borrowShr ℓ_a τ_bor))
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
      (by simp [Val.containsLoan, hne_splits p hp]))
    hneSplits
    hnodupSplits
    (RewriteBorrowShrList.mem_split_step hmem hrewSplits hx₂)
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

theorem reborrowSharedLoan_post_rel_split_priv
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_a ℓ_r : Loan} {τ_bor : Ty}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {x : Var}
    (hΩ_l : Ω_l.WF)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hmem : (ℓ_a, ℓ_r) ∈ splits)
    (hx_l : Ω_l (.var x) = none)
    (hne_1 : ℓ₁ ≠ ℓ_a)
    (_hne_0 : ℓ₀ ≠ ℓ_a)
    (hne_splits : ∀ p ∈ splits, p.2 ≠ ℓ_a) :
    StateRel (Ω_l.set (.var x) (.borrowShr ℓ_a τ_bor))
      ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).set (.var x) (.borrowShr ℓ_r τ_bor)) := by
  have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
  have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
  have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
  have hlook_set : (Ω_l.set (.var x) (.borrowShr ℓ_a τ_bor)).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_set_ne_root _ _ hne, hlook]
  have hpart_set : SharedReborrowVal (Ω_l.set (.var x) (.borrowShr ℓ_a τ_bor)) v v_keep v_fresh splits :=
    hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => rfl
  have hupd_set : (Ω_l.set (.var x) (.borrowShr ℓ_a τ_bor)).update h_loan (.loanShr ℓ₁ v_fresh) =
      some (Ω₁.set (.var x) (.borrowShr ℓ_a τ_bor)) := by
    rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
  have hnoLS_set : ¬ (Ω₁.set (.var x) (.borrowShr ℓ_a τ_bor)).containsLoanShr ℓ₀ :=
    State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) rfl
  have hnoMixed_set : (Ω_l.set (.var x) (.borrowShr ℓ_a τ_bor)).NoMixedLoans :=
    hΩ_l.noMixedLoans.set_of_no_loans (.var x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hrew_set := hrew.set_ne_root hx₁ (.borrowShr ℓ_a τ_bor)
  rw [State.set_pushAbs_comm]
  refine StateRel.reborrowSharedLoan (regions := regions)
    hlook_set hpart_set
    (State.FreshLoan.set_of_false hfreshLoan (.var x) (by simp [Val.containsLoan, hne_1]))
    (hfreshAbs.set (.var x) (.borrowShr ℓ_a τ_bor))
    hupd_set hnoLS_set hrew_set
    (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
      hlook_set hpart_set hupd_set hnoLS_set hrew_set))
    hnodupInner ?_
    ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
      (by simp [Val.containsLoan, hne_splits p hp]))
    hneSplits
    hnodupSplits
    (RewriteBorrowShrList.mem_split_step hmem hrewSplits hx₂)
  intro Ω_c' hupd_c' ℓ' hmem'
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
  injection hupd_c' with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
  exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) rfl,
    State.not_containsLoanMut_set_of_false h₂ (.var x) rfl,
    State.not_containsBorrowMut_set_of_false h₃ (.var x) rfl⟩

theorem sharedBorrow_pos_resolve_and_lookup_priv
    {Ω_l : State} {p : Place} {h₀_r h_r : Hole} {ℓ₀ ℓ₁ ℓ_b : Loan} {w_l w_r v_l : Val} {vh : ValHole}
    {splits : List (Loan × Loan)} {p₀ : Place}
    (hlook₀_l : Ω_l.lookup h₀_r = some (.loanShr ℓ_b w_l))
    (heq_hr : h_r = (h₀_r.step .loanShr).append vh)
    (hlook_vh_l : w_l.lookup vh = some v_l)
    (hlift : w_l.PathLift w_r vh vh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (horigin :
      (h₀_r.root = HoleRoot.id (Ident.var p₀.rootVar) ∧
          h₀_r.insideAbs = false ∧
            h₀_r.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l' : Val) (vh_l : ValHole),
                Ω_l.lookup h₀_r = some (Val.loanShr ℓ_l w_l') →
                  w_l'.PathLift w_r vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_r.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          ReborrowLoanRel ℓ₀ ℓ₁ splits ℓ_l ℓ_b ∧
            ∀ (h₀_l : Hole) (w_l' : Val) (vh_l : ValHole),
              Ω_l.lookup h₀_l = some (Val.loanShr ℓ_l w_l') →
                w_l'.PathLift w_r vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ResolvePlace Ω_l .imm p h_r ∧ Ω_l.lookup h_r = some v_l := by
  have hstep_l : Ω_l.lookup (h₀_r.step .loanShr) = some w_l := by simp [State.lookup, hlook₀_l]
  have hlook_l : Ω_l.lookup h_r = some v_l := by
    rw [heq_hr, State.lookup_append hstep_l vh, hlook_vh_l]
  refine ⟨?_, hlook_l⟩
  rcases horigin with ⟨_, _, _, hsame⟩ | ⟨ℓ_l, hrel_ℓ, hany⟩
  · have hres := hsame ℓ_b w_l vh hlook₀_l hlift
    rwa [← heq_hr] at hres
  · have hne_ℓ₁ : ℓ_b ≠ ℓ₁ := by
      rintro rfl
      exact hfreshLoan (State.containsLoan_of_lookup_any (ℓ := ℓ_b) hlook₀_l (by simp [Val.containsLoan]))
    have hne_splits : ∀ p ∈ splits, ℓ_b ≠ p.2 := by
      intro p hp
      rintro rfl
      exact (hfreshSplits p hp) (State.containsLoan_of_lookup_any (ℓ := p.2) hlook₀_l (by simp [Val.containsLoan]))
    have hEq_ℓ : ℓ_l = ℓ_b := by
      rcases hrel_ℓ with ⟨_, _, ⟨rfl, rfl⟩ | ⟨p, hp, _, rfl⟩ | ⟨_, _, rfl⟩⟩
      · exact False.elim (hne_ℓ₁ rfl)
      · exact False.elim (hne_splits p hp rfl)
      · rfl
    subst hEq_ℓ
    have hres := hany h₀_r w_l vh hlook₀_l hlift
    rwa [← heq_hr] at hres

theorem horigin_fresh_branch
    {Ω_l : State} {p p₀ : Place} {h₀_r : Hole} {absId : AbsId} {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {v_fresh : Val} {vh : ValHole}
    (habs : h₀_r = .abs absId 1)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (horigin :
      (h₀_r.root = HoleRoot.id (Ident.var p₀.rootVar) ∧
          h₀_r.insideAbs = false ∧
            h₀_r.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l : Val) (vh_l : ValHole),
                Ω_l.lookup h₀_r = some (Val.loanShr ℓ_l w_l) →
                  w_l.PathLift v_fresh vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_r.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          ReborrowLoanRel ℓ₀ ℓ₁ splits ℓ_l ℓ₁ ∧
            ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
              Ω_l.lookup h₀_l = some (Val.loanShr ℓ_l w_l) →
                w_l.PathLift v_fresh vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
      Ω_l.lookup h₀_l = some (Val.loanShr ℓ₀ w_l) →
        w_l.PathLift v_fresh vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l) := by
  rcases horigin with ⟨_, hinAbs, _, _⟩ | ⟨ℓ_l, hrel_ℓ, hany⟩
  · subst habs; contradiction
  · obtain ⟨_, _, ⟨_, heq_l⟩ | ⟨p_sp, hp_sp, _, heq_r⟩ | ⟨hbad, _, _⟩⟩ := hrel_ℓ
    · subst heq_l; exact hany
    · exact False.elim (hneSplits p_sp hp_sp heq_r.symm)
    · exact False.elim (hbad rfl)

theorem horigin_keep_branch
    {Ω_l : State} {p p₀ : Place} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {splits : List (Loan × Loan)} {v v_keep : Val} {vh : ValHole}
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (horigin :
      (h_loan.root = HoleRoot.id (Ident.var p₀.rootVar) ∧
          h_loan.insideAbs = false ∧
            h_loan.insideSharedValue = false ∧
              ∀ (ℓ_l : Loan) (w_l : Val) (vh_l : ValHole),
                Ω_l.lookup h_loan = some (Val.loanShr ℓ_l w_l) →
                  w_l.PathLift v_keep vh vh_l → ResolvePlace Ω_l Cap.imm p ((h_loan.step ValStep.loanShr).append vh_l)) ∨
        ∃ ℓ_l,
          ReborrowLoanRel ℓ₀ ℓ₁ splits ℓ_l ℓ₀ ∧
            ∀ (h₀_l : Hole) (w_l : Val) (vh_l : ValHole),
              Ω_l.lookup h₀_l = some (Val.loanShr ℓ_l w_l) →
                w_l.PathLift v_keep vh vh_l → ResolvePlace Ω_l Cap.imm p ((h₀_l.step ValStep.loanShr).append vh_l)) :
    ∀ (vh_l : ValHole),
      v.PathLift v_keep vh vh_l → ResolvePlace Ω_l Cap.imm p ((h_loan.step ValStep.loanShr).append vh_l) := by
  intro vh_l hlift
  rcases horigin with ⟨_, _, _, hsame⟩ | ⟨ℓ_l, hrel_ℓ, hany⟩
  · exact hsame ℓ₀ v vh_l hlook_loan hlift
  · have hne_ℓ₁ : ℓ₀ ≠ ℓ₁ := by
      rintro rfl
      exact hfreshLoan (State.containsLoan_of_lookup_any (ℓ := ℓ₀) hlook_loan (by simp [Val.containsLoan]))
    have hne_splits : ∀ q ∈ splits, ℓ₀ ≠ q.2 := by
      intro q hq
      rintro rfl
      exact (hfreshSplits q hq) (State.containsLoan_of_lookup_any (ℓ := q.2) hlook_loan (by simp [Val.containsLoan]))
    obtain ⟨_, _, ⟨hbad, _⟩ | ⟨p_sp, hp_sp, _, heq⟩ | ⟨_, _, heq_l⟩⟩ := hrel_ℓ
    · exact False.elim (hne_ℓ₁ hbad)
    · exact False.elim (hne_splits p_sp hp_sp heq)
    · subst heq_l
      exact hany h_loan v vh_l hlook_loan hlift

theorem SharedReborrowVal.canTakeImmBor_fresh_priv {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_f.canTakeImmBor = v.canTakeImmBor := by
  induction h with
  | lit l => rfl
  | borrowShr ℓ τ => rfl
  | sym hplain _ _ _ =>
    have hp : ∀ v : Val, v.isPlainVal = Bool.true → v.canTakeImmBor = Bool.true := by
      intro w hw; induction w <;> simp_all [Val.isPlainVal, Val.canTakeImmBor]
    exact (hp _ hplain).symm
  | left _ _ ih | right _ _ ih => simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih1 ih2 => simp [Val.canTakeImmBor, ih1, ih2]
  | loanShr_keep _ ih => simpa [Val.canTakeImmBor] using ih
  | loanShr_fresh _ ih => simpa [Val.canTakeImmBor] using ih
  | loanShr_split_keep _ ih => simpa [Val.canTakeImmBor] using ih
  | loanShr_split_fresh _ ih => simpa [Val.canTakeImmBor] using ih

theorem SharedReborrowVal.canTakeImmBor_keep_priv {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.canTakeImmBor = v.canTakeImmBor := by
  induction h with
  | lit l => rfl
  | borrowShr ℓ τ => rfl
  | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih1 ih2 => simp [Val.canTakeImmBor, ih1, ih2]
  | loanShr_keep _ ih => simpa [Val.canTakeImmBor] using ih
  | loanShr_fresh _ ih => simpa [Val.canTakeImmBor] using ih
  | loanShr_split_keep _ ih => simpa [Val.canTakeImmBor] using ih
  | loanShr_split_fresh _ ih => simpa [Val.canTakeImmBor] using ih

theorem SharedReborrowSyncFresh.canTakeImmBor {Ω : State}
    {v v_k v_f u_l u_f : Val} {splits : List (Loan × Loan)} {vh_f vh_l : ValHole}
    (hsync : SharedReborrowSyncFresh Ω v v_k v_f splits vh_f vh_l)
    (hl : v.lookup vh_l = some u_l) (hf : v_f.lookup vh_f = some u_f) :
    u_l.canTakeImmBor = u_f.canTakeImmBor := by
  induction hsync generalizing u_l u_f with
  | here hp =>
    simp only [Val.lookup] at hl hf
    injection hl with hl'; injection hf with hf'; subst hl' hf'
    exact hp.canTakeImmBor_fresh_priv.symm
  | left τ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hf
    exact ih hl hf
  | right τ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hf
    exact ih hl hf
  | fst _ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hf
    exact ih hl hf
  | snd _ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hf
    exact ih hl hf
  | loanShr_keep _ _ ih =>
    rw [Val.lookup_prepend_eq] at hl
    exact ih hl hf
  | loanShr_fresh _ ih =>
    rw [Val.lookup_prepend_eq] at hl hf
    exact ih hl hf
  | loanShr_split_keep _ ih =>
    rw [Val.lookup_prepend_eq] at hl hf
    exact ih hl hf
  | loanShr_split_fresh _ ih =>
    rw [Val.lookup_prepend_eq] at hl hf
    exact ih hl hf

theorem SharedReborrowSyncKeep.canTakeImmBor {Ω : State}
    {v v_k v_f u_l u_k : Val} {splits : List (Loan × Loan)} {vh_k vh_l : ValHole}
    (hsync : SharedReborrowSyncKeep Ω v v_k v_f splits vh_k vh_l)
    (hl : v.lookup vh_l = some u_l) (hk : v_k.lookup vh_k = some u_k) :
    u_l.canTakeImmBor = u_k.canTakeImmBor := by
  induction hsync generalizing u_l u_k with
  | here hp =>
    simp only [Val.lookup] at hl hk
    injection hl with hl'; injection hk with hk'; subst hl' hk'
    exact hp.canTakeImmBor_keep_priv.symm
  | sym hplain _ _ _ hlook =>
    rw [hlook] at hk; injection hk with hk'; subst hk'
    rw [hlook] at hl; injection hl with hl'; subst hl'
    rfl
  | left τ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hk
    exact ih hl hk
  | right τ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hk
    exact ih hl hk
  | fst _ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hk
    exact ih hl hk
  | snd _ _ ih =>
    rw [Val.lookup_prepend_eq] at hl hk
    exact ih hl hk
  | loanShr_keep _ ih =>
    rw [Val.lookup_prepend_eq] at hl hk
    exact ih hl hk
  | loanShr_fresh _ _ ih =>
    rw [Val.lookup_prepend_eq] at hl
    exact ih hl hk
  | loanShr_split_keep _ ih =>
    rw [Val.lookup_prepend_eq] at hl hk
    exact ih hl hk
  | loanShr_split_fresh _ ih =>
    rw [Val.lookup_prepend_eq] at hl hk
    exact ih hl hk

/-- **TODO** (`reborrowSharedBorrow`, see `AI/shared_borrow_preserves_plan.md`): requires lifting
`imm` resolutions and `SharedLoanStep` through `SharedReborrowVal` (the right-hand loan contents
`v_keep` / `v_fresh` differ from the left-hand `v` by moved inner `.loanShr` wrappers and by
symbolic coarsening), so neither `sharedBorrow_reduce_to_loanShr` nor
`finish_sharedBorrow_loanShr_pair` (both assume identical loan contents) apply directly. -/
theorem sharedBorrow_reborrowSharedBorrow
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {p : Place} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hres_r : ResolvePlace
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
      .imm p h_r)
    (hlook_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).lookup h_r
      = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).update h_r v'_r
      = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hstep := immStepRel_reborrowSharedBorrow (absId := absId) (regions := regions) hloan hpart hfreshLoan hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits
  have hrel := StateRel.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  refine sharedBorrow_reduce_to_loanShr_rel hΩ_l hrel hstep hres_r hlook_r himm_r hloan_r hupd_r ?_
  intro p₀ h₀_r ℓ_b w_r vh heq_hr hlook₀_r hlook_vh horigin
  by_cases h_pos : (h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId
  · have hpos := h_pos.1
    have hnotNew := h_pos.2
    have hnotStep := ValHole.not_endsWithLoanShr_of_lookup_resolvePlace (hrel.preserves_wf hΩ_l) heq_hr hres_r hlook_r
    obtain ⟨w_l, v_l, hlook₀_l, _hlook_hr_l, hlook_vh_l, _, _, himm_v, _, hsub⟩ :=
      reborrowSB_pos_pathLift hloan hpart hupd hrew hrewSplits heq_hr hpos hnotNew hlook₀_r hlook_vh
    have hlift : Val.PathLift w_l w_r vh vh := Val.PathLift.of_hsub_of_not_loanShr hlook_vh hnotStep hsub
    have himm_l : v_l.canTakeImmBor = Bool.true := by rwa [himm_v]
    have ⟨hres_l, hlook_l⟩ :=
      sharedBorrow_pos_resolve_and_lookup_priv hlook₀_l heq_hr hlook_vh_l hlift hfreshLoan hfreshSplits horigin
    exact sharedBorrow_reborrowSharedBorrow_outside_priv hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hlook_r himm_r hloan_r hupd_r hpos hnotNew hres_l hlook_l himm_l
  · exact sharedBorrow_reborrowSharedBorrow_inside (r₀ := .id (.var p₀.rootVar))
      (fun hpl hlook hnot => hpl.to_pathLift hlook hnot)
      hΩ_l hloan hpart hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr h_pos hlook₀_r hlook_vh horigin

/-- **TODO** (`reborrowSharedLoan`): symmetric to `sharedBorrow_reborrowSharedBorrow` across
`RewriteBorrowShrRes` with `v_fresh` at `h_loan` and `v_keep` in slot 1 of the new abstraction. -/
theorem sharedBorrow_reborrowSharedLoan
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {p : Place} {h_loan h_r : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {v v_keep v_fresh v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    (hΩ_l : Ω_l.WF)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hres_r : ResolvePlace
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      .imm p h_r)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h_r
      = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h_r v'_r
      = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  have hstep := immStepRel_reborrowSharedLoan (absId := absId) (regions := regions) hlook hpart hfreshLoan hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits
  have hrel := StateRel.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  refine sharedBorrow_reduce_to_loanShr_rel hΩ_l hrel hstep hres_r hlook_r himm_r hloan_r hupd_r ?_
  intro p₀ h₀_r ℓ_b w_r vh heq_hr hlook₀_r hlook_vh horigin
  by_cases h_pos : (h_loan.Disjoint h_r ∨ (h_r.IsPrefixOf h_loan ∧ h_r ≠ h_loan)) ∧ h_r.absId? ≠ some absId
  · have hpos := h_pos.1
    have hnotNew := h_pos.2
    have hnotStep := ValHole.not_endsWithLoanShr_of_lookup_resolvePlace (hrel.preserves_wf hΩ_l) heq_hr hres_r hlook_r
    obtain ⟨w_l, v_l, hlook₀_l, _hlook_hr_l, hlook_vh_l, _, _, himm_v, _, hsub⟩ :=
      reborrowSL_pos_pathLift hlook hpart hupd hrew hrewSplits heq_hr hpos hnotNew hlook₀_r hlook_vh
    have hlift : Val.PathLift w_l w_r vh vh := Val.PathLift.of_hsub_of_not_loanShr hlook_vh hnotStep hsub
    have himm_l : v_l.canTakeImmBor = Bool.true := by rwa [himm_v]
    have ⟨hres_l, hlook_l⟩ :=
      sharedBorrow_pos_resolve_and_lookup_priv hlook₀_l heq_hr hlook_vh_l hlift hfreshLoan hfreshSplits horigin
    exact sharedBorrow_reborrowSharedLoan_outside_priv hΩ_l hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hlook_r himm_r hloan_r hupd_r hpos hnotNew hres_l hlook_l himm_l
  · exact sharedBorrow_reborrowSharedLoan_inside (r₀ := .id (.var p₀.rootVar))
      (fun hpl hlook hnot => hpl.to_pathLift hlook hnot)
      hΩ_l hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hres_r hlook_r hloan_r hupd_r heq_hr h_pos hlook₀_r hlook_vh horigin

theorem sharedBorrow_preserves_holds
    {Ω_l Ω_r Ω'_r : State} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep Ω_l v_l v'_l ℓ_l ∧
      Ω_l.update h_l v'_l = some Ω'_l ∧
      ValStateRel (.borrowShr ℓ_l v_l.ty) Ω'_l (.borrowShr ℓ_r v_r.ty) Ω'_r := by
  refine sharedBorrow_preserves_base_priv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hΩ_l hrel hres_r hlook_r himm_r hloan_r hupd_r
  · intro Ω_a u v As hΩ_a hlook htoAbs hnodup hfresh _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_toAbs hΩ_a hlook htoAbs hnodup hfresh hres_b hlook_b himm_b hloan_b hupd_b
  · intro Ω_a A₀ A₁ A hΩ_a hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
      _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_mergeAbs hΩ_a hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
      hres_b hlook_b himm_b hloan_b hupd_b
  · intro Ω_a Ω_b h v ℓ hΩ_a hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_freshSharedLoan hΩ_a
      ((StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hΩ_a)
      hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hres_b hlook_b himm_b hloan_b hupd_b
  · intro Ω_a Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hΩ_a hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_reborrowSharedLoan hΩ_a hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hres_b hlook_b himm_b hloan_b hupd_b
  · intro Ω_a Ω_b h ℓ v hΩ_a hinAbs hlook hnoBor hupd hfreshLoan huniq _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_absEndSharedLoan hΩ_a
      ((StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hΩ_a)
      hinAbs hlook hnoBor hupd hfreshLoan huniq hres_b hlook_b himm_b hloan_b hupd_b
  · intro Ω_a Ω₁ Ω₂ Ω_b h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hΩ_a hloan hpart hfreshLoan hfreshAbs hupd
      hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_reborrowSharedBorrow hΩ_a hloan hpart hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hres_b hlook_b himm_b hloan_b hupd_b
  · intro Ω_a A v₀ v₁ pre suf hΩ_a hA hvals hplain₀ hplain₁ huniq _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_absDeconstructPair hΩ_a hA hvals hplain₀ hplain₁ huniq hres_b hlook_b himm_b hloan_b hupd_b
  · intro Ω_a A w v τ pre suf hΩ_a hA hw hvals hplain huniq _ _ _ _ _ hres_b hlook_b himm_b hloan_b hupd_b
    exact sharedBorrow_absDeconstructSum hΩ_a hA hw hvals hplain huniq hres_b hlook_b himm_b hloan_b hupd_b

end LeanDev.LLBCSharp
