import LeanDev.LLBCSharp.SubstAndFrame.IdSubst

/-!
# Lemmas D.1 & D.2 — Preservation of `StateRel`, Reorganization, and Evaluation under `IdSubst`
-/

namespace LeanDev.LLBCSharp

/-! ## Part 2: Lemmas D.1 & D.2 — Preservation of `StateRel`, Reorganization, and Evaluation under `IdSubst` -/

@[simp]
theorem Val.isBot_applySubst (sub : IdSubst) (v : Val) :
    (v.applySubst sub).isBot = v.isBot := by
  cases v <;> rfl

theorem Hole.applySubst_ne_id (sub : IdSubst) {h : Hole} (hne : ∀ id, h ≠ .id id) :
    ∀ id', h.applySubst sub ≠ .id id' := by
  intro id' heq
  cases h with
  | id i => exact hne i rfl
  | abs _ _ | step _ _ => cases heq

theorem flatMap_vals_map_applySubst (sub : IdSubst) (As : List RegionAbs) :
    (As.map (RegionAbs.applySubst sub)).flatMap RegionAbs.vals =
      (As.flatMap RegionAbs.vals).map (Val.applySubst sub) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp [List.map_append, ih]

theorem ToAbs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ToAbs (v.applySubst sub) (As.map (RegionAbs.applySubst sub)) := by
  induction h with
  | empty hplain =>
    exact ToAbs.empty (by simpa using hplain)
  | plain absId regions hplain =>
    exact ToAbs.plain (sub.absId absId) regions (by simpa using hplain)
  | sumLeft _ ih =>
    exact ToAbs.sumLeft ih
  | sumRight _ ih =>
    exact ToAbs.sumRight ih
  | pair _ _ hdisj ih_l ih_r =>
    rw [List.map_append]
    refine ToAbs.pair ih_l ih_r ?_
    intro id' hid_l hid_r
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hid_l hid_r
    obtain ⟨A_l, hA_l, rfl⟩ := hid_l
    obtain ⟨A_r, hA_r, heq⟩ := hid_r
    have hEqId : A_l.absId = A_r.absId := hinj.absId heq.symm
    exact hdisj A_l.absId (List.mem_map_of_mem hA_l) (hEqId ▸ List.mem_map_of_mem hA_r)
  | sharedBorrow absId regions ℓ τ =>
    exact ToAbs.sharedBorrow (sub.absId absId) regions (sub.loan ℓ) τ
  | sharedLoan absId regions ℓ v₀ =>
    exact ToAbs.sharedLoan (sub.absId absId) regions (sub.loan ℓ) (v₀.applySubst sub)
  | mutLoan absId regions ℓ τ =>
    exact ToAbs.mutLoan (sub.absId absId) regions (sub.loan ℓ) τ
  | @mutBorrow ℓ v₀ As₀ absId regions τ hnoBorBot _ hnotMem hsize hty ih =>
    simp only [List.map_cons, List.map_nil, Val.applySubst, RegionAbs.applySubst,
      ← flatMap_vals_map_applySubst]
    refine ToAbs.mutBorrow (sub.absId absId) regions (by simpa using hnoBorBot) ih ?_
      (by simpa using hsize) (by simp [hty])
    intro hmem
    simp only [List.map_map, List.mem_map, Function.comp_apply, RegionAbs.applySubst_absId] at hmem
    obtain ⟨A, hA, heq⟩ := hmem
    exact hnotMem (hinj.absId heq ▸ List.mem_map_of_mem hA)

theorem MergeAbs.applySubst (sub : IdSubst)
    {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) :
    MergeAbs (A₀.applySubst sub) (A₁.applySubst sub) (A.applySubst sub) := by
  induction h with
  | union A₀ A₁ absId =>
    have hmerge := MergeAbs.union (A₀.applySubst sub) (A₁.applySubst sub) (sub.absId absId)
    simpa [RegionAbs.applySubst, List.map_append] using hmerge
  | @mutCancel A₀ A₁ A ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    have hvals₀' : (A₀.applySubst sub).vals =
        pre₀.map (Val.applySubst sub) ++ [.loanMut (sub.loan ℓ) τ] ++ suf₀.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₀, List.map_append, Val.applySubst]
    have hvals₁' : (A₁.applySubst sub).vals =
        pre₁.map (Val.applySubst sub) ++ [.borrowMut (sub.loan ℓ) (.ignored τ)] ++ suf₁.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₁, List.map_append, Val.applySubst]
    refine MergeAbs.mutCancel hvals₀' hvals₁' ?_
    simpa [RegionAbs.applySubst, List.map_append] using ih
  | @sharedCancel A₀ A₁ A ℓ τ v pre₁ suf₁ hloan hvals₁ _ ih =>
    have hloan' : .loanShr (sub.loan ℓ) (v.applySubst sub) ∈ (A₀.applySubst sub).vals := by
      simp only [RegionAbs.applySubst_vals, List.mem_map]
      exact ⟨.loanShr ℓ v, hloan, rfl⟩
    have hvals₁' : (A₁.applySubst sub).vals =
        pre₁.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ] ++ suf₁.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals₁, List.map_append, Val.applySubst]
    refine MergeAbs.sharedCancel hloan' hvals₁' ?_
    simpa [RegionAbs.applySubst, List.map_append] using ih

/-- **Lemma D.1 (`StateRel.applySubst`)**:
    For any injective identifier substitution `sub`, if `Ω_l ≤ Ω_r`, then
    `Ω_l.applySubst sub ≤ Ω_r.applySubst sub`. -/
theorem StateRel.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_l Ω_r : State} (hrel : StateRel Ω_l Ω_r) :
    StateRel (Ω_l.applySubst sub) (Ω_r.applySubst sub) := by
  induction hrel with
  | refl Ω =>
    exact StateRel.refl (Ω.applySubst sub)
  | trans _ _ ih₁ ih₂ =>
    exact StateRel.trans ih₁ ih₂
  | @toSymbolic Ω_l Ω_r h v σ τ hlook hplain hfresh hupd hsize hty huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    exact StateRel.toSymbolic hlook' (by simpa using hplain) (hfresh.applySubst hinj)
      hupd' (by simpa using hsize) (by simp [hty])
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @moveValue Ω_l Ω₁ h v u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.moveValue hlook' (by simpa using hnoOuter)
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      hupd' hfresh' (by simpa using hsize) (by simpa using hnotBot) (by simpa using hty)
  | @toAbs Ω_l u v As hlook htoAbs _ hfresh =>
    have hlook' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = some (v.applySubst sub) := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hlook] using happ
    have htoAbs' := htoAbs.applySubst hinj
    have hfresh' : ∀ A' ∈ As.map (RegionAbs.applySubst sub), (Ω_l.applySubst sub).FreshAbsId A'.absId := by
      intro A' hA'
      rw [List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      exact (hfresh A hA).applySubst hinj
    rw [State.applySubst_pushAbsList, State.applySubst_erase hinj]
    exact StateRel.toAbs hlook' htoAbs' htoAbs'.nodup_absId hfresh'
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hA₀' : (Ω_l.applySubst sub).findAbs? (A₀.applySubst sub).absId = some (A₀.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA₀]
    have hA₁' : (Ω_l.applySubst sub).findAbs? (A₁.applySubst sub).absId = some (A₁.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA₁]
    have hne' : (A₀.applySubst sub).absId ≠ (A₁.applySubst sub).absId :=
      fun h => hne (hinj.absId h)
    have huniq₀' : (Ω_l.applySubst sub).UniqueAbsAt (A₀.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A₀.absId).mpr huniq₀
    have huniq₁' : (Ω_l.applySubst sub).UniqueAbsAt (A₁.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A₁.absId).mpr huniq₁
    have hfreshAbs' :
        (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshAbsId
          (A.applySubst sub).absId := by
      have hf := hfreshAbs.applySubst hinj
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hf
    have hnoDupShr' : ∀ ℓ' : Loan,
        (A₁.applySubst sub).containsBorrowShrRes ℓ' = Bool.true →
        (A.applySubst sub).containsBorrowShrRes ℓ' = Bool.false →
          ¬ (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).containsLoanShr ℓ' := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hb₁⟩ := RegionAbs.containsBorrowShrRes_of_applySubst h₁
      rw [RegionAbs.containsBorrowShrRes_applySubst hinj.loan] at h₂
      have hno := State.not_containsLoanShr_applySubst hinj (hnoDupShr ℓ hb₁ h₂)
      simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hno
    have hnoDupMut' : ∀ ℓ' : Loan,
        (A₀.applySubst sub).containsLoanMut ℓ' = Bool.true →
        (A.applySubst sub).containsLoanMut ℓ' = Bool.false →
          (((Ω_l.applySubst sub).removeAbs (A₀.applySubst sub).absId).removeAbs (A₁.applySubst sub).absId).FreshLoan ℓ' ∧
          (A.applySubst sub).containsLoan ℓ' = Bool.false := by
      intro ℓ' h₁ h₂
      obtain ⟨ℓ, rfl, hlm₀⟩ := RegionAbs.containsLoanMut_of_applySubst h₁
      rw [RegionAbs.containsLoanMut_applySubst hinj.loan] at h₂
      obtain ⟨hf, hA⟩ := hnoDupMut ℓ hlm₀ h₂
      refine ⟨?_, ?_⟩
      · have hf' := hf.applySubst hinj
        simpa [RegionAbs.applySubst_absId, State.applySubst_removeAbs hinj.absId] using hf'
      · rwa [RegionAbs.containsLoan_applySubst hinj.loan]
    rw [State.applySubst_pushAbs, State.applySubst_removeAbs hinj.absId,
      State.applySubst_removeAbs hinj.absId]
    exact StateRel.mergeAbs hA₀' hA₁' hne' (hmerge.applySubst sub)
      huniq₀' huniq₁' hfreshAbs' hnoDupShr' hnoDupMut'
  | @clearAbs Ω_l A hA hempty huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hempty' : (A.applySubst sub).vals = [] := by
      simp [RegionAbs.applySubst, hempty]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId]
    exact StateRel.clearAbs hA' hempty' huniq'
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.freshMutLoan hlook' (hfreshLoan.applySubst hinj) hupd' hfreshAnon'
      (by simpa using hsize) (by simpa using hnotInShr) (by simpa using hnotInAbs)
      (by simpa using hty)
  | @freshSharedLoan Ω_l Ω_r h v ℓ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) = some (v.applySubst sub) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnotLoanShr' : ∀ ℓ₀ w, v.applySubst sub ≠ .loanShr ℓ₀ w := by
      intro ℓ₀ w heq; cases v <;> simp [Val.applySubst] at heq; exact hnotLoanShr _ _ rfl
    have hnotStepShr' : ∀ h', h.applySubst sub ≠ .step h' .loanShr := by
      intro h' heq
      cases h with
      | id _ | abs _ _ => cases heq
      | step h₀ δ => cases δ <;> simp [Hole.applySubst] at heq; exact hnotStepShr h₀ rfl
    exact StateRel.freshSharedLoan hlook' (hfreshLoan.applySubst hinj) hupd' hnotLoanShr'
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq) hnotStepShr' (by simpa using hcan)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.borrowMut (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hfreshAnon' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.reborrowMutBorrow hlook' (hfreshLoan.applySubst hinj) hupd' hfreshAnon'
      (by simpa using hsize) ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq) (by simpa using hty)
  | @freshSharedBorrow Ω_l h ℓ v u τ hlook hfreshAnon hty =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hfreshAnon' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.freshSharedBorrow hlook' hfreshAnon' (by simpa using hty)
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hlook' : (Ω_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnoMut' : Ω₁.applySubst sub = Ω₂.applySubst sub ∨
        (¬ (Ω₂.applySubst sub).containsBorrowShrRes (sub.loan ℓ₀) →
          (Ω₂.applySubst sub).FreshLoan (sub.loan ℓ₀)) := by
      rcases hnoMut with rfl | hfn
      · left; rfl
      · right
        intro hnoBor'
        exact (hfn (fun hb => hnoBor' ((Ω₂.containsBorrowShrRes_applySubst_iff hinj ℓ₀).mpr hb))).applySubst hinj
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (Ω_l.applySubst sub).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁,
        State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    have hfreshSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_l.applySubst sub).FreshLoan p.2 := by
      intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact (hfreshSplits p₀ hp₀).applySubst hinj
    have hneSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp heq
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact hneSplits p₀ hp₀ (hinj.loan heq)
    have hnodupSplits' : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hmap : (splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd = (splits.map Prod.snd).map sub.loan := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    have hrewSplits' := hrewSplits.applySubst hinj
    rw [State.applySubst_pushAbs]
    have hstep := StateRel.reborrowSharedLoan (absId := sub.absId absId) (regions := regions)
      hlook' (hpart.applySubst hinj)
      (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj)
      hupd' (State.not_containsLoanShr_applySubst hinj hnoLoanShr) (hrew.applySubst hinj)
      hnoMut' hnodupInner' huniqInner' ((Hole.uniqueAbsIn_applySubst hinj h_loan Ω_l).mpr huniq)
      hfreshSplits' hneSplits' hnodupSplits' hrewSplits'
    simpa [RegionAbs.applySubst, Val.applySubst] using hstep
  | @absEndSharedLoan Ω_l Ω_r h ℓ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hlook' : (Ω_l.applySubst sub).lookup (h.applySubst sub) =
        some (.loanShr (sub.loan ℓ) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hlook]; rfl
    have hupd' := State.update_applySubst hinj hupd
    exact StateRel.absEndSharedLoan (by simpa using hinAbs) hlook'
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor) hupd'
      (hfreshLoan.applySubst hinj) ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals hloan huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.borrowShr (sub.loan ℓ) τ₁, .borrowShr (sub.loan ℓ) τ₂] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    have hloan' : ∃ h_l' v_l', (Ω_l.applySubst sub).lookup h_l' = some (.loanShr (sub.loan ℓ) v_l') :=
      ⟨h_l.applySubst sub, v_l.applySubst sub, State.lookup_applySubst_of_eq hinj hlook_l⟩
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absEndDupSharedBorrow hA' hvals' hloan' huniq'
    simpa [List.map_append, Val.applySubst] using hstep
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hloan' : (Ω_l.applySubst sub).lookup (h_loan.applySubst sub) =
        some (.loanShr (sub.loan ℓ₀) (v.applySubst sub)) := by
      rw [State.lookup_applySubst hinj, hloan]; rfl
    have hupd' := State.update_applySubst hinj hupd
    have hnodupInner' : (v.applySubst sub).allLoansShr.Nodup := by
      rw [Val.allLoansShr_applySubst]
      exact nodup_map_of_injective hinj.loan hnodupInner
    have huniqInner' : ∀ Ω_c', (Ω_l.applySubst sub).update (h_loan.applySubst sub) (.lit .unit) = some Ω_c' →
        ∀ ℓ' ∈ (v.applySubst sub).allLoansShr,
          ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ' := by
      intro Ω_c' hupd_c' ℓ' hmem'
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan (.lit .unit)
      have hupd_c_sub := State.update_applySubst hinj hupd_c
      simp only [Val.applySubst] at hupd_c_sub
      rw [hupd_c_sub] at hupd_c'
      injection hupd_c' with hEq
      subst hEq
      rw [Val.allLoansShr_applySubst, List.mem_map] at hmem'
      obtain ⟨ℓ_in, hmem_in, rfl⟩ := hmem'
      obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ_in hmem_in
      exact ⟨State.not_containsLoanShr_applySubst hinj h₁,
        State.not_containsLoanMut_applySubst hinj h₂,
        State.not_containsBorrowMut_applySubst hinj h₃⟩
    have hfreshSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        (Ω_l.applySubst sub).FreshLoan p.2 := by
      intro p hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact (hfreshSplits p₀ hp₀).applySubst hinj
    have hneSplits' : ∀ p ∈ splits.map (fun p => (sub.loan p.1, sub.loan p.2)),
        p.2 ≠ sub.loan ℓ₁ := by
      intro p hp heq
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact hneSplits p₀ hp₀ (hinj.loan heq)
    have hnodupSplits' : ((splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd).Nodup := by
      have hmap : (splits.map (fun p => (sub.loan p.1, sub.loan p.2))).map Prod.snd = (splits.map Prod.snd).map sub.loan := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact nodup_map_of_injective hinj.loan hnodupSplits
    have hrewSplits' := hrewSplits.applySubst hinj
    rw [State.applySubst_pushAbs]
    have hstep := StateRel.reborrowSharedBorrow (absId := sub.absId absId) (regions := regions)
      hloan' (hpart.applySubst hinj)
      (hfreshLoan.applySubst hinj) (hfreshAbs.applySubst hinj) hupd' (hrew.applySubst hinj)
      hnodupInner' huniqInner' ((Hole.uniqueAbsIn_applySubst hinj h_loan Ω_l).mpr huniq)
      hfreshSplits' hneSplits' hnodupSplits' hrewSplits'
    simpa [RegionAbs.applySubst, Val.applySubst] using hstep
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [v.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absClearValue hA' (by simpa using hplain) hvals' huniq'
    simpa [List.map_append] using hstep
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [.pair (v₀.applySubst sub) (v₁.applySubst sub)] ++
          suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append, Val.applySubst]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absDeconstructPair hA' hvals'
      (by simpa using hplain₀) (by simpa using hplain₁) huniq'
    simpa [List.map_append] using hstep
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals hplain huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hw' : w.applySubst sub = .left (v.applySubst sub) τ ∨
        w.applySubst sub = .right (v.applySubst sub) τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hvals' : (A.applySubst sub).vals =
        pre.map (Val.applySubst sub) ++ [w.applySubst sub] ++ suf.map (Val.applySubst sub) := by
      simp [RegionAbs.applySubst, hvals, List.map_append]
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    have hstep := StateRel.absDeconstructSum hA' hw' hvals' (by simpa using hplain) huniq'
    simpa [List.map_append] using hstep
  | @anonValue Ω_l u v hfreshAnon hclear =>
    have hfreshAnon' : (Ω_l.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω_l.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj]
    exact StateRel.anonValue hfreshAnon' (by simpa using hclear)
  | @absPerm Ω_l A vals' hA hperm huniq =>
    have hA' : (Ω_l.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hperm' : (A.applySubst sub).vals.Perm (vals'.map (Val.applySubst sub)) :=
      hperm.map (Val.applySubst sub)
    have huniq' : (Ω_l.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω_l A.absId).mpr huniq
    rw [State.applySubst_updateAbsVals hinj.absId]
    exact StateRel.absPerm hA' hperm' huniq'
  | @substLoan Ω_l ℓ_new ℓ_old hfresh hvalid =>
    rw [← State.substLoan_applySubst hinj]
    exact StateRel.substLoan (hfresh.applySubst hinj) (hvalid.applySubst hinj)
  | @botCongr Ω_l Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    exact StateRel.botCongr (State.lookup_applySubst_of_eq hinj hlook)
      (State.update_applySubst hinj hupd) hty
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hv' : (v₁.applySubst sub = .borrowShr (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowShr (sub.loan ℓ) τ₂) ∨
        (v₁.applySubst sub = .borrowRes (sub.loan ℓ) τ₁ ∧
          v₂.applySubst sub = .borrowRes (sub.loan ℓ) τ₂) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    exact StateRel.borrowCongr hv' (State.lookup_applySubst_of_eq hinj hlook)
      (State.update_applySubst hinj hupd) hty
      ((Hole.uniqueAbsIn_applySubst hinj h Ω_l).mpr huniq)

/-! ### Lemma D.2: Place Resolution, Read, Copy, Operand/Rvalue Evaluation, and Reorganization under `IdSubst` -/

theorem State.inDom_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (x : Var) :
    (Ω.applySubst sub).inDom (sub.var x) ↔ Ω.inDom x := by
  simp only [State.inDom]
  have happ := Ω.applySubst_apply hinj (.var x)
  simp only [IdSubst.applyIdent_var] at happ
  rw [happ, Option.isSome_map]

theorem ResolvePlace.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub) := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    (fun k p h _ => ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base ((Ω.inDom_applySubst hinj _).mpr hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_applySubst_of_eq hinj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hfst)
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_applySubst_of_eq hinj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_applySubst_of_eq hinj hlook) (State.lookup_applySubst_of_eq hinj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_applySubst_of_eq hinj hlook)

theorem ResolvePlaceIn.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) :
    ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub) := by
  refine @ResolvePlaceIn.rec Ω
    (fun k p h _ => ResolvePlace (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    (fun k p h _ => ResolvePlaceIn (Ω.applySubst sub) k (p.renameVars sub.var) (h.applySubst sub))
    ?base ?projPairFst ?projPairSnd ?projSumLeft ?projSumRight ?derefMutBorrow ?derefSharedBorrow
    ?sub ?sharedLoan k p h hres
  case base =>
    intro k x τ hdom
    exact ResolvePlace.base ((Ω.inDom_applySubst hinj _).mpr hdom)
  case projPairFst =>
    intro k p h v₀ v₁ _ hlook ih
    exact ResolvePlace.projPairFst ih (State.lookup_applySubst_of_eq hinj hlook)
  case projPairSnd =>
    intro k p h v₀ v₁ _ hlook hfst ih
    exact ResolvePlace.projPairSnd ih (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hfst)
  case projSumLeft =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumLeft ih (State.lookup_applySubst_of_eq hinj hlook)
  case projSumRight =>
    intro k p h v τ _ hlook ih
    exact ResolvePlace.projSumRight ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefMutBorrow =>
    intro k p h ℓ v hk _ hlook ih
    exact ResolvePlace.derefMutBorrow hk ih (State.lookup_applySubst_of_eq hinj hlook)
  case derefSharedBorrow =>
    intro p h h_loan ℓ τ_b v _ hlook hloan ih
    exact ResolvePlace.derefSharedBorrow ih
      (State.lookup_applySubst_of_eq hinj hlook) (State.lookup_applySubst_of_eq hinj hloan)
  case sub =>
    intro k p h _ ih
    exact ResolvePlaceIn.sub ih
  case sharedLoan =>
    intro p h ℓ v _ hlook ih
    exact ResolvePlaceIn.sharedLoan ih (State.lookup_applySubst_of_eq hinj hlook)

theorem ResolvePlace.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) :
    ResolvePlace (Ω.applySubst sub) k p (h.applySubst sub) := by
  have h' := hres.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem ReadPlace.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.applySubst sub) k (p.renameVars sub.var) (v.applySubst sub) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  exact ReadPlace.mk (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hsize)

theorem ReadPlace.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace Ω k p v) :
    ReadPlace (Ω.applySubst sub) k p (v.applySubst sub) := by
  have h' := hread.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem CopyVal.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') :
    CopyVal m (Ω.applySubst sub) (v.applySubst sub) (v'.applySubst sub) := by
  induction hcopy with
  | scalar l => exact CopyVal.scalar l
  | sharedBorrow ℓ τ => exact CopyVal.sharedBorrow (sub.loan ℓ) τ
  | sharedLoan _ ih => exact CopyVal.sharedLoan ih
  | sumLeft _ ih => exact CopyVal.sumLeft ih
  | sumRight _ ih => exact CopyVal.sumRight ih
  | pair _ _ hdisj ih₀ ih₁ =>
    refine CopyVal.pair ih₀ ih₁ (fun σ' hv₀' => ?_)
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hv₀
  | sym hm hfresh => exact CopyVal.sym hm (hfresh.applySubst hinj)

theorem EvalOp.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    EvalOp m (Ω.applySubst sub) (op.renameVars sub.var) (v.applySubst sub) (Ω'.applySubst sub) := by
  induction heval with
  | @move Ω Ω' p h v hres hlook hvalid hupd hsize =>
    have hupd' := State.update_applySubst hinj hupd
    simp only [Val.applySubst, ← Place.ty_renameVars sub.var p] at hupd'
    exact EvalOp.move (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) hupd' (by simpa using hsize)
  | copy hread hcopy =>
    exact EvalOp.copy (hread.applySubst hinj) (hcopy.applySubst hinj)
  | const l =>
    exact EvalOp.const l
  | sumLeft _ ih =>
    exact EvalOp.sumLeft ih
  | sumRight _ ih =>
    exact EvalOp.sumRight ih
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ _ _ hdisj ih₀ ih₁ =>
    refine EvalOp.pair ih₀ ih₁ ?_
    intro σ' hv₀' hno'
    obtain ⟨σ, rfl, hv₀⟩ := Val.containsSym_of_applySubst hv₀'
    have hno : ∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false := by
      intro id w hid
      have happ : (Ω₁.applySubst sub) (sub.applyIdent id) = some (w.applySubst sub) := by
        simp [State.applySubst_apply hinj, hid]
      rw [← Val.containsSym_applySubst hinj.sym]
      exact hno' (sub.applyIdent id) (w.applySubst sub) happ
    rw [Val.containsSym_applySubst hinj.sym]
    exact hdisj σ hv₀ hno

theorem EvalOp.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    EvalOp m (Ω.applySubst sub) op (v.applySubst sub) (Ω'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Operand.renameVars_id] at h'

theorem SharedLoanStep.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {v v' : Val} {ℓ : Loan}
    (hstep : SharedLoanStep Ω v v' ℓ) :
    SharedLoanStep (Ω.applySubst sub) (v.applySubst sub) (v'.applySubst sub) (sub.loan ℓ) := by
  rcases hstep with ⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩
  · exact Or.inl ⟨v''.applySubst sub, rfl, rfl⟩
  · refine Or.inr ⟨?_, hfresh.applySubst hinj, rfl⟩
    intro ℓ₀ v'' heq
    cases v <;> simp [Val.applySubst] at heq
    rename_i ℓ₁ w
    exact hne ℓ₁ w rfl

theorem EvalRval.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω rv v Ω') :
    EvalRval m (Ω.applySubst sub) (rv.renameVars sub.var) (v.applySubst sub) (Ω'.applySubst sub) := by
  induction heval with
  | op heval =>
    exact EvalRval.op (heval.applySubst hinj)
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    exact EvalRval.mutBorrow (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hfresh.applySubst hinj) (State.update_applySubst hinj hupd)
      (by simpa using hsize) (by rw [Val.applySubst_ty]; exact hty)
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    have hstep := EvalRval.sharedBorrow (m := m) (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
    simpa [Rval.renameVars, Val.applySubst] using hstep
  | reservedBorrow hres hlook hvalid hloan hupd =>
    have hstep := EvalRval.reservedBorrow (m := m) (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hvalid) (hloan.applySubst hinj) (State.update_applySubst hinj hupd)
    simpa [Rval.renameVars, Val.applySubst] using hstep
  | unOpNeg heval =>
    exact EvalRval.unOpNeg (heval.applySubst hinj)
  | unOpNot heval =>
    exact EvalRval.unOpNot (heval.applySubst hinj)
  | binOpAdd heval₀ heval₁ =>
    exact EvalRval.binOpAdd (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpSub heval₀ heval₁ =>
    exact EvalRval.binOpSub (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpMul heval₀ heval₁ =>
    exact EvalRval.binOpMul (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpLe heval₀ heval₁ =>
    exact EvalRval.binOpLe (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | binOpEq heval₀ heval₁ =>
    exact EvalRval.binOpEq (heval₀.applySubst hinj) (heval₁.applySubst hinj)
  | unOpNegSym hm heval hfresh =>
    exact EvalRval.unOpNegSym hm (heval.applySubst hinj) (hfresh.applySubst hinj)
  | unOpNotSym hm heval hfresh =>
    exact EvalRval.unOpNotSym hm (heval.applySubst hinj) (hfresh.applySubst hinj)
  | binOpArithSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpArithSym hm hbop (heval₀.applySubst hinj) (heval₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)
  | binOpCmpSym hm hbop heval₀ heval₁ hv₀ hv₁ hsym hfresh =>
    exact EvalRval.binOpCmpSym hm hbop (heval₀.applySubst hinj) (heval₁.applySubst hinj)
      (by simpa using hv₀) (by simpa using hv₁) (by simpa using hsym) (hfresh.applySubst hinj)

theorem EvalRval.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval m Ω rv v Ω') :
    EvalRval m (Ω.applySubst sub) rv (v.applySubst sub) (Ω'.applySubst sub) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Rval.renameVars_id] at h'

theorem ReleaseAbsVals.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') :
    ReleaseAbsVals (Ω.applySubst sub) (vs.map (Val.applySubst sub)) (Ω'.applySubst sub) := by
  induction hrel with
  | nil Ω =>
    exact ReleaseAbsVals.nil (Ω.applySubst sub)
  | plain hplain _ ih =>
    exact ReleaseAbsVals.plain (by simpa using hplain) ih
  | @sharedBorrow Ω Ω' ℓ τ vs u hfresh _ ih =>
    have hfresh' : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj] at ih
    exact ReleaseAbsVals.sharedBorrow hfresh' ih
  | @mutBorrow Ω Ω' ℓ v' vs u σ τ hfreshAnon hfreshSym _ hsize hty hv' ih =>
    have hfreshAnon' : (Ω.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω.applySubst_apply hinj (.unnamed u)
      simpa [hfreshAnon] using happ
    rw [State.applySubst_set hinj] at ih
    exact ReleaseAbsVals.mutBorrow hfreshAnon' (hfreshSym.applySubst hinj) ih
      (by simpa using hsize) (by simp [hty]) (by simpa using hv')

theorem Reorg.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State}
    (hreorg : Reorg m Ω Ω') :
    Reorg m (Ω.applySubst sub) (Ω'.applySubst sub) := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    exact Reorg.endMutBorrow (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hnotInBor)
      (by simpa using hnotInAbs) (by simpa using hvalid)
      (by simpa [Val.applySubst] using State.update_applySubst hinj hupd₁)
      (State.update_applySubst hinj hupd₂)
      (by simpa using hsize) (by simpa using hplain_abs)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
      (by simpa using hty)
  | @endSharedReservedBorrow Ω Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    have hv' : ∃ τ_b, v.applySubst sub = .borrowShr (sub.loan ℓ) τ_b ∨
        v.applySubst sub = .borrowRes (sub.loan ℓ) τ_b := by
      obtain ⟨τ_b, rfl | rfl⟩ := hv
      · exact ⟨τ_b, Or.inl rfl⟩
      · exact ⟨τ_b, Or.inr rfl⟩
    exact Reorg.endSharedReservedBorrow (State.lookup_applySubst_of_eq hinj hlook) hv'
      (by simpa using hnotInBor) (by simpa using hnotInAbs)
      (State.lookup_applySubst_of_eq hinj hloan)
      (by simpa [Val.applySubst] using State.update_applySubst hinj hupd)
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact Reorg.endSharedLoan (State.lookup_applySubst_of_eq hinj hlook)
      (State.not_containsBorrowShrRes_applySubst hinj hnoBor)
      (State.update_applySubst hinj hupd)
      (fun hin => (hfres_abs (by simpa using hin)).applySubst hinj)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    exact Reorg.activateReserved (State.lookup_applySubst_of_eq hinj hloan)
      (State.lookup_applySubst_of_eq hinj hbor) (by simpa using hloanNotAbs)
      (by simpa using hborNotAbs) (by simpa using hvalid) (by simpa using hnotInShr)
      (State.update_applySubst hinj hclear₁) (State.update_applySubst hinj hclear₂)
      (hnoLoan.applySubst hinj) (State.update_applySubst hinj hupd₁)
      (State.update_applySubst hinj hupd₂) (by simpa using hsize) (by simpa using hty)
  | @expandPair Ω Ω' h σ σ₀ σ₁ τ₀ τ₁ hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    have hne' : sub.sym σ₀ ≠ sub.sym σ₁ := fun heq => hne (hinj.sym heq)
    exact Reorg.expandPair hm (State.lookup_applySubst_of_eq hinj hlook)
      (hfresh₀.applySubst hinj) (hfresh₁.applySubst hinj) hne'
      (State.update_applySubst hinj hupd)
      ((Hole.uniqueAbsIn_applySubst hinj _ _).mpr huniq)
  | @endAbstraction Ω Ω' A hm hA hrel huniq =>
    have hA' : (Ω.applySubst sub).findAbs? (A.applySubst sub).absId = some (A.applySubst sub) := by
      simp [State.findAbs?_applySubst hinj.absId, hA]
    have hrel' := hrel.applySubst hinj
    have huniq' : (Ω.applySubst sub).UniqueAbsAt (A.applySubst sub).absId := by
      rw [RegionAbs.applySubst_absId]
      exact (State.uniqueAbsAt_applySubst hinj Ω A.absId).mpr huniq
    rw [State.applySubst_removeAbs hinj.absId] at hrel'
    exact Reorg.endAbstraction hm hA' hrel' huniq'
  | seq _ _ ih₁ ih₂ =>
    exact Reorg.seq ih₁ ih₂
  | none Ω =>
    exact Reorg.none (Ω.applySubst sub)

/-! ### Lemma D.2 (Continued): Statement Evaluation, Signature Projections, and `BorrowChecks` under `IdSubst` -/

theorem MatchBranch.applySubst (sub : IdSubst) {v : Val} {s₀ s₁ s : Stmt}
    (hbranch : MatchBranch v s₀ s₁ s) :
    MatchBranch (v.applySubst sub) (s₀.renameVars sub.var) (s₁.renameVars sub.var) (s.renameVars sub.var) := by
  rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
  · refine Or.inl ⟨v'.applySubst sub, τ₁, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl
  · refine Or.inr ⟨v'.applySubst sub, τ₀, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl

theorem MatchBranch.applySubst_idVar (sub : IdSubst) {v : Val} {s₀ s₁ s : Stmt}
    (hbranch : MatchBranch v s₀ s₁ s) :
    MatchBranch (v.applySubst sub) s₀ s₁ s := by
  rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
  · refine Or.inl ⟨v'.applySubst sub, τ₁, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl
  · refine Or.inr ⟨v'.applySubst sub, τ₀, ?_, rfl⟩
    rw [Val.stripLoans_applySubst, hstrip]
    rfl

theorem InitVars.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} {xs : List (Var × Ty)}
    (hinit : InitVars Ω xs Ω') :
    InitVars (Ω.applySubst sub) (xs.map (fun (x, τ) => (sub.var x, τ))) (Ω'.applySubst sub) := by
  induction hinit with
  | nil Ω =>
    exact InitVars.nil (Ω.applySubst sub)
  | @cons Ω Ω' x τ xs hfresh _ ih =>
    have hfresh' : (Ω.applySubst sub) (.var (sub.var x)) = none := by
      have happ := Ω.applySubst_apply hinj (.var x)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj] at ih
    exact InitVars.cons hfresh' ih

theorem InitVars.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {Ω Ω' : State} {xs : List (Var × Ty)}
    (hinit : InitVars Ω xs Ω') :
    InitVars (Ω.applySubst sub) xs (Ω'.applySubst sub) := by
  have h' := hinit.applySubst hinj
  have hmap : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hinit h'
    rw [hvar]
    induction xs with
    | nil => rfl
    | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  rwa [hmap] at h'

theorem PassArgs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgs m Ω xs ops Ω') :
    PassArgs m (Ω.applySubst sub)
      (xs.map (fun (x, τ) => (sub.var x, τ)))
      (ops.map (Operand.renameVars sub.var))
      (Ω'.applySubst sub) := by
  induction hpass with
  | nil Ω =>
    exact PassArgs.nil (Ω.applySubst sub)
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize hdisj ih =>
    have hfresh' : (Ω₁.applySubst sub) (.var (sub.var x)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.var x)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj] at ih
    have hdisj' : ∀ op' ∈ ops.map (Operand.renameVars sub.var), op'.mentionsVar (sub.var x) = Bool.false := by
      intro op' hop'
      obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp hop'
      rw [Operand.mentionsVar_renameVars_of_injective hinj.var]
      exact hdisj op₀ hop₀
    exact PassArgs.cons (hop.applySubst hinj) hfresh' ih (by simpa using hsize) hdisj'

theorem PassArgs.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hpass : PassArgs m Ω xs ops Ω') :
    PassArgs m (Ω.applySubst sub) xs ops (Ω'.applySubst sub) := by
  have h' := hpass.applySubst hinj
  have hmap₁ : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hpass h'
    rw [hvar]
    induction xs with
    | nil => rfl
    | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  have hmap₂ : ops.map (Operand.renameVars sub.var) = ops := by
    clear hpass h'
    have hid : (id : Var → Var) = (fun x => x) := rfl
    rw [hvar, hid]
    induction ops with
    | nil => rfl
    | cons op tl ih => rw [List.map_cons, Operand.renameVars_id op, ih]
  rwa [hmap₁, hmap₂] at h'

theorem DropVars.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hdrop : DropVars m Ω xs Ω') :
    DropVars m (Ω.applySubst sub) (xs.map (fun (x, τ) => (sub.var x, τ))) (Ω'.applySubst sub) := by
  induction hdrop with
  | nil Ω =>
    exact DropVars.nil (Ω.applySubst sub)
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    have hfresh' : (Ω₁.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₁.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_erase hinj, State.applySubst_set hinj] at ih
    exact DropVars.cons (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hoverwrite) (State.update_applySubst hinj hupd)
      hfresh' ih (by simpa using hsize_p)

theorem DropVars.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hdrop : DropVars m Ω xs Ω') :
    DropVars m (Ω.applySubst sub) xs (Ω'.applySubst sub) := by
  have h' := hdrop.applySubst hinj
  have hmap : xs.map (fun (x, τ) => (sub.var x, τ)) = xs := by
    clear hdrop h'
    rw [hvar]
    induction xs with
    | nil => rfl
    | cons p tl ih => rcases p with ⟨x, τ⟩; rw [List.map_cons, ih]; rfl
  rwa [hmap] at h'

theorem PopReturn.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn m Ω retVar retTy dest Ω') :
    PopReturn m (Ω.applySubst sub) (sub.var retVar) retTy (dest.renameVars sub.var) (Ω'.applySubst sub) := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    have hres' := hres.applySubst hinj
    have hlook' := State.lookup_applySubst_of_eq hinj hlook
    have hupd' := State.update_applySubst hinj hupd
    rw [State.applySubst_erase hinj] at hres' hlook' hupd'
    have hfresh' : (Ω₂.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω₂.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [State.applySubst_set hinj]
    exact PopReturn.mk (hmove.applySubst hinj) hres' hlook'
      (by simpa using hoverwrite) hupd' hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)
      (by simpa using hty_bor)

theorem PopReturn.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn m Ω retVar retTy dest Ω') :
    PopReturn m (Ω.applySubst sub) retVar retTy dest (Ω'.applySubst sub) := by
  have h' := hpop.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Place.renameVars_id] at h'

theorem EvalArgs.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {m : SymMode} {Ω Ω' : State} {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω') :
    EvalArgs m (Ω.applySubst sub)
      (ops.map (Operand.renameVars sub.var))
      (vs.map (Val.applySubst sub))
      (Ω'.applySubst sub) := by
  induction hargs with
  | nil Ω =>
    exact EvalArgs.nil (Ω.applySubst sub)
  | cons hhead _ ih =>
    exact EvalArgs.cons (hhead.applySubst hinj) ih

/-- Apply an identifier substitution `sub` to a `StepResult`. -/
def StepResult.applySubst (sub : IdSubst) : StepResult → StepResult
  | .done r Ω => .done r (Ω.applySubst sub)
  | .div => .div

@[simp]
theorem StepResult.applySubst_done (sub : IdSubst) (r : Outcome) (Ω : State) :
    (StepResult.done r Ω).applySubst sub = .done r (Ω.applySubst sub) := rfl

@[simp]
theorem StepResult.applySubst_div (sub : IdSubst) :
    StepResult.div.applySubst sub = .div := rfl

theorem State.freshVarShift_applySubst_of_var_id {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) (Ω : State) :
    (Ω.applySubst sub).freshVarShift = Ω.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  have hdom := Ω.inDom_applySubst hinj x
  simp only [State.inDom, hvar, id_eq] at hdom
  exact hdom

/-- **Lemma D.2 (Step-Indexed Statement Evaluation)**:
    If `sub` is injective and preserves named program variables (`sub.var = id`),
    then `Ω ⊢_m s ⇝^n res` implies `sub(Ω) ⊢_m s ⇝^n sub(res)`. -/
theorem StepEvalStmt.applySubst {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {m : SymMode} {prog : Prog} {n : Nat}
    {Ω : State} {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt m prog n Ω s res) :
    StepEvalStmt m prog n (Ω.applySubst sub) s (res.applySubst sub) := by
  induction heval with
  | zero Ω s =>
    exact StepEvalStmt.zero (Ω.applySubst sub) s
  | reorg hreorg _ ih =>
    exact StepEvalStmt.reorg (hreorg.applySubst hinj) ih
  | postReorg _ hreorg ih =>
    exact StepEvalStmt.postReorg ih (hreorg.applySubst hinj)
  | skip n Ω =>
    exact StepEvalStmt.skip n (Ω.applySubst sub)
  | seqUnit _ _ ih₀ ih₁ =>
    exact StepEvalStmt.seqUnit ih₀ ih₁
  | seqPropagate hr _ ih₀ =>
    exact StepEvalStmt.seqPropagate hr ih₀
  | seqDiv _ ih₀ =>
    exact StepEvalStmt.seqDiv ih₀
  | ifTrue hcond _ ih =>
    exact StepEvalStmt.ifTrue (hcond.applySubst_idVar hinj hvar) ih
  | ifFalse hcond _ ih =>
    exact StepEvalStmt.ifFalse (hcond.applySubst_idVar hinj hvar) ih
  | matchSum hread hbranch _ ih =>
    exact StepEvalStmt.matchSum (hread.applySubst_idVar hinj hvar) (hbranch.applySubst_idVar sub) ih
  | output hread hcopy =>
    exact StepEvalStmt.output (hread.applySubst_idVar hinj hvar) (hcopy.applySubst hinj)
  | @assign n Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v hty_bor =>
    have hfresh' : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    rw [StepResult.applySubst_done, State.applySubst_set hinj]
    exact StepEvalStmt.assign (hrv.applySubst_idVar hinj hvar) (hres.applySubst_idVar hinj hvar)
      (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hoverwrite)
      (State.update_applySubst hinj hupd) hfresh'
      (by simpa using hsize_p) (by simpa using hsize_v) (by simpa using hty_bor)
  | ret n Ω =>
    exact StepEvalStmt.ret n (Ω.applySubst sub)
  | panic n Ω =>
    exact StepEvalStmt.panic n (Ω.applySubst sub)
  | brk n Ω i =>
    exact StepEvalStmt.brk n (Ω.applySubst sub) i
  | cont n Ω i =>
    exact StepEvalStmt.cont n (Ω.applySubst sub) i
  | loopBreakInner _ ih =>
    exact StepEvalStmt.loopBreakInner ih
  | loopBreakOuter _ ih =>
    exact StepEvalStmt.loopBreakOuter ih
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact StepEvalStmt.loopContinueInner ih₁ ih₂
  | loopContinueOuter _ ih =>
    exact StepEvalStmt.loopContinueOuter ih
  | loopPanic _ ih =>
    exact StepEvalStmt.loopPanic ih
  | loopReturn _ ih =>
    exact StepEvalStmt.loopReturn ih
  | loopDiv _ ih =>
    exact StepEvalStmt.loopDiv ih
  | @callRet n Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    have hshift := State.freshVarShift_applySubst_of_var_id hinj hvar Ω₀
    have hargs' := hargs.applySubst_idVar hinj hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    have hdrop' := hdrop.applySubst_idVar hinj hvar
    have hpop' := hpop.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih hdrop' hpop'
    exact StepEvalStmt.callRet hfd hargs' hinit' ih hdrop' hpop'
  | @callPanic n Ω₀ Ω₁ Ω₂ Ω₃ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift := State.freshVarShift_applySubst_of_var_id hinj hvar Ω₀
    have hargs' := hargs.applySubst_idVar hinj hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callPanic hfd hargs' hinit' ih
  | @callDiv n Ω₀ Ω₁ Ω₂ dest fnName args fd hfd hargs hinit hbody ih =>
    have hshift := State.freshVarShift_applySubst_of_var_id hinj hvar Ω₀
    have hargs' := hargs.applySubst_idVar hinj hvar
    have hinit' := hinit.applySubst_idVar hinj hvar
    rw [← hshift] at hargs' hinit' ih
    exact StepEvalStmt.callDiv hfd hargs' hinit' ih

theorem AbsMap.containsLoan_applySubst_iff {sub : IdSubst} (hloan : Function.Injective sub.loan)
    (A : RegionVar → List Val) (ℓ : Loan) :
    AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) (sub.loan ℓ) ↔
      AbsMap.containsLoan A ℓ := by
  simp only [AbsMap.containsLoan, List.mem_map]
  constructor
  · rintro ⟨ρ, _, ⟨w, hw, rfl⟩, hcont⟩
    exact ⟨ρ, w, hw, by rwa [← Val.containsLoan_applySubst hloan w ℓ]⟩
  · rintro ⟨ρ, w, hw, hcont⟩
    exact ⟨ρ, w.applySubst sub, ⟨w, hw, rfl⟩, by rwa [Val.containsLoan_applySubst hloan w ℓ]⟩

theorem AbsMap.containsSym_applySubst_iff {sub : IdSubst} (hsym : Function.Injective sub.sym)
    (A : RegionVar → List Val) (σ : SymId) :
    AbsMap.containsSym (fun ρ => (A ρ).map (Val.applySubst sub)) (sub.sym σ) ↔
      AbsMap.containsSym A σ := by
  simp only [AbsMap.containsSym, List.mem_map]
  constructor
  · rintro ⟨ρ, _, ⟨w, hw, rfl⟩, hcont⟩
    exact ⟨ρ, w, hw, by rwa [← Val.containsSym_applySubst hsym w σ]⟩
  · rintro ⟨ρ, w, hw, hcont⟩
    exact ⟨ρ, w.applySubst sub, ⟨w, hw, rfl⟩, by rwa [Val.containsSym_applySubst hsym w σ]⟩

theorem ProjInput.applySubst (sub : IdSubst) {ρ : RegionVar} {v v' : Val} {τ : Ty}
    (hproj : ProjInput ρ v τ v') :
    ProjInput ρ (v.applySubst sub) τ (v'.applySubst sub) := by
  induction hproj with
  | ignore hnoReg => exact ProjInput.ignore hnoReg
  | pair _ _ ih₀ ih₁ => exact ProjInput.pair ih₀ ih₁
  | shared hnoBor => exact ProjInput.shared hnoBor
  | «mut» hnoBor => exact ProjInput.mut (by simpa using hnoBor)

theorem ProjInputs.applySubst (sub : IdSubst) {ρ : RegionVar} {vs vs' : List Val} {τs : List Ty}
    (hproj : ProjInputs ρ vs τs vs') :
    ProjInputs ρ (vs.map (Val.applySubst sub)) τs (vs'.map (Val.applySubst sub)) := by
  induction hproj with
  | nil => exact ProjInputs.nil
  | cons hhead _ ih => exact ProjInputs.cons (hhead.applySubst sub) ih

theorem WellTypedArg.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (htyped : WellTypedArg Ω regions v τ) :
    WellTypedArg (Ω.applySubst sub) regions (v.applySubst sub) τ := by
  induction htyped with
  | symbolic hnoBor hplain hsize hty =>
    exact WellTypedArg.symbolic hnoBor (by simpa using hplain) (by simpa using hsize) (by simp [hty])
  | pair _ _ ih₀ ih₁ =>
    exact WellTypedArg.pair ih₀ ih₁
  | shared hmem hnoBor hloan hplain hsize hty =>
    exact WellTypedArg.shared hmem hnoBor (State.lookup_applySubst_of_eq hinj hloan)
      (by simpa using hplain) (by simpa using hsize) (by simp [hty])
  | «mut» hmem hnoBor hplain hsize hty =>
    exact WellTypedArg.mut hmem hnoBor (by simpa using hplain) (by simpa using hsize) (by simp [hty])

theorem ProjOutput.containsSym_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) {σ' : SymId}
    (h : (v.applySubst sub).containsSym σ' = Bool.true ∨
      AbsMap.containsSym (fun ρ => (A ρ).map (Val.applySubst sub)) σ') :
    ∃ σ, sub.sym σ = σ' := by
  induction hproj with
  | @symbolic τ σ _ _ =>
    rcases h with hsym | ⟨ρ, w, hw, _⟩
    · simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hsym
      exact ⟨σ, hsym.symm⟩
    · simp at hw
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ _ ih₀ ih₁ =>
    rcases h with hsym | ⟨ρ, w, hw, hwsym⟩
    · simp only [Val.applySubst, Val.containsSym, Bool.or_eq_true] at hsym
      rcases hsym with h₀ | h₁
      · exact ih₀ (Or.inl h₀)
      · exact ih₁ (Or.inl h₁)
    · simp only [List.map_append, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hwsym⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hwsym⟩)
  | @shared ρ τ σ ℓ _ _ _ =>
    rcases h with hsym | ⟨ρ', w, hw, hwsym⟩
    · simp [Val.applySubst, Val.containsSym] at hsym
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hwsym
        exact ⟨σ, hwsym.symm⟩
      · simp [hρ] at hw
  | @«mut» ρ τ σ ℓ _ _ _ =>
    rcases h with hsym | ⟨ρ', w, hw, _⟩
    · simp only [Val.applySubst, Val.containsSym, beq_iff_eq] at hsym
      exact ⟨σ, hsym.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp [Val.applySubst, Val.containsSym] at *
      · simp [hρ] at hw

theorem ProjOutput.containsLoan_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) {ℓ' : Loan}
    (h : (v.applySubst sub).containsLoan ℓ' = Bool.true ∨
      AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hproj with
  | symbolic _ _ =>
    rcases h with hloan | ⟨ρ, w, hw, _⟩
    · simp [Val.applySubst, Val.containsLoan] at hloan
    · simp at hw
  | pair _ _ _ ih₀ ih₁ =>
    rcases h with hloan | ⟨ρ, w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, Bool.or_eq_true] at hloan
      rcases hloan with h₀ | h₁
      · exact ih₀ (Or.inl h₀)
      · exact ih₁ (Or.inl h₁)
    · simp only [List.map_append, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact ih₀ (Or.inr ⟨ρ, w, hw₀, hwloan⟩)
      · exact ih₁ (Or.inr ⟨ρ, w, hw₁, hwloan⟩)
  | @shared ρ τ σ ℓ _ _ _ =>
    rcases h with hloan | ⟨ρ', w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hloan
      exact ⟨ℓ, hloan.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hwloan
        exact ⟨ℓ, hwloan.symm⟩
      · simp [hρ] at hw
  | @«mut» ρ τ σ ℓ _ _ _ =>
    rcases h with hloan | ⟨ρ', w, hw, hwloan⟩
    · simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hloan
      exact ⟨ℓ, hloan.symm⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
        subst hw
        simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hwloan
        exact ⟨ℓ, hwloan.symm⟩
      · simp [hρ] at hw

theorem DisjProjOutput.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω₀ : State} {τ₀ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω₀ τ₀ v₀ A₀)
    (hdisj : DisjProjOutput v₀ A₀ v₁ A₁) :
    DisjProjOutput
      (v₀.applySubst sub) (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (v₁.applySubst sub) (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  refine ⟨?_, ?_⟩
  · intro σ' hσ'
    obtain ⟨σ, rfl⟩ := h₀.containsSym_image hσ'
    have hσ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
      rcases hσ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsSym_applySubst hinj.sym v₀ σ])
      · exact Or.inr ((AbsMap.containsSym_applySubst_iff hinj.sym A₀ σ).mp h₂)
    obtain ⟨hv₁, hA₁⟩ := hdisj.1 σ hσ
    refine ⟨?_, ?_⟩
    · rwa [Val.containsSym_applySubst hinj.sym v₁ σ]
    · rwa [AbsMap.containsSym_applySubst_iff hinj.sym A₁ σ]
  · intro ℓ' hℓ'
    obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
    have hℓ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ := by
      rcases hℓ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsLoan_applySubst hinj.loan v₀ ℓ])
      · exact Or.inr ((AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp h₂)
    obtain ⟨hv₁, hA₁⟩ := hdisj.2 ℓ hℓ
    refine ⟨?_, ?_⟩
    · rwa [Val.containsLoan_applySubst hinj.loan v₁ ℓ]
    · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]

theorem ProjOutput.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v A) :
    ProjOutput (Ω.applySubst sub) τ (v.applySubst sub) (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hproj with
  | symbolic hnoBor hfresh =>
    exact ProjOutput.symbolic hnoBor (hfresh.applySubst hinj)
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := ProjOutput.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [Val.applySubst, List.map_append] using hp
  | @shared ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanShr ℓ (Val.sym σ τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanShr (sub.loan ℓ) (Val.sym (sub.sym σ) τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.shared hnoBor (hfreshSym.applySubst hinj) (hfreshLoan.applySubst hinj)
  | @«mut» ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.loanMut ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.loanMut (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact ProjOutput.mut hnoBor (hfreshSym.applySubst hinj) (hfreshLoan.applySubst hinj)

theorem DisjProjOutputList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {v₀ : Val} {A₀ : RegionVar → List Val}
    {vs₁ : List Val} {A₁ : RegionVar → List Val}
    (h₀ : ProjOutput Ω τ v₀ A₀)
    (hdisj : DisjProjOutputList v₀ A₀ vs₁ A₁) :
    DisjProjOutputList
      (v₀.applySubst sub) (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (vs₁.map (Val.applySubst sub)) (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  refine ⟨?_, ?_⟩
  · intro σ' hσ'
    obtain ⟨σ, rfl⟩ := h₀.containsSym_image hσ'
    have hσ : v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ := by
      rcases hσ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsSym_applySubst hinj.sym v₀ σ])
      · exact Or.inr ((AbsMap.containsSym_applySubst_iff hinj.sym A₀ σ).mp h₂)
    obtain ⟨hvs₁, hA₁⟩ := hdisj.1 σ hσ
    refine ⟨?_, ?_⟩
    · simp only [List.any_map]
      have hfn : (fun v : Val => (v.applySubst sub).containsSym (sub.sym σ)) =
          (fun v : Val => v.containsSym σ) := by
        ext v
        exact Val.containsSym_applySubst hinj.sym v σ
      simpa [Function.comp_def, hfn] using hvs₁
    · rwa [AbsMap.containsSym_applySubst_iff hinj.sym A₁ σ]
  · intro ℓ' hℓ'
    obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
    have hℓ : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ := by
      rcases hℓ' with h₁ | h₂
      · exact Or.inl (by rwa [← Val.containsLoan_applySubst hinj.loan v₀ ℓ])
      · exact Or.inr ((AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp h₂)
    obtain ⟨hvs₁, hA₁⟩ := hdisj.2 ℓ hℓ
    refine ⟨?_, ?_⟩
    · simp only [List.any_map]
      have hfn : (fun v : Val => (v.applySubst sub).containsLoan (sub.loan ℓ)) =
          (fun v : Val => v.containsLoan ℓ) := by
        ext v
        exact Val.containsLoan_applySubst hinj.loan v ℓ
      simpa [Function.comp_def, hfn] using hvs₁
    · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]

theorem ProjOutputList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τs : List Ty} {vs : List Val} {A : RegionVar → List Val}
    (hproj : ProjOutputList Ω τs vs A) :
    ProjOutputList (Ω.applySubst sub) τs (vs.map (Val.applySubst sub))
      (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hproj with
  | nil =>
    exact ProjOutputList.nil
  | cons hhead _ hdisj ih_tail =>
    have hc := ProjOutputList.cons (hhead.applySubst hinj) ih_tail (hdisj.applySubst hinj hhead)
    simpa [List.map_append] using hc

theorem InitExtern.containsLoan_image {sub : IdSubst}
    {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hinit : InitExtern Ω τ A) {ℓ' : Loan}
    (h : AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hinit with
  | symbolic _ =>
    rcases h with ⟨ρ, w, hw, _⟩
    simp at hw
  | pair _ _ _ ih₀ ih₁ =>
    rcases h with ⟨ρ, w, hw, hwloan⟩
    simp only [List.map_append, List.mem_append] at hw
    rcases hw with hw₀ | hw₁
    · exact ih₀ ⟨ρ, w, hw₀, hwloan⟩
    · exact ih₁ ⟨ρ, w, hw₁, hwloan⟩
  | @shared ρ τ ℓ _ _ =>
    rcases h with ⟨ρ', w, hw, hwloan⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
      subst hw
      simp only [Val.applySubst, Val.containsLoan, beq_iff_eq] at hwloan
      exact ⟨ℓ, hwloan.symm⟩
    · simp [hρ] at hw
  | @«mut» ρ τ ℓ _ _ =>
    rcases h with ⟨ρ', w, hw, hwloan⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at hw
      subst hw
      simp only [Val.applySubst, Val.containsLoan, Bool.or_false, beq_iff_eq] at hwloan
      exact ⟨ℓ, hwloan.symm⟩
    · simp [hρ] at hw

theorem DisjAbsLoan.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {A₀ A₁ : RegionVar → List Val}
    (h₀ : InitExtern Ω τ A₀)
    (hdisj : DisjAbsLoan A₀ A₁) :
    DisjAbsLoan
      (fun ρ => (A₀ ρ).map (Val.applySubst sub))
      (fun ρ => (A₁ ρ).map (Val.applySubst sub)) := by
  intro ℓ' hℓ'
  obtain ⟨ℓ, rfl⟩ := h₀.containsLoan_image hℓ'
  have hℓ : AbsMap.containsLoan A₀ ℓ :=
    (AbsMap.containsLoan_applySubst_iff hinj.loan A₀ ℓ).mp hℓ'
  rw [AbsMap.containsLoan_applySubst_iff hinj.loan A₁ ℓ]
  exact hdisj ℓ hℓ

theorem InitExtern.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τ : Ty} {A : RegionVar → List Val}
    (hinit : InitExtern Ω τ A) :
    InitExtern (Ω.applySubst sub) τ (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hinit with
  | symbolic hnoBor =>
    exact InitExtern.symbolic hnoBor
  | pair h₀ _ hdisj ih₀ ih₁ =>
    have hp := InitExtern.pair ih₀ ih₁ (hdisj.applySubst hinj h₀)
    simpa [List.map_append] using hp
  | @shared ρ τ ℓ hnoBor hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.borrowShr ℓ τ] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.borrowShr (sub.loan ℓ) τ] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact InitExtern.shared hnoBor (hfreshLoan.applySubst hinj)
  | @«mut» ρ τ ℓ hnoBor hfreshLoan =>
    have hfn : (fun ρ_1 => List.map (Val.applySubst sub)
        (if (ρ_1 == ρ) = Bool.true then [Val.borrowMut ℓ (Val.ignored τ)] else [])) =
      (fun ρ' => if (ρ' == ρ) = Bool.true then [Val.borrowMut (sub.loan ℓ) (Val.ignored τ)] else []) := by
      funext ρ'
      by_cases hρ : ρ' == ρ <;> simp [hρ, Val.applySubst]
    rw [hfn]
    exact InitExtern.mut hnoBor (hfreshLoan.applySubst hinj)

theorem InitExternList.containsLoan_image {sub : IdSubst}
    {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hinit : InitExternList Ω τs A) {ℓ' : Loan}
    (h : AbsMap.containsLoan (fun ρ => (A ρ).map (Val.applySubst sub)) ℓ') :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction hinit with
  | nil =>
    rcases h with ⟨ρ, w, hw, _⟩
    simp at hw
  | cons hhead _ _ ih =>
    rcases h with ⟨ρ, w, hw, hwloan⟩
    simp only [List.map_append, List.mem_append] at hw
    rcases hw with hw₀ | hw₁
    · exact hhead.containsLoan_image ⟨ρ, w, hw₀, hwloan⟩
    · exact ih ⟨ρ, w, hw₁, hwloan⟩

theorem InitExternList.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {τs : List Ty} {A : RegionVar → List Val}
    (hinit : InitExternList Ω τs A) :
    InitExternList (Ω.applySubst sub) τs (fun ρ => (A ρ).map (Val.applySubst sub)) := by
  induction hinit with
  | nil =>
    exact InitExternList.nil
  | cons hhead _ hdisj ih_tail =>
    have hc := InitExternList.cons (hhead.applySubst hinj) ih_tail (hdisj.applySubst hinj hhead)
    simpa [List.map_append] using hc

theorem flatMap_flattenProjInput_applySubst (sub : IdSubst) (vs : List Val) :
    (vs.map (Val.applySubst sub)).flatMap Val.flattenProjInput =
      (vs.flatMap Val.flattenProjInput).map (Val.applySubst sub) := by
  induction vs with
  | nil => rfl
  | cons v tl ih =>
    simp [List.flatMap_cons, Val.flattenProjInput_applySubst, List.map_append, ih]

theorem zip_map_abs_applySubst (sub : IdSubst) (absIds : List AbsId) (regions : List RegionVar)
    (f : RegionVar → List Val) :
    (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
      { absId := a, regions := [ρ], vals := (f ρ).map (Val.applySubst sub) : RegionAbs })) =
    ((absIds.zip regions).map (fun (a, ρ) =>
      { absId := a, regions := [ρ], vals := f ρ : RegionAbs })).map (RegionAbs.applySubst sub) := by
  induction absIds generalizing regions with
  | nil => rfl
  | cons a as ih =>
    cases regions with
    | nil => rfl
    | cons ρ ρs =>
      simp [RegionAbs.applySubst, ih ρs]

theorem containsBorrowShrRes_image_loan (sub : IdSubst) (v : Val) {ℓ' : Loan}
    (hbor' : (v.applySubst sub).containsBorrowShrRes ℓ' = Bool.true) :
    ∃ ℓ, sub.loan ℓ = ℓ' := by
  induction v with
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    simp only [Val.applySubst, Val.containsBorrowShrRes, beq_iff_eq] at hbor'
    exact ⟨ℓ₀, hbor'.symm⟩
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.applySubst, Val.containsBorrowShrRes] at hbor'
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hbor'
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.applySubst, Val.containsBorrowShrRes, Bool.or_eq_true] at hbor'
    rcases hbor' with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁

theorem InstSig.disjOut_applySubst {sub : IdSubst} (hloan : Function.Injective sub.loan)
    {argVals : List Val} {v_out : Val}
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) :
    ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
      (v_out.applySubst sub).containsLoan ℓ' = Bool.true → v'.containsLoan ℓ' = Bool.false := by
  intro v' hv' ℓ' hout_l
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
  obtain ⟨ℓ, rfl, hℓ⟩ := Val.containsLoan_of_applySubst hout_l
  rw [Val.containsLoan_applySubst hloan]
  exact hdisjOut v hv ℓ hℓ

theorem InstSig.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    InstSig (Ω.applySubst sub) regions paramTys (argVals.map (Val.applySubst sub))
      retTy (As.map (RegionAbs.applySubst sub)) (v_out.applySubst sub) := by
  cases hinst with
  | @mk A_in A_out absIds v_out hlen hnodupAbs hfreshAbs htyped hin hout hshrValid hdisjOut =>
    have hlen' : (absIds.map sub.absId).length = regions.length := by simp [hlen]
    have hnodup' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hfreshAbs' : ∀ a ∈ absIds.map sub.absId, (Ω.applySubst sub).FreshAbsId a := by
      intro a ha
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact (hfreshAbs a₀ ha₀).applySubst hinj
    have htyped' : List.Forall₂ (WellTypedArg (Ω.applySubst sub) regions)
        (argVals.map (Val.applySubst sub)) paramTys := by
      clear hin hshrValid hdisjOut
      induction htyped with
      | nil => exact List.Forall₂.nil
      | cons hhead _ ih => exact List.Forall₂.cons (hhead.applySubst hinj) ih
    have hin' : ∀ ρ ∈ regions, ProjInputs ρ (argVals.map (Val.applySubst sub)) paramTys
        ((A_in ρ).map (Val.applySubst sub)) :=
      fun ρ hρ => (hin ρ hρ).applySubst sub
    have hout' := hout.applySubst hinj
    have hshrValid' : ∀ v' ∈ argVals.map (Val.applySubst sub), ∀ ℓ',
        v'.containsBorrowShrRes ℓ' = Bool.true →
        ∃ h' v_shr', (Ω.applySubst sub).lookup h' = some (.loanShr ℓ' v_shr') := by
      intro v' hv' ℓ' hbor'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
      obtain ⟨ℓ, rfl⟩ := containsBorrowShrRes_image_loan sub v hbor'
      have hbor : v.containsBorrowShrRes ℓ = Bool.true := by
        rwa [← Val.containsBorrowShrRes_applySubst hinj.loan v ℓ]
      obtain ⟨h, v_shr, hlook⟩ := hshrValid v hv ℓ hbor
      exact ⟨h.applySubst sub, v_shr.applySubst sub, State.lookup_applySubst_of_eq hinj hlook⟩
    have hmk := InstSig.mk hlen' hnodup' hfreshAbs' htyped' hin' hout' hshrValid'
      (InstSig.disjOut_applySubst hinj.loan hdisjOut)
    have hvals : ∀ ρ, ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
        (A_out ρ).map (Val.applySubst sub) =
        ((A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ).map (Val.applySubst sub) := by
      intro ρ
      rw [flatMap_flattenProjInput_applySubst, List.map_append]
    have hmap_eq : (((absIds.map sub.absId).zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := ((A_in ρ).map (Val.applySubst sub)).flatMap Val.flattenProjInput ++
            (A_out ρ).map (Val.applySubst sub) : RegionAbs })) =
      ((absIds.zip regions).map (fun (a, ρ) =>
        { absId := a
          regions := [ρ]
          vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ : RegionAbs })).map
        (RegionAbs.applySubst sub) := by
      simp only [hvals]
      exact zip_map_abs_applySubst sub absIds regions
        (fun ρ => (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ)
    rwa [hmap_eq] at hmk

theorem Hole.ne_id_of_applySubst_ne_id {sub : IdSubst} {h : Hole}
    (hne : ∀ id', h.applySubst sub ≠ .id id') : ∀ id, h ≠ .id id := by
  rintro id rfl
  exact hne (sub.applyIdent id) rfl

theorem State.envTypesPreserved_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω Ω' : State} (htys : Ω.envTypesPreserved Ω' = Bool.true) :
    (Ω.applySubst sub).envTypesPreserved (Ω'.applySubst sub) = Bool.true := by
  simp only [State.envTypesPreserved, List.all_eq_true]
  intro ⟨id', w_sub⟩ hmem
  have hget : (Ω.applySubst sub) id' = some w_sub :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)
      (m := (Ω.applySubst sub).env) (k := id') (v := w_sub)).mp hmem
  obtain ⟨id, w, rfl, hw, rfl⟩ := State.applySubst_apply_of_some hinj hget
  rw [State.applySubst_apply hinj]
  cases hw' : Ω' id with
  | none => rfl
  | some w' =>
    have hrel := State.eqUpToRegions_of_envTypesPreserved htys hw hw'
    simpa [stateValTy_eq] using hrel

/-- **Lemma D.2 (Symbolic Statement Evaluation `SymEvalStmt`)**:
    Preservation of `Ω ⊢_{llbc#} s ⇝ S` under any injective `IdSubst` (renaming program
    variables in `s` via `sub.var`). -/
theorem SymEvalStmt.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    SymEvalStmt prog (Ω.applySubst sub) (s.renameVars sub.var)
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))) := by
  refine @SymEvalStmt.rec prog
    (fun Ω s S _ =>
      SymEvalStmt prog (Ω.applySubst sub) (s.renameVars sub.var)
        (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))))
    (fun S₀ s₁ S _ =>
      SymEvalCont prog (S₀.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
        (s₁.renameVars sub.var)
        (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))))
    (fun S_body s S _ =>
      SymEvalLoopCont prog (S_body.map (fun (r, Ω') => (r, Ω'.applySubst sub)))
        (s.renameVars sub.var)
        (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    Ω s S heval
  · -- reorg
    intro Ω₀ Ω₁ s S hreorg _ ih
    exact SymEvalStmt.reorg (hreorg.applySubst hinj) ih
  · -- skip
    intro Ω
    exact SymEvalStmt.skip (Ω.applySubst sub)
  · -- seq
    intro Ω s₀ s₁ S₀ S _ _ ih₀ ih_cont
    exact SymEvalStmt.seq ih₀ ih_cont
  · -- ifTrue
    intro Ω Ω' op s₀ s₁ S hcond _ htys ih
    exact SymEvalStmt.ifTrue (hcond.applySubst hinj) ih
      (State.envTypesPreserved_applySubst hinj htys)
  · -- ifFalse
    intro Ω Ω' op s₀ s₁ S hcond _ htys ih
    exact SymEvalStmt.ifFalse (hcond.applySubst hinj) ih
      (State.envTypesPreserved_applySubst hinj htys)
  · -- ifSymbolic
    intro Ω Ω' op v σ s₀ s₁ S₀ S₁ hcond hsym _ _ htys ih₀ ih₁
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have heq₀ : (Ω'.substSym σ .true).applySubst sub = (Ω'.applySubst sub).substSym (sub.sym σ) .true := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω' σ .true).symm
    have heq₁ : (Ω'.substSym σ .false).applySubst sub = (Ω'.applySubst sub).substSym (sub.sym σ) .false := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω' σ .false).symm
    rw [heq₀] at ih₀
    rw [heq₁] at ih₁
    rw [List.map_append]
    exact SymEvalStmt.ifSymbolic (hcond.applySubst hinj) hsym' ih₀ ih₁
      (State.envTypesPreserved_applySubst hinj htys)
  · -- matchSum
    intro Ω p s₀ s₁ s v S hread hbranch _ ih
    exact SymEvalStmt.matchSum (hread.applySubst hinj) (hbranch.applySubst sub) ih
  · -- matchSymbolic
    intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ hread hsym hfresh₀ hfresh₁ _ _ ih₀ ih₁
    have hsym' : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
      rw [Val.stripLoans_applySubst, hsym]; rfl
    have heq₀ : (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)).applySubst sub =
        (Ω.applySubst sub).substSym (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω σ (.left (.sym σ₀ τ₀) τ₁)).symm
    have heq₁ : (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)).applySubst sub =
        (Ω.applySubst sub).substSym (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) := by
      simpa [Val.applySubst] using (State.substSym_applySubst hinj Ω σ (.right (.sym σ₁ τ₁) τ₀)).symm
    rw [heq₀] at ih₀
    rw [heq₁] at ih₁
    rw [List.map_append]
    exact SymEvalStmt.matchSymbolic (hread.applySubst hinj) hsym'
      (hfresh₀.applySubst hinj) (hfresh₁.applySubst hinj) ih₀ ih₁
  · -- output
    intro Ω p v v' hread hcopy
    exact SymEvalStmt.output (hread.applySubst hinj) (hcopy.applySubst hinj)
  · -- assign
    intro Ω Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      htys_rv hty_v hty_p hty_bor
    have hfresh' : (Ω''.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω''.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    simp only [List.map, State.applySubst_set hinj]
    exact SymEvalStmt.assign (hrv.applySubst hinj) (hres.applySubst hinj)
      (State.lookup_applySubst_of_eq hinj hlook) (by simpa using hoverwrite)
      (State.update_applySubst hinj hupd) hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)
      (State.envTypesPreserved_applySubst hinj htys_rv)
      (by simpa [Place.ty_renameVars] using hty_v)
      (by
        intro hp
        have hp' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id :=
          hp.elim (fun hb => Or.inl (by simpa using hb)) (fun hne => Or.inr (Hole.ne_id_of_applySubst_ne_id hne))
        simpa [Place.ty_renameVars] using hty_p hp')
      (by simpa using hty_bor)
  · -- ret
    intro Ω
    exact SymEvalStmt.ret (Ω.applySubst sub)
  · -- panic
    intro Ω
    exact SymEvalStmt.panic (Ω.applySubst sub)
  · -- brk
    intro Ω i
    exact SymEvalStmt.brk (Ω.applySubst sub) i
  · -- cont
    intro Ω i
    exact SymEvalStmt.cont (Ω.applySubst sub) i
  · -- loop
    intro Ω s S_body S _ _ ih_body ih_cont
    exact SymEvalStmt.loop ih_body ih_cont
  · -- callSymbolic
    intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u
      hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      htys_args hret_regs hret_noMut hty_out hty_p hty_bor
    have hfresh' : (Ω'.applySubst sub) (.unnamed (sub.unnamed u)) = none := by
      have happ := Ω'.applySubst_apply hinj (.unnamed u)
      simpa [hfresh] using happ
    have habs' : Ω_abs.applySubst sub = (Ω_n.applySubst sub).pushAbsList (As.map (RegionAbs.applySubst sub)) := by
      rw [habs, State.applySubst_pushAbsList]
    simp only [List.map, State.applySubst_set hinj]
    exact SymEvalStmt.callSymbolic hfd (hargs.applySubst hinj) (hinst.applySubst hinj)
      habs' (hres.applySubst hinj) (State.lookup_applySubst_of_eq hinj hlook)
      (by simpa using hoverwrite) (State.update_applySubst hinj hupd) hfresh'
      (by simpa [Place.ty_renameVars] using hsize_p)
      (by simpa [Place.ty_renameVars] using hsize_v)
      (State.envTypesPreserved_applySubst hinj htys_args)
      hret_regs hret_noMut
      (by simpa [Place.ty_renameVars] using hty_out)
      (by
        intro hp
        have hp' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id :=
          hp.elim (fun hb => Or.inl (by simpa using hb)) (fun hne => Or.inr (Hole.ne_id_of_applySubst_ne_id hne))
        simpa [Place.ty_renameVars] using hty_p hp')
      (by simpa using hty_bor)
  · -- join
    intro Ω s S₀ S _ hjoin hback ih
    refine SymEvalStmt.join ih ?_ ?_
    · intro r Ω₀' hmem₀
      obtain ⟨⟨r', Ω₀⟩, hmem₀_orig, hEq⟩ := List.mem_map.mp hmem₀
      cases hEq
      obtain ⟨Ω₁, hmem₁, hrel⟩ := hjoin r Ω₀ hmem₀_orig
      exact ⟨Ω₁.applySubst sub, List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₁,
        hrel.applySubst hinj⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀, hmem₀, hrel⟩ := hback r Ω₁ hmem₁_orig
      exact ⟨Ω₀.applySubst sub, List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₀,
        hrel.applySubst hinj⟩
  · -- loopFixpoint
    intro Ω₀ Ω_inv s S_body S_exit S hinit _ hinv hexit _ ih_body ih_cont
    refine SymEvalStmt.loopFixpoint (hinit.applySubst hinj) ih_body ?_ ?_ ih_cont
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_b⟩, hmem_b, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      rcases hinv r Ω_b hmem_b with ⟨rfl, hrel⟩ | hex
      · exact Or.inl ⟨rfl, hrel.applySubst hinj⟩
      · exact Or.inr (List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hex)
    · intro r Ω' hmem
      obtain ⟨⟨r', Ω_e⟩, hmem_e, hEq⟩ := List.mem_map.mp hmem
      cases hEq
      exact List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) (hexit r Ω_e hmem_e)
  · -- postReorg
    intro Ω s S₀ S _ hreorg hback ih
    refine SymEvalStmt.postReorg ih ?_ ?_
    · intro r Ω₀' hmem₀
      obtain ⟨⟨r', Ω₀⟩, hmem₀_orig, hEq⟩ := List.mem_map.mp hmem₀
      cases hEq
      obtain ⟨Ω₁, hmem₁, hrg⟩ := hreorg r Ω₀ hmem₀_orig
      exact ⟨Ω₁.applySubst sub, List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₁,
        hrg.applySubst hinj⟩
    · intro r Ω₁' hmem₁
      obtain ⟨⟨r', Ω₁⟩, hmem₁_orig, hEq⟩ := List.mem_map.mp hmem₁
      cases hEq
      obtain ⟨Ω₀, hmem₀, hrg⟩ := hback r Ω₁ hmem₁_orig
      exact ⟨Ω₀.applySubst sub, List.mem_map_of_mem (f := fun (r, Ω') => (r, Ω'.applySubst sub)) hmem₀,
        hrg.applySubst hinj⟩
  · -- SymEvalCont.nil
    intro s₁
    exact SymEvalCont.nil (s₁.renameVars sub.var)
  · -- SymEvalCont.consUnit
    intro Ω rest S₁ S_rest s₁ _ _ ih₁ ih_rest
    rw [List.map_append]
    exact SymEvalCont.consUnit ih₁ ih_rest
  · -- SymEvalCont.consNonUnit
    intro r Ω rest S_rest s₁ hr _ ih_rest
    exact SymEvalCont.consNonUnit hr ih_rest
  · -- SymEvalLoopCont.nil
    intro s
    exact SymEvalLoopCont.nil (s.renameVars sub.var)
  · -- SymEvalLoopCont.consBreakInner
    intro Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consBreakInner ih_rest
  · -- SymEvalLoopCont.consBreakOuter
    intro i Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consBreakOuter ih_rest
  · -- SymEvalLoopCont.consContinueInner
    intro Ω rest S_loop S_rest s _ _ ih_loop ih_rest
    rw [List.map_append]
    exact SymEvalLoopCont.consContinueInner ih_loop ih_rest
  · -- SymEvalLoopCont.consContinueOuter
    intro i Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consContinueOuter ih_rest
  · -- SymEvalLoopCont.consPanic
    intro Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consPanic ih_rest
  · -- SymEvalLoopCont.consReturn
    intro Ω rest S_rest s _ ih_rest
    exact SymEvalLoopCont.consReturn ih_rest

theorem SymEvalStmt.applySubst_idVar {sub : IdSubst} (hinj : sub.Injective)
    (hvar : sub.var = id) {prog : Prog} {Ω : State} {s : Stmt} {S : List (Outcome × State)}
    (heval : SymEvalStmt prog Ω s S) :
    SymEvalStmt prog (Ω.applySubst sub) s
      (S.map (fun (r, Ω') => (r, Ω'.applySubst sub))) := by
  have h' := heval.applySubst hinj
  have hid : (id : Var → Var) = (fun x => x) := rfl
  rwa [hvar, hid, Stmt.renameVars_id] at h'

theorem State.bindVars_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (binds : List (Var × Val)) :
    (Ω.bindVars binds).applySubst sub =
      (Ω.applySubst sub).bindVars (binds.map (fun (x, v) => (sub.var x, v.applySubst sub))) := by
  induction binds generalizing Ω with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨x, v⟩
    simp only [State.bindVars, List.map_cons, ih, State.applySubst_set hinj, IdSubst.applyIdent_var]

theorem State.bindBotVars_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (Ω : State) (vars : List (Var × Ty)) :
    (Ω.bindBotVars vars).applySubst sub =
      (Ω.applySubst sub).bindBotVars (vars.map (fun (x, τ) => (sub.var x, τ))) := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨x, τ⟩
    simp only [State.bindBotVars, List.map_cons, ih, State.applySubst_set hinj,
      Val.applySubst, IdSubst.applyIdent_var]

theorem zip_map_fst_map (ren : Var → Var) (sv : Val → Val)
    (params : List (Var × Ty)) (vals : List Val) :
    (((params.map (fun (x, τ) => (ren x, τ))).map Prod.fst).zip (vals.map sv)) =
      ((params.map Prod.fst).zip vals).map (fun (x, v) => (ren x, sv v)) := by
  induction params generalizing vals with
  | nil => rfl
  | cons p ps ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      rcases p with ⟨x, τ⟩
      simp only [List.map_cons, List.zip_cons_cons, ih vs]

theorem FunDecl.initSymState_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    (fd.initSymState paramVals A_in).applySubst sub =
      (fd.renameVars sub.var).initSymState
        (paramVals.map (Val.applySubst sub))
        (A_in.map (RegionAbs.applySubst sub)) := by
  simp only [FunDecl.initSymState, FunDecl.renameVars,
    State.applySubst_pushAbsList, State.applySubst_set hinj,
    State.bindBotVars_applySubst hinj, State.bindVars_applySubst hinj,
    State.applySubst_empty hinj, Val.applySubst, IdSubst.applyIdent_var, zip_map_fst_map]

theorem FunDecl.finalSymState_applySubst {sub : IdSubst} (hinj : sub.Injective)
    (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) :
    (fd.finalSymState v_out A_sig).applySubst sub =
      (fd.renameVars sub.var).finalSymState
        (v_out.applySubst sub)
        (A_sig.map (RegionAbs.applySubst sub)) := by
  simp only [FunDecl.finalSymState, FunDecl.renameVars,
    State.applySubst_pushAbsList, State.applySubst_set hinj,
    State.bindBotVars_applySubst hinj, State.applySubst_empty hinj, IdSubst.applyIdent_var]

theorem InitSym.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    InitSym (fd.renameVars sub.var)
      (absIds.map sub.absId)
      (fun ρ => (A_ext ρ).map (Val.applySubst sub))
      (paramVals.map (Val.applySubst sub))
      (Ω₀.applySubst sub) := by
  cases hinit with
  | mk hlenAbs hnodupAbs hext hparams hdisjExtParams hA_in hnodupVars hnodupRegions =>
    rename_i A_out_params A_in
    have hparams_snd : (fd.renameVars sub.var).params.map Prod.snd = fd.params.map Prod.snd := by
      simp [FunDecl.renameVars, List.map_map]
    have hregions : (fd.renameVars sub.var).regions = fd.regions := rfl
    have hlenAbs' : (absIds.map sub.absId).length = (fd.renameVars sub.var).regions.length := by
      simp [hlenAbs, hregions]
    have hnodupAbs' : (absIds.map sub.absId).Nodup := nodup_map_of_injective hinj.absId hnodupAbs
    have hext' : InitExternList State.empty ((fd.renameVars sub.var).params.map Prod.snd)
        (fun ρ => (A_ext ρ).map (Val.applySubst sub)) := by
      rw [hparams_snd, ← State.applySubst_empty hinj]
      exact hext.applySubst hinj
    have hparams' : ProjOutputList State.empty ((fd.renameVars sub.var).params.map Prod.snd)
        (paramVals.map (Val.applySubst sub))
        (fun ρ => (A_out_params ρ).map (Val.applySubst sub)) := by
      rw [hparams_snd, ← State.applySubst_empty hinj]
      exact hparams.applySubst hinj
    have hdisj' : ∀ ℓ', AbsMap.containsLoan (fun ρ => (A_ext ρ).map (Val.applySubst sub)) ℓ' →
        ((paramVals.map (Val.applySubst sub)).any (fun v => v.containsLoan ℓ')) = Bool.false ∧
        ¬ AbsMap.containsLoan (fun ρ => (A_out_params ρ).map (Val.applySubst sub)) ℓ' := by
      intro ℓ' hℓ'
      obtain ⟨ℓ, rfl⟩ := hext.containsLoan_image hℓ'
      have hℓ : AbsMap.containsLoan A_ext ℓ :=
        (AbsMap.containsLoan_applySubst_iff hinj.loan A_ext ℓ).mp hℓ'
      obtain ⟨hpv, hAout⟩ := hdisjExtParams ℓ hℓ
      refine ⟨?_, ?_⟩
      · simp only [List.any_map]
        have hfn : (fun v : Val => (v.applySubst sub).containsLoan (sub.loan ℓ)) =
            (fun v : Val => v.containsLoan ℓ) := by
          ext v
          exact Val.containsLoan_applySubst hinj.loan v ℓ
        simpa [Function.comp_def, hfn] using hpv
      · rwa [AbsMap.containsLoan_applySubst_iff hinj.loan A_out_params ℓ]
    have hA_in' : A_in.map (RegionAbs.applySubst sub) =
        ((absIds.map sub.absId).zip (fd.renameVars sub.var).regions).map (fun (a, ρ) =>
          { absId := a
            regions := [ρ]
            vals := (A_ext ρ).map (Val.applySubst sub) ++ (A_out_params ρ).map (Val.applySubst sub) }) := by
      rw [hA_in, hregions]
      have hzip := (zip_map_abs_applySubst sub absIds fd.regions
        (fun ρ => A_ext ρ ++ A_out_params ρ)).symm
      simpa [List.map_append] using hzip
    have hnodupVars' : ((fd.renameVars sub.var).retVar ::
        ((fd.renameVars sub.var).params.map Prod.fst ++
          (fd.renameVars sub.var).locals.map Prod.fst)).Nodup := by
      have hvars_eq : (fd.renameVars sub.var).retVar ::
          ((fd.renameVars sub.var).params.map Prod.fst ++
            (fd.renameVars sub.var).locals.map Prod.fst) =
          (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).map sub.var := by
        simp [FunDecl.renameVars, List.map_append, List.map_map, Function.comp_def]
      rw [hvars_eq]
      exact nodup_map_of_injective hinj.var hnodupVars
    rw [FunDecl.initSymState_applySubst hinj]
    exact InitSym.mk hlenAbs' hnodupAbs' hext' hparams' hdisj' hA_in' hnodupVars' hnodupRegions

theorem FinalSym.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {absIds : List AbsId} {A_ext : RegionVar → List Val}
    {Ω₀ Ω' Ω₁ : State}
    (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
    FinalSym (fd.renameVars sub.var)
      (absIds.map sub.absId)
      (fun ρ => (A_ext ρ).map (Val.applySubst sub))
      (Ω₀.applySubst sub)
      (Ω'.applySubst sub)
      (Ω₁.applySubst sub) := by
  cases hfinal with
  | mk hret₀ hret' hA_sig =>
    rename_i v_out A_out_ret A_sig
    have hretTy : (fd.renameVars sub.var).retTy = fd.retTy := rfl
    have hregions : (fd.renameVars sub.var).regions = fd.regions := rfl
    have hret₀' : ProjOutput (Ω₀.applySubst sub) (fd.renameVars sub.var).retTy
        (v_out.applySubst sub) (fun ρ => (A_out_ret ρ).map (Val.applySubst sub)) := by
      rw [hretTy]; exact hret₀.applySubst hinj
    have hret'' : ProjOutput (Ω'.applySubst sub) (fd.renameVars sub.var).retTy
        (v_out.applySubst sub) (fun ρ => (A_out_ret ρ).map (Val.applySubst sub)) := by
      rw [hretTy]; exact hret'.applySubst hinj
    have hA_sig' : A_sig.map (RegionAbs.applySubst sub) =
        ((absIds.map sub.absId).zip (fd.renameVars sub.var).regions).map (fun (a, ρ) =>
          { absId := a
            regions := [ρ]
            vals := (A_out_ret ρ).map (Val.applySubst sub) ++ (A_ext ρ).map (Val.applySubst sub) }) := by
      rw [hA_sig, hregions]
      have hzip := (zip_map_abs_applySubst sub absIds fd.regions
        (fun ρ => A_out_ret ρ ++ A_ext ρ)).symm
      simpa [List.map_append] using hzip
    rw [FunDecl.finalSymState_applySubst hinj]
    exact FinalSym.mk hret₀' hret'' hA_sig'

theorem FunBorrowSpec.applySubst {sub : IdSubst} (hinj : sub.Injective)
    {fd : FunDecl} {Ω₀ Ω' Ω₁ : State}
    (hspec : FunBorrowSpec fd Ω₀ Ω' Ω₁) :
    FunBorrowSpec (fd.renameVars sub.var) (Ω₀.applySubst sub) (Ω'.applySubst sub) (Ω₁.applySubst sub) := by
  rcases hspec with ⟨hinit, hfinal⟩
  exact ⟨hinit.applySubst hinj, hfinal.applySubst hinj⟩

/-- **Lemma D.2 (`BorrowChecks.renameVars`)**:
    If `fd` borrow-checks in `prog` and `ren : Var → Var` is injective, then `fd.renameVars ren`
    also borrow-checks in `prog`. -/
theorem BorrowChecks.renameVars {prog : Prog} {fd : FunDecl} {ren : Var → Var}
    (hren : Function.Injective ren) (hbc : BorrowChecks prog fd) :
    BorrowChecks prog (fd.renameVars ren) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval, hparam_regs, hret_regs, hbranches⟩ := hbc
  let sub : IdSubst := IdSubst.ofVar ren
  have hinj : sub.Injective := IdSubst.Injective.ofVar hren
  have hbody : (fd.renameVars ren).body = fd.body.renameVars sub.var := rfl
  refine ⟨absIds.map sub.absId,
    fun ρ => (A_ext ρ).map (Val.applySubst sub),
    paramVals.map (Val.applySubst sub),
    Ω₀.applySubst sub,
    S.map (fun (r, Ω') => (r, Ω'.applySubst sub)),
    hinit.applySubst hinj,
    hbody ▸ heval.applySubst hinj,
    ?_, hret_regs, ?_⟩
  · intro p hp
    simp only [FunDecl.renameVars, List.mem_map] at hp
    obtain ⟨⟨x, τ⟩, hmem, rfl⟩ := hp
    exact hparam_regs (x, τ) hmem
  · intro res' hres'
    obtain ⟨⟨r, Ω'⟩, hmem, rfl⟩ := List.mem_map.mp hres'
    rcases hbranches (r, Ω') hmem with ⟨Ω'', hEq⟩ | ⟨Ω'', Ω₁, hEq, hfinal, hrel⟩
    · injection hEq with hr hΩ
      subst hr; subst hΩ
      exact Or.inl ⟨Ω'.applySubst sub, rfl⟩
    · injection hEq with hr hΩ
      subst hr; subst hΩ
      exact Or.inr ⟨Ω'.applySubst sub, Ω₁.applySubst sub, rfl,
        hfinal.applySubst hinj, hrel.applySubst hinj⟩

/-- **Lemma D.2 (`BorrowChecks.shiftVars`)**:
    Shifting all declared and body variables of `fd` by `k` preserves `BorrowChecks prog`. -/
theorem BorrowChecks.shiftVars {prog : Prog} {fd : FunDecl} (k : Nat)
    (hbc : BorrowChecks prog fd) :
    BorrowChecks prog (fd.shiftVars k) := by
  rw [FunDecl.shiftVars_eq_renameVars]
  exact hbc.renameVars (IdSubst.Injective.ofShiftVar k).var

/-! ### Concrete / Plain Symbolic-Value Instantiation (`State.substSym`) -/

@[simp]
theorem Val.substSym_eq_self_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true)
    (σ : SymId) (w : Val) :
    Val.substSym σ w v = v :=
  Val.substSym_of_not_containsSym (Val.containsSym_false_of_isConcrete hv σ) w

@[simp]
theorem State.findAbs?_substSym (Ω : State) (σ : SymId) (w : Val) (absId : AbsId) :
    (Ω.substSym σ w).findAbs? absId = (Ω.findAbs? absId).map (RegionAbs.substSym σ w) := by
  simp only [State.findAbs?, State.substSym]
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hId : (B.substSym σ w).absId = B.absId := rfl
    rw [hId]
    cases B.absId == absId
    · exact ih
    · rfl

theorem State.lookup_substSym {Ω : State} {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (σ : SymId) (w : Val) :
    (Ω.substSym σ w).lookup h = some (Val.substSym σ w v) := by
  induction h generalizing v with
  | id i =>
    simp only [State.lookup] at hlook ⊢
    simp [hlook]
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substSym] at hlook ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      simp [RegionAbs.substSym, hlook]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      simp [ih hpair, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      simp [ih hpair, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      simp [ih hleft, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      simp [ih hright, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      simp [ih hbor, Val.substSym]
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      simp [ih hloan, Val.substSym]

theorem State.update_substSym {Ω Ω' : State} {h : Hole} {v : Val}
    (hupd : Ω.update h v = some Ω') (σ : SymId) (w : Val) :
    (Ω.substSym σ w).update h (Val.substSym σ w v) = some (Ω'.substSym σ w) := by
  induction h generalizing v Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd ⊢
    subst hupd
    apply State.ext
    · intro i'
      by_cases heq : i' = i
      · subst heq; simp
      · have hbeq : (i' == i) = Bool.false := beq_false_of_ne heq
        simp [hbeq]
    · rfl
  | abs absId idx =>
    simp only [State.update, State.findAbs?_substSym] at hupd ⊢
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind, Option.map_some, RegionAbs.substSym, List.length_map] at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlt
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp only [hlt, ↓reduceIte, Option.some.injEq]
      apply State.ext
      · intro i; rfl
      · simp only [State.updateAbsVals, State.substSym, List.map_map]
        congr 1
        ext B
        by_cases hB : B.absId = absId
        · simp [RegionAbs.substSym, hB, List.map_set]
        · simp [RegionAbs.substSym, hB]
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rw [State.lookup_substSym hpair σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      rw [State.lookup_substSym hpair σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₁ hleft
      rw [State.lookup_substSym hleft σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i v₀ τ₀ hright
      rw [State.lookup_substSym hright σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hbor
      rw [State.lookup_substSym hbor σ w]
      exact ih hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloan
      rw [State.lookup_substSym hloan σ w]
      exact ih hupd

theorem State.update_lookup_self_of_not_insideAbs_eq {Ω : State} {h : Hole} {w : Val}
    (hnotAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some w) :
    Ω.update h w = some Ω := by
  induction h generalizing w with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq]
    apply State.ext
    · intro i'
      by_cases heq : i' = i
      · subst heq; simp [hlook]
      · have hbeq : (i' == i) = Bool.false := beq_false_of_ne heq
        simp [hbeq]
    · rfl
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update]
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      exact ih hnotAbs hpair
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; cases hlook
      exact ih hnotAbs hleft
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; cases hlook
      exact ih hnotAbs hright
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      exact ih hnotAbs hbor
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      exact ih hnotAbs hloan

/-- If `σ` is fresh in `Ω`, replacing the value `w` at hole `h` (outside region abstractions)
    with `.sym σ τ` (where `w.sizeof = τ.sizeof`) and then substituting `w` for `σ` recovers `Ω` identically. -/
theorem State.substSym_update_sym_of_freshSym {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId} {τ : Ty}
    (hnotAbs : h.insideAbs = Bool.false)
    (hfresh : Ω.FreshSym σ) (hlook : Ω.lookup h = some w)
    (hupd : Ω.update h (.sym σ τ) = some Ω') (hsize : w.sizeof = τ.sizeof := by rfl) :
    Ω'.substSym σ w = Ω := by
  have hupd_sym := State.update_substSym hupd σ w
  rw [State.substSym_of_freshSym hfresh w] at hupd_sym
  simp only [Val.substSym, beq_self_eq_true, hsize, Bool.and_self, ↓reduceIte] at hupd_sym
  rw [State.update_lookup_self_of_not_insideAbs_eq hnotAbs hlook] at hupd_sym
  exact Option.some.inj hupd_sym.symm

end LeanDev.LLBCSharp
