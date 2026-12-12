import LeanDev.LLBCSharp.IrisWP.ReorgNestedWFBridge
import LeanDev.LLBCSharp.StateWF.DagWF

/-!
# Pure WF Bridge for Stage 2b DAG Reorganization (`ReorgDagWFBridge`)

Companion module to `ReorgNestedWFBridge` proving `PartialStateWF`, `StateProjWF`,
and `NestedReorgBaseWF` preservation across the two new Stage 2b `ReorgITreeM` rules:
1. `expandSymRefMutNested_preserves_nestedReorgBaseWF`
2. `splitPendingMutBorrowMulti_preserves_nestedReorgBaseWF`
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-! ## Section 0: Shared Small Helpers -/

section Helpers

private theorem abs_eq_of_nodup_id_dag {As : List RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
    {A₁ A₂ : RegionAbs} (h₁ : A₁ ∈ As) (h₂ : A₂ ∈ As) (hid : A₁.absId = A₂.absId) :
    A₁ = A₂ :=
  abs_eq_of_nodup_absId hnodup h₁ h₂ hid

private theorem list_sum_eq_zero_iff_dag {xs : List Nat} : xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.mem_cons]
    constructor
    · intro h y hy
      rcases hy with rfl | hy
      · omega
      · exact ih.mp (by omega) y hy
    · intro h
      have hx : x = 0 := h x (.inl rfl)
      have hxs : xs.sum = 0 := ih.mpr fun y hy => h y (.inr hy)
      omega

private theorem state_update_step_exists_dag {Ω Ω' : State} {h : Hole} {δ : ValStep} {w : Val}
    (hupd : Ω.update (.step h δ) w = some Ω') : ∃ w', Ω.update h w' = some Ω' := by
  cases δ <;> simp only [State.update] at hupd <;>
    (split at hupd
     · exact ⟨_, hupd⟩
     · contradiction)

private theorem state_abs_map_absId_update_dag {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h generalizing Ω Ω' w with
  | id _ => simp [State.update] at hupd; subst hupd; rfl
  | abs aid idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd
      · cases hupd; simp only [State.updateAbsVals, List.map_map, Function.comp_def]
        exact List.map_congr_left fun B _ => by split <;> rfl
      · cases hupd
  | step h δ ih =>
    obtain ⟨w', hsub⟩ := state_update_step_exists_dag hupd
    exact ih hsub

private theorem state_abs_map_id_projs_update_dag {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
  induction h generalizing Ω Ω' w with
  | id _ => simp [State.update] at hupd; subst hupd; rfl
  | abs aid idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd
      · cases hupd; simp only [State.updateAbsVals, List.map_map, Function.comp_def]
        exact List.map_congr_left fun B _ => by split <;> rfl
      · cases hupd
  | step h δ ih =>
    obtain ⟨w', hsub⟩ := state_update_step_exists_dag hupd
    exact ih hsub

private theorem state_abs_map_projs_update_dag {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  have := congrArg (List.map Prod.snd) (state_abs_map_id_projs_update_dag hupd)
  simpa [List.map_map, Function.comp_def] using this

private theorem regionAbs_eq_of_findAbs_dag {Ω : State} (hall : Ω.AllUniqueAbs)
    {aid : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (hB : B ∈ Ω.abs) (hBeq : (B.absId == aid) = Bool.true) :
    B = A := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : RegionAbs => C.absId == aid) hfind)
  exact abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hfind)
    ((beq_iff_eq.mp hBeq).trans hAid.symm)

private theorem absSumCnt_pos_of_mem_dag {f : Val → Nat} {A : RegionAbs} {As : List RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) (hpos : 0 < f v) : 0 < absSumCnt f As := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt_cons]
    rcases List.mem_cons.mp hA with rfl | hA'
    · have h1 : f v ≤ listSumCnt f A.vals := by
        have hv' : v ∈ A.vals := hv
        generalize A.vals = vs at hv'
        induction vs with
        | nil => cases hv'
        | cons z zs ihz =>
          simp only [listSumCnt, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hv' with rfl | hmem
          · omega
          · have := ihz hmem; dsimp only [listSumCnt] at this; omega
      omega
    · have := ih hA'; omega

private theorem not_stateSymBType_of_replace_symB_dag {Ω Ω₁ : State} {h : Hole} {τ₀ : Ty} {w : Val}
    (_hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym)
    {σ : SymId} (hlook : Ω.lookup h = some (.symB σ τ₀)) (hupd : Ω.update h w = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (hw_sym : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false) :
    ∀ τ, ¬ stateContainsAnySymWithTy Ω₁ σ τ := by
  have hw_cnt : w.countSym σ = 0 := by
    cases hc : w.countSym σ with
    | zero => rfl
    | succ k =>
      exfalso
      have hw_c : w.containsSym σ = Bool.true := Val.containsSym_iff_countSym_pos.mpr (by omega)
      have ⟨τ, hτ⟩ : ∃ τ, valContainsAnySymWithTy w σ τ = Bool.true := by
        clear _hall hu hlook hupd huniq hw_sym hc k
        induction w with
        | sym σ' τ' | symB σ' τ' =>
          simp only [Val.containsSym, beq_iff_eq] at hw_c
          exact ⟨τ', by simp [valContainsAnySymWithTy, hw_c]⟩
        | pair a b iha ihb =>
          simp only [Val.containsSym, Bool.or_eq_true] at hw_c
          rcases hw_c with ha | hb
          · obtain ⟨τ, hτ⟩ := iha ha; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
          · obtain ⟨τ, hτ⟩ := ihb hb; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
        | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
          simp only [Val.containsSym] at hw_c
          obtain ⟨τ, hτ⟩ := ih hw_c; exact ⟨τ, by simp [valContainsAnySymWithTy, hτ]⟩
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          cases hw_c
      rw [hw_sym τ] at hτ; cases hτ
  have hu_pos : 1 ≤ (Val.symB σ τ₀).countSym σ := by simp [Val.countSym]
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance (valStepAdditive_countSym σ) hlook hupd huniq
  have ⟨hcnt, hpair, habs, hcross⟩ := (atMostOneSym_iff).mp (hu σ)
  have hz₁ : IsZeroOf (Val.countSym σ) Ω₁ := by
    cases hin : h.insideAbs with
    | false =>
      obtain ⟨id₀, v₀, v₀', hv₀, hΩ₁, hle, heq⟩ := hfalse hin
      have hv₀_le := hcnt id₀ v₀ hv₀
      have hv₀'_z : v₀'.countSym σ = 0 := by omega
      have hv₀_pos : 1 ≤ v₀.countSym σ := by omega
      rw [hΩ₁]
      refine ⟨fun id' z hg' => ?_, ?_⟩
      · by_cases hid : id' = id₀
        · subst hid; rw [State.set_self] at hg'; cases hg'; exact hv₀'_z
        · rw [State.set_ne _ _ hid] at hg'; exact hpair id₀ id' v₀ z (Ne.symm hid) hv₀ hg' hv₀_pos
      · simp only [State.set_abs]
        cases ha : absSumCnt (Val.countSym σ) Ω.abs with
        | zero => rfl
        | succ m => exfalso; exact hcross ⟨⟨id₀, v₀, hv₀, hv₀_pos⟩, by omega⟩
    | true =>
      obtain ⟨henv, hle, heq⟩ := htrue hin
      have habs'_z : absSumCnt (Val.countSym σ) Ω₁.abs = 0 := by omega
      have habs_pos : 1 ≤ absSumCnt (Val.countSym σ) Ω.abs := by omega
      refine ⟨fun id' z hg' => ?_, habs'_z⟩
      have hg : Ω id' = some z := by simpa [State.get?, henv] using hg'
      cases hz_c : z.countSym σ with
      | zero => rfl
      | succ k => exfalso; exact hcross ⟨⟨id', z, hg, by omega⟩, habs_pos⟩
  intro τ hc₁
  rcases hc₁ with ⟨id', z, hg', hcz⟩ | ⟨A', hA', z, hz, hcz⟩
  · have hpos := valCountSym_pos_of_valContainsAnySymWithTy hcz
    rw [hz₁.1 id' z hg'] at hpos; omega
  · have hpos := valCountSym_pos_of_valContainsAnySymWithTy hcz
    have hpos_abs := absSumCnt_pos_of_mem_dag hA' hz hpos
    rw [hz₁.2] at hpos_abs; omega

private theorem val_containsLoanMut_of_mem_activeLoansMutData_dag {v : Val} {ℓ : Loan} {dty : DataTy}
    (hm : (ℓ, dty) ∈ v.activeLoansMutData) : v.containsLoanMut ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.activeLoansMutData] at hm
  | loanMut ℓ' _ =>
    simp only [Val.activeLoansMutData, List.mem_singleton] at hm
    obtain ⟨rfl, _⟩ := Prod.mk.inj hm
    simp [Val.containsLoanMut]
  | pair a b iha ihb =>
    simp only [Val.activeLoansMutData, List.mem_append] at hm
    simp only [Val.containsLoanMut, Bool.or_eq_true]
    exact hm.imp iha ihb
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    exact ih hm

private theorem mem_le_listSumCnt_dag {cnt : Val → Nat} {w : Val} {vs : List Val}
    (hw : w ∈ vs) : cnt w ≤ listSumCnt cnt vs := by
  induction vs with
  | nil => cases hw
  | cons z zs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hmem
    · omega
    · have := ih hmem; dsimp only [listSumCnt] at this; omega

private theorem mem_le_absSumCnt_dag {cnt : Val → Nat} {A : RegionAbs} {As : List RegionAbs}
    (hA : A ∈ As) : listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | hmem
    · omega
    · have := ih hmem; dsimp only [absSumCnt] at this; omega

private theorem val_activeLoansMutData_nodup_of_unique_dag {v : Val}
    (huniq : ∀ ℓ', v.countLoanMut ℓ' ≤ 1) :
    (v.activeLoansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup ∧
      ∀ p ∈ v.activeLoansMutData, 1 ≤ v.countLoanMut p.1 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    exact ⟨.nil, fun _ h => by cases h⟩
  | loanMut ℓ τ =>
    exact ⟨by simp [Val.activeLoansMutData], fun p hp => by
      simp only [Val.activeLoansMutData, List.mem_singleton] at hp; subst hp; simp [Val.countLoanMut]⟩
  | left w _ ih | right w _ ih | borrowMut _ w ih | loanShr _ w ih =>
    exact ih huniq
  | pair v₀ v₁ ih₀ ih₁ =>
    have hu0 : ∀ ℓ', v₀.countLoanMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countLoanMut] at this; omega
    have hu1 : ∀ ℓ', v₁.countLoanMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countLoanMut] at this; omega
    obtain ⟨nd0, hm0⟩ := ih₀ hu0
    obtain ⟨nd1, hm1⟩ := ih₁ hu1
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Val.activeLoansMutData, List.map_append, List.nodup_append]
      refine ⟨nd0, nd1, fun k hk0 y hk1 heq => ?_⟩
      rw [← heq] at hk1
      obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
      obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
      injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
      have := huniq ℓ₁; have := hm0 _ h0; have := hm1 _ h1
      simp only [Val.countLoanMut] at *; omega
    · rcases List.mem_append.mp hp with h | h
      · have := hm0 p h; simp only [Val.countLoanMut]; omega
      · have := hm1 p h; simp only [Val.countLoanMut]; omega

private theorem loansMutData_slot_nodup_of_unique_dag {vs : List Val}
    (huniq : ∀ ℓ', listSumCnt (Val.countLoanMut ℓ') vs ≤ 1) :
    ((vs.flatMap Val.activeLoansMutData).map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := by
  induction vs with
  | nil => exact .nil
  | cons v vs' ih =>
    have hu_v : ∀ ℓ', v.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this; omega
    have hu_vs : ∀ ℓ', listSumCnt (Val.countLoanMut ℓ') vs' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this
      dsimp only [listSumCnt]; omega
    obtain ⟨nd_v, hm_v⟩ := val_activeLoansMutData_nodup_of_unique_dag hu_v
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨nd_v, ih hu_vs, fun k hk0 y hk1 heq => ?_⟩
    rw [← heq] at hk1
    obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
    obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
    injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
    obtain ⟨w, hw, hw1⟩ := List.mem_flatMap.mp h1
    have hu_w : ∀ ℓ', w.countLoanMut ℓ' ≤ 1 := fun ℓ' =>
      Nat.le_trans (mem_le_listSumCnt_dag hw) (hu_vs ℓ')
    have hm1 := (val_activeLoansMutData_nodup_of_unique_dag hu_w).2 _ hw1
    have hsum_w : 1 ≤ listSumCnt (Val.countLoanMut ℓ₁) vs' := Nat.le_trans hm1 (mem_le_listSumCnt_dag hw)
    have hsum_full := huniq ℓ₁
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hsum_full
    have hmv := hm_v _ h0; dsimp only at hmv hm1
    have hsw' : listSumCnt (Val.countLoanMut ℓ₁) vs' = (List.map (Val.countLoanMut ℓ₁) vs').sum := rfl
    omega

private theorem val_activeBorrowsMutData_nodup_of_unique_dag {v : Val}
    (huniq : ∀ ℓ', v.countBorrowMut ℓ' ≤ 1) :
    (v.activeBorrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup ∧
      ∀ p ∈ v.activeBorrowsMutData, 1 ≤ v.countBorrowMut p.1 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    exact ⟨.nil, fun _ h => by cases h⟩
  | left w _ ih | right w _ ih | loanShr _ w ih =>
    exact ih huniq
  | borrowMut ℓ w _ =>
    exact ⟨by simp [Val.activeBorrowsMutData], fun p hp => by
      simp only [Val.activeBorrowsMutData, List.mem_singleton] at hp; subst hp
      simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte]; omega⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    have hu0 : ∀ ℓ', v₀.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countBorrowMut] at this; omega
    have hu1 : ∀ ℓ', v₁.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countBorrowMut] at this; omega
    obtain ⟨nd0, hm0⟩ := ih₀ hu0
    obtain ⟨nd1, hm1⟩ := ih₁ hu1
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Val.activeBorrowsMutData, List.map_append, List.nodup_append]
      refine ⟨nd0, nd1, fun k hk0 y hk1 heq => ?_⟩
      rw [← heq] at hk1
      obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
      obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
      injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
      have := huniq ℓ₁; have := hm0 _ h0; have := hm1 _ h1
      simp only [Val.countBorrowMut] at *; omega
    · rcases List.mem_append.mp hp with h | h
      · have := hm0 p h; simp only [Val.countBorrowMut]; omega
      · have := hm1 p h; simp only [Val.countBorrowMut]; omega

private theorem borrowsMutData_slot_nodup_of_unique_dag {vs : List Val}
    (huniq : ∀ ℓ', listSumCnt (Val.countBorrowMut ℓ') vs ≤ 1) :
    ((vs.flatMap Val.activeBorrowsMutData).map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := by
  induction vs with
  | nil => exact .nil
  | cons v vs' ih =>
    have hu_v : ∀ ℓ', v.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this; omega
    have hu_vs : ∀ ℓ', listSumCnt (Val.countBorrowMut ℓ') vs' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this
      dsimp only [listSumCnt]; omega
    obtain ⟨nd_v, hm_v⟩ := val_activeBorrowsMutData_nodup_of_unique_dag hu_v
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨nd_v, ih hu_vs, fun k hk0 y hk1 heq => ?_⟩
    rw [← heq] at hk1
    obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
    obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
    injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
    obtain ⟨w, hw, hw1⟩ := List.mem_flatMap.mp h1
    have hu_w : ∀ ℓ', w.countBorrowMut ℓ' ≤ 1 := fun ℓ' =>
      Nat.le_trans (mem_le_listSumCnt_dag hw) (hu_vs ℓ')
    have hm1 := (val_activeBorrowsMutData_nodup_of_unique_dag hu_w).2 _ hw1
    have hsum_w : 1 ≤ listSumCnt (Val.countBorrowMut ℓ₁) vs' := Nat.le_trans hm1 (mem_le_listSumCnt_dag hw)
    have hsum_full := huniq ℓ₁
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hsum_full
    have hmv := hm_v _ h0; dsimp only at hmv hm1
    have hsw' : listSumCnt (Val.countBorrowMut ℓ₁) vs' = (List.map (Val.countBorrowMut ℓ₁) vs').sum := rfl
    omega

private theorem projBorrows_filterMap_nodup_dag {ps : List AbsProj}
    (hnd : (ps.map AbsProj.symId).Nodup)
    (honly : ∀ p ∈ ps, ∃ σ τ_s R, p = .projBorrows σ τ_s R) :
    (ps.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.filterMap_cons]
    have hrest := ih hnd.2 (fun q hq => honly q (.tail _ hq))
    cases hp : p.projBorrowsSlotData? with
    | none => exact hrest
    | some k =>
      rw [List.nodup_cons]; refine ⟨fun hk => hnd.1 ?_, hrest⟩
      obtain ⟨q, hq, hqk⟩ := List.mem_filterMap.mp hk
      obtain ⟨σ_p, τ_p, R_p, rfl⟩ := honly p (.head _)
      obtain ⟨σ_q, τ_q, R_q, rfl⟩ := honly q (.tail _ hq)
      simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp hqk
      obtain ⟨_, _, rfl⟩ := hp; obtain ⟨_, _, heq⟩ := hqk
      injection heq with hkey _; injection hkey with hσ _
      exact List.mem_map.mpr ⟨.projBorrows σ_q τ_q R_q, hq, hσ⟩

private theorem valContainsSymB_le_countSym_dag {σ : SymId} {u : Val}
    (h : valContainsSymB σ u = Bool.true) : 1 ≤ u.countSym σ := by
  induction u with
  | symB _ _ => simp [valContainsSymB] at h; simp [Val.countSym, h]
  | pair a b iha ihb =>
    simp only [valContainsSymB, Bool.or_eq_true] at h; simp only [Val.countSym]
    rcases h with ha | hb; have := iha ha; omega; have := ihb hb; omega
  | left a _ iha | right a _ iha | borrowMut _ a iha | loanShr _ a iha =>
    exact iha h
  | _ => cases h

private theorem stateContainsSymB_of_lookup_dag {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hc : valContainsSymB σ u = Bool.true) :
    (∃ id v, Ω id = some v ∧ valContainsSymB σ v = Bool.true) ∨
    (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsSymB σ v = Bool.true) := by
  induction h generalizing u with
  | id i => exact .inl ⟨i, u, hlook, hc⟩
  | abs aid idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? aid with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf] at hlook
      exact .inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hc⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hm; cases hlook
      exact ih hm (by simp [valContainsSymB, hc])

end Helpers

/-! ## Section 1: `expandSymRefMutNested` Preserves `PartialStateWF`, `StateProjWF`, & `NestedReorgBaseWF` -/

section ExpandSymRefMutNestedWF

private theorem expandSymRefMutNested_preserves_partialStateWF
    {Ω Ω₁ : State} {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    (hΩ : PartialStateWF Ω) (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hfreshLoan : Ω.FreshLoan ℓ) (hfreshSym₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner) :
    PartialStateWF (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) := by
  have h_all₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [state_abs_map_absId_update_dag hupd]; exact hΩ.allUniqueAbs
  have h_noMixed₁ : Ω₁.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanShr] at hpos
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
      rcases State.AnyValTree.of_update hupd hlm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fLoanMut] at hpos
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
      rcases State.AnyValTree.of_update hupd hbm' with h₀ | hpos
      · exact h₀
      · simp [Val.treeSum, fBorMut] at hpos
        by_cases heq : ℓ' = ℓ
        · subst heq; exact False.elim (hfreshLoan (State.containsLoan_of_containsLoanShr hshr_Ω))
        · simp_all
  have h_sym₁ : Ω₁.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]; have hadd := valStepAdditive_countSym σ'
    by_cases h0 : σ' = σ₀
    · exact AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfreshSym₀) hlook hupd huniq
        (by simp [Val.countSym, h0])
    · exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le hadd hlook hupd huniq
        (by simp [Val.countSym, beq_false_of_ne h0])
  have h_lm₁ : Ω₁.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
      (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
  have h_bm₁ : Ω₁.UniqueBorrowMut := fun ℓ' => by
    rw [atMostOneBorrowMut_iff]; have hadd := valStepAdditive_countBorrowMut ℓ'
    by_cases heq : ℓ' = ℓ
    · exact AtMostOneOf.of_zero_update hadd (heq ▸ isZeroOf_countBorrowMut_of_freshLoan hfreshLoan)
        hlook hupd huniq (by simp [Val.countBorrowMut, heq])
    · exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le hadd hlook hupd huniq
        (by simp [Val.countBorrowMut, beq_false_of_ne heq])
  have h_ns₁ : Ω₁.NoStackedLoanShr := hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl)
  have h_ev₁ : Ω₁.EnvIsEnvVal := hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)
  have h_slt₁ : Ω₁.SharedLoansTyped := fun ℓ' =>
    let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
    ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
        (Or.inr (.refMut r 0 (EqUpToRegions.refl τ₀))) (Nat.zero_le 0),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.le_refl 0)⟩
  let Ω' := Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀
  have hAid : A_owner.absId = ownerId := by simpa [State.findAbs?] using List.find?_some howner
  have hupdAbs_mem : ∀ B ∈ Ω'.abs, (B.vals = A_owner.vals ++ [.loanMut ℓ τ₀]) ∨
      ∃ B₀ ∈ Ω₁.abs, B.vals = B₀.vals := by
    intro B hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : B₀.absId = ownerId
    · have hBA := abs_eq_of_nodup_id_dag h_all₁ hB₀ (List.mem_of_find?_eq_some howner) (hBeq.trans hAid.symm)
      subst hBA; simp [hBeq]
    · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]
      exact .inr ⟨B₀, hB₀, rfl⟩
  have h_all' : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    have hmap : Ω'.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId := by
      simp only [Ω', State.expandSymRefMutNestedProjs, List.map_map, Function.comp_def]
      exact List.map_congr_left fun B _ => by split <;> rfl
    rw [hmap]; exact h_all₁
  have h_absSum_eq : ∀ (cnt : Val → Nat), cnt (.loanMut ℓ τ₀) = 0 →
      absSumCnt cnt Ω'.abs = absSumCnt cnt Ω₁.abs := fun cnt hcz => by
    simp only [Ω', State.expandSymRefMutNestedProjs, absSumCnt, List.map_map, Function.comp_def]
    congr 1; refine List.map_congr_left fun B hB => ?_
    by_cases hBeq : B.absId = ownerId
    · have hBA := abs_eq_of_nodup_id_dag h_all₁ hB (List.mem_of_find?_eq_some howner) (hBeq.trans hAid.symm)
      subst hBA; simp [hBeq, listSumCnt, hcz]
    · simp [beq_false_of_ne hBeq]
  have h_absSum_add : ∀ (cnt : Val → Nat),
      absSumCnt cnt Ω'.abs = absSumCnt cnt Ω₁.abs + cnt (.loanMut ℓ τ₀) := fun cnt => by
    have hfind : A_owner ∈ Ω₁.abs := List.mem_of_find?_eq_some howner
    have hnd : (Ω₁.abs.map RegionAbs.absId).Nodup := h_all₁
    clear h_noMixed₁ h_sym₁ h_lm₁ h_bm₁ h_ns₁ h_ev₁ h_slt₁ h_all' hupdAbs_mem h_absSum_eq
    change absSumCnt cnt (Ω₁.abs.map fun B =>
        if B.absId == ownerId then
          { B with vals := B.vals ++ [.loanMut ℓ τ₀], projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
        else { B with projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }) =
      absSumCnt cnt Ω₁.abs + cnt (.loanMut ℓ τ₀)
    generalize Ω₁.abs = abs at hfind hnd ⊢
    induction abs with
    | nil => cases hfind
    | cons B Bs ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hfind with hBA | hB'
      · subst hBA
        have hsum_rest : absSumCnt cnt (Bs.map fun C => if C.absId == ownerId then
              { C with vals := C.vals ++ [.loanMut ℓ τ₀], projs := C.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
            else { C with projs := C.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }) =
            absSumCnt cnt Bs := by
          simp only [absSumCnt, List.map_map, Function.comp_def]
          congr 1; refine List.map_congr_left fun C hC => ?_
          have hne : C.absId ≠ ownerId := fun e => hnd.1 (by
            have : A_owner.absId ∈ List.map RegionAbs.absId Bs := by rw [hAid, ← e]; exact List.mem_map_of_mem hC
            exact this)
          simp [beq_false_of_ne hne]
        simp only [List.map_cons, absSumCnt_cons, hAid, beq_self_eq_true, ↓reduceIte, hsum_rest]
        simp only [listSumCnt, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        omega
      · have hne : B.absId ≠ ownerId := fun e => hnd.1 (by simpa [e, ← hAid] using List.mem_map_of_mem hB')
        have ih' := ih hB' hnd.2
        simp only [List.map_cons, absSumCnt_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega
  have h_noMixed' : Ω'.NoMixedLoans := fun ℓ' hshr => by
    have hshr₁ : Ω₁.containsLoanShr ℓ' := by
      rcases hshr with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hupdAbs_mem B hB with hval_eq | ⟨B₀, hB₀, hval_eq⟩
        · simp only [RegionAbs.containsLoanShr, hval_eq, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsLoanShr] at hc
          exact .inr ⟨A_owner, List.mem_of_find?_eq_some howner, hc⟩
        · exact .inr ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanShr, hval_eq] using hc⟩
    obtain ⟨hlm₁, hbm₁⟩ := h_noMixed₁ ℓ' hshr₁
    have hne : ℓ' ≠ ℓ := fun heq => by
      subst heq
      have ht := (State.containsLoanShr_iff_anyValTree _ _).mp hshr₁
      rcases State.AnyValTree.of_update hupd ht with h₀ | hpos
      · exact hfreshLoan (State.containsLoan_of_containsLoanShr ((State.containsLoanShr_iff_anyValTree _ _).mpr h₀))
      · simp [Val.treeSum, fLoanShr] at hpos
    refine ⟨fun hlm' => hlm₁ ?_, fun hbm' => hbm₁ ?_⟩
    · rcases hlm' with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hupdAbs_mem B hB with hval_eq | ⟨B₀, hB₀, hval_eq⟩
        · simp only [RegionAbs.containsLoanMut, hval_eq, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsLoanMut, beq_false_of_ne hne] at hc
          exact .inr ⟨A_owner, List.mem_of_find?_eq_some howner, hc⟩
        · exact .inr ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanMut, hval_eq] using hc⟩
    · rcases hbm' with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hupdAbs_mem B hB with hval_eq | ⟨B₀, hB₀, hval_eq⟩
        · simp only [RegionAbs.containsBorrowMut, hval_eq, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false, Val.containsBorrowMut] at hc
          exact .inr ⟨A_owner, List.mem_of_find?_eq_some howner, hc⟩
        · exact .inr ⟨B₀, hB₀, by simpa [RegionAbs.containsBorrowMut, hval_eq] using hc⟩
  have h_sym' : Ω'.UniqueSym := fun σ' => by
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (h_sym₁ σ') with ⟨h1, h2, h3, h4⟩
    have heq := h_absSum_eq (Val.countSym σ') (by simp [Val.countSym])
    exact ⟨h1, h2, heq.symm ▸ h3, fun ⟨he, ha⟩ => h4 ⟨he, heq ▸ ha⟩⟩
  have h_lm' : Ω'.UniqueLoanMut := fun ℓ' => by
    rw [atMostOneLoanMut_iff]
    by_cases heq : ℓ' = ℓ
    · subst heq
      have hz₁ : IsZeroOf (Val.countLoanMut ℓ') Ω₁ :=
        (isZeroOf_countLoanMut_of_freshLoan hfreshLoan).of_update_zero
          (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
      have hcnt₁ : (Val.loanMut ℓ' τ₀).countLoanMut ℓ' = 1 := by simp [Val.countLoanMut]
      have habs' : absSumCnt (Val.countLoanMut ℓ') Ω'.abs = 1 := by
        rw [h_absSum_add, hz₁.2, hcnt₁]
      refine ⟨fun id v hg => ?_, fun id₁ id₂ v₁ v₂ _ h₁ h₂ hp₁ => ?_, by omega, fun ⟨⟨id, v, hg, hp⟩, _⟩ => ?_⟩
      · simp only [Ω', State.expandSymRefMutNestedProjs] at hg; rw [hz₁.1 id v hg]; omega
      · simp only [Ω', State.expandSymRefMutNestedProjs] at h₁
        rw [hz₁.1 id₁ v₁ h₁] at hp₁; omega
      · simp only [Ω', State.expandSymRefMutNestedProjs] at hg
        rw [hz₁.1 id v hg] at hp; omega
    · rcases (atMostOneLoanMut_iff).mp (h_lm₁ ℓ') with ⟨h1, h2, h3, h4⟩
      have heq_s := h_absSum_eq (Val.countLoanMut ℓ') (by simp [Val.countLoanMut, beq_false_of_ne heq])
      exact ⟨h1, h2, heq_s.symm ▸ h3, fun ⟨he, ha⟩ => h4 ⟨he, heq_s ▸ ha⟩⟩
  have h_bm' : Ω'.UniqueBorrowMut := fun ℓ' => by
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (h_bm₁ ℓ') with ⟨h1, h2, h3, h4⟩
    have heq_s := h_absSum_eq (Val.countBorrowMut ℓ') (by simp [Val.countBorrowMut])
    exact ⟨h1, h2, heq_s.symm ▸ h3, fun ⟨he, ha⟩ => h4 ⟨he, heq_s ▸ ha⟩⟩
  have h_ns' : Ω'.NoStackedLoanShr := by
    refine ⟨fun id v hg => h_ns₁.1 id v (by simpa [Ω', State.expandSymRefMutNestedProjs, State.get?] using hg),
      fun B hB v hv => ?_⟩
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : B₀.absId = ownerId
    · simp only [hBeq, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
      rcases hv with hvb | rfl
      · exact h_ns₁.2 B₀ hB₀ v hvb
      · rfl
    · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hv
      exact h_ns₁.2 B₀ hB₀ v hv
  have h_ev' : Ω'.EnvIsEnvVal := h_ev₁
  have h_slt' : Ω'.SharedLoansTyped := fun ℓ' => by
    obtain ⟨τ_ref, hzl, hzb⟩ := h_slt₁ ℓ'
    refine ⟨τ_ref, ⟨hzl.1, ?_⟩, ⟨hzb.1, ?_⟩⟩
    · rw [h_absSum_eq _ (by simp [Val.badLoanShrTy])]; exact hzl.2
    · rw [h_absSum_eq _ (by simp [Val.badBorrowShrResTy])]; exact hzb.2
  exact ⟨h_all', h_noMixed', h_sym', h_lm', h_bm', h_ns', h_ev', h_slt'⟩

private theorem expandSymRefMutNested_projLoansSlotData?_nodup {σ σ₀ : SymId} {r : RegionVar}
    {ps : List AbsProj}
    (hnd : (ps.filterMap AbsProj.projLoansSlotData?).Nodup)
    (hno₀ : ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ₀) :
    ((ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).filterMap AbsProj.projLoansSlotData?).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    have hnd_tl : (ps.filterMap AbsProj.projLoansSlotData?).Nodup := by
      rw [List.filterMap_cons] at hnd
      cases hp : p.projLoansSlotData? with
      | none => rw [hp] at hnd; exact hnd
      | some k => rw [hp, List.nodup_cons] at hnd; exact hnd.2
    have hrest := ih hnd_tl (fun q hq => hno₀ q (.tail _ hq))
    rw [List.flatMap_cons, List.filterMap_append, List.nodup_append]
    have hhead_nd : ((p.expandSymRefMutNested σ σ₀ r).filterMap AbsProj.projLoansSlotData?).Nodup := by
      have hlen_le : (p.expandSymRefMutNested σ σ₀ r).length ≤ 1 := by
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [AbsProj.expandSymRefMutNested]
        | projLoans _ τ' _ =>
          cases τ' <;> dsimp only [AbsProj.expandSymRefMutNested] <;>
            (repeat' split) <;> simp
      cases hq : p.expandSymRefMutNested σ σ₀ r with
      | nil => exact .nil
      | cons x xs =>
        rw [hq, List.length_cons] at hlen_le
        have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
        subst hxs
        rw [List.filterMap_cons, List.filterMap_nil]
        cases AbsProj.projLoansSlotData? x with
        | none => exact .nil
        | some _ => exact List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
    refine ⟨hhead_nd, hrest, fun k hk0 y hk1 heq => ?_⟩
    rw [← heq] at hk1
    obtain ⟨q₀, hq₀, hsd₀⟩ := List.mem_filterMap.mp hk0
    rw [List.mem_filterMap] at hk1
    obtain ⟨q₁, hq₁, hsd₁⟩ := hk1
    rw [List.mem_flatMap] at hq₁
    obtain ⟨p₁, hp₁, hqp₁⟩ := hq₁
    have hslot_eq : p.projLoansSlotData? = p₁.projLoansSlotData? ∧ p.projLoansSlotData?.isSome = Bool.true := by
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.expandSymRefMutNested] at hq₀; subst hq₀; simp [AbsProj.projLoansSlotData?] at hsd₀
      | projLoans σ_a τ_a R_a =>
        cases p₁ with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [AbsProj.expandSymRefMutNested] at hqp₁; subst hqp₁; simp [AbsProj.projLoansSlotData?] at hsd₁
        | projLoans σ_b τ_b R_b =>
          have hcase_a : (q₀ = .projLoans σ_a τ_a R_a ∧ σ_a ≠ σ₀) ∨
              (∃ r_a τ₀_a, τ_a = .refMut r_a τ₀_a ∧ q₀ = .projLoans σ₀ τ₀_a R_a ∧ σ_a = σ ∧
                R_a.contains r_a = Bool.false) := by
            have hne_a := hno₀ (.projLoans σ_a τ_a R_a) (.head _) rfl
            cases τ_a with
            | refMut r_a τ₀_a =>
              dsimp only [AbsProj.expandSymRefMutNested] at hq₀
              split at hq₀
              · rename_i hs; rw [beq_iff_eq] at hs
                by_cases hrc : R_a.contains r_a = Bool.true
                · rw [hrc] at hq₀; simp only [ite_true] at hq₀; cases hq₀
                · have hrf : R_a.contains r_a = Bool.false := Bool.eq_false_iff.mpr hrc
                  simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hq₀
                  split at hq₀
                  · simp only [List.mem_singleton] at hq₀; exact .inr ⟨r_a, τ₀_a, rfl, hq₀, hs, hrf⟩
                  · cases hq₀
              · simp only [List.mem_singleton] at hq₀; exact .inl ⟨hq₀, hne_a⟩
            | _ => simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hq₀; exact .inl ⟨hq₀, hne_a⟩
          have hcase_b : (q₁ = .projLoans σ_b τ_b R_b ∧ σ_b ≠ σ₀) ∨
              (∃ r_b τ₀_b, τ_b = .refMut r_b τ₀_b ∧ q₁ = .projLoans σ₀ τ₀_b R_b ∧ σ_b = σ ∧
                R_b.contains r_b = Bool.false) := by
            have hne_b := hno₀ (.projLoans σ_b τ_b R_b) (.tail _ hp₁) rfl
            cases τ_b with
            | refMut r_b τ₀_b =>
              dsimp only [AbsProj.expandSymRefMutNested] at hqp₁
              split at hqp₁
              · rename_i hs; rw [beq_iff_eq] at hs
                by_cases hrc : R_b.contains r_b = Bool.true
                · rw [hrc] at hqp₁; simp only [ite_true] at hqp₁; cases hqp₁
                · have hrf : R_b.contains r_b = Bool.false := Bool.eq_false_iff.mpr hrc
                  simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hqp₁
                  split at hqp₁
                  · simp only [List.mem_singleton] at hqp₁; exact .inr ⟨r_b, τ₀_b, rfl, hqp₁, hs, hrf⟩
                  · cases hqp₁
              · simp only [List.mem_singleton] at hqp₁; exact .inl ⟨hqp₁, hne_b⟩
            | _ => simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hqp₁; exact .inl ⟨hqp₁, hne_b⟩
          rcases hcase_a with ⟨rfl, ha⟩ | ⟨r_a, τ₀_a, rfl, rfl, rfl, hra⟩ <;>
            rcases hcase_b with ⟨rfl, hb⟩ | ⟨r_b, τ₀_b, rfl, rfl, hσb, hrb⟩
          · exact ⟨hsd₀.trans hsd₁.symm, by rw [hsd₀]; rfl⟩
          · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd₀ hsd₁
            obtain ⟨_, _, rfl⟩ := hsd₀; obtain ⟨_, _, heq_p⟩ := hsd₁
            have hkey := (Prod.mk.inj heq_p).1
            injection hkey with hσ; exact absurd hσ.symm ha
          · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd₀ hsd₁
            obtain ⟨_, _, rfl⟩ := hsd₀; obtain ⟨_, _, heq_p⟩ := hsd₁
            have hkey := (Prod.mk.inj heq_p).1
            injection hkey with hσ; exact absurd hσ hb
          · subst hσb
            simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd₀ hsd₁
            obtain ⟨d₀, hd₀, rfl⟩ := hsd₀; obtain ⟨d₁, hd₁, heq_p⟩ := hsd₁
            have hpair := Prod.mk.inj heq_p
            have hR : R_b = R_a := by injection hpair.1
            have hd_eq : d₁ = d₀ := hpair.2
            subst hR hd_eq
            have hgb_eq : giveBackDataTy? R_b (.refMut r_a τ₀_a) = giveBackDataTy? R_b (.refMut r_b τ₀_b) := by
              simp only [giveBackDataTy?, hra, hrb, Bool.false_eq_true, ↓reduceIte]
              exact hd₀.trans hd₁.symm
            refine ⟨?_, ?_⟩
            · simp only [AbsProj.projLoansSlotData?, hgb_eq]
            · simp only [AbsProj.projLoansSlotData?, giveBackDataTy?, hra, Bool.false_eq_true, ↓reduceIte,
                hd₀, Option.map_some, Option.isSome_some]
    cases hp_sd : p.projLoansSlotData? with
    | none => rw [hp_sd] at hslot_eq; cases hslot_eq.2
    | some k_p =>
      rw [List.filterMap_cons, hp_sd, List.nodup_cons] at hnd
      apply hnd.1
      rw [List.mem_filterMap]
      exact ⟨p₁, hp₁, hslot_eq.1.symm.trans hp_sd⟩

theorem StateProjWF.preserves_expandSymRefMutNested {Ω Ω₁ : State} {h : Hole} {ℓ : Loan}
    {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty} {ownerId : AbsId} {A_owner : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hnoRefInRef : τ₀.noRefInRef = Bool.true)
    (hfreshLoan : Ω.FreshLoan ℓ)
    (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner) :
    StateProjWF (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) := by
  let w := Val.borrowMut ℓ (.symB σ₀ τ₀)
  let Ω' := Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀
  have hne₀ : σ₀ ≠ σ := fun he => by
    subst he
    exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := .refMut r τ₀)
      (stateContainsAnySymWithTy_of_lookup hlook (by simp [valContainsAnySymWithTy])))
  have hw_σ : ∀ τ, valContainsAnySymWithTy w σ τ = Bool.false := fun τ => by
    simp [w, valContainsAnySymWithTy, beq_false_of_ne hne₀]
  have hno_any_σ := not_stateSymBType_of_replace_symB_dag hall hu hlook hupd huniq hw_σ
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [state_abs_map_absId_update_dag hupd]; exact hall
  have hprojs₁ := state_abs_map_projs_update_dag hupd
  have hidprojs₁ := state_abs_map_id_projs_update_dag hupd
  have hmem_owner : A_owner ∈ Ω₁.abs := List.mem_of_find?_eq_some howner
  have hno_σ₀ : ∀ A ∈ Ω₁.abs, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀ := by
    intro A hA p hp _ heq
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    apply hfresh₀
    refine .inr ⟨A₀, hA₀, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    refine .inr ⟨p, hpeq ▸ hp, ?_⟩
    cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  have hno_pb_σ₀ : ∀ A ∈ Ω₁.abs, ∀ s t R, AbsProj.projBorrows s t R ∈ A.projs → s ≠ σ₀ := by
    intro A hA s t R hpb heq
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hA)
    apply hfresh₀
    refine .inr ⟨A₀, hA₀, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨.projBorrows s t R, hpeq ▸ hpb, by simp [AbsProj.containsSym, heq]⟩
  have hin_nd₁ : ∀ A ∈ Ω₁.abs, A.inSlotData.Nodup :=
    RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by simp [Val.activeLoansMutData]) hproj.inSlotNodup
  have hout_nd₁ : ∀ A ∈ Ω₁.abs, A.outSlotData.Nodup :=
    RegionAbs.outSlotData_nodup_of_updateAbsVals_single (u := .symB σ (.refMut r τ₀)) (d := eraseTyData τ₀)
      hall hlook hupd hfreshLoan
      (by simp [Val.ty]) rfl rfl hproj.outSlotNodup
  have hno_loan₁ : ¬ Ω₁.containsLoanMut ℓ := fun hm => by
    have ht := (State.containsLoanMut_iff_anyValTree _ _).mp hm
    rcases State.AnyValTree.of_update hupd ht with h₀ | hpos
    · exact hfreshLoan (State.containsLoan_of_containsLoanMut ((State.containsLoanMut_iff_anyValTree _ _).mpr h₀))
    · simp [Val.treeSum, fLoanMut] at hpos
  have hin_nd' : ∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup := by
    intro A' hA'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    have hndB := hin_nd₁ B hB
    have hnd_projs : ((B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).filterMap
        AbsProj.projLoansSlotData?).Nodup := by
      have h1 := hndB
      simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, List.nodup_append] at h1
      exact expandSymRefMutNested_projLoansSlotData?_nodup h1.2.1 (hno_σ₀ B hB)
    have hdisj_key : ∀ {vs : List Val} {ps : List AbsProj},
        ∀ a ∈ (vs.flatMap Val.activeLoansMutData).map (fun x => (SlotKey.loan x.fst, x.snd)),
        ∀ b ∈ ps.filterMap AbsProj.projLoansSlotData?, a ≠ b := by
      intro vs ps a ha b hb heq
      obtain ⟨lm, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨p', _, hsd⟩ := List.mem_filterMap.mp hb
      cases p' with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.projLoansSlotData?] at hsd
      | projLoans _ _ _ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hsd
        obtain ⟨_, _, hkeq⟩ := hsd; rw [← hkeq] at heq; cases heq
    by_cases hBeq : (B.absId == ownerId) = Bool.true
    · simp only [hBeq, ↓reduceIte]
      have hBA : B = A_owner := regionAbs_eq_of_findAbs_dag hall₁ howner hB hBeq
      subst B
      have hnot_mem : ∀ dty, (ℓ, dty) ∉ A_owner.loansMutData := fun dty hm => by
        apply hno_loan₁
        refine .inr ⟨A_owner, hmem_owner, ?_⟩
        simp only [RegionAbs.loansMutData, List.mem_flatMap] at hm
        obtain ⟨v, hv, hvm⟩ := hm
        simp only [RegionAbs.containsLoanMut, List.any_eq_true]
        exact ⟨v, hv, val_containsLoanMut_of_mem_activeLoansMutData_dag hvm⟩
      have hnd_loans : ((A_owner.vals.flatMap Val.activeLoansMutData).map (fun x => (SlotKey.loan x.fst, x.snd)) ++
          ([Val.loanMut ℓ τ₀].flatMap Val.activeLoansMutData).map (fun x => (SlotKey.loan x.fst, x.snd))).Nodup := by
        have h1 := hndB
        simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, List.nodup_append] at h1
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.activeLoansMutData,
          List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨h1.1, List.nodup_cons.mpr ⟨by simp, .nil⟩, fun a ha b hb hxy => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb hxy
        rw [List.mem_map] at ha
        obtain ⟨⟨ℓ', dty'⟩, hm_lm, hkeq⟩ := ha
        have hℓ' : ℓ' = ℓ := SlotKey.loan.inj (Prod.mk.inj hkeq).1
        subst hℓ'
        exact hnot_mem dty' hm_lm
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
        List.flatMap_append, List.map_append]
      refine List.nodup_append.mpr ⟨hnd_loans, hnd_projs, fun a ha b hb => ?_⟩
      rw [← List.map_append, ← List.flatMap_append] at ha
      exact hdisj_key a ha b hb
    · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have h1 := hndB
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, List.nodup_append] at h1
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
      exact List.nodup_append.mpr ⟨h1.1, hnd_projs, hdisj_key⟩
  have hpbd_eq : ∀ ps : List AbsProj,
      (ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).filterMap AbsProj.projBorrowsSlotData? =
        ps.filterMap AbsProj.projBorrowsSlotData? := fun ps => by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.filterMap_append, List.filterMap_cons]
      cases p with
      | projBorrows _ _ _ =>
        dsimp only [AbsProj.expandSymRefMutNested]
        rw [List.filterMap_cons, List.filterMap_nil]
        cases AbsProj.projBorrowsSlotData? _ with
        | none => simp [ih]
        | some _ => simp [ih]
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        dsimp only [AbsProj.expandSymRefMutNested]
        rw [List.filterMap_cons, List.filterMap_nil]
        simp [AbsProj.projBorrowsSlotData?, ih]
      | projLoans σ' τ' R' =>
        have hnil : ((AbsProj.expandSymRefMutNested σ σ₀ r (.projLoans σ' τ' R')).filterMap
            AbsProj.projBorrowsSlotData?) = [] := by
          cases τ' <;> dsimp only [AbsProj.expandSymRefMutNested] <;>
            (repeat' split) <;> simp [AbsProj.projBorrowsSlotData?]
        simp [AbsProj.projBorrowsSlotData?, hnil, ih]
  have hout_nd' : ∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup := by
    intro A' hA'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    have hndB := hout_nd₁ B hB
    by_cases hBeq : (B.absId == ownerId) = Bool.true
    · simp only [hBeq, ↓reduceIte]
      let C : RegionAbs := { B with
          vals := B.vals ++ [.loanMut ℓ τ₀]
          projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
      have heq_out : C.outSlotData = B.outSlotData := by
        simp only [C, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
          List.flatMap_append, List.flatMap_cons, List.flatMap_nil, Val.activeBorrowsMutData,
          List.append_nil, hpbd_eq]
      exact heq_out.symm ▸ hndB
    · simp only [Bool.eq_false_iff.mpr hBeq, Bool.false_eq_true, ↓reduceIte]
      let C : RegionAbs := { B with projs := B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) }
      have heq_out : C.outSlotData = B.outSlotData := by
        simp only [C, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData, hpbd_eq]
      exact heq_out.symm ▸ hndB
  have hvalSymBs_sub : ∀ s, s ∈ stateValSymBs Ω' → s ∈ stateValSymBs Ω ∨ s = σ₀ := by
    intro s hm
    have hm₁ : s ∈ stateValSymBs Ω₁ := by
      rcases List.mem_append.mp hm with h_env | h_abs
      · exact List.mem_append.mpr (.inl h_env)
      · rw [List.mem_flatMap] at h_abs
        obtain ⟨A', hA', hA'm⟩ := h_abs
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
        by_cases hBeq : (B.absId == ownerId) = Bool.true
        · simp only [hBeq, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            valAllSymBs, List.append_nil] at hA'm
          exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨B, hB, hA'm⟩))
        · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hA'm
          exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨B, hB, hA'm⟩))
    rcases mem_stateValSymBs_of_update hall hupd hm₁ with h₀ | hw
    · exact .inl h₀
    · simp only [valAllSymBs, List.mem_singleton] at hw
      exact .inr hw
  have hst_char : ∀ s t, StateSymBType Ω' s t →
      (s = σ₀ ∧ t = τ₀) ∨ (s ≠ σ ∧ s ≠ σ₀ ∧ StateSymBType Ω s t) := by
    intro s t hst
    have hsb₁ : stateContainsSymBWithTy Ω₁ s t := by
      rcases hst with ⟨id, v, hg, hcv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases hBeq : (B.absId == ownerId) = Bool.true
        · simp only [hBeq, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvB | rfl
          · exact .inr ⟨B, hB, v, hvB, hcv⟩
          · simp [valContainsSymBWithTy] at hcv
        · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsSymBWithTy_of_update hall hupd hsb₁ with h₀ | hw
    · have hs_σ : s ≠ σ := fun he => by
        subst he; exact hno_any_σ t (stateContainsAnySymWithTy_of_stateContainsSymBWithTy hsb₁)
      have hs_σ₀ : s ≠ σ₀ := fun he => by
        subst he; exact hfresh₀ (stateContainsSym_of_stateContainsAnySymWithTy (τ := t)
          (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
      exact .inr ⟨hs_σ, hs_σ₀, h₀⟩
    · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hw
      exact .inl ⟨hw.1.symm, hw.2.symm⟩
  have hprojLoans_char : ∀ {A' : RegionAbs} {s : SymId} {t' : Ty} {R : List RegionVar},
      A' ∈ Ω'.abs → AbsProj.projLoans s t' R ∈ A'.projs →
      ∃ A₀ ∈ Ω.abs,
        (AbsProj.projLoans s t' R ∈ A₀.projs ∧ s ≠ σ₀) ∨
        (s = σ₀ ∧ ∃ r' : RegionVar, AbsProj.projLoans σ (.refMut r' t') R ∈ A₀.projs) := by
    intro A' s t' R hA' hpl
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    have hmem_fm : AbsProj.projLoans s t' R ∈ B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
      split at hpl <;> exact hpl
    obtain ⟨p, hp, hpm⟩ := List.mem_flatMap.mp hmem_fm
    have hp₀ : p ∈ A₀.projs := hpeq ▸ hp
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.expandSymRefMutNested] at hpm
    | projLoans σ' τ' R' =>
      have hne_σ₀ := hno_σ₀ B hB (.projLoans σ' τ' R') hp rfl
      cases τ' with
      | refMut r' τ₀' =>
        dsimp only [AbsProj.expandSymRefMutNested] at hpm
        split at hpm
        · rename_i hs; rw [beq_iff_eq] at hs; subst hs
          split at hpm
          · cases hpm
          · split at hpm
            · simp only [List.mem_singleton] at hpm
              injection hpm with h1 h2 h3; subst h1 h2 h3
              exact ⟨A₀, hA₀, .inr ⟨rfl, r', hp₀⟩⟩
            · cases hpm
        · simp only [List.mem_singleton] at hpm
          injection hpm with h1 h2 h3; subst h1 h2 h3
          exact ⟨A₀, hA₀, .inl ⟨hp₀, hne_σ₀⟩⟩
      | _ =>
        simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hpm
        injection hpm with h1 h2 h3; subst h1 h2 h3
        exact ⟨A₀, hA₀, .inl ⟨hp₀, hne_σ₀⟩⟩
  refine ⟨hin_nd', hout_nd', ?_, ?_, ?_, ?_, ?_⟩
  · intro A' hA' s t R hpb hm
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    have hmem_fm : AbsProj.projBorrows s t R ∈ B.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
      split at hpb <;> exact hpb
    obtain ⟨p, hp, hpm⟩ := List.mem_flatMap.mp hmem_fm
    have hpb_B : p = .projBorrows s t R := by
      cases p with
      | projBorrows _ _ _ => simp only [AbsProj.expandSymRefMutNested, List.mem_singleton] at hpm; exact hpm.symm
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [AbsProj.expandSymRefMutNested] at hpm
      | projLoans σ' τ' R' =>
        cases τ' <;> dsimp only [AbsProj.expandSymRefMutNested] at hpm <;>
          (repeat' split at hpm) <;> simp at hpm
    subst hpb_B
    have hne_s := hno_pb_σ₀ B hB s t R hp
    obtain ⟨A₀, hA₀, hpeq⟩ := List.mem_map.mp (hprojs₁ ▸ List.mem_map_of_mem hB)
    rcases hvalSymBs_sub s hm with h₀ | rfl
    · exact hproj.noProjBorrowsInValSymBs A₀ hA₀ s t R (hpeq ▸ hp) h₀
    · exact absurd rfl hne_s
  · intro A' hA' s t hst t' R hpl
    obtain ⟨A₀, hA₀, hcase⟩ := hprojLoans_char hA' hpl
    rcases hst_char s t hst with ⟨rfl, rfl⟩ | ⟨_, hs_σ₀, hst₀⟩
    · rcases hcase with ⟨_, hne⟩ | ⟨_, r', hp₀⟩
      · exact absurd rfl hne
      · have heq := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.refMut r t)
          (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
          (.refMut r' t') R hp₀
        cases heq; assumption
    · rcases hcase with ⟨hp₀, _⟩ | ⟨heq, _⟩
      · exact hproj.projLoansEqUpToRegions A₀ hA₀ s t hst₀ t' R hp₀
      · exact absurd heq hs_σ₀
  · intro A' hA' s t hst t' R hpl
    obtain ⟨A₀, hA₀, hcase⟩ := hprojLoans_char hA' hpl
    rcases hst_char s t hst with ⟨rfl, rfl⟩ | ⟨_, hs_σ₀, hst₀⟩
    · rcases hcase with ⟨_, hne⟩ | ⟨_, r', hp₀⟩
      · exact absurd rfl hne
      · exact hproj.projLoansRefRegionMatch A₀ hA₀ σ (.refMut r t)
          (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
          (.refMut r' t') R hp₀
    · rcases hcase with ⟨hp₀, _⟩ | ⟨heq, _⟩
      · exact hproj.projLoansRefRegionMatch A₀ hA₀ s t hst₀ t' R hp₀
      · exact absurd heq hs_σ₀
  · intro s t hst
    rcases hst_char s t hst with ⟨_, rfl⟩ | ⟨_, _, hst₀⟩
    · rw [tyNoRefInRef_eq]; exact hnoRefInRef
    · exact hproj.noRefInRef s t hst₀
  · intro s
    have hregs_sub : ∀ (t_s : SymId) (As : List RegionAbs),
        ((As.map RegionAbs.projs).flatMap fun ps =>
          (ps.filter fun p => p.isProjLoans && (p.symId == t_s)).flatMap AbsProj.regions) =
        (As.flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == t_s)).flatMap AbsProj.regions) := fun t_s As => by
      induction As with | nil => rfl | cons x xs ih => simp [List.flatMap_cons, ih]
    have hσ_refMut : ∀ A₀ ∈ Ω.abs, ∀ τ' R', AbsProj.projLoans σ τ' R' ∈ A₀.projs →
        ∃ r' τ₀', τ' = .refMut r' τ₀' := fun A₀ hA₀ τ' R' hp => by
      have heq := hproj.projLoansEqUpToRegions A₀ hA₀ σ (.refMut r τ₀)
        (stateContainsSymBWithTy_of_lookup hlook (by simp [valContainsSymBWithTy]))
        τ' R' hp
      cases heq; exact ⟨_, _, rfl⟩
    have hprojs_sub_flat : (Ω'.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
        (if s == σ then [] else if s == σ₀ then
          Ω.abs.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions
         else
          Ω.abs.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
      have hmap_projs : Ω'.abs.map RegionAbs.projs =
          Ω.abs.map fun A => A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
        have h1 : Ω'.abs.map RegionAbs.projs =
            Ω₁.abs.map fun A => A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r) := by
          simp only [Ω', State.expandSymRefMutNestedProjs, List.map_map, Function.comp_def]
          exact List.map_congr_left fun B _ => by split <;> rfl
        have h2 := congrArg (List.map (fun ps => ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r))) hprojs₁
        simp only [List.map_map, Function.comp_def] at h2
        exact h1.trans h2
      have hps_sub : ∀ (ps : List AbsProj),
          (∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ₀) →
          (∀ τ' R', AbsProj.projLoans σ τ' R' ∈ ps → ∃ r' τ₀', τ' = .refMut r' τ₀') →
          (((ps.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).filter
              fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
            (if s == σ then []
             else if s == σ₀ then (ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions
             else (ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
        intro ps hps_no₀ hps_rm
        induction ps with
        | nil => split; exact .slnil; split <;> exact .slnil
        | cons p ps ih =>
          have ih' := ih (fun q hq => hps_no₀ q (.tail _ hq))
            (fun τ' R' hq => hps_rm τ' R' (.tail _ hq))
          have hno_p : p.isProjLoans = Bool.true → p.symId ≠ σ₀ := hps_no₀ p (.head _)
          by_cases hσ : s = σ
          · subst hσ
            have hhead_nil : ((p.expandSymRefMutNested s σ₀ r).filter
                fun q => q.isProjLoans && (q.symId == s)).flatMap AbsProj.regions = [] := by
              cases p with
              | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp [AbsProj.expandSymRefMutNested, AbsProj.isProjLoans]
              | projLoans σ' τ' R' =>
                by_cases hs' : σ' = s
                · subst hs'
                  obtain ⟨r', τ₀', rfl⟩ := hps_rm τ' R' (.head _)
                  dsimp only [AbsProj.expandSymRefMutNested]
                  simp only [beq_self_eq_true, ↓reduceIte]
                  split
                  · rfl
                  · split
                    · simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne₀]
                    · rfl
                · cases τ' with
                  | refMut r' τ₀' =>
                    dsimp only [AbsProj.expandSymRefMutNested]
                    simp [beq_false_of_ne hs', AbsProj.isProjLoans, AbsProj.symId]
                  | _ =>
                    dsimp only [AbsProj.expandSymRefMutNested]
                    simp [beq_false_of_ne hs', AbsProj.isProjLoans, AbsProj.symId]
            simp only [beq_self_eq_true, ↓reduceIte] at ih' ⊢
            rw [List.flatMap_cons, List.filter_append, List.flatMap_append, hhead_nil, List.nil_append]
            exact ih'
          · by_cases hσ₀ : s = σ₀
            · subst hσ₀
              simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at ih' ⊢
              rw [List.flatMap_cons, List.filter_append, List.flatMap_append, List.filter_cons]
              cases p with
              | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp only [AbsProj.expandSymRefMutNested, List.filter_cons, AbsProj.isProjLoans,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
                  List.nil_append]
                exact ih'
              | projLoans σ' τ' R' =>
                have hne_σ' : σ' ≠ s := hno_p rfl
                cases τ' with
                | refMut r' τ₀' =>
                  dsimp only [AbsProj.expandSymRefMutNested]
                  by_cases he : σ' = σ
                  · subst he
                    simp only [beq_self_eq_true, ↓reduceIte, AbsProj.isProjLoans, AbsProj.symId,
                      Bool.true_and, List.flatMap_cons]
                    split
                    · simp only [List.filter_nil, List.flatMap_nil, List.nil_append]
                      exact List.Sublist.append (List.nil_sublist _) ih'
                    · split
                      · simp only [List.filter_cons, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                          List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                        exact List.Sublist.append (.refl _) ih'
                      · simp only [List.filter_nil, List.flatMap_nil, List.nil_append]
                        exact List.Sublist.append (List.nil_sublist _) ih'
                  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
                      AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne_σ', Bool.and_false,
                      List.filter_nil, List.flatMap_nil, List.nil_append]
                    exact ih'
                | _ =>
                  simp only [AbsProj.expandSymRefMutNested, List.filter_cons, AbsProj.isProjLoans,
                    AbsProj.symId, beq_false_of_ne hne_σ', Bool.and_false, List.filter_nil]
                  by_cases he : σ' = σ
                  · subst he; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte, List.flatMap_cons]
                    exact List.Sublist.append (List.nil_sublist _) ih'
                  · simp only [beq_false_of_ne he, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
                    exact ih'
            · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hσ₀] at ih' ⊢
              rw [List.flatMap_cons, List.filter_append, List.flatMap_append, List.filter_cons]
              cases p with
              | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp only [AbsProj.expandSymRefMutNested, List.filter_cons, AbsProj.isProjLoans,
                  Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
                  List.nil_append]
                exact ih'
              | projLoans σ' τ' R' =>
                cases τ' with
                | refMut r' τ₀' =>
                  dsimp only [AbsProj.expandSymRefMutNested]
                  by_cases he : σ' = σ
                  · subst he
                    simp only [beq_self_eq_true, ↓reduceIte, AbsProj.isProjLoans, AbsProj.symId,
                      beq_false_of_ne (Ne.symm hσ), Bool.and_false, Bool.false_eq_true]
                    split
                    · simp only [List.filter_nil, List.flatMap_nil, List.nil_append]; exact ih'
                    · split
                      · simp only [List.filter_cons, beq_false_of_ne (Ne.symm hσ₀), Bool.and_false,
                          Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
                          List.nil_append]
                        exact ih'
                      · simp only [List.filter_nil, List.flatMap_nil, List.nil_append]; exact ih'
                  · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
                      AbsProj.isProjLoans, AbsProj.symId]
                    by_cases hs' : (σ' == s) = Bool.true
                    · simp only [hs', Bool.and_self, ↓reduceIte, List.filter_nil, List.flatMap_cons,
                        List.flatMap_nil, List.append_nil]
                      exact List.Sublist.append (.refl _) ih'
                    · simp only [Bool.eq_false_iff.mpr hs', Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                        List.filter_nil, List.flatMap_nil, List.nil_append]
                      exact ih'
                | _ =>
                  simp only [AbsProj.expandSymRefMutNested, List.filter_cons, AbsProj.isProjLoans,
                    AbsProj.symId]
                  by_cases hs' : (σ' == s) = Bool.true
                  · simp only [hs', Bool.and_self, ↓reduceIte, List.filter_nil, List.flatMap_cons,
                      List.flatMap_nil, List.append_nil]
                    exact List.Sublist.append (.refl _) ih'
                  · simp only [Bool.eq_false_iff.mpr hs', Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                      List.filter_nil, List.flatMap_nil, List.nil_append]
                    exact ih'
      rw [← hregs_sub s Ω'.abs, hmap_projs]
      have hno₀_Ω : ∀ A₀ ∈ Ω.abs, ∀ p ∈ A₀.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀ := by
        intro A₀ hA₀ p hp hpl
        obtain ⟨A₁, hA₁, hpeq⟩ := List.mem_map.mp (hprojs₁.symm ▸ List.mem_map_of_mem hA₀)
        exact hno_σ₀ A₁ hA₁ p (hpeq ▸ hp) hpl
      clear hin_nd' hout_nd' hvalSymBs_sub hst_char hprojLoans_char hno_any_σ hno_pb_σ₀
        hin_nd₁ hout_nd₁ hno_loan₁ hmem_owner hprojs₁ hidprojs₁ hall₁ howner hupd hlook hnoRefInRef hfreshLoan hfresh₀ huniq hall hu hproj
      by_cases hσ : s = σ
      · subst hσ; simp only [beq_self_eq_true, ↓reduceIte]
        have hnil_all : ∀ As : List RegionAbs,
            (∀ A ∈ As, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀) →
            (∀ A ∈ As, ∀ τ' R', AbsProj.projLoans s τ' R' ∈ A.projs → ∃ r' τ₀', τ' = .refMut r' τ₀') →
            ((As.map fun A => A.projs.flatMap (AbsProj.expandSymRefMutNested s σ₀ r)).flatMap fun ps =>
              (ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) = [] := by
          intro As hAs hAs_rm
          induction As with
          | nil => rfl
          | cons A As ihA =>
            simp only [List.map_cons, List.flatMap_cons, List.append_eq_nil_iff]
            have h1 := hps_sub A.projs (hAs A (.head _)) (hAs_rm A (.head _))
            simp only [beq_self_eq_true, ↓reduceIte] at h1
            have h1_nil : (List.flatMap AbsProj.regions
                (List.filter (fun p => p.isProjLoans && (p.symId == s))
                  (A.projs.flatMap (AbsProj.expandSymRefMutNested s σ₀ r)))) = [] :=
              List.eq_nil_iff_forall_not_mem.mpr fun x hx => False.elim (List.not_mem_nil (h1.mem hx))
            exact ⟨h1_nil, ihA (fun B hB => hAs B (.tail _ hB)) (fun B hB => hAs_rm B (.tail _ hB))⟩
        rw [hnil_all Ω.abs hno₀_Ω hσ_refMut]; exact .slnil
      · by_cases hσ₀ : s = σ₀
        · subst hσ₀; simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
          rw [← hregs_sub σ Ω.abs]
          have hsub_all : ∀ As : List RegionAbs,
              (∀ A ∈ As, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ s) →
              (∀ A ∈ As, ∀ τ' R', AbsProj.projLoans σ τ' R' ∈ A.projs → ∃ r' τ₀', τ' = .refMut r' τ₀') →
              ((As.map fun A => A.projs.flatMap (AbsProj.expandSymRefMutNested σ s r)).flatMap fun ps =>
                (ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
                ((As.map RegionAbs.projs).flatMap fun ps =>
                  (ps.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
            intro As hAs hAs_rm
            induction As with
            | nil => exact .slnil
            | cons A As ihA =>
              simp only [List.map_cons, List.flatMap_cons]
              have h1 := hps_sub A.projs (hAs A (.head _)) (hAs_rm A (.head _))
              simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h1
              exact h1.append (ihA (fun B hB => hAs B (.tail _ hB)) (fun B hB => hAs_rm B (.tail _ hB)))
          exact hsub_all Ω.abs hno₀_Ω hσ_refMut
        · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hσ₀]
          rw [← hregs_sub s Ω.abs]
          have hsub_all : ∀ As : List RegionAbs,
              (∀ A ∈ As, ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ₀) →
              (∀ A ∈ As, ∀ τ' R', AbsProj.projLoans σ τ' R' ∈ A.projs → ∃ r' τ₀', τ' = .refMut r' τ₀') →
              ((As.map fun A => A.projs.flatMap (AbsProj.expandSymRefMutNested σ σ₀ r)).flatMap fun ps =>
                (ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
                ((As.map RegionAbs.projs).flatMap fun ps =>
                  (ps.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
            intro As hAs hAs_rm
            induction As with
            | nil => exact .slnil
            | cons A As ihA =>
              simp only [List.map_cons, List.flatMap_cons]
              have h1 := hps_sub A.projs (hAs A (.head _)) (hAs_rm A (.head _))
              simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hσ₀] at h1
              exact h1.append (ihA (fun B hB => hAs B (.tail _ hB)) (fun B hB => hAs_rm B (.tail _ hB)))
          exact hsub_all Ω.abs hno₀_Ω hσ_refMut
    refine hprojs_sub_flat.nodup ?_
    split
    · exact .nil
    · split
      · exact hproj.projLoanRegionsNodup σ
      · exact hproj.projLoanRegionsNodup s

/-- Combined `NestedReorgBaseWF` preservation for `ReorgITreeM.expandSymRefMutNested`. -/
theorem expandSymRefMutNested_preserves_nestedReorgBaseWF
    {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ : State} {ρ ρ_out : SemEnv Eff}
    {h : Hole} {ownerId : AbsId} {A_owner : RegionAbs}
    {ℓ : Loan} {σ σ₀ : SymId} {r : RegionVar} {τ₀ : Ty}
    {R_reg : List RegionVar} {pre suf : List AbsProj}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hlook : Ω.lookup h = some (.symB σ (.refMut r τ₀)))
    (hbor : τ₀.hasBorrows = Bool.true)
    (hshape : τ₀.nestedMutShapeOk = Bool.true)
    (hnoSelf : τ₀.containsRegion r = Bool.false)
    (hnoRefInRef : τ₀.noRefInRef = Bool.true)
    (hnoOwnerRef : τ₀.hasShrBorrows = Bool.false ∨ τ₀.containsAnyRegion R_reg = Bool.false)
    (hfreshLoan : Ω.FreshLoan ℓ) (hfresh₀ : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.borrowMut ℓ (.symB σ₀ τ₀)) = some Ω₁)
    (huniq : h.UniqueAbsIn Ω)
    (howner : Ω₁.findAbs? ownerId = some A_owner)
    (huniqOwner : Ω₁.UniqueAbsAt ownerId)
    (hprojs : A_owner.projs = pre ++ [.projLoans σ (.refMut r τ₀) R_reg] ++ suf)
    (hmemReg : r ∈ R_reg)
    (hnoOtherOwner : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ))
    (hnoOtherR : ∀ B ∈ Ω₁.abs, B.absId ≠ ownerId → ∀ p ∈ B.projs,
      p.isProjLoans = Bool.true → p.symId = σ →
      r ∉ p.regions ∧ (∀ r' τ₀', p.ty = .refMut r' τ₀' → r' ∉ p.regions))
    (hnotAbs : h.insideAbs = Bool.false)
    (hρ_old : ∀ σ', Ω.containsSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hρ₀ : ∃ hv₀, ρ_out.getVar (.sym σ₀) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ₀)) :
    NestedReorgBaseWF (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀) ρ_out := by
  let Ω' := Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀
  have hreorg : ReorgITreeM (E := Eff) m Ω Ω' (fun _ => LeanDev.ITree.ITree.ret ())
      (applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀
        (fun _ => LeanDev.ITree.ITree.ret ())) :=
    .expandSymRefMutNested hm hlook hbor hshape hnoSelf hnoRefInRef hnoOwnerRef hfreshLoan hfresh₀ hupd
      huniq howner huniqOwner hprojs hmemReg hnoOtherOwner hnoOtherR hnotAbs
  have hpwf := expandSymRefMutNested_preserves_partialStateWF hwf.wf hlook hfreshLoan hfresh₀
    hupd huniq howner
  obtain ⟨_, hu', hclean'⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hsym' : StateSymWT Ω' ρ_out := fun σ' τ' hc => by
    have hc₁ : stateContainsSymWithTy Ω₁ σ' τ' := by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases hBeq : (B.absId == ownerId) = Bool.true
        · simp only [hBeq, ↓reduceIte, List.mem_append, List.mem_singleton] at hv
          rcases hv with hvb | rfl
          · exact .inr ⟨B, hB, v, hvb, hcv⟩
          · cases hcv
        · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hv
          exact .inr ⟨B, hB, v, hv, hcv⟩
    rcases stateContainsSymWithTy_of_update hwf.wf.allUniqueAbs hupd hc₁ with hold | hnew
    · have hcs : Ω.containsSym σ' := by
        rcases hold with ⟨id, u, hg, hu⟩ | ⟨A, hA, u, hu, hu'⟩
        · exact .inl ⟨id, u, hg, containsSym_of_valContainsSymWithTy hu⟩
        · exact .inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨u, hu, containsSym_of_valContainsSymWithTy hu'⟩⟩
      obtain ⟨hv, hget, hty⟩ := hwf.symWT σ' τ' hold
      exact ⟨hv, (hρ_old σ' hcs).trans hget, hty⟩
    · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hnew
      obtain ⟨rfl, rfl⟩ := hnew; exact hρ₀
  have hproj' := hwf.projWF.preserves_expandSymRefMutNested hwf.wf.allUniqueAbs hwf.wf.uniqueSym
    hlook hnoRefInRef hfreshLoan hfresh₀ hupd huniq howner
  have hwaits' := hreorg.preserves_waitsOnWF hwf.waitsOnWF
  have hpp' := ReorgITreeM.expandSymRefMutNested_preserves_pendingProjWF (ownerId := ownerId)
    hlook hnotAbs hupd hwf.pendingProjWF
  have hpps' := hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF
  have han_out : ∀ A ∈ Ω'.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true := by
    have han₁ := absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd hwf.absNoNestedRef
      (fun hia => by rw [hnotAbs] at hia; cases hia)
    intro A' hA' w hw
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    by_cases heq : (B.absId == ownerId) = Bool.true
    · simp only [heq, ↓reduceIte, List.mem_append, List.mem_singleton] at hw
      rcases hw with hwb | rfl
      · exact han₁ B hB w hwb
      · rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hw
      exact han₁ B hB w hw
  exact ⟨hpwf, hu', hclean', hebl', hshr', hsym', hproj', hwaits', hpp', hpps', han_out,
    hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF⟩

end ExpandSymRefMutNestedWF

/-! ## Section 2: `splitPendingMutBorrowMulti` Preserves `PartialStateWF`, `StateProjWF`, & `NestedReorgBaseWF` -/

section SplitPendingMutBorrowMultiWF

theorem splitPendingSymBMatchesTy_of_argOKDag {R : List RegionVar} {v : Val} {τ : Ty}
    (h : SplitPendingArgOKDag R v τ = Bool.true) :
    SplitPendingSymBMatchesTy v τ = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingSymBMatchesTy]
  | loanShr _ _ => simp [SplitPendingArgOKDag] at h
  | symB _ _ =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
    simpa [SplitPendingSymBMatchesTy] using h.1
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp [SplitPendingSymBMatchesTy, ih₀ h.1, ih₁ h.2]
    | _ => simp [SplitPendingArgOKDag] at h
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h

private theorem val_canSplitPendingMut_treeSum_zero_dag {v : Val}
    (hvalid : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ', v.treeSum (fLoanShr ℓ') = 0) ∧
    (∀ ℓ' τ_ref, v.badLoanShrTy ℓ' τ_ref = 0) ∧
    v.noStackedLoanShr = Bool.true ∧
    v.outerLoanShr?.isNone = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canSplitPendingMut] at hvalid
  | left w _ ih | right w _ ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    obtain ⟨h1, h2, h3, _⟩ := ih hvalid
    exact ⟨fun ℓ' => by simpa [Val.treeSum] using h1 ℓ',
      fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
      by simpa [Val.noStackedLoanShr] using h3, rfl⟩
  | borrowMut _ w ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    obtain ⟨h1, h2, h3, _⟩ := ih hvalid
    exact ⟨fun ℓ' => by simpa [Val.treeSum, fLoanShr] using h1 ℓ',
      fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
      by simpa [Val.noStackedLoanShr] using h3, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hvalid
    obtain ⟨h10, h20, h30, _⟩ := ih₀ hvalid.1
    obtain ⟨h11, h21, h31, _⟩ := ih₁ hvalid.2
    exact ⟨fun ℓ' => by simp [Val.treeSum, h10 ℓ', h11 ℓ'],
      fun ℓ' τ_ref => by simp [Val.badLoanShrTy, h20 ℓ' τ_ref, h21 ℓ' τ_ref],
      by simp [Val.noStackedLoanShr, h30, h31], rfl⟩

private theorem splitPendingByTyDag_fst_no_loanShr_treeSum {R : List RegionVar} {v : Val} {τ : Ty}
    (hvalid : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ', (splitPendingByTyDag R v τ).1.treeSum (fLoanShr ℓ') = 0) ∧
    (∀ ℓ' τ_ref, (splitPendingByTyDag R v τ).1.badLoanShrTy ℓ' τ_ref = 0) ∧
    (splitPendingByTyDag R v τ).1.noStackedLoanShr = Bool.true ∧
    (splitPendingByTyDag R v τ).1.outerLoanShr?.isNone = Bool.true := by
  induction v generalizing τ with
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canSplitPendingMut] at hvalid
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ =>
    cases τ <;> exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag]; split <;> exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    | _ => exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ => dsimp only [splitPendingByTyDag]; split <;> exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    | _ => exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | symB σ _ =>
    dsimp only [splitPendingByTyDag]; split <;> exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | left w _ ih | right w _ ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    have h0 := val_canSplitPendingMut_treeSum_zero_dag hvalid
    cases τ with
    | sum τ₀ τ₁ =>
      obtain ⟨h1, h2, h3, _⟩ := ih (τ := _) hvalid
      first
      | exact ⟨fun ℓ' => by simpa [splitPendingByTyDag, Val.treeSum] using h1 ℓ',
          fun ℓ' τ_ref => by simpa [splitPendingByTyDag, Val.badLoanShrTy] using h2 ℓ' τ_ref,
          by simpa [splitPendingByTyDag, Val.noStackedLoanShr] using h3, rfl⟩
    | _ =>
      exact ⟨fun ℓ' => by simpa [splitPendingByTyDag, Val.treeSum] using h0.1 ℓ',
        fun ℓ' τ_ref => by simpa [splitPendingByTyDag, Val.badLoanShrTy] using h0.2.1 ℓ' τ_ref,
        by simpa [splitPendingByTyDag, Val.noStackedLoanShr] using h0.2.2.1, rfl⟩
  | borrowMut _ w ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    have h0 := val_canSplitPendingMut_treeSum_zero_dag hvalid
    cases τ with
    | refMut _ τ' =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (τ := τ') hvalid
      dsimp only [splitPendingByTyDag]; split
      · exact ⟨fun ℓ' => by simpa [Val.treeSum, fLoanShr] using h1 ℓ',
          fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
          by simpa [Val.noStackedLoanShr] using h3, h4⟩
      · exact ⟨fun ℓ' => by simpa [Val.treeSum, fLoanShr] using h1 ℓ',
          fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
          by simpa [Val.noStackedLoanShr] using h3, rfl⟩
    | _ =>
      exact ⟨fun ℓ' => by simpa [splitPendingByTyDag, Val.treeSum, fLoanShr] using h0.1 ℓ',
        fun ℓ' τ_ref => by simpa [splitPendingByTyDag, Val.badLoanShrTy] using h0.2.1 ℓ' τ_ref,
        by simpa [splitPendingByTyDag, Val.noStackedLoanShr] using h0.2.2.1, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hvalid
    have h0 := val_canSplitPendingMut_treeSum_zero_dag hvalid.1
    have h1 := val_canSplitPendingMut_treeSum_zero_dag hvalid.2
    cases τ with
    | pair τ₀ τ₁ =>
      obtain ⟨a1, a2, a3, _⟩ := ih₀ (τ := τ₀) hvalid.1
      obtain ⟨b1, b2, b3, _⟩ := ih₁ (τ := τ₁) hvalid.2
      exact ⟨fun ℓ' => by simp [splitPendingByTyDag, Val.treeSum, a1 ℓ', b1 ℓ'],
        fun ℓ' τ_ref => by simp [splitPendingByTyDag, Val.badLoanShrTy, a2 ℓ' τ_ref, b2 ℓ' τ_ref],
        by simp [splitPendingByTyDag, Val.noStackedLoanShr, a3, b3], rfl⟩
    | _ =>
      exact ⟨fun ℓ' => by simp [splitPendingByTyDag, Val.treeSum, h0.1 ℓ', h1.1 ℓ'],
        fun ℓ' τ_ref => by simp [splitPendingByTyDag, Val.badLoanShrTy, h0.2.1 ℓ' τ_ref, h1.2.1 ℓ' τ_ref],
        by simp [splitPendingByTyDag, Val.noStackedLoanShr, h0.2.2.1, h1.2.2.1], rfl⟩

private theorem splitPendingByTyDag_single_counts_le (R : List RegionVar) (v : Val) (τ : Ty)
    (hvalid : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ', (splitPendingByTyDag R v τ).1.treeSum (fLoanMut ℓ') ≤ v.treeSum (fLoanMut ℓ') ∧
      ∀ w ∈ (splitPendingByTyDag R v τ).2.1, w.treeSum (fLoanMut ℓ') = 0) ∧
    (∀ σ, (splitPendingByTyDag R v τ).1.countSym σ ≤ v.countSym σ ∧
      ∀ w ∈ (splitPendingByTyDag R v τ).2.1, w.countSym σ = 0) ∧
    (∀ ℓ', (splitPendingByTyDag R v τ).1.countLoanMut ℓ' ≤ v.countLoanMut ℓ' ∧
      ∀ w ∈ (splitPendingByTyDag R v τ).2.1, w.countLoanMut ℓ' = 0) ∧
    (∀ ℓ' τ_ref, (splitPendingByTyDag R v τ).1.badBorrowShrResTy ℓ' τ_ref +
      listSumCnt (Val.badBorrowShrResTy ℓ' τ_ref) (splitPendingByTyDag R v τ).2.1 ≤
      v.badBorrowShrResTy ℓ' τ_ref) ∧
    (∀ w ∈ (splitPendingByTyDag R v τ).2.1,
      w.noStackedLoanShr = Bool.true ∧ w.outerLoanShr?.isNone = Bool.true ∧
      (∀ ℓ', w.treeSum (fLoanShr ℓ') = 0) ∧ (∀ ℓ' τ_ref, w.badLoanShrTy ℓ' τ_ref = 0)) := by
  induction v generalizing τ with
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canSplitPendingMut] at hvalid
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ =>
    cases τ <;> simp [splitPendingByTyDag, listSumCnt]
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ =>
      dsimp only [splitPendingByTyDag]; split <;>
        simp [Val.treeSum, fLoanMut, Val.countSym, Val.countLoanMut,
          Val.badBorrowShrResTy, listSumCnt, Val.noStackedLoanShr,
          Val.outerLoanShr?, Val.badLoanShrTy, fLoanShr]
    | _ => simp [splitPendingByTyDag, listSumCnt]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTyDag]; split <;>
        simp [Val.treeSum, fLoanMut, Val.countSym, Val.countLoanMut, Val.badBorrowShrResTy, listSumCnt]
    | _ => simp [splitPendingByTyDag, listSumCnt]
  | symB σ _ =>
    dsimp only [splitPendingByTyDag]; split <;>
      simp [Val.treeSum, fLoanMut, Val.countSym, Val.countLoanMut, Val.badBorrowShrResTy, listSumCnt]
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [Val.canSplitPendingMut] at hvalid
      obtain ⟨hlm, hsym, hclm, hbs, hws⟩ := ih τ₀ hvalid
      simp only [splitPendingByTyDag, Val.treeSum, Val.countSym, Val.countLoanMut, Val.badBorrowShrResTy]
      exact ⟨hlm, hsym, hclm, hbs, hws⟩
    | _ => simp [splitPendingByTyDag, listSumCnt]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [Val.canSplitPendingMut] at hvalid
      obtain ⟨hlm, hsym, hclm, hbs, hws⟩ := ih τ₁ hvalid
      simp only [splitPendingByTyDag, Val.treeSum, Val.countSym, Val.countLoanMut, Val.badBorrowShrResTy]
      exact ⟨hlm, hsym, hclm, hbs, hws⟩
    | _ => simp [splitPendingByTyDag, listSumCnt]
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [Val.canSplitPendingMut] at hvalid
      have ih' := ih τ' hvalid
      rcases hres : splitPendingByTyDag R w τ' with ⟨w', ls, ps⟩
      rw [hres] at ih'; dsimp only at ih'
      obtain ⟨hlm, hsym, hclm, hbs, hws⟩ := ih'
      dsimp only [splitPendingByTyDag]; rw [hres]; dsimp only; split
      · refine ⟨fun ℓ' => ⟨Nat.le_trans (hlm ℓ').1 (by simp [Val.treeSum, fLoanMut]),
            fun u hu => by
              simp only [List.singleton_append, List.mem_cons] at hu
              rcases hu with rfl | hu
              · simp [Val.treeSum, fLoanMut]
              · exact (hlm ℓ').2 u hu⟩,
          fun σ => ⟨Nat.le_trans (hsym σ).1 (by simp [Val.countSym]),
            fun u hu => by
              simp only [List.singleton_append, List.mem_cons] at hu
              rcases hu with rfl | hu
              · simp [Val.countSym]
              · exact (hsym σ).2 u hu⟩,
          fun ℓ' => ⟨Nat.le_trans (hclm ℓ').1 (by simp [Val.countLoanMut]),
            fun u hu => by
              simp only [List.singleton_append, List.mem_cons] at hu
              rcases hu with rfl | hu
              · simp [Val.countLoanMut]
              · exact (hclm ℓ').2 u hu⟩,
          fun ℓ' τ_ref => by
            simp only [listSumCnt, List.singleton_append, List.map_cons, List.sum_cons,
              Val.badBorrowShrResTy, Nat.zero_add]
            have := hbs ℓ' τ_ref; dsimp only [listSumCnt] at this; omega,
          fun u hu => by
            simp only [List.singleton_append, List.mem_cons] at hu
            rcases hu with rfl | hu
            · exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
            · exact hws u hu⟩
      · refine ⟨fun ℓ' => ⟨by simpa [Val.treeSum, fLoanMut] using (hlm ℓ').1, (hlm ℓ').2⟩,
          fun σ => ⟨by simpa [Val.countSym] using (hsym σ).1, (hsym σ).2⟩,
          fun ℓ' => ⟨by simpa [Val.countLoanMut] using (hclm ℓ').1, (hclm ℓ').2⟩,
          fun ℓ' τ_ref => by
            simp only [Val.badBorrowShrResTy]
            have := hbs ℓ' τ_ref; omega,
          hws⟩
    | _ => simp [splitPendingByTyDag, listSumCnt]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hvalid
      have ih₀' := ih₀ τ₀ hvalid.1
      have ih₁' := ih₁ τ₁ hvalid.2
      rcases hres₀ : splitPendingByTyDag R v₀ τ₀ with ⟨w₀, ls₀, ps₀⟩
      rcases hres₁ : splitPendingByTyDag R v₁ τ₁ with ⟨w₁, ls₁, ps₁⟩
      rw [hres₀] at ih₀'; rw [hres₁] at ih₁'; dsimp only at ih₀' ih₁'
      obtain ⟨hlm0, hsym0, hclm0, hbs0, hws0⟩ := ih₀'
      obtain ⟨hlm1, hsym1, hclm1, hbs1, hws1⟩ := ih₁'
      simp only [splitPendingByTyDag, hres₀, hres₁]
      refine ⟨fun ℓ' => ⟨by simp only [Val.treeSum]; exact Nat.add_le_add (hlm0 ℓ').1 (hlm1 ℓ').1,
          fun w hw => by rcases List.mem_append.mp hw with h | h; exact (hlm0 ℓ').2 w h; exact (hlm1 ℓ').2 w h⟩,
        fun σ => ⟨by simp only [Val.countSym]; exact Nat.add_le_add (hsym0 σ).1 (hsym1 σ).1,
          fun w hw => by rcases List.mem_append.mp hw with h | h; exact (hsym0 σ).2 w h; exact (hsym1 σ).2 w h⟩,
        fun ℓ' => ⟨by simp only [Val.countLoanMut]; exact Nat.add_le_add (hclm0 ℓ').1 (hclm1 ℓ').1,
          fun w hw => by rcases List.mem_append.mp hw with h | h; exact (hclm0 ℓ').2 w h; exact (hclm1 ℓ').2 w h⟩,
        fun ℓ' τ_ref => by
          simp only [listSumCnt, List.map_append, List.sum_append, Val.badBorrowShrResTy]
          have h0 := hbs0 ℓ' τ_ref; have h1 := hbs1 ℓ' τ_ref
          simp only [listSumCnt] at h0 h1; omega,
        fun w hw => by rcases List.mem_append.mp hw with h | h; exact hws0 w h; exact hws1 w h⟩
    | _ => simp [splitPendingByTyDag, listSumCnt]

private theorem pairwise_disjoint_contains_le_one {ts : List SplitPendingTarget}
    (hdisj : ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg)) (ρ : RegionVar) :
    (ts.map fun t => if t.R_reg.contains ρ then 1 else 0).sum ≤ 1 := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.pairwise_cons] at hdisj
    simp only [List.map_cons, List.sum_cons]
    by_cases hρ : t.R_reg.contains ρ = Bool.true
    · have hzero : ∀ t' ∈ ts, (if t'.R_reg.contains ρ = Bool.true then 1 else 0) = 0 := fun t' ht' => by
        have hd := hdisj.1 t' ht' (List.contains_iff_mem.mp hρ)
        have hbf : t'.R_reg.contains ρ = Bool.false :=
          Bool.eq_false_iff.mpr fun h => hd (List.contains_iff_mem.mp h)
        rw [hbf]; rfl
      have hsum : (ts.map fun t => if t.R_reg.contains ρ then 1 else 0).sum = 0 := by
        rw [list_sum_eq_zero_iff_dag]; intro x hx
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hx
        exact hzero t' ht'
      simp only [hρ, ↓reduceIte]; omega
    · simp only [Bool.eq_false_iff.mpr hρ, Bool.false_eq_true, ↓reduceIte]
      have := ih hdisj.2; omega

private theorem splitPendingByTyDag_multi_borMut_le
    {ts : List SplitPendingTarget} {R_all : List RegionVar}
    (hdisj : ts.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hsub : ∀ t ∈ ts, ∀ ρ ∈ t.R_reg, ρ ∈ R_all)
    (v : Val) (τ : Ty) :
    (∀ ℓ', (splitPendingByTyDag R_all v τ).1.treeSum (fBorMut ℓ') +
      (ts.map fun t => ((splitPendingByTyDag t.R_reg v τ).2.1.map (Val.treeSum (fBorMut ℓ'))).sum).sum ≤
        v.treeSum (fBorMut ℓ')) ∧
    (∀ ℓ', (splitPendingByTyDag R_all v τ).1.countBorrowMut ℓ' +
      (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTyDag t.R_reg v τ).2.1).sum ≤
        v.countBorrowMut ℓ') := by
  have map_sum_add : ∀ {α : Type _} (l : List α) (f g : α → Nat),
      (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
    intro α l f g; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
  have hzero_list : ∀ {α : Type _} (f : SplitPendingTarget → List α) (g : List α → Nat),
      (∀ t, f t = []) → g [] = 0 → (ts.map fun t => g (f t)).sum = 0 := fun f g hf hg => by
    rw [list_sum_eq_zero_iff_dag]; intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; rw [hf t, hg]
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | loanShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    have hz : (ts.map fun _ => 0).sum = 0 := hzero_list (fun _ => ([] : List Val)) (fun _ => 0) (fun _ => rfl) rfl
    cases τ <;> simp [splitPendingByTyDag, listSumCnt, hz]
  | borrowShr ℓ_b τ_b =>
    cases τ with
    | ref ρ_b τ_b' =>
      have ht1 : ∀ ℓ', (ts.map fun t => ((splitPendingByTyDag t.R_reg (Val.borrowShr ℓ_b τ_b)
          (Ty.ref ρ_b τ_b')).2.1.map (Val.treeSum (fBorMut ℓ'))).sum).sum = 0 := fun ℓ' => by
        rw [list_sum_eq_zero_iff_dag]; intro x hx
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        dsimp only [splitPendingByTyDag]; split <;> simp [Val.treeSum, fBorMut]
      have ht2 : ∀ ℓ', (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ')
          (splitPendingByTyDag t.R_reg (Val.borrowShr ℓ_b τ_b) (Ty.ref ρ_b τ_b')).2.1).sum = 0 := fun ℓ' => by
        rw [list_sum_eq_zero_iff_dag]; intro x hx
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        dsimp only [splitPendingByTyDag]; split <;> simp [listSumCnt, Val.countBorrowMut]
      refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
      · rw [ht1 ℓ']; dsimp only [splitPendingByTyDag]; split <;> simp [Val.treeSum, fBorMut]
      · rw [ht2 ℓ']; dsimp only [splitPendingByTyDag]; split <;> simp [Val.countBorrowMut]
    | _ =>
      have hz : (ts.map fun _ => 0).sum = 0 := hzero_list (fun _ => ([] : List Val)) (fun _ => 0) (fun _ => rfl) rfl
      simp [splitPendingByTyDag, listSumCnt, hz]
  | loanMut ℓ_m τ_m =>
    cases τ with
    | refMut ρ_m τ_m' =>
      have ht1 : ∀ ℓ', (ts.map fun t => ((splitPendingByTyDag t.R_reg (Val.loanMut ℓ_m τ_m)
          (Ty.refMut ρ_m τ_m')).2.1.map (Val.treeSum (fBorMut ℓ'))).sum).sum = 0 := fun ℓ' =>
        hzero_list (fun t => (splitPendingByTyDag t.R_reg (Val.loanMut ℓ_m τ_m) (Ty.refMut ρ_m τ_m')).2.1)
          (fun l => (l.map (Val.treeSum (fBorMut ℓ'))).sum)
          (fun t => by dsimp only [splitPendingByTyDag]; split <;> rfl) rfl
      have ht2 : ∀ ℓ', (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ')
          (splitPendingByTyDag t.R_reg (Val.loanMut ℓ_m τ_m) (Ty.refMut ρ_m τ_m')).2.1).sum = 0 := fun ℓ' =>
        hzero_list (fun t => (splitPendingByTyDag t.R_reg (Val.loanMut ℓ_m τ_m) (Ty.refMut ρ_m τ_m')).2.1)
          (listSumCnt (Val.countBorrowMut ℓ'))
          (fun t => by dsimp only [splitPendingByTyDag]; split <;> rfl) rfl
      refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
      · rw [ht1 ℓ']; dsimp only [splitPendingByTyDag]; split <;> simp [Val.treeSum, fBorMut]
      · rw [ht2 ℓ']; dsimp only [splitPendingByTyDag]; split <;> simp [Val.countBorrowMut]
    | _ =>
      have hz : (ts.map fun _ => 0).sum = 0 := hzero_list (fun _ => ([] : List Val)) (fun _ => 0) (fun _ => rfl) rfl
      simp [splitPendingByTyDag, listSumCnt, hz]
  | symB σ τ_old =>
    have ht1 : ∀ ℓ' τ_s, (ts.map fun t => ((splitPendingByTyDag t.R_reg (Val.symB σ τ_old) τ_s).2.1.map
        (Val.treeSum (fBorMut ℓ'))).sum).sum = 0 := fun ℓ' τ_s =>
      hzero_list (fun t => (splitPendingByTyDag t.R_reg (Val.symB σ τ_old) τ_s).2.1)
        (fun l => (l.map (Val.treeSum (fBorMut ℓ'))).sum)
        (fun t => by dsimp only [splitPendingByTyDag]; split <;> rfl) rfl
    have ht2 : ∀ ℓ' τ_s, (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ')
        (splitPendingByTyDag t.R_reg (Val.symB σ τ_old) τ_s).2.1).sum = 0 := fun ℓ' τ_s =>
      hzero_list (fun t => (splitPendingByTyDag t.R_reg (Val.symB σ τ_old) τ_s).2.1)
        (listSumCnt (Val.countBorrowMut ℓ'))
        (fun t => by dsimp only [splitPendingByTyDag]; split <;> rfl) rfl
    refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
    · rw [ht1 ℓ' τ]; dsimp only [splitPendingByTyDag]; split <;> simp [Val.treeSum, fBorMut]
    · rw [ht2 ℓ' τ]; dsimp only [splitPendingByTyDag]; split <;> simp [Val.countBorrowMut]
  | left w _ ih =>
    have hz : (ts.map fun _ => 0).sum = 0 := by
      rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    cases τ with
    | sum τ₀ _ =>
      obtain ⟨h1, h2⟩ := ih τ₀
      simp only [splitPendingByTyDag, Val.treeSum, Val.countBorrowMut]
      exact ⟨h1, h2⟩
    | _ => simp [splitPendingByTyDag, listSumCnt, hz]
  | right w _ ih =>
    have hz : (ts.map fun _ => 0).sum = 0 := by
      rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    cases τ with
    | sum _ τ₁ =>
      obtain ⟨h1, h2⟩ := ih τ₁
      simp only [splitPendingByTyDag, Val.treeSum, Val.countBorrowMut]
      exact ⟨h1, h2⟩
    | _ => simp [splitPendingByTyDag, listSumCnt, hz]
  | pair v₀ v₁ ih₀ ih₁ =>
    have hz : (ts.map fun _ => 0).sum = 0 := by
      rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    cases τ with
    | pair τ₀ τ₁ =>
      obtain ⟨ht0, hc0⟩ := ih₀ τ₀
      obtain ⟨ht1, hc1⟩ := ih₁ τ₁
      refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
      · have h0 := ht0 ℓ'; have h1 := ht1 ℓ'
        have hsum : (ts.map fun t => ((splitPendingByTyDag t.R_reg (.pair v₀ v₁) (.pair τ₀ τ₁)).2.1.map
            (Val.treeSum (fBorMut ℓ'))).sum).sum =
            (ts.map fun t => ((splitPendingByTyDag t.R_reg v₀ τ₀).2.1.map (Val.treeSum (fBorMut ℓ'))).sum).sum +
            (ts.map fun t => ((splitPendingByTyDag t.R_reg v₁ τ₁).2.1.map (Val.treeSum (fBorMut ℓ'))).sum).sum := by
          rw [← map_sum_add]; congr 1; refine List.map_congr_left fun t _ => ?_
          dsimp only [splitPendingByTyDag]; simp
        rw [hsum]; simp only [splitPendingByTyDag, Val.treeSum] at h0 h1 ⊢
        omega
      · have h0 := hc0 ℓ'; have h1 := hc1 ℓ'
        have hsum : (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ')
            (splitPendingByTyDag t.R_reg (.pair v₀ v₁) (.pair τ₀ τ₁)).2.1).sum =
            (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTyDag t.R_reg v₀ τ₀).2.1).sum +
            (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTyDag t.R_reg v₁ τ₁).2.1).sum := by
          rw [← map_sum_add]; congr 1; refine List.map_congr_left fun t _ => ?_
          dsimp only [splitPendingByTyDag]; simp [listSumCnt]
        rw [hsum]; simp only [splitPendingByTyDag, Val.countBorrowMut] at h0 h1 ⊢
        omega
    | _ => simp [splitPendingByTyDag, listSumCnt, hz]
  | borrowMut ℓ_b w ih =>
    have hz : (ts.map fun _ => 0).sum = 0 := by
      rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    cases τ with
    | refMut ρ' τ' =>
      obtain ⟨ht_w, hc_w⟩ := ih τ'
      have hcnt_le := pairwise_disjoint_contains_le_one hdisj ρ'
      have hsub_if : ∀ (k : Nat),
          (if R_all.contains ρ' then 0 else k) +
            (ts.map fun t => if t.R_reg.contains ρ' then k else 0).sum ≤ k := fun k => by
        by_cases hρ_all : R_all.contains ρ' = Bool.true
        · simp only [hρ_all, ↓reduceIte, Nat.zero_add]
          have hmul : (ts.map fun t => if t.R_reg.contains ρ' = Bool.true then k else 0).sum =
              (ts.map fun t => if t.R_reg.contains ρ' = Bool.true then 1 else 0).sum * k := by
            clear hcnt_le hdisj hsub ih hz ht_w hc_w hzero_list
            induction ts with
            | nil => simp
            | cons x xs ixs =>
              simp only [List.map_cons, List.sum_cons]; rw [ixs]
              split <;> simp only [Nat.add_mul, Nat.one_mul, Nat.zero_add]
          rw [hmul]; exact Nat.le_trans (Nat.mul_le_mul_right k hcnt_le) (by simp)
        · have hnone : ∀ t ∈ ts, (if t.R_reg.contains ρ' = Bool.true then k else 0) = 0 := fun t ht => by
            by_cases hc : t.R_reg.contains ρ' = Bool.true
            · exact absurd (List.contains_iff_mem.mpr (hsub t ht ρ' (List.contains_iff_mem.mp hc))) hρ_all
            · rw [Bool.eq_false_iff.mpr hc]; rfl
          have hsum0 : (ts.map fun t => if t.R_reg.contains ρ' = Bool.true then k else 0).sum = 0 := by
            rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx; exact hnone t ht
          simp only [List.contains_iff_mem] at hρ_all hsum0
          simp [hρ_all, hsum0]
      refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
      · have hw := ht_w ℓ'
        let k := if ℓ' == ℓ_b then 1 else 0
        have hsum_eq : (ts.map fun t => ((splitPendingByTyDag t.R_reg (.borrowMut ℓ_b w) (.refMut ρ' τ')).2.1.map
            (Val.treeSum (fBorMut ℓ'))).sum).sum =
            (ts.map fun t => if t.R_reg.contains ρ' then k else 0).sum +
            (ts.map fun t => ((splitPendingByTyDag t.R_reg w τ').2.1.map (Val.treeSum (fBorMut ℓ'))).sum).sum := by
          rw [← map_sum_add]; congr 1; refine List.map_congr_left fun t _ => ?_
          dsimp only [splitPendingByTyDag]; split
          · simp [Val.treeSum, fBorMut, k]
          · simp
        have hfst : (splitPendingByTyDag R_all (.borrowMut ℓ_b w) (.refMut ρ' τ')).1.treeSum (fBorMut ℓ') =
            (if R_all.contains ρ' then 0 else k) + (splitPendingByTyDag R_all w τ').1.treeSum (fBorMut ℓ') := by
          dsimp only [splitPendingByTyDag]; split <;> simp [Val.treeSum, fBorMut, k]
        have hfull : (Val.borrowMut ℓ_b w).treeSum (fBorMut ℓ') = k + w.treeSum (fBorMut ℓ') := by
          simp [Val.treeSum, fBorMut, k]
        have hk := hsub_if k
        rw [hfst, hsum_eq, hfull]; omega
      · have hw := hc_w ℓ'
        let k := if ℓ' == ℓ_b then 1 else 0
        have hsum_eq : (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ')
            (splitPendingByTyDag t.R_reg (.borrowMut ℓ_b w) (.refMut ρ' τ')).2.1).sum =
            (ts.map fun t => if t.R_reg.contains ρ' then k else 0).sum +
            (ts.map fun t => listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTyDag t.R_reg w τ').2.1).sum := by
          rw [← map_sum_add]; congr 1; refine List.map_congr_left fun t _ => ?_
          dsimp only [splitPendingByTyDag]; split
          · simp [listSumCnt, Val.countBorrowMut, k]
          · simp
        have hfst : (splitPendingByTyDag R_all (.borrowMut ℓ_b w) (.refMut ρ' τ')).1.countBorrowMut ℓ' =
            (if R_all.contains ρ' then 0 else k) + (splitPendingByTyDag R_all w τ').1.countBorrowMut ℓ' := by
          dsimp only [splitPendingByTyDag]; split <;> simp [Val.countBorrowMut, k]
        have hfull : (Val.borrowMut ℓ_b w).countBorrowMut ℓ' = k + w.countBorrowMut ℓ' := by
          simp [Val.countBorrowMut, k]
        have hk := hsub_if k
        rw [hfst, hsum_eq, hfull]; omega
    | _ => simp [splitPendingByTyDag, listSumCnt, hz]

private theorem splitPendingByTyDag_pipeProjs_props (R R_all : List RegionVar)
    (hsub : ∀ ρ ∈ R, ρ ∈ R_all) (v : Val) (τ : Ty) :
    (∀ p ∈ (splitPendingByTyDag R v τ).2.2,
      (∃ σ τ_s, p = .projBorrows σ τ_s R ∧ valContainsSymB σ v = Bool.true ∧
        (v.countSym σ ≤ 1 → (splitPendingByTyDag R_all v τ).1.countSym σ = 0)) ∨
      (∃ ℓ' τ', p = .pendingProjBorrows ℓ' τ' R)) ∧
    ((∀ σ, v.countSym σ ≤ 1) →
      (((splitPendingByTyDag R v τ).2.2.filter AbsProj.isProjBorrows).map AbsProj.symId).Nodup) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _
  | loanShr _ _ | sym _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag]
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag]; split <;> simp
    | _ => simp [splitPendingByTyDag]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTyDag]; split <;> simp [AbsProj.isProjBorrows]
    | _ => simp [splitPendingByTyDag]
  | symB σ _ =>
    dsimp only [splitPendingByTyDag]; split
    · rename_i hca
      have hca_all : τ.containsAnyRegion R_all = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true] at hca ⊢
        obtain ⟨ρ, hρ, hcr⟩ := hca
        exact ⟨ρ, hsub ρ hρ, hcr⟩
      refine ⟨fun p hp => .inl ⟨σ, τ, List.mem_singleton.mp hp, by simp [valContainsSymB], fun _ => by
        simp [hca_all, Val.countSym]⟩,
        fun _ => by
          have heq : ([AbsProj.projBorrows σ τ R].filter AbsProj.isProjBorrows).map AbsProj.symId = [σ] := rfl
          rw [heq]; exact List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩⟩
    · simp
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      obtain ⟨h1, h2⟩ := ih τ₀
      simp only [splitPendingByTyDag, valContainsSymB, Val.countSym]
      exact ⟨h1, h2⟩
    | _ => simp [splitPendingByTyDag]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      obtain ⟨h1, h2⟩ := ih τ₁
      simp only [splitPendingByTyDag, valContainsSymB, Val.countSym]
      exact ⟨h1, h2⟩
    | _ => simp [splitPendingByTyDag]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      obtain ⟨h1, h2⟩ := ih τ'
      refine ⟨fun p hp => ?_, fun hu => ?_⟩
      · have hp' : p ∈ (splitPendingByTyDag R w τ').2.2 := by
          dsimp only [splitPendingByTyDag] at hp; split at hp <;> exact hp
        rcases h1 p hp' with ⟨σ, τ_s, rfl, hcb, hfz⟩ | hpend
        · refine .inl ⟨σ, τ_s, rfl, by simpa [valContainsSymB] using hcb, fun hu => ?_⟩
          have hfz' := hfz (by simpa [Val.countSym] using hu)
          dsimp only [splitPendingByTyDag]; split <;> simpa [Val.countSym] using hfz'
        · exact .inr hpend
      · have hnd := h2 (fun σ => by simpa [Val.countSym] using hu σ)
        dsimp only [splitPendingByTyDag]; split <;> exact hnd
    | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      obtain ⟨h10, h20⟩ := ih₀ τ₀
      obtain ⟨h11, h21⟩ := ih₁ τ₁
      refine ⟨fun p hp => ?_, fun hu => ?_⟩
      · simp only [splitPendingByTyDag, List.mem_append] at hp
        rcases hp with hp₀ | hp₁
        · rcases h10 p hp₀ with ⟨σ, τ_s, rfl, hcb, hfz⟩ | ⟨ℓ', τ', rfl⟩
          · refine .inl ⟨σ, τ_s, rfl, by simp [valContainsSymB, hcb], fun hcv => ?_⟩
            simp only [Val.countSym] at hcv ⊢
            have hp0 := valContainsSymB_le_countSym_dag hcb
            have hz₁ : v₁.countSym σ = 0 := by omega
            have hle₁ := Val.countSym_le_of_splitPendingByTyDag_fst R_all v₁ τ₁ σ
            have hw₀ := hfz (by omega)
            simp only [splitPendingByTyDag, Val.countSym] at hw₀ ⊢
            omega
          · exact .inr ⟨ℓ', τ', rfl⟩
        · rcases h11 p hp₁ with ⟨σ, τ_s, rfl, hcb, hfz⟩ | ⟨ℓ', τ', rfl⟩
          · refine .inl ⟨σ, τ_s, rfl, by simp [valContainsSymB, hcb], fun hcv => ?_⟩
            simp only [Val.countSym] at hcv ⊢
            have hp1 := valContainsSymB_le_countSym_dag hcb
            have hz₀ : v₀.countSym σ = 0 := by omega
            have hle₀ := Val.countSym_le_of_splitPendingByTyDag_fst R_all v₀ τ₀ σ
            have hw₁ := hfz (by omega)
            simp only [splitPendingByTyDag, Val.countSym] at hw₁ ⊢
            omega
          · exact .inr ⟨ℓ', τ', rfl⟩
      · have nd0 := h20 fun σ => by have := hu σ; simp only [Val.countSym] at this; omega
        have nd1 := h21 fun σ => by have := hu σ; simp only [Val.countSym] at this; omega
        dsimp only [splitPendingByTyDag]
        rw [List.filter_append, List.map_append, List.nodup_append]
        refine ⟨nd0, nd1, fun σ h0 y h1 heq => ?_⟩
        rw [← heq] at h1
        obtain ⟨p₀, hp₀f, hpeq₀⟩ := List.mem_map.mp h0
        obtain ⟨p₁, hp₁f, hpeq₁⟩ := List.mem_map.mp h1
        have hp₀ := (List.mem_filter.mp hp₀f).1
        have hp₁ := (List.mem_filter.mp hp₁f).1
        rcases h10 p₀ hp₀ with ⟨σ₀, τ₀', rfl, hcb₀, _⟩ | ⟨_, _, rfl⟩
        · rcases h11 p₁ hp₁ with ⟨σ₁, τ₁', rfl, hcb₁, _⟩ | ⟨_, _, rfl⟩
          · have hσ₀ : σ₀ = σ := hpeq₀
            have hσ₁ : σ₁ = σ := hpeq₁
            rw [hσ₀] at hcb₀; rw [hσ₁] at hcb₁
            have := hu σ; simp only [Val.countSym] at this
            have hpos₀ := valContainsSymB_le_countSym_dag hcb₀
            have hpos₁ := valContainsSymB_le_countSym_dag hcb₁
            omega
          · simp [AbsProj.isProjBorrows] at hp₁f
        · simp [AbsProj.isProjBorrows] at hp₀f
    | _ => simp [splitPendingByTyDag]
where
  Val.countSym_le_of_splitPendingByTyDag_fst (R : List RegionVar) (u : Val) (τu : Ty) (σ : SymId) :
      (splitPendingByTyDag R u τu).1.countSym σ ≤ u.countSym σ := by
    induction u generalizing τu with
    | symB _ _ => dsimp [splitPendingByTyDag]; split <;> simp [Val.countSym]
    | pair a b iha ihb =>
      cases τu with
      | pair τ₀ τ₁ => exact Nat.add_le_add (iha τ₀) (ihb τ₁)
      | _ => simp [splitPendingByTyDag]
    | left a _ ih =>
      cases τu with
      | sum τ₀ _ => exact ih τ₀
      | _ => simp [splitPendingByTyDag]
    | right a _ ih =>
      cases τu with
      | sum _ τ₁ => exact ih τ₁
      | _ => simp [splitPendingByTyDag]
    | borrowMut _ a ih =>
      cases τu with
      | refMut ρ' τ' =>
        dsimp only [splitPendingByTyDag]; split
        · exact Nat.le_trans (ih _) (by simp [Val.countSym])
        · simpa [Val.countSym] using ih _
      | _ => simp [splitPendingByTyDag]
    | loanMut _ _ =>
      cases τu with
      | refMut _ _ => dsimp [splitPendingByTyDag]; split <;> simp [Val.countSym]
      | _ => simp [splitPendingByTyDag]
    | borrowShr _ _ =>
      cases τu with
      | ref _ _ => dsimp only [splitPendingByTyDag]; split <;> simp [Val.countSym]
      | _ => simp [splitPendingByTyDag]
    | _ => cases τu <;> simp [splitPendingByTyDag]

private theorem splitPendingByTyDag_symWithTy_of_matches {R : List RegionVar} {v : Val} {τ : Ty}
    (hm : SplitPendingSymBMatchesTy v τ = Bool.true) :
    (∀ σ τ_s, valContainsAnySymWithTy (splitPendingByTyDag R v τ).1 σ τ_s = Bool.true →
      valContainsAnySymWithTy v σ τ_s = Bool.true) ∧
    (∀ σ τ_s, valContainsSymBWithTy (splitPendingByTyDag R v τ).1 σ τ_s = Bool.true →
      valContainsSymBWithTy v σ τ_s = Bool.true) ∧
    (∀ σ τ_s, valContainsSymWithTy (splitPendingByTyDag R v τ).1 σ τ_s = Bool.true →
      valContainsSymWithTy v σ τ_s = Bool.true) ∧
    (∀ σ, valContainsSymB σ (splitPendingByTyDag R v τ).1 = Bool.true →
      valContainsSymB σ v = Bool.true) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowRes _ _
  | loanShr _ _ | sym _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag]
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ =>
      dsimp only [splitPendingByTyDag]; split <;>
        simp [valContainsAnySymWithTy, valContainsSymBWithTy, valContainsSymWithTy, valContainsSymB]
    | _ => simp [splitPendingByTyDag]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ =>
      dsimp [splitPendingByTyDag]; split <;>
        simp [valContainsAnySymWithTy, valContainsSymBWithTy, valContainsSymWithTy, valContainsSymB]
    | _ => simp [splitPendingByTyDag]
  | symB σ' τ_old =>
    simp only [SplitPendingSymBMatchesTy, beq_iff_eq] at hm; subst hm
    dsimp only [splitPendingByTyDag]; split
    · simp [valContainsAnySymWithTy, valContainsSymBWithTy, valContainsSymWithTy, valContainsSymB]
    · simp
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingSymBMatchesTy] at hm
      obtain ⟨h1, h2, h3, h4⟩ := ih hm
      simp only [splitPendingByTyDag, valContainsAnySymWithTy, valContainsSymBWithTy,
        valContainsSymWithTy, valContainsSymB]
      exact ⟨h1, h2, h3, h4⟩
    | _ => simp [splitPendingByTyDag]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingSymBMatchesTy] at hm
      obtain ⟨h1, h2, h3, h4⟩ := ih hm
      simp only [splitPendingByTyDag, valContainsAnySymWithTy, valContainsSymBWithTy,
        valContainsSymWithTy, valContainsSymB]
      exact ⟨h1, h2, h3, h4⟩
    | _ => simp [splitPendingByTyDag]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingSymBMatchesTy] at hm
      obtain ⟨h1, h2, h3, h4⟩ := ih hm
      dsimp only [splitPendingByTyDag]; split
      · refine ⟨fun σ τ_s hc => by simpa [valContainsAnySymWithTy] using h1 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymBWithTy] using h2 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymWithTy] using h3 σ τ_s hc,
          fun σ hc => by simpa [valContainsSymB] using h4 σ hc⟩
      · exact ⟨fun σ τ_s hc => by simpa [valContainsAnySymWithTy] using h1 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymBWithTy] using h2 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymWithTy] using h3 σ τ_s hc,
          fun σ hc => by simpa [valContainsSymB] using h4 σ hc⟩
    | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingSymBMatchesTy, Bool.and_eq_true] at hm
      obtain ⟨h10, h20, h30, h40⟩ := ih₀ hm.1
      obtain ⟨h11, h21, h31, h41⟩ := ih₁ hm.2
      simp only [splitPendingByTyDag, valContainsAnySymWithTy, valContainsSymBWithTy,
        valContainsSymWithTy, valContainsSymB, Bool.or_eq_true]
      exact ⟨fun σ τ_s h => h.elim (fun ha => .inl (h10 σ τ_s ha)) (fun hb => .inr (h11 σ τ_s hb)),
        fun σ τ_s h => h.elim (fun ha => .inl (h20 σ τ_s ha)) (fun hb => .inr (h21 σ τ_s hb)),
        fun σ τ_s h => h.elim (fun ha => .inl (h30 σ τ_s ha)) (fun hb => .inr (h31 σ τ_s hb)),
        fun σ h => h.elim (fun ha => .inl (h40 σ ha)) (fun hb => .inr (h41 σ hb))⟩
    | _ => simp [splitPendingByTyDag]

private theorem splitPendingByTyDag_absValNoNestedRef (R_all : List RegionVar) {v : Val} {τ : Ty}
    (h : SplitPendingArgOKDag R_all v τ = Bool.true) :
    absValNoNestedRef (splitPendingByTyDag R_all v τ).1 = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp_all [SplitPendingArgOKDag, splitPendingByTyDag, absValNoNestedRef]
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag]; split <;> simp [absValNoNestedRef]
    | _ => simp_all [SplitPendingArgOKDag]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ => dsimp only [splitPendingByTyDag]; split <;> simp [absValNoNestedRef]
    | _ => simp [splitPendingByTyDag, absValNoNestedRef]
  | symB _ _ =>
    dsimp only [splitPendingByTyDag]; split <;> simp [absValNoNestedRef]
  | loanShr _ _ => simp [SplitPendingArgOKDag] at h
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp only [splitPendingByTyDag, absValNoNestedRef]
      exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp only [splitPendingByTyDag, absValNoNestedRef]
      exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp only [splitPendingByTyDag, absValNoNestedRef, Bool.and_eq_true]
      exact ⟨ih₀ h.1, ih₁ h.2⟩
    | _ => simp [SplitPendingArgOKDag] at h
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp only [splitPendingByTyDag, h.1.1, ↓reduceIte]
      exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h

private theorem splitPendingByTyDag_snd_absValNoNestedRef (R : List RegionVar) (v : Val) (τ : Ty) :
    ∀ w ∈ (splitPendingByTyDag R v τ).2.1, absValNoNestedRef w = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _
  | loanShr _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag]
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag]; split <;> simp [absValNoNestedRef]
    | _ => simp [splitPendingByTyDag]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ => dsimp only [splitPendingByTyDag]; split <;> simp
    | _ => simp [splitPendingByTyDag]
  | symB _ _ => dsimp only [splitPendingByTyDag]; split <;> simp
  | left w _ ih => cases τ with | sum τ₀ _ => exact ih τ₀ | _ => simp [splitPendingByTyDag]
  | right w _ ih => cases τ with | sum _ τ₁ => exact ih τ₁ | _ => simp [splitPendingByTyDag]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      intro w hw; simp only [splitPendingByTyDag, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact ih₀ τ₀ w hw₀
      · exact ih₁ τ₁ w hw₁
    | _ => simp [splitPendingByTyDag]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      intro u hu; dsimp only [splitPendingByTyDag] at hu
      split at hu
      · simp only [List.singleton_append, List.mem_cons] at hu
        rcases hu with rfl | hu
        · rfl
        · exact ih τ' u hu
      · exact ih τ' u hu
    | _ => simp [splitPendingByTyDag]

private theorem find?_filter_of_imp {α : Type _} (p q : α → Bool) (l : List α)
    (himp : ∀ x ∈ l, p x = Bool.true → q x = Bool.true) :
    (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih fun y hy => himp y (.tail _ hy)
    by_cases hpx : p x = Bool.true
    · have hqx : q x = Bool.true := himp x (.head _) hpx
      simp [hqx, hpx]
    · have hpf : p x = Bool.false := Bool.eq_false_iff.mpr hpx
      by_cases hqx : q x = Bool.true
      · simp [hqx, hpf, ih']
      · simp [Bool.eq_false_iff.mpr hqx, hpf, ih']

private theorem sum_map_filter_ne {g : SplitPendingTarget → Nat}
    {ts : List SplitPendingTarget} (hnd : (ts.map SplitPendingTarget.pipeId).Nodup)
    {t : SplitPendingTarget} (ht : t ∈ ts) :
    (ts.map g).sum = g t + ((ts.filter fun u => u.pipeId != t.pipeId).map g).sum := by
  induction ts with
  | nil => cases ht
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ht with rfl | htl
    · have hfilt : xs.filter (fun u => u.pipeId != t.pipeId) = xs := by
        rw [List.filter_eq_self]
        intro u hu
        simp only [bne_iff_ne, ne_eq]
        intro heq
        exact hnd.1 ⟨u, hu, heq⟩
      simp only [List.map_cons, List.sum_cons, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, hfilt]
    · have hne : x.pipeId ≠ t.pipeId := fun heq => hnd.1 ⟨t, htl, heq.symm⟩
      have ih' := ih hnd.2 htl
      simp only [List.map_cons, List.sum_cons, List.filter_cons, bne_iff_ne, ne_eq, hne,
        not_false_eq_true, ↓reduceIte]
      omega

private theorem absSumCnt_updateAbsListMulti_aux (cnt : Val → Nat) (v_gb : Val) (τ_in : Ty)
    (As : List RegionAbs) (ts : List SplitPendingTarget)
    (hnd_As : (As.map RegionAbs.absId).Nodup)
    (hnd_ts : (ts.map SplitPendingTarget.pipeId).Nodup)
    (hmem : ∀ t ∈ ts, ∃ A ∈ As, A.absId = t.pipeId) :
    absSumCnt cnt (As.map fun A =>
        match ts.find? (fun t => t.pipeId == A.absId) with
        | some t =>
          let (_, pipe_vals, pipe_projs) := splitPendingByTyDag t.R_reg v_gb τ_in
          { A with
            vals := A.vals ++ pipe_vals
            projs := t.pre_p ++ t.suf_p ++ pipe_projs
            noPureShr := A.noPureShr || !noShrPipeSymB t.R_reg v_gb }
        | none => A) =
      absSumCnt cnt As + (ts.map fun t => listSumCnt cnt (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum := by
  induction As generalizing ts with
  | nil =>
    have hnil : ts = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => by
      obtain ⟨_, hA, _⟩ := hmem t ht; cases hA
    subst hnil; rfl
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_As
    simp only [List.map_cons, absSumCnt_cons]
    cases hf : ts.find? (fun t => t.pipeId == A.absId) with
    | none =>
      have hmem' : ∀ t ∈ ts, ∃ B ∈ As, B.absId = t.pipeId := fun t ht => by
        obtain ⟨B, hB, hBid⟩ := hmem t ht
        rcases List.mem_cons.mp hB with rfl | hB'
        · have hfalse := List.find?_eq_none.mp hf t ht
          simp [hBid] at hfalse
        · exact ⟨B, hB', hBid⟩
      have ih' := ih ts hnd_As.2 hnd_ts hmem'
      dsimp only at ih' ⊢
      change listSumCnt cnt A.vals + absSumCnt cnt (As.map _) =
        listSumCnt cnt A.vals + absSumCnt cnt As + _
      omega
    | some t =>
      have ht : t ∈ ts := List.mem_of_find?_eq_some hf
      have htid : t.pipeId = A.absId := beq_iff_eq.mp (List.find?_some (p := fun u : SplitPendingTarget => u.pipeId == A.absId) hf)
      let ts' := ts.filter (fun u => u.pipeId != t.pipeId)
      have hnd_ts' : (ts'.map SplitPendingTarget.pipeId).Nodup :=
        (List.Sublist.map _ List.filter_sublist).nodup hnd_ts
      have hmem' : ∀ u ∈ ts', ∃ B ∈ As, B.absId = u.pipeId := fun u hu => by
        obtain ⟨hu_ts, hne_u⟩ := List.mem_filter.mp hu
        obtain ⟨B, hB, hBid⟩ := hmem u hu_ts
        rcases List.mem_cons.mp hB with rfl | hB'
        · simp [hBid, htid] at hne_u
        · exact ⟨B, hB', hBid⟩
      have hmap_eq : As.map (fun B =>
          match ts.find? (fun u => u.pipeId == B.absId) with
          | some u =>
            let (_, pipe_vals, pipe_projs) := splitPendingByTyDag u.R_reg v_gb τ_in
            { B with
              vals := B.vals ++ pipe_vals
              projs := u.pre_p ++ u.suf_p ++ pipe_projs
              noPureShr := B.noPureShr || !noShrPipeSymB u.R_reg v_gb }
          | none => B) =
          As.map (fun B =>
            match ts'.find? (fun u => u.pipeId == B.absId) with
            | some u =>
              let (_, pipe_vals, pipe_projs) := splitPendingByTyDag u.R_reg v_gb τ_in
              { B with
                vals := B.vals ++ pipe_vals
                projs := u.pre_p ++ u.suf_p ++ pipe_projs
                noPureShr := B.noPureShr || !noShrPipeSymB u.R_reg v_gb }
            | none => B) := by
        refine List.map_congr_left fun B hB => ?_
        have hB_ne : B.absId ≠ t.pipeId := fun he => hnd_As.1 ⟨B, hB, he.trans htid⟩
        rw [find?_filter_of_imp (fun u => u.pipeId == B.absId) (fun u => u.pipeId != t.pipeId) ts
          (fun u _ he => by rw [beq_iff_eq] at he; simp [bne_iff_ne, he, hB_ne])]
      have ih' := ih ts' hnd_As.2 hnd_ts' hmem'
      have hsum_ts := sum_map_filter_ne (g := fun u => listSumCnt cnt (splitPendingByTyDag u.R_reg v_gb τ_in).2.1) hnd_ts ht
      have hval_add : listSumCnt cnt (A.vals ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1) =
          listSumCnt cnt A.vals + listSumCnt cnt (splitPendingByTyDag t.R_reg v_gb τ_in).2.1 :=
        listSumCnt_append cnt A.vals _
      dsimp only [ts'] at ih' hmap_eq
      change listSumCnt cnt (A.vals ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1) + absSumCnt cnt (As.map _) =
        listSumCnt cnt A.vals + absSumCnt cnt As +
          (ts.map fun u => listSumCnt cnt (splitPendingByTyDag u.R_reg v_gb τ_in).2.1).sum
      rw [hval_add, hmap_eq, ih', hsum_ts]
      omega

private theorem absSumCnt_updateAbsListMulti (cnt : Val → Nat) {Ω₂ : State}
    {targets : List SplitPendingTarget} {v_gb : Val} {τ_in : Ty}
    (hall : Ω₂.AllUniqueAbs)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hmem : ∀ t ∈ targets, ∃ A ∈ Ω₂.abs, A.absId = t.pipeId) :
    absSumCnt cnt (updateAbsListMulti Ω₂ targets v_gb τ_in).abs =
      absSumCnt cnt Ω₂.abs +
        (targets.map fun t => listSumCnt cnt (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum :=
  absSumCnt_updateAbsListMulti_aux cnt v_gb τ_in Ω₂.abs targets hall hnd hmem

private theorem atMostOneOf_splitPendingMulti_bridge {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb w_rem : Val}
    {targets : List SplitPendingTarget}
    (hΩ : AtMostOneOf cnt Ω)
    (hall : Ω.AllUniqueAbs)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan w_rem = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hbot_z : ∀ τ, cnt (.bot τ) = 0)
    (hbor_ge : cnt v_gb ≤ cnt (.borrowMut ℓ v_gb))
    (hsum_le : cnt w_rem + (targets.map fun t => listSumCnt cnt (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum ≤
      cnt v_gb + cnt (.loanMut ℓ τ_in))
    (hcases : cnt v_gb = 0 → cnt w_rem ≤ cnt (.loanMut ℓ τ_in) ∧
      (targets.map fun t => listSumCnt cnt (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0) :
    AtMostOneOf cnt (updateAbsListMulti Ω₂ targets v_gb τ_in) := by
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  have hall₂ : Ω₂.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    rw [state_abs_map_absId_update_dag hupd₂, state_abs_map_absId_update_dag hupd₁]
    exact hall
  have hmem : ∀ t ∈ targets, ∃ A ∈ Ω₂.abs, A.absId = t.pipeId := fun t ht => by
    obtain ⟨A, hfind, _⟩ := hpipes t ht
    exact ⟨A, List.mem_of_find?_eq_some hfind,
      beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == t.pipeId) hfind)⟩
  have hb_sum := absSumCnt_updateAbsListMulti cnt hall₂ hnd hmem (v_gb := v_gb) (τ_in := τ_in)
  by_cases hvgb : cnt v_gb = 0
  · obtain ⟨hw_le, hls_z⟩ := hcases hvgb
    have h₁ : AtMostOneOf cnt Ω₁ :=
      hΩ.of_update_le hadd hbor hupd₁ huniq_bor (by rw [hbot_z]; exact Nat.zero_le _)
    have h₂ : AtMostOneOf cnt Ω₂ := h₁.of_update_le hadd hlook₁ hupd₂ huniq₁ hw_le
    have habs_eq : absSumCnt cnt (updateAbsListMulti Ω₂ targets v_gb τ_in).abs = absSumCnt cnt Ω₂.abs := by
      rw [hb_sum, hls_z, Nat.add_zero]
    refine ⟨fun id v hg => h₂.1 id v (by simpa [State.get?, updateAbsListMulti] using hg),
      fun id₁ id₂ v₁ v₂ hne h1 h2 hp => h₂.2.1 id₁ id₂ v₁ v₂ hne
        (by simpa [State.get?, updateAbsListMulti] using h1)
        (by simpa [State.get?, updateAbsListMulti] using h2) hp,
      by rw [habs_eq]; exact h₂.2.2.1,
      fun ⟨⟨id, v, hg, hp⟩, ha⟩ =>
        h₂.2.2.2 ⟨⟨id, v, by simpa [State.get?, updateAbsListMulti] using hg, hp⟩, by rwa [← habs_eq]⟩⟩
  · have hgb_pos : 1 ≤ cnt v_gb := Nat.pos_of_ne_zero hvgb
    obtain ⟨hf₁, _⟩ := state_update_cnt_balance hadd hbor hupd₁ huniq_bor
    obtain ⟨id₀, v₀, v₀', hv₀, hΩ₁_set, hle₀, heq₀⟩ := hf₁ hnotInAbs
    have hv₀_pos : 1 ≤ cnt v₀ := by omega
    have hv₀_le : cnt v₀ ≤ 1 := hΩ.1 id₀ v₀ hv₀
    have hv₀'_z : cnt v₀' = 0 := by rw [hbot_z] at heq₀; omega
    have henv₁_z : ∀ id' v', Ω₁ id' = some v' → cnt v' = 0 := fun id' v' hg => by
      rw [hΩ₁_set] at hg
      by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg; cases hg; exact hv₀'_z
      · rw [State.set_ne _ _ he] at hg; exact hΩ.2.1 id₀ id' v₀ v' (Ne.symm he) hv₀ hg hv₀_pos
    have habs_z : absSumCnt cnt Ω.abs = 0 := by
      cases h0 : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ _ => exfalso; exact hΩ.2.2.2 ⟨⟨id₀, v₀, hv₀, hv₀_pos⟩, by omega⟩
    have habs₁_z : absSumCnt cnt Ω₁.abs = 0 := by rw [hΩ₁_set]; exact habs_z
    obtain ⟨_, ht₂⟩ := state_update_cnt_balance hadd hlook₁ hupd₂ huniq₁
    obtain ⟨henv₂, _, heq₂⟩ := ht₂ hloanAbs
    have habs_out_le : absSumCnt cnt (updateAbsListMulti Ω₂ targets v_gb τ_in).abs ≤ 1 := by
      omega
    have henv_out_z : ∀ id' v', (updateAbsListMulti Ω₂ targets v_gb τ_in) id' = some v' →
        cnt v' = 0 := fun id' v' hg => by
      have hg₁ : Ω₁ id' = some v' := by simpa [State.get?, updateAbsListMulti, henv₂] using hg
      exact henv₁_z id' v' hg₁
    refine ⟨fun id v hg => by have := henv_out_z id v hg; omega,
      fun _ id₂ _ v₂ _ _ h2 hp => by have := henv_out_z id₂ v₂ h2; omega,
      habs_out_le,
      fun ⟨⟨id, v, hg, hp⟩, _⟩ => by have := henv_out_z id v hg; omega⟩

private theorem isZeroOf_splitPendingMulti_bridge {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb w_rem : Val}
    {targets : List SplitPendingTarget}
    (hz : IsZeroOf cnt Ω)
    (hall : Ω.AllUniqueAbs)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan w_rem = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hbot_z : ∀ τ, cnt (.bot τ) = 0)
    (hbor_ge : cnt v_gb ≤ cnt (.borrowMut ℓ v_gb))
    (hw_le : cnt v_gb = 0 → cnt w_rem ≤ cnt (.loanMut ℓ τ_in))
    (hls_z : cnt v_gb = 0 → (targets.map fun t => listSumCnt cnt (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0) :
    IsZeroOf cnt (updateAbsListMulti Ω₂ targets v_gb τ_in) := by
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  have hall₂ : Ω₂.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    rw [state_abs_map_absId_update_dag hupd₂, state_abs_map_absId_update_dag hupd₁]
    exact hall
  have hmem : ∀ t ∈ targets, ∃ A ∈ Ω₂.abs, A.absId = t.pipeId := fun t ht => by
    obtain ⟨A, hfind, _⟩ := hpipes t ht
    exact ⟨A, List.mem_of_find?_eq_some hfind,
      beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == t.pipeId) hfind)⟩
  obtain ⟨hf₁, _⟩ := state_update_cnt_balance hadd hbor hupd₁ huniq_bor
  obtain ⟨id₀, v₀, _, hv₀, _, hle₀, _⟩ := hf₁ hnotInAbs
  have hv₀_z : cnt v₀ = 0 := hz.1 id₀ v₀ hv₀
  have hvgb_z : cnt v_gb = 0 := by omega
  have hz₁ : IsZeroOf cnt Ω₁ := by
    obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hbor hupd₁ huniq_bor
    obtain ⟨id, w₀, w₀', hw₀, rfl, hle_u, heq⟩ := hfalse hnotInAbs
    have hzw₀ : cnt w₀ = 0 := hz.1 id w₀ hw₀
    have hw_z : cnt (.bot (.refMut 0 v_gb.ty)) = 0 := hbot_z _
    refine ⟨fun id' v' hg => ?_, by simpa using hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; cases hg; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' v' hg
  have hz₂ : IsZeroOf cnt Ω₂ := by
    obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook₁ hupd₂ huniq₁
    obtain ⟨henv, hle_u, heq⟩ := htrue hloanAbs
    have habs_z : absSumCnt cnt Ω₁.abs = 0 := hz₁.2
    have hw_le' := hw_le hvgb_z
    refine ⟨fun id' v' hg => hz₁.1 id' v' ?_, by omega⟩
    have : Ω₂ id' = Ω₁ id' := by simp [State.get?, henv]
    rwa [← this]
  have hb_sum := absSumCnt_updateAbsListMulti cnt hall₂ hnd hmem (v_gb := v_gb) (τ_in := τ_in)
  rw [hls_z hvgb_z, Nat.add_zero] at hb_sum
  refine ⟨fun id' v' hg => hz₂.1 id' v' (by simpa [State.get?, updateAbsListMulti] using hg),
    by rw [hb_sum]; exact hz₂.2⟩

private theorem isZeroOf_badBorrowShrResTy_splitPendingMulti {ℓ_ref : Loan} {τ_ref : Ty}
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {targets : List SplitPendingTarget}
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hz : IsZeroOf (Val.badBorrowShrResTy ℓ_ref τ_ref) Ω)
    (hall : Ω.AllUniqueAbs)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId)
    (huniqLoan : h_loan.UniqueAbsIn Ω) :
    IsZeroOf (Val.badBorrowShrResTy ℓ_ref τ_ref) (updateAbsListMulti Ω₂ targets v_gb τ_in) := by
  have hadd := valHoleAdditive_badBorrowShrResTy ℓ_ref τ_ref
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  have hall₂ : Ω₂.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    rw [state_abs_map_absId_update_dag hupd₂, state_abs_map_absId_update_dag hupd₁]
    exact hall
  have hmem : ∀ t ∈ targets, ∃ A ∈ Ω₂.abs, A.absId = t.pipeId := fun t ht => by
    obtain ⟨A, hfind, _⟩ := hpipes t ht
    exact ⟨A, List.mem_of_find?_eq_some hfind,
      beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == t.pipeId) hfind)⟩
  obtain ⟨hf₁, _⟩ := state_update_hole_balance hadd hbor hupd₁ huniq_bor
  obtain ⟨id₀, v₀, _, hv₀, _, hle₀, _⟩ := hf₁ hnotInAbs
  have hv₀_z := hz.1 id₀ v₀ hv₀
  have hvgb_z : v_gb.badBorrowShrResTy ℓ_ref τ_ref = 0 := by
    have : (Val.borrowMut ℓ v_gb).badBorrowShrResTy ℓ_ref τ_ref = v_gb.badBorrowShrResTy ℓ_ref τ_ref := rfl
    omega
  have hcnt := splitPendingByTyDag_single_counts_le (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in hvalid
  have hsum_z := hcnt.2.2.2.1 ℓ_ref τ_ref
  have hw_z : (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1.badBorrowShrResTy ℓ_ref τ_ref = 0 := by omega
  have hls_z : (targets.map fun t => listSumCnt (Val.badBorrowShrResTy ℓ_ref τ_ref)
      (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0 := by
    rw [list_sum_eq_zero_iff_dag]; intro n hn
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hn
    have ht_sum := (splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.2.2.1 ℓ_ref τ_ref
    omega
  have hz₁ := hz.of_hole_update_le hadd hbor hupd₁ huniq_bor (by simp [Val.badBorrowShrResTy])
  have hz₂ := hz₁.of_hole_update_le hadd hlook₁ hupd₂ huniq₁ (by rw [hw_z]; exact Nat.zero_le _)
  have hb_sum := absSumCnt_updateAbsListMulti (Val.badBorrowShrResTy ℓ_ref τ_ref) hall₂ hnd hmem
    (v_gb := v_gb) (τ_in := τ_in)
  rw [hls_z, Nat.add_zero] at hb_sum
  refine ⟨fun id' v' hg => hz₂.1 id' v' (by simpa [State.get?, updateAbsListMulti] using hg),
    by rw [hb_sum]; exact hz₂.2⟩

private theorem splitPendingMulti_stateContainsPred {P : Val → Bool}
    (hpair : ∀ a b, P (.pair a b) = (P a || P b))
    (hleft : ∀ a τ, P (.left a τ) = P a)
    (hright : ∀ a τ, P (.right a τ) = P a)
    (hborM : ∀ ℓ a, P (.borrowMut ℓ a) = P a)
    (hshr : ∀ ℓ a, P (.loanShr ℓ a) = P a)
    (hbot : ∀ τ, P (.bot τ) = Bool.false)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb w_rem : Val}
    {targets : List SplitPendingTarget}
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan w_rem = some Ω₂)
    (_hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId)
    (hw_rem : P w_rem = Bool.true → P v_gb = Bool.true)
    (hls : ∀ t ∈ targets, ∀ w ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1, P w = Bool.false) :
    ((∃ id v, (updateAbsListMulti Ω₂ targets v_gb τ_in) id = some v ∧ P v = Bool.true) ∨
     (∃ B ∈ (updateAbsListMulti Ω₂ targets v_gb τ_in).abs, ∃ v ∈ B.vals, P v = Bool.true)) →
    ((∃ id v, Ω id = some v ∧ P v = Bool.true) ∨
     (∃ B ∈ Ω.abs, ∃ v ∈ B.vals, P v = Bool.true)) := by
  have hlook_imp : ∀ {Ω₀ : State} {h : Hole} {u : Val},
      Ω₀.lookup h = some u → P u = Bool.true →
      (∃ id v, Ω₀ id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω₀.abs, ∃ v ∈ B.vals, P v = Bool.true) := by
    intro Ω₀ h; induction h with
    | id i => intro u hl hp; exact .inl ⟨i, u, hl, hp⟩
    | abs aid idx =>
      intro u hl hp; simp only [State.lookup] at hl
      cases hf : Ω₀.findAbs? aid with
      | none => simp [hf] at hl
      | some A =>
        simp only [hf] at hl
        exact .inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hl, hp⟩
    | step h δ ih =>
      intro u hl hp
      cases δ with
      | fst =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hpair, hp])
      | snd =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hpair, hp])
      | left =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hleft, hp])
      | right =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hright, hp])
      | borrowMut =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hborM, hp])
      | loanShr =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hshr, hp])
  have hupd_imp : ∀ {Ω₀ Ω' : State} {h : Hole} {w : Val},
      Ω₀.update h w = some Ω' →
      ((∃ id v, Ω' id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω'.abs, ∃ v ∈ B.vals, P v = Bool.true)) →
      ((∃ id v, Ω₀ id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω₀.abs, ∃ v ∈ B.vals, P v = Bool.true)) ∨
        P w = Bool.true := by
    intro Ω₀ Ω' h; induction h generalizing Ω' with
    | id i =>
      intro w hu hst; simp only [State.update, Option.some.injEq] at hu; subst hu
      rcases hst with ⟨id', v, hg, hp⟩ | habs
      · by_cases he : id' = i
        · subst he; rw [State.set_self] at hg; cases hg; exact .inr hp
        · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id', v, hg, hp⟩)
      · exact .inl (.inr habs)
    | abs aid idx =>
      intro w hu hst; simp only [State.update] at hu
      cases hf : Ω₀.findAbs? aid with
      | none => simp [hf] at hu
      | some A₀ =>
        simp only [hf] at hu; split at hu <;> try contradiction
        cases hu
        rcases hst with henv | ⟨B', hB', v, hv, hp⟩
        · exact .inl (.inl henv)
        · simp only [State.updateAbsVals, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          by_cases hBe : (B.absId == aid) = Bool.true
          · simp only [hBe, ↓reduceIte] at hv
            rcases List.mem_or_eq_of_mem_set hv with hm₀ | rfl
            · exact .inl (.inr ⟨A₀, List.mem_of_find?_eq_some hf, v, hm₀, hp⟩)
            · exact .inr hp
          · simp only [hBe, Bool.false_eq_true, ↓reduceIte] at hv
            exact .inl (.inr ⟨B, hB, v, hv, hp⟩)
    | step h δ ih =>
      intro w hu hst
      cases δ with
      | fst =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · rw [hpair, Bool.or_eq_true] at hp
            rcases hp with hpw | hpb
            · exact .inr hpw
            · exact .inl (hlook_imp hm (by simp [hpair, hpb]))
      | snd =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · rw [hpair, Bool.or_eq_true] at hp
            rcases hp with hpa | hpw
            · exact .inl (hlook_imp hm (by simp [hpair, hpa]))
            · exact .inr hpw
      | left =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hleft] at hp)
      | right =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hright] at hp)
      | borrowMut =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hborM] at hp)
      | loanShr =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hshr] at hp)
  intro hst
  have h2 : (∃ id v, Ω₂ id = some v ∧ P v = Bool.true) ∨
      (∃ B ∈ Ω₂.abs, ∃ v ∈ B.vals, P v = Bool.true) := by
    rcases hst with ⟨id, v, hg, hp⟩ | ⟨B, hB, v, hv, hp⟩
    · exact .inl ⟨id, v, by simpa [State.get?, updateAbsListMulti] using hg, hp⟩
    · simp only [updateAbsListMulti, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
      | none =>
        simp only [hf] at hv
        exact .inr ⟨B₀, hB₀, v, hv, hp⟩
      | some t =>
        simp only [hf, List.mem_append] at hv
        have ht : t ∈ targets := List.mem_of_find?_eq_some hf
        rcases hv with hv₀ | hv_ls
        · exact .inr ⟨B₀, hB₀, v, hv₀, hp⟩
        · exact absurd hp (by rw [hls t ht v hv_ls]; decide)
  rcases hupd_imp hupd₂ h2 with h1 | hw
  · rcases hupd_imp hupd₁ h1 with h0 | hbot_t
    · exact h0
    · rw [hbot] at hbot_t; cases hbot_t
  · exact hlook_imp hbor (by rw [hborM]; exact hw_rem hw)

theorem splitPendingMutBorrowMulti_preserves_partialStateWF
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {targets : List SplitPendingTarget}
    (hΩ : PartialStateWF Ω)
    (hnd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hdisjTargets : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hloanNotInShr : h_loan.insideSharedValue = Bool.false) :
    PartialStateWF (updateAbsListMulti Ω₂ targets v_gb τ_in) := by
  let R_all := targets.flatMap SplitPendingTarget.R_reg
  let w_rem := (splitPendingByTyDag R_all v_gb τ_in).1
  let Ω_out := updateAbsListMulti Ω₂ targets v_gb τ_in
  have hsubR : ∀ t ∈ targets, ∀ ρ ∈ t.R_reg, ρ ∈ R_all := fun t ht ρ hρ =>
    List.mem_flatMap.mpr ⟨t, ht, hρ⟩
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  have ⟨hlm_c, hsym_c, hclm_c, hbs_c, hws_c⟩ :=
    splitPendingByTyDag_single_counts_le R_all v_gb τ_in hvalid
  have ⟨hbm_multi, hcbm_multi⟩ :=
    splitPendingByTyDag_multi_borMut_le hdisjTargets hsubR v_gb τ_in
  have ⟨hfst_ls, hfst_bls, hfst_ns, hfst_out⟩ :=
    splitPendingByTyDag_fst_no_loanShr_treeSum (R := R_all) (v := v_gb) (τ := τ_in) hvalid
  have h_all : Ω_out.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    have hmap_out : Ω_out.abs.map RegionAbs.absId = Ω₂.abs.map RegionAbs.absId := by
      simp only [Ω_out, updateAbsListMulti, List.map_map, Function.comp_def]
      exact List.map_congr_left fun B _ => by split <;> rfl
    rw [hmap_out, state_abs_map_absId_update_dag hupd₂, state_abs_map_absId_update_dag hupd₁]
    exact hΩ.allUniqueAbs
  have h_noMixed : Ω_out.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      have hany₂ : Ω₂.AnyValTree (fLoanShr ℓ') := by
        rcases hshr with hE | ⟨B, hB, u, hu, hpos⟩
        · exact .inl hE
        · simp only [Ω_out, updateAbsListMulti, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB
          cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
          | none => simp only [hf] at hu; exact .inr ⟨B₀, hB₀, u, hu, hpos⟩
          | some t =>
            simp only [hf, List.mem_append] at hu
            rcases hu with hu₀ | hu_ls
            · exact .inr ⟨B₀, hB₀, u, hu₀, hpos⟩
            · have hws := (splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.2.2.2 u hu_ls
              have hz_u := hws.2.2.1 ℓ'; omega
      rcases State.AnyValTree.of_update hupd₂ hany₂ with hany₁ | hw_pos
      · rcases State.AnyValTree.of_update hupd₁ hany₁ with hany₀ | hb_pos
        · exact hany₀
        · simp [Val.treeSum, fLoanShr] at hb_pos
      · have hz_w : (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1.treeSum (fLoanShr ℓ') = 0 :=
          hfst_ls ℓ'
        omega
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · have hz_lm := isZeroOf_splitPendingMulti_bridge (valStepAdditive_countLoanMut ℓ')
        (isZeroOf_countLoanMut_iff.mpr hlm) hΩ.allUniqueAbs hnd hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂
        hpipes huniqLoan (fun _ => rfl) (by simp [Val.countLoanMut])
        (fun hv => by have := (hclm_c ℓ').1; rw [hv] at this; exact Nat.le_trans this (Nat.zero_le _))
        (fun _ => by
          rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          simp only [listSumCnt]; rw [list_sum_eq_zero_iff_dag]; intro y hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          exact ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.2.1 ℓ').2 w hw)
      exact Classical.byContradiction fun _ => isZeroOf_countLoanMut_iff.mp hz_lm hlm'
    · have hz_bm := isZeroOf_splitPendingMulti_bridge (valStepAdditive_countBorrowMut ℓ')
        (isZeroOf_countBorrowMut_iff.mpr hbm) hΩ.allUniqueAbs hnd hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂
        hpipes huniqLoan (fun _ => rfl) (by simp only [Val.countBorrowMut]; split <;> omega)
        (fun hv => by
          have h := hcbm_multi ℓ'
          have : w_rem.countBorrowMut ℓ' = 0 := by
            change (splitPendingByTyDag R_all v_gb τ_in).1.countBorrowMut ℓ' = 0; omega
          rw [this]; exact Nat.zero_le _)
        (fun hv => by
          have h := hcbm_multi ℓ'
          change (targets.map fun t => listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0
          omega)
      exact Classical.byContradiction fun _ => isZeroOf_countBorrowMut_iff.mp hz_bm hbm'
  have h_sym : Ω_out.UniqueSym := fun σ => (atMostOneSym_iff).mpr <|
    atMostOneOf_splitPendingMulti_bridge (valStepAdditive_countSym σ)
      ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))
      hΩ.allUniqueAbs hnd hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipes huniqLoan
      (fun _ => rfl) (by simp [Val.countSym])
      (by
        have h1 : (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1.countSym σ ≤
            v_gb.countSym σ := (hsym_c σ).1
        have h2 : (targets.map fun t => listSumCnt (Val.countSym σ)
            (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0 := by
          rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          simp only [listSumCnt]; rw [list_sum_eq_zero_iff_dag]; intro y hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          exact ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.1 σ).2 w hw
        dsimp only [w_rem, R_all] at *
        omega)
      (fun hv => by
        refine ⟨Nat.le_trans (by rw [← hv]; exact (hsym_c σ).1) (Nat.zero_le _), ?_⟩
        rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        simp only [listSumCnt]; rw [list_sum_eq_zero_iff_dag]; intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        exact ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.1 σ).2 w hw)
  have h_lm : Ω_out.UniqueLoanMut := fun ℓ' => (atMostOneLoanMut_iff).mpr <|
    atMostOneOf_splitPendingMulti_bridge (valStepAdditive_countLoanMut ℓ')
      ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ'))
      hΩ.allUniqueAbs hnd hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipes huniqLoan
      (fun _ => rfl) (by simp [Val.countLoanMut])
      (by
        have h1 : (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1.countLoanMut ℓ' ≤
            v_gb.countLoanMut ℓ' := (hclm_c ℓ').1
        have h2 : (targets.map fun t => listSumCnt (Val.countLoanMut ℓ')
            (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0 := by
          rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          simp only [listSumCnt]; rw [list_sum_eq_zero_iff_dag]; intro y hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          exact ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.2.1 ℓ').2 w hw
        dsimp only [w_rem, R_all] at *
        omega)
      (fun hv => by
        refine ⟨Nat.le_trans (by rw [← hv]; exact (hclm_c ℓ').1) (Nat.zero_le _), ?_⟩
        rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        simp only [listSumCnt]; rw [list_sum_eq_zero_iff_dag]; intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        exact ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.2.1 ℓ').2 w hw)
  have h_bm : Ω_out.UniqueBorrowMut := fun ℓ' => (atMostOneBorrowMut_iff).mpr <|
    atMostOneOf_splitPendingMulti_bridge (valStepAdditive_countBorrowMut ℓ')
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ'))
      hΩ.allUniqueAbs hnd hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipes huniqLoan
      (fun _ => rfl) (by simp only [Val.countBorrowMut]; split <;> omega)
      (by
        have := hcbm_multi ℓ'
        change (splitPendingByTyDag R_all v_gb τ_in).1.countBorrowMut ℓ' +
            (targets.map fun t => listSumCnt (Val.countBorrowMut ℓ')
              (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum ≤
          v_gb.countBorrowMut ℓ' + (Val.loanMut ℓ τ_in).countBorrowMut ℓ'
        omega)
      (fun hv => by
        have := hcbm_multi ℓ'
        change (splitPendingByTyDag R_all v_gb τ_in).1.countBorrowMut ℓ' ≤ (Val.loanMut ℓ τ_in).countBorrowMut ℓ' ∧
          (targets.map fun t => listSumCnt (Val.countBorrowMut ℓ')
            (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0
        exact ⟨by omega, by omega⟩)
  have h_ns : Ω_out.NoStackedLoanShr := by
    have hns₁ : Ω₁.NoStackedLoanShr := hΩ.noStackedLoanShr.of_update hupd₁ rfl (Or.inl rfl)
    have hns₂ : Ω₂.NoStackedLoanShr := hns₁.of_update hupd₂ hfst_ns (Or.inl hfst_out)
    refine ⟨fun id v hg => hns₂.1 id v (by simpa [Ω_out, State.get?, updateAbsListMulti] using hg), fun B hB v hv => ?_⟩
    simp only [Ω_out, updateAbsListMulti, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
    | none => simp only [hf] at hv; exact hns₂.2 B₀ hB₀ v hv
    | some t =>
      simp only [hf, List.mem_append] at hv
      rcases hv with hv₀ | hv_ls
      · exact hns₂.2 B₀ hB₀ v hv₀
      · exact ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.2.2.2 v hv_ls).1
  have h_env : Ω_out.EnvIsEnvVal := by
    have he₁ : Ω₁.EnvIsEnvVal := hΩ.envIsEnvVal.of_update hupd₁ (fun _ => rfl)
    have he₂ : Ω₂.EnvIsEnvVal := he₁.of_update hupd₂ (fun hfa => by rw [hloanAbs] at hfa; cases hfa)
    intro id v hg; exact he₂ id v (by simpa [Ω_out, State.get?, updateAbsListMulti] using hg)
  have h_slt : Ω_out.SharedLoansTyped := fun ℓ' => by
    obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
    have hns_bor := insideSharedValue_of_insideBorrowedValue_false hnotInBor
    have hzl₁ := isZeroOf_badLoanShrTy_of_update_le hzl hbor hupd₁ huniq_bor
      (Or.inl hns_bor) (by simp [Val.badLoanShrTy])
    have hzl₂ := isZeroOf_badLoanShrTy_of_update_le hzl₁ hlook₁ hupd₂ huniq₁
      (Or.inl hloanNotInShr) (by rw [hfst_bls ℓ' τ_ref]; exact Nat.zero_le _)
    have hall₂ : Ω₂.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [state_abs_map_absId_update_dag hupd₂, state_abs_map_absId_update_dag hupd₁]
      exact hΩ.allUniqueAbs
    have hmem : ∀ t ∈ targets, ∃ A ∈ Ω₂.abs, A.absId = t.pipeId := fun t ht => by
      obtain ⟨A, hfind, _⟩ := hpipes t ht
      exact ⟨A, List.mem_of_find?_eq_some hfind,
        beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.absId == t.pipeId) hfind)⟩
    have hzl_out : IsZeroOf (Val.badLoanShrTy ℓ' τ_ref) Ω_out := by
      have hb_out := absSumCnt_updateAbsListMulti (Val.badLoanShrTy ℓ' τ_ref) hall₂ hnd hmem
        (v_gb := v_gb) (τ_in := τ_in)
      have hls_z : (targets.map fun t => listSumCnt (Val.badLoanShrTy ℓ' τ_ref)
          (splitPendingByTyDag t.R_reg v_gb τ_in).2.1).sum = 0 := by
        rw [list_sum_eq_zero_iff_dag]; intro x hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        simp only [listSumCnt]; rw [list_sum_eq_zero_iff_dag]; intro y hy
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        exact ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.2.2.2 w hw).2.2.2 ℓ' τ_ref
      rw [hls_z, Nat.add_zero] at hb_out
      exact ⟨fun id' v' hg => hzl₂.1 id' v' (by simpa [Ω_out, State.get?, updateAbsListMulti] using hg),
        by dsimp only [Ω_out]; rw [hb_out]; exact hzl₂.2⟩
    exact ⟨τ_ref, hzl_out, isZeroOf_badBorrowShrResTy_splitPendingMulti hvalid hzb hΩ.allUniqueAbs hnd
      hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipes huniqLoan⟩
  exact ⟨h_all, h_noMixed, h_sym, h_lm, h_bm, h_ns, h_env, h_slt⟩
where
  isZeroOf_countLoanMut_iff {Ω : State} {ℓ : Loan} :
      IsZeroOf (Val.countLoanMut ℓ) Ω ↔ ¬ Ω.containsLoanMut ℓ :=
    isZeroOf_iff_not_exists (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)

theorem splitPendingMutBorrowMulti_preserves_stateProjWF
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {targets : List SplitPendingTarget}
    (_hall : Ω.AllUniqueAbs) (husym : Ω.UniqueSym)
    (hproj : StateProjWF Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hulm_out : (updateAbsListMulti Ω₂ targets v_gb τ_in).UniqueLoanMut)
    (hubm_out : (updateAbsListMulti Ω₂ targets v_gb τ_in).UniqueBorrowMut)
    (hsplitTy : SplitPendingSymBMatchesTy v_gb τ_in = Bool.true) :
    StateProjWF (updateAbsListMulti Ω₂ targets v_gb τ_in) := by
  let R_all := targets.flatMap SplitPendingTarget.R_reg
  let w_rem := (splitPendingByTyDag R_all v_gb τ_in).1
  let Ω_out := updateAbsListMulti Ω₂ targets v_gb τ_in
  have hsubR : ∀ t ∈ targets, ∀ ρ ∈ t.R_reg, ρ ∈ R_all := fun t ht ρ hρ =>
    List.mem_flatMap.mpr ⟨t, ht, hρ⟩
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hcnt := splitPendingByTyDag_single_counts_le R_all v_gb τ_in hvalid
  have hsw := splitPendingByTyDag_symWithTy_of_matches (R := R_all) hsplitTy
  have hmap_id_projs : Ω₂.abs.map (fun B => (B.absId, B.projs)) =
      Ω.abs.map (fun B => (B.absId, B.projs)) := by
    rw [state_abs_map_id_projs_update_dag hupd₂, state_abs_map_id_projs_update_dag hupd₁]
  have hpre_Ω : ∀ B₀ ∈ Ω₂.abs, ∃ B_org ∈ Ω.abs, B_org.absId = B₀.absId ∧ B_org.projs = B₀.projs := by
    intro B₀ hB₀
    have hmem : (B₀.absId, B₀.projs) ∈ Ω.abs.map (fun B => (B.absId, B.projs)) := by
      rw [← hmap_id_projs]; exact List.mem_map_of_mem hB₀
    obtain ⟨B_org, hB_org, hpair⟩ := List.mem_map.mp hmem
    injection hpair with h1 h2
    exact ⟨B_org, hB_org, h1, h2⟩
  have hpre_out : ∀ B ∈ Ω_out.abs, ∃ B_org ∈ Ω.abs,
      B_org.absId = B.absId ∧
      (B.projs = B_org.projs ∨
        ∃ t ∈ targets,
          B.absId = t.pipeId ∧
          B.projs = t.pre_p ++ t.suf_p ++ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
          B_org.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p) := by
    intro B hB
    simp only [Ω_out, updateAbsListMulti, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    obtain ⟨B_org, hB_org, hid, hpr⟩ := hpre_Ω B₀ hB₀
    cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
    | none =>
      exact ⟨B_org, hB_org, by simp [hid], .inl (by simp [hpr])⟩
    | some t =>
      have ht : t ∈ targets := List.mem_of_find?_eq_some hf
      have htid : t.pipeId = B₀.absId := beq_iff_eq.mp
        (List.find?_some (p := fun u : SplitPendingTarget => u.pipeId == B₀.absId) hf)
      obtain ⟨A_pipe, hfind, huniqP, hA_projs⟩ := hpipes t ht
      have hB₀_eq : B₀ = A_pipe := eq_of_find?_of_countP_le_one hfind huniqP hB₀
        (beq_iff_eq.mpr htid.symm)
      subst hB₀_eq
      exact ⟨B_org, hB_org, by simp [hid],
        .inr ⟨t, ht, by simp [htid], by simp, hpr.trans hA_projs⟩⟩
  have hls_not_sym : ∀ (t : SplitPendingTarget), ∀ σ {w},
      w ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.1 → w.countSym σ = 0 := fun t σ w hw =>
    ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.1 σ).2 w hw
  have hpipes' : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId :=
    fun t ht => let ⟨A, h1, h2, _⟩ := hpipes t ht; ⟨A, h1, h2⟩
  have hsymB_sub : ∀ {σ}, σ ∈ stateValSymBs Ω_out → σ ∈ stateValSymBs Ω := fun {σ} hm => by
    rw [mem_stateValSymBs_iff] at hm ⊢
    dsimp only [Ω_out] at hm
    exact splitPendingMulti_stateContainsPred (P := valContainsSymB σ)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) hbor hupd₁ hupd₂ hpipes' (hsw.2.2.2 σ)
      (fun t _ w hw => by
        cases hc : valContainsSymB σ w with
        | false => rfl
        | true => have := valContainsSymB_le_countSym_dag hc; have := hls_not_sym t σ hw; omega)
      hm
  have hsymBWithTy_sub : ∀ {σ τ}, stateContainsSymBWithTy Ω_out σ τ → stateContainsSymBWithTy Ω σ τ :=
    fun {σ τ} hm => by
      dsimp only [Ω_out, stateContainsSymBWithTy] at hm
      exact splitPendingMulti_stateContainsPred (P := fun v => valContainsSymBWithTy v σ τ)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) hbor hupd₁ hupd₂ hpipes' (hsw.2.1 σ τ)
        (fun t _ w hw => by
          cases hc : valContainsSymBWithTy w σ τ with
          | false => rfl
          | true =>
            have := valContainsSymB_le_countSym_dag (valContainsSymB_of_valContainsSymBWithTy hc)
            have := hls_not_sym t σ hw; omega)
        hm
  have hps_no_pl : ∀ (t : SplitPendingTarget),
      (splitPendingByTyDag t.R_reg v_gb τ_in).2.2.filterMap AbsProj.projLoansSlotData? = [] := fun t => by
    have hpp := splitPendingByTyDag_pipeProjs_props t.R_reg t.R_reg (fun _ h => h) v_gb τ_in
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases hpp.1 p hp with ⟨σ, τ_s, rfl, _, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hsymType_sub : ∀ {σ τ}, StateSymBType Ω_out σ τ → StateSymBType Ω σ τ :=
    fun h1 => hsymBWithTy_sub h1
  have hvgb_count_le_one : ∀ σ, v_gb.countSym σ ≤ 1 := fun σ => by
    obtain ⟨hf₁, _⟩ := state_update_cnt_balance (valStepAdditive_countSym σ) hbor hupd₁ huniq_bor
    obtain ⟨id₀, v₀, _, hv₀, _, hle₀, _⟩ := hf₁ hnotInAbs
    have := ((atMostOneSym_iff).mp (husym σ)).1 id₀ v₀ hv₀
    have : v_gb.countSym σ = (Val.borrowMut ℓ v_gb).countSym σ := rfl
    omega
  have hvgb_symB_in_Ω : ∀ {σ}, valContainsSymB σ v_gb = Bool.true → σ ∈ stateValSymBs Ω := fun {σ} hcb =>
    mem_stateValSymBs_iff.mpr (stateContainsSymB_of_lookup_dag hbor hcb)
  have hprojs_sub_pl : ∀ B ∈ Ω_out.abs, ∃ B_org ∈ Ω.abs, B.projLoansData.Sublist B_org.projLoansData := by
    intro B hB
    obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
    refine ⟨B_org, hB_org, ?_⟩
    rcases hpr with hpr | ⟨t, _, _, hpr, horg_eq⟩
    · simp [RegionAbs.projLoansData, hpr]
    · simp only [RegionAbs.projLoansData]
      rw [hpr, horg_eq, List.filterMap_append, hps_no_pl t, List.append_nil,
        List.filterMap_append, List.filterMap_append, List.filterMap_append]
      have hnil : ([AbsProj.pendingProjBorrows ℓ τ_in t.R_reg].filterMap AbsProj.projLoansSlotData?) = [] := rfl
      rw [hnil, List.append_nil]
      exact .refl _
  have hkey_disj_loan_symProj : ∀ (l₁ : List (Loan × DataTy)) (l₂ : List (SlotKey × DataTy)),
      (∀ k ∈ l₂, ∃ σ R, k.1 = .symProj σ R) →
      ∀ a ∈ l₁.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)), ∀ b ∈ l₂, a ≠ b := by
    intro l₁ l₂ hl₂ a ha b hb heq
    obtain ⟨⟨ℓa, τa⟩, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨σ, R, hkey⟩ := hl₂ b hb
    rw [← heq] at hkey; cases hkey
  have hpl_is_symProj : ∀ (ps : List AbsProj), ∀ k ∈ ps.filterMap AbsProj.projLoansSlotData?,
      ∃ σ R, k.1 = .symProj σ R := by
    intro ps k hk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hk
    cases p <;> simp [AbsProj.projLoansSlotData?] at hp
    obtain ⟨dty, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hpb_is_symProj : ∀ (ps : List AbsProj), ∀ k ∈ ps.filterMap AbsProj.projBorrowsSlotData?,
      ∃ σ R, k.1 = .symProj σ R := by
    intro ps k hk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hk
    cases p <;> simp [AbsProj.projBorrowsSlotData?] at hp
    obtain ⟨dty, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  refine {
    inSlotNodup := fun B hB => by
      simp only [RegionAbs.inSlotData, List.nodup_append]
      have hnd_lm : (B.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup :=
        loansMutData_slot_nodup_of_unique_dag fun ℓ' =>
          Nat.le_trans (mem_le_absSumCnt_dag hB) ((atMostOneLoanMut_iff).mp (hulm_out ℓ')).2.2.1
      obtain ⟨B_org, hB_org, hsub⟩ := hprojs_sub_pl B hB
      have hnd_pl : B.projLoansData.Nodup :=
        hsub.nodup (List.nodup_append.mp (hproj.inSlotNodup B_org hB_org)).2.1
      exact ⟨hnd_lm, hnd_pl, hkey_disj_loan_symProj _ _ (hpl_is_symProj B.projs)⟩
    outSlotNodup := fun B hB => by
      simp only [RegionAbs.outSlotData, List.nodup_append]
      have hnd_bm : (B.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup :=
        borrowsMutData_slot_nodup_of_unique_dag fun ℓ' =>
          Nat.le_trans (mem_le_absSumCnt_dag hB) ((atMostOneBorrowMut_iff).mp (hubm_out ℓ')).2.2.1
      have hnd_pb : B.projBorrowsData.Nodup := by
        obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
        rcases hpr with hpr | ⟨t, ht, _, hpr, horg_eq⟩
        · have := (List.nodup_append.mp (hproj.outSlotNodup B_org hB_org)).2.1
          simpa [RegionAbs.projBorrowsData, hpr] using this
        · have hpp := splitPendingByTyDag_pipeProjs_props t.R_reg R_all (hsubR t ht) v_gb τ_in
          have hnd_ps := hpp.2 hvgb_count_le_one
          simp only [RegionAbs.projBorrowsData]
          rw [hpr, List.filterMap_append, List.nodup_append]
          have hsub_pre : ((t.pre_p ++ t.suf_p).filterMap AbsProj.projBorrowsSlotData?).Sublist B_org.projBorrowsData := by
            simp only [RegionAbs.projBorrowsData]
            rw [horg_eq, List.filterMap_append, List.filterMap_append, List.filterMap_append]
            have hnil : ([AbsProj.pendingProjBorrows ℓ τ_in t.R_reg].filterMap AbsProj.projBorrowsSlotData?) = [] := rfl
            rw [hnil, List.append_nil]
            exact .refl _
          have hnd_pre : ((t.pre_p ++ t.suf_p).filterMap AbsProj.projBorrowsSlotData?).Nodup :=
            hsub_pre.nodup (List.nodup_append.mp (hproj.outSlotNodup B_org hB_org)).2.1
          let ps_pipe := (splitPendingByTyDag t.R_reg v_gb τ_in).2.2
          have hps_filt_eq : ps_pipe.filterMap AbsProj.projBorrowsSlotData? =
              (ps_pipe.filter AbsProj.isProjBorrows).filterMap AbsProj.projBorrowsSlotData? := by
            clear hnd_ps
            dsimp only [ps_pipe]
            induction (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 with
            | nil => rfl
            | cons q qs ihq =>
              cases q with
              | projBorrows _ _ _ =>
                simp only [List.filter_cons, AbsProj.isProjBorrows, ↓reduceIte, List.filterMap_cons, ihq]
              | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp only [List.filter_cons, AbsProj.isProjBorrows, Bool.false_eq_true, ↓reduceIte,
                  List.filterMap_cons, AbsProj.projBorrowsSlotData?, ihq]
          have hnd_ps_slots : (ps_pipe.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
            rw [hps_filt_eq]
            exact projBorrows_filterMap_nodup_dag hnd_ps fun p hp => by
              have hmem := List.mem_filter.mp hp
              rcases hpp.1 p hmem.1 with ⟨σ, τ_s, rfl, _, _⟩ | ⟨_, _, rfl⟩
              · exact ⟨σ, τ_s, t.R_reg, rfl⟩
              · simp [AbsProj.isProjBorrows] at hmem
          refine ⟨hnd_pre, hnd_ps_slots, fun k hk0 y hk1 heq => ?_⟩
          rw [← heq] at hk1
          obtain ⟨p₀, hp₀, hkp₀⟩ := List.mem_filterMap.mp hk0
          obtain ⟨p₁, hp₁, hkp₁⟩ := List.mem_filterMap.mp hk1
          rcases hpp.1 p₁ hp₁ with ⟨σ₁, τ₁, rfl, hcb₁, _⟩ | ⟨_, _, rfl⟩
          · cases p₀ with
            | projBorrows σ₀ τ₀ R₀ =>
              simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hkp₀ hkp₁
              obtain ⟨_, _, rfl⟩ := hkp₀; obtain ⟨_, _, hkeq⟩ := hkp₁
              injection hkeq with hkey _; injection hkey with hσ _
              subst hσ
              have hp₀_A : AbsProj.projBorrows σ₁ τ₀ R₀ ∈ B_org.projs := by
                rw [horg_eq]; simp only [List.mem_append] at hp₀ ⊢
                rcases hp₀ with h1 | h2; exact .inl (.inl h1); exact .inr h2
              exact hproj.noProjBorrowsInValSymBs B_org hB_org σ₁ τ₀ R₀ hp₀_A (hvgb_symB_in_Ω hcb₁)
            | _ => simp [AbsProj.projBorrowsSlotData?] at hkp₀
          · simp [AbsProj.projBorrowsSlotData?] at hkp₁
      exact ⟨hnd_bm, hnd_pb, hkey_disj_loan_symProj _ _ (hpb_is_symProj B.projs)⟩
    noProjBorrowsInValSymBs := fun B hB σ τ R hpb hm => by
      obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
      have hold_case : AbsProj.projBorrows σ τ R ∈ B_org.projs → False := fun hpb₀ =>
        hproj.noProjBorrowsInValSymBs B_org hB_org σ τ R hpb₀ (hsymB_sub hm)
      rcases hpr with hpr | ⟨t, ht, _, hpr, horg_eq⟩
      · exact hold_case (hpr ▸ hpb)
      · rw [hpr, List.mem_append] at hpb
        rcases hpb with hpre | hps
        · refine hold_case ?_
          rw [horg_eq]; simp only [List.mem_append] at hpre ⊢
          rcases hpre with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · have hpp := splitPendingByTyDag_pipeProjs_props t.R_reg R_all (hsubR t ht) v_gb τ_in
          obtain ⟨σ', τ', heq, hcb, hfz⟩ := (hpp.1 _ hps).resolve_right fun ⟨_, _, heq⟩ => by cases heq
          injection heq with hσ; subst hσ
          have hw_z : w_rem.countSym σ = 0 := hfz (hvgb_count_le_one σ)
          have hdisj_hb : h_loan.Disjoint h_borrow := by
            rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
            · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
            · exact hd
          have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
            rw [State.lookup_of_update_disjoint hdisj_hb.symm hupd₁, hloan]
          have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
          have hadd := valStepAdditive_countSym σ
          obtain ⟨hf₁, _⟩ := state_update_cnt_balance hadd hbor hupd₁ huniq_bor
          obtain ⟨id₀, v₀, v₀', hv₀, hΩ₁_set, hle₀, heq₀⟩ := hf₁ hnotInAbs
          have hpos_gb : 1 ≤ v_gb.countSym σ := valContainsSymB_le_countSym_dag hcb
          have hpos_v₀ : 1 ≤ v₀.countSym σ := by
            have : (Val.borrowMut ℓ v_gb).countSym σ = v_gb.countSym σ := rfl; omega
          have hamo := (atMostOneSym_iff).mp (husym σ)
          have hv₀_le : v₀.countSym σ ≤ 1 := hamo.1 id₀ v₀ hv₀
          have hv₀'_z : v₀'.countSym σ = 0 := by simp [Val.countSym] at heq₀; omega
          have henv₁_z : ∀ id' v', Ω₁ id' = some v' → v'.countSym σ = 0 := fun id' v' hg => by
            rw [hΩ₁_set] at hg
            by_cases he : id' = id₀
            · subst he; rw [State.set_self] at hg; cases hg; exact hv₀'_z
            · rw [State.set_ne _ _ he] at hg; exact hamo.2.1 id₀ id' v₀ v' (Ne.symm he) hv₀ hg hpos_v₀
          have habs_z : absSumCnt (Val.countSym σ) Ω.abs = 0 := by
            cases h0 : absSumCnt (Val.countSym σ) Ω.abs with
            | zero => rfl
            | succ _ => exfalso; exact hamo.2.2.2 ⟨⟨id₀, v₀, hv₀, hpos_v₀⟩, by omega⟩
          have habs₁_z : absSumCnt (Val.countSym σ) Ω₁.abs = 0 := by rw [hΩ₁_set]; exact habs_z
          obtain ⟨_, ht₂⟩ := state_update_cnt_balance hadd hlook₁ hupd₂ huniq₁
          obtain ⟨henv₂, _, heq₂⟩ := ht₂ hloanAbs
          have habs₂_z : absSumCnt (Val.countSym σ) Ω₂.abs = 0 := by
            simp [Val.countSym] at heq₂; rw [hw_z, habs₁_z] at heq₂; exact heq₂
          have habs_out_z : absSumCnt (Val.countSym σ) Ω_out.abs = 0 := by
            simp only [Ω_out, absSumCnt, updateAbsListMulti, List.map_map, Function.comp_def]
            rw [list_sum_eq_zero_iff_dag]; intro x hx
            obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hx
            have hB₀_z : listSumCnt (Val.countSym σ) B₀.vals = 0 := by
              have := mem_le_absSumCnt_dag (cnt := Val.countSym σ) hB₀; omega
            cases hf : targets.find? (fun u => u.pipeId == B₀.absId) with
            | none => exact hB₀_z
            | some u =>
              have hls_u : listSumCnt (Val.countSym σ) (splitPendingByTyDag u.R_reg v_gb τ_in).2.1 = 0 := by
                simp only [listSumCnt]; rw [list_sum_eq_zero_iff_dag]; intro n hn
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn; exact hls_not_sym u σ hw
              simp only [listSumCnt_append, hB₀_z, hls_u]
          have hz_out : IsZeroOf (Val.countSym σ) Ω_out :=
            ⟨fun id' v' hg => henv₁_z id' v' (by simpa [Ω_out, State.get?, updateAbsListMulti, henv₂] using hg),
             habs_out_z⟩
          rw [mem_stateValSymBs_iff] at hm
          rcases hm with ⟨id', v', hg, hcb'⟩ | ⟨C, hC, v', hv', hcb'⟩
          · have := hz_out.1 id' v' hg; have := valContainsSymB_le_countSym_dag hcb'; omega
          · have hle : 1 ≤ absSumCnt (Val.countSym σ) Ω_out.abs :=
              Nat.le_trans (valContainsSymB_le_countSym_dag hcb')
                (Nat.le_trans (mem_le_listSumCnt_dag hv') (mem_le_absSumCnt_dag hC))
            rw [hz_out.2] at hle; cases hle
    projLoansEqUpToRegions := fun B hB σ τ hst τ' R hpl => by
      obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
      have hpl₀ : AbsProj.projLoans σ τ' R ∈ B_org.projs := by
        rcases hpr with h | ⟨t, ht, _, h, horg_eq⟩; rwa [← h]
        rw [h, List.mem_append] at hpl
        rcases hpl with hpre | hps
        · rw [horg_eq]; simp only [List.mem_append] at hpre ⊢
          rcases hpre with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · have hpp := splitPendingByTyDag_pipeProjs_props t.R_reg R_all (hsubR t ht) v_gb τ_in
          rcases hpp.1 _ hps with ⟨_, _, heq, _, _⟩ | ⟨_, _, heq⟩ <;> cases heq
      exact hproj.projLoansEqUpToRegions B_org hB_org σ τ (hsymType_sub hst) τ' R hpl₀
    projLoansRefRegionMatch := fun B hB σ τ hst τ' R hpl => by
      obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
      have hpl₀ : AbsProj.projLoans σ τ' R ∈ B_org.projs := by
        rcases hpr with h | ⟨t, ht, _, h, horg_eq⟩; rwa [← h]
        rw [h, List.mem_append] at hpl
        rcases hpl with hpre | hps
        · rw [horg_eq]; simp only [List.mem_append] at hpre ⊢
          rcases hpre with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · have hpp := splitPendingByTyDag_pipeProjs_props t.R_reg R_all (hsubR t ht) v_gb τ_in
          rcases hpp.1 _ hps with ⟨_, _, heq, _, _⟩ | ⟨_, _, heq⟩ <;> cases heq
      exact hproj.projLoansRefRegionMatch B_org hB_org σ τ (hsymType_sub hst) τ' R hpl₀
    noRefInRef := fun σ τ hst => hproj.noRefInRef σ τ (hsymType_sub hst)
    projLoanRegionsNodup := fun σ => by
      have hps_filt : ∀ (t : SplitPendingTarget),
          ((splitPendingByTyDag t.R_reg v_gb τ_in).2.2.filter fun p => p.isProjLoans && (p.symId == σ)) = [] := fun t =>
        List.filter_eq_nil_iff.mpr fun p hp => by
          have hpp := splitPendingByTyDag_pipeProjs_props t.R_reg t.R_reg (fun _ h => h) v_gb τ_in
          rcases hpp.1 p hp with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl⟩ <;> simp [AbsProj.isProjLoans]
      have h1 : (Ω_out.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          (Ω₂.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        simp only [Ω_out, updateAbsListMulti, List.flatMap_map]
        refine congrArg List.flatten (List.map_congr_left fun C hC => ?_)
        cases hf : targets.find? (fun t => t.pipeId == C.absId) with
        | none => simp
        | some t =>
          have ht : t ∈ targets := List.mem_of_find?_eq_some hf
          have htid : t.pipeId = C.absId := beq_iff_eq.mp
            (List.find?_some (p := fun u : SplitPendingTarget => u.pipeId == C.absId) hf)
          obtain ⟨A_pipe, hfind, huniqP, hA_projs⟩ := hpipes t ht
          have hC_eq := eq_of_find?_of_countP_le_one hfind huniqP hC (beq_iff_eq.mpr htid.symm)
          subst hC_eq
          simp only
          rw [List.filter_append, List.filter_append, hps_filt t, List.append_nil,
            hA_projs, List.filter_append, List.filter_append]
          have hmid : ([AbsProj.pendingProjBorrows ℓ τ_in t.R_reg].filter
              fun p => p.isProjLoans && (p.symId == σ)) = [] := rfl
          rw [hmid, List.append_nil]
      have h2 : (Ω₂.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          (Ω.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        have := congrArg (fun l : List (AbsId × List AbsProj) => l.flatMap fun pr =>
          (pr.2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) hmap_id_projs
        simpa [List.flatMap_map] using this
      rw [h1, h2]
      exact hproj.projLoanRegionsNodup σ
  }

/-- Combined `NestedReorgBaseWF` preservation for `ReorgITreeM.splitPendingMutBorrowMulti`. -/
theorem splitPendingMutBorrowMulti_preserves_nestedReorgBaseWF
    {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {targets : List SplitPendingTarget} {R : Type}
    {k : ContITree Eff R} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω ρ)
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧
      Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
      (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hsplitOK : SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_gb τ_in = Bool.true)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs,
      ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
        | some t => t.pre_p ++ t.suf_p
        | none => B.projs),
        ¬ (p.isPendingProjBorrows = Bool.true ∧
          (p.containsLoan ℓ = Bool.true ∨
            ∃ t ∈ targets, ∃ ℓ' τ' R',
              AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb τ_in).2.2 ∧
              p.containsLoan ℓ' = Bool.true)))
    (htargetNoOverlap : ∀ t ∈ targets, SplitPendingTargetNoOverlap t.R_reg v_gb τ_in = Bool.true)
    (hnoPendNestedBor : ∀ ℓ_m ∈ nestedBorrowMutIds v_gb τ_in,
      ∀ B ∈ Ω₂.abs, ∀ p ∈ B.projs, ¬ (p.isPendingProjLoans = Bool.true ∧ p.containsLoan ℓ_m = Bool.true)) :
    NestedReorgBaseWF (updateAbsListMulti Ω₂ targets v_gb τ_in) ρ := by
  let R_all := targets.flatMap SplitPendingTarget.R_reg
  let Ω_out := updateAbsListMulti Ω₂ targets v_gb τ_in
  have hreorg : ReorgITreeM (E := Eff) (R := R) m Ω Ω_out
      k (applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k) :=
    .splitPendingMutBorrowMulti htargets_ne htargets_nd htargets_disj hloan hloanAbs hbor hnotInBor hnotInAbs
      hborTy hvalid hupd₁ hupd₂ hpipes huniqLoan hsplitOK hnoOtherPend htargetNoOverlap hnoPendNestedBor
  have hpipes' : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId :=
    fun t ht => let ⟨A, h1, h2, _⟩ := hpipes t ht; ⟨A, h1, h2⟩
  have hpipes_projs : ∀ t ∈ targets, ∃ A_pipe,
      Ω₂.findAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p :=
    fun t ht => let ⟨A, h1, h2, h3, _⟩ := hpipes t ht; ⟨A, h1, h2, h3⟩
  obtain ⟨_, hu', hclean'⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hloanNotInShr : h_loan.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hloan huniqLoan (by simp [Val.badInShared])
  have hwf' := splitPendingMutBorrowMulti_preserves_partialStateWF
    hwf.wf htargets_nd htargets_disj hloan hloanAbs hbor hnotInBor hnotInAbs hvalid
    hupd₁ hupd₂ hpipes' huniqLoan hloanNotInShr
  have hcnt := splitPendingByTyDag_single_counts_le R_all v_gb τ_in hvalid
  have hsplitTy := splitPendingSymBMatchesTy_of_argOKDag hsplitOK
  have hsw := splitPendingByTyDag_symWithTy_of_matches (R := R_all) hsplitTy
  have hsym' : StateSymWT Ω_out ρ := fun σ' τ' hc => by
    have hc₀ : stateContainsSymWithTy Ω σ' τ' :=
      splitPendingMulti_stateContainsPred (P := fun v => valContainsSymWithTy v σ' τ')
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) hbor hupd₁ hupd₂ hpipes' (hsw.2.2.1 σ' τ')
        (fun t _ w hw => by
          cases hc_w : valContainsSymWithTy w σ' τ' with
          | false => rfl
          | true =>
            have hpos : 1 ≤ w.countSym σ' := (Val.containsSym_iff_countSym_pos).mp
              (containsSym_of_valContainsSymWithTy hc_w)
            have := ((splitPendingByTyDag_single_counts_le t.R_reg v_gb τ_in hvalid).2.1 σ').2 w hw
            omega)
        hc
    exact hwf.symWT σ' τ' hc₀
  have han_out : ∀ B ∈ Ω_out.abs, ∀ w ∈ B.vals, absValNoNestedRef w = Bool.true := by
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [state_abs_map_absId_update_dag hupd₁]; exact hwf.wf.allUniqueAbs
    have han₁ := absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd₁ hwf.absNoNestedRef
      (fun hia => by rw [hnotInAbs] at hia; cases hia)
    have hfst_anr := splitPendingByTyDag_absValNoNestedRef R_all hsplitOK
    have han₂ := absNoNestedRef_of_update hall₁ hupd₂ han₁ fun _ =>
      ⟨hfst_anr, fun u hu hbu => by rw [hlook₁] at hu; cases hu; cases hbu⟩
    intro B hB w hw
    simp only [Ω_out, updateAbsListMulti, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    cases hf : targets.find? (fun t => t.pipeId == B₀.absId) with
    | none => simp only [hf] at hw; exact han₂ B₀ hB₀ w hw
    | some t =>
      simp only [hf, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact han₂ B₀ hB₀ w hw₀
      · exact splitPendingByTyDag_snd_absValNoNestedRef t.R_reg v_gb τ_in w hw₁
  exact {
    wf := hwf'
    uniqueLoanShr := hu'
    loanShrClean := hclean'
    envBorrowsHaveLoan := hebl'
    sharedLoansBorrowsHaveLoan := hshr'
    symWT := hsym'
    projWF := splitPendingMutBorrowMulti_preserves_stateProjWF hwf.wf.allUniqueAbs hwf.wf.uniqueSym
      hwf.projWF hloan hloanAbs hbor hnotInAbs hvalid hupd₁ hupd₂ hpipes_projs
      huniqLoan hwf'.uniqueLoanMut hwf'.uniqueBorrowMut hsplitTy
    waitsOnWF := hreorg.preserves_waitsOnWF hwf.waitsOnWF
    pendingProjWF := ReorgITreeM.splitPendingMutBorrowMulti_preserves_pendingProjWF
      hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipes huniqLoan hsplitOK hnoOtherPend hwf.pendingProjWF
    pendingProjSlotWF := hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF
    absNoNestedRef := han_out
    staticRegionsWF := hreorg.preserves_staticRegionsWFExt hwf.staticRegionsWF
  }

end SplitPendingMutBorrowMultiWF

end LeanDev.LLBCSharp.IrisWP

