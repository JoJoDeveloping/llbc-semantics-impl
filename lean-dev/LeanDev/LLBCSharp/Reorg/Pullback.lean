import LeanDev.LLBCSharp.Reorg.Base

namespace LeanDev.LLBCSharp

/-! ## Section 7: Reorganization Pullback and Base-Independent Helpers -/

/-! ### 1. `StateRel.toSymbolic_of_freshOutsideHole` -/

theorem StateRel.toSymbolic_of_freshOutsideHole {Ω_l Ω_r : State} {h : Hole}
    {w : Val} {σ : SymId} {τ : Ty}
    (hlook : Ω_l.lookup h = some w)
    (hplain : w.isPlainVal = Bool.true)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : w.sizeof = τ.sizeof)
    (hty : w.ty = τ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hfreshOut : ∀ w', w'.containsSym σ = Bool.false → ∀ Ω', Ω_l.update h w' = some Ω' → Ω'.FreshSym σ) :
    StateRel Ω_l Ω_r := by
  obtain ⟨σ_tmp, hgt, hfresh_tmp⟩ := Ω_l.exists_fresh_sym_gt σ
  have hne : σ ≠ σ_tmp := Nat.ne_of_lt hgt
  obtain ⟨Ω_tmp, hupd_tmp, hlook_tmp⟩ := State.update_lookup_self hlook (.sym σ_tmp τ)
  have hstep₁ : StateRel Ω_l Ω_tmp :=
    StateRel.toSymbolic hlook hplain hfresh_tmp hupd_tmp hsize hty huniq
  have hnosym_tmp : (Val.sym σ_tmp τ).containsSym σ = Bool.false := by
    simp [Val.containsSym, hne]
  have hfresh_σ : Ω_tmp.FreshSym σ := hfreshOut (.sym σ_tmp τ) hnosym_tmp Ω_tmp hupd_tmp
  have hupd_r : Ω_tmp.update h (.sym σ τ) = some Ω_r :=
    (State.update_idem hupd_tmp (.sym σ τ)).trans hupd
  have hstep₂ : StateRel Ω_tmp Ω_r :=
    StateRel.toSymbolic hlook_tmp rfl hfresh_σ hupd_r rfl rfl (huniq.of_update hupd_tmp)
  exact StateRel.trans hstep₁ hstep₂

/-! ### 2. Field 1 (`endAbstraction_toSymbolic_in_abs`) -/

theorem Val.hasNoLoansOrBorrows_of_isPlainVal' {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

theorem Val.hasNoLoansOrBorrows_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.hasNoLoansOrBorrows = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.hasNoLoansOrBorrows = Bool.true) :
    v.hasNoLoansOrBorrows = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook
    exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.hasNoLoansOrBorrows = Bool.true := by
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.hasNoLoansOrBorrows, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.hasNoLoansOrBorrows = Bool.true := by
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.hasNoLoansOrBorrows, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.borrowMut ℓ w).hasNoLoansOrBorrows = Bool.false := rfl
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).hasNoLoansOrBorrows = Bool.false := rfl
        have hp := Val.hasNoLoansOrBorrows_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

theorem Val.update_ty_eq {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hty : w.ty = u.ty) :
    v'.ty = v.ty := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd
    exact hty
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (by simp [Val.ty, hty])

theorem Val.not_update_eq_borrowShr {v : Val} {vh : ValHole}
    {σ : SymId} {τ τ' : Ty} {ℓ : Loan} :
    v.update vh (.sym σ τ) ≠ some (.borrowShr ℓ τ') := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update]
  · rw [Val.update_prepend]
    cases δ <;> cases v <;> simp
    all_goals (split <;> simp_all)

theorem Val.not_update_sym_eq_ignored {v : Val} {vh : ValHole}
    {σ : SymId} {τ τ' : Ty} :
    v.update vh (.sym σ τ) ≠ some (.ignored τ') := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update]
  · rw [Val.update_prepend]
    cases δ <;> cases v <;> simp
    all_goals (split <;> simp_all)

theorem Val.isPlainVal_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.isPlainVal = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.isPlainVal = Bool.true) :
    v.isPlainVal = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.isPlainVal = Bool.true := by
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.isPlainVal, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.isPlainVal = Bool.true := by
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.isPlainVal, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.borrowMut ℓ w).isPlainVal = Bool.false := rfl
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).isPlainVal = Bool.false := rfl
        have hp := Val.isPlainVal_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

theorem Val.borrowMut_of_update_eq_borrowMut {v v'_r : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} {ℓ : Loan} {u : Val}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.sym σ τ) = some (.borrowMut ℓ v'_r)) :
    ∃ v'_l vh', v = .borrowMut ℓ v'_l ∧ vh = Hole.ValHole.prepend .borrowMut vh' ∧
      v'_l.lookup vh' = some u ∧ v'_l.update vh' (.sym σ τ) = some v'_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update] at hupd
  · rw [Val.update_prepend] at hupd
    cases δ <;> cases v <;> simp at hupd
    rename_i ℓ₀ v'_l
    rcases hupd with ⟨hw', rfl⟩
    have hlook' : v'_l.lookup vh' = some u := by
      rwa [Val.lookup_prepend] at hlook
    exact ⟨v'_l, vh', rfl, rfl, hlook', hw'⟩

theorem ReleaseAbsVals.of_set_update_sym {Ω₀ Ω' : State} {vals : List Val} {idx : Nat}
    {w_l w_r v : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hget : vals[idx]? = some w_l)
    (hlook : w_l.lookup vh = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hupd : w_l.update vh (.sym σ τ) = some w_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (hrel : ReleaseAbsVals Ω₀ (vals.set idx w_r) Ω') :
    ReleaseAbsVals Ω₀ vals Ω' := by
  induction vals generalizing Ω₀ idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hrel
      cases hrel with
      | plain hhd hrest =>
        exact .plain hhd (ih hget hrest)
      | sharedBorrow hfresh hrest =>
        exact .sharedBorrow hfresh (ih hget hrest)
      | mutBorrow hfreshAnon hfreshSym hrest hsize' hty' hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih hget hrest) hsize' hty' hv'
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero] at hrel
      cases hrel with
      | plain hw_r_plain hrest =>
        have hw_l_plain : hd.hasNoLoansOrBorrows = Bool.true :=
          Val.hasNoLoansOrBorrows_of_lookup_update hlook
            (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) hupd hw_r_plain
        exact .plain hw_l_plain hrest
      | sharedBorrow _ _ =>
        exact False.elim (Val.not_update_eq_borrowShr hupd)
      | @mutBorrow _ _ ℓ v'_r _ u_rel σ_rel τ_rel hfreshAnon hfreshSym hrest hsize' hty' hv'_r =>
        obtain ⟨v'_l, vh', rfl, _, hlook', hupd'⟩ :=
          Val.borrowMut_of_update_eq_borrowMut hlook hupd
        have hsize_l : v'_l.sizeof = τ_rel.sizeof := by
          have heq := Val.update_sizeof_eq hlook' hupd' (by simpa [Val.sizeof] using hsize.symm)
          omega
        have hty_l : v'_l.ty = τ_rel := by
          have heq := Val.update_ty_eq hlook' hupd' (by simpa [Val.ty] using hty.symm)
          exact heq.symm.trans hty'
        have hv'_r_plain : v'_r.isPlainVal = Bool.true := by
          cases v'_r with
          | ignored τ' => exact False.elim (Val.not_update_sym_eq_ignored hupd')
          | _ => exact hv'_r
        have hv'_l_plain : v'_l.isPlainVal = Bool.true :=
          Val.isPlainVal_of_lookup_update hlook' hplain hupd' hv'_r_plain
        have hv'_l : v'_l.isPlainOrIgnored = Bool.true := by
          cases v'_l <;> simp_all [Val.isPlainOrIgnored, Val.isPlainVal]
        exact .mutBorrow hfreshAnon hfreshSym hrest hsize_l hty_l hv'_l

theorem findAbs?_updateAbsVals_eq {Ω : State} {absId : AbsId} {A_l : RegionAbs}
    (hfind : Ω.findAbs? absId = some A_l) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').findAbs? absId = some { A_l with vals := vals' } := by
  rcases Ω with ⟨env, abs⟩
  simp only [State.findAbs?, State.updateAbsVals] at hfind ⊢
  induction abs with
  | nil => simp at hfind
  | cons B Bs ih =>
    simp only [List.find?_cons] at hfind
    simp only [List.map_cons, List.find?_cons]
    cases hbeq : B.absId == absId
    · rw [hbeq] at hfind
      simp only [Bool.false_eq_true, ↓reduceIte, hbeq]
      exact ih hfind
    · rw [hbeq] at hfind
      simp only [Option.some.injEq] at hfind
      subst hfind
      simp [hbeq]

theorem Reorg.endAbstraction_toSymbolic_in_abs_holds
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {A : RegionAbs}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (_hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (_huniq_sym : h.UniqueAbsIn Ω_l)
    (hroot : h.root.absId? = some A.absId)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniqA_l : Ω_l.UniqueAbsAt A.absId := State.uniqueAbsAt_of_update_inv hupd huniqA
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i =>
    rw [hr] at hroot
    simp [HoleRoot.absId?] at hroot
  | abs absId₀ idx =>
    rw [hr] at hroot h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at hroot
    rw [hroot] at h_eq
    simp only [Hole.ofRoot] at h_eq
    rw [h_eq] at hlook hupd
    cases hlook₀ : Ω_l.lookup (.abs A.absId idx) with
    | none =>
      rw [State.lookup_append_none hlook₀] at hlook
      contradiction
    | some w_l =>
      rw [State.lookup_append hlook₀] at hlook
      obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
      simp only [State.lookup] at hlook₀
      simp only [State.update] at hupd₀
      cases hA_l : Ω_l.findAbs? A.absId with
      | none => simp [hA_l] at hlook₀
      | some A_l =>
        simp only [hA_l] at hlook₀ hupd₀
        have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
        subst hupd₀
        have hA_eq : A = { A_l with vals := A_l.vals.set idx w_r } := by
          have hfind' := findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)
          rw [hfind'] at hA
          exact (Option.some.inj hA).symm
        have hId_l : A_l.absId = A.absId := by
          simp only [State.findAbs?] at hA_l
          exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA_l)
        have hrel_vals' : ReleaseAbsVals (Ω_l.removeAbs A.absId) (A_l.vals.set idx w_r) Ω'_r := by
          rw [State.removeAbs_updateAbsVals_self, hA_eq] at hrel_vals
          simpa [hId_l] using hrel_vals
        have hrel_l : ReleaseAbsVals (Ω_l.removeAbs A_l.absId) A_l.vals Ω'_r := by
          rw [hId_l]
          exact ReleaseAbsVals.of_set_update_sym hlook₀ hlook hplain hw_upd hsize hty hrel_vals'
        exact ⟨Ω'_r, .endAbstraction (Or.inl rfl) (hId_l ▸ hA_l) hrel_l (hId_l ▸ huniqA_l), .refl Ω'_r⟩


theorem ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω')
    (hall : ∀ x ∈ vs, x.hasNoLoansOrBorrows = Bool.true) :
    Ω' = Ω := by
  induction hrel with
  | nil _ => rfl
  | plain _ _ ih =>
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  | sharedBorrow =>
    have hfalse := hall _ List.mem_cons_self
    simp [Val.hasNoLoansOrBorrows] at hfalse
  | mutBorrow =>
    have hfalse := hall _ List.mem_cons_self
    simp [Val.hasNoLoansOrBorrows] at hfalse

theorem ToAbs.noLoans_and_vals_plain_of_noBorBot {w : Val} {As_inner : List RegionAbs}
    (hto : ToAbs w As_inner)
    (hnoBorBot : w.hasNoBorrowsOrBot = Bool.true)
    (hnoShr : ∀ ℓ y, .loanShr ℓ y ∉ As_inner.flatMap RegionAbs.vals)
    (hnoMut : ∀ ℓ τ', .loanMut ℓ τ' ∉ As_inner.flatMap RegionAbs.vals) :
    w.hasNoLoansOrBorrows = Bool.true ∧
      (∀ x ∈ As_inner.flatMap RegionAbs.vals, x.hasNoLoansOrBorrows = Bool.true) := by
  induction hto with
  | empty hplain =>
    exact ⟨hplain, by simp⟩
  | plain _ _ hplain =>
    have hp := Val.hasNoLoansOrBorrows_of_isPlainVal' hplain
    exact ⟨hp, by simp [hp]⟩
  | sumLeft _ ih =>
    exact ih hnoBorBot hnoShr hnoMut
  | sumRight _ ih =>
    exact ih hnoBorBot hnoShr hnoMut
  | pair _ _ _ ih_l ih_r =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnoBorBot
    simp only [List.flatMap_append, List.mem_append, not_or] at hnoShr hnoMut
    obtain ⟨hl₁, hl₂⟩ := ih_l hnoBorBot.1 (fun ℓ y => (hnoShr ℓ y).1) (fun ℓ τ' => (hnoMut ℓ τ').1)
    obtain ⟨hr₁, hr₂⟩ := ih_r hnoBorBot.2 (fun ℓ y => (hnoShr ℓ y).2) (fun ℓ τ' => (hnoMut ℓ τ').2)
    refine ⟨by simp [Val.hasNoLoansOrBorrows, hl₁, hr₁], ?_⟩
    intro x hx
    rw [List.flatMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hl₂ x hx
    · exact hr₂ x hx
  | sharedBorrow =>
    simp [Val.hasNoBorrowsOrBot] at hnoBorBot
  | sharedLoan _ _ ℓ y =>
    exact False.elim (hnoShr ℓ y (by simp))
  | mutLoan _ _ ℓ τ' =>
    exact False.elim (hnoMut ℓ τ' (by simp))
  | mutBorrow =>
    simp [Val.hasNoBorrowsOrBot] at hnoBorBot

inductive ExtractedToAbs (A : RegionAbs) (v : Val) (As' : List RegionAbs) : Prop where
  | plainCase
      (hvals : ∀ x ∈ A.vals, x.hasNoLoansOrBorrows = Bool.true)
      (hto' : ToAbs v As')
  | sharedBorrowCase (vh : ValHole) (ℓ : Loan) (τ : Ty)
      (hvals : A.vals = [.borrowShr ℓ τ])
      (hlook : v.lookup vh = some (.borrowShr ℓ τ))
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hupd_to : ∀ v', v.update vh (.bot (.ref 0 τ)) = some v' → ToAbs v' As')
  | mutBorrowCase (vh : ValHole) (ℓ : Loan) (w : Val) (τ : Ty) (vs_rest : List Val)
      (hvals : A.vals = .borrowMut ℓ (.ignored τ) :: vs_rest)
      (hrest_plain : ∀ x ∈ vs_rest, x.hasNoLoansOrBorrows = Bool.true)
      (hlook : v.lookup vh = some (.borrowMut ℓ w))
      (hw_plain : w.isPlainVal = Bool.true)
      (hw_size : w.sizeof = τ.sizeof)
      (hw_ty : w.ty = τ)
      (hnoBor : ∀ h₀ : Hole, h₀.insideBorrowedValue = Bool.false →
        (h₀.append vh).insideBorrowedValue = Bool.false)
      (hupd_to : ∀ v', v.update vh (.bot (.refMut 0 τ)) = some v' → ToAbs v' As')

theorem Val.isPlainVal_of_hasNoBorrowsOrBot_of_hasNoLoansOrBorrows {w : Val}
    (h1 : w.hasNoBorrowsOrBot = Bool.true) (h2 : w.hasNoLoansOrBorrows = Bool.true) :
    w.isPlainVal = Bool.true := by
  induction w with
  | lit _ | sym _ _ => rfl
  | bot _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.hasNoBorrowsOrBot] at h1
  | loanMut _ _ | loanShr _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h2
  | left _ _ ih =>
    simp only [Val.hasNoBorrowsOrBot, Val.hasNoLoansOrBorrows, Val.isPlainVal] at h1 h2 ⊢
    exact ih h1 h2
  | right _ _ ih =>
    simp only [Val.hasNoBorrowsOrBot, Val.hasNoLoansOrBorrows, Val.isPlainVal] at h1 h2 ⊢
    exact ih h1 h2
  | pair _ _ ih1 ih2 =>
    simp only [Val.hasNoBorrowsOrBot, Val.hasNoLoansOrBorrows, Val.isPlainVal, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩

theorem ToAbs.extract_mem {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hto : ToAbs v As)
    (hmem : A ∈ As)
    (hnoShr : ∀ ℓ y, .loanShr ℓ y ∉ A.vals)
    (hnoMut : ∀ ℓ τ', .loanMut ℓ τ' ∉ A.vals) :
    ExtractedToAbs A v (As.filter (fun B => B.absId != A.absId)) := by
  induction hto with
  | empty => cases hmem
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    exact .plainCase
      (by intro x hx; simp only [List.mem_singleton] at hx; subst hx
          exact Val.hasNoLoansOrBorrows_of_isPlainVal' hplain)
      (.empty (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain))
  | sharedBorrow absId regions ℓ τ =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    refine .sharedBorrowCase .here ℓ τ rfl rfl (fun _ h => h) ?_
    intro v' hv'
    simp only [Val.update, Option.some.injEq] at hv'
    subst hv'
    exact .empty rfl
  | sharedLoan _ _ ℓ y =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact False.elim (hnoShr ℓ y (by simp))
  | mutLoan _ _ ℓ τ' =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact False.elim (hnoMut ℓ τ' (by simp))
  | @mutBorrow ℓ w As_inner absId regions τ hnoBorBot hinner _ hsize hty =>
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil]
    obtain ⟨hw_noLB, hrest_plain⟩ :=
      ToAbs.noLoans_and_vals_plain_of_noBorBot hinner hnoBorBot
        (fun ℓ' y h => hnoShr ℓ' y (List.mem_cons_of_mem _ h))
        (fun ℓ' τ' h => hnoMut ℓ' τ' (List.mem_cons_of_mem _ h))
    refine .mutBorrowCase .here ℓ w τ (As_inner.flatMap RegionAbs.vals)
      rfl hrest_plain rfl (Val.isPlainVal_of_hasNoBorrowsOrBot_of_hasNoLoansOrBorrows hnoBorBot hw_noLB) hsize hty (fun _ h => h) ?_
    intro v' hv'
    simp only [Val.update, Option.some.injEq] at hv'
    subst hv'
    exact .empty rfl
  | @sumLeft v₀ τ₁ As₀ _ ih =>
    rcases ih hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
      ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
    · exact .plainCase hvals (.sumLeft hto')
    · refine .sharedBorrowCase (Hole.ValHole.prepend .left vh) ℓ τ hvals
        (by rw [Val.lookup_prepend]; exact hlook)
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.ref 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumLeft (hupd_to v₀' hupd₀)
    · refine .mutBorrowCase (Hole.ValHole.prepend .left vh) ℓ w τ vs_rest hvals hrest_plain
        (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumLeft (hupd_to v₀' hupd₀)
  | @sumRight v₀ τ₀ As₀ _ ih =>
    rcases ih hmem with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
      ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
    · exact .plainCase hvals (.sumRight hto')
    · refine .sharedBorrowCase (Hole.ValHole.prepend .right vh) ℓ τ hvals
        (by rw [Val.lookup_prepend]; exact hlook)
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.ref 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumRight (hupd_to v₀' hupd₀)
    · refine .mutBorrowCase (Hole.ValHole.prepend .right vh) ℓ w τ vs_rest hvals hrest_plain
        (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
        (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
        ?_
      intro v' hv'
      rw [Val.update_prepend] at hv'
      cases hupd₀ : v₀.update vh (.bot (.refMut 0 τ)) with
      | none => simp [hupd₀] at hv'
      | some v₀' =>
        simp [hupd₀] at hv'
        subst hv'
        exact .sumRight (hupd_to v₀' hupd₀)
  | @pair v_l v_r As_l As_r hl hr hdisj ih_l ih_r =>
    rw [List.filter_append]
    rcases List.mem_append.mp hmem with hmem_l | hmem_r
    · have hfilt_r : As_r.filter (fun B => B.absId != A.absId) = As_r := by
        apply List.filter_eq_self.mpr
        intro B hB
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        exact hdisj A.absId (List.mem_map_of_mem hmem_l) (hEq ▸ List.mem_map_of_mem hB)
      rw [hfilt_r]
      have hdisj' : ∀ id ∈ (As_l.filter (fun B => B.absId != A.absId)).map RegionAbs.absId,
          id ∉ As_r.map RegionAbs.absId := by
        intro id hid
        rw [List.mem_map] at hid
        obtain ⟨B, hB, rfl⟩ := hid
        exact hdisj B.absId (List.mem_map_of_mem (List.mem_filter.mp hB).1)
      rcases ih_l hmem_l with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
      · exact .plainCase hvals (.pair hto' hr hdisj')
      · refine .sharedBorrowCase (Hole.ValHole.prepend .fst vh) ℓ τ hvals
          (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_l.update vh (.bot (.ref 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_l' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair (hupd_to v_l' hupd₀) hr hdisj'
      · refine .mutBorrowCase (Hole.ValHole.prepend .fst vh) ℓ w τ vs_rest hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_l.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_l' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair (hupd_to v_l' hupd₀) hr hdisj'
    · have hfilt_l : As_l.filter (fun B => B.absId != A.absId) = As_l := by
        apply List.filter_eq_self.mpr
        intro B hB
        simp only [bne_iff_ne, ne_eq]
        intro hEq
        exact hdisj B.absId (List.mem_map_of_mem hB) (hEq ▸ List.mem_map_of_mem hmem_r)
      rw [hfilt_l]
      have hdisj' : ∀ id ∈ As_l.map RegionAbs.absId,
          id ∉ (As_r.filter (fun B => B.absId != A.absId)).map RegionAbs.absId := by
        intro id hid hmem_map
        rw [List.mem_map] at hid hmem_map
        obtain ⟨B, hB, rfl⟩ := hmem_map
        exact hdisj B.absId (by obtain ⟨C, hC, hEq⟩ := hid; exact hEq ▸ List.mem_map_of_mem hC) (List.mem_map_of_mem (List.mem_filter.mp hB).1)
      rcases ih_r hmem_r with ⟨hvals, hto'⟩ | ⟨vh, ℓ, τ, hvals, hlook, hnoBor, hupd_to⟩ |
        ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook, hw_plain, hw_size, hw_ty, hnoBor, hupd_to⟩
      · exact .plainCase hvals (.pair hl hto' hdisj')
      · refine .sharedBorrowCase (Hole.ValHole.prepend .snd vh) ℓ τ hvals
          (by rw [Val.lookup_prepend]; exact hlook)
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_r.update vh (.bot (.ref 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_r' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair hl (hupd_to v_r' hupd₀) hdisj'
      · refine .mutBorrowCase (Hole.ValHole.prepend .snd vh) ℓ w τ vs_rest hvals hrest_plain
          (by rw [Val.lookup_prepend]; exact hlook) hw_plain hw_size hw_ty
          (fun h₀ hh₀ => by rw [Hole.append_prepend]; exact hnoBor _ (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed, hh₀]))
          ?_
        intro v' hv'
        rw [Val.update_prepend] at hv'
        cases hupd₀ : v_r.update vh (.bot (.refMut 0 τ)) with
        | none => simp [hupd₀] at hv'
        | some v_r' =>
          simp [hupd₀] at hv'
          subst hv'
          exact .pair hl (hupd_to v_r' hupd₀) hdisj'

theorem insideSharedValue_eq_false_of_insideBorrowedValue_eq_false {h : Hole}
    (hnoBor : h.insideBorrowedValue = Bool.false) :
    h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hnoBor
    simp only [Hole.insideSharedValue, ih hnoBor.2, Bool.or_false]
    cases δ <;> simp [ValStep.isBorrowed, ValStep.isShared] at hnoBor ⊢

theorem pushAbsList_nil_eq (Ω : State) : Ω.pushAbsList [] = Ω := by
  apply State.ext
  · intro _; rfl
  · simp [State.pushAbsList]

theorem StateRel.move_unnamed_to_unnamed {Ω : State} {u_src u_dst : Unnamed} {w : Val}
    (hlook : Ω (.unnamed u_src) = some w)
    (hnoOuter : w.hasOuterLoan = Bool.false)
    (hne : u_src ≠ u_dst)
    (hfresh : Ω (.unnamed u_dst) = none) :
    StateRel Ω ((Ω.erase (.unnamed u_src)).set (.unnamed u_dst) w) := by
  have hne_id : Ident.unnamed u_src ≠ Ident.unnamed u_dst := fun h => hne (Ident.unnamed.inj h)
  cases hb : w.isBot
  · have hlook_h : Ω.lookup (.id (.unnamed u_src)) = some w := hlook
    have hupd_h : Ω.update (.id (.unnamed u_src)) (.bot w.ty) =
        some (Ω.set (.unnamed u_src) (.bot w.ty)) := rfl
    have hfresh' : (Ω.set (.unnamed u_src) (.bot w.ty)) (.unnamed u_dst) = none := by
      rw [State.set_ne _ _ hne_id.symm, hfresh]
    have hstep₁ : StateRel Ω
        ((Ω.set (.unnamed u_src) (.bot w.ty)).set (.unnamed u_dst) w) :=
      StateRel.moveValue hlook_h hnoOuter rfl rfl hupd_h hfresh' w.sizeof_ty.symm hb
        (eqUpToRegions_stateValTy_iff.mpr (.refl _))
    have hlook_bot :
        ((Ω.set (.unnamed u_src) (.bot w.ty)).set (.unnamed u_dst) w) (.unnamed u_src) =
          some (.bot w.ty) := by
      rw [State.set_ne _ _ hne_id, State.set_self]
    have hstep₂ := StateRel.toAbs hlook_bot (ToAbs.empty (v := .bot w.ty) rfl) (by simp) (by simp)
    rw [pushAbsList_nil_eq] at hstep₂
    have heq :
        ((Ω.set (.unnamed u_src) (.bot w.ty)).set (.unnamed u_dst) w).erase (.unnamed u_src) =
          (Ω.erase (.unnamed u_src)).set (.unnamed u_dst) w := by
      rw [State.erase_set_ne _ _ hne_id.symm, State.erase_set_self]
    rw [heq] at hstep₂
    exact StateRel.trans hstep₁ hstep₂
  · cases w <;> simp [Val.isBot] at hb
    rename_i τ₀
    have hstep₁ := StateRel.toAbs hlook (ToAbs.empty (v := .bot τ₀) rfl) (by simp) (by simp)
    rw [pushAbsList_nil_eq] at hstep₁
    have hfresh' : (Ω.erase (.unnamed u_src)) (.unnamed u_dst) = none := by
      rw [State.erase_ne _ hne_id.symm, hfresh]
    exact StateRel.trans hstep₁ (StateRel.anonValue hfresh' rfl)

theorem State.removeAbs_pushAbsList_eq {Ω : State} {As : List RegionAbs} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) :
    (Ω.pushAbsList As).removeAbs absId =
      Ω.pushAbsList (As.filter (fun B => B.absId != absId)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.removeAbs, State.pushAbsList, List.filter_append]
    have hrem : Ω.abs.filter (fun B => B.absId != absId) = Ω.abs := by
      apply List.filter_eq_self.mpr
      intro B hB
      simp only [bne_iff_ne, ne_eq]
      intro hEq
      exact hfresh ⟨B, hB, hEq⟩
    rw [hrem]

theorem Reorg.endAbstraction_toAbs_mem_holds
    {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (_hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hex : ∃ B ∈ As, B.absId = A.absId :=
    Classical.byContradiction fun hall =>
      hnot_ne (fun B hB hEq => hall ⟨B, hB, hEq⟩)
  obtain ⟨B₀, hB₀_mem, hB₀_id⟩ := hex
  have hfreshA : Ω_l.FreshAbsId A.absId := hB₀_id ▸ hfresh B₀ hB₀_mem
  have hmemA : A ∈ As := by
    simp only [State.findAbs?, State.pushAbsList, State.erase_abs, List.find?_append] at hA
    have hnone : Ω_l.abs.find? (fun B => B.absId == A.absId) = Option.none := by
      rw [List.find?_eq_none]
      intro C hC hEq
      exact hfreshA ⟨C, hC, eq_of_beq hEq⟩
    rw [hnone, Option.none_or] at hA
    exact List.mem_of_find?_eq_some hA
  let As' := As.filter (fun B => B.absId != A.absId)
  let Ω_base := (Ω_l.erase (.unnamed u)).pushAbsList As'
  have hrem_eq : ((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId = Ω_base :=
    State.removeAbs_pushAbsList_eq hfreshA
  rw [hrem_eq] at hrel_vals
  have hfresh' : ∀ B ∈ As', Ω_l.FreshAbsId B.absId :=
    fun B hB => hfresh B (List.mem_filter.mp hB).1
  have hnoShrA : ∀ ℓ y, .loanShr ℓ y ∉ A.vals :=
    fun ℓ y h => ReleaseAbsVals.not_loanShr_mem hrel_vals h
  have hnoMutA : ∀ ℓ τ', .loanMut ℓ τ' ∉ A.vals :=
    fun ℓ τ' h => ReleaseAbsVals.not_loanMut_mem hrel_vals h
  rcases htoAbs.extract_mem hmemA hnoShrA hnoMutA with
    ⟨hvals, hto'⟩ |
    ⟨vh, ℓ, τ, hvals, hlook_vh, hnoBor_vh, hupd_to⟩ |
    ⟨vh, ℓ, w, τ, vs_rest, hvals, hrest_plain, hlook_vh, hw_plain, hw_size, hw_ty, hnoBor_vh, hupd_to⟩
  · -- Case 1: `A` held only plain values (`ToAbs.plain`).
    have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrel_vals hvals
    subst hEq
    exact ⟨Ω_l, .none Ω_l, StateRel.toAbs hlook hto' hto'.nodup_absId hfresh'⟩
  · -- Case 2: `A` came from `ToAbs.sharedBorrow` (`A.vals = [.borrowShr ℓ τ]`).
    rw [hvals] at hrel_vals
    cases hrel_vals with
    | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
    | @sharedBorrow _ _ _ _ _ u' hfresh_u' hrest =>
      cases hrest with
      | nil _ =>
        obtain ⟨u_tmp, hgt_tmp, hfresh_tmp_l⟩ := Ω_l.exists_fresh_unnamed_gt (max u u')
        have hne_u_tmp : u ≠ u_tmp := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt_tmp)
        have hne_tmp_u' : u_tmp ≠ u' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt_tmp)
        obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh hlook_vh (.bot (.ref 0 τ))
        have hlook_root : Ω_l.lookup (.id (.unnamed u)) = some v := hlook
        have hlook_h : Ω_l.lookup ((Hole.id (.unnamed u)).append vh) = some (.borrowShr ℓ τ) := by
          rw [State.lookup_append hlook_root]; exact hlook_vh
        have hupd_h : Ω_l.update ((Hole.id (.unnamed u)).append vh) (.bot (.ref 0 τ)) =
            some (Ω_l.set (.unnamed u) v') :=
          State.update_append hlook_root vh hv'_upd
        have hnotInBor : ((Hole.id (.unnamed u)).append vh).insideBorrowedValue = Bool.false :=
          hnoBor_vh _ rfl
        have hnotInAbs : ((Hole.id (.unnamed u)).append vh).insideAbs = Bool.false := by
          rw [Hole.insideAbs_append]; rfl
        have hfresh_tmp₁ : (Ω_l.set (.unnamed u) v') (.unnamed u_tmp) = Option.none := by
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
        have hstep₁ : StateRel Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ τ)) :=
          StateRel.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl rfl
            (eqUpToRegions_stateValTy_iff.mpr (.refl _))
        let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowShr ℓ τ)
        have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
          simp only [Ω_mid]
          rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
        have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
        have hstep₂ : StateRel Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
          StateRel.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
        have herase_mid : (Ω_mid.erase (.unnamed u)).pushAbsList As' =
            Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ τ) := by
          simp only [Ω_mid, Ω_base]
          rw [State.erase_set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm),
              State.erase_set_self]
          apply State.ext
          · intro _; rfl
          · simp [State.pushAbsList]
        rw [herase_mid] at hstep₂
        have hlook_base_tmp : (Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ τ)) (.unnamed u_tmp) =
            some (.borrowShr ℓ τ) := State.set_self _ _ _
        have hfresh_base_u' : (Ω_base.set (.unnamed u_tmp) (.borrowShr ℓ τ)) (.unnamed u') = Option.none := by
          rw [State.set_ne _ _ (fun h => hne_tmp_u' (Ident.unnamed.inj h).symm), hfresh_u']
        have hstep₃ := StateRel.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
        have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
          simp only [Ω_base, State.pushAbsList_apply]
          rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
        rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
        exact ⟨Ω_l, .none Ω_l, StateRel.trans hstep₁ (StateRel.trans hstep₂ hstep₃)⟩
  · -- Case 3: `A` came from `ToAbs.mutBorrow` (`A.vals = .borrowMut ℓ (.ignored τ) :: vs_rest`).
    rw [hvals] at hrel_vals
    cases hrel_vals with
    | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
    | @mutBorrow _ _ _ _ _ u' σ τ' hfresh_u' hfresh_σ hrest _ hty_ign _ =>
      simp only [Val.ty] at hty_ign
      subst hty_ign
      have hEq := ReleaseAbsVals.eq_of_all_hasNoLoansOrBorrows hrest hrest_plain
      subst hEq
      obtain ⟨u_tmp, hgt_tmp, hfresh_tmp_l⟩ := Ω_l.exists_fresh_unnamed_gt (max u u')
      have hne_u_tmp : u ≠ u_tmp := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt_tmp)
      have hne_tmp_u' : u_tmp ≠ u' := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt_tmp)
      obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh hlook_vh (.bot (.refMut 0 τ))
      have hlook_root : Ω_l.lookup (.id (.unnamed u)) = some v := hlook
      have hlook_h : Ω_l.lookup ((Hole.id (.unnamed u)).append vh) = some (.borrowMut ℓ w) := by
        rw [State.lookup_append hlook_root]; exact hlook_vh
      have hupd_h : Ω_l.update ((Hole.id (.unnamed u)).append vh) (.bot (.refMut 0 τ)) =
          some (Ω_l.set (.unnamed u) v') :=
        State.update_append hlook_root vh hv'_upd
      have hnotInBor : ((Hole.id (.unnamed u)).append vh).insideBorrowedValue = Bool.false :=
        hnoBor_vh _ rfl
      have hnotInAbs : ((Hole.id (.unnamed u)).append vh).insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; rfl
      have hfresh_tmp₁ : (Ω_l.set (.unnamed u) v') (.unnamed u_tmp) = Option.none := by
        rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
      have hstep₁ : StateRel Ω_l ((Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)) :=
        StateRel.moveValue hlook_h rfl hnotInBor hnotInAbs hupd_h hfresh_tmp₁ rfl rfl
          (eqUpToRegions_stateValTy_iff.mpr (.refMut 0 0 (hw_ty ▸ .refl _)))
      let Ω_mid := (Ω_l.set (.unnamed u) v').set (.unnamed u_tmp) (.borrowMut ℓ w)
      have hlook_mid_u : Ω_mid (.unnamed u) = some v' := by
        simp only [Ω_mid]
        rw [State.set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h)), State.set_self]
      have hto'_v' : ToAbs v' As' := hupd_to v' hv'_upd
      have hstep₂ : StateRel Ω_mid ((Ω_mid.erase (.unnamed u)).pushAbsList As') :=
        StateRel.toAbs hlook_mid_u hto'_v' hto'_v'.nodup_absId (fun B hB => hfresh' B hB)
      have herase_mid : (Ω_mid.erase (.unnamed u)).pushAbsList As' =
          Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w) := by
        simp only [Ω_mid, Ω_base]
        rw [State.erase_set_ne _ _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm),
            State.erase_set_self]
        apply State.ext
        · intro _; rfl
        · simp [State.pushAbsList]
      rw [herase_mid] at hstep₂
      have hlook_sym : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w)).lookup
          (.step (.id (.unnamed u_tmp)) .borrowMut) = some w := by
        simp [State.lookup]
      have hupd_sym : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w)).update
          (.step (.id (.unnamed u_tmp)) .borrowMut) (.sym σ τ) =
          some (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) := by
        simp [State.update, State.lookup, State.set_set_self]
      have hstep_sym : StateRel (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ w))
          (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) := by
        refine StateRel.toSymbolic_of_freshOutsideHole hlook_sym hw_plain hupd_sym hw_size hw_ty trivial ?_
        intro w' hw' Ω' hupd'
        simp only [State.update, State.lookup, State.set_self, State.set_set_self,
          Option.some.injEq] at hupd'
        subst hupd'
        rintro (⟨id', z, hget, hcon⟩ | hA_con)
        · by_cases hid : id' = .unnamed u_tmp
          · subst hid
            rw [State.set_self] at hget
            injection hget with hz
            subst hz
            simp [Val.containsSym, hw'] at hcon
          · rw [State.set_ne _ _ hid] at hget
            exact hfresh_σ (Or.inl ⟨id', z, hget, hcon⟩)
        · exact hfresh_σ (Or.inr hA_con)
      have hlook_base_tmp : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) (.unnamed u_tmp) =
          some (.borrowMut ℓ (.sym σ τ)) := State.set_self _ _ _
      have hfresh_base_u' : (Ω_base.set (.unnamed u_tmp) (.borrowMut ℓ (.sym σ τ))) (.unnamed u') = Option.none := by
        rw [State.set_ne _ _ (fun h => hne_tmp_u' (Ident.unnamed.inj h).symm), hfresh_u']
      have hstep₃ := StateRel.move_unnamed_to_unnamed hlook_base_tmp rfl hne_tmp_u' hfresh_base_u'
      have hfresh_base_tmp : Ω_base (.unnamed u_tmp) = Option.none := by
        simp only [Ω_base, State.pushAbsList_apply]
        rw [State.erase_ne _ (fun h => hne_u_tmp (Ident.unnamed.inj h).symm), hfresh_tmp_l]
      rw [State.erase_set_of_none hfresh_base_tmp] at hstep₃
      exact ⟨Ω_l, .none Ω_l,
        StateRel.trans hstep₁ (StateRel.trans hstep₂ (StateRel.trans hstep_sym hstep₃))⟩

theorem Reorg.endAbstraction_toAbs_mem_of_noIgnored
    (_hnoIgn : ∀ w : Val, w.hasNoBorrowsOrBot = Bool.true → w.hasNoLoansOrBorrows = Bool.true →
      w.isPlainVal = Bool.true)
    {Ω_l Ω'_r : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {A : RegionAbs}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbs v As)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ B ∈ As, Ω_l.FreshAbsId B.absId)
    (hnot_ne : ¬ ∀ B ∈ As, B.absId ≠ A.absId)
    (hA : ((Ω_l.erase (.unnamed u)).pushAbsList As).findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (((Ω_l.erase (.unnamed u)).pushAbsList As).removeAbs A.absId) A.vals Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r :=
  Reorg.endAbstraction_toAbs_mem_holds hlook htoAbs hnodup hfresh hnot_ne hA hrel_vals



/-! ### 1. Uniqueness of `absId`s & Inverse Freshness Across `State.update` -/

theorem RegionAbs.eq_of_countP_le_one {abs : List RegionAbs} {absId : AbsId}
    (hcnt : abs.countP (fun B => B.absId == absId) ≤ 1)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs)
    (hA_id : A.absId = absId) (hB_id : B.absId = absId) :
    B = A := by
  induction abs with
  | nil => nomatch hA
  | cons hd tl ih =>
    simp only [List.countP_cons] at hcnt
    rcases List.mem_cons.mp hA with rfl | hA_tl <;>
    rcases List.mem_cons.mp hB with rfl | hB_tl
    · rfl
    · have hhd : (A.absId == absId) = Bool.true := beq_iff_eq.mpr hA_id
      simp only [hhd, ↓reduceIte] at hcnt
      have hpos : 0 < tl.countP (fun C => C.absId == absId) :=
        List.countP_pos_iff.mpr ⟨B, hB_tl, beq_iff_eq.mpr hB_id⟩
      omega
    · have hhd : (B.absId == absId) = Bool.true := beq_iff_eq.mpr hB_id
      simp only [hhd, ↓reduceIte] at hcnt
      have hpos : 0 < tl.countP (fun C => C.absId == absId) :=
        List.countP_pos_iff.mpr ⟨A, hA_tl, beq_iff_eq.mpr hA_id⟩
      omega
    · exact ih (Nat.le_trans (Nat.le_add_right _ _) hcnt) hA_tl hB_tl

theorem State.FreshSym.of_lookup_false_update {Ω Ω' : State} {h : Hole} {u w : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsSym σ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hfresh' : Ω'.FreshSym σ) :
    Ω.FreshSym σ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hfresh' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsSym_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hfresh' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hfresh' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hfresh' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsSym_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hfresh' (Or.inr ⟨B, hB'_mem, hcon⟩)

theorem State.FreshLoan.of_lookup_false_update {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsLoan ℓ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hfresh' : Ω'.FreshLoan ℓ) :
    Ω.FreshLoan ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hfresh' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsLoan_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hfresh' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hfresh' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hfresh' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsLoan_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hfresh' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hfresh' (Or.inr ⟨B, hB'_mem, hcon⟩)

theorem State.not_containsBorrowShrRes_of_lookup_false_update
    {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (hu : u.containsBorrowShrRes ℓ = Bool.false)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hno' : ¬ Ω'.containsBorrowShrRes ℓ) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [h_eq] at hlook hupd
  cases hlook₀ : Ω.lookup (Hole.ofRoot h.root) with
  | none =>
    rw [State.lookup_append_none hlook₀] at hlook
    contradiction
  | some v₀ =>
    rw [State.lookup_append hlook₀] at hlook
    obtain ⟨v₀', hv₀_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
    rintro (⟨id, z, hget, hcon⟩ | ⟨B, hB, hcon⟩)
    · cases hr : h.root with
      | abs absId idx =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update] at hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hupd₀
        | some A =>
          simp only [hfind] at hupd₀
          split at hupd₀ <;> try contradiction
          simp only [Option.some.injEq] at hupd₀
          subst hupd₀
          exact hno' (Or.inl ⟨id, z, hget, hcon⟩)
      | id id₀ =>
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update, Option.some.injEq] at hlook₀ hupd₀
        subst hupd₀
        by_cases hid : id = id₀
        · subst hid
          rw [hlook₀] at hget
          injection hget with hz; subst hz
          have hcon' := Val.containsBorrowShrRes_of_lookup_false_update hlook hv₀_upd hu hcon
          exact hno' (Or.inl ⟨id, v₀', State.set_self _ _ _, hcon'⟩)
        · exact hno' (Or.inl ⟨id, z, by rw [State.set_ne _ _ hid, hget], hcon⟩)
    · cases hr : h.root with
      | id id₀ =>
        rw [hr] at hupd₀
        simp only [Hole.ofRoot, State.update, Option.some.injEq] at hupd₀
        subst hupd₀
        exact hno' (Or.inr ⟨B, hB, hcon⟩)
      | abs absId idx =>
        have hcnt := huniq absId (by simp [hr, HoleRoot.absId?])
        rw [hr] at hlook₀ hupd₀
        simp only [Hole.ofRoot, State.lookup, State.update] at hlook₀ hupd₀
        cases hfind : Ω.findAbs? absId with
        | none => simp [hfind] at hlook₀
        | some A =>
          simp only [hfind] at hlook₀ hupd₀
          have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          subst hupd₀
          have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hfind
          by_cases hBeq : B.absId == absId
          · have hBA : B = A :=
              RegionAbs.eq_of_countP_le_one hcnt hA_mem hB hA_id (eq_of_beq hBeq)
            subst hBA
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
            obtain ⟨z, hz, hz_con⟩ := hcon
            obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hz
            have hB'_mem : { B with vals := B.vals.set idx v₀' } ∈
                (Ω.updateAbsVals absId (B.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            by_cases hj : j = idx
            · subst hj
              have hv₀_eq : B.vals[j] = v₀ := by
                rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hlook₀
                exact hlook₀
              rw [hv₀_eq] at hz_con
              have hcon' := Val.containsBorrowShrRes_of_lookup_false_update hlook hv₀_upd hu hz_con
              have hv₀'_mem : v₀' ∈ B.vals.set j v₀' := by
                have hget_set : (B.vals.set j v₀')[j]? = some v₀' := by
                  rw [List.getElem?_set_self hlt]
                exact List.mem_of_getElem? hget_set
              exact hno' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨v₀', hv₀'_mem, hcon'⟩⟩)
            · have hz_mem : B.vals[j] ∈ B.vals.set idx v₀' := by
                have hget_set : (B.vals.set idx v₀')[j]? = some B.vals[j] := by
                  rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_eq_getElem hj_lt]
                exact List.mem_of_getElem? hget_set
              exact hno' (Or.inr ⟨_, hB'_mem, List.any_eq_true.mpr ⟨B.vals[j], hz_mem, hz_con⟩⟩)
          · have hB'_mem : B ∈ (Ω.updateAbsVals absId (A.vals.set idx v₀')).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hBeq]⟩
            exact hno' (Or.inr ⟨B, hB'_mem, hcon⟩)

/-! ### 2. `StateRel.toSymbolic_pair_of_update_fresh` -/

theorem State.countP_absId_eq_of_update {Ω Ω' : State} {h : Hole} {w : Val} (a : AbsId)
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.countP (fun B => B.absId == a) = Ω.abs.countP (fun B => B.absId == a) := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd
      subst hupd
      simp only [State.updateAbsVals, List.countP_map]
      congr 1; funext B; simp only [Function.comp_apply]; split <;> rfl
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem Hole.absId?_eq_none_of_not_insideAbs {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    h.root.absId? = Option.none := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step _ _ ih => exact ih hnotAbs

theorem StateRel.toSymbolic_pair_of_update_fresh
    {Ω_l Ω_ref Ω'_r : State} {h : Hole} {w₀ w₁ z : Val} {σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hlook : Ω_l.lookup h = some (.pair w₀ w₁))
    (hw₀ : w₀.isPlainVal = Bool.true)
    (hw₁ : w₁.isPlainVal = Bool.true)
    (hty₀ : w₀.ty = τ₀)
    (hty₁ : w₁.ty = τ₁)
    (huniq : ∀ absId, h.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hupd_ref : Ω_l.update h z = some Ω_ref)
    (hfresh₀ : Ω_ref.FreshSym σ₀)
    (hfresh₁ : Ω_ref.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd_r : Ω_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r) :
    StateRel Ω_l Ω'_r := by
  have huniq_in : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq
  obtain ⟨σ₀_t, hgt₀, hfresh_0t⟩ := Ω_l.exists_fresh_sym_gt (max σ₀ σ₁)
  obtain ⟨σ₁_t, hgt₁, hfresh_1t_l⟩ := Ω_l.exists_fresh_sym_gt σ₀_t
  have h0_lt_0t : σ₀ < σ₀_t := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hgt₀
  have h1_lt_0t : σ₁ < σ₀_t := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hgt₀
  have hne_t : σ₀_t ≠ σ₁_t := Nat.ne_of_lt hgt₁
  obtain ⟨Ω₁, hupd₁, hlook₁⟩ := State.update_lookup_self hlook (.pair (.sym σ₀_t τ₀) w₁)
  have hlook_fst : Ω_l.lookup (.step h .fst) = some w₀ := by simp [State.lookup, hlook]
  have hupd_fst : Ω_l.update (.step h .fst) (.sym σ₀_t τ₀) = some Ω₁ := by
    simp [State.update, hlook, hupd₁]
  have hsize₀ : w₀.sizeof = τ₀.sizeof := by rw [← hty₀, Val.sizeof_ty]
  have hsize₁ : w₁.sizeof = τ₁.sizeof := by rw [← hty₁, Val.sizeof_ty]
  have hstep₁ : StateRel Ω_l Ω₁ :=
    StateRel.toSymbolic hlook_fst hw₀ hfresh_0t hupd_fst hsize₀ hty₀ huniq_in
  have hfresh_1t : Ω₁.FreshSym σ₁_t :=
    State.FreshSym.of_update hfresh_1t_l hupd_fst (by simp [Val.containsSym, hne_t.symm])
  obtain ⟨Ω₂, hupd₂_from_l, hlook₂⟩ :=
    State.update_lookup_self hlook (.pair (.sym σ₀_t τ₀) (.sym σ₁_t τ₁))
  have hupd₂ : Ω₁.update h (.pair (.sym σ₀_t τ₀) (.sym σ₁_t τ₁)) = some Ω₂ :=
    (State.update_idem hupd₁ _).trans hupd₂_from_l
  have hlook_snd₁ : Ω₁.lookup (.step h .snd) = some w₁ := by simp [State.lookup, hlook₁]
  have hupd_snd₁ : Ω₁.update (.step h .snd) (.sym σ₁_t τ₁) = some Ω₂ := by
    simp [State.update, hlook₁, hupd₂]
  have hstep₂ : StateRel Ω₁ Ω₂ :=
    StateRel.toSymbolic hlook_snd₁ hw₁ hfresh_1t hupd_snd₁ hsize₁ hty₁ (huniq_in.of_update hupd₁)
  have huniq₂ : ∀ absId, h.root.absId? = some absId → Ω₂.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by rw [State.countP_absId_eq_of_update a hupd₂_from_l]; exact huniq a ha
  have hupd₂_ref : Ω₂.update h z = some Ω_ref :=
    (State.update_idem hupd₂_from_l z).trans hupd_ref
  have hfresh₀_Ω₂ : Ω₂.FreshSym σ₀ :=
    State.FreshSym.of_lookup_false_update hlook₂ hupd₂_ref
      (by simp [Val.containsSym, Nat.ne_of_lt h0_lt_0t, Nat.ne_of_lt (Nat.lt_trans h0_lt_0t hgt₁)])
      huniq₂ hfresh₀
  obtain ⟨Ω₃, hupd₃_from_l, hlook₃⟩ :=
    State.update_lookup_self hlook (.pair (.sym σ₀ τ₀) (.sym σ₁_t τ₁))
  have hupd₃ : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁_t τ₁)) = some Ω₃ :=
    (State.update_idem hupd₂_from_l _).trans hupd₃_from_l
  have hlook_fst₂ : Ω₂.lookup (.step h .fst) = some (.sym σ₀_t τ₀) := by simp [State.lookup, hlook₂]
  have hupd_fst₂ : Ω₂.update (.step h .fst) (.sym σ₀ τ₀) = some Ω₃ := by
    simp [State.update, hlook₂, hupd₃]
  have hstep₃ : StateRel Ω₂ Ω₃ :=
    StateRel.toSymbolic hlook_fst₂ rfl hfresh₀_Ω₂ hupd_fst₂ rfl rfl (huniq_in.of_update hupd₂_from_l)
  have huniq₃ : ∀ absId, h.root.absId? = some absId → Ω₃.abs.countP (fun B => B.absId == absId) ≤ 1 :=
    fun a ha => by rw [State.countP_absId_eq_of_update a hupd₃_from_l]; exact huniq a ha
  have hupd₃_ref : Ω₃.update h z = some Ω_ref :=
    (State.update_idem hupd₃_from_l z).trans hupd_ref
  have hfresh₁_Ω₃ : Ω₃.FreshSym σ₁ :=
    State.FreshSym.of_lookup_false_update hlook₃ hupd₃_ref
      (by simp [Val.containsSym, hne.symm, Nat.ne_of_lt (Nat.lt_trans h1_lt_0t hgt₁)])
      huniq₃ hfresh₁
  have hupd₄ : Ω₃.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
    (State.update_idem hupd₃_from_l _).trans hupd_r
  have hlook_snd₃ : Ω₃.lookup (.step h .snd) = some (.sym σ₁_t τ₁) := by simp [State.lookup, hlook₃]
  have hupd_snd₃ : Ω₃.update (.step h .snd) (.sym σ₁ τ₁) = some Ω'_r := by
    simp [State.update, hlook₃, hupd₄]
  have hstep₄ : StateRel Ω₃ Ω'_r :=
    StateRel.toSymbolic hlook_snd₃ rfl hfresh₁_Ω₃ hupd_snd₃ rfl rfl (huniq_in.of_update hupd₃_from_l)
  exact StateRel.trans hstep₁ (StateRel.trans hstep₂ (StateRel.trans hstep₃ hstep₄))

/-! ### 3. Plain-Value Containment & `toSymbolic` Commutation Helpers -/

theorem Val.containsBorrowShrRes_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsBorrowShrRes, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h


theorem Val.canEndMutBor_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.canEndMutBor, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    cases h

theorem Val.canEndMutBor_of_lookup_update {v u w v' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hu : u.canEndMutBor = Bool.true)
    (hupd : v.update vh w = some v')
    (hv' : v'.canEndMutBor = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    subst hlook; exact hu
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₁ : v₁.canEndMutBor = Bool.true := by
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.canEndMutBor, Bool.and_eq_true] at hp
        exact hp.2
      exact ih hmatch (by simp [Val.canEndMutBor, hu, hv₁]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      have hv₀ : v₀.canEndMutBor = Bool.true := by
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        simp only [Val.canEndMutBor, Bool.and_eq_true] at hp
        exact hp.1
      exact ih hmatch (by simp [Val.canEndMutBor, hv₀, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hu hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch (by simp [Val.canEndMutBor, hu]) hupd hv'
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact False.elim (by
        have hfalse : (Val.loanShr ℓ w).canEndMutBor = Bool.false := rfl
        have hp := Val.canEndMutBor_of_lookup hv' (Val.lookup_of_update hupd)
        rw [hfalse] at hp; contradiction)

theorem Val.loanShr_of_update_eq_loanShr {v v'_r : Val} {vh : ValHole}
    {σ : SymId} {τ : Ty} {ℓ : Loan} {u : Val}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh (.sym σ τ) = some (.loanShr ℓ v'_r)) :
    ∃ v'_l vh', v = .loanShr ℓ v'_l ∧ vh = Hole.ValHole.prepend .loanShr vh' ∧
      v'_l.lookup vh' = some u ∧ v'_l.update vh' (.sym σ τ) = some v'_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp [Val.update] at hupd
  · rw [Val.update_prepend] at hupd
    cases δ <;> cases v <;> simp at hupd
    rename_i ℓ₀ v'_l
    rcases hupd with ⟨hw', rfl⟩
    have hlook' : v'_l.lookup vh' = some u := by
      rwa [Val.lookup_prepend] at hlook
    exact ⟨v'_l, vh', rfl, rfl, hlook', hw'⟩

def IsActivateReservedStep (Ω Ω' : State) : Prop :=
  ∃ Ω₁ Ω₂ Ω₃ h_loan h_borrow ℓ τ τ_b v,
    Ω.lookup h_loan = some (.loanShr ℓ v) ∧
    Ω.lookup h_borrow = some (.borrowRes ℓ τ_b) ∧
    h_loan.insideAbs = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    h_loan.insideSharedValue = Bool.false ∧
    Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω₂ ∧
    Ω₂.FreshLoan ℓ ∧
    Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃ ∧
    Ω₃.update h_loan (.loanMut ℓ τ) = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    EqUpToRegions (stateValTy Ω v) τ

theorem IsActivateReservedStep.toReorg {Ω Ω' : State}
    (h : IsActivateReservedStep Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  obtain ⟨Ω₁, Ω₂, Ω₃, h_loan, h_borrow, ℓ, τ, τ_b, v,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := h
  exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
    hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty

def IsZeroOrOneEndSharedLoanNotAbs (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ h ℓ v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    ¬ Ω.containsBorrowShrRes ℓ ∧
    Ω.update h v = some Ω'

theorem IsZeroOrOneEndSharedLoanNotAbs.toReorg {Ω Ω' : State}
    (h : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  rcases h with rfl | ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩
  · exact .none _
  · exact .endSharedLoan hlook hnoBor hupd
      (fun hc => by rw [hnotAbs] at hc; cases hc)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)

def IsZeroOrOneExpandPair (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ h σ σ₀ σ₁ τ₀ τ₁,
    Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
    Ω.FreshSym σ₀ ∧
    Ω.FreshSym σ₁ ∧
    σ₀ ≠ σ₁ ∧
    Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω' ∧
    h.UniqueAbsIn Ω

theorem IsZeroOrOneExpandPair.toReorg {Ω Ω' : State}
    (h : IsZeroOrOneExpandPair Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  rcases h with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook, hfresh₀, hfresh₁, hne, hupd, huniq⟩
  · exact .none _
  · exact .expandPair (Or.inl rfl) hlook hfresh₀ hfresh₁ hne hupd huniq

def IsZeroOrOneEndMutBorrow (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ Ω₁ h_loan h_borrow ℓ τ v,
    Ω.lookup h_loan = some (.loanMut ℓ τ) ∧
    Ω.lookup h_borrow = some (.borrowMut ℓ v) ∧
    h_borrow.insideBorrowedValue = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
    h_loan.UniqueAbsIn Ω ∧
    EqUpToRegions (stateValTy Ω v) τ

theorem IsZeroOrOneEndMutBorrow.toReorg {Ω Ω' : State}
    (h : IsZeroOrOneEndMutBorrow Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  rcases h with rfl | ⟨Ω₁, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩
  · exact .none _
  · exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty

theorem Reorg.endSharedLoan_not_insideAbs_comm_toSymbolic
    {Ω_l Ω_r Ω'_r : State} {h_sym h : Hole} {v_sym : Val} {σ : SymId} {τ : Ty}
    {ℓ : Loan} {v_r : Val}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v_r))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v_r = some Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_lookup_false_update hlook_sym hupd_sym
      (Val.containsBorrowShrRes_false_of_isPlainVal hplain_sym ℓ) huniq_sym hnoBor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_l : Ω_l.lookup h with
    | none =>
      rw [State.lookup_append_none hlook_l] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hlook_l] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_h_r⟩ := State.update_append_inv hlook_l vh hupd_sym
      have hw_r_eq : w_r = .loanShr ℓ v_r := by
        have hlr := State.lookup_of_update hupd_h_r
        rw [hlook] at hlr
        exact (Option.some.inj hlr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_eq_loanShr hw_look hw_upd
      obtain ⟨Ω'_l, hupd_l, hlook'_l⟩ := State.update_lookup_self hlook_l v_l
      have hlook_vl : Ω_l.lookup (.step h .loanShr) = some v_l := by simp [State.lookup, hlook_l]
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_sym hupd_l
          (hfresh_sym.containsSym_false_of_lookup hlook_vl)
      have hlook'_vh : Ω'_l.lookup (h.append vh') = some v_sym := by
        rw [State.lookup_append hlook'_l]
        exact hv_look
      have hupd'_vh : Ω'_l.update (h.append vh') (.sym σ τ) = some Ω'_r := by
        rw [State.update_append hlook'_l vh' hv_upd]
        exact (State.update_idem hupd_l v_r).trans ((State.update_idem hupd_h_r v_r).symm.trans hupd)
      exact ⟨Ω'_l,
        Or.inr ⟨h, ℓ, v_l, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
        StateRel.toSymbolic hlook'_vh hplain_sym hfresh'_l hupd'_vh hsize_sym hty_sym
          (Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs))⟩
  · have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_sym] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l v_r
    obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj hupd_sym hupd_l
    rw [hupd] at hcomm₁
    injection hcomm₁ with hEq; subst hEq
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h .loanShr) = some v_r := by simp [State.lookup, hlook_l]
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd_l
        (hfresh_sym.containsSym_false_of_lookup hlook_vr)
    exact ⟨Ω'_l,
      Or.inr ⟨h, ℓ, v_r, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂ hsize_sym hty_sym
        (huniq_in.of_update hupd_l)⟩

theorem Reorg.endSharedReservedBorrow_comm_toSymbolic
    {Ω_l Ω_r Ω'_r : State} {h_sym h h_loan : Hole} {v_sym v v'_r : Val}
    {σ : SymId} {τ : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ.sizeof)
    (hty_sym : v_sym.ty = τ)
    (huniq_sym : h_sym.UniqueAbsIn Ω_l)
    (hlook : Ω_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v'_r))
    (hupd : Ω_r.update h (.bot v.ty) = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ) := State.lookup_of_update hupd_sym
  have hdisj_h : h_sym.Disjoint h := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hlook with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      have hatom_v : v.IsAtomic := by
        rcases hv with ⟨τ_b, rfl | rfl⟩
        · exact Val.isAtomic_borrowShr ℓ
        · exact Val.isAtomic_borrowRes ℓ
      rw [State.lookup_append hlook vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic hatom_v hlook_sym_r
      rcases hv with ⟨τ_b, rfl | rfl⟩ <;> cases heq
    · exact hdisj
  have hex_loan_l : ∃ v'_l, Ω_l.lookup h_loan = some (.loanShr ℓ v'_l) := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ) hloan with
      ⟨vh, rfl⟩ | hdisj_loan
    · cases hlook_loan_l : Ω_l.lookup h_loan with
      | none =>
        rw [State.lookup_append_none hlook_loan_l] at hlook_sym
        contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some v_sym := by
          rwa [State.lookup_append hlook_loan_l] at hlook_sym
        obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hlook_loan_l vh hupd_sym
        have hw_r_eq : w_r = .loanShr ℓ v'_r := by
          have hlr := State.lookup_of_update hupd_loan_r
          rw [hloan] at hlr
          exact (Option.some.inj hlr).symm
        subst hw_r_eq
        obtain ⟨v'_l, _, rfl, _, _, _⟩ := Val.loanShr_of_update_eq_loanShr hw_look hw_upd
        exact ⟨v'_l, rfl⟩
    · exact ⟨v'_r, by rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan⟩
  obtain ⟨v'_l, hloan_l⟩ := hex_loan_l
  have hlook_l : Ω_l.lookup h = some v := by
    rwa [State.lookup_of_update_disjoint hdisj_h hupd_sym] at hlook
  obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.bot v.ty)
  obtain ⟨Ω_end, hcomm₁, hcomm₂⟩ := State.update_comm_of_disjoint hdisj_h hupd_sym hupd_l
  rw [hupd] at hcomm₁
  injection hcomm₁ with hEq; subst hEq
  have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
    rw [State.lookup_of_update_disjoint hdisj_h.symm hupd_l, hlook_sym]
  have hfresh'_l : Ω'_l.FreshSym σ :=
    State.FreshSym.of_update hfresh_sym hupd_l rfl
  exact ⟨Ω'_l, .endSharedReservedBorrow hlook_l hv hnotInBor hnotInAbs hloan_l hupd_l,
    StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hcomm₂ hsize_sym hty_sym
      (huniq_sym.of_update hupd_l)⟩

theorem Reorg.activateReserved_comm_toSymbolic
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ τ_b : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ_sym) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof)
    (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v_r = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v_r) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_r v_r) τ) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ_sym) := State.lookup_of_update hupd_sym
  have hdisj_bor : h_sym.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hbor vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_sym_r
      cases heq
    · exact hdisj
  have hdisj_bor_loan : h_borrow.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
      · have hbr := hbor
        rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
        cases δ <;> try (simp [Val.lookup] at hbr)
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ τ_b) := by simpa [Val.lookup] using hbr
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_sym] at hbor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hloan with
    ⟨vh, rfl⟩ | hdisj_loan
  · -- `h_sym` is inside `h_loan` (`h_sym = h_loan.append vh`).
    cases hloan_l_opt : Ω_l.lookup h_loan with
    | none =>
      rw [State.lookup_append_none hloan_l_opt] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hloan_l_opt] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hloan_l_opt vh hupd_sym
      have hw_r_eq : w_r = .loanShr ℓ v_r := by
        have hlr := State.lookup_of_update hupd_loan_r
        rw [hloan] at hlr
        exact (Option.some.inj hlr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_eq_loanShr hw_look hw_upd
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look
          (Val.canEndMutBor_of_isPlainVal hplain_sym) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd (by simpa [Val.sizeof] using hsize_sym.symm)
        omega
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ := by
        have heq_ty : v_r.ty = v_l.ty :=
          Val.update_ty_eq hv_look hv_upd (by simpa [Val.ty] using hty_sym.symm)
        simpa [stateValTy, heq_ty] using hty
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hcomm_c1, hcomm_c2⟩ :=
        State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_r
      rw [hclear₁] at hcomm_c2
      injection hcomm_c2 with hEq1; subst hEq1
      have hupd_2_to_r : Ω₂_l.update (h_loan.append vh') (.sym σ τ_sym) = some Ω₂_r := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans
          ((State.update_idem hcomm_c1 v_r).symm.trans hclear₂)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some v_sym := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_r
          (Val.containsLoan_false_of_isPlainVal hplain_sym ℓ)
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_borrow = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_borrow .borrowMut).append vh') = some v_sym := by
        have hstep_bor : Ω'_l.lookup (.step h_borrow .borrowMut) = some v_l := by
          simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_borrow .borrowMut).append vh') (.sym σ τ_sym) =
          some Ω'_r := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') (.sym σ τ_sym) =
            some (.borrowMut ℓ v_r) := by
          rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, hc₁, hc₂⟩ :=
          State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_r h_vr
        rw [hupd₁] at hc₁
        injection hc₁ with hEq3; subst hEq3
        have h_vr_loan : Ω_vr.update h_loan (.loanMut ℓ τ) = some Ω'_r :=
          (State.update_idem hc₂ (.loanMut ℓ τ)).symm.trans hupd₂
        have h3l_bor : Ω₃_l.update h_borrow (.borrowMut ℓ v_r) = some Ω_vr :=
          (State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr
        obtain ⟨Ω_end, hd₁, hd₂⟩ :=
          State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l h3l_bor
        rw [h_vr_loan] at hd₂
        injection hd₂ with hEq4; subst hEq4
        exact hd₁
      have hlook_vl : Ω_l.lookup (.step h_loan .loanShr) = some v_l := by
        simp [State.lookup, hloan_l_opt]
      have hfresh_3l : Ω₃_l.FreshSym σ := by
        have hnosym_vl : v_l.containsSym σ = Bool.false :=
          hfresh_sym.containsSym_false_of_lookup hlook_vl
        exact State.FreshSym.of_update hfresh_sym hupd₁_l (by simp [Val.containsSym, hnosym_vl])
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_3l hupd₂_l rfl
      exact ⟨Ω'_l,
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, τ_b, v_l,
          hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l, hty_l⟩,
        StateRel.toSymbolic hlook_final_vh hplain_sym hfresh'_l hupd_final_vh hsize_sym hty_sym
          (Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs))⟩
  · -- `h_sym` is disjoint from BOTH `h_borrow` and `h_loan`.
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with hEq1; subst hEq1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with hEq2; subst hEq2
    have hlook_2_sym : Ω₂_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_sym]
    have huniq_2 : ∀ absId, h_sym.root.absId? = some absId → Ω₂_l.abs.countP (fun B => B.absId == absId) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact huniq_sym a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_sym hd₂
        (Val.containsLoan_false_of_isPlainVal hplain_sym ℓ) huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with hEq3; subst hEq3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with hEq4; subst hEq4
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h_loan .loanShr) = some v_r := by
      simp [State.lookup, hloan_l]
    have hfresh_3l : Ω₃_l.FreshSym σ := by
      have hnosym_vr : v_r.containsSym σ = Bool.false :=
        hfresh_sym.containsSym_false_of_lookup hlook_vr
      exact State.FreshSym.of_update hfresh_sym hupd₁_l (by simp [Val.containsSym, hnosym_vr])
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_3l hupd₂_l rfl
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, τ_b, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hf₂ hsize_sym hty_sym
        ((huniq_in.of_update hupd₁_l).of_update hupd₂_l)⟩

/-! ### 4. `Reorg.expandPair` Commutation Helpers -/

theorem Reorg.expandPair_comm_toSymbolic
    {Ω_l Ω_r Ω'_r : State} {h_sym h : Hole} {v_sym : Val}
    {σ_s σ σ₀ σ₁ : SymId} {τ_s τ₀ τ₁ : Ty}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ_s)
    (hupd_sym : Ω_l.update h_sym (.sym σ_s τ_s) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_s.sizeof)
    (hty_sym : v_sym.ty = τ_s)
    (huniq_sym : ∀ absId, h_sym.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (huniq_h : ∀ absId, h.root.absId? = some absId → Ω_l.abs.countP (fun B => B.absId == absId) ≤ 1)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_sym_in : h_sym.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_sym
  have huniq_h_in : h.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_iff_countP.mpr huniq_h
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ_s τ_s) := State.lookup_of_update hupd_sym
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ_s τ_s) hlook with
    ⟨vh, rfl⟩ | hdisj
  · rw [State.lookup_append hlook vh] at hlook_sym_r
    obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym σ (.pair τ₀ τ₁)) hlook_sym_r
    simp only [Hole.append] at hlook_sym hupd_sym huniq_sym
    cases heq
    have hupd_l_r : Ω_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
      (State.update_idem hupd_sym _).symm.trans hupd
    cases v_sym with
    | pair w₀ w₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hplain_sym
      simp only [Val.ty, Ty.pair.injEq] at hty_sym
      exact ⟨_, Or.inl rfl,
        StateRel.toSymbolic_pair_of_update_fresh hlook_sym hplain_sym.1 hplain_sym.2
          hty_sym.1 hty_sym.2 huniq_h hupd_sym hfresh₀ hfresh₁ hne hupd_l_r⟩
    | sym σ_l τ_l =>
      simp only [Val.ty] at hty_sym
      subst hty_sym
      obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := Ω_l.exists_fresh_sym_gt 0
      obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := Ω_l.exists_fresh_sym_gt σ₀'
      have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
      obtain ⟨Ω'_l, hupd_exp, hlook_exp⟩ :=
        State.update_lookup_self hlook_sym (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
      have huniq_exp : ∀ absId, h.root.absId? = some absId → Ω'_l.abs.countP (fun B => B.absId == absId) ≤ 1 :=
        fun a ha => by rw [State.countP_absId_eq_of_update a hupd_exp]; exact huniq_h a ha
      have hupd_exp_ref : Ω'_l.update h (.sym σ_s (.pair τ₀ τ₁)) = some Ω_r :=
        (State.update_idem hupd_exp _).trans hupd_sym
      have hupd_exp_r : Ω'_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
        (State.update_idem hupd_exp _).trans hupd_l_r
      exact ⟨Ω'_l, Or.inr ⟨h, σ_l, σ₀', σ₁', τ₀, τ₁, hlook_sym, hfresh₀', hfresh₁', hne', hupd_exp, huniq_h_in⟩,
        StateRel.toSymbolic_pair_of_update_fresh hlook_exp rfl rfl rfl rfl
          huniq_exp hupd_exp_ref hfresh₀ hfresh₁ hne hupd_exp_r⟩
    | lit l => cases l <;> cases hty_sym
    | left _ _ | right _ _ => cases hty_sym
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ | ignored _ =>
      cases hplain_sym
  · -- `h_sym.Disjoint h`:
    have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_sym] at hlook
    obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := Ω_l.exists_fresh_sym_gt σ_s
    obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := Ω_l.exists_fresh_sym_gt σ₀'
    have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
    have hne_s0 : σ_s ≠ σ₀' := Nat.ne_of_lt hgt₀'
    have hne_s1 : σ_s ≠ σ₁' := Nat.ne_of_lt (Nat.lt_trans hgt₀' hgt₁')
    obtain ⟨Ω'_l, hupd_exp, _⟩ :=
      State.update_lookup_self hlook_l (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
    obtain ⟨Ω_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj hupd_sym hupd_exp
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_exp, hlook_sym]
    have hfresh_s_exp : Ω'_l.FreshSym σ_s :=
      State.FreshSym.of_update hfresh_sym hupd_exp
        (by simp [Val.containsSym, hne_s0, hne_s1])
    have hstep_sym : StateRel Ω'_l Ω_mid :=
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh_s_exp hc₂ hsize_sym hty_sym
        (huniq_sym_in.of_update hupd_exp)
    have hlook_mid : Ω_mid.lookup h = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
      State.lookup_of_update hc₁
    have huniq_mid : ∀ absId, h.root.absId? = some absId → Ω_mid.abs.countP (fun B => B.absId == absId) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hc₁, State.countP_absId_eq_of_update a hupd_sym]
        exact huniq_h a ha
    obtain ⟨Ω_ref, hupd_r_self, _⟩ :=
      State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
    have hfresh₀_ref : Ω_ref.FreshSym σ₀ :=
      State.FreshSym.of_update hfresh₀ hupd_r_self (hfresh₀.containsSym_false_of_lookup hlook)
    have hfresh₁_ref : Ω_ref.FreshSym σ₁ :=
      State.FreshSym.of_update hfresh₁ hupd_r_self (hfresh₁.containsSym_false_of_lookup hlook)
    have hupd_mid_ref : Ω_mid.update h (.sym σ (.pair τ₀ τ₁)) = some Ω_ref :=
      (State.update_idem hc₁ _).trans hupd_r_self
    have hupd_mid_r : Ω_mid.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
      (State.update_idem hc₁ _).trans hupd
    exact ⟨Ω'_l, Or.inr ⟨h, σ, σ₀', σ₁', τ₀, τ₁, hlook_l, hfresh₀', hfresh₁', hne', hupd_exp, huniq_h_in⟩,
      StateRel.trans hstep_sym
        (StateRel.toSymbolic_pair_of_update_fresh hlook_mid rfl rfl rfl rfl
          huniq_mid hupd_mid_ref hfresh₀_ref hfresh₁_ref hne hupd_mid_r)⟩

theorem State.root_ne_unnamed_of_lookup_containsSym {Ω : State} {u : Unnamed} {v_anon : Val}
    (hclear : v_anon.isAnonClearable = Bool.true)
    {h : Hole} {w : Val} (σ : SymId)
    (hlook : (Ω.set (.unnamed u) v_anon).lookup h = some w)
    (hcon : w.containsSym σ = Bool.true) :
    h.root ≠ .id (.unnamed u) := by
  intro hroot
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  rw [hroot, Hole.ofRoot] at h_eq
  have hlook_u : (Ω.set (.unnamed u) v_anon).lookup (.id (.unnamed u)) = some v_anon :=
    State.set_self Ω (.unnamed u) v_anon
  rw [h_eq, State.lookup_append hlook_u vh] at hlook
  have hcon_anon := Val.containsSym_of_lookup hlook hcon
  rw [Val.containsSym_false_of_isAnonClearable hclear σ] at hcon_anon
  contradiction

theorem Reorg.expandPair_comm_anonValue
    {Ω_l Ω'_r : State} {u : Unnamed} {v_anon : Val}
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (hlook : (Ω_l.set (.unnamed u) v_anon).lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : (Ω_l.set (.unnamed u) v_anon).FreshSym σ₀)
    (hfresh₁ : (Ω_l.set (.unnamed u) v_anon).FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : (Ω_l.set (.unnamed u) v_anon).update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (huniq : h.UniqueAbsIn (Ω_l.set (.unnamed u) v_anon)) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hne_root : h.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsSym hclear σ hlook (by simp [Val.containsSym])
  have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_root] at hlook
  have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_set h Ω_l (.unnamed u) v_anon).mp huniq
  have hfresh₀_l : Ω_l.FreshSym σ₀ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshAnon] at hget; contradiction
      · exact hfresh₀ (Or.inl ⟨id', w, by rw [State.set_ne Ω_l _ hid, hget], hcon⟩)
    · exact hfresh₀ (Or.inr hA)
  have hfresh₁_l : Ω_l.FreshSym σ₁ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshAnon] at hget; contradiction
      · exact hfresh₁ (Or.inl ⟨id', w, by rw [State.set_ne Ω_l _ hid, hget], hcon⟩)
    · exact hfresh₁ (Or.inr hA)
  rw [State.update_set_ne_root Ω_l v_anon _ hne_root] at hupd
  cases hupd_l : Ω_l.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) with
  | none => simp [hupd_l] at hupd
  | some Ω'_l =>
    simp only [hupd_l, Option.map_some, Option.some.injEq] at hupd
    subst hupd
    have hfreshAnon' : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd_l hne_root, hfreshAnon]
    exact ⟨Ω'_l, Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
      StateRel.anonValue hfreshAnon' hclear⟩

theorem Reorg.expandPair_comm_abs_only
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω_r.FreshSym σ₀)
    (hfresh₁ : Ω_r.FreshSym σ₁)
    (hne : σ₀ ≠ σ₁)
    (hupd : Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ x : State, StateRel { x with abs := Ω_l.abs } { x with abs := Ω_r.abs }) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook]
  obtain ⟨σ₀', hgt₀', hfresh₀'⟩ := Ω_l.exists_fresh_sym_gt 0
  obtain ⟨σ₁', hgt₁', hfresh₁'⟩ := Ω_l.exists_fresh_sym_gt σ₀'
  have hne' : σ₀' ≠ σ₁' := Nat.ne_of_lt hgt₁'
  obtain ⟨Ω'_l, hupd_l, _⟩ :=
    State.update_lookup_self hlook_l (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁))
  obtain ⟨hupd_mid, habs'_l⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_r) henv.symm hnotAbs hupd_l
  let Ω_mid : State := { Ω'_l with abs := Ω_r.abs }
  have hstep_abs : StateRel Ω'_l Ω_mid := by
    have hs := hstep Ω'_l
    rwa [State.with_abs_eq_self habs'_l.symm] at hs
  obtain ⟨Ω_ref, hupd_r_self, _⟩ :=
    State.update_lookup_self hlook (.sym σ (.pair τ₀ τ₁))
  have hfresh₀_ref : Ω_ref.FreshSym σ₀ :=
    State.FreshSym.of_update hfresh₀ hupd_r_self (hfresh₀.containsSym_false_of_lookup hlook)
  have hfresh₁_ref : Ω_ref.FreshSym σ₁ :=
    State.FreshSym.of_update hfresh₁ hupd_r_self (hfresh₁.containsSym_false_of_lookup hlook)
  have hlook_mid : Ω_mid.lookup h = some (.pair (.sym σ₀' τ₀) (.sym σ₁' τ₁)) :=
    State.lookup_of_update hupd_mid
  have hupd_mid_ref : Ω_mid.update h (.sym σ (.pair τ₀ τ₁)) = some Ω_ref :=
    (State.update_idem hupd_mid _).trans hupd_r_self
  have hupd_mid_r : Ω_mid.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r :=
    (State.update_idem hupd_mid _).trans hupd
  exact ⟨Ω'_l,
    Or.inr ⟨h, σ, σ₀', σ₁', τ₀, τ₁, hlook_l, hfresh₀', hfresh₁', hne', hupd_l,
      Hole.uniqueAbsIn_of_insideAbs_false hnotAbs⟩,
    StateRel.trans hstep_abs
      (StateRel.toSymbolic_pair_of_update_fresh hlook_mid rfl rfl rfl rfl
        (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc)
        hupd_mid_ref hfresh₀_ref hfresh₁_ref hne hupd_mid_r)⟩

theorem Hole.uniqueAbsIn_of_update_inv {Ω Ω' : State} {h h' : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (huniq : h'.UniqueAbsIn Ω') :
    h'.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h'.absId? with
  | none => trivial
  | some a =>
    rw [habs] at huniq
    exact State.uniqueAbsAt_of_update_inv hupd huniq

theorem Reorg.endMutBorrow_comm_toSymbolic
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym)
    (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ)
    (hupd_sym : Ω_l.update h_sym (.sym σ τ_sym) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof)
    (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : h_sym.UniqueAbsIn Ω_l)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r)
    (hty : EqUpToRegions (stateValTy Ω_r v_r) τ) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_sym huniq_loan
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ_sym) := State.lookup_of_update hupd_sym
  have hdisj_loan : h_sym.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hloan vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_sym_r
      cases heq
    · exact hdisj
  have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan
        rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hbor with
    ⟨vh, rfl⟩ | hdisj_bor
  · -- `h_sym` is inside `h_borrow` (`h_sym = h_borrow.append vh`).
    cases hbor_l_opt : Ω_l.lookup h_borrow with
    | none =>
      rw [State.lookup_append_none hbor_l_opt] at hlook_sym
      contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by
        rwa [State.lookup_append hbor_l_opt] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_sym
      have hw_r_eq : w_r = .borrowMut ℓ v_r := by
        have hbr := State.lookup_of_update hupd_bor_r
        rw [hbor] at hbr
        exact (Option.some.inj hbr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.borrowMut_of_update_eq_borrowMut hw_look hw_upd
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look
          (Val.canEndMutBor_of_isPlainVal hplain_sym) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd (by simpa [Val.sizeof] using hsize_sym.symm)
        omega
      have hty_eq : v_r.ty = v_l.ty :=
        Val.update_ty_eq hv_look hv_upd (by simpa [Val.ty] using hty_sym.symm)
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ := by
        simpa [← hty_eq] using hty
      have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
        intro hin
        have hpr := hplain_abs hin
        have hvl_plain : v_l.isPlainVal = Bool.true :=
          Val.isPlainVal_of_lookup_update hv_look hplain_sym hv_upd (Val.isPlainVal_of_hasPlainTy hpr)
        exact Val.hasPlainTy_iff.mpr ⟨hvl_plain, hty_eq.symm.trans (Val.ty_eq_of_hasPlainTy hpr)⟩
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
      have h1_eq : Ω₁_l = Ω₁_r := by
        have h := (State.update_idem hupd_bor_r (.bot (.refMut 0 v_r.ty))).symm.trans hupd₁
        rw [hty_eq, hupd₁_l] at h
        exact Option.some.inj h
      subst h1_eq
      have hloan_1 : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, hlook'_loan⟩ := State.update_lookup_self hloan_1 v_l
      have hlook'_vh : Ω'_l.lookup (h_loan.append vh') = some v_sym := by
        rw [State.lookup_append hlook'_loan]; exact hv_look
      have hupd'_vh : Ω'_l.update (h_loan.append vh') (.sym σ τ_sym) = some Ω'_r := by
        rw [State.update_append hlook'_loan vh' hv_upd]
        exact (State.update_idem hupd₂_l v_r).trans hupd₂
      have hlook_vl : Ω_l.lookup (.step h_borrow .borrowMut) = some v_l := by
        simp [State.lookup, hbor_l_opt]
      have hnosym_vl : v_l.containsSym σ = Bool.false :=
        hfresh_sym.containsSym_false_of_lookup hlook_vl
      have hfresh_1 : Ω₁_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_sym hupd₁_l rfl
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_1 hupd₂_l hnosym_vl
      have huniq'_vh : (h_loan.append vh').UniqueAbsIn Ω'_l :=
        (Hole.uniqueAbsIn_append_iff h_loan vh' Ω'_l).mpr
          ((huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l)
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_l,
          hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l, hsize_l,
          hplain_abs_l, huniq_loan_l, hty_l⟩,
        StateRel.toSymbolic hlook'_vh hplain_sym hfresh'_l hupd'_vh hsize_sym hty_sym huniq'_vh⟩
  · -- `h_sym` is disjoint from BOTH `h_loan` and `h_borrow`.
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_bor hupd_sym] at hbor
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ :=
      State.update_comm_of_disjoint hdisj_bor hupd_sym hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with hEq1; subst hEq1
    obtain ⟨Ω'_mid, hd₁, hd₂⟩ :=
      State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂] at hd₁; injection hd₁ with hEq2; subst hEq2
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by
      simp [State.lookup, hbor_l]
    have hfresh_1l : Ω₁_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_sym hupd₁_l rfl
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_1l hupd₂_l (hfresh_sym.containsSym_false_of_lookup hlook_vr)
    exact ⟨Ω'_l,
      Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize,
        hplain_abs, huniq_loan_l, hty⟩,
      StateRel.toSymbolic hlook'_sym hplain_sym hfresh'_l hd₂ hsize_sym hty_sym
        ((huniq_sym.of_update hupd₁_l).of_update hupd₂_l)⟩

theorem Reorg.endSharedLoan_not_insideAbs_comm_abs_only
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ x : State, StateRel { x with abs := Ω_l.abs } { x with abs := Ω_r.abs }) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook]
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    Or.inr ⟨h, ℓ, v, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
    hrel_step⟩

theorem Reorg.activateReserved_comm_abs_only
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val}
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω_r.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan_l : ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_r v) τ)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ x : State, StateRel { x with abs := Ω_l.abs } { x with abs := Ω_r.abs }) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hborNotAbs, hbor]
  obtain ⟨hclear₁_l, _⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hclear₁
  obtain ⟨hclear₂_l, _⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs })
      rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hupd₁
  obtain ⟨hupd₂_l, habs₂⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs })
      rfl hloanNotAbs hupd₂
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self (habs₂.trans habs₁).symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
      h_loan, h_borrow, ℓ, τ, τ_b, v,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
    hrel_step⟩

/-! ### 6. `State.substLoan` Lookup, Update, and Freshness Pullback Lemmas -/

theorem State.lookup_substLoan (Ω : State) (h : Hole) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).lookup h = (Ω.lookup h).map (Val.substLoan ℓ_new ℓ_old) := by
  induction h with
  | id i => exact State.substLoan_apply Ω ℓ_new ℓ_old i
  | abs absId idx =>
    simp only [State.lookup, State.findAbs?_substLoan]
    cases Ω.findAbs? absId with
    | none => rfl
    | some A => simp [RegionAbs.substLoan]
  | step h δ ih =>
    cases δ <;> simp only [State.lookup, ih]
    all_goals {
      cases Ω.lookup h with
      | none => rfl
      | some v => cases v <;> rfl
    }

theorem State.update_substLoan (Ω : State) (h : Hole) (w : Val) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).update h (w.substLoan ℓ_new ℓ_old) =
      (Ω.update h w).map (fun Ω' => Ω'.substLoan ℓ_new ℓ_old) := by
  induction h generalizing w with
  | id i =>
    simp [State.update, State.substLoan_set]
  | abs absId idx =>
    simp only [State.update, State.findAbs?_substLoan]
    cases hA : Ω.findAbs? absId with
    | none => rfl
    | some A =>
      simp only [Option.map_some, RegionAbs.substLoan, List.length_map]
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ite_true, Option.map_some, Option.some.injEq]
        apply State.ext
        · intro id; simp
        · simp only [State.updateAbsVals, State.substLoan, List.map_map]
          apply List.map_congr_left
          intro B _
          by_cases hB : B.absId = absId
          · simp [hB, RegionAbs.substLoan, List.map_set]
          · simp [hB, RegionAbs.substLoan]
      · simp [hlt]
  | step h δ ih =>
    cases δ <;> simp only [State.update, State.lookup_substLoan]
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        rw [← ih (.pair w v₁)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        rw [← ih (.pair v₀ w)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₁
        rw [← ih (.left w τ₁)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₀
        rw [← ih (.right w τ₀)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        rw [← ih (.borrowMut ℓ w)]; rfl
    · cases hl : Ω.lookup h with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        rw [← ih (.loanShr ℓ w)]; rfl

theorem Val.substLoan_eq_self_of_containsLoan_false {v : Val} {ℓ_new ℓ_old : Loan}
    (h : v.containsLoan ℓ_old = Bool.false) : v.substLoan ℓ_new ℓ_old = v := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut ℓ τ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases he : ℓ == ℓ_old with
      | false => rfl
      | true => rw [eq_of_beq he] at h; simp at h
    simp [Val.substLoan, hne]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    have hne : (ℓ == ℓ_old) = Bool.false := by
      cases he : ℓ == ℓ_old with
      | false => rfl
      | true => rw [eq_of_beq he] at h; simp at h
    simp [Val.substLoan, hne, ih h.2]
  | left v _ ih | right v _ ih =>
    simp only [Val.containsLoan] at h
    simp [Val.substLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simp [Val.substLoan, ih₀ h.1, ih₁ h.2]

theorem State.substLoan_eq_self_of_freshLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hfresh : Ω.FreshLoan ℓ_old) : Ω.substLoan ℓ_new ℓ_old = Ω := by
  apply State.ext
  · intro id
    rw [State.substLoan_apply]
    cases hg : Ω id with
    | none => rfl
    | some v =>
      have hf : v.containsLoan ℓ_old = Bool.false :=
        Bool.eq_false_iff.mpr (fun hc => hfresh (Or.inl ⟨id, v, hg, hc⟩))
      simp [Val.substLoan_eq_self_of_containsLoan_false hf]
  · simp only [State.substLoan]
    apply list_map_eq_self
    intro A hA
    rcases A with ⟨absId, regions, vals⟩
    simp only [RegionAbs.substLoan, RegionAbs.mk.injEq, true_and]
    apply list_map_eq_self
    intro v hv
    have hf : v.containsLoan ℓ_old = Bool.false :=
      Bool.eq_false_iff.mpr (fun hc => hfresh (Or.inr ⟨⟨absId, regions, vals⟩, hA,
        by simp only [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨v, hv, hc⟩⟩))
    exact Val.substLoan_eq_self_of_containsLoan_false hf

theorem Val.canEndMutBor_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [Val.substLoan, Val.canEndMutBor]

theorem Hole.uniqueAbsIn_substLoan {h : Hole} {Ω : State} (ℓ_new ℓ_old : Loan) :
    h.UniqueAbsIn (Ω.substLoan ℓ_new ℓ_old) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h.absId? with
  | none => simp
  | some a =>
    simp only [State.UniqueAbsAt, State.substLoan, List.countP_map]
    rfl

/-! ### 7. Universal `moveValue` and `freshMutLoan` Step Pullback Toolkit -/

def Hole.replaceIdRoot : Hole → Ident → Hole → Hole
  | .id i, target, replacement => if i = target then replacement else .id i
  | .abs a idx, _, _ => .abs a idx
  | .step h δ, target, replacement => .step (h.replaceIdRoot target replacement) δ

theorem Hole.replaceIdRoot_eq_self {target : Ident} {rep h : Hole}
    (hne : h.root ≠ .id target) : h.replaceIdRoot target rep = h := by
  induction h with
  | id i =>
    have hi : i ≠ target := fun e => hne (by simp [Hole.root, e])
    simp [Hole.replaceIdRoot, hi]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, ih hne]

theorem Hole.replaceIdRoot_id_append (target : Ident) (rep : Hole) (vh : ValHole) :
    ((Hole.id target).append vh).replaceIdRoot target rep = rep.append vh := by
  induction vh with
  | here => simp [Hole.replaceIdRoot]
  | step vh δ ih => simp [Hole.append, Hole.replaceIdRoot, ih]

theorem Hole.insideAbs_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideAbs = Bool.false) :
    (h.replaceIdRoot target rep).insideAbs = h.insideAbs := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideAbs]
  | abs _ _ => rfl
  | step h _ ih => exact ih

theorem Hole.insideBorrowedValue_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideBorrowedValue = Bool.false) :
    (h.replaceIdRoot target rep).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideBorrowedValue]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, Hole.insideBorrowedValue, ih]

theorem Hole.insideSharedValue_of_insideBorrowedValue_false {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    simp only [Hole.insideSharedValue, ih hb.2, Bool.or_false]
    cases δ <;> simp_all [ValStep.isBorrowed, ValStep.isShared]

theorem Hole.insideSharedValue_replaceIdRoot {target : Ident} {rep h : Hole}
    (hrep : rep.insideSharedValue = Bool.false) :
    (h.replaceIdRoot target rep).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id i =>
    simp only [Hole.replaceIdRoot]
    split <;> simp [hrep, Hole.insideSharedValue]
  | abs _ _ => rfl
  | step h δ ih => simp [Hole.replaceIdRoot, Hole.insideSharedValue, ih]

theorem Val.hasOuterLoan_of_update {v u w v' : Val} {vh : ValHole}
    (hv : v.hasOuterLoan = Bool.false)
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hw : w.hasOuterLoan = Bool.false ∨ u.hasOuterLoan = Bool.true) :
    v'.hasOuterLoan = Bool.false := by
  induction v generalizing vh v' with
  | loanMut _ _ | loanShr _ _ => cases hv
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by rw [hv] at hu; cases hu)
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | borrowMut ℓ v₀ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by cases hu)
    · rw [Val.update_prepend] at hupd
      cases δ <;> simp at hupd
      rcases hupd with ⟨_, _, rfl⟩
      rfl
  | left v₀ τ₁ ih | right v₀ τ₁ ih =>
    simp only [Val.hasOuterLoan] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by simp [Val.hasOuterLoan, hv] at hu)
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      rcases hupd with ⟨v'₀, hv'₀, rfl⟩
      simpa [Val.hasOuterLoan] using ih hv hlook hv'₀
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hv
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hlook
      simp only [Val.update, Option.some.injEq] at hupd
      subst hlook hupd
      exact hw.elim id (fun hu => by simp [Val.hasOuterLoan, hv.1, hv.2] at hu)
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ <;> simp [Val.lookup] at hlook hupd
      · rcases hupd with ⟨v'₀, hv'₀, rfl⟩
        simp [Val.hasOuterLoan, ih₀ hv.1 hlook hv'₀, hv.2]
      · rcases hupd with ⟨v'₁, hv'₁, rfl⟩
        simp [Val.hasOuterLoan, hv.1, ih₁ hv.2 hlook hv'₁]

theorem Val.eqUpToRegions_ty_of_update {v v' u w : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh w = some v')
    (hty : EqUpToRegions w.ty u.ty) :
    EqUpToRegions v'.ty v.ty := by
  induction vh generalizing u w v' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd
    exact hty
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair hty (.refl _))
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.pair (.refl _) hty)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.sum hty (.refl _))
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.sum (.refl _) hty)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (.refMut 0 0 hty)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd hty

def MoveValueRel (h_mv : Hole) (u : Unnamed) (τ_mv : Ty) (Ω_l Ω_r : State) : Prop :=
  h_mv.insideBorrowedValue = Bool.false ∧
  h_mv.insideAbs = Bool.false ∧
  ∃ v_mv Ω₁,
    Ω_l.lookup h_mv = some v_mv ∧
    v_mv.hasOuterLoan = Bool.false ∧
    Ω_l.update h_mv (.bot τ_mv) = some Ω₁ ∧
    Ω₁ (.unnamed u) = Option.none ∧
    v_mv.sizeof = τ_mv.sizeof ∧
    EqUpToRegions v_mv.ty τ_mv ∧
    Ω_r = Ω₁.set (.unnamed u) v_mv

theorem MoveValueRel.toStateRel {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) : StateRel Ω_l Ω_r := by
  obtain ⟨hnotBor, hnotAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, hty, rfl⟩ := hm
  cases hb : v_mv.isBot
  · exact StateRel.moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh hsize hb
      (eqUpToRegions_stateValTy_iff.mpr hty)
  · cases v_mv <;> simp [Val.isBot] at hb
    exact StateRel.trans
      (StateRel.botCongr hlook hupd hty (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))
      (StateRel.anonValue hfresh rfl)

theorem MoveValueRel.step_pullback
    {h_mv h : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State} {u_val w_val : Val}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hupd : Ω_r.update h w_val = some Ω'_r)
    (hbot_guard : ∀ vh, u_val.lookup vh = some (.bot τ_mv) →
      ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true)
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (houter_w : w_val.hasOuterLoan = Bool.false ∨ u_val.hasOuterLoan = Bool.true)
    (hty_w : EqUpToRegions w_val.ty u_val.ty := by first | exact .refl _ | decide | assumption) :
    ∃ Ω'_l,
      Ω_l.lookup (h.replaceIdRoot (.unnamed u) h_mv) = some u_val ∧
      Ω_l.update (h.replaceIdRoot (.unnamed u) h_mv) w_val = some Ω'_l ∧
      MoveValueRel h_mv u τ_mv Ω'_l Ω'_r := by
  obtain ⟨hnotBor, hnotAbs, v_mv, Ω₁, hlook_mv, hnoOuter, hupd_mv, hfresh_u, hsize_mv, hty_mv, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    subst h_eq
    rw [Hole.replaceIdRoot_id_append]
    have hlook_u : (Ω₁.set (.unnamed u) v_mv).lookup (.id (.unnamed u)) = some v_mv :=
      State.set_self Ω₁ (.unnamed u) v_mv
    have hv_look : v_mv.lookup vh = some u_val := by
      rwa [State.lookup_append hlook_u vh] at hlook
    obtain ⟨v'_mv, hv_upd, hupd_u⟩ := State.update_append_inv hlook_u vh hupd
    simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_u
    subst hupd_u
    have hlook'_l : Ω_l.lookup (h_mv.append vh) = some u_val := by
      rw [State.lookup_append hlook_mv vh]; exact hv_look
    obtain ⟨Ω'_l, hupd_mv', hlook_mv'⟩ := State.update_lookup_self hlook_mv v'_mv
    have hupd'_l : Ω_l.update (h_mv.append vh) w_val = some Ω'_l := by
      rw [State.update_append hlook_mv vh hv_upd]; exact hupd_mv'
    have hupd_bot' : Ω'_l.update h_mv (.bot τ_mv) = some Ω₁ :=
      (State.update_idem hupd_mv' _).trans hupd_mv
    have hsize' : v'_mv.sizeof = τ_mv.sizeof := by
      rw [Val.update_sizeof_eq hv_look hv_upd hsize_w, hsize_mv]
    have hty' : EqUpToRegions v'_mv.ty τ_mv :=
      (Val.eqUpToRegions_ty_of_update hv_look hv_upd hty_w).trans hty_mv
    have houter' : v'_mv.hasOuterLoan = Bool.false :=
      Val.hasOuterLoan_of_update hnoOuter hv_look hv_upd houter_w
    exact ⟨Ω'_l, hlook'_l, hupd'_l, hnotBor, hnotAbs, v'_mv, Ω₁,
      hlook_mv', houter', hupd_bot', hfresh_u, hsize', hty', rfl⟩
  · rw [Hole.replaceIdRoot_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ v_mv hroot] at hlook
    have hlook_bot : Ω₁.lookup h_mv = some (.bot τ_mv) := State.lookup_of_update hupd_mv
    have hdisj : h_mv.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_bot Val.isAtomic_bot hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_bot
        obtain ⟨δ, vh', rfl, hbor_δ⟩ := hbot_guard vh hlook_bot
        rw [Hole.append_prepend] at heq
        have hin : h_mv.insideBorrowedValue = Bool.true := by
          rw [heq, Hole.insideBorrowedValue_append, Hole.insideBorrowedValue, hbor_δ]
          simp
        rw [hnotBor] at hin; cases hin
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_mv] at hlook₁
    rw [State.update_set_ne_root Ω₁ v_mv w_val hroot] at hupd
    cases hupd₁ : Ω₁.update h w_val with
    | none => simp [hupd₁] at hupd
    | some Ω'₁ =>
      simp only [hupd₁, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
      obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_mv hupd_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq; subst hEq
      have hlook_mv' : Ω'_l.lookup h_mv = some v_mv := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_mv]
      have hfresh_u' : Ω'₁ (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₁ hroot, hfresh_u]
      exact ⟨Ω'_l, hlook_l, hupd_l, hnotBor, hnotAbs, v_mv, Ω'₁,
        hlook_mv', hnoOuter, hc₂, hfresh_u', hsize_mv, hty_mv, rfl⟩

theorem MoveValueRel.freshLoan {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {ℓ : Loan}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hf : Ω_r.FreshLoan ℓ) : Ω_l.FreshLoan ℓ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, _, rfl⟩ := hm
  have hv_no : v_mv.containsLoan ℓ = Bool.false :=
    hf.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) v_mv)
  have hf₁ : Ω₁.FreshLoan ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshLoan.of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem MoveValueRel.not_containsBorrowShrRes
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {ℓ : Loan}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, _, rfl⟩ := hm
  have hv_no : v_mv.containsBorrowShrRes ℓ = Bool.false := by
    cases hc : v_mv.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hno (Or.inl ⟨.unnamed u, v_mv, State.set_self Ω₁ _ v_mv, hc⟩))
  have hno₁ : ¬ Ω₁.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hno (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hno (Or.inr hA)
  exact State.not_containsBorrowShrRes_of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hno₁

theorem MoveValueRel.freshSym {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State} {σ : SymId}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hf : Ω_r.FreshSym σ) : Ω_l.FreshSym σ := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, hlook_mv, _, hupd_mv, hfresh_u, _, _, rfl⟩ := hm
  have hv_no : v_mv.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) v_mv)
  have hf₁ : Ω₁.FreshSym σ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh_u] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ v_mv hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshSym.of_lookup_false_update hlook_mv hupd_mv hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem MoveValueRel.uniqueAbsIn {h_mv h : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) (hu : h.UniqueAbsIn Ω_r) :
    (h.replaceIdRoot (.unnamed u) h_mv).UniqueAbsIn Ω_l := by
  obtain ⟨_, hnotAbs, v_mv, Ω₁, _, _, hupd_mv, _, _, _, rfl⟩ := hm
  by_cases hr : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hr, Hole.ofRoot] at h_eq
    rw [h_eq, Hole.replaceIdRoot_id_append]
    exact Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hnotAbs)
  · rw [Hole.replaceIdRoot_eq_self hr]
    exact Hole.uniqueAbsIn_of_update_inv hupd_mv ((Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) v_mv).mp hu)

def Hole.unwrapIdBorrowMut : Hole → Ident → Hole → Hole
  | .id i, _, _ => .id i
  | .abs a idx, _, _ => .abs a idx
  | .step h δ, target, rep =>
    if h = .id target ∧ δ = .borrowMut then
      rep
    else
      .step (h.unwrapIdBorrowMut target rep) δ

theorem Hole.unwrapIdBorrowMut_eq_self {target : Ident} {rep h : Hole}
    (hne : h.root ≠ .id target) : h.unwrapIdBorrowMut target rep = h := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    have hc : ¬ (h = .id target ∧ δ = .borrowMut) := by
      rintro ⟨rfl, _⟩; exact hne rfl
    simp [Hole.unwrapIdBorrowMut, hc, ih hne]

theorem Hole.unwrapIdBorrowMut_step_append (target : Ident) (rep : Hole) (vh : ValHole) :
    ((Hole.step (.id target) .borrowMut).append vh).unwrapIdBorrowMut target rep = rep.append vh := by
  induction vh with
  | here => simp [Hole.unwrapIdBorrowMut]
  | step vh δ ih =>
    have hne : (Hole.step (.id target) .borrowMut).append vh ≠ .id target := by
      intro heq
      have hd := congrArg Hole.depth heq
      simp [Hole.depth] at hd
    simp [Hole.append, Hole.unwrapIdBorrowMut, hne, ih]

theorem Hole.insideAbs_unwrapIdBorrowMut {target : Ident} {rep h : Hole}
    (hrep : rep.insideAbs = Bool.false) :
    (h.unwrapIdBorrowMut target rep).insideAbs = h.insideAbs := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.unwrapIdBorrowMut]
    split
    · rename_i hc; rw [hc.1]; simp [hrep, Hole.insideAbs]
    · simp [Hole.insideAbs, ih]

theorem Hole.insideSharedValue_unwrapIdBorrowMut_false {target : Ident} {rep h : Hole}
    (hrep : rep.insideSharedValue = Bool.false)
    (hh : h.insideSharedValue = Bool.false) :
    (h.unwrapIdBorrowMut target rep).insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hh
    simp only [Hole.unwrapIdBorrowMut]
    split
    · exact hrep
    · simp [Hole.insideSharedValue, hh.1, ih hh.2]

def FreshMutLoanRel (h_m : Hole) (ℓ_m : Loan) (τ_m : Ty) (u : Unnamed) (Ω_l Ω_r : State) : Prop :=
  h_m.insideSharedValue = Bool.false ∧
  h_m.insideAbs = Bool.false ∧
  Ω_l.FreshLoan ℓ_m ∧
  ∃ v_m Ω₁,
    Ω_l.lookup h_m = some v_m ∧
    Ω_l.update h_m (.loanMut ℓ_m τ_m) = some Ω₁ ∧
    Ω₁ (.unnamed u) = Option.none ∧
    v_m.sizeof = τ_m.sizeof ∧
    EqUpToRegions v_m.ty τ_m ∧
    Ω_r = Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)

theorem FreshMutLoanRel.toStateRel
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) : StateRel Ω_l Ω_r := by
  obtain ⟨hnotShr, hnotAbs, hfreshL, v_m, Ω₁, hlook, hupd, hfreshU, hsize, hty, rfl⟩ := hm
  exact StateRel.freshMutLoan hlook hfreshL hupd hfreshU hsize hnotShr hnotAbs
    (eqUpToRegions_stateValTy_iff.mpr hty)

theorem FreshMutLoanRel.step_pullback
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State} {u_val w_val : Val}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hupd : Ω_r.update h w_val = some Ω'_r)
    (hne_u : h ≠ .id (.unnamed u))
    (hlm_guard : ∀ vh, u_val.lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh')
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (hw_noLoan : w_val.containsLoan ℓ_m = Bool.false)
    (hty_w : EqUpToRegions w_val.ty u_val.ty := by first | exact .refl _ | decide | assumption) :
    ∃ Ω'_l,
      Ω_l.lookup (h.unwrapIdBorrowMut (.unnamed u) h_m) = some u_val ∧
      Ω_l.update (h.unwrapIdBorrowMut (.unnamed u) h_m) w_val = some Ω'_l ∧
      FreshMutLoanRel h_m ℓ_m τ_m u Ω'_l Ω'_r := by
  obtain ⟨hnotShr, hnotAbs, hfreshL, v_m, Ω₁, hlook_m, hupd_m, hfreshU, hsize_m, hty_m, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_u h_eq)
    · have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
      have hl := hlook
      rw [h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [h_eq] at hupd
      obtain ⟨w_u, hw_upd, hupd_u⟩ :=
        State.update_append_inv hlook_u (Hole.ValHole.prepend .borrowMut vh') hupd
      rw [Hole.append_prepend] at h_eq
      subst h_eq
      rw [Hole.unwrapIdBorrowMut_step_append]
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_m, hv_upd, rfl⟩
      simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_u
      subst hupd_u
      have hlook'_l : Ω_l.lookup (h_m.append vh') = some u_val := by
        rw [State.lookup_append hlook_m vh']; exact hl
      obtain ⟨Ω'_l, hupd_m', hlook_m'⟩ := State.update_lookup_self hlook_m v'_m
      have hupd'_l : Ω_l.update (h_m.append vh') w_val = some Ω'_l := by
        rw [State.update_append hlook_m vh' hv_upd]; exact hupd_m'
      have hupd_lm' : Ω'_l.update h_m (.loanMut ℓ_m τ_m) = some Ω₁ :=
        (State.update_idem hupd_m' _).trans hupd_m
      have hsize' : v'_m.sizeof = τ_m.sizeof := by
        rw [Val.update_sizeof_eq hl hv_upd hsize_w, hsize_m]
      have hty' : EqUpToRegions v'_m.ty τ_m :=
        (Val.eqUpToRegions_ty_of_update hl hv_upd hty_w).trans hty_m
      have hfreshL' : Ω'_l.FreshLoan ℓ_m :=
        State.FreshLoan.of_update hfreshL hupd'_l hw_noLoan
      exact ⟨Ω'_l, hlook'_l, hupd'_l, hnotShr, hnotAbs, hfreshL', v'_m, Ω₁,
        hlook_m', hupd_lm', hfreshU, hsize', hty', rfl⟩
  · rw [Hole.unwrapIdBorrowMut_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ _ hroot] at hlook
    have hlook_lm : Ω₁.lookup h_m = some (.loanMut ℓ_m τ_m) := State.lookup_of_update hupd_m
    have hdisj : h_m.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_lm (Val.isAtomic_loanMut ℓ_m) hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_lm
        obtain ⟨_, vh', rfl⟩ := hlm_guard vh hlook_lm
        rw [Hole.append_prepend] at heq
        have hin : h_m.insideSharedValue = Bool.true := by
          rw [heq]; exact Hole.insideSharedValue_step_loanShr_append h vh'
        rw [hnotShr] at hin; cases hin
      · exact hdisj
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook₁
    rw [State.update_set_ne_root Ω₁ _ w_val hroot] at hupd
    cases hupd₁ : Ω₁.update h w_val with
    | none => simp [hupd₁] at hupd
    | some Ω'₁ =>
      simp only [hupd₁, Option.map_some, Option.some.injEq] at hupd
      subst hupd
      obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
      obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_m hupd_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq; subst hEq
      have hlook_m' : Ω'_l.lookup h_m = some v_m := by
        rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_m]
      have hfreshU' : Ω'₁ (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₁ hroot, hfreshU]
      have hfreshL' : Ω'_l.FreshLoan ℓ_m :=
        State.FreshLoan.of_update hfreshL hupd_l hw_noLoan
      exact ⟨Ω'_l, hlook_l, hupd_l, hnotShr, hnotAbs, hfreshL', v_m, Ω'₁,
        hlook_m', hc₂, hfreshU', hsize_m, hty_m, rfl⟩

theorem FreshMutLoanRel.freshLoan
    {h_m : Hole} {ℓ_m ℓ : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hf : Ω_r.FreshLoan ℓ) : Ω_l.FreshLoan ℓ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, _, rfl⟩ := hm
  have hv_bor : (Val.borrowMut ℓ_m v_m).containsLoan ℓ = Bool.false :=
    hf.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) _)
  have hv_no : v_m.containsLoan ℓ = Bool.false := by
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hv_bor; exact hv_bor.2
  have hf₁ : Ω₁.FreshLoan ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshLoan.of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem FreshMutLoanRel.not_containsBorrowShrRes
    {h_m : Hole} {ℓ_m ℓ : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hno : ¬ Ω_r.containsBorrowShrRes ℓ) :
    ¬ Ω_l.containsBorrowShrRes ℓ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, _, rfl⟩ := hm
  have hv_no : v_m.containsBorrowShrRes ℓ = Bool.false := by
    cases hc : v_m.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      exact False.elim (hno (Or.inl ⟨.unnamed u, .borrowMut ℓ_m v_m,
        State.set_self Ω₁ _ _, by simp [Val.containsBorrowShrRes, hc]⟩))
  have hno₁ : ¬ Ω₁.containsBorrowShrRes ℓ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hno (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hno (Or.inr hA)
  exact State.not_containsBorrowShrRes_of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hno₁

theorem FreshMutLoanRel.freshSym
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State} {σ : SymId}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hf : Ω_r.FreshSym σ) : Ω_l.FreshSym σ := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, hlook_m, hupd_m, hfreshU, _, _, rfl⟩ := hm
  have hv_bor : (Val.borrowMut ℓ_m v_m).containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₁ (.unnamed u) _)
  have hv_no : v_m.containsSym σ = Bool.false := hv_bor
  have hf₁ : Ω₁.FreshSym σ := by
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfreshU] at hget; cases hget
      · exact hf (Or.inl ⟨id', w, by rw [State.set_ne Ω₁ _ hid, hget], hcon⟩)
    · exact hf (Or.inr hA)
  exact State.FreshSym.of_lookup_false_update hlook_m hupd_m hv_no
    (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs] at hc; cases hc) hf₁

theorem FreshMutLoanRel.uniqueAbsIn
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) (hu : h.UniqueAbsIn Ω_r) :
    (h.unwrapIdBorrowMut (.unnamed u) h_m).UniqueAbsIn Ω_l := by
  obtain ⟨_, hnotAbs, _, v_m, Ω₁, _, hupd_m, _, _, _, rfl⟩ := hm
  by_cases hr : h.root = .id (.unnamed u)
  · have hnotAbs_h : h.insideAbs = Bool.false := Hole.insideAbs_eq_false_of_root_id hr
    exact Hole.uniqueAbsIn_of_insideAbs_false
      (by rw [Hole.insideAbs_unwrapIdBorrowMut hnotAbs]; exact hnotAbs_h)
  · rw [Hole.unwrapIdBorrowMut_eq_self hr]
    exact Hole.uniqueAbsIn_of_update_inv hupd_m
      ((Hole.uniqueAbsIn_set h Ω₁ (.unnamed u) (.borrowMut ℓ_m v_m)).mp hu)

theorem SharedReborrowVal.split_fst_mem_allLoansShr {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) {p : Loan × Loan} (hp : p ∈ splits) :
    p.1 ∈ v.allLoansShr := by
  induction hpart with
  | lit | borrowShr | sym => cases hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.allLoansShr, List.mem_append]
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact Or.inl (ih₁ hp₁)
    · exact Or.inr (ih₂ hp₂)
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simp only [Val.allLoansShr, List.mem_cons]
    exact Or.inr (ih hp)
  | @loanShr_split_keep ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.allLoansShr, List.mem_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl rfl
    · exact Or.inr (ih hp')
  | @loanShr_split_fresh ℓ_a ℓ_r w wk wf splits' _ ih =>
    simp only [Val.allLoansShr, List.mem_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl rfl
    · exact Or.inr (ih hp')

theorem State.containsLoanShr_of_lookup_val {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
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

theorem State.lookup_eq_of_abs_eq_insideAbs {Ω₁ Ω₂ : State} {h : Hole}
    (habs : Ω₁.abs = Ω₂.abs) (hin : h.insideAbs = Bool.true) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id _ => simp [Hole.insideAbs] at hin
  | abs a idx => simp [State.lookup, State.findAbs?, habs]
  | step h₀ δ ih =>
    have := ih hin
    cases δ <;> simp [State.lookup, this]

theorem State.update_of_abs_eq_insideAbs {Ω₁ Ω₂ Ω'₁ : State} {h : Hole} {w : Val}
    (habs : Ω₁.abs = Ω₂.abs) (hin : h.insideAbs = Bool.true)
    (hupd : Ω₁.update h w = some Ω'₁) :
    Ω₂.update h w = some { Ω₂ with abs := Ω'₁.abs } ∧ Ω'₁.env = Ω₁.env := by
  induction h generalizing w Ω'₁ with
  | id _ => simp [Hole.insideAbs] at hin
  | abs a idx =>
    simp only [State.update, State.findAbs?] at hupd ⊢
    rw [← habs]
    cases hf : Ω₁.abs.find? (fun A => A.absId == a) with
    | none => simp [hf] at hupd
    | some A =>
      simp only [hf] at hupd ⊢
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd ⊢
        subst hupd
        exact ⟨by simp [State.updateAbsVals, habs], rfl⟩
      · simp [hlt] at hupd
  | step h₀ δ ih =>
    have hlook_eq := State.lookup_eq_of_abs_eq_insideAbs habs (h := h₀) hin
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [← hlook_eq]
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd
    · (split at hupd <;> try contradiction); exact ih hin hupd

theorem Val.canTakeImmBor_of_lookup {v u : Val} {vh : ValHole}
    (hv : v.canTakeImmBor = Bool.true) (hlook : v.lookup vh = some u) :
    u.canTakeImmBor = Bool.true := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hv
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> (split at hlook <;> try contradiction)
    · have hp := ih ‹_›; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; cases hlook; exact hp.1
    · have hp := ih ‹_›; simp only [Val.canTakeImmBor, Bool.and_eq_true] at hp; cases hlook; exact hp.2
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp
    · have hp := ih ‹_›; cases hlook; exact hp

theorem State.exists_loanShr_after_update
    {Ω Ω' : State} {h_u h_l : Hole} {u_val w_val v_l : Val} {ℓ₀ : Loan}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hlook_u : Ω.lookup h_u = some u_val)
    (hupd_u : Ω.update h_u w_val = some Ω')
    (hno_ls : ∀ vh w, u_val.lookup vh ≠ some (.loanShr ℓ₀ w)) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) := by
  by_cases hp : h_l.IsPrefixOf h_u
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_u
      rw [hlook_l] at hlook_u; injection hlook_u with heq
      exact False.elim (hno_ls .here v_l (by simp [Val.lookup, heq]))
    · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ vh') hupd_u
      have hl := hlook_u
      rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_l, _, rfl⟩
      exact ⟨v'_l, State.lookup_of_update hupd_hl⟩
  · have hdisj : h_u.Disjoint h_l := by
      refine ⟨?_, hp⟩
      intro hp_u
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_u
      rw [State.lookup_append hlook_u vh] at hlook_l
      exact hno_ls vh v_l hlook_l
    exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd_u, hlook_l]⟩

theorem AtMostOneOf.of_relocate_disjoint {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω_mid Ω' : State} {h_src h_dst : Hole} {u_src w_src u_dst w_dst : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hdisj : h_dst.Disjoint h_src)
    (hlook_src : Ω.lookup h_src = some u_src)
    (hlook_dst : Ω.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_dst w_dst = some Ω_mid)
    (hupd₂ : Ω_mid.update h_src w_src = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω)
    (huniq_dst : h_dst.UniqueAbsIn Ω)
    (hw_src : cnt w_src = 0)
    (hu_dst : cnt u_dst = 0)
    (hw_dst : cnt w_dst ≤ cnt u_src) :
    AtMostOneOf cnt Ω' := by
  obtain ⟨Ω_s, hupd_s, _⟩ := State.update_lookup_self hlook_src w_src
  obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd₁ hupd_s
  rw [hupd₂] at hc₁; injection hc₁ with hEq; subst hEq
  have hlook_dst_s : Ω_s.lookup h_dst = some u_dst := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_s, hlook_dst]
  have huniq_dst_s : h_dst.UniqueAbsIn Ω_s := huniq_dst.of_update hupd_s
  cases hcu : cnt u_src with
  | zero =>
    have h_s := hamo.of_update_le hadd hlook_src hupd_s huniq_src (by omega)
    exact h_s.of_update_le hadd hlook_dst_s hc₂ huniq_dst_s (by omega)
  | succ n =>
    obtain ⟨hu1, hz_s⟩ := hamo.zero_of_update_pos hadd hlook_src hupd_s huniq_src (by omega) hw_src
    exact AtMostOneOf.of_zero_update hadd hz_s hlook_dst_s hc₂ huniq_dst_s (by omega)

theorem Val.containsBorrowShrRes_false_of_lookup_not {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowShrRes ℓ) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    cases hc : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true => exact False.elim (hno (Or.inl ⟨i, v, hlook, hc⟩))
  | abs id₀ _ =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      cases hc : v.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        refine False.elim (hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩))
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, hc⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowShrRes]

theorem State.not_containsBorrowShrRes_of_update_any
    {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsBorrowShrRes ℓ)
    (hw : w.containsBorrowShrRes ℓ = Bool.false) :
    ¬ Ω'.containsBorrowShrRes ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | hA)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; cases hcon
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr hA)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (hE | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl hE)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; cases hucon
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      have hp := Val.containsBorrowShrRes_false_of_lookup_not ‹_› hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hw, hp.2])
    · split at hupd <;> try contradiction
      have hp := Val.containsBorrowShrRes_false_of_lookup_not ‹_› hno
      simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowShrRes, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw

theorem isZeroOf_countLoanMut_iff {Ω : State} {ℓ : Loan} :
    IsZeroOf (Val.countLoanMut ℓ) Ω ↔ ¬ Ω.containsLoanMut ℓ :=
  isZeroOf_iff_not_exists (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)

theorem State.ValidSubstLoan.of_update_eq
    {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ₀ : Loan}
    (hv : Ω.ValidSubstLoan ℓ₀)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hlm : w.countLoanMut ℓ₀ = u.countLoanMut ℓ₀)
    (hbm : w.countBorrowMut ℓ₀ = u.countBorrowMut ℓ₀)
    (hls : w.countLoanShr ℓ₀ = u.countLoanShr ℓ₀)
    (hbs : w.countBorrowShrRes ℓ₀ = u.countBorrowShrRes ℓ₀) :
    Ω'.ValidSubstLoan ℓ₀ := by
  have h1 := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive hlook hupd huniq hlm
  have h2 := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive hlook hupd huniq hbm
  have h3 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ₀) hlook hupd huniq hls
  have h4 := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ₀) hlook hupd huniq hbs
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at h3
  rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
  rcases hv with ⟨hc_lm, hamo_bm, hn_ls, hn_bs⟩ | ⟨hc_ls, hn_lm, hn_bm⟩
  · refine Or.inl ⟨Classical.byContradiction fun hno => h1.mp hno hc_lm, ?_, h3.mpr hn_ls, h4.mpr hn_bs⟩
    rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
    exact hamo_bm.of_update_le (valStepAdditive_countBorrowMut ℓ₀) hlook hupd huniq (by omega)
  · exact Or.inr ⟨Classical.byContradiction fun hno => h3.mp hno hc_ls, h1.mpr hn_lm, h2.mpr hn_bm⟩

theorem Val.containsLoan_of_containsBorrowShrRes {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowShr _ | borrowRes _ => exact h
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => cases h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    simp [Val.containsLoan, h.imp ih₀ ih₁]

theorem State.ValidSubstLoan.of_relocate_disjoint
    {Ω Ω_mid Ω' : State} {h_src h_dst : Hole} {u_src w_src u_dst w_dst : Val} {ℓ₀ : Loan}
    (hv : Ω.ValidSubstLoan ℓ₀)
    (hdisj : h_dst.Disjoint h_src)
    (hlook_src : Ω.lookup h_src = some u_src) (hlook_dst : Ω.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_dst w_dst = some Ω_mid) (hupd₂ : Ω_mid.update h_src w_src = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω) (huniq_dst : h_dst.UniqueAbsIn Ω)
    (hw_src : w_src.containsLoan ℓ₀ = Bool.false)
    (hu_dst : u_dst.containsLoan ℓ₀ = Bool.false)
    (hlm : w_dst.countLoanMut ℓ₀ = u_src.countLoanMut ℓ₀)
    (hbm : w_dst.countBorrowMut ℓ₀ = u_src.countBorrowMut ℓ₀)
    (hls : w_dst.countLoanShr ℓ₀ = u_src.countLoanShr ℓ₀)
    (hbs : w_dst.countBorrowShrRes ℓ₀ = u_src.countBorrowShrRes ℓ₀) :
    Ω'.ValidSubstLoan ℓ₀ := by
  have hz_cnt : ∀ z : Val, z.containsLoan ℓ₀ = Bool.false →
      z.countLoanMut ℓ₀ = 0 ∧ z.countBorrowMut ℓ₀ = 0 ∧
      z.countLoanShr ℓ₀ = 0 ∧ z.countBorrowShrRes ℓ₀ = 0 := by
    intro z hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hc : z.countLoanMut ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countLoanMut ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsLoanMut (Val.containsLoanMut_iff_countLoanMut_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countBorrowMut ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countBorrowMut ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsBorrowMut (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countLoanShr ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countLoanShr ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
    · cases hc : z.countBorrowShrRes ℓ₀ with
      | zero => rfl
      | succ n =>
        have hpos : 1 ≤ z.countBorrowShrRes ℓ₀ := by rw [hc]; omega
        have hcon := Val.containsLoan_of_containsBorrowShrRes (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hpos)
        rw [hz] at hcon; cases hcon
  obtain ⟨hws1, hws2, hws3, hws4⟩ := hz_cnt w_src hw_src
  obtain ⟨hud1, hud2, hud3, hud4⟩ := hz_cnt u_dst hu_dst
  have h1 := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws1 hud1 hlm
  have h2 := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws2 hud2 hbm
  have h3 := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countLoanShr ℓ₀)
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws3 hud3 hls
  have h4 := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countBorrowShrRes ℓ₀)
    hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws4 hud4 hbs
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at h1
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at h2
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at h3
  rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at h4
  rcases hv with ⟨hc_lm, hamo_bm, hn_ls, hn_bs⟩ | ⟨hc_ls, hn_lm, hn_bm⟩
  · refine Or.inl ⟨Classical.byContradiction fun hno => h1.mp hno hc_lm, ?_, h3.mpr hn_ls, h4.mpr hn_bs⟩
    rw [atMostOneBorrowMut_iff] at hamo_bm ⊢
    exact AtMostOneOf.of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ₀)
      hamo_bm hdisj hlook_src hlook_dst hupd₁ hupd₂ huniq_src huniq_dst hws2 hud2 (by omega)
  · exact Or.inr ⟨Classical.byContradiction fun hno => h3.mp hno hc_ls, h1.mpr hn_lm, h2.mpr hn_bm⟩

theorem Val.containsLoan_substLoan_new (ℓ_new ℓ_old : Loan) (v : Val)
    (hc : v.containsLoan ℓ_old = Bool.true) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ_new = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => cases hc
  | loanMut ℓ _ | borrowShr ℓ | borrowRes ℓ =>
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    simp [Val.substLoan, Val.containsLoan]
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hv
    · simp [Val.substLoan, Val.containsLoan]
    · simp [Val.substLoan, Val.containsLoan, ih hv]
  | left v _ ih | right v _ ih => exact ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    simp [Val.substLoan, Val.containsLoan, hc.imp ih₀ ih₁]

theorem Val.containsLoan_substLoan_other {ℓ_new ℓ_old ℓ : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).containsLoan ℓ = v.containsLoan ℓ := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.substLoan, Val.containsLoan]
    split
    · rename_i h; rw [eq_of_beq h]; simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
    · rfl
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [Val.substLoan, Val.containsLoan, ih]
    split
    · rename_i h; rw [eq_of_beq h]; simp [beq_false_of_ne hne_new, beq_false_of_ne hne_old]
    · rfl
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp [Val.substLoan, Val.containsLoan, ih₀, ih₁]

theorem State.FreshLoan.of_substLoan_new {Ω : State} {ℓ_new ℓ_old : Loan}
    (hf : (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ_new) : Ω.FreshLoan ℓ_old := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · refine hf (Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [hg], Val.containsLoan_substLoan_new ℓ_new ℓ_old v hc⟩)
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hvc⟩ := hc
    refine hf (Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩)
    simp only [RegionAbs.substLoan, RegionAbs.containsLoan, List.any_eq_true, List.mem_map]
    exact ⟨v.substLoan ℓ_new ℓ_old, ⟨v, hv, rfl⟩, Val.containsLoan_substLoan_new ℓ_new ℓ_old v hvc⟩

theorem State.FreshLoan.of_substLoan_other {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hne_new : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old)
    (hf : (Ω.substLoan ℓ_new ℓ_old).FreshLoan ℓ) : Ω.FreshLoan ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · refine hf (Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [hg], ?_⟩)
    rwa [Val.containsLoan_substLoan_other hne_new hne_old]
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hvc⟩ := hc
    refine hf (Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩)
    simp only [RegionAbs.substLoan, RegionAbs.containsLoan, List.any_eq_true, List.mem_map]
    refine ⟨v.substLoan ℓ_new ℓ_old, ⟨v, hv, rfl⟩, ?_⟩
    rwa [Val.containsLoan_substLoan_other hne_new hne_old]

def BorrowMutTagRel (h_m : Hole) (ℓ₀ ℓ₁ : Loan) (τ_m : Ty) (Ω_l Ω₁ : State) : Prop :=
  h_m.UniqueAbsIn Ω_l ∧
  Ω_l.FreshLoan ℓ₁ ∧
  ∃ v_m,
    Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m) ∧
    Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁ ∧
    v_m.sizeof = τ_m.sizeof ∧
    EqUpToRegions v_m.ty τ_m

theorem BorrowMutTagRel.step_pullback
    {h_m h : Hole} {ℓ₀ ℓ₁ : Loan} {τ_m : Ty} {Ω_l Ω₁ Ω'₁ : State} {u_val w_val : Val}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁)
    (hlook : Ω₁.lookup h = some u_val)
    (hupd : Ω₁.update h w_val = some Ω'₁)
    (hnot_pref : ¬ h.IsPrefixOf h_m)
    (hsize_w : w_val.sizeof = u_val.sizeof)
    (hw_noLoan : w_val.containsLoan ℓ₁ = Bool.false)
    (hty_w : EqUpToRegions w_val.ty u_val.ty := by first | exact .refl _ | decide | assumption) :
    ∃ Ω'_l,
      Ω_l.lookup h = some u_val ∧
      Ω_l.update h w_val = some Ω'_l ∧
      BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω'_l Ω'₁ := by
  obtain ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m, hty_m⟩ := hm
  have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  by_cases hp : h_m.IsPrefixOf h
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hnot_pref (Hole.isPrefixOf_refl h_m))
    · have hl := hlook
      rw [State.lookup_append hlook_m₁, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      obtain ⟨w_m, hw_upd, hupd_m'₁⟩ :=
        State.update_append_inv hlook_m₁ (Hole.ValHole.prepend .borrowMut vh') hupd
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_m, hv_upd, rfl⟩
      have hlook_l : Ω_l.lookup (h_m.append (Hole.ValHole.prepend .borrowMut vh')) = some u_val := by
        rw [State.lookup_append hlook_m, Val.lookup_prepend]; simpa [Val.lookup] using hl
      obtain ⟨Ω'_l, hupd_m_l, hlook_m'_l⟩ := State.update_lookup_self hlook_m (.borrowMut ℓ₀ v'_m)
      have hbm_upd : (Val.borrowMut ℓ₀ v_m).update (Hole.ValHole.prepend .borrowMut vh') w_val =
          some (.borrowMut ℓ₀ v'_m) := by
        rw [Val.update_prepend]; simp [hv_upd]
      have hupd_l : Ω_l.update (h_m.append (Hole.ValHole.prepend .borrowMut vh')) w_val = some Ω'_l := by
        rw [State.update_append hlook_m _ hbm_upd]; exact hupd_m_l
      have hupd_m_to_1 : Ω'_l.update h_m (.borrowMut ℓ₁ v'_m) = some Ω'₁ :=
        (State.update_idem hupd_m_l _).trans ((State.update_idem hupd_m _).symm.trans hupd_m'₁)
      exact ⟨Ω'_l, hlook_l, hupd_l, huniq_m.of_update hupd_l,
        State.FreshLoan.of_update hfresh₁ hupd_l hw_noLoan, v'_m, hlook_m'_l, hupd_m_to_1,
        by rw [Val.update_sizeof_eq hl hv_upd hsize_w, hsize_m],
        (Val.eqUpToRegions_ty_of_update hl hv_upd hty_w).trans hty_m⟩
  · have hdisj : h_m.Disjoint h := ⟨hp, hnot_pref⟩
    have hlook_l : Ω_l.lookup h = some u_val := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook
    obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l w_val
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_m hupd_l
    rw [hupd] at hc₁; injection hc₁ with heq; subst heq
    have hlook_m'_l : Ω'_l.lookup h_m = some (.borrowMut ℓ₀ v_m) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_l, hlook_m]
    exact ⟨Ω'_l, hlook_l, hupd_l, huniq_m.of_update hupd_l,
      State.FreshLoan.of_update hfresh₁ hupd_l hw_noLoan, v_m, hlook_m'_l, hc₂, hsize_m, hty_m⟩

theorem BorrowMutTagRel.freshLoan {h_m : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_m : Ty} {Ω_l Ω₁ : State}
    (hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁) (hne₀ : ℓ ≠ ℓ₀) (hf₁ : Ω₁.FreshLoan ℓ) :
    Ω_l.FreshLoan ℓ := by
  obtain ⟨huniq_m, _, v_m, hlook_m, hupd_m, _, _⟩ := hm
  have hv_m : v_m.containsLoan ℓ = Bool.false := by
    have hlook_step : Ω₁.lookup (.step h_m .borrowMut) = some v_m := by
      simp [State.lookup, State.lookup_of_update hupd_m]
    exact hf₁.containsLoan_false_of_lookup hlook_step
  exact State.FreshLoan.of_lookup_false_update hlook_m hupd_m
    (by simp [Val.containsLoan, beq_false_of_ne hne₀, hv_m])
    (Hole.uniqueAbsIn_iff_countP.mp huniq_m) hf₁



theorem StateRelM.preserves_wf {m : Nat} {Ω_l Ω_r : State}
    (h : StateRelM m Ω_l Ω_r) (hwf : Ω_l.WF) : Ω_r.WF :=
  h.to_stateRel.preserves_wf hwf

theorem StateRelM.preserves_noMixedLoans {m : Nat} {Ω_l Ω_r : State}
    (h : StateRelM m Ω_l Ω_r) (hno : Ω_l.NoMixedLoans) : Ω_r.NoMixedLoans :=
  h.to_stateRel.preserves_noMixedLoans hno

theorem MoveValueRel.toStateRelM {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r) : StateRelM 0 Ω_l Ω_r := by
  obtain ⟨hnotBor, hnotAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, hty, rfl⟩ := hm
  cases hb : v_mv.isBot
  · exact .moveValue hlook hnoOuter hnotBor hnotAbs hupd hfresh hsize hb
      (eqUpToRegions_stateValTy_iff.mpr hty)
  · cases v_mv <;> simp [Val.isBot] at hb
    exact .trans
      (.botCongr hlook hupd hty (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))
      (.anonValue hfresh rfl)

theorem FreshMutLoanRel.toStateRelM {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r) : StateRelM 0 Ω_l Ω_r := by
  obtain ⟨hnotShr, hnotAbs, hfreshL, v_m, Ω₁, hlook, hupd, hfreshU, hsize, hty, rfl⟩ := hm
  exact .freshMutLoan hlook hfreshL hupd hfreshU hsize hnotShr hnotAbs
    (eqUpToRegions_stateValTy_iff.mpr hty)

/-- A reflexive or single-step reorganization ending a shared or reserved borrow
    at a hole outside region abstractions and borrowed values. -/
def IsZeroOrOneEndSharedReservedBorrow (Ω Ω' : State) : Prop :=
  Ω' = Ω ∨
  ∃ (h h_loan : Hole) (ℓ : Loan) (v v' : Val),
    Ω.lookup h = some v ∧
    (∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b) ∧
    h.insideBorrowedValue = Bool.false ∧
    h.insideAbs = Bool.false ∧
    Ω.lookup h_loan = some (.loanShr ℓ v') ∧
    Ω.update h (.bot v.ty) = some Ω'

theorem IsZeroOrOneEndSharedReservedBorrow.toReorg {Ω Ω' : State}
    (h : IsZeroOrOneEndSharedReservedBorrow Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  rcases h with rfl | ⟨h, h_loan, ℓ, v, v', hlook, hv, hnotInBor, hnotInAbs, hloan, hupd⟩
  · exact .none _
  · exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd

theorem endSharedReservedBorrow_comm_abs_only {Ω_l Ω_r Ω'_r : State}
    {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω_r.lookup h = some v)
    (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hloan_l : ∃ h_loan_l v'_l, Ω_l.lookup h_loan_l = some (.loanShr ℓ v'_l))
    (hupd : Ω_r.update h (.bot v.ty) = some Ω'_r)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ Ω'_r : State, StateRelM 0 { Ω'_r with abs := Ω_l.abs } { Ω'_r with abs := Ω_r.abs }) :
    ∃ Ω'_l, IsZeroOrOneEndSharedReservedBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_l : Ω_l.lookup h = some v := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hlook]
  obtain ⟨h_loan_l, v'_l, hloan_l⟩ := hloan_l
  obtain ⟨hupd_l, habs_eq⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self habs_eq.symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    Or.inr ⟨h, h_loan_l, ℓ, v, v'_l, hlook_l, hv, hnotInBor, hnotInAbs, hloan_l, hupd_l⟩,
    hrel_step⟩

theorem State.lookup_of_removeAbs {Ω : State} {absId : AbsId} {h : Hole} {w : Val}
    (hlook : (Ω.removeAbs absId).lookup h = some w) :
    Ω.lookup h = some w := by
  have hne : h.root.absId? ≠ some absId := by
    intro heq
    induction h generalizing w with
    | id i => simp [Hole.root, HoleRoot.absId?] at heq
    | abs a idx =>
      simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq
      subst heq
      simp only [State.lookup, State.findAbs?_removeAbs_self] at hlook
      cases hlook
    | step h₀ δ ih =>
      cases δ <;> simp only [State.lookup] at hlook <;>
        (split at hlook <;> try contradiction
         exact ih ‹_› heq)
  rwa [← State.lookup_removeAbs_ne_root Ω hne]

theorem State.findAbs?_removeAbs_imp {Ω : State} {remId absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.removeAbs remId).findAbs? absId = some A) :
    Ω.findAbs? absId = some A := by
  by_cases heq : absId = remId
  · subst heq
    rw [State.findAbs?_removeAbs_self] at hfind
    cases hfind
  · rwa [State.findAbs?_removeAbs_ne Ω heq] at hfind

theorem State.exists_lookup_of_mem_abs {Ω : State} {A : RegionAbs} {v₀ u : Val} {vh : ValHole}
    (hA : Ω.findAbs? A.absId = some A)
    (hmem : v₀ ∈ A.vals)
    (hsub : v₀.lookup vh = some u) :
    ∃ h_l, Ω.lookup h_l = some u := by
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  have hget? : A.vals[idx]? = some v₀ := by simp [hlt, hget]
  have hroot : Ω.lookup (.abs A.absId idx) = some v₀ := by
    simp [State.lookup, hA, hget?]
  exact ⟨(Hole.abs A.absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

theorem ToAbs.exists_lookup_loanShr {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {u₀ : Val} {vh : ValHole} {ℓ : Loan} {w : Val}
    (hA : A ∈ As) (hu₀ : u₀ ∈ A.vals)
    (hsub : u₀.lookup vh = some (.loanShr ℓ w)) :
    ∃ vh', v.lookup vh' = some (.loanShr ℓ w) := by
  induction hto generalizing A u₀ vh with
  | empty _ =>
    nomatch hA
  | plain _ _ hplain =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    have hcon := Val.containsLoan_of_lookup hsub (by simp [Val.containsLoan] : (Val.loanShr ℓ w).containsLoan ℓ = Bool.true)
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) ℓ] at hcon
    cases hcon
  | sumLeft _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .left vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sumRight _ ih =>
    obtain ⟨vh', hvh'⟩ := ih hA hu₀ hsub
    exact ⟨Hole.ValHole.prepend .right vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hAl | hAr
    · obtain ⟨vh', hvh'⟩ := ihl hAl hu₀ hsub
      exact ⟨Hole.ValHole.prepend .fst vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
    · obtain ⟨vh', hvh'⟩ := ihr hAr hu₀ hsub
      exact ⟨Hole.ValHole.prepend .snd vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩
  | sharedBorrow _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hsub
    cases hEq
  | sharedLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    exact ⟨vh, hsub⟩
  | mutLoan _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu₀; subst hu₀
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hsub
    cases hEq
  | @mutBorrow ℓ' v_in As_in _ _ τ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_cons, List.mem_flatMap] at hu₀
    rcases hu₀ with rfl | ⟨A_in, hA_in, hu_in⟩
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Val.lookup] at hsub
      · rw [Val.lookup_prepend] at hsub
        cases δ₀ <;> simp [Val.lookup] at hsub
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ) hsub
        cases hEq
    · obtain ⟨vh', hvh'⟩ := ih hA_in hu_in hsub
      exact ⟨Hole.ValHole.prepend .borrowMut vh', by rw [Val.lookup_prepend]; simpa [Val.lookup] using hvh'⟩

theorem Val.outerLoanShr?_of_update_prepend
    {v u' v' : Val} {δ₀ : ValStep} {vh : ValHole}
    (hupd : v.update (Hole.ValHole.prepend δ₀ vh) u' = some v') :
    v'.outerLoanShr? = v.outerLoanShr? := by
  induction vh generalizing u' v' with
  | here =>
    cases δ₀ <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup] at hupd <;>
      split at hupd <;> try contradiction
    all_goals rename_i hm; cases hm; simp only [Option.some.injEq] at hupd; subst hupd; rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, Val.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem State.exists_lookup_loanShr_of_update_loanShr
    {Ω Ω' : State} {h_l h_t : Hole} {ℓ₀ ℓ : Loan} {u₀ v_t : Val}
    (hlook_l0 : Ω.lookup h_l = some (.loanShr ℓ₀ u₀))
    (hlook_t : Ω.lookup h_t = some v_t)
    (hupd : Ω.update h_t (.loanShr ℓ v_t) = some Ω') :
    ∃ h_l' u₀', Ω'.lookup h_l' = some (.loanShr ℓ₀ u₀') := by
  by_cases hp : h_t.IsPrefixOf h_l
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    have hstep : Ω'.lookup (h_t.step .loanShr) = some v_t := by
      simp [State.lookup, State.lookup_of_update hupd]
    refine ⟨(h_t.step .loanShr).append vh, u₀, ?_⟩
    rw [State.lookup_append hstep vh, ← State.lookup_append hlook_t vh, hlook_l0]
  · by_cases hp' : h_l.IsPrefixOf h_t
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp'
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hp (Hole.isPrefixOf_refl _))
      · obtain ⟨z, hz_upd, hΩ_upd⟩ := State.update_append_inv hlook_l0 (Hole.ValHole.prepend δ₀ vh') hupd
        have hout := Val.outerLoanShr?_of_update_prepend hz_upd
        cases z with
        | loanShr ℓ' u' =>
          simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
          exact ⟨h_l, u', State.lookup_of_update hΩ_upd⟩
        | _ => simp [Val.outerLoanShr?] at hout
    · have hdisj : h_t.Disjoint h_l := ⟨hp, hp'⟩
      exact ⟨h_l, u₀, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l0]⟩

theorem State.exists_loanShr_of_updateAbsVals_clearValue
    {Ω : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [v] ++ suf)
    {h_r : Hole} {ℓ : Loan} {w : Val}
    (hloan_r : (Ω.updateAbsVals A.absId (pre ++ suf)).lookup h_r = some (.loanShr ℓ w)) :
    ∃ h_l, Ω.lookup h_l = some (.loanShr ℓ w) := by
  rcases State.decompose_lookup hloan_r with ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId, idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · have hroot : Ω.lookup (.id id) = some v₀ := hid
    exact ⟨(Hole.id id).append vh, by rw [State.lookup_append hroot vh, hsub]⟩
  · by_cases heq : absId = A.absId
    · subst heq
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq; subst hEq
      have hmem' : v₀ ∈ pre ++ suf := List.mem_of_getElem? hget
      have hmem : v₀ ∈ A.vals := by
        rw [hvals]
        simp only [List.mem_append] at hmem' ⊢
        rcases hmem' with h | h <;> simp [h]
      exact State.exists_lookup_of_mem_abs hA hmem hsub
    · rw [State.findAbs?_updateAbsVals_ne Ω heq] at hfind
      have hroot : Ω.lookup (.abs absId idx) = some v₀ := by simp [State.lookup, hfind, hget]
      exact ⟨(Hole.abs absId idx).append vh, by rw [State.lookup_append hroot vh, hsub]⟩

end LeanDev.LLBCSharp
