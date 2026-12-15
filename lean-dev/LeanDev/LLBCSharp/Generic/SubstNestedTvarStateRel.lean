import LeanDev.LLBCSharp.Generic.SubstNestedTvarInvs

/-!
# 2-Tier Nested `&mut` in `T` — `StateRelGen` Lowering (`Generic/SubstNestedTvarStateRel.lean`)

`StateRelGen.validNested2`, `stateRelValidNested2Bool`, `synthStateRelGenITreeNested2`,
`stateRelGen_preserves_invariants_n2`, and `stateRelGen_substNested2`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree

section Nested2StateRel

private theorem validSubstLoan_nested2_of_substSymBAt {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    (hinj : Function.Injective outerLoanOf) {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {h : GHole} {σ_old : LLBCSharp.SymId} {α : TyVar}
    {ρ_out ρ_in : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (hvs : ValidAbsShapeNested2 tps Ω)
    (hlook : Ω.lookupHole? h = some (.symB σ_old (.tvar α))) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot (.tvar α))).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = .tvar α ∧ ∀ r ∈ p.regions, r ∈ (GTy.tvar α).allRegionsGen tps)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hτs : LLBCSharp.toSymbolicTy (θ α) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (hed : τ_in.allRegions.eraseDups = [ρ_in])
    (hhasLoan : (Ω.abs.any fun A => A.isImplicit && A.projs.any fun p =>
      match p with | .projLoans σ _ _ => σ == σ_old | _ => false) = true)
    (hnoBor : (Ω.abs.all fun A => !A.isImplicit || A.projs.all fun p =>
      match p with | .projBorrows σ _ _ => σ != σ_old | _ => true) = true) :
    (substGStateNested2 outerLoanOf tps θ Ω).ValidSubstLoan (outerLoanOf σ_old) := by
  obtain ⟨id₀, vh, v₀, v₀_bot, rfl, hid₀, hvh, hvh_upd, hbot_ns, hbot_nl, hother, habs_ns⟩ :=
    gState_unpack_substSymBAt_n2 hlook hnotInAbs hunique hdisj
  obtain ⟨_, hcb_v₀, _⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_old σ_old hvh hvh_upd hbot_ns hbot_nl
  let Ω_c := substGStateNested2 outerLoanOf tps θ Ω
  have hcm : Ω_c.containsLoanMut (outerLoanOf σ_old) := by
    rw [List.any_eq_true] at hhasLoan
    obtain ⟨A, hA, hA_pr⟩ := hhasLoan
    simp only [Bool.and_eq_true, List.any_eq_true] at hA_pr
    rcases hA_pr with ⟨himp, p, hp, hpσ⟩
    have hAs := hvs.2.2 A hA; simp only [himp, ↓reduceIte] at hAs
    rcases hAs with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, hregs, hps⟩
    cases p with
    | projLoans σ τp Rp =>
      simp only [beq_iff_eq] at hpσ; subst hpσ
      have hcs : (GAbsProj.projLoans σ τp Rp).containsSym σ = true := by simp [GAbsProj.containsSym]
      have hpty := (hprojsTy A hA _ hp hcs).2.1
      rw [(hps _ hp).1] at hpty; cases hpty
      have hfind := find?_implicit_unique_n2 hvs.2.1 htp hnb hreg
      have hmem_out : LLBCSharp.RegionAbs.mk (nestedTvarAbsId A.absId 0) [ρ_out]
          (A.projs.flatMap (nested2OuterVal outerLoanOf τ_in)) [] []
          [(nestedTvarAbsId A.absId 1, [])] A.noPureShr ∈ Ω_c.abs := by
        dsimp only [Ω_c, substGStateNested2]; rw [List.mem_flatMap]
        refine ⟨A, hA, ?_⟩
        simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor, hed]
      have hmem_lm : LLBCSharp.Val.loanMut (outerLoanOf σ) τ_in ∈
          A.projs.flatMap (nested2OuterVal outerLoanOf τ_in) := by
        rw [List.mem_flatMap]; refine ⟨.projLoans σ τp Rp, hp, ?_⟩; simp [nested2OuterVal]
      simp only [LLBCSharp.State.containsLoanMut, LLBCSharp.RegionAbs.containsLoanMut]
      exact .inr ⟨_, hmem_out, List.any_eq_true.mpr ⟨_, hmem_lm, by simp [LLBCSharp.Val.containsLoanMut]⟩⟩
    | _ => cases hpσ
  have hno_abs_bor : ∀ Ac ∈ Ω_c.abs, ∀ v ∈ Ac.vals,
      v.containsBorrowMut (outerLoanOf σ_old) = false := by
    intro Ac hAc v hv
    dsimp only [Ω_c, substGStateNested2] at hAc
    rw [List.mem_flatMap] at hAc; obtain ⟨A, hA, hAc'⟩ := hAc
    by_cases himp : A.isImplicit = true
    · simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hnoBor
      have hA_pr := hnoBor A hA
      simp only [himp, Bool.true_eq_false, false_or] at hA_pr
      have hAs := hvs.2.2 A hA; simp only [himp, ↓reduceIte] at hAs
      rcases hAs with ⟨_, _, _, tp, _, r_tp, hnb, hreg, hregs, _⟩
      simp only [substGRegionAbsListNested2, himp, ↓reduceIte, hregs] at hAc'
      cases hfind : tps.find? _ with
      | none => rw [hfind] at hAc'; cases hAc'
      | some tp' =>
        rw [hfind] at hAc'; dsimp only at hAc'
        cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
        | refMut ρ_out' τ_in' =>
          rw [hτs'] at hAc'; dsimp only at hAc'
          split at hAc'
          · cases hed' : τ_in'.allRegions.eraseDups with
            | nil => rw [hed'] at hAc'; cases hAc'
            | cons ρ_in' rest =>
              cases rest with
              | cons _ _ => rw [hed'] at hAc'; cases hAc'
              | nil =>
                rw [hed'] at hAc'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hAc'
                rcases hAc' with rfl | rfl | rfl
                · dsimp only at hv; rw [List.mem_flatMap] at hv
                  obtain ⟨q, hq, hvq⟩ := hv
                  have hne_q := hA_pr q hq
                  cases q with
                  | projBorrows σ _ _ =>
                    have hne : σ ≠ σ_old := by simpa [bne_iff_ne] using hne_q
                    have hneℓ : (outerLoanOf σ == outerLoanOf σ_old) = false :=
                      beq_false_of_ne (fun h => hne (hinj h))
                    simp [nested2OuterVal] at hvq; subst hvq
                    simp [LLBCSharp.Val.containsBorrowMut, beq_false_of_ne (fun h => hne (hinj h.symm)),
                      LLBCSharp.Val.containsBorrowMut]
                  | projLoans _ _ _ =>
                    simp [nested2OuterVal] at hvq; subst hvq; rfl
                  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                    simp [nested2OuterVal] at hvq
                · cases hv
                · cases hv
          · cases hAc'
        | _ => rw [hτs'] at hAc'; cases hAc'
    · simp only [substGRegionAbsListNested2, himp, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hAc'
      subst hAc'; dsimp only at hv; rw [List.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old w
        (habs_ns A hA w hw).2 (habs_ns A hA w hw).1
  have habs_cnt_zero : Ω_c.absCountBorrowMut (outerLoanOf σ_old) = 0 := by
    simp only [LLBCSharp.State.absCountBorrowMut]
    rw [list_sum_eq_zero_iff_n2]
    intro n hn; rw [List.mem_map] at hn; obtain ⟨Ac, hAc, rfl⟩ := hn
    simp only [LLBCSharp.RegionAbs.countBorrowMut]
    rw [list_sum_eq_zero_iff_n2]
    intro m hm; rw [List.mem_map] at hm; obtain ⟨v, hv, rfl⟩ := hm
    exact LLBCSharp.Val.countBorrowMut_eq_zero_of_containsBorrowMut_false (hno_abs_bor Ac hAc v hv)
  have hAtMost : Ω_c.AtMostOneBorrowMut (outerLoanOf σ_old) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro id' vc hlk'
      rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hlk'
      obtain ⟨w, hlk_g, rfl⟩ := hlk'
      by_cases heq : id' = id₀
      · subst heq; rw [hid₀] at hlk_g; cases hlk_g; exact hcb_v₀
      · have hz := LLBCSharp.Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
          (substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old w
            (hother id' w heq hlk_g).2 (hother id' w heq hlk_g).1)
        omega
    · intro id₁ id₂ vc₁ vc₂ hne hlk₁ hlk₂ hcb₁
      rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hlk₁ hlk₂
      obtain ⟨w₁, hlk₁_g, rfl⟩ := hlk₁; obtain ⟨w₂, hlk₂_g, rfl⟩ := hlk₂
      by_cases heq₁ : id₁ = id₀
      · subst heq₁
        exact substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old w₂
          (hother id₂ w₂ hne.symm hlk₂_g).2 (hother id₂ w₂ hne.symm hlk₂_g).1
      · have hcb_f := substGValNested2_containsBorrowMut_false outerLoanOf hinj θ σ_old w₁
          (hother id₁ w₁ heq₁ hlk₁_g).2 (hother id₁ w₁ heq₁ hlk₁_g).1
        rw [hcb_f] at hcb₁; cases hcb₁
    · omega
    · rintro ⟨_, hge⟩; omega
  have hno_lshr : ¬ Ω_c.containsLoanShr (outerLoanOf σ_old) := by
    rintro (⟨id', vc, hlk', hls⟩ | ⟨Ac, hAc, hAls⟩)
    · rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hlk'
      obtain ⟨w, hlk_g, rfl⟩ := hlk'
      have hnl : w.containsLoan (outerLoanOf σ_old) = false := by
        cases hcl : w.containsLoan (outerLoanOf σ_old) with
        | false => rfl
        | true =>
          exfalso
          exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
            simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
            exact .inl ⟨id', w, mem_of_lookup_eq_some_n2 Ω.env hlk_g, hcl⟩))
      have hfalse := substGValNested2_containsLoanShr_false outerLoanOf θ (outerLoanOf σ_old) w hnl
      rw [hfalse] at hls; cases hls
    · dsimp only [Ω_c, substGStateNested2] at hAc
      rw [List.mem_flatMap] at hAc; obtain ⟨A, hA, hAc'⟩ := hAc
      by_cases himp : A.isImplicit = true
      · simp only [substGRegionAbsListNested2, himp, ↓reduceIte] at hAc'
        cases hregs : A.regions with
        | nil => rw [hregs] at hAc'; cases hAc'
        | cons r rest =>
          cases rest with
          | cons _ _ => rw [hregs] at hAc'; cases hAc'
          | nil =>
            rw [hregs] at hAc'; dsimp only at hAc'
            cases hfind : tps.find? (fun tp => !tp.noBorrows && tp.implicitRegion == some r) with
            | none => rw [hfind] at hAc'; cases hAc'
            | some tp' =>
              rw [hfind] at hAc'; dsimp only at hAc'
              cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
              | refMut _ τ_in' =>
                rw [hτs'] at hAc'; dsimp only at hAc'
                split at hAc'
                · cases hed' : τ_in'.allRegions.eraseDups with
                  | nil => rw [hed'] at hAc'; cases hAc'
                  | cons _ rest' =>
                    cases rest' with
                    | cons _ _ => rw [hed'] at hAc'; cases hAc'
                    | nil =>
                      rw [hed'] at hAc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hAc'
                      rcases hAc' with rfl | rfl | rfl
                      · simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_eq_true] at hAls
                        obtain ⟨v, hv, hvs⟩ := hAls; rw [List.mem_flatMap] at hv; obtain ⟨q, _, hqv⟩ := hv
                        cases q <;> simp [nested2OuterVal] at hqv <;> subst hqv <;> simp [LLBCSharp.Val.containsLoanShr] at hvs
                      · simp [LLBCSharp.RegionAbs.containsLoanShr] at hAls
                      · simp [LLBCSharp.RegionAbs.containsLoanShr] at hAls
                · cases hAc'
              | _ => rw [hτs'] at hAc'; cases hAc'
      · simp only [substGRegionAbsListNested2, himp, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hAc'
        subst hAc'; simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_eq_true] at hAls
        obtain ⟨vc, hvc, hvs⟩ := hAls; rw [List.mem_map] at hvc; obtain ⟨w, hw, rfl⟩ := hvc
        have hnl : w.containsLoan (outerLoanOf σ_old) = false := by
          cases hcl : w.containsLoan (outerLoanOf σ_old) with
          | false => rfl
          | true =>
            exfalso
            exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
              simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨A, hA, by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inl ⟨w, hw, hcl⟩⟩))
        have hfalse := substGValNested2_containsLoanShr_false outerLoanOf θ (outerLoanOf σ_old) w hnl
        rw [hfalse] at hvs; cases hvs
  have hno_bsr : ¬ Ω_c.containsBorrowShrRes (outerLoanOf σ_old) := by
    rintro (⟨id', vc, hlk', hbs⟩ | ⟨Ac, hAc, hAbs⟩)
    · rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hlk'
      obtain ⟨w, hlk_g, rfl⟩ := hlk'
      have hnl : w.containsLoan (outerLoanOf σ_old) = false := by
        cases hcl : w.containsLoan (outerLoanOf σ_old) with
        | false => rfl
        | true =>
          exfalso
          exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
            simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
            exact .inl ⟨id', w, mem_of_lookup_eq_some_n2 Ω.env hlk_g, hcl⟩))
      have hfalse := substGValNested2_containsBorrowShrRes_false_of_noLoan outerLoanOf θ (outerLoanOf σ_old) w hnl
      rw [hfalse] at hbs; cases hbs
    · dsimp only [Ω_c, substGStateNested2] at hAc
      rw [List.mem_flatMap] at hAc; obtain ⟨A, hA, hAc'⟩ := hAc
      by_cases himp : A.isImplicit = true
      · simp only [substGRegionAbsListNested2, himp, ↓reduceIte] at hAc'
        cases hregs : A.regions with
        | nil => rw [hregs] at hAc'; cases hAc'
        | cons r rest =>
          cases rest with
          | cons _ _ => rw [hregs] at hAc'; cases hAc'
          | nil =>
            rw [hregs] at hAc'; dsimp only at hAc'
            cases hfind : tps.find? (fun tp => !tp.noBorrows && tp.implicitRegion == some r) with
            | none => rw [hfind] at hAc'; cases hAc'
            | some tp' =>
              rw [hfind] at hAc'; dsimp only at hAc'
              cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
              | refMut _ τ_in' =>
                rw [hτs'] at hAc'; dsimp only at hAc'
                split at hAc'
                · cases hed' : τ_in'.allRegions.eraseDups with
                  | nil => rw [hed'] at hAc'; cases hAc'
                  | cons _ rest' =>
                    cases rest' with
                    | cons _ _ => rw [hed'] at hAc'; cases hAc'
                    | nil =>
                      rw [hed'] at hAc'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hAc'
                      rcases hAc' with rfl | rfl | rfl
                      · simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAbs
                        obtain ⟨v, hv, hvs⟩ := hAbs; rw [List.mem_flatMap] at hv; obtain ⟨q, _, hqv⟩ := hv
                        cases q <;> simp [nested2OuterVal] at hqv <;> subst hqv <;> simp [LLBCSharp.Val.containsBorrowShrRes] at hvs
                      · simp [LLBCSharp.RegionAbs.containsBorrowShrRes] at hAbs
                      · simp [LLBCSharp.RegionAbs.containsBorrowShrRes] at hAbs
                · cases hAc'
              | _ => rw [hτs'] at hAc'; cases hAc'
      · simp only [substGRegionAbsListNested2, himp, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hAc'
        subst hAc'; simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAbs
        obtain ⟨vc, hvc, hvs⟩ := hAbs; rw [List.mem_map] at hvc; obtain ⟨w, hw, rfl⟩ := hvc
        have hnl : w.containsLoan (outerLoanOf σ_old) = false := by
          cases hcl : w.containsLoan (outerLoanOf σ_old) with
          | false => rfl
          | true =>
            exfalso
            exact absurd rfl (hdisj σ_old (outerLoanOf σ_old) (by
              simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨A, hA, by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inl ⟨w, hw, hcl⟩⟩))
        have hfalse := substGValNested2_containsBorrowShrRes_false_of_noLoan outerLoanOf θ (outerLoanOf σ_old) w hnl
        rw [hfalse] at hvs; cases hvs
  exact .inl ⟨hcm, hAtMost, hno_lshr, hno_bsr⟩

private theorem list_map_eq_self_top {α : Type _} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp [h x List.mem_cons_self, list_map_eq_self_top (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem substGStateNested2_updateAbsProjs_explicit (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    {A : GRegionAbs} (hA : Ω.lookupAbs? aid = some A) (hexp : A.isImplicit = false)
    (huniq : Ω.UniqueAbsAt aid) (projs' : List GAbsProj) :
    substGStateNested2 outerLoanOf tps θ (Ω.updateAbsProjs aid projs') =
      (substGStateNested2 outerLoanOf tps θ Ω).updateAbsProjs (nestedTvarAbsId aid 0)
        (projs'.filterMap (substGAbsProj? tps θ)) := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateNested2, GState.updateAbsProjs, LLBCSharp.State.updateAbsProjs]
    simp only [GState.lookupAbs?] at hA; simp only [GState.UniqueAbsAt] at huniq
    have hsub : ∀ xs : List GRegionAbs,
        xs.find? (fun x => x.absId == aid) = some A →
        (xs.filter (fun x => x.absId == aid)).length ≤ 1 →
        (xs.map (fun B => if B.absId == aid then { B with projs := projs' } else B)).flatMap
            (substGRegionAbsListNested2 outerLoanOf tps θ) =
          (xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).map fun Bc =>
            if Bc.absId == nestedTvarAbsId aid 0 then
              { Bc with projs := projs'.filterMap (substGAbsProj? tps θ) }
            else Bc := by
      intro xs hf hu
      induction xs with
      | nil => cases hf
      | cons B Bs ih =>
        simp only [List.find?] at hf
        by_cases hBid : B.absId == aid
        · rw [hBid] at hf; cases hf
          simp only [List.filter_cons, hBid, ↓reduceIte, List.length_cons,
            Nat.succ_le_succ_iff, Nat.le_zero_eq, List.length_eq_zero_iff,
            List.filter_eq_nil_iff] at hu
          have hAid : A.absId = aid := beq_iff_eq.mp hBid
          have hhead :
              (substGRegionAbsListNested2 outerLoanOf tps θ { A with projs := projs' }) =
                (substGRegionAbsListNested2 outerLoanOf tps θ A).map fun Bc =>
                  if Bc.absId == nestedTvarAbsId aid 0 then
                    { Bc with projs := projs'.filterMap (substGAbsProj? tps θ) }
                  else Bc := by
            simp [substGRegionAbsListNested2, hexp, hAid]
          have htail1 : (Bs.map (fun B => if B.absId == aid then { B with projs := projs' } else B)) = Bs :=
            list_map_eq_self_top fun C hC => by
              have hne : (C.absId == aid) = false := Bool.eq_false_iff.mpr (hu C hC)
              simp [hne]
          have htail2 :
              ((Bs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).map fun Bc =>
                if Bc.absId == nestedTvarAbsId aid 0 then
                  { Bc with projs := projs'.filterMap (substGAbsProj? tps θ) }
                else Bc) =
              Bs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ) :=
            list_map_eq_self_top fun Bc hBc => by
              rw [List.mem_flatMap] at hBc; obtain ⟨C, hC, hCc⟩ := hBc
              obtain ⟨k, hk, hkid⟩ := substGRegionAbsListNested2_mem_absId outerLoanOf tps θ C hCc
              have hne : Bc.absId ≠ nestedTvarAbsId aid 0 := by
                rw [hkid]; intro heq
                exact hu C hC (beq_iff_eq.mpr (nestedTvarAbsId_inj hk (by omega) heq).1)
              simp [beq_false_of_ne hne]
          simp only [List.map_cons, List.flatMap_cons, List.map_append, hBid, ↓reduceIte,
            htail1, htail2, hhead]
        · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
          rw [hBf] at hf; dsimp only at hf
          simp only [List.filter_cons, hBf, Bool.false_eq_true, ↓reduceIte] at hu
          have hB_map :
              ((substGRegionAbsListNested2 outerLoanOf tps θ B).map fun Bc =>
                if Bc.absId == nestedTvarAbsId aid 0 then
                  { Bc with projs := projs'.filterMap (substGAbsProj? tps θ) }
                else Bc) =
              substGRegionAbsListNested2 outerLoanOf tps θ B :=
            list_map_eq_self_top fun Bc hBc => by
              obtain ⟨k, hk, hkid⟩ := substGRegionAbsListNested2_mem_absId outerLoanOf tps θ B hBc
              have hne : Bc.absId ≠ nestedTvarAbsId aid 0 := by
                rw [hkid]; intro heq
                exact hBid (beq_iff_eq.mpr (nestedTvarAbsId_inj hk (by omega) heq).1)
              simp [beq_false_of_ne hne]
          simp only [List.map_cons, List.flatMap_cons, List.map_append, hBf, Bool.false_eq_true,
            ↓reduceIte, hB_map, ih hf hu]
    exact hsub Ω.abs hA huniq

private theorem substGRegionAbsListNested2_implicit_erased_updateProjs
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {A : GRegionAbs} (himp : A.isImplicit = true)
    (her : substGRegionAbsListNested2 outerLoanOf tps θ A = []) (projs' : List GAbsProj) :
    substGRegionAbsListNested2 outerLoanOf tps θ { A with projs := projs' } = [] := by
  dsimp only [substGRegionAbsListNested2] at her ⊢
  simp only [himp, ↓reduceIte] at her ⊢
  cases hreg : A.regions with
  | nil => simp
  | cons r rs =>
    cases rs with
    | cons _ _ => simp
    | nil =>
      rw [hreg] at her; dsimp only at her ⊢
      cases hfind : tps.find? (fun tp => !tp.noBorrows && tp.implicitRegion == some r) with
      | none => rfl
      | some tp =>
        rw [hfind] at her; dsimp only at her ⊢
        cases hτ : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut _ τ_in =>
          rw [hτ] at her; dsimp only at her ⊢
          by_cases hb : τ_in.hasBorrows
          · simp only [hb, ↓reduceIte] at her ⊢
            cases hed : τ_in.allRegions.eraseDups with
            | nil => rfl
            | cons ρ rest =>
              cases rest with
              | nil => rw [hed] at her; cases her
              | cons _ _ => rfl
          · simp [hb]
        | _ => rfl

private theorem substGStateNested2_updateAbsProjs_implicit_erased
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (himp : A.isImplicit = true)
    (her : substGRegionAbsListNested2 outerLoanOf tps θ A = [])
    (huniq : Ω.UniqueAbsAt aid) (projs' : List GAbsProj) :
    substGStateNested2 outerLoanOf tps θ (Ω.updateAbsProjs aid projs') =
      substGStateNested2 outerLoanOf tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateNested2, GState.updateAbsProjs]
    simp only [GState.lookupAbs?] at hA; simp only [GState.UniqueAbsAt] at huniq
    have hsub : ∀ xs : List GRegionAbs,
        xs.find? (fun x => x.absId == aid) = some A →
        (xs.filter (fun x => x.absId == aid)).length ≤ 1 →
        (xs.map (fun B => if B.absId == aid then { B with projs := projs' } else B)).flatMap
            (substGRegionAbsListNested2 outerLoanOf tps θ) =
          xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ) := by
      intro xs hf hu
      induction xs with
      | nil => cases hf
      | cons B Bs ih =>
        simp only [List.find?] at hf
        by_cases hBid : B.absId == aid
        · rw [hBid] at hf; cases hf
          simp only [List.filter_cons, hBid, ↓reduceIte, List.length_cons,
            Nat.succ_le_succ_iff, Nat.le_zero_eq, List.length_eq_zero_iff,
            List.filter_eq_nil_iff] at hu
          have htail : (Bs.map (fun B => if B.absId == aid then { B with projs := projs' } else B)) = Bs :=
            list_map_eq_self_top fun C hC => by simp [Bool.eq_false_iff.mpr (hu C hC)]
          simp only [List.map_cons, List.flatMap_cons, hBid, ↓reduceIte, htail, her,
            substGRegionAbsListNested2_implicit_erased_updateProjs outerLoanOf tps θ himp her projs']
        · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
          rw [hBf] at hf; dsimp only at hf
          simp only [List.filter_cons, hBf, Bool.false_eq_true, ↓reduceIte] at hu
          simp only [List.map_cons, List.flatMap_cons, hBf, Bool.false_eq_true, ↓reduceIte, ih hf hu]
    exact hsub Ω.abs hA huniq

private theorem substGStateNested2_updateAbsProjs_implicit_nested2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (hvs : ValidAbsShapeNested2 tps Ω)
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {tp : TyParamDecl} {r_tp ρ_out ρ_in : LLBC.RegionVar}
    {τ_in : LLBCSharp.Ty} (hA : Ω.lookupAbs? aid = some A) (himp : A.isImplicit = true)
    (huniq : Ω.UniqueAbsAt aid)
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
    (hAreg : A.regions = [r_tp])
    (hτs : LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (hed : τ_in.allRegions.eraseDups = [ρ_in])
    (projs' : List GAbsProj) :
    substGStateNested2 outerLoanOf tps θ (Ω.updateAbsProjs aid projs') =
      (((substGStateNested2 outerLoanOf tps θ Ω).updateAbsVals (nestedTvarAbsId aid 0)
          (projs'.flatMap (nested2OuterVal outerLoanOf τ_in))).updateAbsProjs (nestedTvarAbsId aid 1)
        (projs'.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in))).updateAbsProjs (nestedTvarAbsId aid 2)
        (projs'.flatMap (nested2MainProj τ_in ρ_in)) := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateNested2, GState.updateAbsProjs,
      LLBCSharp.State.updateAbsVals, LLBCSharp.State.updateAbsProjs]
    simp only [GState.lookupAbs?] at hA; simp only [GState.UniqueAbsAt] at huniq
    have hfind := find?_implicit_unique_n2 hvs.2.1 htp hnb hreg
    let f₀ : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Bc =>
      if Bc.absId == nestedTvarAbsId aid 0 then
        { Bc with vals := projs'.flatMap (nested2OuterVal outerLoanOf τ_in) } else Bc
    let f₁ : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Bc =>
      if Bc.absId == nestedTvarAbsId aid 1 then
        { Bc with projs := projs'.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in) } else Bc
    let f₂ : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun Bc =>
      if Bc.absId == nestedTvarAbsId aid 2 then
        { Bc with projs := projs'.flatMap (nested2MainProj τ_in ρ_in) } else Bc
    change _ = (((Ω.abs.flatMap _).map f₀).map f₁).map f₂
    rw [List.map_map, List.map_map]
    have hsub : ∀ xs : List GRegionAbs,
        xs.find? (fun x => x.absId == aid) = some A →
        (xs.filter (fun x => x.absId == aid)).length ≤ 1 →
        (xs.map (fun B => if B.absId == aid then { B with projs := projs' } else B)).flatMap
            (substGRegionAbsListNested2 outerLoanOf tps θ) =
          (xs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).map (f₂ ∘ f₁ ∘ f₀) := by
      intro xs hf hu
      induction xs with
      | nil => cases hf
      | cons B Bs ih =>
        simp only [List.find?] at hf
        by_cases hBid : B.absId == aid
        · rw [hBid] at hf; cases hf
          simp only [List.filter_cons, hBid, ↓reduceIte, List.length_cons,
            Nat.succ_le_succ_iff, Nat.le_zero_eq, List.length_eq_zero_iff,
            List.filter_eq_nil_iff] at hu
          have hAid : A.absId = aid := beq_iff_eq.mp hBid
          have hne01 : (nestedTvarAbsId aid 0 == nestedTvarAbsId aid 1) = false :=
            beq_false_of_ne (fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega)
          have hne02 : (nestedTvarAbsId aid 0 == nestedTvarAbsId aid 2) = false :=
            beq_false_of_ne (fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega)
          have hne10 : (nestedTvarAbsId aid 1 == nestedTvarAbsId aid 0) = false :=
            beq_false_of_ne (fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega)
          have hne12 : (nestedTvarAbsId aid 1 == nestedTvarAbsId aid 2) = false :=
            beq_false_of_ne (fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega)
          have hne20 : (nestedTvarAbsId aid 2 == nestedTvarAbsId aid 0) = false :=
            beq_false_of_ne (fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega)
          have hne21 : (nestedTvarAbsId aid 2 == nestedTvarAbsId aid 1) = false :=
            beq_false_of_ne (fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega)
          have hhead :
              substGRegionAbsListNested2 outerLoanOf tps θ { A with projs := projs' } =
                (substGRegionAbsListNested2 outerLoanOf tps θ A).map (f₂ ∘ f₁ ∘ f₀) := by
            simp only [substGRegionAbsListNested2, himp, ↓reduceIte, hAreg, hfind, hτs, hbor, hed, hAid,
              List.map_cons, List.map_nil, Function.comp_def, f₀, f₁, f₂,
              beq_self_eq_true, hne01, hne02, hne10, hne12, hne20, hne21, Bool.false_eq_true]
          have htail1 : (Bs.map (fun B => if B.absId == aid then { B with projs := projs' } else B)) = Bs :=
            list_map_eq_self_top fun C hC => by simp [Bool.eq_false_iff.mpr (hu C hC)]
          have htail2 :
              ((Bs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ)).map (f₂ ∘ f₁ ∘ f₀)) =
                Bs.flatMap (substGRegionAbsListNested2 outerLoanOf tps θ) :=
            list_map_eq_self_top fun Bc hBc => by
              rw [List.mem_flatMap] at hBc; obtain ⟨C, hC, hCc⟩ := hBc
              obtain ⟨k, hk, hkid⟩ := substGRegionAbsListNested2_mem_absId outerLoanOf tps θ C hCc
              have hne : ∀ m < 3, (Bc.absId == nestedTvarAbsId aid m) = false := fun m hm =>
                beq_false_of_ne (by rw [hkid]; intro heq; exact hu C hC (beq_iff_eq.mpr (nestedTvarAbsId_inj hk hm heq).1))
              simp only [Function.comp_def, f₀, f₁, f₂, hne 0 (by omega), hne 1 (by omega),
                hne 2 (by omega), Bool.false_eq_true, ↓reduceIte]
          simp only [List.map_cons, List.flatMap_cons, List.map_append, hBid, ↓reduceIte,
            htail1, htail2, hhead]
        · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
          rw [hBf] at hf; dsimp only at hf
          simp only [List.filter_cons, hBf, Bool.false_eq_true, ↓reduceIte] at hu
          have hB_map :
              ((substGRegionAbsListNested2 outerLoanOf tps θ B).map (f₂ ∘ f₁ ∘ f₀)) =
                substGRegionAbsListNested2 outerLoanOf tps θ B :=
            list_map_eq_self_top fun Bc hBc => by
              obtain ⟨k, hk, hkid⟩ := substGRegionAbsListNested2_mem_absId outerLoanOf tps θ B hBc
              have hne : ∀ m < 3, (Bc.absId == nestedTvarAbsId aid m) = false := fun m hm =>
                beq_false_of_ne (by rw [hkid]; intro heq; exact hBid (beq_iff_eq.mpr (nestedTvarAbsId_inj hk hm heq).1))
              simp only [Function.comp_def, f₀, f₁, f₂, hne 0 (by omega), hne 1 (by omega),
                hne 2 (by omega), Bool.false_eq_true, ↓reduceIte]
          simp only [List.map_cons, List.flatMap_cons, List.map_append, hBf, Bool.false_eq_true,
            ↓reduceIte, hB_map, ih hf hu]
    exact hsub Ω.abs hA huniq

private theorem pipe_pendingProjLoansData_nodup {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    (hinj : Function.Injective outerLoanOf) {ps : List GAbsProj} {τ_in : LLBCSharp.Ty}
    {ρ_in : LLBC.RegionVar} {dty : LLBC.DataTy}
    (hgb : LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some dty)
    (hnd : (ps.filterMap GAbsProj.projBorrowsSym?).Nodup)
    {aid : LLBCSharp.AbsId} {w : List LLBCSharp.AbsId} {e : List (LLBCSharp.AbsId × List LLBC.DataTy)}
    {b : Bool} :
    ({ absId := aid, regions := [ρ_in], vals := [],
       projs := ps.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in),
       waitsOn := w, edgeOutTys := e, noPureShr := b : LLBCSharp.RegionAbs }.pendingProjLoansData).Nodup := by
  dsimp only [LLBCSharp.RegionAbs.pendingProjLoansData]
  have h_none_pl : ∀ ℓ' τ' R',
      LLBCSharp.AbsProj.pendingProjLoansSlotData? (.pendingProjBorrows ℓ' τ' R') = none := fun _ _ _ => rfl
  have h_pb_pl : ∀ σ' τ' R', GAbsProj.projBorrowsSym? (.projLoans σ' τ' R') = none := fun _ _ _ => rfl
  have h_pb_ppl : ∀ ℓ' τ' R', GAbsProj.projBorrowsSym? (.pendingProjLoans ℓ' τ' R') = none := fun _ _ _ => rfl
  have h_pb_ppb : ∀ ℓ' τ' R', GAbsProj.projBorrowsSym? (.pendingProjBorrows ℓ' τ' R') = none := fun _ _ _ => rfl
  have hmap : ∀ (xs : List GAbsProj),
      ((xs.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in)).filterMap
          LLBCSharp.AbsProj.pendingProjLoansSlotData?).map Prod.fst =
        (xs.filterMap GAbsProj.projBorrowsSym?).map (fun σ => LLBCSharp.SlotKey.pending (outerLoanOf σ) [ρ_in]) := by
    intro xs; induction xs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | projBorrows σ _ _ =>
        simp [nested2PipeProj, GAbsProj.projBorrowsSym?, List.flatMap_cons,
          LLBCSharp.AbsProj.pendingProjLoansSlotData?, hgb, ih]
      | projLoans _ _ _ =>
        simp [nested2PipeProj, h_pb_pl, List.flatMap_cons, h_none_pl, ih]
      | pendingProjLoans _ _ _ =>
        simp [nested2PipeProj, h_pb_ppl, ih]
      | pendingProjBorrows _ _ _ =>
        simp [nested2PipeProj, h_pb_ppb, ih]
  refine list_nodup_of_map_n2 Prod.fst ?_
  rw [hmap ps]
  exact hnd.map (f := fun σ => LLBCSharp.SlotKey.pending (outerLoanOf σ) [ρ_in])
    (fun a b hne heq => hne (hinj (LLBCSharp.SlotKey.pending.inj heq).1))

private theorem pipe_pendingProjBorrowsData_nodup {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    (hinj : Function.Injective outerLoanOf) {ps : List GAbsProj} {τ_in : LLBCSharp.Ty}
    {ρ_in : LLBC.RegionVar} {dty : LLBC.DataTy}
    (hgb : LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some dty)
    (hnd : (ps.filterMap GAbsProj.projLoansSym?).Nodup)
    {aid : LLBCSharp.AbsId} {w : List LLBCSharp.AbsId} {e : List (LLBCSharp.AbsId × List LLBC.DataTy)}
    {b : Bool} :
    ({ absId := aid, regions := [ρ_in], vals := [],
       projs := ps.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in),
       waitsOn := w, edgeOutTys := e, noPureShr := b : LLBCSharp.RegionAbs }.pendingProjBorrowsData).Nodup := by
  dsimp only [LLBCSharp.RegionAbs.pendingProjBorrowsData]
  have h_none_pb : ∀ ℓ' τ' R',
      LLBCSharp.AbsProj.pendingProjBorrowsSlotData? (.pendingProjLoans ℓ' τ' R') = none := fun _ _ _ => rfl
  have h_pl_pb : ∀ σ' τ' R', GAbsProj.projLoansSym? (.projBorrows σ' τ' R') = none := fun _ _ _ => rfl
  have h_pl_ppl : ∀ ℓ' τ' R', GAbsProj.projLoansSym? (.pendingProjLoans ℓ' τ' R') = none := fun _ _ _ => rfl
  have h_pl_ppb : ∀ ℓ' τ' R', GAbsProj.projLoansSym? (.pendingProjBorrows ℓ' τ' R') = none := fun _ _ _ => rfl
  have hmap : ∀ (xs : List GAbsProj),
      ((xs.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in)).filterMap
          LLBCSharp.AbsProj.pendingProjBorrowsSlotData?).map Prod.fst =
        (xs.filterMap GAbsProj.projLoansSym?).map (fun σ => LLBCSharp.SlotKey.pending (outerLoanOf σ) [ρ_in]) := by
    intro xs; induction xs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | projLoans σ _ _ =>
        simp [nested2PipeProj, GAbsProj.projLoansSym?, List.flatMap_cons,
          LLBCSharp.AbsProj.pendingProjBorrowsSlotData?, hgb, ih]
      | projBorrows _ _ _ =>
        simp [nested2PipeProj, h_pl_pb, List.flatMap_cons, h_none_pb, ih]
      | pendingProjLoans _ _ _ =>
        simp [nested2PipeProj, h_pl_ppl, ih]
      | pendingProjBorrows _ _ _ =>
        simp [nested2PipeProj, h_pl_ppb, ih]
  refine list_nodup_of_map_n2 Prod.fst ?_
  rw [hmap ps]
  exact hnd.map (f := fun σ => LLBCSharp.SlotKey.pending (outerLoanOf σ) [ρ_in])
    (fun a b hne heq => hne (hinj (LLBCSharp.SlotKey.pending.inj heq).1))

private theorem main_no_pending_projs {ps : List GAbsProj} {τ_in : LLBCSharp.Ty} {ρ_in : LLBC.RegionVar}
    {aid : LLBCSharp.AbsId} {w : List LLBCSharp.AbsId} {e : List (LLBCSharp.AbsId × List LLBC.DataTy)}
    {b : Bool} :
    ({ absId := aid, regions := [ρ_in], vals := [],
       projs := ps.flatMap (nested2MainProj τ_in ρ_in),
       waitsOn := w, edgeOutTys := e, noPureShr := b : LLBCSharp.RegionAbs }.pendingProjLoansData = [] ∧
     { absId := aid, regions := [ρ_in], vals := [],
       projs := ps.flatMap (nested2MainProj τ_in ρ_in),
       waitsOn := w, edgeOutTys := e, noPureShr := b : LLBCSharp.RegionAbs }.pendingProjBorrowsData = []) := by
  have h_pb_l : ∀ σ τ' R', LLBCSharp.AbsProj.pendingProjLoansSlotData? (.projBorrows σ τ' R') = none := fun _ _ _ => rfl
  have h_pl_l : ∀ σ τ' R', LLBCSharp.AbsProj.pendingProjLoansSlotData? (.projLoans σ τ' R') = none := fun _ _ _ => rfl
  have h_pb_b : ∀ σ τ' R', LLBCSharp.AbsProj.pendingProjBorrowsSlotData? (.projBorrows σ τ' R') = none := fun _ _ _ => rfl
  have h_pl_b : ∀ σ τ' R', LLBCSharp.AbsProj.pendingProjBorrowsSlotData? (.projLoans σ τ' R') = none := fun _ _ _ => rfl
  have h1 : ∀ (xs : List GAbsProj),
      (xs.flatMap (nested2MainProj τ_in ρ_in)).filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData? = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | projBorrows _ _ _ => simp [nested2MainProj, List.flatMap_cons, h_pb_l, ih]
      | projLoans _ _ _ => simp [nested2MainProj, List.flatMap_cons, h_pl_l, ih]
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [nested2MainProj, ih]
  have h2 : ∀ (xs : List GAbsProj),
      (xs.flatMap (nested2MainProj τ_in ρ_in)).filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData? = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | projBorrows _ _ _ => simp [nested2MainProj, List.flatMap_cons, h_pb_b, ih]
      | projLoans _ _ _ => simp [nested2MainProj, List.flatMap_cons, h_pl_b, ih]
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [nested2MainProj, ih]
  exact ⟨h1 ps, h2 ps⟩

private theorem explicit_no_pending_projs_n2 {tps : List TyParamDecl} {θ : TySubst}
    {ps : List GAbsProj} (hnp : (ps.all fun p => !p.isPending) = true)
    {aid : LLBCSharp.AbsId} {regs : List LLBC.RegionVar} {vals : List LLBCSharp.Val}
    {w : List LLBCSharp.AbsId} {e : List (LLBCSharp.AbsId × List LLBC.DataTy)} {b : Bool} :
    ({ absId := aid, regions := regs, vals := vals,
       projs := ps.filterMap (substGAbsProj? tps θ),
       waitsOn := w, edgeOutTys := e, noPureShr := b : LLBCSharp.RegionAbs }.pendingProjLoansData = [] ∧
     { absId := aid, regions := regs, vals := vals,
       projs := ps.filterMap (substGAbsProj? tps θ),
       waitsOn := w, edgeOutTys := e, noPureShr := b : LLBCSharp.RegionAbs }.pendingProjBorrowsData = []) := by
  have hnone : ∀ (xs : List GAbsProj), (xs.all fun p => !p.isPending) = true →
      (xs.filterMap (substGAbsProj? tps θ)).filterMap LLBCSharp.AbsProj.pendingProjLoansSlotData? = [] ∧
      (xs.filterMap (substGAbsProj? tps θ)).filterMap LLBCSharp.AbsProj.pendingProjBorrowsSlotData? = [] := by
    intro xs hxs; induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons p ps ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hxs
      obtain ⟨ih1, ih2⟩ := ih hxs.2
      cases p with
      | projBorrows σ τ R =>
        dsimp only [List.filterMap_cons]
        cases hsp : substGAbsProj? tps θ (.projBorrows σ τ R) with
        | none => exact ⟨ih1, ih2⟩
        | some pc =>
          simp [substGAbsProj?] at hsp; rcases hsp with ⟨_, rfl⟩
          simp [List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?,
            LLBCSharp.AbsProj.pendingProjBorrowsSlotData?, ih1, ih2]
      | projLoans σ τ R =>
        dsimp only [List.filterMap_cons]
        cases hsp : substGAbsProj? tps θ (.projLoans σ τ R) with
        | none => exact ⟨ih1, ih2⟩
        | some pc =>
          simp [substGAbsProj?] at hsp; rcases hsp with ⟨_, rfl⟩
          simp [List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?,
            LLBCSharp.AbsProj.pendingProjBorrowsSlotData?, ih1, ih2]
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [GAbsProj.isPending] at hxs
  exact hnone ps hnp

/-- Valid `StateRelGen` derivations supported by Stage 1b 2-tier nested `tvar` lowering. -/
def StateRelGen.validNested2 (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, StateRelGen tps Ω₀ Ω₁ → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.validNested2 tps θ ∧ h₁₂.validNested2 tps θ
  | _, _, .toSymbolic .. => True
  | _, _, .moveValue .. => True
  | _, _, .toAbs (As := As) .. => As = []
  | Ω_l, _, .substSymBAt _ _ σ_old τ _ _ _ _ _ _ =>
    if (substGTySym θ τ).hasBorrows then
      match τ with
      | .tvar α =>
        match LLBCSharp.toSymbolicTy (θ α) with
        | .refMut _ τ_in =>
          if τ_in.hasBorrows then
            (Ω_l.abs.any fun A => A.isImplicit && A.projs.any fun p =>
              match p with | .projLoans σ _ _ => σ == σ_old | _ => false) = true ∧
            (Ω_l.abs.all fun A => !A.isImplicit || A.projs.all fun p =>
              match p with | .projBorrows σ _ _ => σ != σ_old | _ => true) = true
          else False
        | _ => False
      | _ => noBorrowTvarIn tps τ = true ∧ noExplicitNestedMut tps τ = true
    else True
  | _, _, .absPermProjs (A := A) .. =>
    A.isImplicit = true ∨ (A.projs.all fun p => !p.isPending) = true
  | _, _, .toAbsSymB .. | _, _, .substLoan .. | _, _, .reborrowMutBorrow ..
  | _, _, .mergeAbs .. | _, _, .mergeAbsWaits .. | _, _, .mergeParentChildWaits ..
  | _, _, .absPerm .. | _, _, .absClearValue .. | _, _, .absTaintNoPureShr ..
  | _, _, .dropStaticMut .. | _, _, .dropStaticLoanMut .. | _, _, .dropStaticShr ..
  | _, _, .dropStaticLoanShr .. | _, _, .clearStaticAbs ..
  | _, _, .introEmptyAbs .. => False

/-- Decidable checker for `StateRelGen.validNested2`. -/
def stateRelValidNested2Bool (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, StateRelGen tps Ω₀ Ω₁ → Bool
  | _, _, .refl _ => true
  | _, _, .trans h₀₁ h₁₂ => stateRelValidNested2Bool tps θ h₀₁ && stateRelValidNested2Bool tps θ h₁₂
  | _, _, .toSymbolic .. => true
  | _, _, .moveValue .. => true
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | Ω_l, _, .substSymBAt _ _ σ_old τ _ _ _ _ _ _ =>
    if (substGTySym θ τ).hasBorrows then
      match τ with
      | .tvar α =>
        match LLBCSharp.toSymbolicTy (θ α) with
        | .refMut _ τ_in =>
          if τ_in.hasBorrows then
            (Ω_l.abs.any fun A => A.isImplicit && A.projs.any fun p =>
              match p with | .projLoans σ _ _ => σ == σ_old | _ => false) &&
            (Ω_l.abs.all fun A => !A.isImplicit || A.projs.all fun p =>
              match p with | .projBorrows σ _ _ => σ != σ_old | _ => true)
          else false
        | _ => false
      | _ => noBorrowTvarIn tps τ && noExplicitNestedMut tps τ
    else true
  | _, _, .absPermProjs (A := A) .. =>
    A.isImplicit || A.projs.all fun p => !p.isPending
  | _, _, .toAbsSymB .. | _, _, .substLoan .. | _, _, .reborrowMutBorrow ..
  | _, _, .mergeAbs .. | _, _, .mergeAbsWaits .. | _, _, .mergeParentChildWaits ..
  | _, _, .absPerm .. | _, _, .absClearValue .. | _, _, .absTaintNoPureShr ..
  | _, _, .dropStaticMut .. | _, _, .dropStaticLoanMut .. | _, _, .dropStaticShr ..
  | _, _, .dropStaticLoanShr .. | _, _, .clearStaticAbs ..
  | _, _, .introEmptyAbs .. => false

theorem stateRelValidNested2Bool_sound {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω₀ Ω₁ : GState} {h : StateRelGen tps Ω₀ Ω₁},
      stateRelValidNested2Bool tps θ h = true → h.validNested2 tps θ
  | _, _, .refl _, _ => trivial
  | _, _, .trans h₀₁ h₁₂, hv => by
    simp only [stateRelValidNested2Bool, Bool.and_eq_true] at hv
    exact ⟨stateRelValidNested2Bool_sound hv.1, stateRelValidNested2Bool_sound hv.2⟩
  | _, _, .toSymbolic .., _ => trivial
  | _, _, .moveValue .., _ => trivial
  | _, _, .toAbs (As := As) .., hv => by
    dsimp only [stateRelValidNested2Bool] at hv
    exact List.isEmpty_iff.mp hv
  | Ω_l, _, .substSymBAt _ _ σ_old τ _ _ _ _ _ _, hv => by
    dsimp only [stateRelValidNested2Bool] at hv
    dsimp only [StateRelGen.validNested2]
    cases htb : (substGTySym θ τ).hasBorrows with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [htb, ↓reduceIte] at hv ⊢
      cases τ with
      | tvar α =>
        dsimp only at hv ⊢
        cases hθ : LLBCSharp.toSymbolicTy (θ α) with
        | refMut _ τ_in =>
          rw [hθ] at hv; dsimp only at hv ⊢
          cases hbor : τ_in.hasBorrows with
          | false => rw [hbor] at hv; cases hv
          | true =>
            rw [hbor] at hv
            simp only [↓reduceIte, Bool.and_eq_true] at hv
            simp only [↓reduceIte]; exact hv
        | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
          rw [hθ] at hv; dsimp only at hv; cases hv
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | refMut _ _ | unsafeCell _ | adt _ =>
        simp only [Bool.and_eq_true] at hv
        exact hv
  | _, _, .absPermProjs (A := A) .., hv => by
    dsimp only [stateRelValidNested2Bool, Bool.or_eq_true] at hv
    dsimp only [StateRelGen.validNested2]; exact Bool.or_eq_true _ _ |>.mp hv
  | _, _, .toAbsSymB .., hv | _, _, .substLoan .., hv | _, _, .reborrowMutBorrow .., hv
  | _, _, .mergeAbs .., hv | _, _, .mergeAbsWaits .., hv | _, _, .mergeParentChildWaits .., hv
  | _, _, .absPerm .., hv | _, _, .absClearValue .., hv | _, _, .absTaintNoPureShr .., hv
  | _, _, .dropStaticMut .., hv | _, _, .dropStaticLoanMut .., hv | _, _, .dropStaticShr .., hv
  | _, _, .dropStaticLoanShr .., hv | _, _, .clearStaticAbs .., hv
  | _, _, .introEmptyAbs .., hv => by
    dsimp only [stateRelValidNested2Bool] at hv; cases hv

/-- Synthesize the concrete ITree continuation transformer `k_l` from `k_r` for
    a `StateRelGen` derivation under 2-tier nested `tvar` substitution. -/
def synthStateRelGenITreeNested2 {E : Effect} {R : Type}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, StateRelGen tps Ω₀ Ω₁ → LLBCSharp.ContITree E R → LLBCSharp.ContITree E R
  | _, _, .refl _, k => k
  | _, _, .trans h₀₁ h₁₂, k₂ =>
    synthStateRelGenITreeNested2 outerLoanOf tps θ h₀₁
      (synthStateRelGenITreeNested2 outerLoanOf tps θ h₁₂ k₂)
  | Ω_l, _, .toSymbolic (h := h) (v := v) (σ := σ) .., k_r =>
    let Ω_c := substGStateNested2 outerLoanOf tps θ Ω_l
    let h_c := substGHoleNested2 h
    let v_c := substGValNested2 outerLoanOf θ v
    fun ρ => ITree.bind (holeOrFallbackReaderITree Ω_c h_c v_c ρ) (fun dv => k_r (ρ.setVar (.sym σ) dv))
  | Ω_l, _, .moveValue (h := h) (v := v) (u := u) .., k_r =>
    let Ω_c := substGStateNested2 outerLoanOf tps θ Ω_l
    let h_c := substGHoleNested2 h
    let v_c := substGValNested2 outerLoanOf θ v
    fun ρ => ITree.bind (holeOrFallbackReaderITree Ω_c h_c v_c ρ) (fun dv => k_r (ρ.setVar (.anon u) dv))
  | _, _, .toAbs .., k_r => k_r
  | Ω_l, _, .substSymBAt h σ_new σ_old τ _ _ _ _ _ _, k_r =>
    let Ω_c := substGStateNested2 outerLoanOf tps θ Ω_l
    let h_c := substGHoleNested2 h
    let τ_c := substGTySym θ τ
    if τ_c.hasBorrows then
      fun ρ => match ρ.getVar (.sym σ_old) with
        | some dv => k_r (ρ.setVar (.sym σ_new) dv)
        | none => k_r ρ
    else
      fun ρ => ITree.bind (holeOrFallbackReaderITree Ω_c h_c (.sym σ_old τ_c) ρ)
        (fun dv => k_r (ρ.setVar (.sym σ_new) dv))
  | Ω_l, _, .absPermProjs (A := A) (projs' := projs') .., k_r =>
    let Ω_c := substGStateNested2 outerLoanOf tps θ Ω_l
    if A.isImplicit then
      match substGRegionAbsListNested2 outerLoanOf tps θ A with
      | [A₀, A₁, A₂] =>
        match A₀.regions, A₁.regions with
        | _, [ρ_in] =>
          match A.regions with
          | [r_tp] =>
            match tps.find? (fun tp => !tp.noBorrows && (tp.implicitRegion == some r_tp)) with
            | some tp =>
              match LLBCSharp.toSymbolicTy (θ tp.id) with
              | .refMut _ τ_in =>
                let k₁ := LLBCSharp.synthesizeAbsPermProjsITree A₂ (projs'.flatMap (nested2MainProj τ_in ρ_in)) k_r
                let k₀ := LLBCSharp.synthesizeAbsPermProjsITree A₁ (projs'.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in)) k₁
                LLBCSharp.synthesizeAbsPermITree A₀ (projs'.flatMap (nested2OuterVal outerLoanOf τ_in)) k₀
              | _ => k_r
            | none => k_r
          | _ => k_r
        | _, _ => k_r
      | _ => k_r
    else
      match Ω_c.findAbs? (nestedTvarAbsId A.absId 0) with
      | some Ac => LLBCSharp.synthesizeAbsPermProjsITree Ac (projs'.filterMap (substGAbsProj? tps θ)) k_r
      | none => k_r
  | _, _, _, k => k

private theorem list_countP_map_eq_n2 {α : Type _} (q : α → Bool) (f : α → α)
    (h : ∀ x, q (f x) = q x) :
    ∀ xs : List α, (xs.map f).countP q = xs.countP q
  | [] => rfl
  | x :: xs => by simp [List.countP_cons, h x, list_countP_map_eq_n2 q f h xs]

private theorem uniqueAbsAt_updateAbsVals_other {Ω : LLBCSharp.State} {id₀ id₁ : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt id₁) (vals' : List LLBCSharp.Val) :
    (Ω.updateAbsVals id₀ vals').UniqueAbsAt id₁ := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.updateAbsVals]
  have h := list_countP_map_eq_n2 (fun A : LLBCSharp.RegionAbs => A.absId == id₁)
    (fun A => if A.absId == id₀ then { A with vals := vals' } else A)
    (fun B => by split <;> rfl) Ω.abs
  rw [h]; exact huniq

private theorem uniqueAbsAt_updateAbsProjs_other {Ω : LLBCSharp.State} {id₀ id₁ : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt id₁) (projs' : List LLBCSharp.AbsProj) :
    (Ω.updateAbsProjs id₀ projs').UniqueAbsAt id₁ := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.updateAbsProjs]
  have h := list_countP_map_eq_n2 (fun A : LLBCSharp.RegionAbs => A.absId == id₁)
    (fun A => if A.absId == id₀ then { A with projs := projs' } else A)
    (fun B => by split <;> rfl) Ω.abs
  rw [h]; exact huniq

private theorem findAbs?_updateAbsVals_ne {Ω : LLBCSharp.State} {id₀ id₁ : LLBCSharp.AbsId}
    (hne : id₀ ≠ id₁) (vals' : List LLBCSharp.Val) :
    (Ω.updateAbsVals id₀ vals').findAbs? id₁ = Ω.findAbs? id₁ := by
  change (Ω.abs.map (fun A => if A.absId == id₀ then { A with vals := vals' } else A)).find?
      (fun A => A.absId == id₁) = Ω.abs.find? (fun A => A.absId == id₁)
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons]
    cases hB₀ : B.absId == id₀
    · simp only [Bool.false_eq_true, ↓reduceIte, List.find?]
      cases B.absId == id₁
      · exact ih
      · rfl
    · have hB₁ : (B.absId == id₁) = false := beq_false_of_ne (by rw [beq_iff_eq.mp hB₀]; exact hne)
      simp only [↓reduceIte, List.find?, hB₁]
      exact ih

private theorem findAbs?_updateAbsProjs_ne {Ω : LLBCSharp.State} {id₀ id₁ : LLBCSharp.AbsId}
    (hne : id₀ ≠ id₁) (projs' : List LLBCSharp.AbsProj) :
    (Ω.updateAbsProjs id₀ projs').findAbs? id₁ = Ω.findAbs? id₁ := by
  change (Ω.abs.map (fun A => if A.absId == id₀ then { A with projs := projs' } else A)).find?
      (fun A => A.absId == id₁) = Ω.abs.find? (fun A => A.absId == id₁)
  induction Ω.abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons]
    cases hB₀ : B.absId == id₀
    · simp only [Bool.false_eq_true, ↓reduceIte, List.find?]
      cases B.absId == id₁
      · exact ih
      · rfl
    · have hB₁ : (B.absId == id₁) = false := beq_false_of_ne (by rw [beq_iff_eq.mp hB₀]; exact hne)
      simp only [↓reduceIte, List.find?, hB₁]
      exact ih

theorem stateRelGen_preserves_invariants_n2 {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ : GState}
    (h : StateRelGen tps Ω₀ Ω₁) (hv : h.validNested2 tps θ)
    (hvs : ValidAbsShapeNested2 tps Ω₀)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω₀)
    (hnodup : ImplicitProjSymsNodup Ω₀) :
    ValidAbsShapeNested2 tps Ω₁ ∧
    ExplicitLoansDisjoint outerLoanOf Ω₁ ∧
    ImplicitProjSymsNodup Ω₁ ∧
    (substGStateNested2 outerLoanOf tps θ Ω₁).abs.map LLBCSharp.RegionAbs.absId =
      (substGStateNested2 outerLoanOf tps θ Ω₀).abs.map LLBCSharp.RegionAbs.absId := by
  induction h with
  | refl _ => exact ⟨hvs, hdisj, hnodup, rfl⟩
  | trans _ _ ih₀₁ ih₁₂ =>
    obtain ⟨hvs₁, hdisj₁, hnodup₁, habs₁⟩ := ih₀₁ hv.1 hvs hdisj hnodup
    obtain ⟨hvs₂, hdisj₂, hnodup₂, habs₂⟩ := ih₁₂ hv.2 hvs₁ hdisj₁ hnodup₁
    exact ⟨hvs₂, hdisj₂, hnodup₂, habs₂.trans habs₁⟩
  | @toSymbolic Ω_l Ω_r h _ _ _ hlook hnotInAbs _ _ hupd _ _ _ =>
    have hvs₁ := validAbsShapeNested2_updateHole?_noAbs hvs hnotInAbs hupd
    have hdisj₁ := explicitLoansDisjoint_updateHole?_noLoan hdisj hnotInAbs hupd (fun _ _ h => by simp [GVal.containsLoan] at h)
    have hnodup₁ := implicitProjSymsNodup_updateHole?_noAbs hnodup hnotInAbs hupd
    have habs₁ : (substGStateNested2 outerLoanOf tps θ Ω_r).abs = (substGStateNested2 outerLoanOf tps θ Ω_l).abs := by
      cases h with
      | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
      | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
        simp [GState.updateHole?] at hupd
      | inVar _ _ => obtain ⟨_, _, _, _, rfl⟩ := updateHole?_inVar_iff_n2.mp hupd; rfl
    exact ⟨hvs₁, hdisj₁, hnodup₁, congrArg (List.map LLBCSharp.RegionAbs.absId) habs₁⟩
  | @moveValue Ω_l Ω_mid h v u _ hlook _ _ hnotInAbs hupd _ _ _ _ =>
    have hvs₁ := validAbsShapeNested2_setIdent
      (validAbsShapeNested2_updateHole?_noAbs hvs hnotInAbs hupd) (.unnamed u) v
    have hdisj₁ := explicitLoansDisjoint_setIdent_noLoan (id := .unnamed u)
      (explicitLoansDisjoint_updateHole?_noLoan hdisj hnotInAbs hupd (fun _ _ h => by simp [GVal.containsLoan] at h))
      (fun σ ℓ hvl => hdisj σ ℓ (lookupHole?_containsLoan hnotInAbs hlook hvl))
    have hnodup₁ := implicitProjSymsNodup_setIdent
      (implicitProjSymsNodup_updateHole?_noAbs hnodup hnotInAbs hupd) (.unnamed u) v
    have habs₁ : (substGStateNested2 outerLoanOf tps θ (Ω_mid.setIdent (.unnamed u) v)).abs =
        (substGStateNested2 outerLoanOf tps θ Ω_l).abs := by
      cases h with
      | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
      | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
        simp [GState.updateHole?] at hupd
      | inVar _ _ => obtain ⟨_, _, _, _, rfl⟩ := updateHole?_inVar_iff_n2.mp hupd; rfl
    exact ⟨hvs₁, hdisj₁, hnodup₁, congrArg (List.map LLBCSharp.RegionAbs.absId) habs₁⟩
  | @toAbs Ω_l u v As _ _ _ _ =>
    dsimp only [StateRelGen.validNested2] at hv; subst hv
    refine ⟨?_, explicitLoansDisjoint_eraseIdent_pushNil hdisj,
      implicitProjSymsNodup_pushAbsList_nil (implicitProjSymsNodup_eraseIdent hnodup (.unnamed u)),
      by simp [substGStateNested2, GState.pushAbsList, GState.eraseIdent]⟩
    have h1 := validAbsShapeNested2_eraseIdent hvs (.unnamed u)
    simpa [GState.pushAbsList] using h1
  | @substSymBAt Ω_l h σ_new σ_old τ _ _ hfresh _ _ _ =>
    have hvs₁ := validAbsShapeNested2_substSymB hvs σ_new σ_old
    have hdisj₁ := explicitLoansDisjoint_substSymB hdisj σ_new σ_old
    have hnodup₁ := implicitProjSymsNodup_substSymB (σ_old := σ_old) hnodup hfresh
    have habs₁ : (substGStateNested2 outerLoanOf tps θ (Ω_l.substSymB σ_new σ_old)).abs.map LLBCSharp.RegionAbs.absId =
        (substGStateNested2 outerLoanOf tps θ Ω_l).abs.map LLBCSharp.RegionAbs.absId := by
      simp only [substGStateNested2, GState.substSymB, List.map_flatMap, List.flatMap_map]
      congr 1; funext A
      by_cases himp : A.isImplicit
      · dsimp only [substGRegionAbsListNested2, GRegionAbs.substSymB]
        simp only [himp, ↓reduceIte]
        cases A.regions with
        | nil => rfl
        | cons _ r =>
          cases r with
          | nil =>
            dsimp only
            cases tps.find? _ with
            | none => rfl
            | some tp =>
              dsimp only
              cases LLBCSharp.toSymbolicTy (θ tp.id) with
              | refMut _ τ_in =>
                dsimp only
                split
                · cases τ_in.allRegions.eraseDups with
                  | nil => rfl
                  | cons _ rest => cases rest <;> rfl
                · rfl
              | _ => rfl
          | cons _ _ => rfl
      · simp [substGRegionAbsListNested2, himp, GRegionAbs.substSymB]
    exact ⟨hvs₁, hdisj₁, hnodup₁, habs₁⟩
  | @absPermProjs Ω_l A projs' hA hperm _ huniq =>
    have hvs₁ := validAbsShapeNested2_updateAbsProjs_perm hvs hA huniq hperm
    have hdisj₁ := explicitLoansDisjoint_updateAbsProjs_perm hdisj hA hperm
    have hnodup₁ := implicitProjSymsNodup_updateAbsProjs_perm hnodup hA huniq hperm
    have habs₁ : (substGStateNested2 outerLoanOf tps θ (Ω_l.updateAbsProjs A.absId projs')).abs.map LLBCSharp.RegionAbs.absId =
        (substGStateNested2 outerLoanOf tps θ Ω_l).abs.map LLBCSharp.RegionAbs.absId := by
      by_cases himp : A.isImplicit = true
      · have hAs := hvs.2.2 A (gState_lookupAbs?_mem hA); simp only [himp, ↓reduceIte] at hAs
        rcases hAs with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, hregs, _⟩
        have hfind := find?_implicit_unique_n2 hvs.2.1 htp hnb hreg
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          cases hbor : τ_in.hasBorrows with
          | true =>
            cases hed : τ_in.allRegions.eraseDups with
            | cons ρ_in rest =>
              cases rest with
              | nil =>
                rw [substGStateNested2_updateAbsProjs_implicit_nested2 outerLoanOf hvs hA himp huniq htp hnb hreg hregs hτs hbor hed projs']
                dsimp only [LLBCSharp.State.updateAbsVals, LLBCSharp.State.updateAbsProjs]
                rw [List.map_map, List.map_map, List.map_map]
                apply List.map_congr_left
                intro B _; dsimp only [Function.comp_def]
                by_cases h0 : B.absId == nestedTvarAbsId A.absId 0 <;>
                  by_cases h1 : B.absId == nestedTvarAbsId A.absId 1 <;>
                  by_cases h2 : B.absId == nestedTvarAbsId A.absId 2 <;>
                  simp [h0, h1, h2]
              | cons _ _ =>
                have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
                  simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor, hed]
                rw [substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
            | nil =>
              have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
                simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor, hed]
              rw [substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
          | false =>
            have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
              simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor]
            rw [substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
        | _ =>
          have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
            simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs]
          rw [substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
      · simp only [Bool.not_eq_true] at himp
        rw [substGStateNested2_updateAbsProjs_explicit outerLoanOf tps θ hA himp huniq projs']
        dsimp only [LLBCSharp.State.updateAbsProjs]
        rw [List.map_map]
        apply List.map_congr_left
        intro B _; dsimp only [Function.comp_def]
        by_cases h0 : B.absId == nestedTvarAbsId A.absId 0 <;> simp [h0]
    exact ⟨hvs₁, hdisj₁, hnodup₁, habs₁⟩
  | toAbsSymB | substLoan | reborrowMutBorrow
  | mergeAbs | mergeAbsWaits | mergeParentChildWaits
  | absPerm | absClearValue | absTaintNoPureShr
  | dropStaticMut | dropStaticLoanMut | dropStaticShr
  | dropStaticLoanShr | clearStaticAbs | introEmptyAbs => cases hv

private theorem list_perm_flatMap_n2 {α β : Type _} {xs ys : List α} (h : xs.Perm ys)
    (f : α → List β) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact .append_right _ (List.perm_append_comm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem substGStateNested2_freshLoan_of_freshSym
    {outerLoanOf : LLBCSharp.SymId → LLBC.Loan} (hinj : Function.Injective outerLoanOf)
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} {σ_new : LLBCSharp.SymId}
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω) (hfresh : Ω.FreshSym σ_new) :
    (substGStateNested2 outerLoanOf tps θ Ω).FreshLoan (outerLoanOf σ_new) := by
  simp only [LLBCSharp.State.FreshLoan, LLBCSharp.State.containsLoan]
  simp only [GState.FreshSym, GState.containsSym, Bool.or_eq_false_iff, List.any_eq_false] at hfresh
  rintro (⟨id, vc, hid, hvc⟩ | ⟨Bc, hBc, hBlo⟩)
  · rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases substGValNested2_containsLoan_iff outerLoanOf θ (outerLoanOf σ_new) v hvc with hl | ⟨σ', hσ', hlo⟩
    · exact absurd rfl (hdisj σ_new (outerLoanOf σ_new) (by
        simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true, Prod.exists]
        exact .inl ⟨id, v, mem_of_lookup_eq_some_n2 Ω.env hv, hl⟩))
    · obtain rfl := hinj hlo
      have hf := hfresh.1 (id, v) (mem_of_lookup_eq_some_n2 Ω.env hv)
      exact absurd hσ' (by simp at hf; simp [hf])
  · simp only [substGStateNested2, List.mem_flatMap] at hBc
    rcases hBc with ⟨B, hB, hBmem⟩
    have hfB := hfresh.2 B hB
    simp only [GRegionAbs.containsSym, Bool.or_eq_true, not_or, Bool.not_eq_true, List.any_eq_false] at hfB
    simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
      LLBCSharp.RegionAbs.containsProjsLoan, Bool.or_eq_true, List.any_eq_true] at hBlo
    dsimp only [substGRegionAbsListNested2] at hBmem
    cases hBimp : B.isImplicit
    · simp only [hBimp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBmem
      subst hBmem
      rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
      · simp only [List.mem_map] at hvc
        obtain ⟨v, hv, rfl⟩ := hvc
        rcases substGValNested2_containsLoan_iff outerLoanOf θ (outerLoanOf σ_new) v hlo with hl | ⟨σ', hσ', heq⟩
        · exact absurd rfl (hdisj σ_new (outerLoanOf σ_new) (by
            simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨B, hB, by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inl ⟨v, hv, hl⟩⟩))
        · obtain rfl := hinj heq
          exact absurd hσ' (by simp [hfB.1 v hv])
      · simp only [List.mem_filterMap] at hpc
        obtain ⟨p, hp, hsubp⟩ := hpc
        have hpl : p.containsLoan (outerLoanOf σ_new) = true := by
          cases p <;> simp [substGAbsProj?] at hsubp <;> rcases hsubp with ⟨_, rfl⟩
          all_goals simp [LLBCSharp.AbsProj.containsLoan] at hlo
          all_goals simp [GAbsProj.containsLoan, hlo]
        exact absurd rfl (hdisj σ_new (outerLoanOf σ_new) (by
          simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨B, hB, by simp [GRegionAbs.containsLoan, List.any_eq_true]; exact .inr ⟨p, hp, hpl⟩⟩))
    · simp only [hBimp, ↓reduceIte] at hBmem
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      split at hBmem <;> try contradiction
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hBmem
      rcases hBmem with rfl | rfl | rfl
      · rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
        · simp only [List.mem_flatMap] at hvc
          obtain ⟨p, hp, hpv⟩ := hvc
          cases p with
          | projBorrows σ τ' R' =>
            simp [nested2OuterVal] at hpv; subst hpv
            simp only [LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at hlo
            obtain rfl := hinj hlo.symm
            have hcs : GAbsProj.containsSym σ (.projBorrows σ τ' R') = true := by simp [GAbsProj.containsSym]
            exact absurd hcs (by simpa using hfB.2 _ hp)
          | projLoans σ τ' R' =>
            simp [nested2OuterVal] at hpv; subst hpv
            simp only [LLBCSharp.Val.containsLoan, beq_iff_eq] at hlo
            obtain rfl := hinj hlo.symm
            have hcs : GAbsProj.containsSym σ (.projLoans σ τ' R') = true := by simp [GAbsProj.containsSym]
            exact absurd hcs (by simpa using hfB.2 _ hp)
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [nested2OuterVal] at hpv
        · simp at hpc
      · rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
        · simp at hvc
        · simp only [List.mem_flatMap] at hpc
          obtain ⟨p, hp, hpp⟩ := hpc
          cases p with
          | projBorrows σ τ' R' =>
            simp [nested2PipeProj] at hpp; subst hpp
            simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hlo
            obtain rfl := hinj hlo.symm
            have hcs : GAbsProj.containsSym σ (.projBorrows σ τ' R') = true := by simp [GAbsProj.containsSym]
            exact absurd hcs (by simpa using hfB.2 _ hp)
          | projLoans σ τ' R' =>
            simp [nested2PipeProj] at hpp; subst hpp
            simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hlo
            obtain rfl := hinj hlo.symm
            have hcs : GAbsProj.containsSym σ (.projLoans σ τ' R') = true := by simp [GAbsProj.containsSym]
            exact absurd hcs (by simpa using hfB.2 _ hp)
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [nested2PipeProj] at hpp
      · rcases hBlo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
        · simp at hvc
        · simp only [List.mem_flatMap] at hpc
          obtain ⟨p, hp, hpp⟩ := hpc
          cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
            simp [LLBCSharp.AbsProj.containsLoan] at hlo

theorem stateRelGen_substNested2_taintOk {E : Effect} {R : Type}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (hinj : Function.Injective outerLoanOf)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ)
    {Ω₀ Ω₁ : GState} (h : StateRelGen tps Ω₀ Ω₁) (hv : h.validNested2 tps θ)
    (hvs : ValidAbsShapeNested2 tps Ω₀)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω₀)
    (hnodup : ImplicitProjSymsNodup Ω₀)
    (k_r : LLBCSharp.ContITree E R) (ids : List LLBCSharp.AbsId) :
    ∃ hrel : LLBCSharp.StateRelITree (substGStateNested2 outerLoanOf tps θ Ω₀)
        (substGStateNested2 outerLoanOf tps θ Ω₁) k_r
        (synthStateRelGenITreeNested2 outerLoanOf tps θ h k_r),
      StateRelTaintOk ids true hrel := by
  induction h generalizing k_r with
  | refl _ => exact ⟨.refl _ _, .refl _ _⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    obtain ⟨hvs₁, hdisj₁, hnodup₁, _⟩ := stateRelGen_preserves_invariants_n2 h₀₁ hv.1 hvs hdisj hnodup
    obtain ⟨r₀, ok₀⟩ := ih₀₁ hv.1 hvs hdisj hnodup _
    obtain ⟨r₁, ok₁⟩ := ih₁₂ hv.2 hvs₁ hdisj₁ hnodup₁ k_r
    exact ⟨.trans r₀ r₁, .trans ok₀ ok₁⟩
  | @toSymbolic Ω_l Ω_r h v σ τ hlook hnotInAbs hplain hfresh hupd hsize hty _ =>
    have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hplain_c := substGValNested2_isPlainVal_of_isPlain outerLoanOf hval v hplain
    have hfresh_c := substGStateNested2_freshSym outerLoanOf tps θ hfresh
    have hrc := lookupHole?_some_isRootedClean hlook
    have hvso : h.valStepOnly = false := by
      cases h with
      | inVar _ _ => rfl
      | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
      | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
        simp [GState.lookupHole?] at hlook
    have hna_c : (substGHoleNested2 h).insideAbs = false := by
      rw [substGHoleNested2_insideAbs hvso hrc]; exact hnotInAbs
    have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs
      (GHole.uniqueAbsIn_of_insideAbs_false _ hnotInAbs) hupd
    have he := holeOrValITree_holeOrFallback_n2 (E := E) hlook_c hna_c (val_hasOuterLoan_false_of_isPlainVal _ hplain_c)
    have hsz_c := substGValNested2_sizeof_of_sizeEq outerLoanOf θ hsize
    have hty_c : (substGValNested2 outerLoanOf θ v).ty = substGTySym θ τ := by
      rw [substGValNested2_ty_eq_of_isPlain outerLoanOf θ hplain, hty]
    refine ⟨.toSymbolic hlook_c hplain_c hfresh_c hupd_c he hsz_c hty_c
      (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hna_c), ?_⟩
    exact .toSymbolic (h := substGHoleNested2 h) (v := substGValNested2 outerLoanOf θ v)
      (τ := substGTySym θ τ) (hlook := hlook_c) (hplain := hplain_c) (hfresh := hfresh_c)
      (hupd := hupd_c) (he := he) (hsize := hsz_c) (hty := hty_c)
      (huniq := LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hna_c)
  | @moveValue Ω_l Ω_mid h v u τ hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hnoOuter_c : (substGValNested2 outerLoanOf θ v).hasOuterLoan = false := by
      rw [substGValNested2_hasOuterLoan]; exact hnoOuter
    have hrc := lookupHole?_some_isRootedClean hlook
    have hvso : h.valStepOnly = false := by
      cases h with
      | inVar _ _ => rfl
      | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
      | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
        simp [GState.lookupHole?] at hlook
    have hnb_c : (substGHoleNested2 h).insideBorrowedValue = false := by
      rw [substGHoleNested2_insideBorrowedValue hrc]; exact hnotInBor
    have hna_c : (substGHoleNested2 h).insideAbs = false := by
      rw [substGHoleNested2_insideAbs hvso hrc]; exact hnotInAbs
    have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs
      (GHole.uniqueAbsIn_of_insideAbs_false _ hnotInAbs) hupd
    have hfresh_c : (substGStateNested2 outerLoanOf tps θ Ω_mid) (.unnamed u) = none := by
      rw [substGStateNested2_lookupIdent?, hfresh]; rfl
    have he := holeOrValITree_holeOrFallback_n2 (E := E) hlook_c hna_c hnoOuter_c
    have hsz_c := substGValNested2_sizeof_of_sizeEq outerLoanOf θ hsize
    have hnotBot_c : (substGValNested2 outerLoanOf θ v).isBot = false := by
      rw [substGValNested2_isBot]; exact hnotBot
    have hty_c : LLBCSharp.EqUpToRegions
        (LLBCSharp.stateValTy (substGStateNested2 outerLoanOf tps θ Ω_l) (substGValNested2 outerLoanOf θ v))
        (substGTySym θ τ) :=
      LLBCSharp.eqUpToRegions_stateValTy_iff.mpr
        ((substGValNested2_ty outerLoanOf θ v).trans (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
    rw [substGStateNested2_setIdent]
    refine ⟨.moveValue hlook_c hnoOuter_c hnb_c hna_c hupd_c hfresh_c he hsz_c hnotBot_c hty_c, ?_⟩
    exact .moveValue (h := substGHoleNested2 h) (v := substGValNested2 outerLoanOf θ v)
      (τ := substGTySym θ τ) (hlook := hlook_c) (hnoOuterLoan := hnoOuter_c)
      (hnotInBor := hnb_c) (hnotInAbs := hna_c) (hupd := hupd_c) (hfresh := hfresh_c)
      (he := he) (hsize := hsz_c) (hnotBot := hnotBot_c) (hty := hty_c)
  | @toAbs Ω_l u v As hlook htoAbs _ _ =>
    dsimp only [StateRelGen.validNested2] at hv; subst hv
    dsimp only [synthStateRelGenITreeNested2]
    have hlook_c : (substGStateNested2 outerLoanOf tps θ Ω_l) (.unnamed u) =
        some (substGValNested2 outerLoanOf θ v) := by
      rw [substGStateNested2_lookupIdent?, hlook]; rfl
    have hplain_c := substGValNested2_hasNoLoansOrBorrows_n2 outerLoanOf θ v
      (toAbsGen_hasNoLoansOrBorrows_of_nil htoAbs rfl)
    have hres_eq : substGStateNested2 outerLoanOf tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbsList []) =
        ((substGStateNested2 outerLoanOf tps θ Ω_l).erase (.unnamed u)).pushAbsList [] := by
      rw [substGStateNested2_pushAbsList, substGStateNested2_eraseIdent]
      simp
    rw [hres_eq]
    refine ⟨.toAbs hlook_c (.empty hplain_c) List.nodup_nil (fun _ h => by cases h) (fun _ h => by cases h), ?_⟩
    exact .toAbs (v := substGValNested2 outerLoanOf θ v) (hlook := hlook_c)
      (htoAbs := .empty hplain_c) (hnodup := List.nodup_nil)
      (hfresh := fun _ h => by cases h) (hnonNested := fun _ h => by cases h) (fun _ _ hm => by cases hm)
  | @substSymBAt Ω_l h σ_new σ_old τ hlook hnotInAbs hfresh hunique hprojsTy _ =>
    dsimp only [synthStateRelGenITreeNested2]
    by_cases htb : (substGTySym θ τ).hasBorrows = true
    · simp only [htb, ↓reduceIte]
      dsimp only [StateRelGen.validNested2] at hv
      simp only [htb, ↓reduceIte] at hv
      cases τ with
      | tvar α =>
        dsimp only at hv
        cases hτs : LLBCSharp.toSymbolicTy (θ α) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hv; dsimp only at hv
          have hbor : τ_in.hasBorrows = true := by
            cases hb : τ_in.hasBorrows with
            | true => rfl
            | false => rw [hb] at hv; simp at hv
          simp only [hbor, ↓reduceIte] at hv
          have ⟨tp, htp, r_tp, hnb, hreg, ρ_in, hed⟩ : ∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧
              tp.implicitRegion = some r_tp ∧ ∃ ρ_in, τ_in.allRegions.eraseDups = [ρ_in] := by
            have h1 := hv.1; rw [List.any_eq_true] at h1
            obtain ⟨A, hA, hA_pr⟩ := h1
            simp only [Bool.and_eq_true, List.any_eq_true] at hA_pr
            have hAs := hvs.2.2 A hA; simp only [hA_pr.1, ↓reduceIte] at hAs
            rcases hAs with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, _, hps⟩
            obtain ⟨p, hp, hpσ⟩ := hA_pr.2
            cases p with
            | projLoans σ _ _ =>
              simp only [beq_iff_eq] at hpσ; subst hpσ
              have hpty := (hprojsTy A hA _ hp (by simp [GAbsProj.containsSym])).2.1
              rw [(hps _ hp).1] at hpty; cases hpty
              rcases hval tp htp with ⟨h_cases, _⟩
              rcases h_cases with ⟨hb_f, _⟩ | ⟨_, _, ρ_i, hτs_i, _, _, _, _, _, _, hed_i, _⟩
              · rw [hτs] at hb_f; cases hb_f
              · rw [hτs] at hτs_i; cases hτs_i; exact ⟨tp, htp, r_tp, hnb, hreg, ρ_i, hed_i⟩
            | _ => cases hpσ
          have hstate_eq := substGStateNested2_substSymB_nested2 hinj (σ_new := σ_new) hvs hlook hnotInAbs hunique
            hprojsTy hdisj hτs hbor hed
          have hvalidLoan := validSubstLoan_nested2_of_substSymBAt hinj hvs hlook hnotInAbs hunique
            hprojsTy hdisj hτs hbor hed hv.1 hv.2
          have hfreshLoan : (substGStateNested2 outerLoanOf tps θ Ω_l).FreshLoan (outerLoanOf σ_new) :=
            substGStateNested2_freshLoan_of_freshSym hinj hdisj hfresh
          obtain ⟨id₀, vh, v₀, v₀_bot, rfl, hid₀, hvh, hvh_upd, hbot_ns, hbot_nl, _, _⟩ :=
            gState_unpack_substSymBAt_n2 hlook hnotInAbs hunique hdisj
          obtain ⟨_, _, hv₀_cs⟩ := gHole_substSymB_nested2_val hinj hτs hbor σ_new σ_old hvh hvh_upd hbot_ns hbot_nl
          have hbound : (((substGStateNested2 outerLoanOf tps θ Ω_l).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old)).containsSym σ_old) = true := by
            have hb : ((substGStateNested2 outerLoanOf tps θ Ω_l).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old)).containsSym σ_old :=
              Or.inl ⟨id₀, (substGValNested2 outerLoanOf θ v₀).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old),
                by simp [LLBCSharp.State.substLoan_apply, substGStateNested2_lookupIdent?, hid₀],
                by rw [val_substLoan_containsSym]; exact hv₀_cs⟩
            exact propext ⟨fun _ => rfl, fun _ => hb⟩
          have hvals : (((substGStateNested2 outerLoanOf tps θ Ω_l).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old)).hasValsSym σ_old) = true := by
            rw [LLBCSharp.State.hasValsSym_iff_containsValsSym]
            left; refine ⟨id₀, (substGValNested2 outerLoanOf θ v₀).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old), ?_, ?_⟩
            · simp [LLBCSharp.State.substLoan_apply, substGStateNested2_lookupIdent?, hid₀]
            · rw [val_substLoan_containsSym]; exact hv₀_cs
          have hfreshSym_c : (((substGStateNested2 outerLoanOf tps θ Ω_l).substLoan (outerLoanOf σ_new) (outerLoanOf σ_old)).FreshSym σ_new) := by
            have hf0 := substGStateNested2_freshSym outerLoanOf tps θ hfresh
            intro hcs
            simp only [LLBCSharp.State.containsSym] at hcs
            apply hf0
            simp only [LLBCSharp.State.containsSym]
            rcases hcs with ⟨id', vc', hlk', hcs'⟩ | ⟨Ac', hAc', hcs'⟩
            · rw [LLBCSharp.State.substLoan_apply, Option.map_eq_some_iff] at hlk'
              obtain ⟨vc, hlk, rfl⟩ := hlk'
              rw [val_substLoan_containsSym] at hcs'
              exact .inl ⟨id', vc, hlk, hcs'⟩
            · simp only [LLBCSharp.State.substLoan, List.mem_map] at hAc'
              obtain ⟨Ac, hAc, rfl⟩ := hAc'
              simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
                LLBCSharp.RegionAbs.containsProjsSym, LLBCSharp.RegionAbs.substLoan,
                Bool.or_eq_true, List.any_eq_true] at hcs'
              right; refine ⟨Ac, hAc, ?_⟩
              simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
                LLBCSharp.RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
              rcases hcs' with ⟨v', hv', hvs'⟩ | ⟨p', hp', hps'⟩
              · rw [List.mem_map] at hv'; obtain ⟨v, hv_m, rfl⟩ := hv'
                rw [val_substLoan_containsSym] at hvs'; exact .inl ⟨v, hv_m, hvs'⟩
              · rw [List.mem_map] at hp'; obtain ⟨p, hp_m, rfl⟩ := hp'
                rw [absProj_substLoan_containsSym] at hps'; exact .inr ⟨p, hp_m, hps'⟩
          rw [← hstate_eq]
          refine ⟨.trans (.substLoan hfreshLoan hvalidLoan) (.substSymB hbound hfreshSym_c hvals), ?_⟩
          exact .trans (.substLoan (hfresh := hfreshLoan) (hvalid := hvalidLoan))
            (.substSymB (hbound := hbound) (hfresh := hfreshSym_c) (hvals := hvals))
        | _ => rw [hτs] at hv; cases hv
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | refMut _ _ | unsafeCell _ | adt _ =>
        dsimp only at hv
        obtain ⟨id₀, vh, v₀, v₀_bot, rfl, hid₀, hvh, hvh_upd, hbot_ns, _, _, _⟩ :=
          gState_unpack_substSymBAt_n2 hlook hnotInAbs hunique hdisj
        obtain ⟨_, hv₀_cs⟩ := gHole_substSymB_noBorrowTvar_val outerLoanOf hval hv.1 hv.2 htb σ_new σ_old hvh hvh_upd hbot_ns
        have hstate_eq := substGStateNested2_substSymB_explicit (σ_new := σ_new) hval hvs hlook
          hnotInAbs hunique hprojsTy hdisj hv.1 hv.2 htb
        have hbound : (substGStateNested2 outerLoanOf tps θ Ω_l).containsSym σ_old = true := by
          have hb : (substGStateNested2 outerLoanOf tps θ Ω_l).containsSym σ_old :=
            Or.inl ⟨id₀, substGValNested2 outerLoanOf θ v₀,
              by simp [substGStateNested2_lookupIdent?, hid₀], hv₀_cs⟩
          exact propext ⟨fun _ => rfl, fun _ => hb⟩
        have hvals : (substGStateNested2 outerLoanOf tps θ Ω_l).hasValsSym σ_old = true := by
          rw [LLBCSharp.State.hasValsSym_iff_containsValsSym]
          left; exact ⟨id₀, substGValNested2 outerLoanOf θ v₀,
            by simp [substGStateNested2_lookupIdent?, hid₀], hv₀_cs⟩
        have hfreshSym_c := substGStateNested2_freshSym outerLoanOf tps θ hfresh
        rw [← hstate_eq]
        refine ⟨.substSymB hbound hfreshSym_c hvals, ?_⟩
        exact .substSymB (hbound := hbound) (hfresh := hfreshSym_c) (hvals := hvals)
    · simp only [htb, Bool.false_eq_true, ↓reduceIte]
      have hb : (substGTySym θ τ).hasBorrows = false := Bool.eq_false_iff.mpr htb
      have hlook_c : (substGStateNested2 outerLoanOf tps θ Ω_l).lookup (substGHoleNested2 h) =
          some (.sym σ_old (substGTySym θ τ)) := by
        have hl := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
        rwa [substGValNested2, substSymBNested2_eq_sym_of_hasBorrows_false outerLoanOf σ_old hb] at hl
      have hplain_c : (LLBCSharp.Val.sym σ_old (substGTySym θ τ)).isPlainVal = true := rfl
      have hfresh_c := substGStateNested2_freshSym outerLoanOf tps θ hfresh
      have hupd_c := substGValNested2_borrowFree_substSymB_updateHole (σ_new := σ_new) hvs hlook
        hnotInAbs hunique hprojsTy hdisj hb
      have hrc := lookupHole?_some_isRootedClean hlook
      have hvso : h.valStepOnly = false := by
        cases h with
        | inVar _ _ => rfl
        | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
        | hole | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ =>
          simp [GState.lookupHole?] at hlook
      have hna_c : (substGHoleNested2 h).insideAbs = false := by
        rw [substGHoleNested2_insideAbs hvso hrc]; exact hnotInAbs
      have he := holeOrValITree_holeOrFallback_n2 (E := E) hlook_c hna_c rfl
      refine ⟨.toSymbolic hlook_c hplain_c hfresh_c hupd_c he rfl rfl
        (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hna_c), ?_⟩
      exact .toSymbolic (h := substGHoleNested2 h) (v := .sym σ_old (substGTySym θ τ))
        (τ := substGTySym θ τ) (hlook := hlook_c) (hplain := hplain_c) (hfresh := hfresh_c)
        (hupd := hupd_c) (he := he) (hsize := rfl) (hty := rfl)
        (huniq := LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false hna_c)
  | @absPermProjs Ω_l A projs' hA hperm _ huniq =>
    dsimp only [synthStateRelGenITreeNested2]
    by_cases himp : A.isImplicit = true
    · simp only [himp, ↓reduceIte]
      have hAs := hvs.2.2 A (gState_lookupAbs?_mem hA); simp only [himp, ↓reduceIte] at hAs
      rcases hAs with ⟨_, _, _, tp, htp, r_tp, hnb, hreg, hregs, _⟩
      have hfind := find?_implicit_unique_n2 hvs.2.1 htp hnb hreg
      cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut ρ_out τ_in =>
        cases hbor : τ_in.hasBorrows with
        | true =>
          cases hed : τ_in.allRegions.eraseDups with
          | cons ρ_in rest =>
            cases rest with
            | nil =>
              let A₀_ref : LLBCSharp.RegionAbs := {
                absId := nestedTvarAbsId A.absId 0, regions := [ρ_out],
                vals := A.projs.flatMap (nested2OuterVal outerLoanOf τ_in), projs := [],
                waitsOn := [], edgeOutTys := [(nestedTvarAbsId A.absId 1, [])], noPureShr := A.noPureShr }
              let A₁_ref : LLBCSharp.RegionAbs := {
                absId := nestedTvarAbsId A.absId 1, regions := [ρ_in], vals := [],
                projs := A.projs.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in),
                waitsOn := [nestedTvarAbsId A.absId 0], edgeOutTys := [(nestedTvarAbsId A.absId 2, [])],
                noPureShr := A.noPureShr }
              let A₂_ref : LLBCSharp.RegionAbs := {
                absId := nestedTvarAbsId A.absId 2, regions := [ρ_in], vals := [],
                projs := A.projs.flatMap (nested2MainProj τ_in ρ_in),
                waitsOn := [nestedTvarAbsId A.absId 1], edgeOutTys := [], noPureShr := A.noPureShr }
              have hlist : substGRegionAbsListNested2 outerLoanOf tps θ A = [A₀_ref, A₁_ref, A₂_ref] := by
                simp [A₀_ref, A₁_ref, A₂_ref, substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor, hed]
              rw [hlist]
              simp only [hregs, hfind, hτs]
              rw [substGStateNested2_updateAbsProjs_implicit_nested2 outerLoanOf hvs hA himp huniq htp hnb hreg hregs hτs hbor hed projs']
              obtain ⟨hf₀, hf₁, hf₂⟩ := substGStateNested2_findAbs?_nested2 outerLoanOf hvs hA himp htp hnb hreg hregs hτs hbor hed
              have hu₀ := substGStateNested2_uniqueAbsAt outerLoanOf tps θ 0 (by omega) huniq
              have hu₁ := substGStateNested2_uniqueAbsAt outerLoanOf tps θ 1 (by omega) huniq
              have hu₂ := substGStateNested2_uniqueAbsAt outerLoanOf tps θ 2 (by omega) huniq
              have hne01 : nestedTvarAbsId A.absId 0 ≠ nestedTvarAbsId A.absId 1 :=
                fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
              have hne02 : nestedTvarAbsId A.absId 0 ≠ nestedTvarAbsId A.absId 2 :=
                fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
              have hne12 : nestedTvarAbsId A.absId 1 ≠ nestedTvarAbsId A.absId 2 :=
                fun h => by have := (nestedTvarAbsId_inj (by omega) (by omega) h).2; omega
              rcases hnodup A (gState_lookupAbs?_mem hA) himp with ⟨hnd_b, hnd_l⟩
              have hgb : ∃ dty, LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some dty := by
                rcases hval tp htp with ⟨h_cases, _⟩
                rcases h_cases with ⟨hb_f, _⟩ | ⟨_, _, ρ_i, hτs_i, _, _, _, _, _, _, hed_i, _, hgb_i⟩
                · rw [hτs] at hb_f; cases hb_f
                · rw [hτs] at hτs_i; cases hτs_i; rw [hed] at hed_i; cases hed_i; exact ⟨_, hgb_i⟩
              obtain ⟨dty, hdty⟩ := hgb
              have hpend₁ : A₁_ref.pendingProjLoansData.Nodup ∧ A₁_ref.pendingProjBorrowsData.Nodup :=
                ⟨pipe_pendingProjLoansData_nodup hinj hdty hnd_b, pipe_pendingProjBorrowsData_nodup hinj hdty hnd_l⟩
              have hpend₂ := main_no_pending_projs (ps := A.projs) (τ_in := τ_in) (ρ_in := ρ_in)
                (aid := nestedTvarAbsId A.absId 2) (w := [nestedTvarAbsId A.absId 1]) (e := []) (b := A.noPureShr)
              let vals₀' := projs'.flatMap (nested2OuterVal outerLoanOf τ_in)
              let projs₁' := projs'.flatMap (nested2PipeProj outerLoanOf τ_in ρ_in)
              let projs₂' := projs'.flatMap (nested2MainProj τ_in ρ_in)
              let k₁ := LLBCSharp.synthesizeAbsPermProjsITree A₂_ref projs₂' k_r
              let k₀ := LLBCSharp.synthesizeAbsPermProjsITree A₁_ref projs₁' k₁
              have hf₁' := findAbs?_updateAbsVals_ne hne01 vals₀' |>.trans hf₁
              have hf₂' := findAbs?_updateAbsProjs_ne hne12 projs₁' |>.trans
                (findAbs?_updateAbsVals_ne hne02 vals₀' |>.trans hf₂)
              have hp₀ := list_perm_flatMap_n2 hperm (nested2OuterVal outerLoanOf τ_in)
              have hp₁ := list_perm_flatMap_n2 hperm (nested2PipeProj outerLoanOf τ_in ρ_in)
              have hp₂ := list_perm_flatMap_n2 hperm (nested2MainProj τ_in ρ_in)
              have hu₁' := uniqueAbsAt_updateAbsVals_other (id₀ := nestedTvarAbsId A.absId 0) hu₁ vals₀'
              have hu₂' := uniqueAbsAt_updateAbsProjs_other (id₀ := nestedTvarAbsId A.absId 1)
                (uniqueAbsAt_updateAbsVals_other (id₀ := nestedTvarAbsId A.absId 0) hu₂ vals₀') projs₁'
              have hpend₂' : A₂_ref.pendingProjLoansData.Nodup ∧ A₂_ref.pendingProjBorrowsData.Nodup :=
                ⟨hpend₂.1 ▸ List.nodup_nil, hpend₂.2 ▸ List.nodup_nil⟩
              have hstep0 := LLBCSharp.StateRelITree.absPerm (A := A₀_ref) (vals' := vals₀') (k_r := k₀) hf₀ hp₀ hu₀
              have hstep1 := LLBCSharp.StateRelITree.absPermProjs (A := A₁_ref) (projs' := projs₁') (k_r := k₁) hf₁' hp₁ hpend₁ hu₁'
              have hstep2 := LLBCSharp.StateRelITree.absPermProjs (A := A₂_ref) (projs' := projs₂') (k_r := k_r) hf₂' hp₂ hpend₂' hu₂'
              refine ⟨.trans hstep0 (.trans hstep1 hstep2), ?_⟩
              exact .trans (h₀₁ := hstep0) (h₁₂ := .trans hstep1 hstep2)
                (.absPerm (A := A₀_ref) (hA := hf₀) (hperm := hp₀) (huniq := hu₀))
                (.trans (h₀₁ := hstep1) (h₁₂ := hstep2)
                  (.absPermProjs (A := A₁_ref) (hA := hf₁') (hperm := hp₁) (hpendNodup := hpend₁) (huniq := hu₁'))
                  (.absPermProjs (A := A₂_ref) (hA := hf₂') (hperm := hp₂) (hpendNodup := hpend₂') (huniq := hu₂')))
            | cons _ _ =>
              have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
                simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor, hed]
              rw [her, substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
              exact ⟨.refl _ _, .refl _ _⟩
          | nil =>
            have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
              simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor, hed]
            rw [her, substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
            exact ⟨.refl _ _, .refl _ _⟩
        | false =>
          have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
            simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs, hbor]
          rw [her, substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
          exact ⟨.refl _ _, .refl _ _⟩
      | _ =>
        have her : substGRegionAbsListNested2 outerLoanOf tps θ A = [] := by
          simp [substGRegionAbsListNested2, himp, hregs, hfind, hτs]
        rw [her, substGStateNested2_updateAbsProjs_implicit_erased outerLoanOf tps θ hA himp her huniq projs']
        exact ⟨.refl _ _, .refl _ _⟩
    · have himpf : A.isImplicit = false := Bool.eq_false_iff.mpr himp
      dsimp only [StateRelGen.validNested2] at hv
      have hnp : (A.projs.all fun p => !p.isPending) = true := hv.resolve_left (by simp [himpf])
      simp only [himpf, Bool.false_eq_true, ↓reduceIte]
      have hf_c := substGStateNested2_findAbs?_explicit outerLoanOf tps θ hA himpf
      rw [hf_c]; dsimp only
      rw [substGStateNested2_updateAbsProjs_explicit outerLoanOf tps θ hA himpf huniq projs']
      have hpend := explicit_no_pending_projs_n2 (tps := tps) (θ := θ) hnp
        (aid := nestedTvarAbsId A.absId 0) (regs := A.regions)
        (vals := A.vals.map (substGValNested2 outerLoanOf θ))
        (w := A.waitsOn.map (nestedTvarAbsId · 0))
        (e := A.edgeOutIds.map fun wid => (nestedTvarAbsId wid 0, []))
        (b := A.noPureShr)
      have hu_c := substGStateNested2_uniqueAbsAt outerLoanOf tps θ 0 (by omega) huniq
      let Ac : LLBCSharp.RegionAbs := {
        absId := nestedTvarAbsId A.absId 0, regions := A.regions,
        vals := A.vals.map (substGValNested2 outerLoanOf θ),
        projs := A.projs.filterMap (substGAbsProj? tps θ),
        waitsOn := A.waitsOn.map (nestedTvarAbsId · 0),
        edgeOutTys := A.edgeOutIds.map fun wid => (nestedTvarAbsId wid 0, []),
        noPureShr := A.noPureShr }
      have hp_c := hperm.filterMap (substGAbsProj? tps θ)
      have hpend_c : Ac.pendingProjLoansData.Nodup ∧ Ac.pendingProjBorrowsData.Nodup :=
        ⟨hpend.1 ▸ List.nodup_nil, hpend.2 ▸ List.nodup_nil⟩
      refine ⟨LLBCSharp.StateRelITree.absPermProjs (A := Ac) (k_r := k_r) hf_c hp_c hpend_c hu_c, ?_⟩
      exact .absPermProjs (A := Ac) (hA := hf_c) (hperm := hp_c) (hpendNodup := hpend_c) (huniq := hu_c)
  | toAbsSymB | substLoan | reborrowMutBorrow
  | mergeAbs | mergeAbsWaits | mergeParentChildWaits
  | absPerm | absClearValue | absTaintNoPureShr
  | dropStaticMut | dropStaticLoanMut | dropStaticShr
  | dropStaticLoanShr | clearStaticAbs | introEmptyAbs => cases hv

theorem stateRelGen_substNested2 {E : Effect} {R : Type}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (hinj : Function.Injective outerLoanOf)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ)
    {Ω₀ Ω₁ : GState} (h : StateRelGen tps Ω₀ Ω₁) (hv : h.validNested2 tps θ)
    (hvs : ValidAbsShapeNested2 tps Ω₀)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω₀)
    (hnodup : ImplicitProjSymsNodup Ω₀)
    (k_r : LLBCSharp.ContITree E R) :
    LLBCSharp.StateRelITree (substGStateNested2 outerLoanOf tps θ Ω₀)
      (substGStateNested2 outerLoanOf tps θ Ω₁) k_r
      (synthStateRelGenITreeNested2 outerLoanOf tps θ h k_r) :=
  (stateRelGen_substNested2_taintOk outerLoanOf hinj hval h hv hvs hdisj hnodup k_r []).choose

end Nested2StateRel

end LeanDev.LLBCSharp.Generic
