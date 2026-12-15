import LeanDev.LLBCSharp.Generic.SubstTop

/-!
# Expand-Mode Top-Level Generic Borrow-Checking Substitution (`SubstTopExpand.lean`)

Companion to `SubstTop.lean` supporting `expandRefMut = true` with a parametric
`loanOf : LLBCSharp.SymId → LLBC.Loan` (needed when mutable-reference type arguments such as
`&'a mut Int` instantiate `flatTvarShapeOk true ... = true`), for flat `GenDeriv`s without
`.callSymbolic`, `.postSplitPendingAndClear`, `.endAbstraction*` / `.splitPendingMutBorrow`, or
`.mergeAbs*`.

Exports:
- `lowerReorgGenContExpand`, `ReorgGen.noAbsEndOrSplit`, `reorgGen_subst_itree_expand`
- `StateRelGen.noMerge`, `stateRelGen_substWith_noMerge`
- `synthSymEvalStmtGenITreeExpand`, `symEvalStmtGen_validExpand`, `symEvalStmtGen_substExpand`
- `FunDeclFlatSubstWFExpand`, `GenDerivFlatExitValidExpand`, `synthExitContsFlatExpand`,
  `synthGenFnSemFlatExpand`, `borrowChecksSem_of_genDeriv_flat_expand_with`,
  `borrowChecksSafeNested_of_genDeriv_flat_expand_with`
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: `expandRefMut = true` Lowering Helpers -/

private theorem list_eq_singleton_headD {α : Type _} :
    ∀ (xs : List α) (d : α), xs.length = 1 → [xs.headD d] = xs
  | [_], _, _ => rfl

private theorem lookup_map_snd {α β γ : Type} [BEq α] [LawfulBEq α] (f : β → γ) (q : α) :
    ∀ xs : List (α × β), (xs.map fun (k, v) => (k, f v)).lookup q = (xs.lookup q).map f
  | [] => rfl
  | (k, v) :: rest => by
    simp only [List.map_cons, List.lookup]
    cases q == k
    · exact lookup_map_snd f q rest
    · rfl

private theorem substGAbsProj?_noPendingProjBorrows_expand {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (hsub : substGAbsProj? tps θ p = some pc)
    (hp : pc.isPendingProjBorrows = true) (hl : pc.containsLoan ℓ = true) :
    p = .pendingProjBorrows ℓ p.ty p.regions := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjLoans _ _ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; cases hp
  | pendingProjBorrows ℓ' τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub
      simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hl
      subst hl; rfl

private theorem substGStateWith_noPendingProjBorrows_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hno : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions)) :
    ∀ Bc ∈ (substGStateWith true loanOf tps θ Ω).abs,
      ∀ pc ∈ Bc.projs, ¬ (pc.isPendingProjBorrows = true ∧ pc.containsLoan ℓ = true) := by
  intro Bc hBc pc hpc ⟨hp, hl⟩
  simp only [substGStateWith, List.mem_filterMap] at hBc
  rcases hBc with ⟨B, hB, hsubB⟩
  dsimp only [substGRegionAbsWith?] at hsubB
  by_cases her : B.isErased tps θ
  · simp [her] at hsubB
  · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubB
    subst hsubB
    simp only [List.mem_filterMap] at hpc
    rcases hpc with ⟨p, hpB, hsubp⟩
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ =>
      dsimp only [] at hsubp
      split at hsubp
      · split at hsubp
        · cases hsubp
        · exact hno B hB _ hpB (substGAbsProj?_noPendingProjBorrows_expand hsubp hp hl)
      · exact hno B hB _ hpB (substGAbsProj?_noPendingProjBorrows_expand hsubp hp hl)
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact hno B hB _ hpB (substGAbsProj?_noPendingProjBorrows_expand hsubp hp hl)

private theorem updateHole?_preserves_uniqueAbsIn_expand {Ω Ω' : GState} {h h₀ : GHole} {w : GVal}
    (hupd : Ω.updateHole? h w = some Ω') (huniq : h₀.UniqueAbsIn Ω) :
    h₀.UniqueAbsIn Ω' := by
  dsimp only [GHole.UniqueAbsIn] at huniq ⊢
  cases heq : h₀.absId? with
  | none => trivial
  | some aid =>
    rw [heq] at huniq
    cases h with
    | inVar id hv =>
      dsimp only [GState.updateHole?] at hupd
      cases hlook : Ω.lookupIdent? id with
      | none => simp [hlook] at hupd
      | some v =>
        simp only [hlook, Option.bind_some] at hupd
        cases hval : hv.updateVal? v w with
        | none => simp [hval] at hupd
        | some v' =>
          simp only [hval, Option.map_some, Option.some.injEq] at hupd
          subst hupd; exact huniq
    | inAbs aid' idx hv =>
      dsimp only [GState.updateHole?] at hupd
      cases hfind : Ω.lookupAbs? aid' with
      | none => simp [hfind] at hupd
      | some A =>
        simp only [hfind, Option.bind_some] at hupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte] at hupd
          cases hget : A.vals[idx]? with
          | none => simp [hget] at hupd
          | some v =>
            simp only [hget, Option.bind_some] at hupd
            cases hval : hv.updateVal? v w with
            | none => simp [hval] at hupd
            | some v' =>
              simp only [hval, Option.map_some, Option.some.injEq] at hupd
              subst hupd
              dsimp only [GState.UniqueAbsAt, GState.updateAbsVals] at huniq ⊢
              rw [← List.countP_eq_length_filter] at huniq ⊢
              rw [List.countP_map]
              have hfn :
                  ((fun C : GRegionAbs => C.absId == aid) ∘
                    fun B : GRegionAbs => if B.absId == aid' then { B with vals := A.vals.set idx v' } else B) =
                  (fun B : GRegionAbs => B.absId == aid) := by
                funext B
                dsimp only [Function.comp_def]
                by_cases hB : B.absId == aid' <;> simp [hB]
              rw [hfn]
              exact huniq
        · simp [hlt] at hupd
    | _ => simp [GState.updateHole?] at hupd

private theorem substGRegionAbsWith?_absId_expand (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) (Ac : LLBCSharp.RegionAbs)
    (h : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac) :
    Ac.absId = A.absId := by
  dsimp only [substGRegionAbsWith?] at h
  by_cases her : A.isErased tps θ
  · simp [her] at h
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h; rfl

/-- Computably compute `(pairs, shrPairs)` for a non-pending `ReleaseAbsValsGen`
    under `expandRefMut = true`. -/
def lowerReleaseValsExpand {tps : List TyParamDecl} (θ : TySubst) :
    ∀ {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω_g vs Ω_g' rels →
      List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty) ×
      List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)
  | _, _, _, _, .nil _ => ([], [])
  | _, _, _, _, .plain _ hrest => lowerReleaseValsExpand θ hrest
  | _, _, _, _, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) _ hrest =>
    let (ps, sps) := lowerReleaseValsExpand θ hrest
    (ps, (u, ℓ, substGTySym θ τ) :: sps)
  | _, _, _, _, .mutBorrow (u := u) (σ := σ) (τ := τ) _ _ _ _ _ _ _ hrest =>
    let (ps, sps) := lowerReleaseValsExpand θ hrest
    ((u, σ, substGTySym θ τ) :: ps, sps)
  | _, _, _, _, .mutBorrowPending .. => ([], [])

private theorem lowerReleaseValsExpand_sound (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (hrel : ReleaseAbsValsGen tps Ω vs Ω' rels),
      hrel.noPending →
      LLBCSharp.ReleaseAbsValsI
        (substGStateWith true loanOf tps θ Ω)
        (vs.map (substGValWith true loanOf θ))
        (substGStateWith true loanOf tps θ Ω')
        (lowerReleaseValsExpand θ hrel).1
        (lowerReleaseValsExpand θ hrel).2
  | _, _, _, _, .nil _, _ => LLBCSharp.ReleaseAbsValsI.nil _
  | _, _, _, _, .plain hplain hrest, hnp =>
    LLBCSharp.ReleaseAbsValsI.plain
      (substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows true loanOf θ hplain)
      (lowerReleaseValsExpand_sound loanOf hval hrest hnp)
  | Ω, _, _, _, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) hfresh hrest, hnp => by
    have hrest' := lowerReleaseValsExpand_sound loanOf hval hrest hnp
    have hfresh' : (substGStateWith true loanOf tps θ Ω) (.unnamed u) = none := by
      simp [substGStateWith_lookupIdent?, hfresh]
    rw [substGStateWith_setIdent] at hrest'
    exact LLBCSharp.ReleaseAbsValsI.sharedBorrow hfresh' hrest'
  | Ω, _, _, _, .mutBorrow (v' := v') (u := u) (σ := σ) (τ := τ)
      hfreshAnon hfreshSym hnonNested hsize hty hv' hnr hrest, hnp => by
    have hrest' := lowerReleaseValsExpand_sound loanOf hval hrest hnp
    have hfreshAnon' : (substGStateWith true loanOf tps θ Ω) (.unnamed u) = none := by
      simp [substGStateWith_lookupIdent?, hfreshAnon]
    have hfreshSym' := substGStateWith_freshSym true loanOf tps θ hfreshSym
    rw [substGStateWith_setIdent] at hrest'
    have hb_false := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnonNested
    have hty_eq := eq_of_eqUpToRegions_of_hasBorrows_false
      (LLBCSharp.EqUpToRegions.trans (substGValWith_ty true loanOf θ v')
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
      hb_false (substGTySym_noRawPtrRegions_of_gen hval τ hnr hnonNested)
    exact LLBCSharp.ReleaseAbsValsI.mutBorrow hfreshAnon' hfreshSym' hrest'
      (substGValWith_sizeof_of_sizeEq true loanOf θ (sizeEqBool_sound hsize))
      hty_eq
      (substGValWith_isPlainOrIgnored_of_isPlainOrIgnored true loanOf θ hv')
      (by simp [hb_false])
  | _, _, _, _, .mutBorrowPending .., hnp => False.elim hnp

/-- Condition that a `ReorgGen` derivation does not use abstraction release or split-pending rules. -/
def ReorgGen.noAbsEndOrSplit {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState}, ReorgGen tps Ω Ω' → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.noAbsEndOrSplit ∧ h₁₂.noAbsEndOrSplit
  | _, _, .endMutBorrow .. => True
  | _, _, .endShrBorrow .. => True
  | _, _, .endSharedLoan .. => True
  | _, _, .activateReserved .. => True
  | _, _, .endAbstraction .. => False
  | _, _, .endAbstractionNested .. => False
  | _, _, .splitPendingMutBorrow .. => False
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut .. => True
  | _, _, .dropStaticLoanShr .. => False
  | _, _, .freezeStatic .. => True
  | _, _, .clearStaticAbs .. => True

/-- Condition that a `ReorgGen` derivation lowers computably under `expandRefMut = true`
    (including `.endAbstraction` with `A.projs = []` and translatable shared-borrow releases,
    plus `'static` loan/borrow drop & freeze/clear rules). -/
def ReorgGen.canLowerExpand (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState}, ReorgGen tps Ω Ω' → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ =>
    h₀₁.canLowerExpand loanOf tps θ ∧ h₁₂.canLowerExpand loanOf tps θ
  | _, _, .endMutBorrow .. => True
  | _, _, .endShrBorrow .. => True
  | _, _, .endSharedLoan .. => True
  | _, _, .activateReserved .. => True
  | Ω, _, .endAbstraction (A := A) _ _ _ _ _ hrel _ _ _ =>
    A.isErased tps θ = false →
    let Ω_rem := (substGStateWith true loanOf tps θ Ω).removeAbs A.absId
    let (_, shrPairs) := lowerReleaseValsExpand θ hrel
    canBindShrReleases Ω_rem shrPairs = true
  | _, _, .endAbstractionNested .. => False
  | _, _, .splitPendingMutBorrow .. => False
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut .. => True
  | _, _, .dropStaticLoanShr .. => False
  | _, _, .freezeStatic .. => True
  | _, _, .clearStaticAbs .. => True

/-- Lower a `ReorgGen` derivation (without `.endAbstractionNested` / `.splitPendingMutBorrow`)
    into a concrete ITree continuation transformer for `expandRefMut = true`. -/
noncomputable def lowerReorgGenContExpand {E : Effect.{0}} {R : Type}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ →
      (LLBCSharp.ContITree E R → LLBCSharp.ContITree E R)
  | _, _, .refl _ => fun k => k
  | _, _, .trans h₀₁ h₁₂ => fun k =>
    lowerReorgGenContExpand loanOf tps θ h₀₁ (lowerReorgGenContExpand loanOf tps θ h₁₂ k)
  | Ω, _, .endMutBorrow (h_loan := h_loan) (h_borrow := h_borrow) .. =>
    LLBCSharp.applyReorgEndMutITree (substGStateWith true loanOf tps θ Ω)
      (substGHole h_loan) (substGHole h_borrow)
  | _, _, .endShrBorrow .. => fun k => k
  | Ω, _, .endSharedLoan (h := h) .. =>
    LLBCSharp.applyReorgEndShrLoanITree (substGStateWith true loanOf tps θ Ω) (substGHole h)
  | _, _, .activateReserved .. => fun k => k
  | Ω, _, .endAbstraction (A := A) _ _ _ _ _ hrel _ _ _ =>
    if A.isErased tps θ then
      fun k => k
    else
      let keepIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      match substGRegionAbsWith? true loanOf tps θ keepIds A with
      | none => fun k => k
      | some Ac =>
        let Ω_rem := (substGStateWith true loanOf tps θ Ω).removeAbs A.absId
        let (pairs, shrPairs) := lowerReleaseValsExpand θ hrel
        let K_shr := (bindShrReleasesITree? Ω_rem shrPairs).getD id
        fun k => LLBCSharp.applyReorgEndAbsITree Ac [] pairs (K_shr k)
  | _, _, .endAbstractionNested .. => fun k => k
  | _, _, .splitPendingMutBorrow .. => fun k => k
  | _, _, .dropStaticMut .. => fun k => k
  | _, _, .dropStaticLoanMut .. => fun k => k
  | _, _, .dropStaticLoanShr .. => fun k => k
  | _, _, .freezeStatic .. => fun k => k
  | _, _, .clearStaticAbs .. => fun k => k

/-- Computable ITree reorganization simulation for `ReorgGen` when `expandRefMut = true`. -/
theorem reorgGen_subst_itree_expand {E : Effect} {R : Type}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁),
      ErasedAbsEmptyVals tps θ Ω₀ → h.canLowerExpand loanOf tps θ →
      h.validForConcrete true loanOf tps θ →
      ∀ (k : LLBCSharp.ContITree E R),
        LLBCSharp.ReorgITree (substGStateWith true loanOf tps θ Ω₀)
          (substGStateWith true loanOf tps θ Ω₁)
          k (lowerReorgGenContExpand loanOf tps θ h k)
  | _, _, .refl _, _, _, _, _ => LLBCSharp.ReorgITreeM.none
  | _, _, .trans h₀₁ h₁₂, her, hna, hvc, k => by
    have her₁ := reorgGen_erasedAbsEmptyVals true loanOf tps θ h₀₁ her hvc.1
    exact LLBCSharp.ReorgITreeM.seq
      (reorgGen_subst_itree_expand loanOf hval h₀₁ her hna.1 hvc.1
        (lowerReorgGenContExpand loanOf tps θ h₁₂ k))
      (reorgGen_subst_itree_expand loanOf hval h₁₂ her₁ hna.2 hvc.2 k)
  | Ω, _, .endMutBorrow (τ := τ) (v := v)
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hty hplain hnr huniq hnoPend hnotStatic,
      her, _, hvc, _ => by
    have hclean_loan := lookupHole?_some_isRootedClean hloan
    have hclean_bor := lookupHole?_some_isRootedClean hbor
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hupd₁_c := substGStateWith_updateHole? true loanOf tps θ her huniq_b hupd₁
    have hbot : substGValWith true loanOf θ (.bot (.refMut 0 v.ty)) =
        .bot (.refMut 0 (substGValWith true loanOf θ v).ty) := by
      simp [substGValWith, substGValWith_ty_eq true loanOf θ v hvc]
    rw [hbot] at hupd₁_c
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    have huniq_l₁ := updateHole?_preserves_uniqueAbsIn_expand hupd₁ huniq
    have hupd₂_c := substGStateWith_updateHole? true loanOf tps θ her₁ huniq_l₁ hupd₂
    have hloan_c := substGStateWith_lookupHole? true loanOf tps θ her hloan
    have hbor_c := substGStateWith_lookupHole? true loanOf tps θ her hbor
    dsimp only [substGValWith] at hloan_c hbor_c
    exact LLBCSharp.ReorgITreeM.endMutBorrow hloan_c hbor_c
      (by simpa [substGHole_insideBorrowedValue hclean_bor] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean_bor] using hnotInAbs)
      (substGValWith_canEndMutBor true loanOf θ hvalid)
      hupd₁_c hupd₂_c
      (substGValWith_sizeof_of_sizeEq true loanOf θ (sizeEqBool_sound hsize))
      (fun hAbs => by
        rw [substGHole_insideAbs hclean_loan] at hAbs
        exact substGValWith_hasPlainTy true loanOf hval (hplain hAbs).1 hty (hplain hAbs).2
          (noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ (hnr hAbs) (hplain hAbs).2))
      (substGStateWith_uniqueAbsIn true loanOf tps θ hclean_loan huniq)
      (by simpa [LLBCSharp.eqUpToRegions_eraseRegions_left_iff] using
          LLBCSharp.EqUpToRegions.trans (substGValWith_ty true loanOf θ v)
            (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
      (substGStateWith_noPendingProjBorrows_expand loanOf tps θ hnoPend)
      (fun hAbs => by
        rw [substGHole_insideAbs hclean_loan] at hAbs
        simp [substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval (hplain hAbs).2])
      (substGHole_insideStaticAbs_false true loanOf (fun _ htp => hval.not_containsStatic htp)
        hclean_loan huniq hnotStatic)
  | Ω, _, .endShrBorrow hlook hv hnotInBor hnotInAbs hloan hupd, her, _, _, _ => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hupd_c := substGStateWith_updateHole? true loanOf tps θ her huniq hupd
    have hlook_c := substGStateWith_lookupHole? true loanOf tps θ her hlook
    have hloan_c := substGStateWith_lookupHole? true loanOf tps θ her hloan
    dsimp only [substGValWith] at hloan_c
    rcases hv with ⟨τ_b, rfl | rfl⟩
    · exact LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlook_c
        ⟨substGTySym θ τ_b, Or.inl rfl⟩
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        hloan_c hupd_c
    · exact LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlook_c
        ⟨substGTySym θ τ_b, Or.inr rfl⟩
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        hloan_c hupd_c
  | Ω, _, .endSharedLoan hlook hnoBor hupd hfres_abs hnoTopBsr huniq hnotTopStatic, her, _, hvc, _ => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have hlook_c := substGStateWith_lookupHole? true loanOf tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    refine LLBCSharp.ReorgITreeM.endSharedLoan hlook_c
      (substGStateWith_not_containsBorrowShrRes true loanOf tps θ hnoBor)
      (substGStateWith_updateHole? true loanOf tps θ her huniq hupd)
      ?_ (substGStateWith_uniqueAbsIn true loanOf tps θ hclean huniq) ?_
      (fun hst => by
        rw [substGHole_insideSharedValue hclean]
        exact hnotTopStatic (substGHole_insideStaticAbs_imp_true true loanOf
          (fun _ htp => hval.not_containsStatic htp) hclean huniq hst))
    · intro hAbs
      rw [substGHole_insideAbs hclean] at hAbs
      exact substGStateWith_freshLoan true loanOf tps θ (fun _ => hvc hAbs rfl) (hfres_abs hAbs)
    · intro hAbs
      rw [substGHole_insideAbs hclean] at hAbs
      simpa [substGValWith_hasTopBorrowShrRes] using hnoTopBsr hAbs
  | Ω, _, .activateReserved (Ω₁ := Ω₁) (Ω₃ := Ω₃) (v := v) hloan hbor hloanNotAbs hborNotAbs hvalid
      hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty, her, _, hvc, _ => by
    have hclean_l := lookupHole?_some_isRootedClean hloan
    have hclean_b := lookupHole?_some_isRootedClean hbor
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hborNotAbs
    have hclear₁_c := substGStateWith_updateHole? true loanOf tps θ her huniq_b hclear₁
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hclear₁
    have huniq_l₁ := GHole.uniqueAbsIn_of_insideAbs_false Ω₁ hloanNotAbs
    have hclear₂_c := substGStateWith_updateHole? true loanOf tps θ her₁ huniq_l₁ hclear₂
    have hupd₁_c := substGStateWith_updateHole? true loanOf tps θ her huniq_b hupd₁
    have her₃ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    have huniq_l₃ := GHole.uniqueAbsIn_of_insideAbs_false Ω₃ hloanNotAbs
    have hupd₂_c := substGStateWith_updateHole? true loanOf tps θ her₃ huniq_l₃ hupd₂
    have hloan_c := substGStateWith_lookupHole? true loanOf tps θ her hloan
    have hbor_c := substGStateWith_lookupHole? true loanOf tps θ her hbor
    dsimp only [substGValWith] at hloan_c hbor_c hclear₁_c hupd₁_c hupd₂_c
    exact LLBCSharp.ReorgITreeM.activateReserved hloan_c hbor_c
      (by simpa [substGHole_insideAbs hclean_l] using hloanNotAbs)
      (by simpa [substGHole_insideAbs hclean_b] using hborNotAbs)
      (substGValWith_canEndMutBor true loanOf θ hvalid)
      (by simpa [substGHole_insideSharedValue hclean_l] using hnotInShr)
      hclear₁_c hclear₂_c
      (substGStateWith_freshLoan true loanOf tps θ (fun _ => hvc rfl) hnoLoan)
      hupd₁_c hupd₂_c
      (substGValWith_sizeof_of_sizeEq true loanOf θ (sizeEqBool_sound hsize))
      (by rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
          exact LLBCSharp.EqUpToRegions.trans (substGValWith_ty true loanOf θ v)
            (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
  | Ω, _, .endAbstraction (A := A) hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq hnotStatic,
      her, hcan, hvc, k => by
    dsimp only [lowerReorgGenContExpand]
    by_cases hAe : A.isErased tps θ
    · simp only [hAe, ↓reduceIte]
      have hvals : A.vals = [] := (her A (List.mem_of_find?_eq_some hA) hAe).1
      rw [hvals] at hrel
      cases hrel
      rw [substGStateWith_removeAbs_of_erased true loanOf tps θ hA huniq hAe]
      exact LLBCSharp.ReorgITreeM.none
    · have hAner : A.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
      simp only [hAner, Bool.false_eq_true, ↓reduceIte]
      have hfind := substGStateWith_findAbs?_of_not_erased true loanOf tps θ hA hAner
      dsimp only [] at hfind
      cases hsubA : substGRegionAbsWith? true loanOf tps θ
          ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
      | none =>
        dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
      | some Ac =>
        dsimp only []
        rw [hsubA] at hfind
        have hAc_id := substGRegionAbsWith?_absId_expand true loanOf tps θ _ A Ac hsubA
        have hAc_notStatic : Ac.isStatic = false := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
          subst hsubA
          dsimp only [LLBCSharp.RegionAbs.isStatic]
          rw [beq_eq_false_iff_ne]
          intro heq
          have hfc := flatMap_mapRegion_containsStatic_false
            (fun _ htp => hval.not_containsStatic htp) hnotStatic
          rw [heq] at hfc; cases hfc
        have hAc_waits : Ac.waitsOn = [] := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
          subst hsubA; simp [hwaits]
        have hAc_projs : Ac.projs = [] := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
            Option.some.injEq] at hsubA
          subst hsubA; simp
        have hAc_vals : Ac.vals = A.vals.map (substGValWith true loanOf θ) := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
            Option.some.injEq] at hsubA
          subst hsubA; simp
        have hAc_noLoans := substGRegionAbsWith?_hasNoActiveLoans true loanOf tps θ _ hsubA
          hnoLoans hprojs
        have hnoWaiter_c : ∀ Cc ∈ (substGStateWith true loanOf tps θ Ω).abs, A.absId ∉ Cc.waitsOn := by
          intro Cc hCc hmem
          simp only [substGStateWith, List.mem_filterMap] at hCc
          rcases hCc with ⟨C, hC, hsubC⟩
          dsimp only [substGRegionAbsWith?] at hsubC
          by_cases herC : C.isErased tps θ
          · simp [herC] at hsubC
          · have herCf : C.isErased tps θ = false := Bool.eq_false_iff.mpr herC
            simp only [herCf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubC
            subst hsubC
            simp only [List.mem_filter] at hmem
            exact hnoWaiter C hC hmem.1
        have huniq_c : (substGStateWith true loanOf tps θ Ω).UniqueAbsAt Ac.absId := by
          rw [hAc_id]
          exact substGStateWith_uniqueAbsAt true loanOf tps θ huniq
        have hrem := substGStateWith_removeAbs_of_not_erased true loanOf tps θ
          hA hAner (fun C hC _ => hnoWaiter C hC) hnoEdgeOut
        have hrel_c := lowerReleaseValsExpand_sound loanOf hval hrel (hvc rfl)
        have hcan_shr := hcan hAner
        have hsome_shr := bindShrReleasesITree?_isSome_of_canBindShrReleases (E := E) (R := R) hcan_shr
        obtain ⟨K_shr, hK_shr⟩ := Option.isSome_iff_exists.mp hsome_shr
        have hbind_shr := bindShrReleasesITree_of_bindShrReleasesITree? hK_shr k
        rw [hK_shr]
        dsimp only [Option.getD]
        generalize lowerReleaseValsExpand θ hrel = res at hrel_c hbind_shr ⊢
        rw [hrem, ← hAc_id, ← hAc_vals] at hrel_c
        rw [← hAc_id] at hfind hnoWaiter_c hbind_shr
        exact LLBCSharp.ReorgITreeM.endAbstraction (Or.inr rfl) hfind hAc_noLoans hAc_waits
          hnoWaiter_c hrel_c (hAc_projs ▸ LLBCSharp.ReleaseAbsProjsI.nil _) hbind_shr
          huniq_c hAc_notStatic
  | _, _, .endAbstractionNested .., _, hna, _, _ => False.elim hna
  | _, _, .splitPendingMutBorrow .., _, hna, _, _ => False.elim hna
  | Ω, _, .dropStaticMut (v_plain := v_plain) (A := A) (τ := τ) (ℓ := ℓ)
      hlook hnotInBor hnotInAbs hplain hA hnotImp hregs hnoImpStatic hloan hnoBor hnr hupd, her, _, _, _ => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hlook_c := substGStateWith_lookupHole? true loanOf tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    have hupd_c := substGStateWith_updateHole? true loanOf tps θ her huniq_b hupd
    have hbot : substGValWith true loanOf θ (.bot (.refMut 0 v_plain.ty)) =
        .bot (.refMut 0 (substGValWith true loanOf θ v_plain).ty) := by
      simp [substGValWith, substGValWith_ty_eq_of_isPlain true loanOf θ hplain]
    rw [hbot] at hupd_c
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    cases hsubA : substGRegionAbsWith? true loanOf tps θ keptIds A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
    | some Ac =>
      have hAc_mem : Ac ∈ (substGStateWith true loanOf tps θ Ω).abs :=
        List.mem_filterMap.mpr ⟨A, hA, hsubA⟩
      have hAc_static : Ac.isStatic = true := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        simp [LLBCSharp.RegionAbs.isStatic, hregs,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
      have hloan_c : LLBCSharp.Val.loanMut ℓ (substGTySym θ τ) ∈ Ac.vals := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        exact List.mem_append_left _
          (by simpa [substGValWith] using List.mem_map_of_mem (f := substGValWith true loanOf θ) hloan)
      exact LLBCSharp.ReorgITreeM.dropStaticMut hlook_c
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        (substGValWith_isPlainVal_of_isPlain true loanOf θ hplain)
        hAc_mem hAc_static hloan_c
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        (substGTySym_noRawPtrRegions hval τ hnr)
        hupd_c
  | Ω, _, .dropStaticLoanMut (A := A) (ℓ := ℓ) (τ := τ) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpStatic hvals hnoBor hfreshLoan huniq, _, _, hvc, _ => by
    dsimp only [lowerReorgGenContExpand]
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    obtain ⟨Ac, hsubA, hupd_eq⟩ :=
      substGStateWith_updateAbsVals true loanOf tps θ hA huniq hAner (pre ++ suf)
    have hdrop_nil : Ac.vals.drop A.vals.length = [] := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp
    rw [hdrop_nil, List.append_nil, List.map_append] at hupd_eq
    have hAc_id : Ac.absId = A.absId :=
      substGRegionAbsWith?_absId_expand true loanOf tps θ _ A Ac hsubA
    have hfind : (substGStateWith true loanOf tps θ Ω).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]
      have hf := substGStateWith_findAbs?_of_not_erased true loanOf tps θ hA hAner
      dsimp only [] at hf; rwa [hsubA] at hf
    have hAc_static : Ac.isStatic = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      simp [LLBCSharp.RegionAbs.isStatic, hregs,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    have hAc_vals : Ac.vals = pre.map (substGValWith true loanOf θ) ++
        [.loanMut ℓ (substGTySym θ τ)] ++ suf.map (substGValWith true loanOf θ) := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp [hvals, substGValWith]
    have hfresh_c := substGStateWith_freshLoan true loanOf tps θ hvc hfreshLoan
    rw [hupd_eq, ← hAc_id] at hfresh_c
    rw [hupd_eq, ← hAc_id]
    exact LLBCSharp.ReorgITreeM.dropStaticLoanMut hfind hAc_static hAc_vals
      (substGStateWith_not_containsBorrowMut true loanOf tps θ hvc hnoBor)
      hfresh_c
      (hAc_id ▸ substGStateWith_uniqueAbsAt true loanOf tps θ huniq)
  | _, _, .dropStaticLoanShr .., _, hna, _, _ => False.elim hna
  | Ω, _, .freezeStatic (Ω₁ := Ω₁) (ℓ_leak := ℓ_leak) (ℓ_s := ℓ_s) (v_plain := v_plain)
      (A := A) (τ := τ) (pre := pre) (suf := suf)
      hlook hnotInBor hnotInAbs hplain hty hupd hnoBorMut hA hnotImp hregs hprojs hnoImpStatic
      hvals hnoBor hnr huniq hfreshLeak hnoBorRes, her, _, hvc, _ => by
    dsimp only [lowerReorgGenContExpand]
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hlook_c := substGStateWith_lookupHole? true loanOf tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    have hupd_c := substGStateWith_updateHole? true loanOf tps θ her huniq_b hupd
    have hbot : substGValWith true loanOf θ (.bot (.refMut 0 v_plain.ty)) =
        .bot (.refMut 0 (substGValWith true loanOf θ v_plain).ty) := by
      simp [substGValWith, substGValWith_ty_eq_of_isPlain true loanOf θ hplain]
    rw [hbot] at hupd_c
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    obtain ⟨Ac, hsubA, hupd_vals⟩ :=
      substGStateWith_updateAbsVals true loanOf tps θ hA huniq hAner
        (pre ++ [.loanShr ℓ_s v_plain] ++ suf)
    obtain ⟨Ac₀, hsubA₀, hupd_vals₀⟩ :=
      substGStateWith_updateAbsVals true loanOf tps θ hA huniq hAner (pre ++ suf)
    have hAc₀_eq : Ac₀ = Ac := Option.some.inj (hsubA₀.symm.trans hsubA)
    rw [hAc₀_eq] at hupd_vals₀
    have hdrop_nil : Ac.vals.drop A.vals.length = [] := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp
    rw [hdrop_nil, List.append_nil] at hupd_vals hupd_vals₀
    have hAc_id : Ac.absId = A.absId :=
      substGRegionAbsWith?_absId_expand true loanOf tps θ _ A Ac hsubA
    have hfind : (substGStateWith true loanOf tps θ Ω₁).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]
      have hf := substGStateWith_findAbs?_of_not_erased true loanOf tps θ hA hAner
      dsimp only [] at hf; rwa [hsubA] at hf
    have hAc_static : Ac.isStatic = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      simp [LLBCSharp.RegionAbs.isStatic, hregs,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    have hAc_vals : Ac.vals = pre.map (substGValWith true loanOf θ) ++
        [.loanMut ℓ_leak (substGTySym θ τ)] ++ suf.map (substGValWith true loanOf θ) := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA; simp [hvals, substGValWith]
    have hfresh_c := substGStateWith_freshLoan true loanOf tps θ hvc hfreshLeak
    rw [hupd_vals₀, List.map_append, ← hAc_id] at hfresh_c
    rw [hupd_vals, List.map_append, List.map_append, ← hAc_id]
    dsimp only [List.map, substGValWith]
    exact LLBCSharp.ReorgITreeM.freezeStatic hlook_c
      (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
      (substGValWith_hasPlainTy true loanOf hval hplain hty hnoBor hnr)
      hupd_c
      (substGStateWith_not_containsBorrowMut true loanOf tps θ hvc hnoBorMut)
      hfind hAc_static hAc_vals
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (substGTySym_noRawPtrRegions hval τ hnr)
      (hAc_id ▸ substGStateWith_uniqueAbsAt true loanOf tps θ huniq)
      hfresh_c
      (substGStateWith_not_containsBorrowRes true loanOf tps θ hnoBorRes)
  | Ω, _, .clearStaticAbs (A := A)
      hA hnotImp hregs hnoImpStatic hempty hwaits hnoWaiter hnoEdgeOut huniq, _, _, _, _ => by
    dsimp only [lowerReorgGenContExpand]
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    have hrem := substGStateWith_removeAbs_of_not_erased true loanOf tps θ
      hA hAner (fun C hC _ => hnoWaiter C hC) hnoEdgeOut
    cases hsubA : substGRegionAbsWith? true loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
    | some Ac =>
      have hAc_id : Ac.absId = A.absId :=
        substGRegionAbsWith?_absId_expand true loanOf tps θ _ A Ac hsubA
      have hfind : (substGStateWith true loanOf tps θ Ω).findAbs? Ac.absId = some Ac := by
        rw [hAc_id]
        have hf := substGStateWith_findAbs?_of_not_erased true loanOf tps θ hA hAner
        dsimp only [] at hf; rwa [hsubA] at hf
      have hAc_static : Ac.isStatic = true := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        simp [LLBCSharp.RegionAbs.isStatic, hregs,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
      have hAc_empty : Ac.vals = [] ∧ Ac.projs = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hempty.1, hempty.2,
          List.map_nil, List.filterMap_nil, Option.some.injEq] at hsubA
        subst hsubA; simp
      have hAc_waits : Ac.waitsOn = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hwaits, List.filter_nil,
          Option.some.injEq] at hsubA
        subst hsubA; rfl
      have hnoWaiter_c : ∀ Cc ∈ (substGStateWith true loanOf tps θ Ω).abs, Ac.absId ∉ Cc.waitsOn := by
        rw [hAc_id]
        intro Cc hCc hmem
        simp only [substGStateWith, List.mem_filterMap] at hCc
        rcases hCc with ⟨C, hC, hsubC⟩
        dsimp only [substGRegionAbsWith?] at hsubC
        by_cases herC : C.isErased tps θ
        · simp [herC] at hsubC
        · have herCf : C.isErased tps θ = false := Bool.eq_false_iff.mpr herC
          simp only [herCf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubC
          subst hsubC
          simp only [List.mem_filter] at hmem
          exact hnoWaiter C hC hmem.1
      rw [hrem, ← hAc_id]
      exact LLBCSharp.ReorgITreeM.clearStaticAbs hfind hAc_static hAc_empty hAc_waits hnoWaiter_c
        (hAc_id ▸ substGStateWith_uniqueAbsAt true loanOf tps θ huniq)

theorem evalOpGen_envTypesPreservedStrong_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      ErasedAbsEmptyVals tps θ Ω → he.MoveTyEq →
      EnvTypesPreservedStrong (substGStateWith true loanOf tps θ Ω)
        (substGStateWith true loanOf tps θ Ω')
  | Ω, Ω', .move p, v, .move hnoTvar hres hlook _ hupd _, her, hmt => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hbot : substGValWith true loanOf θ (.bot p.ty) = .bot (substGPlaceSym θ p).ty := by
      simp [substGValWith, substGPlaceSym_ty θ hnoTvar]
    have hupdc := substGStateWith_updateHole? true loanOf tps θ her huniq hupd
    rw [hbot] at hupdc
    have hlookc := substGStateWith_lookupHole? true loanOf tps θ her hlook
    have hty : LLBCSharp.EqUpToRegions (LLBCSharp.Val.bot (substGPlaceSym θ p).ty).ty
        (substGValWith true loanOf θ v).ty := by
      simp only [LLBCSharp.Val.ty]
      rw [substGPlaceSym_ty θ hnoTvar]
      exact LLBCSharp.EqUpToRegions.symm
        (LLBCSharp.EqUpToRegions.trans (substGValWith_ty true loanOf θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions hmt θ))
    exact state_update_preserves_envTypesStrong hlookc hupdc hty
  | _, _, _, _, .copy _ _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .const _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .unit, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .sumLeft he, her, hmt =>
    evalOpGen_envTypesPreservedStrong_expand loanOf tps θ he her hmt
  | _, _, _, _, .sumRight he, her, hmt =>
    evalOpGen_envTypesPreservedStrong_expand loanOf tps θ he her hmt
  | _, _, _, _, .pair h₀ h₁ _, her, hmt =>
    EnvTypesPreservedStrong.trans
      (evalOpGen_envTypesPreservedStrong_expand loanOf tps θ h₀ her hmt.1)
      (evalOpGen_envTypesPreservedStrong_expand loanOf tps θ h₁
        (evalOpGen_erasedAbsEmptyVals tps θ her h₀) hmt.2)

theorem evalOpGen_envTypesPreserved_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (hmt : he.MoveTyEq) :
    (substGStateWith true loanOf tps θ Ω).envTypesPreserved
      (substGStateWith true loanOf tps θ Ω') = Bool.true :=
  (evalOpGen_envTypesPreservedStrong_expand loanOf tps θ he her hmt).to_envTypesPreserved

theorem evalRvalGen_envTypesPreservedStrong_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω'),
      ErasedAbsEmptyVals tps θ Ω → hr.MoveTyEq →
      EnvTypesPreservedStrong (substGStateWith true loanOf tps θ Ω)
        (substGStateWith true loanOf tps θ Ω')
  | _, _, _, _, .op he, her, hmt =>
    evalOpGen_envTypesPreservedStrong_expand loanOf tps θ he her hmt
  | Ω, _, _, _, .mutBorrow (τ := τ) (v := v) _ hres hlook _ _ hupd _ htyEq, her, _ => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hlookc := substGStateWith_lookupHole? true loanOf tps θ her hlook
    have hupdc := substGStateWith_updateHole? true loanOf tps θ her huniq hupd
    have hty : LLBCSharp.EqUpToRegions (substGValWith true loanOf θ (.loanMut 0 τ)).ty
        (substGValWith true loanOf θ v).ty := by
      dsimp only [substGValWith, LLBCSharp.Val.ty]
      exact LLBCSharp.EqUpToRegions.symm
        (LLBCSharp.EqUpToRegions.trans (substGValWith_ty true loanOf θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions htyEq θ))
    exact state_update_preserves_envTypesStrong hlookc hupdc hty
  | _, _, _, _, .sharedBorrow _ _ hlook _ hloan hupd huniq, her, _ => by
    have hlookc := substGStateWith_lookupHole? true loanOf tps θ her hlook
    have hupdc := substGStateWith_updateHole? true loanOf tps θ her huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
  | Ω, _, _, _, .reservedBorrow _ hres hlook _ hloan hupd, her, _ => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hlookc := substGStateWith_lookupHole? true loanOf tps θ her hlook
    have hupdc := substGStateWith_updateHole? true loanOf tps θ her huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong hlookc hupdc (LLBCSharp.EqUpToRegions.refl _)
  | _, _, _, _, .unOpNeg he, her, hmt | _, _, _, _, .unOpNot he, her, hmt =>
    evalOpGen_envTypesPreservedStrong_expand loanOf tps θ he her hmt
  | _, _, _, _, .binOpAdd h₀ h₁, her, hmt | _, _, _, _, .binOpSub h₀ h₁, her, hmt
  | _, _, _, _, .binOpMul h₀ h₁, her, hmt | _, _, _, _, .binOpLe h₀ h₁, her, hmt
  | _, _, _, _, .binOpEq h₀ h₁, her, hmt =>
    EnvTypesPreservedStrong.trans
      (evalOpGen_envTypesPreservedStrong_expand loanOf tps θ h₀ her hmt.1)
      (evalOpGen_envTypesPreservedStrong_expand loanOf tps θ h₁
        (evalOpGen_erasedAbsEmptyVals tps θ her h₀) hmt.2)

theorem evalRvalGen_envTypesPreserved_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (hmt : hr.MoveTyEq) :
    (substGStateWith true loanOf tps θ Ω).envTypesPreserved
      (substGStateWith true loanOf tps θ Ω') = Bool.true :=
  (evalRvalGen_envTypesPreservedStrong_expand loanOf tps θ hr her hmt).to_envTypesPreserved

/-- Parametric symbolic-value size-match condition under `(expandRefMut, loanOf)`. -/
def GState.symSizeMatchesAtWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (Ω : GState) (θ : TySubst) (σ_old : LLBCSharp.SymId) (w : GVal) : Prop :=
  (∀ id v, Ω.lookupIdent? id = some v →
    GVal.symSizeMatches expandRefMut loanOf θ σ_old w v = true) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals,
    GVal.symSizeMatches expandRefMut loanOf θ σ_old w v = true)

private theorem val_substSym_absPermProjsExpandVals
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (σ_old : LLBCSharp.SymId) (w_c : LLBCSharp.Val) (ps : List GAbsProj) :
    ∀ v ∈ absPermProjsExpandVals loanOf tps θ ps,
      LLBCSharp.Val.substSym σ_old w_c v = v := by
  intro v hv
  simp only [absPermProjsExpandVals, List.mem_filterMap] at hv
  rcases hv with ⟨p, _, hp⟩
  cases p with
  | projBorrows σ τ R =>
    dsimp only at hp
    split at hp
    · split at hp
      · cases hp; rfl
      · cases hp
    · cases hp
  | projLoans σ τ R =>
    dsimp only at hp
    split at hp
    · split at hp
      · cases hp; rfl
      · cases hp
    · cases hp
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp

theorem substGStateWith_substSym_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    {σ_old : LLBCSharp.SymId} {w : GVal}
    (hnb : Ω.noSymB σ_old) (hsz : Ω.symSizeMatchesAtWith true loanOf θ σ_old w) :
    substGStateWith true loanOf tps θ (Ω.substSym σ_old w) =
      (substGStateWith true loanOf tps θ Ω).substSym σ_old (substGValWith true loanOf θ w) := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateWith_lookupIdent?, LLBCSharp.State.substSym_apply, substGStateWith_lookupIdent?]
    dsimp only [GState.substSym, GState.lookupIdent?]
    rw [lookup_map_snd (GVal.substSym σ_old w) q Ω.env]
    cases hlook : Ω.env.lookup q with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact congrArg some
        (substGValWith_substSym true loanOf θ σ_old w (hnb.1 q v hlook) (hsz.1 q v hlook))
  · have hkept :
        ((Ω.abs.map fun A => { A with vals := A.vals.map (GVal.substSym σ_old w) }).filter
            (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih =>
        have her : ({ B with vals := B.vals.map (GVal.substSym σ_old w) } : GRegionAbs).isErased tps θ =
            B.isErased tps θ := rfl
        simp only [List.map_cons, List.filter_cons, her]
        cases !B.isErased tps θ <;> simp [ih]
    dsimp only [substGStateWith, GState.substSym, LLBCSharp.State.substSym]
    rw [hkept]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    have hnb_abs := hnb.2
    have hsz_abs := hsz.2
    revert hnb_abs hsz_abs
    induction Ω.abs with
    | nil => intro _ _; rfl
    | cons B Bs ih =>
      intro hnb_abs hsz_abs
      have ih' := ih (fun A hA => hnb_abs A (List.mem_cons_of_mem B hA))
        (fun A hA => hsz_abs A (List.mem_cons_of_mem B hA))
      have her : ({ B with vals := B.vals.map (GVal.substSym σ_old w) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      simp only [List.map_cons, List.filterMap_cons]
      cases hBe : B.isErased tps θ
      · simp only [substGRegionAbsWith?, her, hBe, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.cons.injEq]
        refine ⟨?_, ih'⟩
        dsimp only [LLBCSharp.RegionAbs.substSym]
        simp only [List.map_append, List.map_map, Function.comp_def, LLBCSharp.RegionAbs.mk.injEq,
          true_and, and_true]
        congr 1
        · apply List.map_congr_left
          intro v hv
          exact substGValWith_substSym true loanOf θ σ_old w
            (hnb_abs B List.mem_cons_self v hv) (hsz_abs B List.mem_cons_self v hv)
        · exact ((List.map_congr_left (g := id) (fun v hv =>
            val_substSym_absPermProjsExpandVals loanOf tps θ σ_old
              (substGValWith true loanOf θ w) B.projs v hv)).trans (List.map_id _)).symm
      · simp only [substGRegionAbsWith?, her, hBe, ↓reduceIte]
        exact ih'

/-- Predicate excluding `.mergeAbs*` steps from a `StateRelGen` derivation. -/
def StateRelGen.noMerge {tps : List TyParamDecl} :
    ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.noMerge ∧ h₁₂.noMerge
  | _, _, .toSymbolic .. => True
  | _, _, .moveValue .. => True
  | _, _, .toAbs .. => True
  | _, _, .toAbsSymB .. => True
  | _, _, .substSymBAt .. => True
  | _, _, .substLoan .. => True
  | _, _, .reborrowMutBorrow .. => True
  | _, _, .mergeAbs .. => False
  | _, _, .mergeAbsWaits .. => False
  | _, _, .mergeParentChildWaits .. => False
  | _, _, .absPerm .. => True
  | _, _, .absPermProjs .. => True
  | _, _, .absClearValue .. => True
  | _, _, .absTaintNoPureShr .. => True
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut .. => True
  | _, _, .dropStaticShr .. => True
  | _, _, .dropStaticLoanShr .. => True
  | _, _, .clearStaticAbs .. => True
  | _, _, .introEmptyAbs .. => True

/-- Lower a merge-free `StateRelGen` derivation under `expandRefMut = true`. -/
theorem stateRelGen_substWith_noMerge {E : Effect} {R : Type}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      ErasedAbsEmptyVals tps θ Ω_l →
      d.noMerge →
      d.validForConcrete true loanOf tps fnRegs θ →
      ∀ (k_r : ContITree E R),
        LLBCSharp.StateRelITree
          (substGStateWith true loanOf tps θ Ω_l)
          (substGStateWith true loanOf tps θ Ω_r)
          k_r (synthStateRelGenITree true loanOf tps θ d k_r)
  | _, _, .refl _, _, _, _, k_r => .refl _ k_r
  | _, _, .trans h₀₁ h₁₂, her, hnm, hvalid, k_r =>
    .trans
      (stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq
        h₀₁ her hnm.1 hvalid.1 (synthStateRelGenITree true loanOf tps θ h₁₂ k_r))
      (stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq
        h₁₂ (stateRelGen_erasedAbsEmptyVals h₀₁ her) hnm.2 hvalid.2 k_r)
  | _, _, .toSymbolic hlook hna hplain hfresh hupd hsize hty huniq, her, _, _, k_r =>
    stateRelGen_toSymbolic_substWith true loanOf tps θ her hlook hna hplain hfresh hupd hty hsize huniq k_r
  | _, _, .moveValue hlook hnoOuter hnb hna hupd hfresh hsize hnbot hty, her, _, _, k_r =>
    stateRelGen_moveValue_substWith true loanOf tps θ her hlook hnoOuter hnb hna hupd hfresh hsize hnbot hty k_r
  | Ω_l, _, .toAbs hlook htoAbs hnodup hfresh, _, _, hvalid, k_r =>
    let keptIds := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    stateRelGen_toAbs_substWith true loanOf tps fnRegs θ hval himp_uniq hlook htoAbs hnodup hfresh
      hvalid.1
      (fun hta hexp hdist =>
        toAbsGen_substWith true loanOf hval himp himp_fn himp_uniq keptIds hta hexp hdist)
      hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2 k_r
  | _, _, .toAbsSymB hlook hfresh hreg hflat hforget hregs hnoStaticReg hnoStaticTy, _, _, hvalid, k_r =>
    stateRelGen_toAbsSymB_substWith true loanOf tps fnRegs θ hval himp_uniq
      hlook hfresh hreg hflat hforget hregs hnoStaticReg hnoStaticTy hvalid.1 hvalid.2 k_r
  | _, _, .substSymBAt h σ_new σ_old τ hlook hna hfresh hunique hprojsTy hnr, her, _, hvalid, k_r => by
    dsimp only [StateRelGen.validForConcrete] at hvalid
    refine stateRelGen_substSymBAt_substWith true loanOf hval himp_uniq σ_new σ_old
      her hlook hna hfresh hunique hprojsTy hnr ?_ k_r
    cases h <;> exact hvalid
  | _, _, .substLoan ℓ_new ℓ_old hfresh _, _, _, hvalid, k_r =>
    stateRelGen_substLoan_substWith true loanOf tps θ ℓ_new ℓ_old
      hfresh hvalid.1 hvalid.2.1 hvalid.2.2 k_r
  | Ω_l, _, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize hty _ hns hna, her, _, hvalid, k_r =>
    stateRelGen_reborrowMutBorrow_substWith true loanOf tps θ her hlook hfreshLoan hupd hfreshAnon
      hsize hty (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hna) hns hna hvalid k_r
  | _, _, .mergeAbs .., _, hnm, _, _ => False.elim hnm
  | _, _, .mergeAbsWaits .., _, hnm, _, _ => False.elim hnm
  | _, _, .mergeParentChildWaits .., _, hnm, _, _ => False.elim hnm
  | _, _, .absPerm hA hperm huniq, her, _, _, k_r =>
    stateRelGen_absPerm_substWith true loanOf tps θ her hA hperm huniq k_r
  | _, _, .absPermProjs hA hperm _ huniq, _, _, hvalid, k_r =>
    stateRelGen_absPermProjs_substTrue loanOf tps θ hA hperm huniq hvalid k_r
  | _, _, .absClearValue hA hclear hvals huniq, her, _, _, k_r =>
    stateRelGen_absClearValue_substWith true loanOf tps θ her hA hclear hvals huniq k_r
  | _, _, .absTaintNoPureShr hA hfalse hnoPureWaiter huniq hnotStatic, _, _, _, k_r =>
    stateRelGen_absTaintNoPureShr_substWith true loanOf tps θ
      (fun _ htp => hval.not_containsStatic htp) hA hfalse hnoPureWaiter huniq hnotStatic k_r
  | _, _, .dropStaticMut hlook hnotInBor hnotInAbs hplain hA hnotImp hregs hnoImpStatic hloan hnoBor hnr hupd,
      her, _, _, k_r =>
    stateRelGen_dropStaticMut_substWith true loanOf hval her hlook hnotInBor hnotInAbs
      hplain hA hnotImp hregs hnoImpStatic hloan hnoBor hnr hupd k_r
  | _, _, .dropStaticLoanMut hA hnotImp hregs hprojs hnoImpStatic hvals hnoBor hfreshLoan huniq, _, _, hvalid, k_r =>
    stateRelGen_dropStaticLoanMut_substWith true loanOf tps θ hA hnotImp hregs hprojs
      hnoImpStatic hvals hnoBor hfreshLoan huniq hvalid k_r
  | _, _, .dropStaticShr hlook hnotInBor hnotInAbs hA hnotImp hregs hnoImpStatic hloan hupd, her, _, _, k_r =>
    stateRelGen_dropStaticShr_substWith true loanOf tps θ her hlook hnotInBor hnotInAbs
      hA hnotImp hregs hnoImpStatic hloan hupd k_r
  | _, _, .dropStaticLoanShr hA hnotImp _ hprojs _ hvals hnoBor hdrop hfreshLoan huniq hborHasLoan,
      _, _, hvalid, k_r =>
    stateRelGen_dropStaticLoanShr_substWith true loanOf hval hA hnotImp hprojs hvals
      hnoBor hdrop hfreshLoan huniq hborHasLoan hvalid k_r
  | _, _, .clearStaticAbs hA hnotImp _ _ hempty hwaits hnoWaiter hnoEdgeOut huniq, _, _, _, k_r =>
    stateRelGen_clearStaticAbs_substWith true loanOf tps θ hA hnotImp hempty hwaits
      hnoWaiter hnoEdgeOut huniq k_r
  | _, _, .introEmptyAbs hfresh hnoDangling hstaticReg, _, _, _, k_r =>
    stateRelGen_introEmptyAbs_substWith true loanOf hval hfresh hnoDangling hstaticReg k_r

/-! ### Single-Step Statement Lowering (`expandRefMut = true`) -/

private theorem symEvalStmtGen_reorg_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω₀ Ω₁ : GState} {s : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k₁ : LLBCSharp.ContITree E R} (hreorg : ReorgGen tps Ω₀ Ω₁)
    (her : ErasedAbsEmptyVals tps θ Ω₀) (hna : hreorg.canLowerExpand loanOf tps θ)
    (hvc : hreorg.validForConcrete true loanOf tps θ)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω₁)
      (substGStmtSym θ s) S K k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω₀)
      (substGStmtSym θ s) S K (lowerReorgGenContExpand loanOf tps θ hreorg k₁) :=
  LLBCSharp.SymEvalStmtITree.reorg
    (reorgGen_subst_itree_expand loanOf hval hreorg her hna hvc k₁) heval

private theorem symEvalStmtGen_skip_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ .skip) [(.unit, substGStateWith true loanOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.skip (substGStateWith true loanOf tps θ Ω) k

private theorem symEvalStmtGen_ret_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ .ret) [(.ret, substGStateWith true loanOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.ret (substGStateWith true loanOf tps θ Ω) k

private theorem symEvalStmtGen_panic_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ .panic) [(.panic, substGStateWith true loanOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.panic (substGStateWith true loanOf tps θ Ω) k

private theorem symEvalStmtGen_abort_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    LLBCSharp.SymEvalStmtITree (E := E) (R := R) prog fnEnv
      (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ .abort) [] [] (fun _ => ITree.abort) :=
  LLBCSharp.SymEvalStmtITree.abort (substGStateWith true loanOf tps θ Ω)

private theorem symEvalStmtGen_brk_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.brk i)) [(.brk i, substGStateWith true loanOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.brk (substGStateWith true loanOf tps θ Ω) i k

private theorem symEvalStmtGen_cont_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (i : Nat) (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.cont i)) [(.cont i, substGStateWith true loanOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.cont (substGStateWith true loanOf tps θ Ω) i k

private theorem symEvalStmtGen_output_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω : GState} {p : GPlace} {v v' : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hread : ReadPlaceGen Ω .imm p v) (hcopy : CopyValGen tps Ω v v')
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.output p)) [(.unit, substGStateWith true loanOf tps θ Ω)] [k] k :=
  LLBCSharp.SymEvalStmtITree.output
    (readPlaceGen_substWith true loanOf tps θ her hread)
    (copyValGen_substWith true loanOf hval hcopy)

private theorem symEvalStmtGen_assign_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval}
    {v v_p : GVal} {u : LLBCSharp.Unnamed} (her : ErasedAbsEmptyVals tps θ Ω)
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'')
    (hfresh : Ω''.lookupIdent? (.unnamed u) = none)
    (hf : hrv.freshLoansDisj loanOf) (hty_exp : hrv.exactTyForExpand true θ)
    (htys_rv : (substGStateWith true loanOf tps θ Ω).envTypesPreserved
      (substGStateWith true loanOf tps θ Ω') = Bool.true)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.assign p rv))
      [(.unit, substGStateWith true loanOf tps θ (Ω''.setIdent (.unnamed u) v_p))] [k]
      (LLBCSharp.applyAssignITree (substGStateWith true loanOf tps θ Ω) (substGPlaceSym θ p)
        (substGRvalSym θ rv) (substGValWith true loanOf θ v) (substGValWith true loanOf θ v_p) u k) := by
  have her' := evalRvalGen_erasedAbsEmptyVals tps θ her hrv
  have hrv_c := evalRvalGen_substWith true loanOf hval her hrv (fun _ => hf) hty_exp
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_v_eq⟩ :=
    updatePlaceGen_substWith true loanOf tps θ her' hupd
  have hfresh_c : (substGStateWith true loanOf tps θ Ω'') (.unnamed u) = none := by
    simp [substGStateWith_lookupIdent?, hfresh]
  have hty_v : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGStateWith true loanOf tps θ Ω')
        (substGValWith true loanOf θ v))
      (substGPlaceSym θ p).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_v_eq
  have hty_p : ∀ _ : (substGValWith true loanOf θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData
        (LLBCSharp.stateValTy (substGStateWith true loanOf tps θ Ω')
          (substGValWith true loanOf θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ p).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGValWith true loanOf θ v).ty
        (substGValWith true loanOf θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_v_eq hty_p_eq.symm
  rw [substGStateWith_setIdent]
  exact LLBCSharp.SymEvalStmtITree.assign hrv_c hres_c hlook_c hover_c hupd_c hfresh_c
    hsize_p hsize_v htys_rv hty_v hty_p hty_bor

private theorem symEvalStmtGen_ifTrue_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R} (her : ErasedAbsEmptyVals tps θ Ω)
    (hcond : EvalOpGen tps Ω op (.lit (.bool true)) Ω')
    (htys : (substGStateWith true loanOf tps θ Ω).envTypesPreserved
      (substGStateWith true loanOf tps θ Ω') = Bool.true)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω')
      (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k :=
  LLBCSharp.SymEvalStmtITree.ifTrue (evalOpGen_substWith true loanOf hval her hcond) heval htys

private theorem symEvalStmtGen_ifFalse_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog}
    {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List (LLBCSharp.ContITree E R)}
    {k : LLBCSharp.ContITree E R} (her : ErasedAbsEmptyVals tps θ Ω)
    (hcond : EvalOpGen tps Ω op (.lit (.bool false)) Ω')
    (htys : (substGStateWith true loanOf tps θ Ω).envTypesPreserved
      (substGStateWith true loanOf tps θ Ω') = Bool.true)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω')
      (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) S K k :=
  LLBCSharp.SymEvalStmtITree.ifFalse (evalOpGen_substWith true loanOf hval her hcond) heval htys

private theorem symEvalStmtGen_ifSymbolic_lower_expand {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω Ω' : GState} {op : GOperand} {v : GVal}
    {σ : LLBCSharp.SymId} {s₀ s₁ : GStmt}
    {S₀ S₁ : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K₀ K₁ : List (LLBCSharp.ContITree E R)} {k₀ k₁ : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω) (hcond : EvalOpGen tps Ω op v Ω')
    (hsym : v.stripLoans = .sym σ .bool) (hnb : Ω'.noSymB σ)
    (hsz₀ : Ω'.symSizeMatchesAtWith true loanOf θ σ (.lit (.bool true)))
    (hsz₁ : Ω'.symSizeMatchesAtWith true loanOf θ σ (.lit (.bool false)))
    (htys : (substGStateWith true loanOf tps θ Ω).envTypesPreserved
      (substGStateWith true loanOf tps θ Ω') = Bool.true)
    (heval₀ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateWith true loanOf tps θ (Ω'.substSym σ (.lit (.bool true))))
      (substGStmtSym θ s₀) S₀ K₀ k₀)
    (heval₁ : LLBCSharp.SymEvalStmtITree prog fnEnv
      (substGStateWith true loanOf tps θ (Ω'.substSym σ (.lit (.bool false))))
      (substGStmtSym θ s₁) S₁ K₁ k₁) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.ite op s₀ s₁)) (S₀ ++ S₁) (K₀ ++ K₁)
      (fun ρ => ITree.bind
        (LLBCSharp.translateOperandITree (substGStateWith true loanOf tps θ Ω)
          (substGOperandSym θ op) ρ) fun
          | .lit (.bool true) => k₀ ρ
          | .lit (.bool false) => k₁ ρ
          | _ => ITree.ub) := by
  have hcond_c := evalOpGen_substWith true loanOf hval her hcond
  have hsym_c : (substGValWith true loanOf θ v).stripLoans = .sym σ .bool := by
    rw [substGValWith_stripLoans, hsym]; rfl
  rw [substGStateWith_substSym_expand loanOf tps θ hnb hsz₀] at heval₀
  rw [substGStateWith_substSym_expand loanOf tps θ hnb hsz₁] at heval₁
  exact LLBCSharp.SymEvalStmtITree.ifSymbolic hcond_c hsym_c heval₀ heval₁ htys

private theorem symEvalStmtGen_matchSumLeft_lower_expand {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt}
    {v w : GVal} {τ₁ : GTy} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hread : ReadPlaceGen Ω .imm p v) (hleft : v.stripLoans = .left w τ₁)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ s₀) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substWith true loanOf tps θ her hread
  have hleft_c : (substGValWith true loanOf θ v).stripLoans =
      .left (substGValWith true loanOf θ w) (substGTySym θ τ₁) := by
    rw [substGValWith_stripLoans, hleft]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inl ⟨substGValWith true loanOf θ w, substGTySym θ τ₁, hleft_c, rfl⟩) heval

private theorem symEvalStmtGen_matchSumRight_lower_expand {E : Effect} {R : Type}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt}
    {v w : GVal} {τ₀ : GTy} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hread : ReadPlaceGen Ω .imm p v) (hright : v.stripLoans = .right τ₀ w)
    (heval : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ s₁) S K k) :
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
      (substGStmtSym θ (.matchSum p s₀ s₁)) S K k := by
  have hread_c := readPlaceGen_substWith true loanOf tps θ her hread
  have hright_c : (substGValWith true loanOf θ v).stripLoans =
      .right (substGValWith true loanOf θ w) (substGTySym θ τ₀) := by
    rw [substGValWith_stripLoans, hright]; rfl
  exact LLBCSharp.SymEvalStmtITree.matchSum hread_c
    (Or.inr ⟨substGValWith true loanOf θ w, substGTySym θ τ₀, hright_c, rfl⟩) heval

/-! ## Section 2: Mutual Statement Lowering (`expandRefMut = true`) -/

mutual

noncomputable def synthSymEvalStmtGenITreeExpand {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S →
      List (LLBCSharp.ContITree E R) → LLBCSharp.ContITree E R
  | _, _, _, .reorg hreorg heval, ks =>
    lowerReorgGenContExpand loanOf tps θ hreorg
      (synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval ks)
  | _, _, _, .skip _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .seq heval₀ hcont, ks =>
    let K₀ := synthSymEvalContGenITreeExpand loanOf reorgHint relHint prog fnEnv θ hcont ks
    synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval₀ K₀
  | _, _, _, .ifTrue _ heval, ks =>
    synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifFalse _ heval, ks =>
    synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifSymbolic (Ω := Ω) (op := op) (S₀ := S₀) _ _ heval₀ heval₁, ks =>
    let k₀ := synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval₀ (ks.take S₀.length)
    let k₁ := synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval₁ (ks.drop S₀.length)
    fun ρ => ITree.bind
      (LLBCSharp.translateOperandITree (substGStateWith true loanOf tps θ Ω) (substGOperandSym θ op) ρ) fun
        | .lit (.bool true) => k₀ ρ
        | .lit (.bool false) => k₁ ρ
        | _ => ITree.ub
  | _, _, _, .matchSumLeft _ _ heval, ks =>
    synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .matchSumRight _ _ heval, ks =>
    synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .output _ _, ks => ks.headD (fun _ => ITree.ub)
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGStateWith true loanOf tps θ Ω) (substGPlaceSym θ p)
      (substGRvalSym θ rv) (substGValWith true loanOf θ v) (substGValWith true loanOf θ v_p) u
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .ret _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .panic _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .abort _, _ => fun _ => ITree.abort
  | _, _, _, .brk _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .callSymbolic .., _ => fun _ => ITree.ub
  | _, _, _, .callSymbolicWithPanic .., _ => fun _ => ITree.ub
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContExpand loanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .join (S₀ := S₀) heval hjoin _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree true loanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .postSplitPendingAndClear .., _ => fun _ => ITree.ub

noncomputable def synthSymEvalContGenITreeExpand {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S →
      List (LLBCSharp.ContITree E R) → List (LLBCSharp.ContITree E R)
  | _, _, _, .nil _, _ => []
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks =>
    let k_unit := synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval₁ (ks.take S₁.length)
    let K₀_rest := synthSymEvalContGenITreeExpand loanOf reorgHint relHint prog fnEnv θ hrest (ks.drop S₁.length)
    k_unit :: K₀_rest
  | _, _, _, .consOther _ hrest, ks =>
    let k := ks.headD (fun _ => ITree.ub)
    let K₀_rest := synthSymEvalContGenITreeExpand loanOf reorgHint relHint prog fnEnv θ hrest (ks.drop 1)
    k :: K₀_rest

end

mutual

def symEvalStmtGen_validExpand {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg heval =>
    hreorg.canLowerExpand loanOf tps θ ∧ hreorg.validForConcrete true loanOf tps θ ∧
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval
  | _, _, _, .skip _ => True
  | _, _, _, .seq heval₀ hcont =>
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval₀ ∧
    symEvalContGen_validExpand loanOf reorgHint relHint fnRegs θ hcont
  | _, _, _, .ifTrue hcond heval =>
    hcond.MoveTyEq ∧ symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval
  | _, _, _, .ifFalse hcond heval =>
    hcond.MoveTyEq ∧ symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ =>
    hcond.MoveTyEq ∧ Ω'.noSymB σ ∧
    Ω'.symSizeMatchesAtWith true loanOf θ σ (.lit (.bool true)) ∧
    Ω'.symSizeMatchesAtWith true loanOf θ σ (.lit (.bool false)) ∧
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval₀ ∧
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval₁
  | _, _, _, .matchSumLeft _ _ heval =>
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval
  | _, _, _, .matchSumRight _ _ heval =>
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval
  | _, _, _, .output _ _ => True
  | _, _, _, .assign hrv _ _ =>
    hrv.MoveTyEq ∧ hrv.freshLoansDisj loanOf ∧ hrv.exactTyForExpand true θ
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic .. => False
  | _, _, _, .callSymbolicWithPanic .. => False
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback =>
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))
      w.2.2.canLowerExpand loanOf tps θ ∧ w.2.2.validForConcrete true loanOf tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      let w := pickReorgBack reorgHint (hback q hq)
      w.2.2.2.canLowerExpand loanOf tps θ ∧ w.2.2.2.validForConcrete true loanOf tps θ)
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback =>
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      let w := pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))
      w.2.2.noMerge ∧ w.2.2.validForConcrete true loanOf tps fnRegs θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S),
      let w := pickRelBack relHint (hback q hq)
      w.2.2.2.noMerge ∧ w.2.2.2.validForConcrete true loanOf tps fnRegs θ)
  | _, _, _, .postSplitPendingAndClear .. => False

def symEvalContGen_validExpand {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)},
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval₁ hrest =>
    symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ heval₁ ∧
    symEvalContGen_validExpand loanOf reorgHint relHint fnRegs θ hrest
  | _, _, _, .consOther _ hrest =>
    symEvalContGen_validExpand loanOf reorgHint relHint fnRegs θ hrest

end

mutual

theorem symEvalStmtGen_erasedAbsEmptyVals_expand {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      ErasedAbsEmptyVals tps θ Ω →
      symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ d →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .reorg hreorg heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
      heval (reorgGen_erasedAbsEmptyVals true loanOf tps θ hreorg her hvalid.2.1) hvalid.2.2 p hp
  | _, _, _, .skip _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .seq heval₀ hcont, her, hvalid, p, hp =>
    symEvalContGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
      hcont
      (symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ heval₀ her hvalid.1)
      hvalid.2 p hp
  | _, _, _, .ifTrue hcond heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
      heval (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 p hp
  | _, _, _, .ifFalse hcond heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
      heval (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 p hp
  | _, _, _, .ifSymbolic hcond _ heval₀ heval₁, her, hvalid, p, hp => by
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        heval₀ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1 p hp₀
    · exact symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        heval₁ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2 p hp₁
  | _, _, _, .matchSumLeft _ _ heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ heval her hvalid p hp
  | _, _, _, .matchSumRight _ _ heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ heval her hvalid p hp
  | _, _, _, .output _ _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .assign hrv hupd _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp
    exact erasedAbsEmptyVals_assign tps θ her hrv hupd
  | _, _, _, .ret _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .panic _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .abort _, _, _, _, hp => by cases hp
  | _, _, _, .brk _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .cont _ _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .callSymbolic .., _, hvalid, _, _ => False.elim hvalid
  | _, _, _, .callSymbolicWithPanic .., _, hvalid, _, _ => False.elim hvalid
  | _, _, _, .postReorg heval _ hback, her, hvalid, q, hq => by
    let w := pickReorgBack reorgHint (hback q hq)
    have her_p := symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
      heval her hvalid.1 w.1 w.2.1.down
    have hvc := (hvalid.2.2 q hq).2
    exact reorgGen_erasedAbsEmptyVals true loanOf tps θ w.2.2.2 her_p hvc
  | _, _, _, .join heval _ hback, her, hvalid, q, hq => by
    let w := pickRelBack relHint (hback q hq)
    have her_p := symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
      heval her hvalid.1 w.1 w.2.1.down
    exact stateRelGen_erasedAbsEmptyVals w.2.2.2 her_p
  | _, _, _, .postSplitPendingAndClear .., _, hvalid, _, _ => False.elim hvalid

theorem symEvalContGen_erasedAbsEmptyVals_expand {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) →
      symEvalContGen_validExpand loanOf reorgHint relHint fnRegs θ c →
      ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .nil _, _, _, _, hp => by cases hp
  | _, _, _, .consUnit heval₁ hrest, her₀, hvalid, p, hp => by
    rcases List.mem_append.mp hp with hp₁ | hp_rest
    · exact symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        heval₁ (her₀ _ List.mem_cons_self) hvalid.1 p hp₁
    · exact symEvalContGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        hrest (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2 p hp_rest
  | _, _, _, .consOther _ hrest, her₀, hvalid, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact her₀ _ List.mem_cons_self
    · exact symEvalContGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        hrest (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid p hp_rest

end

mutual

theorem symEvalStmtGen_substExpand {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      ErasedAbsEmptyVals tps θ Ω →
      symEvalStmtGen_validExpand loanOf reorgHint relHint fnRegs θ d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω)
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateWith true loanOf tps θ p.2)) ks
        (synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, her, hvalid => by
    have her₁ := reorgGen_erasedAbsEmptyVals true loanOf tps θ hreorg her hvalid.2.1
    have heval_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval ks hlen her₁ hvalid.2.2
    exact symEvalStmtGen_reorg_lower_expand loanOf hval hreorg her hvalid.1 hvalid.2.1 heval_c
  | Ω, _, _, .skip _, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_skip_lower_expand loanOf tps θ Ω (ks.headD (fun _ => ITree.ub))
  | _, _, _, .seq heval₀ hcont, ks, hlen, her, hvalid => by
    have hcont_c := symEvalContGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq hcont ks hlen
      (symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ heval₀ her hvalid.1)
      hvalid.2
    have heval_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval₀
      (synthSymEvalContGenITreeExpand loanOf reorgHint relHint prog fnEnv θ hcont ks)
      hcont_c.1 her hvalid.1
    exact LLBCSharp.SymEvalStmtITree.seq heval_c hcont_c.2
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, her, hvalid => by
    have htys := evalOpGen_envTypesPreserved_expand loanOf tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval ks hlen her' hvalid.2
    exact symEvalStmtGen_ifTrue_lower_expand loanOf hval her hcond htys heval_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, her, hvalid => by
    have htys := evalOpGen_envTypesPreserved_expand loanOf tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval ks hlen her' hvalid.2
    exact symEvalStmtGen_ifFalse_lower_expand loanOf hval her hcond htys heval_c
  | Ω, _, _, .ifSymbolic (S₀ := S₀) (S₁ := S₁) hcond hsym heval₀ heval₁, ks, hlen, her, hvalid => by
    simp only [List.length_append] at hlen
    have hlen₀ : (ks.take S₀.length).length = S₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (ks.drop S₀.length).length = S₁.length := by rw [List.length_drop]; omega
    have htys := evalOpGen_envTypesPreserved_expand loanOf tps θ hcond her hvalid.1
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval₀_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval₀ (ks.take S₀.length) hlen₀
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1
    have heval₁_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval₁ (ks.drop S₀.length) hlen₁
      (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2
    have hif := symEvalStmtGen_ifSymbolic_lower_expand loanOf hval her hcond hsym
      hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 htys heval₀_c heval₁_c
    rw [List.take_append_drop, ← List.map_append] at hif
    exact hif
  | _, _, _, .matchSumLeft hread hleft heval, ks, hlen, her, hvalid =>
    symEvalStmtGen_matchSumLeft_lower_expand loanOf tps θ her hread hleft
      (symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
        hval himp himp_fn himp_uniq heval ks hlen her hvalid)
  | _, _, _, .matchSumRight hread hright heval, ks, hlen, her, hvalid =>
    symEvalStmtGen_matchSumRight_lower_expand loanOf tps θ her hread hright
      (symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
        hval himp himp_fn himp_uniq heval ks hlen her hvalid)
  | _, _, _, .output hread hcopy, ks, hlen, her, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_output_lower_expand loanOf hval her hread hcopy
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .assign hrv hupd hfresh, ks, hlen, her, hvalid => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    have htys := evalRvalGen_envTypesPreserved_expand loanOf tps θ hrv her hvalid.1
    exact symEvalStmtGen_assign_lower_expand loanOf hval her hrv hupd hfresh
      hvalid.2.1 hvalid.2.2 htys (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .ret _, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_ret_lower_expand loanOf tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .panic _, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_panic_lower_expand loanOf tps θ Ω (ks.headD (fun _ => ITree.ub))
  | Ω, _, _, .abort _, ks, hlen, _, _ => by
    cases ks with
    | nil => exact symEvalStmtGen_abort_lower_expand loanOf tps θ Ω
    | cons _ _ => simp at hlen
  | _, _, _, .brk Ω i, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_brk_lower_expand loanOf tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .cont Ω i, ks, hlen, _, _ => by
    rw [← list_eq_singleton_headD ks (fun _ => ITree.ub) hlen]
    exact symEvalStmtGen_cont_lower_expand loanOf tps θ Ω i (ks.headD (fun _ => ITree.ub))
  | _, _, _, .callSymbolic .., _, _, _, hvalid => False.elim hvalid
  | _, _, _, .callSymbolicWithPanic .., _, _, _, hvalid => False.elim hvalid
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback, ks, hlen, her, hvalid => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContExpand loanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : K₀.length = S₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval K₀ hlen₀ her hvalid.1
    refine LLBCSharp.SymEvalStmtITree.postReorg heval_c (by simp [K₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      have hi₀ : i < S₀.length := by simpa using hi
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have her_i := symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        heval her hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hv_i := hvalid.2.1 i hi₀
      have hre := reorgGen_subst_itree_expand loanOf hval w.2.2 her_i hv_i.1 hv_i.2
        (ks[w.1.1]'(by omega))
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) =
          lowerReorgGenContExpand loanOf tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (lowerReorgGenContExpand loanOf tps θ w.2.2) hget_ks
      refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
      simpa [hget_K₀] using hre
    · intro r Ω₁_c hr_mem
      simp only [List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
      cases hEq
      let w := pickReorgBack reorgHint (hback (r', Ω₁) hq_mem)
      have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have her_p := symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        heval her hvalid.1 w.1 w.2.1.down
      have hv_q := hvalid.2.2 (r', Ω₁) hq_mem
      have hre := reorgGen_subst_itree_expand (E := E) (R := R) loanOf hval w.2.2.2
        her_p hv_q.1 hv_q.2 (fun _ => ITree.ub)
      exact ⟨substGStateWith true loanOf tps θ w.1.2, _, _,
        List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hre⟩
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, ks, hlen, her, hvalid => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITree true loanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    have hlen₀ : K₀.length = S₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval K₀ hlen₀ her hvalid.1
    refine LLBCSharp.SymEvalStmtITree.join heval_c (by simp [K₀]) (by simp [hlen]) ?_ ?_
    · intro i hi
      have hi₀ : i < S₀.length := by simpa using hi
      let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
      have hw_lt : w.1.1 < S.length := w.1.2
      have her_i := symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        heval her hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)
      have hv_i := hvalid.2.1 i hi₀
      have hsr := stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq
        w.2.2 her_i hv_i.1 hv_i.2 (ks[w.1.1]'(by omega))
      have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      have hget_K₀ : K₀[i]'(by omega) =
          synthStateRelGenITree true loanOf tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]
        rw [List.getElem_map, List.getElem_finRange]
        exact congrArg (synthStateRelGenITree true loanOf tps θ w.2.2) hget_ks
      refine ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, ?_⟩
      simpa [hget_K₀] using hsr
    · intro r Ω₁_c hr_mem
      simp only [List.mem_map] at hr_mem
      rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩
      cases hEq
      let w := pickRelBack relHint (hback (r', Ω₁) hq_mem)
      have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
      have her_p := symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
        heval her hvalid.1 w.1 w.2.1.down
      have hv_q := hvalid.2.2 (r', Ω₁) hq_mem
      have hsr := stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq
        w.2.2.2 her_p hv_q.1 hv_q.2 (fun _ => (ITree.ub : ITree (BaseE ⊕ₑ E) R))
      exact ⟨substGStateWith true loanOf tps θ w.1.2, _, _,
        List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr⟩
  | _, _, _, .postSplitPendingAndClear .., _, _, _, hvalid => False.elim hvalid

theorem symEvalContGen_substExpand {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) →
      symEvalContGen_validExpand loanOf reorgHint relHint fnRegs θ c →
      (synthSymEvalContGenITreeExpand loanOf reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv
        (S₀.map fun p => (p.1, substGStateWith true loanOf tps θ p.2))
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateWith true loanOf tps θ p.2))
        ks
        (synthSymEvalContGenITreeExpand loanOf reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil (substGStmtSym θ s₁)⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, her₀, hvalid => by
    simp only [List.length_append] at hlen
    have hlen₁ : (ks.take S₁.length).length = S₁.length := List.length_take_of_le (by omega)
    have hlen_r : (ks.drop S₁.length).length = S_rest.length := by rw [List.length_drop]; omega
    have heval₁_c := symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq heval₁ (ks.take S₁.length) hlen₁
      (her₀ _ List.mem_cons_self) hvalid.1
    have hrest_c := symEvalContGen_substExpand loanOf reorgHint relHint prog fnEnv θ
      hval himp himp_fn himp_uniq hrest (ks.drop S₁.length) hlen_r
      (fun q hq => her₀ q (List.mem_cons_of_mem _ hq)) hvalid.2
    refine ⟨by simp [synthSymEvalContGenITreeExpand, hrest_c.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit heval₁_c hrest_c.2
    rw [List.take_append_drop, ← List.map_append] at hc
    exact hc
  | _ :: _, _, _ :: _, .consOther hne hrest, ks, hlen, her₀, hvalid => by
    cases ks with
    | nil => simp at hlen
    | cons k k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hrest_c := symEvalContGen_substExpand loanOf reorgHint relHint prog fnEnv θ
        hval himp himp_fn himp_uniq hrest k_rest hlen
        (fun x hx => her₀ x (List.mem_cons_of_mem _ hx)) hvalid
      refine ⟨by simp [synthSymEvalContGenITreeExpand, hrest_c.1], ?_⟩
      exact LLBCSharp.SymEvalContITree.consNonUnit hne hrest_c.2

end

/-! ## Section 3: Top-Level Flat Expand Assembly -/

/-- Flat-substitutability well-formedness for `expandRefMut = true`. -/
def FunDeclFlatSubstWFExpand (gfd : GFunDecl) (θ : TySubst) : Prop :=
  ValidTySubst gfd.tyParams gfd.regions θ ∧
  (gfd.tyParams.map TyParamDecl.id).Nodup ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none) ∧
  (∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions) ∧
  (∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
    tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
    SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true) ∧
  (∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true) ∧
  tvarIn gfd.tyParams gfd.retTy = true ∧
  (∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true) ∧
  explicitRegsIn gfd.regions gfd.retTy = true ∧
  (∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true) ∧
  noMutAroundBorrows gfd.tyParams θ gfd.retTy = true ∧
  (∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
  adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
  gfd.outlives = [] ∧
  (∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = []) ∧
  gfd.regions.contains LLBCSharp.staticRegion = false ∧
  gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true ∧
  (∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  (∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true) ∧
  gfd.retTy.staticShapeOkOf gfd.tyParams = true ∧
  gfd.body.staticShapeOkOf gfd.tyParams = true

/-- Exit-branch concrete validity conditions for flat `GenDeriv` lowering under `expandRefMut = true`. -/
def GenDerivFlatExitValidExpand {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    SubstInitFinal.finalMainImpIdsOf w.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    (finalSymRelOf w.2).noMerge ∧
    StateRelGen.validForConcrete true loanOf gfd.tyParams gfd.regions θ (finalSymRelOf w.2) ∧
    (∀ σ, p.2.FreshLoan (loanOf σ)) ∧
    (∀ σ, w.1.FreshLoan (loanOf σ))

/-- Panic-exit concrete validity conditions for flat `GenDeriv` lowering under `expandRefMut = true`. -/
def GenDerivFlatPanicExitValidExpand {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hpan : p.1 = .panic),
    let wp := pickFinalPanic finalPanicHint hexit hp hpan
    finalPanicMainImpIdsOf wp.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    (finalPanicSymRelOf wp.2).noMerge ∧
    StateRelGen.validForConcrete true loanOf gfd.tyParams gfd.regions θ (finalPanicSymRelOf wp.2)

noncomputable def synthExitContsFlatExpand {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀ := fun _ => none) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRet finalHint hexit hp h
      synthStateRelGenITree true loanOf gfd.tyParams θ (finalSymRelOf w.2)
        (LLBCSharp.finalContITree fd absIds_c)
    | .panic =>
      let wp := pickFinalPanic finalPanicHint hexit hp h
      synthStateRelGenITree true loanOf gfd.tyParams θ (finalPanicSymRelOf wp.2)
        (LLBCSharp.finalContPanicITree fd absIds_c)
    | _ => fun _ => ITree.ub

noncomputable def synthGenFnSemFlatExpand {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let Ω₀_c := substGStateWith true loanOf gfd.tyParams θ d.Ω₀Of
  let K_exit := synthExitContsFlatExpand loanOf finalHint θ d.hinitOf d.hexitOf finalPanicHint
  let e_body := synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOf.map (substGValWith true loanOf θ)) Ω₀_c.abs e_body

theorem borrowChecksSem_of_genDeriv_flat_expand_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinj : Function.Injective loanOf)
    (hwf : FunDeclFlatSubstWFExpand gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hfresh₀ : ∀ σ, d.Ω₀Of.FreshLoan (loanOf σ))
    (hvalid : symEvalStmtGen_validExpand loanOf reorgHint relHint gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValidExpand loanOf finalHint θ d.hinitOf d.hexitOf)
    (hfreshExtStatic : ∀ σ ℓ,
      ((d.A_extOf LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true → loanOf σ ≠ ℓ := by
      intro _ _ hc; (conv at hc => lhs; whnf); first | cases hc | omega)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivFlatPanicExitValidExpand loanOf finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid) :
    LLBCSharp.BorrowChecksSem prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlatExpand loanOf reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq, hflatTvar,
    hparamTvars, hretTvars, hparamExp, hretExp, hparamNoMut, hretNoMut,
    hparamAdt, hretAdt, hout, htpOut, hnoStaticReg, htpOutlStatic,
    hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := by
    intro tp htp hnb
    obtain ⟨r_tp, hr⟩ := himp tp htp hnb
    simp [hr]
  have himp_uniq_r : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id := by
    intro tp₁ htp₁ tp₂ htp₂ r hr₁ hr₂
    exact Classical.byContradiction fun hne =>
      himp_uniq tp₂ htp₂ tp₁ htp₁ hne (by simp [hr₂]) (hr₁.trans hr₂.symm)
  rcases d with ⟨hinit, heval, hexit⟩
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf,
    GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint finalPanicHint hfresh₀ hvalid hexit_v hexit_panic_v hfreshExtStatic ⊢
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  have hinit_extract := hinit
  cases hinit_extract with
  | @mk _ _ _ _ _ _ _ hlenAbs _ _ _ _ hnodupRegs hext _ _ _ _ _ _ _ hnoImpStatic _ _ =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  let A_ext_c := _root_.LeanDev.LLBCSharp.Generic.lowerFlatAbsMap true loanOf gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGValWith true loanOf θ)
  let Ω₀_c := substGStateWith true loanOf gfd.tyParams θ Ω₀
  let S_c := S.map fun p => (p.1, substGStateWith true loanOf gfd.tyParams θ p.2)
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsFlatExpand loanOf finalHint θ hinit hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITreeExpand loanOf reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsFlatExpand]
  have hlen_c : S_c.length = K_c.length := by simp [S_c, hlenK]
  have hinit_c : LLBCSharp.InitSym fd absIds_c A_ext_c paramVals_c Ω₀_c :=
    initSymGen_subst_flat true loanOf gfd θ hinit
      hval hnd_id himp_none himp_complete hflatTvar hparamTvars hretTvars hparamExp hretExp
      hparamNoMut hretNoMut hparamAdt hout htpOut (fun _ => hinj) (fun _ => hfresh₀)
      (fun _ => hfreshExtStatic)
  have her₀ := initSymGen_erasedAbsEmptyVals (θ := θ) hinit
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_c fd.body S_c K_c e_body :=
    symEvalStmtGen_substExpand loanOf reorgHint relHint prog fnEnv θ hval himp himp_fn himp_uniq
      heval K_c hlenK her₀ hvalid
  have hstaticWF : fd.regionsStaticWF = true :=
    SubstInitFinal.regionsStaticWF_substGFunDecl gfd θ hval hnoStaticReg (by simp [hout])
      htpOutlStatic hparamTvars hretTvars hparamExp hretExp
      hparamShape hlocalShape hretShape hbodyShape
  have hni : fd.nestedInnerRegions = [] :=
    (SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil gfd θ hval
      hparamTvars hretTvars hparamNoMut hretNoMut).1
  have hout_c : fd.outlives = [] :=
    SubstInitFinal.outlives_substGFunDecl_eq_nil gfd θ hval hout htpOut
  have hno_active_outer : ∀ q ∈ gfd.implicitRegions,
      (LLBCSharp.toSymbolicTy (θ q.1.id)).hasBorrows = true → gfd.outerRegionsOfImplicit q.2 = [] := by
    intro ⟨tp, r_tp⟩ hq hbor
    obtain ⟨tp', htp', hmap⟩ := List.mem_filterMap.mp hq
    cases hnb : tp'.noBorrows
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hmap
      obtain ⟨r', hr', heq⟩ := hmap
      cases heq
      exact SubstInitFinal.outerRegionsOfImplicit_eq_nil_of_hasBorrows hval hnd_id himp_uniq_r
        himp_none hnodupRegs hnoImpStatic hparamTvars hretTvars hparamExp hretExp
        hparamNoMut hretNoMut htp' hr' hbor
    · simp [hnb] at hmap
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_c, S_c, K_c, e_body,
    hinit_c, heval_c, hlen_c, hstaticWF, ?_, ?_, hni⟩
  · intro _; rfl
  · intro i hi
    have hi_S : i < S.length := by simpa [S_c] using hi
    have hS_get : S_c[i]'hi =
        ((S[i]'hi_S).1, substGStateWith true loanOf gfd.tyParams θ (S[i]'hi_S).2) := by
      simp [S_c]
    have her_exit := symEvalStmtGen_erasedAbsEmptyVals_expand loanOf reorgHint relHint θ
      heval her₀ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let wp := pickFinalPanic finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hfin_p := SubstPanicCore.substFinalSymPanic_flat gfd θ wp.2 hlenAbs hnodupRegs
        hval hnd_id himp_none himp_complete true loanOf hext hni hout_c hno_active_outer
        Ω₀_c (substGStateWith true loanOf gfd.tyParams θ (S[i]'hi_S).2)
      have hv_pan := hexit_panic_v (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have habs_p_eq :
          SubstPanicCore.flatAbsIds gfd θ absIds (finalPanicMainImpIdsOf wp.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_pan.1
      dsimp only at hfin_p
      rw [habs_p_eq] at hfin_p
      have hsr_p := stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq
        (finalPanicSymRelOf wp.2) her_exit hv_pan.2.1 hv_pan.2.2
        (LLBCSharp.finalContPanicITree (E := E) fd absIds_c)
      refine ⟨substGStateWith true loanOf gfd.tyParams θ (S[i]'hi_S).2,
        substGStateWith true loanOf gfd.tyParams θ wp.1, ?_, hfin_p, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree true loanOf gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree true loanOf gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret' => cases hpan.symm.trans hret'
        · exact hsr_p
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have hfin_c := finalSymGen_subst_flat true loanOf gfd θ
        w.2 hlenAbs hnodupRegs hext hval hnd_id himp_none himp_complete hflatTvar
        hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hretAdt hout htpOut
        (fun _ => hinj) (fun _ => hfresh₀)
        (fun _ => hv_ex.2.2.2.1) (fun _ => hv_ex.2.2.2.2)
      have habs_eq :
          SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.finalMainImpIdsOf w.2) = absIds_c :=
        congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_ex.1
      rw [habs_eq] at hfin_c
      have hsr := stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq
        (finalSymRelOf w.2) her_exit hv_ex.2.1 hv_ex.2.2.1
        (LLBCSharp.finalContITree (E := E) fd absIds_c)
      refine ⟨substGStateWith true loanOf gfd.tyParams θ (S[i]'hi_S).2,
        substGStateWith true loanOf gfd.tyParams θ w.1, ?_, hfin_c, ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITree true loanOf gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContITree fd absIds_c)
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITree true loanOf gfd.tyParams θ (finalPanicSymRelOf wp.2)
                (LLBCSharp.finalContPanicITree fd absIds_c)
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr
        · next hpan' => cases hret.symm.trans hpan'
        · next hne _ => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_flat_expand_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinj : Function.Injective loanOf)
    (hwf : FunDeclFlatSubstWFExpand gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hfresh₀ : ∀ σ, d.Ω₀Of.FreshLoan (loanOf σ))
    (hvalid : symEvalStmtGen_validExpand loanOf reorgHint relHint gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValidExpand loanOf finalHint θ d.hinitOf d.hexitOf)
    (hfreshExtStatic : ∀ σ ℓ,
      ((d.A_extOf LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true → loanOf σ ≠ ℓ := by
      intro _ _ hc; (conv at hc => lhs; whnf); first | cases hc | omega)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivFlatPanicExitValidExpand loanOf finalPanicHint θ d.hinitOf d.hexitOf := by
      substTopAutoPanicExitValid) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlatExpand loanOf reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_genDeriv_flat_expand_with loanOf reorgHint relHint prog fnEnv θ
      hinj hwf d finalHint hfresh₀ hvalid hexit_v hfreshExtStatic finalPanicHint hexit_panic_v)

end LeanDev.LLBCSharp.Generic
