import LeanDev.LLBCSharp.IrisWP.EvalAssignNestedLift

/-!
# Stage 1b Nested Evaluation & Assignment Soundness (`EvalAssignNestedLift2`)

Part 2 of discharging `EvalAssignNestedSoundProp`:
1. `OwnAbsListNested.addrAgree`, `OwnIntermNested.absAddrAgree`,
   `bigSepL_OwnAbsEntryNested_frac_none`, and `OwnIntermPureEmptyNested`.
2. Shared-borrow minting lifted to `OwnIntermNested` (`mint_loanShr_env`, `mint_loanShr_abs`).
3. `evalRval_shrBorrow_nested_sound` and `evalRval_nested_sound`.
4. `stmt_assign_nested_sound`.
5. `pw_stateProjWF_of_assign_nl`, `pendingProjWF_of_assign_nl`, and
   `evalAssignNestedSoundProp_holds`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

namespace AssignLift

/-! ## Section 1: `OwnAbsListNested` / `OwnIntermNested` Address Agreement & Pool Helpers -/

section NestedMintingHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
variable {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem bigSepL_OwnAbsEntryNested_frac_none
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF}
    {fracsReq fracsOut : AbsId → FracMap}
    {extraOut extraIn : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {As : List RegionAbs} {ℓ : LLBCSharp.Loan}
    (hnot : ∀ A ∈ As, A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut As extraOut extraIn ⊢
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut As extraOut extraIn ∗
      ⌜foldAbsFrac As fracsOut ℓ = none⌝ := by
  dsimp only [OwnAbsListNested]
  have hmono : ∀ {k A}, As[k]? = some A →
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOut A.absId) (extraIn A.absId) ⊢
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOut A.absId) (extraIn A.absId) ∗
        ⌜fracsOut A.absId ℓ = none⌝ := fun {k A} hget => by
    iintro HA
    icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, ⟨_, %hfout⟩⟩
    isplitl [HA]; · iexact HA
    ipureintro
    have hfs := hfout ℓ
    rw [hnot A (List.mem_of_getElem? hget)] at hfs
    cases h : fracsOut A.absId ℓ <;> simp_all
  refine (BI.BigSepL.bigSepL_mono hmono).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans ?_
  refine BI.sep_mono_right <| BI.BigSepL.bigSepL_pure_intro.trans <| BI.pure_mono fun hall => ?_
  refine foldAbsFrac_eq_none_of_forall fun A hmem => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact hall k A (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩)

private theorem ownAbsEntryNested_addrAgree
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF}
    {fracsReq fracsOut : FracMap}
    {extraOut extraIn : List (AbsId × (List DataVal → IProp GF))}
    {A : RegionAbs} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut A extraOut extraIn ⊢
      TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut A extraOut extraIn := by
  unfold OwnAbsEntryNested
  iintro ⟨#Htri, Hrest⟩
  isplitl []; · iexact Htri
  · isplitl []; · iexact Htri
    · iexact Hrest

private theorem ownAbsListNested_triplesAddrAgree
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF}
    {fracsReq fracsOut : AbsId → FracMap}
    {extraOut extraIn : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {As : List RegionAbs} :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut As extraOut extraIn ⊢
      TriplesAddrAgree L S (absTriples As) ∗
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut As extraOut extraIn := by
  induction As with
  | nil =>
    iintro H
    isplitl []
    · unfold TriplesAddrAgree absTriples
      iintro !> %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s ⟨⟨%A, %hmem, _⟩, _⟩
      cases hmem
    · iexact H
  | cons A As ih =>
    unfold OwnAbsListNested
    unfold OwnAbsListNested at ih
    iintro ⟨HA, HAs⟩
    ihave ⟨#HtriA, HA⟩ := ownAbsEntryNested_addrAgree $$ HA
    ihave ⟨#HtriAs, HAs⟩ := ih $$ HAs
    isplitl []
    · unfold TriplesAddrAgree absTriples
      iintro !> %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s ⟨⟨%B, %hB, %htr⟩, %hS⟩
      rcases List.mem_cons.mp hB with rfl | hB'
      · iapply HtriA; ipureintro; exact ⟨htr, hS⟩
      · iapply HtriAs; ipureintro; exact ⟨⟨B, hB', htr⟩, hS⟩
    · isplitl [HA]; · iexact HA
      · iexact HAs

theorem OwnAbsListNested.addrAgree
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF}
    {fracsReq fracsOut : AbsId → FracMap}
    {extraOut extraIn : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {Ω : LLBCSharp.State} :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut Ω.abs extraOut extraIn ⊢
      AbsNestedShrAddrAgree L S Ω ∗
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut Ω.abs extraOut extraIn := by
  iintro H
  ihave ⟨#Htri, H⟩ := ownAbsListNested_triplesAddrAgree $$ H
  isplitl []
  · iapply AbsNestedShrAddrAgree.of_triples; iexact Htri
  · iexact H

theorem OwnIntermNested.absAddrAgree
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      AbsNestedShrAddrAgree L S Ω ∗
      OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ := by
  unfold OwnIntermNested
  iintro ⟨%edges, Hp, Henv, Habs, Hrest⟩
  ihave ⟨#Htri, Habs⟩ := OwnAbsListNested.addrAgree $$ Habs
  isplitl []; · iexact Htri
  · iexists edges; iframe Hp Henv Habs Hrest

end NestedMintingHelpers

/-! ## Section 1b: Pure & `OwnVal` Helpers for Shared-Borrow Minting -/

section NestedMintPure

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem valAllSymBs_of_findSharedLoan? {v w : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hf : v.findSharedLoan? ℓ = some w) : ∀ σ ∈ valAllSymBs w, σ ∈ valAllSymBs v := by
  induction v with
  | loanShr ℓ₀ u ih =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hf; split at hf
    · cases hf; exact fun _ hp => hp
    · exact ih hf
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hf
    cases h0 : v₀.findSharedLoan? ℓ with
    | some u =>
      have heq : some u = some w := by simpa [h0] using hf
      cases heq; exact fun p hp => List.mem_append_left _ (ih₀ h0 p hp)
    | none =>
      have h1 : v₁.findSharedLoan? ℓ = some w := by simpa [h0] using hf
      exact fun p hp => List.mem_append_right _ (ih₁ h1 p hp)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [LLBCSharp.Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => cases hf

private theorem list_findSome?_mem_nl {α β : Type _} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some y => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self, hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨a, ha, hfa⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private theorem not_mem_valAllSymBs_of_findSharedLoanVal? {Ω : LLBCSharp.State}
    {σ : LLBCSharp.SymId} {ℓ : LLBCSharp.Loan} {v_shr : LLBCSharp.Val}
    (hnsymB : σ ∉ stateValSymBs Ω) (hfind : Ω.findSharedLoanVal? ℓ = some v_shr) :
    σ ∉ valAllSymBs v_shr := by
  intro hm; apply hnsymB
  unfold LLBCSharp.State.findSharedLoanVal? at hfind; dsimp only [] at hfind
  cases henv : List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ)
      (FiniteMap.toList Ω.env) with
  | some w =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, z⟩, hmem, hf⟩ := list_findSome?_mem_nl henv
    have hget : Ω.get? id = some z := LawfulFiniteMap.toList_get.mp hmem
    exact mem_stateValSymBs_iff.mpr (Or.inl ⟨id, z, hget,
      mem_valAllSymBs_iff.mp (valAllSymBs_of_findSharedLoan? hf σ hm)⟩)
  | none =>
    rw [henv] at hfind
    obtain ⟨A, hA, hfa⟩ := list_findSome?_mem_nl hfind
    obtain ⟨z, hz, hf⟩ := list_findSome?_mem_nl hfa
    exact mem_stateValSymBs_iff.mpr (Or.inr ⟨A, hA, z, hz,
      mem_valAllSymBs_iff.mp (valAllSymBs_of_findSharedLoan? hf σ hm)⟩)

private theorem valContainsSymB_of_valContainsOwnedSymB {σ : LLBCSharp.SymId} :
    ∀ {v : LLBCSharp.Val}, valContainsOwnedSymB σ v = Bool.true → valContainsSymB σ v = Bool.true
  | .symB _ _, h => h
  | .lit _, h | .rawPtr _ _ _, h | .bot _, h | .loanMut _ _, h | .borrowShr _ _, h
  | .borrowRes _ _, h | .sym _ _, h | .ignored _, h | .loanShr _ _, h => by
    simp [valContainsOwnedSymB] at h
  | .left v₀ _, h | .right v₀ _, h | .borrowMut _ v₀, h =>
    valContainsSymB_of_valContainsOwnedSymB (v := v₀) h
  | .pair v₀ v₁, h => by
    simp only [valContainsOwnedSymB, Bool.or_eq_true] at h
    simp only [valContainsSymB, Bool.or_eq_true]
    exact h.imp valContainsSymB_of_valContainsOwnedSymB valContainsSymB_of_valContainsOwnedSymB

private theorem valAllSymBs_update_eq_of_eq :
    ∀ {vh : LLBCSharp.ValHole} {z u w z' : LLBCSharp.Val},
      z.lookup vh = some u → z.update vh w = some z' →
      valAllSymBs w = valAllSymBs u → valAllSymBs z' = valAllSymBs z
  | .here, _, _, _, _, hlk, hupd, heq => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hupd
    subst hlk; subst hupd; exact heq
  | .step vh₀ δ, z, u, w, z', hlk, hupd, heq => by
    cases hm : z.lookup vh₀ with
    | none => cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> rw [hm] at hlk <;> cases hlk
    | some p =>
      cases δ <;> cases p <;>
        simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, hm] at hlk hupd <;> try cases hlk
      · exact valAllSymBs_update_eq_of_eq hm hupd (by simp [valAllSymBs, heq])
      · exact valAllSymBs_update_eq_of_eq hm hupd (by simp [valAllSymBs, heq])
      · exact valAllSymBs_update_eq_of_eq hm hupd (by simp [valAllSymBs, heq])
      · exact valAllSymBs_update_eq_of_eq hm hupd (by simp [valAllSymBs, heq])
      · exact valAllSymBs_update_eq_of_eq hm hupd (by simp [valAllSymBs, heq])
      · exact valAllSymBs_update_eq_of_eq hm hupd (by simp [valAllSymBs, heq])

private theorem shareSymRel_shrOrig_eq {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ σ sr, S_sym σ = some sr → ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig := by
  intro σ sr hσ
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨_, u_shr, shr, h1, h2, _⟩ := hrel.1 σ hc
    rw [h1] at hσ; cases hσ; exact ⟨.shared u_shr shr, h2, rfl⟩
  · exact ⟨sr, (hrel.2 σ (Bool.eq_false_iff.mpr hc)).trans hσ, rfl⟩

private theorem shareSymRel_none_iff {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    (σ : LLBCSharp.SymId) : S_sym σ = none ↔ S_sym' σ = none := by
  constructor
  · intro hnone
    by_cases hc : valContainsOwnedSymB σ v = Bool.true
    · obtain ⟨_, _, _, h1, _⟩ := hrel.1 σ hc; rw [h1] at hnone; cases hnone
    · exact (hrel.2 σ (Bool.eq_false_iff.mpr hc)).trans hnone
  · intro hnone'
    by_cases hc : valContainsOwnedSymB σ v = Bool.true
    · obtain ⟨_, _, _, _, h2, _⟩ := hrel.1 σ hc; rw [h2] at hnone'; cases hnone'
    · rw [← hrel.2 σ (Bool.eq_false_iff.mpr hc)]; exact hnone'

private theorem shareSymRel_isSome {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    {σ : LLBCSharp.SymId} (hs : (S_sym σ).isSome = Bool.true) :
    (S_sym' σ).isSome = Bool.true := by
  cases hσ : S_sym σ with
  | none => simp [hσ] at hs
  | some sr => obtain ⟨sr', hσ', _⟩ := shareSymRel_shrOrig_eq hrel σ sr hσ; simp [hσ']

private theorem shrSpineOK_of_shareRel :
    ∀ {τ : LLBCSharp.Ty} {v_own u_shr : LLBC.Val},
      LLBC.ShareRel v_own u_shr →
      ShrSpineOK τ v_own = Bool.true → ShrSpineOK τ u_shr = Bool.true
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _
  | .rawPtr _, _, _, _, _ | .unsafeCell _, _, _, _, _
  | .refMut _ _, _, _, _, _ | .adt _, _, _, _, _ => rfl
  | .ref _ _, _, _, _, hsp => by simp [ShrSpineOK] at hsp
  | .pair _ _, v_own, _, hrel, hsp => by
    cases v_own with
    | pair _ _ =>
      cases hrel with
      | pair h₀ h₁ =>
        simp only [ShrSpineOK, Bool.and_eq_true] at hsp ⊢
        exact ⟨shrSpineOK_of_shareRel h₀ hsp.1, shrSpineOK_of_shareRel h₁ hsp.2⟩
    | _ => simp [ShrSpineOK] at hsp
  | .sum τ₀ τ₁, v_own, _, hrel, hsp => by
    cases v_own with
    | left _ _ =>
      cases hrel with
      | left h => exact @shrSpineOK_of_shareRel τ₀ _ _ h hsp
    | right _ _ =>
      cases hrel with
      | right h => exact @shrSpineOK_of_shareRel τ₁ _ _ h hsp
    | _ => simp [ShrSpineOK] at hsp

private theorem shareSymRel_shrSpineOK {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ σ sr, S_sym σ = some sr →
      ∃ sr', S_sym' σ = some sr' ∧ (∀ τ, ShrSpineOK τ sr.lv = Bool.true → ShrSpineOK τ sr'.lv = Bool.true) := by
  intro σ sr hσ
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨v_own, u_shr, shr, h1, h2, hkm⟩ := hrel.1 σ hc
    rw [h1] at hσ; cases hσ
    exact ⟨.shared u_shr shr, h2, fun _ hsp => shrSpineOK_of_shareRel hkm.to_shareRel hsp⟩
  · exact ⟨sr, (hrel.2 σ (Bool.eq_false_iff.mpr hc)).trans hσ, fun _ hsp => hsp⟩

private theorem shareSymRel_not_mem_eq {v : LLBCSharp.Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    {σ : LLBCSharp.SymId} (hnot : σ ∉ valAllSymBs v) : S_sym' σ = S_sym σ := by
  apply hrel.2 σ
  cases hc : valContainsOwnedSymB σ v
  · rfl
  · exact False.elim (hnot (mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsOwnedSymB hc)))

private theorem symRawShrBagOf_of_shareSymRel_nl {γt : LLBC.ThreadId} {v : LLBCSharp.Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ (xs : List LLBCSharp.SymId),
      symRawShrBagOf (GF := GF) γt S_sym xs ⊢ symRawShrBagOf γt S_sym' xs
  | [] => .rfl
  | σ :: xs => by
    dsimp only [symRawShrBagOf]
    refine BI.sep_mono ?_ (symRawShrBagOf_of_shareSymRel_nl hrel xs)
    cases hσ : S_sym σ with
    | none => exact BI.false_elim
    | some sr =>
      obtain ⟨sr', hσ', heq⟩ := shareSymRel_shrOrig_eq hrel σ sr hσ
      rw [hσ']; dsimp only; rw [heq]

private theorem val_lookup_containsLoanShr_nl {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → u.containsLoanShr ℓ = Bool.true → v.containsLoanShr ℓ = Bool.true
  | .here, _, _, hl, hc => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
  | .step vh δ, v, u, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some w =>
        rw [hm] at hl
        cases w <;> cases hl
        exact val_lookup_containsLoanShr_nl hm (by simp_all [LLBCSharp.Val.containsLoanShr])

private theorem val_lookup_containsBorrowShrRes_nl {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → u.containsBorrowShrRes ℓ = Bool.true →
      v.containsBorrowShrRes ℓ = Bool.true
  | .here, _, _, hl, hc => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
  | .step vh δ, v, u, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some w =>
        rw [hm] at hl
        cases w <;> cases hl
        exact val_lookup_containsBorrowShrRes_nl hm (by simp_all [LLBCSharp.Val.containsBorrowShrRes])

private theorem val_containsBorrowShrRes_of_update_imp_nl {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {z w z' : LLBCSharp.Val},
      z.update vh w = some z' → z'.containsBorrowShrRes ℓ = Bool.true →
      z.containsBorrowShrRes ℓ = Bool.true ∨ w.containsBorrowShrRes ℓ = Bool.true
  | .here, _, _, _, hu, hc => by
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hu; subst hu; exact Or.inr hc
  | .step vh δ, z, w, z', hu, hc => by
    cases hm : z.lookup vh with
    | none => cases δ <;> simp only [LLBCSharp.Val.update, hm] at hu <;> cases hu
    | some p =>
      cases δ <;> cases p <;>
        simp only [LLBCSharp.Val.update, hm] at hu <;> try cases hu
      · rcases val_containsBorrowShrRes_of_update_imp_nl hu hc with h1 | h2
        · exact Or.inl h1
        · rcases Bool.or_eq_true _ _ |>.mp h2 with h2a | h2b
          · exact Or.inr h2a
          · exact Or.inl (val_lookup_containsBorrowShrRes_nl hm (by simp [LLBCSharp.Val.containsBorrowShrRes, h2b]))
      · rcases val_containsBorrowShrRes_of_update_imp_nl hu hc with h1 | h2
        · exact Or.inl h1
        · rcases Bool.or_eq_true _ _ |>.mp h2 with h2a | h2b
          · exact Or.inl (val_lookup_containsBorrowShrRes_nl hm (by simp [LLBCSharp.Val.containsBorrowShrRes, h2a]))
          · exact Or.inr h2b
      · rcases val_containsBorrowShrRes_of_update_imp_nl hu hc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases val_containsBorrowShrRes_of_update_imp_nl hu hc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases val_containsBorrowShrRes_of_update_imp_nl hu hc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      · rcases val_containsBorrowShrRes_of_update_imp_nl hu hc with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2

private theorem val_countLoanShr_eq_of_update_eq_nl {ℓ' : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {z u w z' : LLBCSharp.Val}
    (hl : z.lookup vh = some u) (hu : z.update vh w = some z')
    (heq : w.countLoanShr ℓ' = u.countLoanShr ℓ') :
    z'.countLoanShr ℓ' = z.countLoanShr ℓ' := by
  have hadd := val_countLoanShr_update_add_ag hl hu ℓ'; omega

private theorem not_containsBorrowShrRes_of_freshLoan_nl {Ω : LLBCSharp.State} {ℓ : LLBCSharp.Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := fun hc =>
  hfresh (containsLoan_of_containsBorrowShrRes_state hc)

private theorem val_containsLoanShr_of_count_pos_nl {ℓ : LLBCSharp.Loan} :
    ∀ {v : LLBCSharp.Val}, 0 < v.countLoanShr ℓ → v.containsLoanShr ℓ = Bool.true
  | .loanShr ℓ₀ u, h => by
    simp only [LLBCSharp.Val.countLoanShr] at h
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true]
    split at h
    · rename_i heq; left; simpa [beq_iff_eq] using heq
    · right; exact val_containsLoanShr_of_count_pos_nl (by omega)
  | .pair v₀ v₁, h => by
    simp only [LLBCSharp.Val.countLoanShr] at h
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true]
    by_cases h0 : 0 < v₀.countLoanShr ℓ
    · left; exact val_containsLoanShr_of_count_pos_nl h0
    · right; exact val_containsLoanShr_of_count_pos_nl (by omega)
  | .left v₀ _, h | .right v₀ _, h | .borrowMut _ v₀, h =>
    val_containsLoanShr_of_count_pos_nl (v := v₀) h
  | .lit _, h | .rawPtr _ _ _, h | .bot _, h | .loanMut _ _, h | .borrowShr _ _, h
  | .borrowRes _ _, h | .sym _ _, h | .symB _ _, h | .ignored _, h => by
    simp [LLBCSharp.Val.countLoanShr] at h

private theorem state_freshSharedLoan_containsLoanShr_env_nl {Ω : LLBCSharp.State}
    {id_r : LLBCSharp.Ident} {v_r w_r : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan}
    (hid : Ω.get? id_r = some v_r)
    (hcnt : ∀ ℓ₀, w_r.countLoanShr ℓ₀ = (if ℓ₀ = ℓ then 1 else 0) + v_r.countLoanShr ℓ₀) :
    (∃ id w, (Ω.set id_r w_r).get? id = some w ∧ w.containsLoanShr ℓ' = Bool.true) ↔
      ℓ' = ℓ ∨ ∃ id w, Ω.get? id = some w ∧ w.containsLoanShr ℓ' = Bool.true := by
  constructor
  · rintro ⟨id, w, hw, hc⟩
    change (Ω.set id_r w_r) id = some w at hw
    by_cases heq : id = id_r
    · subst heq
      simp only [LLBCSharp.State.set_apply, beq_self_eq_true, ↓reduceIte] at hw; cases hw
      have hpos := val_countLoanShr_pos_of_containsLoanShr_nl hc
      rw [hcnt ℓ'] at hpos
      by_cases hℓ : ℓ' = ℓ
      · exact Or.inl hℓ
      · simp [hℓ] at hpos
        exact Or.inr ⟨id, v_r, hid, val_containsLoanShr_of_count_pos_nl hpos⟩
    · rw [LLBCSharp.State.set_ne _ _ heq] at hw; exact Or.inr ⟨id, w, hw, hc⟩
  · rintro (rfl | ⟨id, w, hw, hc⟩)
    · refine ⟨id_r, w_r, ?_, ?_⟩
      · change (Ω.set id_r w_r) id_r = some w_r; simp [LLBCSharp.State.set_apply]
      · exact val_containsLoanShr_of_count_pos_nl (by rw [hcnt ℓ']; simp only [↓reduceIte]; omega)
    · by_cases heq : id = id_r
      · subst heq; rw [hid] at hw; cases hw
        refine ⟨id, w_r, ?_, ?_⟩
        · change (Ω.set id w_r) id = some w_r; simp [LLBCSharp.State.set_apply]
        · have hpos := val_countLoanShr_pos_of_containsLoanShr_nl hc
          exact val_containsLoanShr_of_count_pos_nl (by rw [hcnt ℓ']; omega)
      · exact ⟨id, w, by change (Ω.set id_r w_r) id = some w; rw [LLBCSharp.State.set_ne _ _ heq]; exact hw, hc⟩

private theorem val_update_preserves_mut_and_bor_nl :
    ∀ {vh : LLBCSharp.ValHole} {z u w z' : LLBCSharp.Val},
      z.lookup vh = some u → z.update vh w = some z' →
      (∀ ℓ, w.containsLoanMut ℓ = u.containsLoanMut ℓ) →
      (∀ ℓ, w.containsBorrowMut ℓ = u.containsBorrowMut ℓ) →
      (∀ ℓ, w.containsBorrowShrRes ℓ = u.containsBorrowShrRes ℓ) →
      (∀ ℓ, z'.containsLoanMut ℓ = z.containsLoanMut ℓ) ∧
      (∀ ℓ, z'.containsBorrowMut ℓ = z.containsBorrowMut ℓ) ∧
      (∀ ℓ, z'.containsBorrowShrRes ℓ = z.containsBorrowShrRes ℓ)
  | .here, _, _, _, _, hlk, hupd, hm, hb, hs => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hupd
    subst hlk; subst hupd; exact ⟨hm, hb, hs⟩
  | .step vh₀ δ, z, u, w, z', hlk, hupd, hm, hb, hs => by
    cases hsub : z.lookup vh₀ with
    | none => cases δ <;> simp only [LLBCSharp.Val.lookup, hsub] at hlk <;> cases hlk
    | some p =>
      cases δ <;> cases p <;>
        simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, hsub] at hlk hupd <;> try cases hlk
      · exact val_update_preserves_mut_and_bor_nl hsub hupd
          (fun ℓ => by simp [LLBCSharp.Val.containsLoanMut, hm ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowMut, hb ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowShrRes, hs ℓ])
      · exact val_update_preserves_mut_and_bor_nl hsub hupd
          (fun ℓ => by simp [LLBCSharp.Val.containsLoanMut, hm ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowMut, hb ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowShrRes, hs ℓ])
      · exact val_update_preserves_mut_and_bor_nl hsub hupd
          (fun ℓ => by simp [LLBCSharp.Val.containsLoanMut, hm ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowMut, hb ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowShrRes, hs ℓ])
      · exact val_update_preserves_mut_and_bor_nl hsub hupd
          (fun ℓ => by simp [LLBCSharp.Val.containsLoanMut, hm ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowMut, hb ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowShrRes, hs ℓ])
      · exact val_update_preserves_mut_and_bor_nl hsub hupd
          (fun ℓ => by simp [LLBCSharp.Val.containsLoanMut, hm ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowMut, hb ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowShrRes, hs ℓ])
      · exact val_update_preserves_mut_and_bor_nl hsub hupd
          (fun ℓ => by simp [LLBCSharp.Val.containsLoanMut, hm ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowMut, hb ℓ])
          (fun ℓ => by simp [LLBCSharp.Val.containsBorrowShrRes, hs ℓ])

private theorem val_wrapLoanShr_preserves_mut_and_bor_nl {ℓ : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {z u z' : LLBCSharp.Val}
    (hlk : z.lookup vh = some u) (hupd : z.update vh (.loanShr ℓ u) = some z') :
    (∀ ℓ', z'.containsLoanMut ℓ' = z.containsLoanMut ℓ') ∧
    (∀ ℓ', z'.containsBorrowMut ℓ' = z.containsBorrowMut ℓ') ∧
    (∀ ℓ', z'.containsBorrowShrRes ℓ' = z.containsBorrowShrRes ℓ') :=
  val_update_preserves_mut_and_bor_nl hlk hupd (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem list_flatMap_set_eq_of_eq_nl {α β : Type _} (f : α → List β) :
    ∀ {xs : List α} {idx : Nat} {x y : α},
      xs[idx]? = some x → f y = f x → (xs.set idx y).flatMap f = xs.flatMap f
  | [], _, _, _, h, _ => by cases h
  | _ :: _, 0, _, _, h, heq => by cases h; simp [List.set, List.flatMap_cons, heq]
  | _ :: xs, idx + 1, x, y, h, heq => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, List.flatMap_cons, list_flatMap_set_eq_of_eq_nl f h heq]

private theorem list_mem_set_self_nl {α : Type _} {xs : List α} {idx : Nat} {x y : α}
    (h : xs[idx]? = some x) : y ∈ xs.set idx y := by
  induction xs generalizing idx with
  | nil => cases h
  | cons a xs ih =>
    cases idx with
    | zero => exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih (by simpa using h))

private theorem list_mem_set_ne_nl {α : Type _} {xs : List α} {idx i : Nat} {x y : α}
    (h : xs[i]? = some x) (hne : i ≠ idx) : x ∈ xs.set idx y := by
  induction xs generalizing idx i with
  | nil => cases h
  | cons a xs ih =>
    cases idx with
    | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ j => exact List.mem_cons_of_mem _ (List.mem_of_getElem? (by simpa using h))
    | succ idx' =>
      cases i with
      | zero => cases h; exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (ih (by simpa using h) (fun e => hne (congrArg Nat.succ e)))

private theorem abs_containsLoanShr_excl_of_unique_nl {Ω : LLBCSharp.State} {A : RegionAbs}
    {idx : Nat} {z_r z_r' : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan}
    (hidx : A.vals[idx]? = some z_r)
    (hcount : ∀ ℓ₀, z_r'.countLoanShr ℓ₀ = (if ℓ₀ = ℓ then 1 else 0) + z_r.countLoanShr ℓ₀)
    (hfresh : Ω.FreshLoan ℓ) :
    let A' : RegionAbs := { A with vals := A.vals.set idx z_r' }
    (A'.containsLoanShr ℓ' = Bool.true ↔ ℓ' = ℓ ∨ A.containsLoanShr ℓ' = Bool.true) ∧
    (∀ B ∈ Ω.abs, B.absId ≠ A.absId → B.containsLoanShr ℓ' = Bool.true → ℓ' ≠ ℓ) ∧
    (∀ id w, Ω.get? id = some w → w.containsLoanShr ℓ = Bool.true → False) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hc
      by_cases hℓ : ℓ' = ℓ
      · exact Or.inl hℓ
      · right
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        rcases List.mem_or_eq_of_mem_set hz with hz0 | rfl
        · exact List.any_eq_true.mpr ⟨z, hz0, hzc⟩
        · have hpos := val_countLoanShr_pos_of_containsLoanShr_nl hzc
          rw [hcount ℓ'] at hpos; simp [hℓ] at hpos
          exact List.any_eq_true.mpr ⟨z_r, List.mem_of_getElem? hidx,
            val_containsLoanShr_of_count_pos_nl hpos⟩
    · rintro (rfl | hc)
      · exact List.any_eq_true.mpr ⟨z_r', list_mem_set_self_nl hidx,
          val_containsLoanShr_of_count_pos_nl (by rw [hcount ℓ']; simp only [↓reduceIte]; omega)⟩
      · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
        apply List.any_eq_true.mpr
        by_cases hieq : i = idx
        · subst hieq
          have hzr : A.vals[i] = z_r := Option.some.inj (by rw [← hidx, List.getElem?_eq_getElem])
          have hpos := val_countLoanShr_pos_of_containsLoanShr_nl hzc
          rw [hzr] at hpos
          exact ⟨z_r', list_mem_set_self_nl hidx,
            val_containsLoanShr_of_count_pos_nl (by rw [hcount ℓ']; omega)⟩
        · exact ⟨A.vals[i], list_mem_set_ne_nl (List.getElem?_eq_getElem hi) hieq, hzc⟩
  · intro B hB _ hc rfl
    exact hfresh (Or.inr ⟨B, hB, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr hc⟩)
  · intro id w hid hc
    exact hfresh (Or.inl ⟨id, w, hid, LLBCSharp.Val.containsLoan_of_containsLoanShr hc⟩)

private theorem not_mem_valAllSymBs_of_env_ne_nl {Ω : LLBCSharp.State} {id_r id' : LLBCSharp.Ident}
    {v_r w : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    (hnd : (stateValSymBs Ω).Nodup) (hid : Ω.get? id_r = some v_r) (hm : σ ∈ valAllSymBs v_r)
    (hid' : Ω.get? id' = some w) (hne : id' ≠ id_r) : σ ∉ valAllSymBs w := by
  intro hw
  have hp := stateValSymBs_set_perm (id := id_r) (v := v_r) (w := .lit .unit)
    (add := []) (sub := valAllSymBs v_r) hid (by simp [valAllSymBs])
  have hnd' := (hp.nodup_iff).mp (by simpa using hnd)
  have hdisj := (List.nodup_append.mp hnd').2.2 σ
  exact hdisj (mem_stateValSymBs_iff.mpr (Or.inl ⟨id', w, by
    change (Ω.set id_r (.lit .unit)) id' = some w
    rw [LLBCSharp.State.set_ne _ _ hne]; exact hid', mem_valAllSymBs_iff.mp hw⟩)) σ hm rfl

private theorem not_mem_valAllSymBs_of_abs_nl {Ω : LLBCSharp.State} {id_r : LLBCSharp.Ident}
    {v_r : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    (hnd : (stateValSymBs Ω).Nodup) (hid : Ω.get? id_r = some v_r) (hm : σ ∈ valAllSymBs v_r) :
    ∀ A ∈ Ω.abs, ∀ z ∈ A.vals, σ ∉ valAllSymBs z := by
  intro A hA z hz hw
  have hp := stateValSymBs_set_perm (id := id_r) (v := v_r) (w := .lit .unit)
    (add := []) (sub := valAllSymBs v_r) hid (by simp [valAllSymBs])
  have hnd' := (hp.nodup_iff).mp (by simpa using hnd)
  have hdisj := (List.nodup_append.mp hnd').2.2 σ
  exact hdisj (mem_stateValSymBs_iff.mpr (Or.inr ⟨A, hA, z, hz, mem_valAllSymBs_iff.mp hw⟩)) σ hm rfl

private theorem valHole_append_assoc_nl (a b : LLBCSharp.ValHole) :
    ∀ c, (a.append b).append c = a.append (b.append c)
  | .here => rfl
  | .step c' δ => by simp only [LLBCSharp.ValHole.append, valHole_append_assoc_nl a b c']

private theorem valHole_uncons_nl : ∀ vh : LLBCSharp.ValHole,
    vh = .here ∨ ∃ δ vh', vh = (LLBCSharp.ValHole.step .here δ).append vh'
  | .here => Or.inl rfl
  | .step vh₀ δ =>
    match valHole_uncons_nl vh₀ with
    | Or.inl rfl => Or.inr ⟨δ, .here, rfl⟩
    | Or.inr ⟨δ₀, vh', h⟩ => Or.inr ⟨δ₀, .step vh' δ, by rw [h]; rfl⟩

private theorem val_containsLoanShr_eq_of_wrap_ne_nl {ℓ ℓ' : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {z v z' : LLBCSharp.Val}
    (hlk : z.lookup vh = some v) (hupd : z.update vh (.loanShr ℓ v) = some z') (hne : ℓ' ≠ ℓ) :
    z'.containsLoanShr ℓ' = z.containsLoanShr ℓ' := by
  have heq : z'.countLoanShr ℓ' = z.countLoanShr ℓ' :=
    val_countLoanShr_eq_of_update_eq_nl hlk hupd
      (by simp [LLBCSharp.Val.countLoanShr, beq_false_of_ne hne])
  cases h1 : z'.containsLoanShr ℓ' <;> cases h2 : z.containsLoanShr ℓ'
  · rfl
  · have := val_countLoanShr_pos_of_containsLoanShr_nl h2
    rw [← heq] at this
    have := val_containsLoanShr_of_count_pos_nl this; rw [h1] at this; cases this
  · have := val_countLoanShr_pos_of_containsLoanShr_nl h1
    rw [heq] at this
    have := val_containsLoanShr_of_count_pos_nl this; rw [h2] at this; cases this
  · rfl

private theorem val_lookup_step_sizeOf_lt_nl {δ : LLBCSharp.ValStep} {z p : LLBCSharp.Val}
    (h : z.lookup (.step .here δ) = some p) : sizeOf p < sizeOf z := by
  cases δ <;> cases z <;> simp only [LLBCSharp.Val.lookup] at h <;> cases h <;> simp <;> omega

private theorem val_findSharedLoan?_wrapLoanShr_aux_nl : ∀ (n : Nat)
    {z : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {v z' : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan},
    sizeOf z ≤ n →
    z.lookup vh = some v → z.update vh (.loanShr ℓ v) = some z' →
    ℓ' ≠ ℓ →
    ∀ w', z'.findSharedLoan? ℓ' = some w' →
      z.findSharedLoan? ℓ' = some w' ∨
      (∃ w vh_sub, z.findSharedLoan? ℓ' = some w ∧
        w.lookup vh_sub = some v ∧ w.update vh_sub (.loanShr ℓ v) = some w')
  | 0, z, _, _, _, _, _, hsz, _, _, _, _, _ => by cases z <;> simp at hsz
  | n + 1, z, vh, v, z', ℓ, ℓ', hsz, hlk, hupd, hne, w', hf => by
    rcases valHole_uncons_nl vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hupd
      subst hlk; subst hupd
      simp only [LLBCSharp.Val.findSharedLoan?] at hf
      split at hf
      · rename_i heq; exact absurd (beq_iff_eq.mp heq).symm hne
      · exact Or.inl hf
    · cases hp_lk : z.lookup (.step .here δ) with
      | none => rw [val_lookup_append_none hp_lk] at hlk; cases hlk
      | some p =>
        have hlt : sizeOf p < sizeOf z := val_lookup_step_sizeOf_lt_nl hp_lk
        have hpn : sizeOf p ≤ n := by omega
        rw [val_lookup_append hp_lk] at hlk
        obtain ⟨p', hp_upd, hz'_upd⟩ := val_update_append_inv hp_lk hupd
        have hp_sub := hlk
        cases δ <;> cases z <;>
          simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update] at hp_lk hz'_upd <;>
          cases hp_lk <;> cases hz'_upd
        · -- pairFst
          rename_i v₁
          simp only [LLBCSharp.Val.findSharedLoan?] at hf ⊢
          cases hz₀' : p'.findSharedLoan? ℓ' with
          | some _ =>
            rw [hz₀'] at hf; cases hf
            rcases val_findSharedLoan?_wrapLoanShr_aux_nl n hpn hp_sub hp_upd hne w' hz₀' with hz₀ | ⟨w, vhs, hz₀, hwlk, hwupd⟩
            · rw [hz₀]; exact Or.inl rfl
            · rw [hz₀]; exact Or.inr ⟨w, vhs, rfl, hwlk, hwupd⟩
          | none =>
            rw [hz₀'] at hf
            have hz₀_none : p.findSharedLoan? ℓ' = none := by
              rw [LLBCSharp.Val.findSharedLoan?_eq_none_iff] at hz₀' ⊢
              rw [← val_countLoanShr_eq_of_update_eq_nl hp_sub hp_upd
                (by simp [LLBCSharp.Val.countLoanShr, beq_false_of_ne hne])]
              exact hz₀'
            rw [hz₀_none]; exact Or.inl hf
        · -- pairSnd
          rename_i v₀
          simp only [LLBCSharp.Val.findSharedLoan?] at hf ⊢
          cases hz₀ : v₀.findSharedLoan? ℓ' with
          | some _ => rw [hz₀] at hf; exact Or.inl hf
          | none =>
            rw [hz₀] at hf
            exact val_findSharedLoan?_wrapLoanShr_aux_nl n hpn hp_sub hp_upd hne w' hf
        · exact val_findSharedLoan?_wrapLoanShr_aux_nl n hpn hp_sub hp_upd hne w' hf
        · exact val_findSharedLoan?_wrapLoanShr_aux_nl n hpn hp_sub hp_upd hne w' hf
        · exact val_findSharedLoan?_wrapLoanShr_aux_nl n hpn hp_sub hp_upd hne w' hf
        · rename_i ℓ₀
          simp only [LLBCSharp.Val.findSharedLoan?] at hf ⊢
          by_cases hℓ : (ℓ₀ == ℓ') = true
          · simp only [hℓ, ↓reduceIte] at hf ⊢; cases hf; exact Or.inr ⟨p, vh', rfl, hp_sub, hp_upd⟩
          · simp only [hℓ, Bool.false_eq_true, ↓reduceIte] at hf ⊢
            exact val_findSharedLoan?_wrapLoanShr_aux_nl n hpn hp_sub hp_upd hne w' hf

private theorem val_findSharedLoan?_wrapLoanShr_nl
    {z : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {v z' : LLBCSharp.Val} {ℓ ℓ' : LLBCSharp.Loan}
    (hlk : z.lookup vh = some v) (hupd : z.update vh (.loanShr ℓ v) = some z') (hne : ℓ' ≠ ℓ) :
    ∀ w', z'.findSharedLoan? ℓ' = some w' →
      z.findSharedLoan? ℓ' = some w' ∨
      (∃ w vh_sub, z.findSharedLoan? ℓ' = some w ∧
        w.lookup vh_sub = some v ∧ w.update vh_sub (.loanShr ℓ v) = some w') :=
  val_findSharedLoan?_wrapLoanShr_aux_nl (sizeOf z) (Nat.le_refl _) hlk hupd hne

private theorem abs_find?_absId_eq_self_nl {As : List RegionAbs} {A : RegionAbs}
    (hnd : (As.map RegionAbs.absId).Nodup) (hA : A ∈ As) :
    As.find? (fun B => B.absId == A.absId) = some A := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.find?]
    rcases List.mem_cons.mp hA with rfl | hA'
    · simp
    · have hne : (B.absId == A.absId) = false := by
        cases hb : B.absId == A.absId with
        | false => rfl
        | true => exact absurd ⟨A, hA', (beq_iff_eq.mp hb).symm⟩ hnd.1
      simp only [hne]; exact ih hnd.2 hA'

private theorem state_lookup_abs_here_nl {Ω : LLBCSharp.State} {A : RegionAbs} {idx : Nat}
    (hall : Ω.AllUniqueAbs) (hA : A ∈ Ω.abs) (hi : idx < A.vals.length) :
    Ω.lookup (.abs A.absId idx) = some A.vals[idx] := by
  simp only [LLBCSharp.State.lookup, LLBCSharp.State.findAbs?, abs_find?_absId_eq_self_nl hall hA,
    List.getElem?_eq_getElem hi]

private theorem state_set_wrapLoanShr_find_ne_nl {Ω : LLBCSharp.State}
    {id_r : LLBCSharp.Ident} {v_r w_r : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {v : LLBCSharp.Val}
    {ℓ ℓ' : LLBCSharp.Loan} {w' : LLBCSharp.Val}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hid : Ω.get? id_r = some v_r)
    (hlk : v_r.lookup vh = some v) (hupd : v_r.update vh (.loanShr ℓ v) = some w_r)
    (hne : ℓ' ≠ ℓ)
    (hfind : (Ω.set id_r w_r).findSharedLoanVal? ℓ' = some w') :
    Ω.findSharedLoanVal? ℓ' = some w' ∨
    (∃ w vh_sub, Ω.findSharedLoanVal? ℓ' = some w ∧
      w.lookup vh_sub = some v ∧ w.update vh_sub (.loanShr ℓ v) = some w') := by
  unfold LLBCSharp.State.findSharedLoanVal? at hfind
  dsimp only [] at hfind
  cases henv : List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ')
      (FiniteMap.toList (Ω.set id_r w_r).env) with
  | some u =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, z⟩, hmem, hf⟩ := list_findSome?_mem_nl henv
    have hget : (Ω.set id_r w_r).get? id = some z := LawfulFiniteMap.toList_get.mp hmem
    change (Ω.set id_r w_r) id = some z at hget
    by_cases heq : id = id_r
    · subst heq
      simp only [LLBCSharp.State.set_apply, beq_self_eq_true, ↓reduceIte] at hget; cases hget
      rcases val_findSharedLoan?_wrapLoanShr_nl hlk hupd hne w' hf with hvr | ⟨w, vhs, hvr, hwlk, hwupd⟩
      · left
        exact LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
          (show Ω.lookup (.id id) = some v_r from hid)
          (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false (h := .id id) rfl) hvr
      · right
        exact ⟨w, vhs, LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
          (show Ω.lookup (.id id) = some v_r from hid)
          (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false (h := .id id) rfl) hvr, hwlk, hwupd⟩
    · rw [LLBCSharp.State.set_ne _ _ heq] at hget
      left
      exact LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
        (show Ω.lookup (.id id) = some z from hget)
        (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false (h := .id id) rfl) hf
  | none =>
    rw [henv] at hfind
    obtain ⟨A, hA, hfa⟩ := list_findSome?_mem_nl hfind
    obtain ⟨z, hz, hf⟩ := list_findSome?_mem_nl hfa
    obtain ⟨idx, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    left
    exact LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
      (state_lookup_abs_here_nl hall hA hi) (hall.uniqueAbsIn _) hf

private theorem state_updateAbs_wrapLoanShr_find_ne_nl {Ω : LLBCSharp.State}
    {A : RegionAbs} {idx : Nat} {z_r z_r' : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {v : LLBCSharp.Val}
    {ℓ ℓ' : LLBCSharp.Loan} {w' : LLBCSharp.Val}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hA : A ∈ Ω.abs) (hidx : A.vals[idx]? = some z_r)
    (hlk : z_r.lookup vh = some v) (hupd : z_r.update vh (.loanShr ℓ v) = some z_r')
    (hne : ℓ' ≠ ℓ)
    (hfind : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ' = some w') :
    Ω.findSharedLoanVal? ℓ' = some w' ∨
    (∃ w vh_sub, Ω.findSharedLoanVal? ℓ' = some w ∧
      w.lookup vh_sub = some v ∧ w.update vh_sub (.loanShr ℓ v) = some w') := by
  unfold LLBCSharp.State.findSharedLoanVal? at hfind
  dsimp only [LLBCSharp.State.updateAbsVals] at hfind
  cases henv : List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ')
      (FiniteMap.toList Ω.env) with
  | some u =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, z⟩, hmem, hf⟩ := list_findSome?_mem_nl henv
    have hget : Ω.get? id = some z := LawfulFiniteMap.toList_get.mp hmem
    left
    exact LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
      (show Ω.lookup (.id id) = some z from hget)
      (LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false (h := .id id) rfl) hf
  | none =>
    rw [henv] at hfind
    obtain ⟨B', hB', hfa⟩ := list_findSome?_mem_nl hfind
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hbid : (B.absId == A.absId) = true
    · have hBeq : B = A := by
        have := abs_find?_absId_eq_self_nl hall hB
        rw [beq_iff_eq.mp hbid, abs_find?_absId_eq_self_nl hall hA] at this
        exact Option.some.inj this.symm
      subst hBeq
      simp only [hbid, ↓reduceIte] at hfa
      obtain ⟨z, hz, hf⟩ := list_findSome?_mem_nl hfa
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      by_cases hjeq : j = idx
      · subst hjeq
        have hlen : j < B.vals.length := by simpa using hj
        have hget : B.vals[j] = z_r := Option.some.inj (by rw [← hidx, List.getElem?_eq_getElem hlen])
        have hset : (B.vals.set j z_r')[j] = z_r' := List.getElem_set_self (by simpa using hlen)
        rw [hset] at hf
        rcases val_findSharedLoan?_wrapLoanShr_nl hlk hupd hne w' hf with hzr | ⟨w, vhs, hzr, hwlk, hwupd⟩
        · left
          refine LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
            (state_lookup_abs_here_nl hall hB hlen) (hall.uniqueAbsIn _) (by rw [hget]; exact hzr)
        · right
          refine ⟨w, vhs, LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
            (state_lookup_abs_here_nl hall hB hlen) (hall.uniqueAbsIn _) (by rw [hget]; exact hzr),
            hwlk, hwupd⟩
      · have hlen : j < B.vals.length := by simpa using hj
        have hne_get : (B.vals.set idx z_r')[j] = B.vals[j] := by
          rw [List.getElem_set_ne (Ne.symm hjeq)]
        rw [hne_get] at hf
        left
        exact LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
          (state_lookup_abs_here_nl hall hB hlen) (hall.uniqueAbsIn _) hf
    · simp only [hbid, Bool.false_eq_true, ↓reduceIte] at hfa
      obtain ⟨z, hz, hf⟩ := list_findSome?_mem_nl hfa
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      left
      exact LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ')
        (state_lookup_abs_here_nl hall hB hj) (hall.uniqueAbsIn _) hf

private theorem evalVal_update_sub_aux_nl : ∀ (n : Nat)
    {w : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {v w' : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    {Ω : LLBCSharp.State} {ρ : DataEnv} {hv? : Option DataVal},
    sizeOf w ≤ n →
    w.lookup vh = some v → w.update vh (.loanShr ℓ v) = some w' →
    EvalValData Ω ρ w hv? → EvalValData Ω ρ w' hv?
  | 0, w, _, _, _, _, _, _, _, hsz, _, _, _ => by cases w <;> simp at hsz
  | n + 1, w, vh, v, w', ℓ, Ω, ρ, hv?, hsz, hlk, hupd, hev => by
    rcases valHole_uncons_nl vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hupd
      subst hlk; subst hupd
      exact .loanShr _ hev
    · cases hp_lk : w.lookup (.step .here δ) with
      | none => rw [val_lookup_append_none hp_lk] at hlk; cases hlk
      | some p =>
        have hlt : sizeOf p < sizeOf w := val_lookup_step_sizeOf_lt_nl hp_lk
        have hpn : sizeOf p ≤ n := by omega
        rw [val_lookup_append hp_lk] at hlk
        obtain ⟨p', hp_upd, hw'_upd⟩ := val_update_append_inv hp_lk hupd
        cases δ <;> cases w <;>
          simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update] at hp_lk hw'_upd <;>
          cases hp_lk <;> cases hw'_upd
        · cases hev; exact .pair (evalVal_update_sub_aux_nl n hpn hlk hp_upd (by assumption)) (by assumption)
        · cases hev; exact .pair (by assumption) (evalVal_update_sub_aux_nl n hpn hlk hp_upd (by assumption))
        · cases hev; exact .left _ (evalVal_update_sub_aux_nl n hpn hlk hp_upd (by assumption))
        · cases hev; exact .right _ (evalVal_update_sub_aux_nl n hpn hlk hp_upd (by assumption))
        · cases hev; exact .borrowMut _ (evalVal_update_sub_aux_nl n hpn hlk hp_upd (by assumption))
        · cases hev; exact .loanShr _ (evalVal_update_sub_aux_nl n hpn hlk hp_upd (by assumption))

private theorem evalVal_update_sub_nl {w : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    {v w' : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {Ω : LLBCSharp.State} {ρ : DataEnv} {hv? : Option DataVal}
    (hlk : w.lookup vh = some v) (hupd : w.update vh (.loanShr ℓ v) = some w')
    (hev : EvalValData Ω ρ w hv?) : EvalValData Ω ρ w' hv? :=
  evalVal_update_sub_aux_nl (sizeOf w) (Nat.le_refl _) hlk hupd hev

private theorem evalVal_congr_wrapLoanShr_nl {Ω Ω' : LLBCSharp.State} {ρ : DataEnv}
    {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hfresh : Ω.FreshLoan ℓ)
    (hfind : ∀ ℓ' w', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = some w' →
      Ω.findSharedLoanVal? ℓ' = some w' ∨
      (∃ w vh_sub, Ω.findSharedLoanVal? ℓ' = some w ∧
        w.lookup vh_sub = some v ∧ w.update vh_sub (.loanShr ℓ v) = some w'))
    (hnone_eq : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = none → Ω.findSharedLoanVal? ℓ' = none) :
    ∀ {z : LLBCSharp.Val} {hv? : Option DataVal},
      EvalValData Ω ρ z hv? →
      (∀ ℓ', z.containsBorrowShrRes ℓ' = Bool.true → ℓ' ≠ ℓ) →
      EvalValData Ω' ρ z hv? := by
  intro z hv? hev
  have hnot_bor : ∀ ℓ' w, Ω.findSharedLoanVal? ℓ' = some w →
      ∀ ℓ'', w.containsBorrowShrRes ℓ'' = Bool.true → ℓ'' ≠ ℓ := by
    intro ℓ' w hfw ℓ'' hc rfl
    exact not_containsBorrowShrRes_of_freshLoan_nl hfresh
      (containsBorrowShrRes_of_findSharedLoanVal? hfw hc)
  induction hev with
  | lit l => intro _; exact .lit l
  | rawPtr bi off τ => intro _; exact .rawPtr bi off τ
  | bot τ => intro _; exact .bot τ
  | loanMut ℓ₀ τ => intro _; exact .loanMut ℓ₀ τ
  | ignored τ => intro _; exact .ignored τ
  | sym _ => intro _; exact .sym _ _
  | symB _ => intro _; exact .symB _ _
  | left _ _ ih => intro hne; exact .left _ (ih hne)
  | right _ _ ih => intro hne; exact .right _ (ih hne)
  | borrowMut _ _ ih => intro hne; exact .borrowMut _ (ih hne)
  | loanShr _ _ ih => intro hne; exact .loanShr _ (ih hne)
  | pair _ _ ih0 ih1 =>
    intro hne
    refine .pair (ih0 fun ℓ' hc => hne ℓ' ?_) (ih1 fun ℓ' hc => hne ℓ' ?_)
    · simp [LLBCSharp.Val.containsBorrowShrRes, hc]
    · simp [LLBCSharp.Val.containsBorrowShrRes, hc]
  | @borrowShr ℓ' _ v_s _ h0 _ ih =>
    intro hne
    have hℓ' : ℓ' ≠ ℓ := hne ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes])
    cases hf' : Ω'.findSharedLoanVal? ℓ' with
    | none => rw [hnone_eq ℓ' hℓ' hf'] at h0; cases h0
    | some w' =>
      rcases hfind ℓ' w' hℓ' hf' with h0eq | ⟨w, vhs, hw0, hwlk, hwupd⟩
      · rw [h0] at h0eq; cases h0eq
        exact .borrowShr _ hf' (ih (hnot_bor ℓ' v_s h0))
      · rw [h0] at hw0; cases hw0
        exact .borrowShr _ hf' (evalVal_update_sub_nl hwlk hwupd (ih (hnot_bor ℓ' v_s h0)))
  | @borrowRes ℓ' _ v_s _ h0 _ ih =>
    intro hne
    have hℓ' : ℓ' ≠ ℓ := hne ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes])
    cases hf' : Ω'.findSharedLoanVal? ℓ' with
    | none => rw [hnone_eq ℓ' hℓ' hf'] at h0; cases h0
    | some w' =>
      rcases hfind ℓ' w' hℓ' hf' with h0eq | ⟨w, vhs, hw0, hwlk, hwupd⟩
      · rw [h0] at h0eq; cases h0eq
        exact .borrowRes _ hf' (ih (hnot_bor ℓ' v_s h0))
      · rw [h0] at hw0; cases hw0
        exact .borrowRes _ hf' (evalVal_update_sub_nl hwlk hwupd (ih (hnot_bor ℓ' v_s h0)))

private theorem valMatchesLLBCShr_update_same_aux_nl : ∀ (n : Nat)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {z : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {v z' : LLBCSharp.Val}
    {ℓ : LLBCSharp.Loan} {u_pl u_sub : LLBC.Val} {hv_s hu_v : DataVal},
    sizeOf z ≤ n →
    z.lookup vh = some v → z.update vh (.loanShr ℓ v) = some z' →
    S ℓ = some (u_sub, hu_v) →
    ValMatchesLLBCShr L S ρ v u_sub hu_v S_sym →
    u_pl.lookup (stripShrValHole vh) = some u_sub →
    dataValLookup? hv_s vh = some hu_v →
    ValMatchesLLBCShr L S ρ z u_pl hv_s S_sym →
    ValMatchesLLBCShr L S ρ z' u_pl hv_s S_sym
  | 0, _, _, _, _, z, _, _, _, _, _, _, _, _, hsz, _, _, _, _, _, _, _ => by cases z <;> simp at hsz
  | n + 1, _, _, _, _, z, vh, v, z', ℓ, u_pl, u_sub, hv_s, hu_v, hsz, hlk, hupd, hSℓ, hmv, hupl, hdv, hmz => by
    rcases valHole_uncons_nl vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hupd
      subst hlk; subst hupd
      simp only [stripShrValHole_here, LLBC.Val.lookup, dataValLookup?, Option.some.injEq] at hupl hdv
      subst hupl; subst hdv
      dsimp only [ValMatchesLLBCShr]
      exact ⟨hSℓ, hmv⟩
    · cases hp_lk : z.lookup (.step .here δ) with
      | none => rw [val_lookup_append_none hp_lk] at hlk; cases hlk
      | some p =>
        have hlt : sizeOf p < sizeOf z := val_lookup_step_sizeOf_lt_nl hp_lk
        have hpn : sizeOf p ≤ n := by omega
        rw [val_lookup_append hp_lk] at hlk
        obtain ⟨p', hp_upd, hz'_upd⟩ := val_update_append_inv hp_lk hupd
        cases δ <;> cases z <;>
          simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update] at hp_lk hz'_upd <;>
          cases hp_lk <;> cases hz'_upd
        · -- pairFst
          rename_i v₁
          dsimp only [ValMatchesLLBCShr] at hmz ⊢
          rcases hmz with ⟨u₀, u₁, d₀, d₁, rfl, rfl, hm₀, hm₁⟩
          rw [stripShrValHole_append, llbc_lookup_append (u := u₀) rfl] at hupl
          rw [dataValLookup?_append (hu := d₀) (by simp [dataValLookup?])] at hdv
          exact ⟨u₀, u₁, d₀, d₁, rfl, rfl,
            valMatchesLLBCShr_update_same_aux_nl n hpn hlk hp_upd hSℓ hmv hupl hdv hm₀, hm₁⟩
        · -- pairSnd
          rename_i v₀
          dsimp only [ValMatchesLLBCShr] at hmz ⊢
          rcases hmz with ⟨u₀, u₁, d₀, d₁, rfl, rfl, hm₀, hm₁⟩
          rw [stripShrValHole_append, llbc_lookup_append (u := u₁) rfl] at hupl
          rw [dataValLookup?_append (hu := d₁) (by simp [dataValLookup?])] at hdv
          exact ⟨u₀, u₁, d₀, d₁, rfl, rfl, hm₀,
            valMatchesLLBCShr_update_same_aux_nl n hpn hlk hp_upd hSℓ hmv hupl hdv hm₁⟩
        · -- left
          dsimp only [ValMatchesLLBCShr] at hmz ⊢
          rcases hmz with ⟨u₀, τ₁', d₀, rfl, hszτ, rfl, hm₀⟩
          rw [stripShrValHole_append, llbc_lookup_append (u := u₀) rfl] at hupl
          rw [dataValLookup?_append (hu := d₀) (by simp [dataValLookup?])] at hdv
          exact ⟨u₀, τ₁', d₀, rfl, hszτ, rfl,
            valMatchesLLBCShr_update_same_aux_nl n hpn hlk hp_upd hSℓ hmv hupl hdv hm₀⟩
        · -- right
          dsimp only [ValMatchesLLBCShr] at hmz ⊢
          rcases hmz with ⟨u₁, τ₀', d₁, rfl, hszτ, rfl, hm₁⟩
          rw [stripShrValHole_append, llbc_lookup_append (u := u₁) rfl] at hupl
          rw [dataValLookup?_append (hu := d₁) (by simp [dataValLookup?])] at hdv
          exact ⟨u₁, τ₀', d₁, rfl, hszτ, rfl,
            valMatchesLLBCShr_update_same_aux_nl n hpn hlk hp_upd hSℓ hmv hupl hdv hm₁⟩
        · -- borrowMut
          dsimp only [ValMatchesLLBCShr] at hmz ⊢
          rcases hmz with ⟨u₀, rfl, hm₀⟩
          rw [stripShrValHole_append, llbc_lookup_append (u := u₀) rfl] at hupl
          rw [dataValLookup?_append (hu := hv_s) (by simp [dataValLookup?])] at hdv
          exact ⟨u₀, rfl,
            valMatchesLLBCShr_update_same_aux_nl n hpn hlk hp_upd hSℓ hmv hupl hdv hm₀⟩
        · -- loanShr
          rename_i ℓ₀
          dsimp only [ValMatchesLLBCShr] at hmz ⊢
          rcases hmz with ⟨hS₀, hm₀⟩
          rw [stripShrValHole_append] at hupl
          simp only [stripShrValHole] at hupl
          rw [llbc_lookup_append (u := u_pl) rfl] at hupl
          rw [dataValLookup?_append (hu := hv_s) (by simp [dataValLookup?])] at hdv
          exact ⟨hS₀,
            valMatchesLLBCShr_update_same_aux_nl n hpn hlk hp_upd hSℓ hmv hupl hdv hm₀⟩

private theorem valMatchesLLBCShr_update_same_nl
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {z : LLBCSharp.Val} {vh : LLBCSharp.ValHole} {v z' : LLBCSharp.Val}
    {ℓ : LLBCSharp.Loan} {u_pl u_sub : LLBC.Val} {hv_s hu_v : DataVal}
    (hlk : z.lookup vh = some v) (hupd : z.update vh (.loanShr ℓ v) = some z')
    (hSℓ : S ℓ = some (u_sub, hu_v))
    (hmv : ValMatchesLLBCShr L S ρ v u_sub hu_v S_sym)
    (hupl : u_pl.lookup (stripShrValHole vh) = some u_sub)
    (hdv : dataValLookup? hv_s vh = some hu_v)
    (hmz : ValMatchesLLBCShr L S ρ z u_pl hv_s S_sym) :
    ValMatchesLLBCShr L S ρ z' u_pl hv_s S_sym :=
  valMatchesLLBCShr_update_same_aux_nl (sizeOf z) (Nat.le_refl _) hlk hupd hSℓ hmv hupl hdv hmz

private theorem nfrac_sub_le_self_nl (a b : NFrac) : NFrac.le (NFrac.sub a b) a := by
  intro i; dsimp only [NFrac.sub, Qnn.sub]
  have ha := (a.fn i).property; have hb := (b.fn i).property
  split <;> simp <;> grind

private theorem nfrac_sub_sub_le_nl (a b : NFrac) : NFrac.le (NFrac.sub a (NFrac.sub a b)) b := by
  intro i; dsimp only [NFrac.sub, Qnn.sub]
  have ha := (a.fn i).property; have hb := (b.fn i).property
  split <;> split <;> simp <;> grind

private theorem val_containsLoanShr_of_findSharedLoan?_nl {ℓ : LLBCSharp.Loan} :
    ∀ {v w : LLBCSharp.Val}, v.findSharedLoan? ℓ = some w → v.containsLoanShr ℓ = Bool.true
  | .loanShr ℓ₀ u, w, hf => by
    simp only [LLBCSharp.Val.findSharedLoan?] at hf
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true]
    split at hf
    · rename_i h; left; exact beq_iff_eq.mpr (beq_iff_eq.mp h).symm
    · right; exact val_containsLoanShr_of_findSharedLoan?_nl hf
  | .pair v₀ v₁, w, hf => by
    simp only [LLBCSharp.Val.findSharedLoan?] at hf
    simp only [LLBCSharp.Val.containsLoanShr, Bool.or_eq_true]
    cases h0 : v₀.findSharedLoan? ℓ with
    | some _ => left; exact val_containsLoanShr_of_findSharedLoan?_nl h0
    | none => rw [h0] at hf; right; exact val_containsLoanShr_of_findSharedLoan?_nl hf
  | .left v₀ _, w, hf | .right v₀ _, w, hf | .borrowMut _ v₀, w, hf =>
    val_containsLoanShr_of_findSharedLoan?_nl (v := v₀) hf
  | .lit _, _, hf | .rawPtr _ _ _, _, hf | .bot _, _, hf | .loanMut _ _, _, hf
  | .borrowShr _ _, _, hf | .borrowRes _ _, _, hf | .sym _ _, _, hf | .symB _ _, _, hf
  | .ignored _, _, hf => by cases hf

private theorem state_containsLoanShr_of_findSharedLoanVal?_nl {Ω : LLBCSharp.State}
    {ℓ : LLBCSharp.Loan} {w : LLBCSharp.Val} (hfind : Ω.findSharedLoanVal? ℓ = some w) :
    Ω.containsLoanShr ℓ := by
  unfold LLBCSharp.State.findSharedLoanVal? at hfind; dsimp only [] at hfind
  cases henv : List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ)
      (FiniteMap.toList Ω.env) with
  | some u =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, z⟩, hmem, hf⟩ := list_findSome?_mem_nl henv
    exact Or.inl ⟨id, z, LawfulFiniteMap.toList_get.mp hmem, val_containsLoanShr_of_findSharedLoan?_nl hf⟩
  | none =>
    rw [henv] at hfind
    obtain ⟨A, hA, hfa⟩ := list_findSome?_mem_nl hfind
    obtain ⟨z, hz, hf⟩ := list_findSome?_mem_nl hfa
    exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz, val_containsLoanShr_of_findSharedLoan?_nl hf⟩⟩

private theorem OwnIntermNested.peek_nested_loanShr_addr
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan} {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    {ℓ_s : LLBCSharp.Loan} {w_s : LLBCSharp.Val}
    (hfind : Ω.findSharedLoanVal? ℓ_s = some w_s) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      (∃ a_r u_pl hv_s, ⌜S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ.vars w_s u_pl hv_s S_sym⌝ ∗ (L ℓ_s ↦addr a_r)) ∗
        OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ := by
  iintro Hst
  icases OwnIntermNested.pool_facts $$ Hst with ⟨⟨%hls, %hcov, %hpos, %hfind_S⟩, Hst⟩
  obtain ⟨u_pl, hv_s, hS, hm⟩ := hfind_S ℓ_s w_s hfind
  have hno := ValMatchesLLBCShr.hasNoLoanShr hm
  have hcl : Ω.containsLoanShr ℓ_s := state_containsLoanShr_of_findSharedLoanVal?_nl hfind
  obtain ⟨q, hq⟩ := optFracIsPos_iff.mp (hpos ℓ_s hcl)
  let f_rem : FracMap := fun ℓ' => if ℓ' == ℓ_s then none else f_pool ℓ'
  have hsplit : f_pool = FracMap.add f_rem (FracMap.single ℓ_s q.toShrFrac) := by
    funext ℓ'
    by_cases heq : ℓ' = ℓ_s
    · subst heq; simp [FracMap.add, FracMap.single, f_rem, hq, optQpAdd]
    · simp [f_rem, heq, optQpAdd_none_right]
  unfold OwnIntermNested
  icases Hst with ⟨%edges, %hp, Henv, Habs, Hbag, Hsb⟩
  ihave Hbag_split : shrTokBag γt L S (FracMap.add f_rem (FracMap.single ℓ_s q.toShrFrac)) ls_pool $$ [Hbag]
  · rw [← hsplit]; iexact Hbag
  icases (shrTokBag_add γt L S f_rem (FracMap.single ℓ_s q.toShrFrac) ls_pool).mp $$ Hbag_split with ⟨Hrem, Hsing⟩
  icases (shrTokBag_single (hcov ℓ_s (by simp [hq])) hls).mp $$ Hsing with Htok
  dsimp only [optShrTok]
  icases Htok with ⟨%a_r, %u_pl', %hv_s', %hS', Hshr, #Haddr⟩
  rw [hS] at hS'; cases hS'
  ihave Hbag' : shrTokBag γt L S f_pool ls_pool $$ [Hrem Hshr]
  · ihave Hbag'' : shrTokBag γt L S (FracMap.add f_rem (FracMap.single ℓ_s q.toShrFrac)) ls_pool $$ [Hrem Hshr]
    · iapply (shrTokBag_add γt L S f_rem (FracMap.single ℓ_s q.toShrFrac) ls_pool).mpr
      isplitl [Hrem]; · iexact Hrem
      · iapply (shrTokBag_single (hcov ℓ_s (by simp [hq])) hls).mpr
        dsimp only [optShrTok]; iexists a_r, u_pl, hv_s; isplitl []; · ipureintro; exact hS
        · iframe Hshr Haddr
    · rw [hsplit]; iexact Hbag''
  isplitl []
  · iexists a_r, u_pl, hv_s; isplitl []; · ipureintro; exact ⟨hS, hno, hm⟩
    · iexact Haddr
  · iexists edges; isplitl []; · ipureintro; exact hp
    · iframe Henv Habs Hbag' Hsb

private theorem triplesAddrAgree_mint_transfer_sym_nl
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {vals : List LLBCSharp.Val} {idx : Nat} {z_r z_r' w_s v : LLBCSharp.Val}
    {vh_loan vh_sub : LLBCSharp.ValHole} {ℓ_s ℓ : LLBCSharp.Loan}
    {a_r a : PL.Addr} {u_pl u_sub : LLBC.Val} {hv_s hu_v : DataVal}
    (hidx : vals[idx]? = some z_r)
    (hnot_shr : z_r.containsLoanShr ℓ = Bool.false)
    (hloan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hsub : w_s.lookup vh_sub = some v)
    (hlook : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hupd : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hL' : ∀ ℓ', (∃ z, z ∈ vals ∧ z.containsLoanShr ℓ' = Bool.true) → L' ℓ' = L ℓ')
    (hS' : ∀ ℓ', (∃ z, z ∈ vals ∧ z.containsLoanShr ℓ' = Bool.true) → S' ℓ' = S ℓ')
    (hS_s : S ℓ_s = some (u_pl, hv_s))
    (_hm_ws : ValMatchesLLBCShr L S ρ w_s u_pl hv_s S_sym)
    (hu_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hS_ℓ : S' ℓ = some (u_sub, hu_v))
    (hall_lk : ∀ vh_a anc w_a, z_r.lookup vh_a = some (.loanShr anc w_a) →
      ∃ u_a hv_a, S anc = some (u_a, hv_a) ∧ ValMatchesLLBCShr L S ρ w_a u_a hv_a S_sym) :
    ⊢@{IProp GF}
      (L ℓ_s ↦addr a_r) -∗
      HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
      (L' ℓ ↦addr a) -∗
      TriplesAddrAgree L S (NestedShrTriple vals) -∗
      TriplesAddrAgree L' S' (NestedShrTriple (vals.set idx z_r')) := by
  iintro #Ha_r #Hha_sub #Ha_ℓ #Htri
  have hz_r : z_r ∈ vals := List.mem_of_getElem? hidx
  have htr_L : ∀ ℓ_a p_a ℓ_b, valShrTriples z_r ℓ_a p_a ℓ_b →
      L' ℓ_a = L ℓ_a ∧ S' ℓ_a = S ℓ_a ∧ L' ℓ_b = L ℓ_b := fun ℓ_a p_a ℓ_b ht => by
    have hc := valShrTriples_containsLoanShr ht
    exact ⟨hL' _ ⟨z_r, hz_r, hc.1⟩, hS' _ ⟨z_r, hz_r, hc.1⟩, hL' _ ⟨z_r, hz_r, hc.2⟩⟩
  unfold TriplesAddrAgree
  iintro !> %ℓ₀ %ℓ₁ %p %a₀ %a₁ %u₀ %hv₀ ⟨%htr, %hS'₀⟩
  rcases htr with ⟨z, hz, htz⟩
  rcases List.mem_or_eq_of_mem_set hz with hz₀ | rfl
  · have hc := valShrTriples_containsLoanShr htz
    rw [hS' ℓ₀ ⟨z, hz₀, hc.1⟩] at hS'₀
    rw [hL' ℓ₀ ⟨z, hz₀, hc.1⟩, hL' ℓ₁ ⟨z, hz₀, hc.2⟩]
    iintro Ha₀ Hha
    iapply Htri $$ %ℓ₀ %ℓ₁ %p %a₀ %a₁ %u₀ %hv₀ [] Ha₀ Hha
    ipureintro; exact ⟨⟨z, hz₀, htz⟩, hS'₀⟩
  · rcases valShrTriples_update hlook hupd _ _ _ htz with hzr | hnew | ⟨vh_a, w_a, r, p', hlk_a, hQ, hn, hp_eq⟩
    · have ⟨h1, h2, h3⟩ := htr_L ℓ₀ p ℓ₁ hzr
      rw [h2] at hS'₀; rw [h1, h3]
      iintro Ha₀ Hha
      iapply Htri $$ %ℓ₀ %ℓ₁ %p %a₀ %a₁ %u₀ %hv₀ [] Ha₀ Hha
      ipureintro; exact ⟨⟨z_r, hz_r, hzr⟩, hS'₀⟩
    · dsimp only [valShrTriples] at hnew
      rcases hnew with ⟨rfl, hn⟩ | htv
      · rw [hS_ℓ] at hS'₀; cases hS'₀
        have hc_tr : valShrTriples z_r ℓ_s ((stripShrValHole vh_sub).append p) ℓ₁ :=
          valShrTriples_of_lookup hloan _ _ _ (by dsimp only [valShrTriples]; exact Or.inl ⟨rfl, valShrNodes_lift hsub hn⟩)
        iintro #Ha₀ #Hha
        ihave %ha_eq := loanAddrTok_agree_wand $$ Ha_ℓ Ha₀
        subst ha_eq
        ihave #Hha_full := hasShrHoleAddr_join hu_sub p $$ Hha_sub Hha
        have ⟨_, _, hL_1⟩ := htr_L ℓ_s ((stripShrValHole vh_sub).append p) ℓ₁ hc_tr
        rw [hL_1]
        iapply Htri $$ %ℓ_s %ℓ₁ %((stripShrValHole vh_sub).append p) %a_r %a₁ %u_pl %hv_s [] Ha_r Hha_full
        ipureintro; exact ⟨⟨z_r, hz_r, hc_tr⟩, hS_s⟩
      · have hc_tr := valShrTriples_of_lookup hlook _ _ _ htv
        have ⟨h1, h2, h3⟩ := htr_L ℓ₀ p ℓ₁ hc_tr
        rw [h2] at hS'₀; rw [h1, h3]
        iintro Ha₀ Hha
        iapply Htri $$ %ℓ₀ %ℓ₁ %p %a₀ %a₁ %u₀ %hv₀ [] Ha₀ Hha
        ipureintro; exact ⟨⟨z_r, hz_r, hc_tr⟩, hS'₀⟩
    · have hwa_r : w_a.lookup r = some v := by
        have h1 : z_r.lookup (vh_a.step .loanShr) = some w_a := by
          simp only [LLBCSharp.Val.lookup, hlk_a]
        rw [hQ, val_lookup_append h1 r] at hlook; exact hlook
      dsimp only [valShrNodes] at hn
      rcases hn with ⟨rfl, rfl⟩ | hnv
      · rw [show (stripShrValHole r).append .here = stripShrValHole r from rfl] at hp_eq; subst hp_eq
        have hℓ₀_c : z_r.containsLoanShr ℓ₀ = Bool.true :=
          val_lookup_containsLoanShr_nl hlk_a (by simp [LLBCSharp.Val.containsLoanShr])
        have hL₀ : L' ℓ₀ = L ℓ₀ := hL' _ ⟨z_r, hz_r, hℓ₀_c⟩
        have hS₀ : S' ℓ₀ = S ℓ₀ := hS' _ ⟨z_r, hz_r, hℓ₀_c⟩
        rw [hL₀]; rw [hS₀] at hS'₀
        obtain ⟨u_a, hv_a, hSa, hma⟩ := hall_lk vh_a ℓ₀ w_a hlk_a
        rw [hSa] at hS'₀; cases hS'₀
        iintro #Ha₀ #Hha
        rcases agHole_loanShr_prefix_cmp hQ.symm with ⟨hvh, hr⟩ | ⟨mid, hvh, hr⟩ | ⟨mid, hvh, hr⟩
        · subst hvh; subst hr
          rw [hloan] at hlk_a; cases hlk_a
          rw [hS_s] at hSa; cases hSa
          ihave %ha_eq := loanAddrTok_agree_wand $$ Ha_r Ha₀
          subst ha_eq
          ihave %ha_sub := hasShrHoleAddr_agree $$ Hha_sub Hha
          subst ha_sub
          iexact Ha_ℓ
        · have hwm : w_s.lookup mid = some (.loanShr ℓ₀ w_a) := by
            have h1 : z_r.lookup (vh_loan.step .loanShr) = some w_s := by simp [LLBCSharp.Val.lookup, hloan]
            rw [hvh, val_lookup_append h1 mid] at hlk_a; exact hlk_a
          obtain ⟨u_m, hv_m, hu_mid, _, hm_mid⟩ := ValMatchesLLBCShr.lookup hwm _hm_ws
          dsimp only [ValMatchesLLBCShr] at hm_mid
          rw [hm_mid.1] at hSa; cases hSa
          have hc_mid : valShrTriples z_r ℓ_s (stripShrValHole mid) ℓ₀ :=
            valShrTriples_of_lookups hloan hwm
          have hp_sub : stripShrValHole vh_sub = (stripShrValHole mid).append (stripShrValHole r) := by
            rw [hr, stripShrValHole_append, stripShrValHole_step_loanShr]
          irevert Hha_sub; rw [hp_sub]; iintro #Hha_sub
          ihave #Hdet : □ (∀ a_m, HasShrHoleAddr a_r u_pl (stripShrValHole mid) a_m -∗ ⌜a_m = a₀⌝) $$ []
          · iintro !> %a_m #Hm
            ihave #Ha_m : L ℓ₀ ↦addr a_m $$ []
            · iapply Htri $$ %ℓ_s %ℓ₀ %(stripShrValHole mid) %a_r %a_m %u_pl %hv_s [] Ha_r Hm
              ipureintro; exact ⟨⟨z_r, hz_r, hc_mid⟩, hS_s⟩
            iapply loanAddrTok_agree_wand $$ Ha_m Ha₀
          icases hasShrHoleAddr_det hu_mid (stripShrValHole r) $$ Hdet Hha_sub Hha with %ha_sub
          subst ha_sub
          iexact Ha_ℓ
        · have hwm : w_a.lookup mid = some (.loanShr ℓ_s w_s) := by
            have h1 : z_r.lookup (vh_a.step .loanShr) = some w_a := by simp [LLBCSharp.Val.lookup, hlk_a]
            rw [hvh, val_lookup_append h1 mid] at hloan; exact hloan
          obtain ⟨u_m, hv_m, hu_mid, _, hm_mid⟩ := ValMatchesLLBCShr.lookup hwm hma
          dsimp only [ValMatchesLLBCShr] at hm_mid
          rw [hm_mid.1] at hS_s; cases hS_s
          have hc_mid : valShrTriples z_r ℓ₀ (stripShrValHole mid) ℓ_s :=
            valShrTriples_of_lookups hlk_a hwm
          have hp_r : stripShrValHole r = (stripShrValHole mid).append (stripShrValHole vh_sub) := by
            rw [hr, stripShrValHole_append, stripShrValHole_step_loanShr]
          irevert Hha; rw [hp_r]; iintro #Hha
          ihave #Hdet : □ (∀ a_m, HasShrHoleAddr a₀ u₀ (stripShrValHole mid) a_m -∗ ⌜a_m = a_r⌝) $$ []
          · iintro !> %a_m #Hm
            ihave #Ha_m : L ℓ_s ↦addr a_m $$ []
            · iapply Htri $$ %ℓ₀ %ℓ_s %(stripShrValHole mid) %a₀ %a_m %u₀ %hv₀ [] Ha₀ Hm
              ipureintro; exact ⟨⟨z_r, hz_r, hc_mid⟩, hSa⟩
            iapply loanAddrTok_agree_wand $$ Ha_m Ha_r
          icases hasShrHoleAddr_det hu_mid (stripShrValHole vh_sub) $$ Hdet Hha Hha_sub with %ha_sub
          subst ha_sub
          iexact Ha_ℓ
      · have hc_tr : valShrTriples z_r ℓ₀ p ℓ₁ := by
          rw [hp_eq]
          exact valShrTriples_of_lookup hlk_a _ _ _ (by dsimp only [valShrTriples]; exact Or.inl ⟨rfl, valShrNodes_lift hwa_r hnv⟩)
        have ⟨h1, h2, h3⟩ := htr_L ℓ₀ p ℓ₁ hc_tr
        rw [h2] at hS'₀; rw [h1, h3]
        iintro Ha₀ Hha
        iapply Htri $$ %ℓ₀ %ℓ₁ %p %a₀ %a₁ %u₀ %hv₀ [] Ha₀ Hha
        ipureintro; exact ⟨⟨z_r, hz_r, hc_tr⟩, hS'₀⟩

end NestedMintPure

/-! ## Section 2: `OwnIntermPureEmptyNested` & Shared-Borrow Minting on `OwnIntermNested` -/

section NestedMinting

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
variable {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem shrTokBag_deposit_fresh_single_flex_nl {γt : LLBC.ThreadId}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan) {ℓ_pl : LLBC.Loan}
    {a : PL.Addr} {u_pl : LLBC.Val} {hu : DataVal} {q : ShrFrac}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL_ℓ : L' ℓ = ℓ_pl) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_pl, hu)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ') :
    let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    shrTokBag (GF := GF) γt L S f_pool ls_pool -∗
      shrLoanTokFrac γt ℓ_pl q u_pl -∗ (ℓ_pl ↦addr a) -∗
      shrTokBag γt L' S' ((FracMap.single ℓ q).add f_pool')
        (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool) := by
  intro f_pool'
  iintro Hpool Hshr Haddr
  icases shrTokBag_extract_opt γt L S ℓ hls hcov $$ Hpool with ⟨_, Hpool₀⟩
  ihave Hpool₁ : shrTokBag (GF := GF) γt L' S f_pool' ls_pool $$ [Hpool₀]
  · iapply (shrTokBag_congr_loanMap fun ℓ' _ his =>
      (hL_ne ℓ' (by
        rintro rfl
        change (if (ℓ' == ℓ') = Bool.true then (none : Option ShrFrac) else f_pool ℓ').isSome = Bool.true at his
        simp at his)).symm) $$ Hpool₀
  ihave Hpool₂ : shrTokBag (GF := GF) γt L' S' f_pool' ls_pool $$ [Hpool₁]
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ his =>
      (hS_ne ℓ' (by
        rintro rfl
        change (if (ℓ' == ℓ') = Bool.true then (none : Option ShrFrac) else f_pool ℓ').isSome = Bool.true at his
        simp at his)).symm) $$ Hpool₁
  ihave Hopt : optShrTok (GF := GF) γt L' S' ℓ (some q) $$ [Hshr Haddr]
  · dsimp only [optShrTok]; iexists a, u_pl, hu
    isplitl []; · ipureintro; exact hS_ℓ
    · rw [hL_ℓ]; iframe Hshr Haddr
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' his =>
    hcov ℓ' (by by_cases he : ℓ' = ℓ <;> simp_all [f_pool'])
  iapply (shrTokBag_deposit_single γt L' S' ℓ q hls hcov') $$ [Hopt Hpool₂]
  iframe Hopt Hpool₂

private theorem evalVal_of_canTakeImmBor_match_at_nl {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {qTargets : FracMap} {Ω : LLBCSharp.State} {ρ : DataEnv}
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S) :
    ∀ {inShr : Bool} {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : DataVal},
      v.canTakeImmBor = Bool.true →
      (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none) →
      (if inShr then ValMatchesLLBCShr L S ρ v u_pl hu S_sym else ValMatchesLLBCOwn L S ρ v u_pl hu S_sym) →
      LLBCSharp.EvalValData Ω ρ v (some hu)
  | inShr, .lit l, _, _, _, _, hm => by
    cases inShr <;> rcases hm with ⟨_, rfl⟩ <;> exact .lit l
  | inShr, .rawPtr bi off τ, _, _, _, _, hm => by
    cases inShr <;> rcases hm with ⟨_, rfl⟩ <;> exact .rawPtr bi off τ
  | inShr, .sym σ τ, _, hu, _, _, hm => by
    have h₁ : ρ.lookup? (.sym σ) = some hu := by cases inShr <;> exact hm.1
    rw [← h₁]; exact .sym σ τ
  | inShr, .symB σ τ, _, hu, _, _, hm => by
    have h₁ : ρ.lookup? (.sym σ) = some hu := by
      cases inShr <;> rcases hm with ⟨_, hρ, _⟩ <;> exact hρ
    rw [← h₁]; exact .symB σ τ
  | inShr, .left v₀ τ₁, _, _, hcan, hqv, hm => by
    cases inShr
    · rcases hm with ⟨_, _, _, _, _, rfl, h₀⟩
      exact .left τ₁ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.false) (v := v₀) hcan hqv h₀)
    · rcases hm with ⟨_, _, _, _, _, rfl, h₀⟩
      exact .left τ₁ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.true) (v := v₀) hcan hqv h₀)
  | inShr, .right v₁ τ₀, _, _, hcan, hqv, hm => by
    cases inShr
    · rcases hm with ⟨_, _, _, _, _, rfl, h₁⟩
      exact .right τ₀ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.false) (v := v₁) hcan hqv h₁)
    · rcases hm with ⟨_, _, _, _, _, rfl, h₁⟩
      exact .right τ₀ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.true) (v := v₁) hcan hqv h₁)
  | inShr, .pair v₀ v₁, _, _, hcan, hqv, hm => by
    simp only [LLBCSharp.Val.canTakeImmBor, Bool.and_eq_true] at hcan
    cases inShr
    · rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
      exact .pair
        (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.false) hcan.1
          (fun ℓ' hc => hqv ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, hc])) hm₀)
        (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.false) hcan.2
          (fun ℓ' hc => hqv ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, hc])) hm₁)
    · rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
      exact .pair
        (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.true) hcan.1
          (fun ℓ' hc => hqv ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, hc])) hm₀)
        (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.true) hcan.2
          (fun ℓ' hc => hqv ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, hc])) hm₁)
  | inShr, .borrowShr ℓ₀ τ₀, _, hu, _, hqv, hm => by
    obtain ⟨u_s, hs⟩ : ∃ u_s, S ℓ₀ = some (u_s, hu) := by
      cases inShr <;> rcases hm with ⟨u_s, _, hs⟩ <;> exact ⟨u_s, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [LLBCSharp.Val.containsBorrowShrRes])) hs
    exact .borrowShr τ₀ hfw hew
  | inShr, .borrowRes ℓ₀ τ₀, _, hu, _, hqv, hm => by
    obtain ⟨u_s, hs⟩ : ∃ u_s, S ℓ₀ = some (u_s, hu) := by
      cases inShr <;> rcases hm with ⟨u_s, _, hs⟩ <;> exact ⟨u_s, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [LLBCSharp.Val.containsBorrowShrRes])) hs
    exact .borrowRes τ₀ hfw hew
  | inShr, .borrowMut ℓ₀ v₀, _, _, hcan, hqv, hm => by
    cases inShr
    · rcases hm with ⟨_, _, hm₀⟩
      exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.false) (v := v₀) hcan hqv hm₀)
    · rcases hm with ⟨_, _, hm₀⟩
      exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.true) (v := v₀) hcan hqv hm₀)
  | inShr, .loanShr ℓ₀ v₀, _, _, hcan, hqv, hm => by
    cases inShr
    · exact .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.true) (v := v₀) hcan hqv hm.2)
    · exact .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match_at_nl hagree (inShr := Bool.true) (v := v₀) hcan hqv hm.2)
  | _, .bot _, _, _, hcan, _, _ | _, .loanMut _ _, _, _, hcan, _, _ | _, .ignored _, _, _, hcan, _, _ => by
    simp [LLBCSharp.Val.canTakeImmBor] at hcan

private def OwnIntermPureEmptyNested (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool qTargets : FracMap) (ls_pool : List LLBCSharp.Loan)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (Ω : LLBCSharp.State) (ρ : DataEnv) : Prop :=
  let f_total := FracMap.add FracMap.empty
    (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)))
  (Ω.abs.map RegionAbs.absId).Nodup ∧
  (stateValSymBs Ω).Nodup ∧
  (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
  (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
    ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
  ls_pool.Nodup ∧
  (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
  (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
  (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
    f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
  (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
    optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
  (∀ ℓ q, qTargets ℓ = some q →
    (Ω.containsBorrowShrRes ℓ ∨ (FracMap.empty ℓ).isSome = Bool.true) ∧
    ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
  (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
  (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
    ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
      ValMatchesLLBCShr L S ρ v_shr u_pl hv_s S_sym) ∧
  ShrCtxLocalEvalAgree qTargets Ω ρ S ∧
  (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
  (∀ ℓ us, S_ext ℓ = some us → (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)

private theorem ownIntermPureEmptyNested_mint_env
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : DataEnv}
    {id_r : LLBCSharp.Ident} {v_r w_r v : LLBCSharp.Val} {vh_r : LLBCSharp.ValHole}
    {ℓ : LLBCSharp.Loan} {δ : Qp} {u_sub₀ u_sub u_wr' : LLBC.Val} {hu_v hv_r : DataVal} {inShr : Bool}
    (hall : Ω.AllUniqueAbs)
    (hp : OwnIntermPureEmptyNested L S S_sym fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ)
    (hg_eq : Ω.get? id_r = some v_r) (hlk : v_r.lookup vh_r = some v)
    (hvu : v_r.update vh_r (.loanShr ℓ v) = some w_r)
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id_r w_r).UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hsym_pres : ∀ σ sr, S_sym σ = some sr →
      ∃ sr', S_sym' σ = some sr' ∧ (∀ τ, ShrSpineOK τ sr.lv = Bool.true → ShrSpineOK τ sr'.lv = Bool.true))
    (hsym_eq : ∀ σ, σ ∉ valAllSymBs v_r → S_sym' σ = S_sym σ)
    (hfe_ℓ : foldEnvFrac Ω.env fracsEnv ℓ = none)
    (hfl_ℓ : foldEnvFrac Ω.env loanFracsEnv ℓ = none)
    (hfa_ℓ : foldAbsFrac Ω.abs fracsAbsOut ℓ = none)
    (hfind_self : (Ω.set id_r w_r).findSharedLoanVal? ℓ = some v)
    (hm_v : if inShr then ValMatchesLLBCShr L S ρ v u_sub₀ hu_v S_sym else ValMatchesLLBCOwn L S ρ v u_sub₀ hu_v S_sym)
    (hm_wr : ValMatchesLLBCOwn L' S' ρ w_r u_wr' hv_r S_sym') :
    let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    let f_pool'' : FracMap := (FracMap.single ℓ (ShrFrac.const δ)).add f_pool'
    let ls_pool' : List LLBCSharp.Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
    let loanFracsEnv' : LLBCSharp.Ident → FracMap := fun id' =>
      if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'
    OwnIntermPureEmptyNested L' S' S_sym' fracsEnv loanFracsEnv' fracsAbsReq fracsAbsOut
      f_pool'' qTargets ls_pool' L_ext S_ext (Ω.set id_r w_r) ρ := by
  intro f_pool' f_pool'' ls_pool' loanFracsEnv'
  rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hL_ext, hS_ext⟩
  have hsb_wr : valAllSymBs w_r = valAllSymBs v_r := valAllSymBs_update_eq_of_eq hlk hvu rfl
  have hperm_sb : (stateValSymBs Ω).Perm (stateValSymBs (Ω.set id_r w_r)) := by
    simpa only [List.append_nil] using stateValSymBs_set_perm (id := id_r) (add := []) (sub := []) hg_eq (by simp [hsb_wr])
  have hsb_nd' : (stateValSymBs (Ω.set id_r w_r)).Nodup := hsb_nd.perm hperm_sb
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id_r w_r), (S_sym' σ).isSome = Bool.true := by
    intro σ hσ
    have hs := hsb_some σ (hperm_sb.mem_iff.mpr hσ)
    cases hSσ : S_sym σ with
    | none => simp [hSσ] at hs
    | some sr => obtain ⟨sr', hσ', _⟩ := hsym_pres σ sr hSσ; simp [hσ']
  have hproj_some' : ∀ A ∈ (Ω.set id_r w_r).abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr', S_sym' p.symId = some sr' ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr'.lv = Bool.true) := by
    intro A hA p hp hp_np
    obtain ⟨sr, hsr, hsp⟩ := hproj_some A hA p hp hp_np
    obtain ⟨sr', hsr', hpres⟩ := hsym_pres p.symId sr hsr
    exact ⟨sr', hsr', fun hno => hpres p.ty (hsp hno)⟩
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan_nl hfresh
  have hq_ℓ : qTargets ℓ = none := by
    cases hq : qTargets ℓ with
    | none => rfl
    | some q =>
      rcases (hqt ℓ q hq).1 with hb | hf
      · exact False.elim (hno_br_st hb)
      · simp [FracMap.empty] at hf
  have hqv_none : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none := fun ℓ' hc => by
    rcases hq_v ℓ' hc with hq0 | hcl
    · exact hq0
    · cases hq : qTargets ℓ' with
      | none => rfl
      | some q => exact False.elim ((hqt ℓ' q hq).2.1 hcl)
  have hev_v : LLBCSharp.EvalValData Ω ρ v (some hu_v) :=
    evalVal_of_canTakeImmBor_match_at_nl hagree hcan hqv_none hm_v
  have hnot_br_v : v.containsBorrowShrRes ℓ = Bool.false := by
    cases hcb : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      exact False.elim (hfresh (.inl ⟨id_r, v_r, hg_eq,
        LLBCSharp.Val.containsBorrowShrRes_imp_containsLoan
          (val_lookup_containsBorrowShrRes_nl hlk hcb)⟩))
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hfold_eq : foldEnvFrac (Ω.set id_r w_r).env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some fracsEnv (fracsEnv id_r) hg_eq (w := w_r)
    rw [show (fun id' => if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id') = fracsEnv from
      funext fun id' => by by_cases he : id' = id_r <;> simp [he]] at hfe
    exact hfe.trans (foldEnvFrac_delete fracsEnv hg_eq).symm
  have hfl_eq : foldEnvFrac (Ω.set id_r w_r).env loanFracsEnv' =
      FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (foldEnvFrac Ω.env loanFracsEnv) := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some loanFracsEnv (FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r)) hg_eq (w := w_r)
    simp only [loanFracsEnv']; rw [hfe, foldEnvFrac_delete loanFracsEnv hg_eq, FracMap.add_assoc]
  have hft_ℓ : FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac (Ω.set id_r w_r).env fracsEnv).add
      (foldAbsFrac (Ω.set id_r w_r).abs fracsAbsOut))) ℓ = some (ShrFrac.const δ) := by
    rw [FracMap.empty_add, hfold_eq]; dsimp only [LLBCSharp.State.set, FracMap.add, f_pool'']
    rw [hfe_ℓ, hfa_ℓ]; simp [f_pool', FracMap.single, optQpAdd]
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac (Ω.set id_r w_r).env fracsEnv).add
        (foldAbsFrac (Ω.set id_r w_r).abs fracsAbsOut))) ℓ' =
      FracMap.add FracMap.empty (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut))) ℓ' :=
    fun ℓ' hne => by
      rw [FracMap.empty_add, FracMap.empty_add, hfold_eq]
      dsimp only [LLBCSharp.State.set, FracMap.add, f_pool'']
      simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, f_pool']
      cases f_pool ℓ' <;> simp [optQpAdd]
  have hcnt_wr : ∀ ℓ₀, w_r.countLoanShr ℓ₀ = (if ℓ₀ = ℓ then 1 else 0) + v_r.countLoanShr ℓ₀ := by
    intro ℓ₀
    have hadd := val_countLoanShr_update_add_ag hlk hvu ℓ₀
    by_cases h0 : ℓ₀ = ℓ
    · subst h0
      have hv0 : v.countLoanShr ℓ₀ = 0 := by
        cases hc : v.containsLoanShr ℓ₀ with
        | false =>
          exact Nat.eq_zero_of_not_pos fun hpos => by
            have hc' := LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos
            rw [hc] at hc'; cases hc'
        | true =>
          exact absurd (Or.inl ⟨id_r, v_r, hg_eq,
            LLBCSharp.Val.containsLoan_of_containsLoanShr (val_lookup_containsLoanShr_nl hlk hc)⟩) hfresh
      have hcnt_ls : (LLBCSharp.Val.loanShr ℓ₀ v).countLoanShr ℓ₀ = 1 + v.countLoanShr ℓ₀ := by
        simp [LLBCSharp.Val.countLoanShr]
      rw [hcnt_ls, hv0] at hadd
      simp only [↓reduceIte]; omega
    · have hcnt_ls : (LLBCSharp.Val.loanShr ℓ v).countLoanShr ℓ₀ = v.countLoanShr ℓ₀ := by
        dsimp only [LLBCSharp.Val.countLoanShr]
        rw [beq_false_of_ne h0]
        simp
      rw [hcnt_ls] at hadd
      rw [ite_eq_right h0]; omega
  have hcl_r_imp : ∀ ℓ', ℓ' ≠ ℓ → (Ω.set id_r w_r).containsLoanShr ℓ' → Ω.containsLoanShr ℓ' :=
    fun ℓ' hne hcl' => hcl'.elim
      (fun hex => .inl (by
        rcases (state_freshSharedLoan_containsLoanShr_env_nl hg_eq hcnt_wr).mp hex with rfl | h0
        · exact absurd rfl hne
        · exact h0))
      .inr
  have hmut_bor := val_wrapLoanShr_preserves_mut_and_bor_nl hlk hvu
  have hclm_r_imp : ∀ ℓ', (Ω.set id_r w_r).containsLoanMut ℓ' → Ω.containsLoanMut ℓ' := fun ℓ' hc => by
    rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | hB
    · change (Ω.set id_r w_r).get? id₀ = some z₀ at hg₀
      by_cases hid : id₀ = id_r
      · subst hid; rw [LLBCSharp.State.set_self] at hg₀; cases hg₀
        exact .inl ⟨id₀, v_r, hg_eq, (hmut_bor.1 ℓ') ▸ hcz⟩
      · exact .inl ⟨id₀, z₀, by rwa [LLBCSharp.State.set_ne _ _ hid] at hg₀, hcz⟩
    · exact .inr hB
  refine ⟨hnd, hsb_nd', hsb_some', hproj_some',
    by dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hls],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ' hs
    by_cases he : ℓ' = ℓ
    · subst he; dsimp only [ls_pool']; by_cases hm : ℓ' ∈ ls_pool <;> simp [hm]
    · dsimp only [f_pool'', FracMap.add, FracMap.single] at hs
      simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, f_pool'] at hs
      have hm' : ℓ' ∈ ls_pool := hcov ℓ' (by cases hf : f_pool ℓ' <;> simp [hf, optQpAdd] at hs <;> simp)
      dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hm']
  · intro ℓ' hcl'
    by_cases he : ℓ' = ℓ
    · subst he; simp only [f_pool'', f_pool', FracMap.add, FracMap.single, beq_self_eq_true, ↓reduceIte, optQpAdd]
      exact optFracIsPos_some_toShrFrac (PosFrac.const δ)
    · have hps := hpool_res ℓ' (hcl_r_imp ℓ' he hcl')
      cases hf : f_pool ℓ' <;> (simp [f_pool'', f_pool', he, hf, FracMap.single, optQpAdd] at hps ⊢; exact hps)
  · intro ℓ' hex
    by_cases he : ℓ' = ℓ
    · subst he; rw [hft_ℓ, hfl_eq]; dsimp only [FracMap.add]; rw [hfl_ℓ]; simp [FracMap.single, optQpAdd]
    · rw [hft_ne ℓ' he, hfl_eq]
      have hfl_ne : FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (foldEnvFrac Ω.env loanFracsEnv) ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ' := by
        dsimp only [FracMap.add]; simp only [FracMap.single, beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
        cases foldEnvFrac Ω.env loanFracsEnv ℓ' <;> simp [optQpAdd]
      rw [hfl_ne]
      rcases (state_freshSharedLoan_containsLoanShr_env_nl hg_eq hcnt_wr).mp hex with rfl | h0
      · exact absurd rfl he
      · exact hshr_e ℓ' h0
  · intro ℓ' B hB hc'
    have hne : ℓ' ≠ ℓ := fun he => by subst he; exact hfresh (.inr ⟨B, hB, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
    rw [hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
  · intro ℓ' q hq
    have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
    rw [hft_ne ℓ' hne]; obtain ⟨hbor0, hnoc, hft⟩ := hqt ℓ' q hq
    have hbor : Ω.containsBorrowShrRes ℓ' := hbor0.elim id (by simp [FracMap.empty])
    refine ⟨.inl ?_, fun hc => hnoc (hcl_r_imp ℓ' hne hc), hft⟩
    rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | hB
    · by_cases hid : id₀ = id_r
      · subst hid; rw [hg_eq] at hg₀; cases hg₀
        exact .inl ⟨id₀, w_r, LLBCSharp.State.set_self .., (hmut_bor.2.2 ℓ') ▸ hcz⟩
      · exact .inl ⟨id₀, z₀, by rwa [LLBCSharp.State.set_ne _ _ hid], hcz⟩
    · exact .inr hB
  · intro ℓ' hs
    by_cases he : ℓ' = ℓ
    · subst he; rw [hS_ℓ]; rfl
    · rw [hft_ne ℓ' he] at hs; rw [hS_ne ℓ' he]; exact hS ℓ' hs
  · intro ℓ' v_shr hf
    rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hf with
      ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
    · by_cases hid : id₀ = id_r
      · subst hid; rw [LLBCSharp.State.set_self] at hg₀; cases hg₀
        exact hm_wr.findSharedLoan? hfz
      · rw [LLBCSharp.State.set_ne _ _ hid] at hg₀
        have hf₀ := (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩)
        obtain ⟨u_pl, hv_s, hs0, hns0, hvm0⟩ := hval ℓ' v_shr hf₀
        have hvm1 : ValMatchesLLBCShr L' S' ρ v_shr u_pl hv_s S_sym :=
          (hvm0.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
            fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm
        refine ⟨u_pl, hv_s, (hS'_fresh ℓ' (containsLoan_of_findSharedLoanVal? hf₀ (.inl rfl))).trans hs0, hns0,
          ValMatchesLLBCShr.congr_symCtx (fun σ hc => ?_) hvm1⟩
        have hmem_z₀ : σ ∈ valAllSymBs z₀ :=
          valAllSymBs_of_findSharedLoan? hfz σ (mem_valAllSymBs_iff.mpr hc)
        exact (hsym_eq σ (by
          intro hm
          exact not_mem_valAllSymBs_of_env_ne_nl hsb_nd hg_eq hm hg₀ hid hmem_z₀)).symm
    · have hf₀ := (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B, hB, z₀, hz₀, hfz⟩)
      obtain ⟨u_pl, hv_s, hs0, hns0, hvm0⟩ := hval ℓ' v_shr hf₀
      have hvm1 : ValMatchesLLBCShr L' S' ρ v_shr u_pl hv_s S_sym :=
        (hvm0.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
          fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm
      refine ⟨u_pl, hv_s, (hS'_fresh ℓ' (containsLoan_of_findSharedLoanVal? hf₀ (.inl rfl))).trans hs0, hns0,
        ValMatchesLLBCShr.congr_symCtx (fun σ hc => ?_) hvm1⟩
      have hmem_z₀ : σ ∈ valAllSymBs z₀ :=
        valAllSymBs_of_findSharedLoan? hfz σ (mem_valAllSymBs_iff.mpr hc)
      exact (hsym_eq σ (by
        intro hm
        exact not_mem_valAllSymBs_of_abs_nl hsb_nd hg_eq hm B hB z₀ hz₀ hmem_z₀)).symm
  · intro ℓ' u_pl hv_s hq hs
    have hwrap : ∀ ℓ₁, ℓ₁ ≠ ℓ → ∀ w₁, Ω.findSharedLoanVal? ℓ₁ = some w₁ →
        ∃ w', (Ω.set id_r w_r).findSharedLoanVal? ℓ₁ = some w' ∧
          (w' = w₁ ∨ ∃ vh_sub, w₁.lookup vh_sub = some v ∧ w₁.update vh_sub (.loanShr ℓ v) = some w') := by
      intro ℓ₁ hne₁ w₁ hfw₁
      have hcl : Ω.containsLoanShr ℓ₁ := state_containsLoanShr_of_findSharedLoanVal?_nl hfw₁
      have hcl' : (Ω.set id_r w_r).containsLoanShr ℓ₁ := by
        rcases hcl with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hBc⟩
        · by_cases hid0 : id₀ = id_r
          · subst hid0; rw [hg_eq] at hg₀; cases hg₀
            refine .inl ⟨id₀, w_r, LLBCSharp.State.set_self .., LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr ?_⟩
            have hcnt := hcnt_wr ℓ₁
            have hpos := LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hcz
            omega
          · exact .inl ⟨id₀, z₀, by rwa [LLBCSharp.State.set_ne _ _ hid0], hcz⟩
        · exact .inr ⟨B, hB, hBc⟩
      obtain ⟨w', hfw'⟩ := LLBCSharp.State.exists_findSharedLoanVal?_of_containsLoanShr (hu' ℓ₁) hcl'
      refine ⟨w', hfw', ?_⟩
      rcases state_set_wrapLoanShr_find_ne_nl hall hu hg_eq hlk hvu hne₁ hfw' with h0 | ⟨w₂, vh_sub, hw₂, hwl, hwu⟩
      · rw [hfw₁] at h0; cases h0; exact .inl rfl
      · rw [hfw₁] at hw₂; cases hw₂; exact .inr ⟨vh_sub, hwl, hwu⟩
    have hnone_eq : ∀ ℓ₁, ℓ₁ ≠ ℓ → (Ω.set id_r w_r).findSharedLoanVal? ℓ₁ = none →
        Ω.findSharedLoanVal? ℓ₁ = none := by
      intro ℓ₁ hne₁ hn
      cases hf₀ : Ω.findSharedLoanVal? ℓ₁ with
      | none => rfl
      | some w₁ =>
        obtain ⟨w', hfw', _⟩ := hwrap ℓ₁ hne₁ w₁ hf₀
        rw [hfw'] at hn; cases hn
    by_cases he : ℓ' = ℓ
    · subst he; rw [hS_ℓ] at hs; injection hs with hp; injection hp with _ hhv; subst hhv
      exact ⟨v, hfind_self, evalVal_congr_wrapLoanShr_nl hfresh
        (fun ℓ₁ w₁ hne₁ hfw₁ => state_set_wrapLoanShr_find_ne_nl hall hu hg_eq hlk hvu hne₁ hfw₁)
        hnone_eq hev_v (fun ℓ₁ hc heq => by subst heq; rw [hc] at hnot_br_v; cases hnot_br_v)⟩
    · rw [hS_ne ℓ' he] at hs
      obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
      have hws_not : ∀ ℓ₁, w_s.containsBorrowShrRes ℓ₁ = Bool.true → ℓ₁ ≠ ℓ := by
        intro ℓ₁ hcb heq; subst heq
        exact not_containsBorrowShrRes_of_freshLoan_nl hfresh
          (containsBorrowShrRes_of_findSharedLoanVal? hfw hcb)
      obtain ⟨w', hfw', hcase⟩ := hwrap ℓ' he w_s hfw
      have hew' := evalVal_congr_wrapLoanShr_nl hfresh
        (fun ℓ₁ w₁ hne₁ hfw₁ => state_set_wrapLoanShr_find_ne_nl hall hu hg_eq hlk hvu hne₁ hfw₁)
        hnone_eq hew hws_not
      exact ⟨w', hfw', hcase.elim (fun h0 => h0 ▸ hew') fun ⟨vh_sub, hwl, hwu⟩ =>
        evalVal_update_sub_nl hwl hwu hew'⟩
  · intro ℓ' ℓ_pl' hLe
    obtain ⟨hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl' hLe
    have hne : ℓ' ≠ ℓ := fun he => hfresh (he ▸ hL_ext_dom ℓ' ℓ_pl' hLe)
    exact ⟨fun hc => hnshr (hcl_r_imp ℓ' hne hc), fun hc => hnmut (hclm_r_imp ℓ' hc), (hL_ne ℓ' hne).trans hLeq⟩
  · intro ℓ' us hs
    obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ' us hs
    have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq_some; cases hq_some
    exact ⟨hq_some, (hS_ne ℓ' hne).trans hSℓ⟩

private theorem OwnIdEntry.congr_symCtx_of_symB_nl {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (hsym : ∀ σ, valContainsSymB σ v = Bool.true → S_sym σ = S_sym' σ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracsEnv loanFracsEnv id v ⊢
      OwnIdEntry γt L S S_sym' ρ uMap bMap fracsEnv loanFracsEnv id v := by
  iintro H
  icases (OwnIdEntry_equiv (GF := GF) id v).mp $$ H with ⟨%v_llbc, %hv, %hp, Hopt, Hvf⟩
  iapply (OwnIdEntry_equiv (GF := GF) id v).mpr
  iexists v_llbc, hv; isplitl []; · ipureintro; exact hp
  isplitl [Hopt]; · iexact Hopt
  · iapply (OwnValLoanFrac.congr_symCtx_of_symB hsym).mp $$ Hvf

theorem OwnIntermNested.reassemble_mint_env
    {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    {id_r : LLBCSharp.Ident} {v_r w_r v : LLBCSharp.Val} {vh_r : LLBCSharp.ValHole}
    {ℓ : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {a : PL.Addr} {δ : Qp}
    {u_sub₀ u_sub w_llbc' : LLBC.Val} {hu_v hv_r : DataVal} {inShr : Bool}
    (hall : Ω.AllUniqueAbs)
    (hpure : OwnIntermPureEmptyNested L S S_sym fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ.vars)
    (hchildTys : ∀ B ∈ Ω.abs, ctx.childTys B.absId = B.childOutTys)
    (hremAbs : ∀ A ∈ Ω.abs,
      (∀ vs, ctx.remAbs A.absId vs ⊢ ctx.remAbs A.absId vs ∗ ctx.remAbs A.absId vs) ∨
      ((Ω.removeAbs A.absId).abs.countP fun C => C.waitsOn.contains A.absId) ≤ 1)
    (hg_eq : Ω.get? id_r = some v_r) (hlk : v_r.lookup vh_r = some v)
    (hvu : v_r.update vh_r (.loanShr ℓ v) = some w_r)
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id_r w_r).UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hL_ℓ : L' ℓ = ℓ_pl) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hsym_pres : ∀ σ sr, S_sym σ = some sr →
      ∃ sr', S_sym' σ = some sr' ∧ (∀ τ, ShrSpineOK τ sr.lv = Bool.true → ShrSpineOK τ sr'.lv = Bool.true))
    (hsym_eq : ∀ σ, σ ∉ valAllSymBs v_r → S_sym' σ = S_sym σ)
    (hfr_r : fracsEnv id_r ℓ = none) (hfl_r : loanFracsEnv id_r ℓ = none)
    (hfind_self : (Ω.set id_r w_r).findSharedLoanVal? ℓ = some v)
    (hm_v : if inShr then ValMatchesLLBCShr L S ρ.vars v u_sub₀ hu_v S_sym else ValMatchesLLBCOwn L S ρ.vars v u_sub₀ hu_v S_sym)
    (hvar_ok : ∀ x, id_r = .var x → (idRtLoc? uMap bMap id_r).isSome = Bool.true)
    (hno_r : idRtLoc? uMap bMap id_r = none → valHasNoBorrowMutAndLoans w_r = Bool.true)
    (hρ_r : w_r.isBot = Bool.false → ρ.vars.lookup? (identKey id_r) = some hv_r) :
    let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    let f_pool'' : FracMap := (FracMap.single ℓ (ShrFrac.const δ)).add f_pool'
    let ls_pool' : List LLBCSharp.Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
    let loanFracsEnv' : LLBCSharp.Ident → FracMap := fun id' =>
      if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'
    (∀ extraOuts extraIn,
      OwnAbsListNested γt E L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs extraOuts extraIn ⊢
      OwnAbsListNested γt E L S S_sym' ρ ctx fracsAbsReq fracsAbsOut Ω.abs extraOuts extraIn) →
    (symRawShrBagOf γt S_sym (stateValSymBs Ω) -∗
      symRawShrBagOf γt S_sym' (stateValSymBs Ω)) -∗
    (ℓ_pl ↦addr a) -∗
    (ℓ_pl ↦shr[γt]{δ} u_sub) -∗
    optPointsToLoc γt (idRtLoc? uMap bMap id_r) w_llbc' -∗
    OwnValLoanFrac (GF := GF) γt L' S' ρ.vars (fracsEnv id_r)
      (FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r)) w_r w_llbc' hv_r S_sym' -∗
    ([∗map] id ↦ w ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r,
      OwnIdEntry γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id w) -∗
    (∃ (edges : List (HandoffEdge GF)),
      ⌜HandoffEdgesWF Ω edges⌝ ∗
      OwnAbsListNested γt E L S S_sym ρ ctx fracsAbsReq fracsAbsOut Ω.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)) -∗
    shrTokBag γt L S f_pool ls_pool -∗
    symRawShrBagOf γt S_sym (stateValSymBs Ω) -∗
    OwnIntermNested γt E L' S' S_sym' uMap bMap ctx fracsEnv loanFracsEnv' fracsAbsReq fracsAbsOut
      f_pool'' FracMap.empty qTargets ls_pool' [] L_ext S_ext (Ω.set id_r w_r) ρ := by
  intro f_pool' f_pool'' ls_pool' loanFracsEnv' habs_tr
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan_nl hfresh
  have hdel_sub : ∀ id w, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r) id = some w → Ω.get? id = some w := fun id w hd => by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hd; split at hd; · cases hd
    · exact hd
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hsb_nd := hpure.2.1
  have hsb_wr : valAllSymBs w_r = valAllSymBs v_r := valAllSymBs_update_eq_of_eq hlk hvu rfl
  have hperm_sb : (stateValSymBs Ω).Perm (stateValSymBs (Ω.set id_r w_r)) := by
    simpa only [List.append_nil] using stateValSymBs_set_perm (id := id_r) (add := []) (sub := []) hg_eq (by simp [hsb_wr])
  iintro Hsb_tr #Haddr Hshr Hopt Hvf_r' Hdel ⟨%edges, %hedge, Habs⟩ Hpool Hsb
  icases ownValLoanFrac_valMatchesLLBC_peek_nl $$ Hvf_r' with ⟨Hvf_r', %hm_wr⟩
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inl ⟨id, w, hdel_sub id w hd, h⟩))) $$ Hdel with ⟨Hdel, %hfe_del⟩
  icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsLoanShr ℓ; · rfl
    · exact False.elim (hfresh (.inl ⟨id, w, hdel_sub id w hd, LLBCSharp.Val.containsLoan_of_containsLoanShr h⟩))) $$ Hdel with ⟨Hdel, %hfl_del⟩
  icases (bigSepL_OwnAbsEntryNested_frac_none (ℓ := ℓ) fun B hB => by
    cases h : B.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inr ⟨B, hB, h⟩))) $$ Habs with ⟨Habs, %hfa_ℓ⟩
  have hfe_ℓ : foldEnvFrac Ω.env fracsEnv ℓ = none := by
    rw [foldEnvFrac_delete fracsEnv hg_eq]; simp [FracMap.add, hfr_r, hfe_del, optQpAdd]
  have hfl_ℓ : foldEnvFrac Ω.env loanFracsEnv ℓ = none := by
    rw [foldEnvFrac_delete loanFracsEnv hg_eq]; simp [FracMap.add, hfl_r, hfl_del, optQpAdd]
  ihave Hshr_frac := (shrLoanTokFrac_const_equiv γt ℓ_pl δ u_sub).mpr $$ Hshr
  ihave Hpool' := (shrTokBag_deposit_fresh_single_flex_nl (γt := γt) (q := ShrFrac.const δ) (a := a) ℓ
    hpure.2.2.2.2.1 hpure.2.2.2.2.2.1 hL_ℓ hL_ne hS_ℓ hS_ne) $$ Hpool Hshr_frac Haddr
  ihave Hid' : OwnIdEntry (GF := GF) γt L' S' S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id_r w_r $$ [Hopt Hvf_r']
  · iapply (OwnIdEntry_equiv (γt := γt) id_r w_r).mpr
    iexists w_llbc', hv_r
    isplitl []
    · ipureintro
      exact ⟨by cases h : id_r with | var x => dsimp only; rw [← h]; exact hvar_ok x h | unnamed _ => trivial, hno_r, hρ_r⟩
    simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte]
    iframe Hopt Hvf_r'
  have hpure' := ownIntermPureEmptyNested_mint_env (δ := δ) hall hpure hg_eq hlk hvu hfresh hcan hu hu' hq_v hL_ext_dom
    hL_ne hS_ℓ hS_ne hsym_pres hsym_eq hfe_ℓ hfl_ℓ hfa_ℓ hfind_self hm_v hm_wr
  have hedge' : HandoffEdgesWF (Ω.set id_r w_r) edges := by simpa [HandoffEdgesWF] using hedge
  unfold OwnIntermNested
  iexists edges
  isplitl []
  · ipureintro
    rcases hpure' with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
    exact ⟨⟨c1, by simpa only [List.append_nil] using c2,
      fun σ hσ => c3 σ (by simpa only [List.append_nil] using hσ),
      c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hchildTys, hremAbs⟩, hedge'⟩
  isplitl [Hid' Hdel]
  · dsimp only [LLBCSharp.State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid']; · iexact Hid'
    iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hd => ?_) $$ Hdel
    have hne_id : id' ≠ id_r := by
      intro he; subst he; rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hd; simp at hd
    have hg' := hdel_sub id' w' hd
    have hlfe : loanFracsEnv' id' = loanFracsEnv id' := by simp [loanFracsEnv', hne_id]
    refine (OwnIdEntry.congr_loanMap fun ℓ₀ hc => hL'_fresh ℓ₀ (.inl ⟨id', w', hg', hc⟩)).trans ?_
    refine (OwnIdEntry.congr_shrCtx fun ℓ₀ hc => hS'_fresh ℓ₀ (.inl ⟨id', w', hg', hc⟩)).trans ?_
    refine (OwnIdEntry.congr_symCtx_of_symB_nl fun σ hcs => ?_).trans (OwnIdEntry.congr_frac (γt := γt) rfl hlfe)
    exact (hsym_eq σ (fun hm => not_mem_valAllSymBs_of_env_ne_nl hsb_nd hg_eq hm hg' hne_id (mem_valAllSymBs_iff.mpr hcs))).symm
  isplitl [Habs]
  · dsimp only [LLBCSharp.State.set]
    iapply (OwnAbsListNested.congr_shrCtx fun B hB ℓ₀ hc => hS'_fresh ℓ₀ (.inr ⟨B, hB, hc⟩))
    iapply (OwnAbsListNested.congr_loanMap fun B hB ℓ₀ hc => hL'_fresh ℓ₀ (.inr ⟨B, hB, hc⟩))
    iapply (habs_tr (edgesExtraOuts edges) (edgesExtraIns edges)); iexact Habs
  isplitl [Hpool']
  · iexact Hpool'
  · dsimp only [LLBCSharp.State.set] at hperm_sb ⊢
    iapply (symRawShrBagOf_perm hperm_sb).mp
    iapply Hsb_tr; iexact Hsb

theorem OwnIntermNested.mint_loanShr_env
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {id_r : LLBCSharp.Ident}
    {v_r w_r w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {a_r a : PL.Addr} {u_pl : LLBC.Val} {hv_s : DataVal}
    (hall : Ω.AllUniqueAbs)
    (hg_eq : Ω.get? id_r = some v_r)
    (hl_loan : v_r.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : v_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : v_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some w_r)
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id_r w_r).UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hfind_self : (Ω.set id_r w_r).findSharedLoanVal? ℓ = some v)
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBCShr L S ρ.vars w_s u_pl hv_s S_sym) :
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr (GF := GF) a_r u_pl (stripShrValHole vh_sub) a -∗
    OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext Ω ρ -∗
    LLBC.Iris.LUpd γt E iprop(∃ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (loanFracsEnv' : LLBCSharp.Ident → FracMap)
      (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan) (u_sub : LLBC.Val) (hu_v : DataVal),
      ⌜(∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ') ∧
        u_pl.lookup (stripShrValHole vh_sub) = some u_sub ∧
        dataValLookup? hv_s vh_sub = some hu_v ∧
        S' ℓ = some (u_sub, hu_v)⌝ ∗
      (L' ℓ ↦addr a) ∗
      OwnIntermNested γt E L' S' S_sym uMap bMap ctx fracsEnv loanFracsEnv' fracsAbsReq fracsAbsOut
        f_pool' FracMap.empty qTargets ls_pool' [] L_ext S_ext (Ω.set id_r w_r) ρ) := by
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan_nl hfresh
  have hnot_vr : v_r.containsLoan ℓ = Bool.false := by
    cases hc : v_r.containsLoan ℓ with | false => rfl | true => exact False.elim (hfresh (.inl ⟨id_r, v_r, hg_eq, hc⟩))
  have hin_shr : (toLLBCValHole ((vh_loan.step .loanShr).append vh_sub)).insideSharedValue = Bool.true := by
    rw [toLLBCValHole_insideSharedValue]
    have haux : ∀ r : LLBCSharp.ValHole, ((vh_loan.step .loanShr).append r).insideSharedValue = Bool.true := by
      intro r; induction r with
      | here => rfl
      | step r₀ δ ih => simp [LLBCSharp.ValHole.append, LLBCSharp.ValHole.insideSharedValue, ih]
    exact haux vh_sub
  have hvr_has_loan : valHasNoBorrowMutAndLoans v_r = Bool.false := by
    have hcl : v_r.containsLoanShr ℓ_s = Bool.true :=
      val_lookup_containsLoanShr_nl hl_loan (by simp [LLBCSharp.Val.containsLoanShr])
    cases hno : valHasNoBorrowMutAndLoans v_r with
    | false => rfl
    | true =>
      have hnls := valHasNoLoanShr_of_valHasNoBorrowMutAndLoans hno
      have hfalse : ∀ z : LLBCSharp.Val, valHasNoLoanShr z = Bool.true → z.containsLoanShr ℓ_s = Bool.false := by
        intro z; induction z <;> simp_all [valHasNoLoanShr, LLBCSharp.Val.containsLoanShr]
      rw [hfalse v_r hnls] at hcl; cases hcl
  unfold LLBC.Iris.LUpd
  iintro #Haddr_s #Hsha Hst Hth
  unfold OwnIntermNested
  icases Hst with ⟨%edges, ⟨%hpure, %hedge⟩, Henv, Habs, Hpool, Hsb⟩
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inl ⟨id, w, hd, h⟩))) $$ Henv with ⟨Henv, %hfe_ℓ⟩
  icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsLoanShr ℓ; · rfl
    · exact False.elim (hfresh (.inl ⟨id, w, hd, LLBCSharp.Val.containsLoan_of_containsLoanShr h⟩))) $$ Henv with ⟨Henv, %hfl_ℓ⟩
  have hfr_r : fracsEnv id_r ℓ = none := by
    rw [foldEnvFrac_delete fracsEnv hg_eq] at hfe_ℓ
    dsimp only [FracMap.add] at hfe_ℓ
    cases h1 : fracsEnv id_r ℓ <;>
      cases h2 : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r) fracsEnv ℓ <;>
      simp [h1, h2, optQpAdd] at hfe_ℓ ⊢
  have hfl_r : loanFracsEnv id_r ℓ = none := by
    rw [foldEnvFrac_delete loanFracsEnv hg_eq] at hfl_ℓ
    dsimp only [FracMap.add] at hfl_ℓ
    cases h1 : loanFracsEnv id_r ℓ <;>
      cases h2 : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r) loanFracsEnv ℓ <;>
      simp [h1, h2, optQpAdd] at hfl_ℓ ⊢
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hdel⟩
  icases (OwnIdEntry_equiv (γt := γt) id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hopt, Hvf_r⟩
  imod (OwnValLoanFrac.carve_subloan_at_loanShr_sub hl_loan hl_sub hvu hS_s hnot_vr) $$
    Haddr_s Hsha Hvf_r with
    ⟨%ℓ_pl, %δ, %u_llbc, %w_llbc', %hu_v,
      ⟨%hvl_u, %hupl_lk, %hvl_upd, _, _, %hu_llbc, _⟩, #Haddr_pl, Hshr_pl, Hvf_r'⟩
  obtain ⟨u_sub, hu_s, hul_s, hhl_s, hm_v⟩ := ValMatchesLLBCShr.lookup hl_sub hmw
  rw [hupl_lk] at hul_s; cases hul_s
  have hloc_some : ∃ loc, idRtLoc? uMap bMap id_r = some loc := by
    cases hloc : idRtLoc? uMap bMap id_r with
    | none => have := hno_r hloc; rw [hvr_has_loan] at this; cases this
    | some loc => exact ⟨loc, rfl⟩
  obtain ⟨loc, hloc⟩ := hloc_some
  ihave Hloc_pt : (loc ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) $$ [Hopt]
  · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hopt
  imod (LLBC.Iris.ghost_update_inside_sharedValue_bupd hvl_u hvl_upd
    (by simpa [LLBC.Val.isLLBC] using hu_llbc) (by simp [LLBC.Val.sizeof]) hin_shr) $$ Hth Hloc_pt with ⟨Hth, Hopt'⟩
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ (some (u_llbc.stripShrLoans, hu_v))
  have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
  have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
  have hS_ℓ : S' ℓ = some (u_llbc.stripShrLoans, hu_v) := ShrCtx.put_self ..
  have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  icases ownValLoanFrac_valMatchesLLBC_peek_nl $$ Hvf_r' with ⟨Hvf_r', %hm_wr⟩
  have hhu_eq : hu_s = hu_v := by
    have hs_step : v_r.lookup (vh_loan.step .loanShr) = some w_s := by simp [LLBCSharp.Val.lookup, hl_loan]
    obtain ⟨w_s', hws_upd, hvr_step_upd⟩ := val_update_append_inv hs_step hvu
    simp only [LLBCSharp.Val.update, hl_loan] at hvr_step_upd
    have hvr'_loan : w_r.lookup vh_loan = some (.loanShr ℓ_s w_s') := LLBCSharp.Val.lookup_of_update hvr_step_upd
    have hm_ws'_shr : ∃ u_ws' hv_ws', S' ℓ_s = some (u_ws', hv_ws') ∧ ValMatchesLLBCShr L' S' ρ.vars w_s' u_ws' hv_ws' S_sym := by
      cases hin_loan : vh_loan.insideSharedValue with
      | false =>
        obtain ⟨_, _, _, _, hm_ws'⟩ := ValMatchesLLBCOwn.lookup hvr'_loan hm_wr hin_loan
        exact ⟨_, _, hm_ws'.1, hm_ws'.2⟩
      | true =>
        obtain ⟨_, _, _, _, hm_ws'⟩ := ValMatchesLLBCOwn.lookup_shr hvr'_loan hm_wr hin_loan
        exact ⟨_, _, hm_ws'.1, hm_ws'.2⟩
    obtain ⟨_, _, hs_s', hm_ws'_r⟩ := hm_ws'_shr
    have hne_s : ℓ_s ≠ ℓ := fun he => by subst he; exact False.elim (hfresh (.inl ⟨id_r, v_r, hg_eq,
      val_lookup_containsLoan hl_loan (by simp [LLBCSharp.Val.containsLoan])⟩))
    rw [hS_ne ℓ_s hne_s, hS_s] at hs_s'; cases hs_s'
    have hws'_lk : w_s'.lookup vh_sub = some (.loanShr ℓ v) := LLBCSharp.Val.lookup_of_update hws_upd
    obtain ⟨_, _, _, hhl_ws', hm_lv2⟩ := ValMatchesLLBCShr.lookup hws'_lk hm_ws'_r
    rw [hhl_s] at hhl_ws'; cases hhl_ws'
    have hs_lv2 := hm_lv2.1
    change S' ℓ = _ at hs_lv2
    rw [hS_ℓ] at hs_lv2; injection hs_lv2 with hp; exact (Prod.mk.inj hp).2.symm
  subst hhu_eq
  have hno_r' : idRtLoc? uMap bMap id_r = none → valHasNoBorrowMutAndLoans w_r = Bool.true := by
    rw [hloc]; intro h; cases h
  have hρ_r' : w_r.isBot = Bool.false → ρ.vars.lookup? (identKey id_r) = some hv_r := by
    intro _; refine hρ_r ?_
    cases hv : v_r with
    | bot τ =>
      subst hv
      have hbot : ∀ vh : LLBCSharp.ValHole,
          (LLBCSharp.Val.bot τ).lookup vh = some (.bot τ) ∨ (LLBCSharp.Val.bot τ).lookup vh = none := by
        intro vh; induction vh with
        | here => exact .inl rfl
        | step vh₀ δ ih => refine .inr ?_; rcases ih with h | h <;> cases δ <;> simp [LLBCSharp.Val.lookup, h]
      rcases hbot vh_loan with h | h <;> rw [h] at hl_loan <;> cases hl_loan
    | _ => rfl
  ihave Hopt_full : optPointsToLoc γt (idRtLoc? uMap bMap id_r) w_llbc' $$ [Hopt']
  · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hopt'
  rcases hpure with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hchildTys, hremAbs⟩
  have hpure_e : OwnIntermPureEmptyNested L S S_sym fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ.vars :=
    ⟨c1, by simpa only [List.append_nil] using c2,
      fun σ hσ => c3 σ (by simpa only [List.append_nil] using hσ),
      c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
  ihave Hst' := (OwnIntermNested.reassemble_mint_env (γt := γt) (S_sym := S_sym) (S_sym' := S_sym) (inShr := Bool.true)
    hall hpure_e hchildTys hremAbs hg_eq hlk hvu hfresh hcan hu hu' hq_v hL_ext_dom
    hL_ℓ hL_ne hS_ℓ hS_ne (fun _ _ h => ⟨_, h, fun _ hsp => hsp⟩) (fun _ _ => rfl) hfr_r hfl_r hfind_self hm_v
    (fun x hx => by subst hx; exact hvar_ok) hno_r' hρ_r' (fun _ _ => .rfl)) $$
    [] Haddr_pl Hshr_pl Hopt_full Hvf_r' Hdel [Habs] Hpool Hsb
  · iintro H; iexact H
  · iexists edges; isplitl []; · ipureintro; exact hedge
    · iexact Habs
  imodintro
  isplitl [Hth]; · iexact Hth
  iexists L', S',
    (fun id' => if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'),
    ((FracMap.single ℓ (ShrFrac.const δ)).add (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ')),
    (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool),
    u_llbc.stripShrLoans, hu_s
  isplitl []; · ipureintro; exact ⟨hL'_fresh, hupl_lk, hhl_s, hS_ℓ⟩
  isplitl []; · rw [hL_ℓ]; iexact Haddr_pl
  · unfold OwnIntermNested; iexact Hst'

private theorem valHole_loanShr_prefix_cmp_nl {vh₁ vh₂ : LLBCSharp.ValHole} :
    ∀ {r₁ r₂ : LLBCSharp.ValHole},
      (vh₁.step .loanShr).append r₁ = (vh₂.step .loanShr).append r₂ →
      (vh₁ = vh₂ ∧ r₁ = r₂) ∨
        (∃ mid, vh₁ = (vh₂.step .loanShr).append mid ∧ r₂ = (mid.step .loanShr).append r₁) ∨
        (∃ mid, vh₂ = (vh₁.step .loanShr).append mid ∧ r₁ = (mid.step .loanShr).append r₂)
  | .here, .here, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    exact .inl ⟨h.1, rfl⟩
  | .here, .step r₂ δ₂, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .inr (.inl ⟨r₂, rfl, rfl⟩)
  | .step r₁ δ₁, .here, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨h₁, rfl⟩; exact .inr (.inr ⟨r₁, h₁.symm, rfl⟩)
  | .step r₁ δ₁, .step r₂ δ₂, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨h₁₂, rfl⟩
    rcases valHole_loanShr_prefix_cmp_nl h₁₂ with ⟨rfl, rfl⟩ | ⟨mid, h₁, rfl⟩ | ⟨mid, h₂, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨mid, h₁, rfl⟩)
    · exact .inr (.inr ⟨mid, h₂, rfl⟩)

private theorem val_update_preserves_mut_and_bor_tys_nl :
    ∀ {vh : LLBCSharp.ValHole} {z z' u w : LLBCSharp.Val},
      z.lookup vh = some u → z.update vh w = some z' →
      (w.ty = u.ty ∧ activeLoanMutTys w = activeLoanMutTys u ∧
        activeBorrowMutTys w = activeBorrowMutTys u ∧
        ∀ ℓ', w.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ') →
      z'.ty = z.ty ∧ activeLoanMutTys z' = activeLoanMutTys z ∧
        activeBorrowMutTys z' = activeBorrowMutTys z ∧
        ∀ ℓ', z'.containsBorrowShrRes ℓ' = z.containsBorrowShrRes ℓ'
  | .here, _, _, _, _, hlk, hup, hw => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hup
    subst hlk; subst hup; exact hw
  | .step vh₀ δ, z, _, _, _, hlk, hup, ⟨hw_ty, hw_lm, hw_bm, hw_bs⟩ => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> simp only [LLBCSharp.Val.update] at hup
    all_goals
      rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup
      · cases hlk
      · cases q <;> cases hlk
        exact val_update_preserves_mut_and_bor_tys_nl hq hup
          ⟨by simp [LLBCSharp.Val.ty, hw_ty],
           by simp [activeLoanMutTys, hw_lm],
           by simp [activeBorrowMutTys, hw_bm, hw_ty],
           fun ℓ' => by simp [LLBCSharp.Val.containsBorrowShrRes, hw_bs ℓ']⟩

private theorem val_wrapLoanShr_preserves_mut_and_bor_tys_nl {ℓ : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {z z' v : LLBCSharp.Val}
    (hlk : z.lookup vh = some v) (hup : z.update vh (.loanShr ℓ v) = some z') :
    z'.ty = z.ty ∧ activeLoanMutTys z' = activeLoanMutTys z ∧
      activeBorrowMutTys z' = activeBorrowMutTys z ∧
      ∀ ℓ', z'.containsBorrowShrRes ℓ' = z.containsBorrowShrRes ℓ' :=
  val_update_preserves_mut_and_bor_tys_nl hlk hup ⟨rfl, rfl, rfl, fun _ => rfl⟩

private def WrapLoanShrFindRel_nl (ℓ ℓ' : LLBCSharp.Loan) (v z z' : LLBCSharp.Val)
    (vh : LLBCSharp.ValHole) : Prop :=
  z'.findSharedLoan? ℓ' = z.findSharedLoan? ℓ' ∨
    ∃ w w' vh_anc vh_w,
      vh = (vh_anc.step .loanShr).append vh_w ∧
      z.lookup vh_anc = some (.loanShr ℓ' w) ∧
      z.findSharedLoan? ℓ' = some w ∧
      z'.findSharedLoan? ℓ' = some w' ∧
      w.lookup vh_w = some v ∧
      w.update vh_w (.loanShr ℓ v) = some w'

private theorem val_findSharedLoan?_wrap_step_nl {ℓ ℓ' : LLBCSharp.Loan} {v : LLBCSharp.Val} :
    ∀ {vh : LLBCSharp.ValHole} {z z' p p' : LLBCSharp.Val} {vh_p : LLBCSharp.ValHole},
      z.lookup vh = some p → z.update vh p' = some z' →
      p.lookup vh_p = some v → p.update vh_p (.loanShr ℓ v) = some p' →
      WrapLoanShrFindRel_nl ℓ ℓ' v p p' vh_p →
      WrapLoanShrFindRel_nl ℓ ℓ' v z z' (vh.append vh_p)
  | .here, _, _, _, _, _, hlk, hup, _, _, hrel => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hup
    subst hlk; subst hup
    have hhere : ∀ c : LLBCSharp.ValHole, LLBCSharp.ValHole.here.append c = c := by
      intro c; induction c <;> simp [LLBCSharp.ValHole.append, *]
    rwa [hhere]
  | .step vh₀ δ, z, _, p, p', vh_p, hlk, hup, hplk, hpup, hrel => by
    have hassoc : (vh₀.step δ).append vh_p = vh₀.append ((LLBCSharp.ValHole.here.step δ).append vh_p) :=
      valHole_append_assoc_nl vh₀ (.step .here δ) vh_p
    rw [hassoc]
    have hstep_lk : ∀ {q₀ : LLBCSharp.Val}, q₀.lookup (.step .here δ) = some p →
        q₀.lookup ((LLBCSharp.ValHole.here.step δ).append vh_p) = some v :=
      fun hs => by rw [val_lookup_append hs, hplk]
    have hstep_up : ∀ {q₀ q₀' : LLBCSharp.Val}, q₀.lookup (.step .here δ) = some p →
        q₀.update (.step .here δ) p' = some q₀' →
        q₀.update ((LLBCSharp.ValHole.here.step δ).append vh_p) (.loanShr ℓ v) = some q₀' :=
      fun hs hu => by rw [val_update_append hs hpup]; exact hu
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> simp only [LLBCSharp.Val.update] at hup
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step_nl hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, heq])
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .fst).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_nl]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla],
          by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hfp],
          by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hfp'], hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      rename_i v₀
      refine val_findSharedLoan?_wrap_step_nl hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      cases hf₀ : v₀.findSharedLoan? ℓ' with
      | some w₀ => exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀])
      | none =>
        rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
        · exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, heq])
        · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .snd).append vh_a, vh_w,
            by rw [hvh, ← valHole_append_assoc_nl]; rfl,
            by rw [val_lookup_append (u := p) rfl, hla],
            by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, hfp],
            by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, hfp'], hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step_nl hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simpa [LLBCSharp.Val.findSharedLoan?] using heq)
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .left).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_nl]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla], hfp, hfp', hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step_nl hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simpa [LLBCSharp.Val.findSharedLoan?] using heq)
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .right).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_nl]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla], hfp, hfp', hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step_nl hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simpa [LLBCSharp.Val.findSharedLoan?] using heq)
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .borrowMut).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_nl]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla], hfp, hfp', hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      rename_i ℓ₀
      refine val_findSharedLoan?_wrap_step_nl hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      by_cases he : ℓ₀ = ℓ'
      · subst he
        exact .inr ⟨p, p', .here, vh_p, rfl, rfl,
          by simp [LLBCSharp.Val.findSharedLoan?], by simp [LLBCSharp.Val.findSharedLoan?], hplk, hpup⟩
      · rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
        · exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne he, heq])
        · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .loanShr).append vh_a, vh_w,
            by rw [hvh, ← valHole_append_assoc_nl]; rfl,
            by rw [val_lookup_append (u := p) rfl, hla],
            by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne he, hfp],
            by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne he, hfp'], hwl, hwu⟩

private theorem val_findSharedLoan?_wrapLoanShr_anc_nl {ℓ ℓ' : LLBCSharp.Loan} {z z' v : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} (hne : ℓ' ≠ ℓ)
    (hlk : z.lookup vh = some v) (hup : z.update vh (.loanShr ℓ v) = some z') :
    WrapLoanShrFindRel_nl ℓ ℓ' v z z' vh := by
  simpa [LLBCSharp.ValHole.append] using
    val_findSharedLoan?_wrap_step_nl (vh_p := .here) hlk hup rfl rfl
      (.inl (by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne hne.symm]))

private theorem state_updateAbs_wrapLoanShr_find_anc_ne_nl {Ω : LLBCSharp.State}
    {A : RegionAbs} {idx : Nat} {z_r z_r' v : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    {ℓ ℓ' : LLBCSharp.Loan}
    (hall : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hlk : z_r.lookup vh = some v) (hvu : z_r.update vh (.loanShr ℓ v) = some z_r')
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hne : ℓ' ≠ ℓ) :
    (∀ w₁, Ω.findSharedLoanVal? ℓ' = some w₁ →
      ∃ w', (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ' = some w' ∧
        (w' = w₁ ∨ ∃ vh_sub, w₁.lookup vh_sub = some v ∧ w₁.update vh_sub (.loanShr ℓ v) = some w')) ∧
    (∀ w', (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ' = some w' →
      Ω.findSharedLoanVal? ℓ' = some w' ∨
      ∃ w vh_anc vh_w, vh = (vh_anc.step .loanShr).append vh_w ∧
        z_r.lookup vh_anc = some (.loanShr ℓ' w) ∧
        Ω.findSharedLoanVal? ℓ' = some w ∧ w.lookup vh_w = some v ∧ w.update vh_w (.loanShr ℓ v) = some w') := by
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hwrap := val_findSharedLoan?_wrapLoanShr_anc_nl hne hlk hvu
  have h_bwd : ∀ w', (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ' = some w' →
      Ω.findSharedLoanVal? ℓ' = some w' ∨
      ∃ w vh_anc vh_w, vh = (vh_anc.step .loanShr).append vh_w ∧
        z_r.lookup vh_anc = some (.loanShr ℓ' w) ∧
        Ω.findSharedLoanVal? ℓ' = some w ∧ w.lookup vh_w = some v ∧ w.update vh_w (.loanShr ℓ v) = some w' := by
    intro w' hf'
    rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hf' with
      ⟨id₀, z₀, hg₀, hfz₀⟩ | ⟨B', hB', z₀, hz₀, hfz₀⟩
    · exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz₀⟩))
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB he; subst hBA
        simp only [he, ↓reduceIte] at hz₀
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
        by_cases hie : i = idx
        · subst hie
          have hi₀ : i < B.vals.length := by simpa using hi
          have heq_set : (B.vals.set i z_r')[i] = z_r' := List.getElem_set_self hi
          rw [heq_set] at hfz₀
          rcases hwrap with heq_f | ⟨w, w₁, vh_anc, vh_w, hvh, hl_anc, hfw₀, hfw', hwl, hwu⟩
          · rw [heq_f] at hfz₀
            exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
              (.inr ⟨B, hB, z_r, List.mem_of_getElem? hidx, hfz₀⟩))
          · rw [hfw'] at hfz₀; cases hfz₀
            exact .inr ⟨w, vh_anc, vh_w, hvh, hl_anc,
              (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
                (.inr ⟨B, hB, z_r, List.mem_of_getElem? hidx, hfw₀⟩), hwl, hwu⟩
        · have hi₀ : i < B.vals.length := by simpa using hi
          have heq_ne : (B.vals.set idx z_r')[i] = B.vals[i] := List.getElem_set_ne (Ne.symm hie) hi
          rw [heq_ne] at hfz₀
          exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
            (.inr ⟨B, hB, B.vals[i], List.getElem_mem hi₀, hfz₀⟩))
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz₀
        exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B, hB, z₀, hz₀, hfz₀⟩))
  refine ⟨?_, h_bwd⟩
  intro w₁ hfw₁
  have hcl : Ω.containsLoanShr ℓ' := state_containsLoanShr_of_findSharedLoanVal?_nl hfw₁
  have hcl' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).containsLoanShr ℓ' := by
    rcases hcl with ⟨id₀, z₀, hg₀, hc₀⟩ | ⟨B, hB, hcB⟩
    · exact .inl ⟨id₀, z₀, hg₀, hc₀⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB he; subst hBA
        obtain ⟨z₀, hz₀, hc₀⟩ := List.any_eq_true.mp hcB
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
        refine .inr ⟨{ B with vals := B.vals.set idx z_r' }, List.mem_map.mpr ⟨B, hB, by simp⟩,
          List.any_eq_true.mpr ?_⟩
        by_cases hie : i = idx
        · subst hie; have hgz : B.vals[i]? = some z_r := hidx; rw [List.getElem?_eq_getElem hi] at hgz; cases hgz
          have hcnt := val_countLoanShr_eq_of_update_eq_nl (ℓ' := ℓ') hlk hvu (by simp [LLBCSharp.Val.countLoanShr, hne])
          exact ⟨z_r', list_mem_set_self_nl hidx,
            LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr
              (hcnt.symm ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hc₀)⟩
        · exact ⟨B.vals[i], list_mem_set_ne_nl (List.getElem?_eq_getElem hi) hie, hc₀⟩
      · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hcB⟩
  obtain ⟨w', hfw'⟩ := LLBCSharp.State.exists_findSharedLoanVal?_of_containsLoanShr (hu' ℓ') hcl'
  refine ⟨w', hfw', ?_⟩
  rcases h_bwd w' hfw' with h0 | ⟨w₂, _, vh_w, _, _, hfw₂, hwl, hwu⟩
  · rw [hfw₁] at h0; cases h0; exact .inl rfl
  · rw [hfw₁] at hfw₂; cases hfw₂; exact .inr ⟨vh_w, hwl, hwu⟩

private theorem hval_mint_abs_nl {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {Ω : LLBCSharp.State} {ρ : DataEnv} {A : RegionAbs} {idx : Nat}
    {z_r z_r' w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {u_pl u_sub : LLBC.Val} {hv_s hu_v : DataVal}
    (hall : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hfresh : Ω.FreshLoan ℓ)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ')
    (hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ')
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBCShr L S ρ w_s u_pl hv_s S_sym)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hhl_sub : dataValLookup? hv_s vh_sub = some hu_v)
    (hm_v : ValMatchesLLBCShr L S ρ v u_sub hu_v S_sym)
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hfind_self : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ = some v)
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u₀ hv₀, S ℓ' = some (u₀, hv₀) ∧ u₀.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L S ρ v_shr u₀ hv₀ S_sym) :
    ∀ ℓ' v_shr, (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ' = some v_shr →
      ∃ u₀ hv₀, S' ℓ' = some (u₀, hv₀) ∧ u₀.hasNoLoanShr = Bool.true ∧ ValMatchesLLBCShr L' S' ρ v_shr u₀ hv₀ S_sym := by
  have hm_v' : ValMatchesLLBCShr L' S' ρ v u_sub hu_v S_sym :=
    (hm_v.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (.inr ⟨A, List.mem_of_find?_eq_some hA,
        (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr ⟨z_r, List.mem_of_getElem? hidx,
          val_lookup_containsLoan hlk hc⟩))⟩)).symm).congr_shrCtx
      fun ℓ₀ hc => (hS'_fresh ℓ₀ (.inr ⟨A, List.mem_of_find?_eq_some hA,
        (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr ⟨z_r, List.mem_of_getElem? hidx,
          val_lookup_containsLoan hlk hc⟩))⟩)).symm
  intro ℓ' v_shr hf'
  by_cases he : ℓ' = ℓ
  · subst he; rw [hfind_self] at hf'; cases hf'
    exact ⟨u_sub, hu_v, hS_ℓ, hm_v.hasNoLoanShr, hm_v'⟩
  · rcases (state_updateAbs_wrapLoanShr_find_anc_ne_nl hall hA hidx hlk hvu hu hu' he).2 v_shr hf' with
      hf₀ | ⟨w, vh_anc, vh_w, hvh_eq, hl_anc, hf₀, hwl, hwu⟩
    · obtain ⟨u₀, hv₀, hs₀, hns₀, hvm₀⟩ := hval ℓ' v_shr hf₀
      exact ⟨u₀, hv₀, (hS_ne ℓ' he).trans hs₀, hns₀,
        (hvm₀.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
          fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm⟩
    · obtain ⟨u_w, hv_w, hs_w, hns_w, hm_w⟩ := hval ℓ' w hf₀
      have hm_w' : ValMatchesLLBCShr L' S' ρ w u_w hv_w S_sym :=
        (hm_w.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
          fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm
      have ⟨huw_lk, hhw_lk⟩ : u_w.lookup (stripShrValHole vh_w) = some u_sub ∧
          dataValLookup? hv_w vh_w = some hu_v := by
        rcases valHole_loanShr_prefix_cmp_nl hvh_eq with
          ⟨rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
        · rw [hl_loan] at hl_anc; cases hl_anc; rw [hS_s] at hs_w; cases hs_w
          exact ⟨hul_sub, hhl_sub⟩
        · have hs_anc : z_r.lookup (vh_anc.step .loanShr) = some w := by simp [LLBCSharp.Val.lookup, hl_anc]
          have hl_mid : w.lookup mid = some (.loanShr ℓ_s w_s) := by rw [← val_lookup_append hs_anc]; exact hl_loan
          obtain ⟨u_m, hv_m, huw_m, hhw_m, hm_m⟩ := ValMatchesLLBCShr.lookup hl_mid hm_w
          have hs_m := hm_m.1; rw [hS_s] at hs_m; cases hs_m
          have huw_step : u_w.lookup (stripShrValHole (mid.step .loanShr)) = some u_pl := by simpa using huw_m
          have hhw_step : dataValLookup? hv_w (mid.step .loanShr) = some hv_s := by simp [dataValLookup?, hhw_m]
          rw [stripShrValHole_append, llbc_lookup_append huw_step, hul_sub]
          rw [dataValLookup?_append hhw_step, hhl_sub]
          exact ⟨rfl, rfl⟩
        · have hs_ln : z_r.lookup (vh_loan.step .loanShr) = some w_s := by simp [LLBCSharp.Val.lookup, hl_loan]
          have hl_mid : w_s.lookup mid = some (.loanShr ℓ' w) := by rw [← val_lookup_append hs_ln]; exact hl_anc
          obtain ⟨u_m, hv_m, hus_m, hhs_m, hm_m⟩ := ValMatchesLLBCShr.lookup hl_mid hmw
          have hs_m := hm_m.1; rw [hs_w] at hs_m; cases hs_m
          have hus_step : u_pl.lookup (stripShrValHole (mid.step .loanShr)) = some u_w := by simpa using hus_m
          have hhs_step : dataValLookup? hv_s (mid.step .loanShr) = some hv_w := by simp [dataValLookup?, hhs_m]
          have hsub_u := hul_sub; rw [stripShrValHole_append, llbc_lookup_append hus_step] at hsub_u
          have hsub_h := hhl_sub; rw [dataValLookup?_append hhs_step] at hsub_h
          exact ⟨hsub_u, hsub_h⟩
      exact ⟨u_w, hv_w, (hS_ne ℓ' he).trans hs_w, hns_w,
        valMatchesLLBCShr_update_same_nl hwl hwu hS_ℓ hm_v' huw_lk hhw_lk hm_w'⟩

private theorem list_elem_le_sum_nl : ∀ {xs : List Nat} {a : Nat}, a ∈ xs → a ≤ xs.sum
  | [], _, h => by cases h
  | x :: xs, a, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have := list_elem_le_sum_nl h'; simp; omega

private theorem abs_containsLoanShr_excl_of_unique_state_nl {Ω : LLBCSharp.State} {A : RegionAbs}
    {ℓ_s : LLBCSharp.Loan} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hu : Ω.UniqueLoanShr) (hA : A ∈ Ω.abs) (hA_ls : A.containsLoanShr ℓ_s = Bool.true) :
    (∀ id w, Ω id = some w → w.containsLoanShr ℓ_s = Bool.false) ∧
    (∀ B ∈ Ω.abs, B.absId ≠ A.absId → B.containsLoanShr ℓ_s = Bool.false) := by
  obtain ⟨zA, hzA, hczA⟩ := List.any_eq_true.mp hA_ls
  have hzA_pos : 1 ≤ zA.countLoanShr ℓ_s := LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hczA
  have hA_pos : 1 ≤ (A.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum :=
    Nat.le_trans hzA_pos (list_elem_le_sum_nl (List.mem_map_of_mem hzA))
  have habs_le : (Ω.abs.map (fun C => (C.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum)).sum ≤ 1 :=
    (hu ℓ_s).2.2.1
  have habs_pos : 1 ≤ (Ω.abs.map (fun C => (C.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum)).sum :=
    Nat.le_trans hA_pos (list_elem_le_sum_nl (List.mem_map_of_mem hA))
  constructor
  · intro id w hid
    cases hc : w.containsLoanShr ℓ_s with
    | false => rfl
    | true =>
      exact False.elim ((hu ℓ_s).2.2.2 ⟨⟨id, w, hid,
        LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hc⟩, habs_pos⟩)
  · intro B hB hne
    cases hc : B.containsLoanShr ℓ_s with
    | false => rfl
    | true =>
      obtain ⟨zB, hzB, hczB⟩ := List.any_eq_true.mp hc
      have hB_pos : 1 ≤ (B.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum :=
        Nat.le_trans (LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hczB)
          (list_elem_le_sum_nl (List.mem_map_of_mem hzB))
      have htwo : ∀ {cs : List RegionAbs}, (cs.map RegionAbs.absId).Nodup → A ∈ cs → B ∈ cs →
          (A.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum +
            (B.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum ≤
            (cs.map (fun C => (C.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum)).sum := by
        intro cs; induction cs with
        | nil => intro _ hm; cases hm
        | cons C rest ih =>
          rw [List.map_cons, List.nodup_cons]
          rintro ⟨hnot, hnd_r⟩ hmA hmB
          rcases List.mem_cons.mp hmA with rfl | hrA
          · rcases List.mem_cons.mp hmB with rfl | hrB
            · exact False.elim (hne rfl)
            · have := list_elem_le_sum_nl (List.mem_map_of_mem (f := fun D : RegionAbs => (D.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum) hrB)
              simp; omega
          · rcases List.mem_cons.mp hmB with rfl | hrB
            · have := list_elem_le_sum_nl (List.mem_map_of_mem (f := fun D : RegionAbs => (D.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum) hrA)
              simp; omega
            · have := ih hnd_r hrA hrB; simp; omega
      have := htwo hnd hA hB; omega

private theorem ownIntermPureEmptyNested_mint_abs
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym : SymCtx}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : DataEnv} {A : RegionAbs} {idx : Nat}
    {z_r z_r' w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {q_p : PosFrac} {q_use_out q_use_new : Option ShrFrac}
    {u_pl u_sub : LLBC.Val} {hv_s hu_v : DataVal}
    (hpure : OwnIntermPureEmptyNested L S S_sym fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ)
    (hall : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hfe_ℓ : foldEnvFrac Ω.env fracsEnv ℓ = none) (hfa_ℓ : foldAbsFrac Ω.abs fracsAbsOut ℓ = none)
    (hqr_ℓ : fracsAbsReq A.absId ℓ = none) (hfp_s : f_pool ℓ_s = some q_p.toShrFrac)
    (hq_use_new : optQpLe q_use_new (some (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac))
    (hq_use_rem : optQpLe (optQpSub (fracsAbsReq A.absId ℓ_s) q_use_out)
      (optQpAdd (some q_p.half.toShrFrac) (optQpAdd (foldEnvFrac Ω.env fracsEnv ℓ_s) (foldAbsFrac Ω.abs fracsAbsOut ℓ_s))))
    (hfind_self : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ = some v)
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBCShr L S ρ w_s u_pl hv_s S_sym)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hhl_sub : dataValLookup? hv_s vh_sub = some hu_v) (hm_v : ValMatchesLLBCShr L S ρ v u_sub hu_v S_sym) :
    let Ω' := Ω.updateAbsVals A.absId (A.vals.set idx z_r')
    let f_pool_c : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    let f_pool_h : FracMap := fun ℓ' => if ℓ' == ℓ_s then some q_p.half.toShrFrac else f_pool_c ℓ'
    let f_pool'' : FracMap := (FracMap.single ℓ (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac).add
      (fun ℓ' => if ℓ' == ℓ then none else f_pool_h ℓ')
    let ls_pool' : List LLBCSharp.Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
    let q_req_A' : FracMap := FracMap.add (fun ℓ' => if ℓ' == ℓ then q_use_new else none)
      (FracMap.sub (fracsAbsReq A.absId) (fun ℓ' => if ℓ' == ℓ_s then q_use_out else none))
    let fracsAbsReq' : AbsId → FracMap := fun aid => if aid == A.absId then q_req_A' else fracsAbsReq aid
    OwnIntermPureEmptyNested L' S' S_sym fracsEnv loanFracsEnv fracsAbsReq' fracsAbsOut f_pool'' qTargets ls_pool' L_ext S_ext Ω' ρ := by
  intro Ω' f_pool_c f_pool_h f_pool'' ls_pool' q_req_A' fracsAbsReq'
  rcases hpure with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
  have hsb_z' : valAllSymBs z_r' = valAllSymBs z_r := valAllSymBs_update_eq_of_eq hlk hvu rfl
  have hsb_state_eq : stateValSymBs Ω' = stateValSymBs Ω := by
    dsimp only [stateValSymBs, Ω', LLBCSharp.State.updateAbsVals]
    congr 1
    have hflat_congr : ∀ {xs : List RegionAbs} {f g : RegionAbs → List LLBCSharp.SymId},
        (∀ B ∈ xs, f B = g B) → xs.flatMap f = xs.flatMap g := by
      intro xs f g h
      induction xs with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.flatMap_cons]
        rw [h B List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rw [List.flatMap_map]
    refine hflat_congr fun B hB => ?_
    by_cases hb : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
      simp only [hb, ↓reduceIte]
      exact list_flatMap_set_eq_of_eq_nl valAllSymBs hidx hsb_z'
    · simp [Bool.eq_false_iff.mpr hb]
  have hproj_some' : ∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B hB p hp hp_np
    dsimp only [Ω', LLBCSharp.State.updateAbsVals] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hb : (B₀.absId == A.absId) = Bool.true
    · simp only [hb, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hp_np
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hp_np
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hmem_zr : z_r ∈ A.vals := List.mem_of_getElem? hidx
  have hzr_ls : z_r.containsLoanShr ℓ_s = Bool.true :=
    val_lookup_containsLoanShr_nl hl_loan (by simp [LLBCSharp.Val.containsLoanShr])
  have hA_ls : A.containsLoanShr ℓ_s = Bool.true := List.any_eq_true.mpr ⟨z_r, hmem_zr, hzr_ls⟩
  have hcl_s : Ω.containsLoanShr ℓ_s := .inr ⟨A, hmemA, hA_ls⟩
  have hne_ℓs : ℓ ≠ ℓ_s := fun he => hfresh (he ▸ .inr ⟨A, hmemA,
    LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (List.any_eq_true.mpr ⟨z_r, hmem_zr, hzr_ls⟩)⟩)
  obtain ⟨hexcl_env, hexcl_abs⟩ := abs_containsLoanShr_excl_of_unique_state_nl hnd hu hmemA hA_ls
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan_nl hfresh
  have hq_ℓ : qTargets ℓ = none := by
    cases hq : qTargets ℓ with | none => rfl | some q =>
      rcases (hqt ℓ q hq).1 with hb | hf; · exact False.elim (hno_br_st hb)
      · simp [FracMap.empty] at hf
  have hqv_none : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none := fun ℓ' hc => by
    cases hq : qTargets ℓ' with | none => rfl | some q => exact False.elim ((hqt ℓ' q hq).2.1 (hq_v ℓ' hc))
  have hev_v : LLBCSharp.EvalValData Ω ρ v (some hu_v) :=
    evalVal_of_canTakeImmBor_match_at_nl hagree hcan hqv_none (inShr := Bool.true) hm_v
  have hnot_br_v : v.containsBorrowShrRes ℓ = Bool.false := by
    cases hcb : v.containsBorrowShrRes ℓ with | false => rfl | true =>
      exact False.elim (hfresh (.inr ⟨A, hmemA, (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr
        ⟨z_r, hmem_zr, val_lookup_containsLoan hlk (LLBCSharp.Val.containsBorrowShrRes_imp_containsLoan hcb)⟩))⟩))
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hfa_eq : foldAbsFrac Ω'.abs fracsAbsOut = foldAbsFrac Ω.abs fracsAbsOut :=
    foldAbsFrac_updateAbsVals fracsAbsOut A.absId _
  have hft_ℓ : FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsAbsOut))) ℓ =
      some (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac := by
    rw [FracMap.empty_add, hfa_eq]; dsimp only [Ω', LLBCSharp.State.updateAbsVals, FracMap.add, f_pool'']
    rw [hfe_ℓ, hfa_ℓ]; simp [FracMap.single, optQpAdd]
  have hft_s : FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsAbsOut))) ℓ_s =
      optQpAdd (some q_p.half.toShrFrac) (optQpAdd (foldEnvFrac Ω.env fracsEnv ℓ_s) (foldAbsFrac Ω.abs fracsAbsOut ℓ_s)) := by
    rw [FracMap.empty_add, hfa_eq]; dsimp only [Ω', LLBCSharp.State.updateAbsVals, FracMap.add, f_pool'', f_pool_h]
    simp [FracMap.single, hne_ℓs.symm, optQpAdd]
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ → ℓ' ≠ ℓ_s →
      FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsAbsOut))) ℓ' =
      FracMap.add FracMap.empty (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut))) ℓ' := fun ℓ' h₁ h₂ => by
    rw [FracMap.empty_add, FracMap.empty_add, hfa_eq]
    dsimp only [Ω', LLBCSharp.State.updateAbsVals, FracMap.add, f_pool'', f_pool_h, f_pool_c]
    simp only [FracMap.single, beq_false_of_ne h₁, beq_false_of_ne h₂, Bool.false_eq_true, ↓reduceIte]
    cases f_pool ℓ' <;> simp [optQpAdd]
  have hcl_imp : ∀ ℓ', ℓ' ≠ ℓ → Ω'.containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := fun ℓ' hne hc => by
    rcases hc with hE | ⟨B', hB', hBls⟩
    · exact .inl hE
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases hb : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hBls
        obtain ⟨z₀, hz₀, hcz₀⟩ := List.any_eq_true.mp hBls
        rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hm, hcz₀⟩⟩
        · have hcnt := val_countLoanShr_eq_of_update_eq_nl (ℓ' := ℓ') hlk hvu (by simp [LLBCSharp.Val.countLoanShr, hne])
          exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z_r, hmem_zr,
            LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr (hcnt ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hcz₀)⟩⟩
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hBls
        exact .inr ⟨B, hB, hBls⟩
  have hnd' : (Ω'.abs.map RegionAbs.absId).Nodup := by
    have hmap_id : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
      dsimp only [Ω', LLBCSharp.State.updateAbsVals]; rw [List.map_map]
      exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
    rwa [hmap_id]
  have ⟨hlt_idx, hget_idx⟩ := List.getElem?_eq_some_iff.mp hidx
  refine ⟨hnd', hsb_state_eq ▸ hsb_nd, hsb_state_eq ▸ hsb_some, hproj_some',
    by dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hls],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ' hs
    dsimp only [f_pool'', ls_pool', FracMap.add] at hs ⊢
    by_cases he : ℓ' = ℓ
    · subst he; by_cases hm : ℓ' ∈ ls_pool <;> simp [hm]
    · have hs' : (f_pool ℓ').isSome = Bool.true := by
        by_cases hs2 : ℓ' = ℓ_s
        · subst hs2; simp [hfp_s]
        · simpa [FracMap.single, he, f_pool_h, hs2, f_pool_c, optQpAdd] using hs
      by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hcov ℓ' hs']
  · intro ℓ' hc
    by_cases he : ℓ' = ℓ
    · subst he; simp only [f_pool'', FracMap.add, FracMap.single, beq_self_eq_true, ↓reduceIte, optQpAdd]
      exact optFracIsPos_some_toShrFrac (q_p.half.atHole (stripShrValHole vh_sub))
    · by_cases hs2 : ℓ' = ℓ_s
      · subst hs2; simp only [f_pool'', FracMap.add, FracMap.single, beq_false_of_ne he, Bool.false_eq_true,
          ↓reduceIte, f_pool_h, beq_self_eq_true, optQpAdd]
        exact optFracIsPos_some_toShrFrac q_p.half
      · have hp := hpool_res ℓ' (hcl_imp ℓ' he hc)
        simpa [f_pool'', FracMap.add, FracMap.single, he, f_pool_h, hs2, f_pool_c, optQpAdd] using hp
  · rintro ℓ' ⟨id', w', hg', hc'⟩
    have hg₀ : Ω id' = some w' := hg'
    have hne : ℓ' ≠ ℓ := fun he => hfresh (he ▸ .inl ⟨id', w', hg₀, LLBCSharp.Val.containsLoan_of_containsLoanShr hc'⟩)
    have hne_s : ℓ' ≠ ℓ_s := fun he => by subst he; rw [hexcl_env id' w' hg₀] at hc'; cases hc'
    rw [hft_ne ℓ' hne hne_s]; exact hshr_e ℓ' ⟨id', w', hg₀, hc'⟩
  · intro ℓ' B' hB' hBls'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hb : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
      simp only [beq_self_eq_true, ↓reduceIte, fracsAbsReq'] at hBls' ⊢
      by_cases h₁ : ℓ' = ℓ
      · subst h₁; rw [hft_ℓ]
        have hq1 : q_req_A' ℓ' = q_use_new := by simp [q_req_A', hqr_ℓ, hne_ℓs, optQpSub, optQpAdd_none_right]
        rwa [hq1]
      · by_cases h₂ : ℓ' = ℓ_s
        · subst h₂; rw [hft_s]
          have hq2 : q_req_A' ℓ' = optQpSub (fracsAbsReq B.absId ℓ') q_use_out := by simp [q_req_A', hne_ℓs.symm]
          rwa [hq2]
        · rw [hft_ne ℓ' h₁ h₂]
          have hq3 : q_req_A' ℓ' = fracsAbsReq B.absId ℓ' := by simp [q_req_A', h₁, h₂, optQpSub]
          rw [hq3]
          obtain ⟨z₀, hz₀, hcz₀⟩ := List.any_eq_true.mp hBls'
          rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
          · exact hshr_a ℓ' B hB (List.any_eq_true.mpr ⟨z₀, hm, hcz₀⟩)
          · have hcnt := val_countLoanShr_eq_of_update_eq_nl (ℓ' := ℓ') hlk hvu (by simp [LLBCSharp.Val.countLoanShr, h₁])
            exact hshr_a ℓ' B hB (List.any_eq_true.mpr ⟨z_r, hmem_zr,
              LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr (hcnt ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hcz₀)⟩)
    · have hne_id : B.absId ≠ A.absId := fun he => hb (beq_iff_eq.mpr he)
      simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, fracsAbsReq'] at hBls' ⊢
      have h₁ : ℓ' ≠ ℓ := fun he => hfresh (he ▸ .inr ⟨B, hB, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr hBls'⟩)
      have h₂ : ℓ' ≠ ℓ_s := fun he => by subst he; rw [hexcl_abs B hB hne_id] at hBls'; cases hBls'
      rw [hft_ne ℓ' h₁ h₂]; exact hshr_a ℓ' B hB hBls'
  · intro ℓ' q hq
    obtain ⟨hbr, hncl, hft0⟩ := hqt ℓ' q hq
    have h₁ : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
    have h₂ : ℓ' ≠ ℓ_s := fun he => by subst he; exact hncl hcl_s
    refine ⟨?_, fun hc => hncl (hcl_imp ℓ' h₁ hc), (hft_ne ℓ' h₁ h₂).trans hft0⟩
    rcases hbr with (hE | ⟨B, hB, hBbr⟩) | hf
    · exact .inl (.inl hE)
    · by_cases hb : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
        obtain ⟨z₀, hz₀, hbz₀⟩ := List.any_eq_true.mp hBbr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
        refine .inl (.inr ⟨{ B with vals := B.vals.set idx z_r' }, List.mem_map.mpr ⟨B, hB, by simp⟩, ?_⟩)
        by_cases hie : i = idx
        · subst hie; have hgz : B.vals[i]? = some z_r := hidx; rw [List.getElem?_eq_getElem hi] at hgz; cases hgz
          exact List.any_eq_true.mpr ⟨z_r', list_mem_set_self_nl hidx,
            (val_wrapLoanShr_preserves_mut_and_bor_nl hlk hvu).2.2 ℓ' ▸ hbz₀⟩
        · exact List.any_eq_true.mpr ⟨B.vals[i], list_mem_set_ne_nl (List.getElem?_eq_getElem hi) hie, hbz₀⟩
      · exact .inl (.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hb]⟩, hBbr⟩)
    · exact .inr hf
  · intro ℓ' hs
    by_cases h₁ : ℓ' = ℓ
    · subst h₁; simp [hS_ℓ]
    · rw [hS_ne ℓ' h₁]
      by_cases h₂ : ℓ' = ℓ_s
      · subst h₂; simp [hS_s]
      · rw [hft_ne ℓ' h₁ h₂] at hs; exact hS ℓ' hs
  · exact hval_mint_abs_nl hall hA hidx hl_loan hl_sub hlk hvu hfresh hu hu' hL'_fresh hS'_fresh
      hS_s hmw hul_sub hhl_sub hm_v hS_ℓ hS_ne hfind_self hval
  · intro ℓ' u₀ hv₀ hq hs
    have hfind_bwd : ∀ ℓ₁ w', ℓ₁ ≠ ℓ →
        (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ₁ = some w' →
        Ω.findSharedLoanVal? ℓ₁ = some w' ∨
        ∃ w vh_sub, Ω.findSharedLoanVal? ℓ₁ = some w ∧ w.lookup vh_sub = some v ∧ w.update vh_sub (.loanShr ℓ v) = some w' := by
      intro ℓ₁ w' hne hf'
      rcases (state_updateAbs_wrapLoanShr_find_anc_ne_nl hall hA hidx hlk hvu hu hu' hne).2 w' hf' with
        h0 | ⟨w, _, vh_w, _, _, hfw, hwl, hwu⟩
      · exact .inl h0
      · exact .inr ⟨w, vh_w, hfw, hwl, hwu⟩
    have hnone_eq : ∀ ℓ₁, ℓ₁ ≠ ℓ →
        (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ₁ = none →
        Ω.findSharedLoanVal? ℓ₁ = none := by
      intro ℓ₁ hne hn
      cases hf₀ : Ω.findSharedLoanVal? ℓ₁ with
      | none => rfl
      | some w₁ =>
        obtain ⟨w', hfw', _⟩ := state_updateAbs_wrapLoanShr_find_anc_ne_nl hall hA hidx hlk hvu hu hu' hne |>.1 w₁ hf₀
        rw [hfw'] at hn; cases hn
    by_cases he : ℓ' = ℓ
    · subst he; rw [hS_ℓ] at hs; injection hs with hp; injection hp with _ hhv; subst hhv
      exact ⟨v, hfind_self, evalVal_congr_wrapLoanShr_nl hfresh
        (fun ℓ₁ w' hne₁ hf' => hfind_bwd ℓ₁ w' hne₁ hf') hnone_eq hev_v
        (fun ℓ₁ hcb heq => by subst heq; rw [hcb] at hnot_br_v; cases hnot_br_v)⟩
    · rw [hS_ne ℓ' he] at hs
      obtain ⟨w_s₀, hfw, hew⟩ := hagree ℓ' u₀ hv₀ hq hs
      have hws_not : ∀ ℓ₁, w_s₀.containsBorrowShrRes ℓ₁ = Bool.true → ℓ₁ ≠ ℓ := fun ℓ₁ hcb heq => by
        subst heq; exact not_containsBorrowShrRes_of_freshLoan_nl hfresh
          (containsBorrowShrRes_of_findSharedLoanVal? hfw hcb)
      obtain ⟨w', hfw', hcase⟩ := (state_updateAbs_wrapLoanShr_find_anc_ne_nl hall hA hidx hlk hvu hu hu' he).1 w_s₀ hfw
      have hew' := evalVal_congr_wrapLoanShr_nl hfresh
        (fun ℓ₁ w₁ hne₁ hf₁ => hfind_bwd ℓ₁ w₁ hne₁ hf₁) hnone_eq hew hws_not
      exact ⟨w', hfw', hcase.elim (fun h0 => h0 ▸ hew') fun ⟨vh_sub, hwl, hwu⟩ =>
        evalVal_update_sub_nl hwl hwu hew'⟩
  · intro ℓ' ℓ_pl' hLe
    obtain ⟨hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl' hLe
    have hne : ℓ' ≠ ℓ := fun he => hfresh (he ▸ hL_ext_dom ℓ' ℓ_pl' hLe)
    refine ⟨fun hc => hnshr (hcl_imp ℓ' hne hc), fun hc => hnmut ?_, (hL_ne ℓ' hne).trans hLeq⟩
    rcases hc with hE | ⟨B', hB', hBm⟩
    · exact .inl hE
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases hb : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hBm
        obtain ⟨z₀, hz₀, hmz₀⟩ := List.any_eq_true.mp hBm
        rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hm, hmz₀⟩⟩
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z_r, hmem_zr,
            (val_wrapLoanShr_preserves_mut_and_bor_nl hlk hvu).1 ℓ' ▸ hmz₀⟩⟩
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hBm
        exact .inr ⟨B, hB, hBm⟩
  · intro ℓ' us hs
    obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ' us hs
    have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq_some; cases hq_some
    exact ⟨hq_some, (hS_ne ℓ' hne).trans hSℓ⟩

theorem OwnIntermNested.mint_loanShr_abs
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {A : RegionAbs} {idx : Nat}
    {z_r z_r' w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {a_r a : PL.Addr}
    {u_pl u_sub : LLBC.Val} {hv_s hu_v : DataVal}
    (hall : Ω.AllUniqueAbs)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hfind_self : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ = some v)
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBCShr L S ρ.vars w_s u_pl hv_s S_sym)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hhl_sub : dataValLookup? hv_s vh_sub = some hu_v) (hm_v : ValMatchesLLBCShr L S ρ.vars v u_sub hu_v S_sym) :
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr (GF := GF) a_r u_pl (stripShrValHole vh_sub) a -∗
    OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext Ω ρ ={E}=∗
    ∃ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (fracsAbsReq' : AbsId → FracMap)
      (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
      ⌜(∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ') ∧ S' ℓ = some (u_sub, hu_v)⌝ ∗
      (L' ℓ ↦addr a) ∗
      OwnIntermNested γt E L' S' S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq' fracsAbsOut
        f_pool' FracMap.empty qTargets ls_pool' [] L_ext S_ext
        (Ω.updateAbsVals A.absId (A.vals.set idx z_r')) ρ := by
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hmem_zr : z_r ∈ A.vals := List.mem_of_getElem? hidx
  have hA_ls : A.containsLoanShr ℓ_s = Bool.true := List.any_eq_true.mpr
    ⟨z_r, hmem_zr, val_lookup_containsLoanShr_nl hl_loan (by simp [LLBCSharp.Val.containsLoanShr])⟩
  have hne_ℓs : ℓ ≠ ℓ_s := fun he => hfresh (he ▸ .inr ⟨A, hmemA, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr hA_ls⟩)
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan_nl hfresh
  iintro #Haddr_s #Hsha Hst
  unfold OwnIntermNested
  icases Hst with ⟨%edges, ⟨%hpure, %hedge⟩, Henv, Habs, Hpool, Hsb⟩
  have ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, hval0, hagree, hLext, hSext, hchildTys, hremAbs⟩ := hpure
  simp only [List.append_nil] at hsb_nd hsb_some
  have hpure_e : OwnIntermPureEmptyNested L S S_sym fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ.vars :=
    ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, hval0, hagree, hLext, hSext⟩
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inl ⟨id, w, hd, h⟩))) $$ Henv with ⟨Henv, %hfe_ℓ⟩
  icases (bigSepL_OwnAbsEntryNested_frac_none (ℓ := ℓ) fun B hB => by
    cases h : B.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inr ⟨B, hB, h⟩))) $$ Habs with ⟨Habs, %hfa_ℓ⟩
  icases (OwnAbsListNested.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Habs_rest⟩
  icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, %hdom_A⟩
  have hqr_ℓ : fracsAbsReq A.absId ℓ = none := by
    cases h : fracsAbsReq A.absId ℓ with | none => rfl | some _ =>
      have := hdom_A.1 ℓ (by simp [h])
      exact False.elim (hfresh (.inr ⟨A, hmemA, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr this⟩))
  let f_pool_c : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hcov_c : ∀ ℓ', (f_pool_c ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs =>
    hcov ℓ' (by by_cases he : ℓ' = ℓ <;> simp_all [f_pool_c])
  have hpos_s : optFracIsPos (f_pool_c ℓ_s) := by
    simpa [f_pool_c, hne_ℓs.symm] using hpool_res ℓ_s (.inr ⟨A, hmemA, hA_ls⟩)
  icases shrTokBag_extract_opt γt L S ℓ hls hcov $$ Hpool with ⟨Htok_ℓ, Hpool_c⟩
  have hfp_ℓ : f_pool ℓ = none := by
    cases hf : f_pool ℓ with
    | none => rfl
    | some q =>
      have hft : ((FracMap.empty.add (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut)))) ℓ).isSome = Bool.true := by
        dsimp only [FracMap.empty_add, FracMap.add]
        rw [hf]
        cases h2 : optQpAdd (foldEnvFrac Ω.env fracsEnv ℓ) (foldAbsFrac Ω.abs fracsAbsOut ℓ) <;>
          simp [optQpAdd]
      obtain ⟨⟨u_pl₀, hv_s₀⟩, hSℓ₀⟩ := Option.isSome_iff_exists.mp (hS ℓ hft)
      have hq_none : qTargets ℓ = none := by
        cases hq : qTargets ℓ with
        | none => rfl
        | some q' => exact absurd ((hqt ℓ q' hq).1.elim id (by simp [FracMap.empty])) hno_br_st
      obtain ⟨w₀, hfind₀, _⟩ := hagree ℓ u_pl₀ hv_s₀ hq_none hSℓ₀
      exact absurd (LLBCSharp.State.containsLoan_of_containsLoanShr
        (state_containsLoanShr_of_findSharedLoanVal?_nl hfind₀)) hfresh
  icases (show optShrTok (GF := GF) γt L S ℓ (f_pool ℓ) ⊢ ⌜True⌝ from by
    rw [hfp_ℓ]; dsimp only [optShrTok]; iintro _; ipureintro; trivial) $$ Htok_ℓ with %_
  icases shrTokBag_split_half_pos γt L S hpos_s hls hcov_c $$ Hpool_c with ⟨%q_p, %hfp_c, Htok_s, Hpool_h⟩
  have hfp_s : f_pool ℓ_s = some q_p.toShrFrac := by simpa [f_pool_c, hne_ℓs.symm] using hfp_c
  ihave Htok_s' : (∃ a_s' u_pl' hv_s', ⌜S ℓ_s = some (u_pl', hv_s')⌝ ∗
      shrLoanTokFrac γt (L ℓ_s) q_p.half.toShrFrac u_pl' ∗ (L ℓ_s ↦addr a_s')) $$ [Htok_s]
  · dsimp only [optShrTok]; iexact Htok_s
  icases Htok_s' with ⟨%a_s', %u_pl', %hv_s', %hS_s', Hshr_s, #Haddr_s'⟩
  rw [hS_s] at hS_s'; cases hS_s'
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_s Haddr_s' with %har_eq; subst har_eq
  imod (LLBC.Iris.loanAddrTok_alloc a) with ⟨%ℓ_pl, #Haddr_pl⟩
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ (some (u_sub, hu_v))
  have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
  have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
  have hS_ℓ : S' ℓ = some (u_sub, hu_v) := ShrCtx.put_self ..
  have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  let y_rem := optQpAdd (some q_p.half.toShrFrac) (optQpAdd (foldEnvFrac Ω.env fracsEnv ℓ_s) (foldAbsFrac Ω.abs fracsAbsOut ℓ_s))
  let q_use_out : Option ShrFrac := optQpSub (fracsAbsReq A.absId ℓ_s) y_rem
  let q_use_new : Option ShrFrac := optFracAtHole (stripShrValHole vh_sub) q_use_out
  have hft_s_eq : FracMap.add FracMap.empty (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut))) ℓ_s =
      optQpAdd (some q_p.half.toShrFrac) y_rem := by
    rw [FracMap.empty_add]; dsimp only [FracMap.add, y_rem]
    rw [hfp_s, show (some q_p.toShrFrac : Option ShrFrac) = optQpAdd (some q_p.half.toShrFrac) (some q_p.half.toShrFrac) from by
      simp [optQpAdd]]
    exact optQpAdd_assoc ..
  have hq_use_out_le_pool : optQpLe q_use_out (some q_p.half.toShrFrac) :=
    optQpLe_optQpSub (hft_s_eq ▸ hshr_a ℓ_s A hmemA hA_ls)
  have hq_use_new : optQpLe q_use_new (some (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac) := by
    rw [optQpLe_iff_nfrac, optToNFrac_some, PosFrac.toShrFrac_val, PosFrac.atHole_val, optToNFrac_atHole]
    have hle_out := (optQpLe_iff_nfrac _ _).mp hq_use_out_le_pool
    rw [optToNFrac_some, PosFrac.toShrFrac_val] at hle_out
    have h_at : ∀ {F₁ F₂ : NFrac} (vh : LLBC.ValHole), NFrac.le F₁ F₂ → NFrac.le (F₁.atHole vh) (F₂.atHole vh) := by
      intro F₁ F₂ vh hle
      induction vh with
      | here => exact hle
      | step vh δ ih => intro p; exact ih (δ :: p)
    exact h_at (stripShrValHole vh_sub) hle_out
  have hq_use_req : optQpLe q_use_out (fracsAbsReq A.absId ℓ_s) := by
    rw [optQpLe_iff_nfrac, optToNFrac_sub]
    exact nfrac_sub_le_self_nl _ _
  have hq_use_rem : optQpLe (optQpSub (fracsAbsReq A.absId ℓ_s) q_use_out) y_rem := by
    rw [optQpLe_iff_nfrac, optToNFrac_sub, optToNFrac_sub]
    exact nfrac_sub_sub_le_nl _ _
  ihave #Haddr_L' : (L' ℓ ↦addr a) $$ []
  · rw [hL_ℓ]; iexact Haddr_pl
  icases (shrLoanTok_carve_optQpLe γt L L' S S' q_p.half q_use_out hul_sub
    (stripShrValHole_insideSharedValue_false vh_sub) hS_s hS_ℓ hq_use_out_le_pool) $$
    Haddr_s Haddr_L' Hsha Hshr_s with ⟨Hshr_new, Hwand⟩
  let A' : RegionAbs := { A with vals := A.vals.set idx z_r' }
  obtain ⟨_, hlm_z, hbm_z, hbs_z⟩ := val_wrapLoanShr_preserves_mut_and_bor_tys_nl hlk hvu
  have hmut_A : regionAbsLoanMutTys A' = regionAbsLoanMutTys A :=
    list_flatMap_set_eq_of_eq_nl activeLoanMutTys hidx hlm_z
  have hbor_A : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A :=
    list_flatMap_set_eq_of_eq_nl activeBorrowMutTys hidx hbm_z
  have hbshr_A : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ' := fun ℓ' => by
    apply Bool.eq_iff_iff.mpr; simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true]
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hidx
    constructor
    · rintro ⟨z₀, hz₀, hbz⟩
      rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
      · exact ⟨z₀, hm, hbz⟩
      · exact ⟨z_r, hmem_zr, (hbs_z ℓ').symm.trans hbz⟩
    · rintro ⟨z₀, hz₀, hbz⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
      by_cases hie : i = idx
      · subst hie; have hgz : A.vals[i]? = some z_r := hidx; rw [List.getElem?_eq_getElem hi] at hgz; cases hgz
        exact ⟨z_r', list_mem_set_self_nl hidx, (hbs_z ℓ').trans hbz⟩
      · exact ⟨A.vals[i], list_mem_set_ne_nl (List.getElem?_eq_getElem hi) hie, hbz⟩
  have hlshr_other : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hne hc
    obtain ⟨z₀, hz₀, hcz⟩ := List.any_eq_true.mp hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
    by_cases hie : i = idx
    · subst hie; have hgz : A.vals[i]? = some z_r := hidx; rw [List.getElem?_eq_getElem hi] at hgz; cases hgz
      have hcnt := val_countLoanShr_eq_of_update_eq_nl (ℓ' := ℓ') hlk hvu (by simp [LLBCSharp.Val.countLoanShr, hne])
      exact List.any_eq_true.mpr ⟨z_r', list_mem_set_self_nl hidx,
        LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr (hcnt.symm ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hcz)⟩
    · exact List.any_eq_true.mpr ⟨A.vals[i], list_mem_set_ne_nl (List.getElem?_eq_getElem hi) hie, hcz⟩
  have hlshr_new : A'.containsLoanShr ℓ = Bool.true := by
    exact List.any_eq_true.mpr ⟨z_r', list_mem_set_self_nl hidx,
      val_lookup_containsLoanShr_nl (LLBCSharp.Val.lookup_of_update hvu) (by simp [LLBCSharp.Val.containsLoanShr])⟩
  have hanc : ∀ vh_a anc w_a, z_r.lookup vh_a = some (.loanShr anc w_a) →
      ∃ u_a hv_a, S anc = some (u_a, hv_a) ∧ ValMatchesLLBCShr L S ρ.vars w_a u_a hv_a S_sym := by
    intro vh_a anc w_a ha
    have hroot_lk : Ω.lookup (.abs A.absId idx) = some z_r := by
      simp [LLBCSharp.State.lookup, hA, hidx]
    have hl_st : Ω.lookup ((LLBCSharp.Hole.abs A.absId idx).append vh_a) = some (.loanShr anc w_a) := by
      rw [LLBCSharp.State.lookup_append hroot_lk]; exact ha
    have hfind_a : Ω.findSharedLoanVal? anc = some w_a :=
      LLBCSharp.State.findSharedLoanVal?_of_lookup_loanShr (hu anc) hl_st (hall.uniqueAbsIn _)
    obtain ⟨u_a, hv_a, hSa, _, hma⟩ := hval0 anc w_a hfind_a
    exact ⟨u_a, hv_a, hSa, hma⟩
  have hnot_shr_zr : z_r.containsLoanShr ℓ = Bool.false := by
    cases hc : z_r.containsLoanShr ℓ with
    | false => rfl
    | true =>
      exact False.elim (hfresh (.inr ⟨A, hmemA, (Bool.or_eq_true _ _).mpr
        (.inl (List.any_eq_true.mpr ⟨z_r, hmem_zr, LLBCSharp.Val.containsLoan_of_containsLoanShr hc⟩))⟩))
  ihave Hag_tr : (TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) -∗
      TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) $$ []
  · iapply (triplesAddrAgree_mint_transfer_sym_nl hidx hnot_shr_zr hl_loan hl_sub hlk hvu
      (fun ℓ₀ ⟨z, hz, hc⟩ => hL'_fresh ℓ₀ (.inr ⟨A, hmemA,
        (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr ⟨z, hz, LLBCSharp.Val.containsLoan_of_containsLoanShr hc⟩))⟩))
      (fun ℓ₀ ⟨z, hz, hc⟩ => hS'_fresh ℓ₀ (.inr ⟨A, hmemA,
        (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr ⟨z, hz, LLBCSharp.Val.containsLoan_of_containsLoanShr hc⟩))⟩))
      hS_s hmw hul_sub hS_ℓ hanc) $$ Haddr_s Hsha Haddr_L'
  ihave HA' := (OwnAbsEntryNested.carve_subloan_from_pool (A := A) (A' := A') q_use_out q_use_new hne_ℓs hqr_ℓ hq_use_req rfl
    hmut_A hbor_A hbshr_A hlshr_other (fun _ => hlshr_new)
    (fun ℓ₀ hc => hL'_fresh ℓ₀ (.inr ⟨A, hmemA, hc⟩))
    (fun ℓ₀ hc => hS'_fresh ℓ₀ (.inr ⟨A, hmemA, hc⟩))) $$ Hwand Hag_tr HA
  let q_req_A' : FracMap := FracMap.add (fun ℓ' => if ℓ' == ℓ then q_use_new else none)
    (FracMap.sub (fracsAbsReq A.absId) (fun ℓ' => if ℓ' == ℓ_s then q_use_out else none))
  let fracsAbsReq' : AbsId → FracMap := fun aid => if aid == A.absId then q_req_A' else fracsAbsReq aid
  let f_pool_h : FracMap := fun ℓ' => if ℓ' == ℓ_s then some q_p.half.toShrFrac else f_pool_c ℓ'
  have hcov_h : ∀ ℓ', (f_pool_h ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
    by_cases hs2 : ℓ' = ℓ_s
    · subst hs2; exact hcov_c _ hpos_s.isSome
    · exact hcov_c ℓ' (by simpa [f_pool_h, hs2] using hs)
  ihave Hshr_pl0 : shrLoanTokFrac γt ℓ_pl (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac u_sub $$ [Hshr_new]
  · rw [← hL_ℓ]; iexact Hshr_new
  ihave Hpool' := (shrTokBag_deposit_fresh_single_flex_nl (γt := γt) (f_pool := f_pool_h) (a := a) ℓ hls hcov_h
    hL_ℓ hL_ne hS_ℓ hS_ne) $$ Hpool_h Hshr_pl0 Haddr_pl
  ihave Habs_rest' : OwnAbsListNested γt E L' S' S_sym ρ ctx fracsAbsReq' fracsAbsOut
      (Ω.abs.filter fun B => B.absId != A.absId) (edgesExtraOuts edges) (edgesExtraIns edges) $$ [Habs_rest]
  · iapply (OwnAbsListNested.congr_fracs (fracsReq := fracsAbsReq) (fracsReq' := fracsAbsReq')
      (fracsOut := fracsAbsOut) (fracsOut' := fracsAbsOut)
      (fun B hB => by have := (List.mem_filter.mp hB).2; simp [fracsAbsReq', bne_iff_ne.mp this])
      (fun _ _ => rfl))
    iapply (OwnAbsListNested.congr_shrCtx fun B hB ℓ₀ hc => hS'_fresh ℓ₀ (.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩))
    iapply (OwnAbsListNested.congr_loanMap fun B hB ℓ₀ hc => hL'_fresh ℓ₀ (.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)) $$ Habs_rest
  ihave Habs' : OwnAbsListNested γt E L' S' S_sym ρ ctx fracsAbsReq' fracsAbsOut
      (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).abs (edgesExtraOuts edges) (edgesExtraIns edges) $$ [HA' Habs_rest']
  · dsimp only [LLBCSharp.State.updateAbsVals]
    iapply (OwnAbsListNested.updateAbsVals hnd hmemA).mpr
    isplitl [HA']; · simp only [fracsAbsReq', beq_self_eq_true, ↓reduceIte]; iexact HA'
    · iexact Habs_rest'
  have hsb_z' : valAllSymBs z_r' = valAllSymBs z_r := valAllSymBs_update_eq_of_eq hlk hvu rfl
  have hsb_state_eq : stateValSymBs (Ω.updateAbsVals A.absId (A.vals.set idx z_r')) = stateValSymBs Ω := by
    dsimp only [stateValSymBs, LLBCSharp.State.updateAbsVals]
    congr 1
    have hflat_congr : ∀ {xs : List RegionAbs} {f g : RegionAbs → List LLBCSharp.SymId},
        (∀ B ∈ xs, f B = g B) → xs.flatMap f = xs.flatMap g := by
      intro xs f g h
      induction xs with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.flatMap_cons]
        rw [h B List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rw [List.flatMap_map]
    refine hflat_congr fun B hB => ?_
    by_cases hb : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
      simp only [hb, ↓reduceIte]
      exact list_flatMap_set_eq_of_eq_nl valAllSymBs hidx hsb_z'
    · simp [Bool.eq_false_iff.mpr hb]
  have hpure' := ownIntermPureEmptyNested_mint_abs hpure_e hall hA hidx hl_loan hl_sub hlk hvu hfresh hcan hu hu'
    hq_v hL_ext_dom hL_ne hS_ℓ hS_ne hfe_ℓ hfa_ℓ hqr_ℓ hfp_s hq_use_new hq_use_rem
    hfind_self hS_s hmw hul_sub hhl_sub hm_v
  have hedge' : HandoffEdgesWF (Ω.updateAbsVals A.absId (A.vals.set idx z_r')) edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hmem_w⟩⟩ := hedge e he
    refine ⟨⟨_, List.mem_map.mpr ⟨P, hP, rfl⟩, ?_⟩, ⟨_, List.mem_map.mpr ⟨C, hC, rfl⟩, ?_, ?_⟩⟩
    · split <;> exact hPid
    · split <;> exact hCid
    · split <;> exact hmem_w
  imodintro
  iexists L', S', fracsAbsReq',
    ((FracMap.single ℓ (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac).add
      (fun ℓ' => if ℓ' == ℓ then none else f_pool_h ℓ')),
    (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool)
  isplitl []; · ipureintro; exact ⟨hL'_fresh, hS_ℓ⟩
  isplitl []; · rw [hL_ℓ]; iexact Haddr_pl
  iexists edges
  isplitl []
  · ipureintro
    rcases hpure' with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
    have hct' : ∀ B ∈ (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).abs, ctx.childTys B.absId = B.childOutTys := by
      intro B hB
      dsimp only [LLBCSharp.State.updateAbsVals] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      split <;> exact hchildTys B₀ hB₀
    have hra' : ∀ B ∈ (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).abs,
        (∀ vs, ctx.remAbs B.absId vs ⊢ ctx.remAbs B.absId vs ∗ ctx.remAbs B.absId vs) ∨
        (((Ω.updateAbsVals A.absId (A.vals.set idx z_r')).removeAbs B.absId).abs.countP fun C => C.waitsOn.contains B.absId) ≤ 1 := by
      intro B hB
      dsimp only [LLBCSharp.State.updateAbsVals] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      have hid_eq : (if (B₀.absId == A.absId) = true then { B₀ with vals := A.vals.set idx z_r' } else B₀).absId = B₀.absId := by
        split <;> rfl
      rw [hid_eq]
      refine (hremAbs B₀ hB₀).imp id fun hcnt => ?_
      dsimp only [LLBCSharp.State.removeAbs, LLBCSharp.State.updateAbsVals]
      rw [List.filter_map, List.countP_map]
      have heq_f : ∀ C : LLBCSharp.RegionAbs,
          ((fun D => D.waitsOn.contains B₀.absId) ∘
            (fun x => if (x.absId == A.absId) = true then { x with vals := A.vals.set idx z_r' } else x)) C =
          C.waitsOn.contains B₀.absId := fun C => by
        dsimp only [Function.comp_def]; split <;> rfl
      have heq_g : ∀ C : LLBCSharp.RegionAbs,
          ((fun x => x.absId != B₀.absId) ∘
            (fun x => if (x.absId == A.absId) = true then { x with vals := A.vals.set idx z_r' } else x)) C =
          (C.absId != B₀.absId) := fun C => by
        dsimp only [Function.comp_def]; split <;> rfl
      rw [List.countP_congr (q := fun C => C.waitsOn.contains B₀.absId) fun C _ => by rw [heq_f C],
        List.filter_congr fun C _ => heq_g C]
      exact hcnt
    exact ⟨⟨c1, by simpa only [List.append_nil] using c2,
      fun σ hσ => c3 σ (by simpa only [List.append_nil] using hσ),
      c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hct', hra'⟩, hedge'⟩
  isplitl [Henv]
  · dsimp only [LLBCSharp.State.updateAbsVals]
    iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hd => ?_) $$ Henv
    exact (OwnIdEntry.congr_loanMap fun ℓ₀ hc => hL'_fresh ℓ₀ (.inl ⟨id', w', hd, hc⟩)).trans
      (OwnIdEntry.congr_shrCtx fun ℓ₀ hc => hS'_fresh ℓ₀ (.inl ⟨id', w', hd, hc⟩))
  isplitl [Habs']; · iexact Habs'
  isplitl [Hpool']; · iexact Hpool'
  · rw [hsb_state_eq]; iexact Hsb

end NestedMinting

/-! ## Section 3: `evalRval_shrBorrow_nested_sound` & `evalRval_nested_sound` -/

section NestedEvalRvalShr

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
variable {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem OwnValLoanFrac.lookup_peek_nl
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fl_u,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧ dataValLookup? hv vh = some hu⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym -∗ OwnValLoanFrac γt L S ρ fb fl v v_llbc hv S_sym) := by
  iintro Hv
  icases OwnValLoanFrac.lookup_update_acc hlook hnotShr $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hlu, %hlh, %hfb, %hfl, _⟩, Hu, Hclose⟩
  iexists u_llbc, hu, fb_u, fl_u
  isplit; · ipureintro; exact ⟨hlu, hlh⟩
  iframe Hu
  iintro Hu'
  icases Hclose $$ %L %S %ρ %u %u_llbc %hu %fb_u %fl_u %v [] Hu' with
    ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
  · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hlook, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [LLBC.Val.update_self_of_lookup hlu] at hv_upd'; cases hv_upd'
  rw [dataValUpdate?_self hv vh hlh] at hh_upd'; cases hh_upd'
  rw [← hfb, ← hfl]; iexact Hv'

private theorem lookup_step_loanShr_appendM_nl {Ω : LLBCSharp.State} {h_loan : LLBCSharp.Hole}
    {ℓ : LLBCSharp.Loan} {w : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hl : Ω.lookup h_loan = some (.loanShr ℓ w)) :
    Ω.lookup ((h_loan.step .loanShr).append vh) = w.lookup vh :=
  LLBCSharp.State.lookup_append (by simp only [LLBCSharp.State.lookup, hl]) vh

private theorem OwnIntermNested.peek_nested_loanShr_addr_of_hole_nl
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    {h_loan : LLBCSharp.Hole} {vh_sub : LLBCSharp.ValHole} {ℓ_s ℓ : LLBCSharp.Loan}
    {w_s w : LLBCSharp.Val} {u_pl : LLBC.Val} {hv_s : DataVal} {a_r a : PL.Addr}
    (hl_loan : Ω.lookup h_loan = some (.loanShr ℓ_s w_s))
    (hl_w : w_s.lookup vh_sub = some (.loanShr ℓ w))
    (hS_s : S ℓ_s = some (u_pl, hv_s)) :
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ -∗
    OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ∗ (L ℓ ↦addr a) := by
  iintro #Haddr_s #Hsha Hst
  icases OwnIntermNested.absAddrAgree $$ Hst with ⟨#Habs_addr, Hst⟩
  cases hr_eq : h_loan.root with
  | abs absId idx =>
    have hl' := hl_loan; rw [State.lookup_eq_root_valLookup, hr_eq] at hl'
    dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl'
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hl'; cases hl'
    | some A =>
      rw [hA] at hl'; dsimp only [Option.bind] at hl'
      cases hz : A.vals[idx]? with
      | none => rw [hz] at hl'; cases hl'
      | some z =>
        rw [hz] at hl'; dsimp only [Option.bind] at hl'
        isplitl [Hst]; · iexact Hst
        unfold AbsNestedShrAddrAgree
        iapply Habs_addr $$ %A %z %w_s %w %(holeToValHole h_loan) %vh_sub %ℓ_s %ℓ %a_r %a %u_pl %hv_s
          [] Haddr_s Hsha
        ipureintro; exact ⟨List.mem_of_find?_eq_some hA, List.mem_of_getElem? hz, hl', hl_w, hS_s⟩
  | id id_r =>
    have hl' := hl_loan; rw [State.lookup_eq_root_valLookup, hr_eq] at hl'
    dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl'
    cases hg : Ω.get? id_r with
    | none => rw [hg] at hl'; cases hl'
    | some v_r =>
      rw [hg] at hl'; dsimp only [Option.bind] at hl'
      have hsuff : OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
            ∃ a_s w_s_llbc hw_s a_u, ⌜S ℓ_s = some (LLBC.Val.stripShrLoans w_s_llbc, hw_s)⌝ ∗ (L ℓ_s ↦addr a_s) ∗
              LLBC.Iris.HasShrHoleAddr (GF := GF) a_s (LLBC.Val.stripShrLoans w_s_llbc) (stripShrValHole vh_sub) a_u ∗
              (L ℓ ↦addr a_u) := by
        unfold OwnIntermNested
        iintro ⟨%edges, %hp, Henv, _, _, _⟩
        icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hg).1 $$ Henv with ⟨Hid_r, _⟩
        icases (OwnIdEntry_equiv (γt := γt) id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, _, _, Hvf_r⟩
        icases (OwnValLoanFrac.lookup_loanShr_sub_acc hl' hl_w) $$ Hvf_r with
          ⟨%a_s, %w_s_llbc, %hw_s, %u_llbc, %hu_u, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
           ⟨%hS_s', _, _, _, _, _, _⟩, #Haddr_s', #Hha_u, Hu, _⟩
        dsimp only [OwnShrPayload]
        icases Hu with ⟨%qk, %qo, %vin, %flin, _, #Haddr_ℓ, _⟩
        iexists a_s, w_s_llbc, hw_s, a_u
        isplitl []; · ipureintro; exact hS_s'
        iframe Haddr_s' Hha_u Haddr_ℓ
      icases ((BI.and_intro .rfl hsuff).trans BI.persistent_and_sep_mp) $$ Hst with
        ⟨Hst, %a_s, %w_s_llbc, %hw_s, %a_u, %hS_s', #Haddr_s', #Hha_u, #Haddr_ℓ⟩
      rw [hS_s] at hS_s'; injection hS_s' with hp; injection hp with hu_eq _
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_s Haddr_s' with %har_eq; subst har_eq
      ihave #Hha_u' : LLBC.Iris.HasShrHoleAddr (GF := GF) a_r u_pl (stripShrValHole vh_sub) a_u $$ []
      · rw [← hu_eq]; iexact Hha_u
      icases (LLBC.Iris.hasShrHoleAddr_agree (GF := GF)) $$ Hsha Hha_u' with %ha_eq; subst ha_eq
      iframe Hst Haddr_ℓ

private theorem toRuntimeRval_shrRes_nl (env : PL.Iris.VarEnv) (p : LLBCSharp.Place) (isRes : Bool) :
    LLBC.Iris.toRuntimeRval env
        (ofSymbolicRval (if isRes then .reservedBorrow p else .sharedBorrow p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).proj 0 := by
  cases isRes
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ofSymbolicRval (.sharedBorrow p) = LLBC.Rval.sharedBorrow (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeRval_sharedBorrow]
  · simp only [↓reduceIte]
    rw [show ofSymbolicRval (.reservedBorrow p) = LLBC.Rval.reservedBorrow (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeRval_reservedBorrow]

private theorem valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {inShr₁ inShr₂ : Bool} {v : LLBCSharp.Val} {u₁ u₂ : LLBC.Val} {hv₁ hv₂ : DataVal},
      v.canTakeImmBor = Bool.true →
      (if inShr₁ then ValMatchesLLBCShr L S ρ v u₁ hv₁ S_sym else ValMatchesLLBCOwn L S ρ v u₁ hv₁ S_sym) →
      (if inShr₂ then ValMatchesLLBCShr L S ρ v u₂ hv₂ S_sym else ValMatchesLLBCOwn L S ρ v u₂ hv₂ S_sym) →
      hv₁ = hv₂
  | inShr₁, inShr₂, .lit _, _, _, _, _, _, h₁, h₂ => by
    cases inShr₁ <;> cases inShr₂ <;> exact h₁.2.trans h₂.2.symm
  | inShr₁, inShr₂, .rawPtr _ _ _, _, _, _, _, _, h₁, h₂ => by
    cases inShr₁ <;> cases inShr₂ <;> exact h₁.2.trans h₂.2.symm
  | inShr₁, inShr₂, .sym σ _, _, _, hv₁, hv₂, _, h₁, h₂ => by
    have h₁' : ρ.lookup? (.sym σ) = some hv₁ := by cases inShr₁ <;> exact h₁.1
    have h₂' : ρ.lookup? (.sym σ) = some hv₂ := by cases inShr₂ <;> exact h₂.1
    exact Option.some.inj (h₁'.symm.trans h₂')
  | inShr₁, inShr₂, .symB σ _, _, _, hv₁, hv₂, _, h₁, h₂ => by
    have h₁' : ρ.lookup? (.sym σ) = some hv₁ := by
      cases inShr₁ <;> rcases h₁ with ⟨_, h₁', _⟩ <;> exact h₁'
    have h₂' : ρ.lookup? (.sym σ) = some hv₂ := by
      cases inShr₂ <;> rcases h₂ with ⟨_, h₂', _⟩ <;> exact h₂'
    exact Option.some.inj (h₁'.symm.trans h₂')
  | inShr₁, inShr₂, .left v₀ _, _, _, _, _, hcan, h₁, h₂ => by
    cases inShr₁ <;> cases inShr₂ <;>
      · rcases h₁ with ⟨_, _, _, _, _, rfl, hm₁⟩; rcases h₂ with ⟨_, _, _, _, _, rfl, hm₂⟩
        first
        | exact congrArg DataVal.inl (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.false) (v := v₀) hcan hm₁ hm₂)
        | exact congrArg DataVal.inl (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.true) (v := v₀) hcan hm₁ hm₂)
        | exact congrArg DataVal.inl (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.false) (v := v₀) hcan hm₁ hm₂)
        | exact congrArg DataVal.inl (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.true) (v := v₀) hcan hm₁ hm₂)
  | inShr₁, inShr₂, .right v₁ _, _, _, _, _, hcan, h₁, h₂ => by
    cases inShr₁ <;> cases inShr₂ <;>
      · rcases h₁ with ⟨_, _, _, _, _, rfl, hm₁⟩; rcases h₂ with ⟨_, _, _, _, _, rfl, hm₂⟩
        first
        | exact congrArg DataVal.inr (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.false) (v := v₁) hcan hm₁ hm₂)
        | exact congrArg DataVal.inr (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.true) (v := v₁) hcan hm₁ hm₂)
        | exact congrArg DataVal.inr (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.false) (v := v₁) hcan hm₁ hm₂)
        | exact congrArg DataVal.inr (valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.true) (v := v₁) hcan hm₁ hm₂)
  | inShr₁, inShr₂, .pair v₀ v₁, _, _, _, _, hcan, h₁, h₂ => by
    simp only [LLBCSharp.Val.canTakeImmBor, Bool.and_eq_true] at hcan
    cases inShr₁ <;> cases inShr₂ <;>
      · rcases h₁ with ⟨_, _, _, _, _, rfl, hm₁₀, hm₁₁⟩; rcases h₂ with ⟨_, _, _, _, _, rfl, hm₂₀, hm₂₁⟩
        first
        | rw [valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.false) hcan.1 hm₁₀ hm₂₀,
              valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.false) hcan.2 hm₁₁ hm₂₁]
        | rw [valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.true) hcan.1 hm₁₀ hm₂₀,
              valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.true) hcan.2 hm₁₁ hm₂₁]
        | rw [valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.false) hcan.1 hm₁₀ hm₂₀,
              valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.false) hcan.2 hm₁₁ hm₂₁]
        | rw [valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.true) hcan.1 hm₁₀ hm₂₀,
              valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.true) hcan.2 hm₁₁ hm₂₁]
  | inShr₁, inShr₂, .borrowShr ℓ₀ _, _, _, hv₁, hv₂, _, h₁, h₂
  | inShr₁, inShr₂, .borrowRes ℓ₀ _, _, _, hv₁, hv₂, _, h₁, h₂ => by
    obtain ⟨_, hs₁⟩ : ∃ u_s, S ℓ₀ = some (u_s, hv₁) := by cases inShr₁ <;> rcases h₁ with ⟨_, _, hs⟩ <;> exact ⟨_, hs⟩
    obtain ⟨_, hs₂⟩ : ∃ u_s, S ℓ₀ = some (u_s, hv₂) := by cases inShr₂ <;> rcases h₂ with ⟨_, _, hs⟩ <;> exact ⟨_, hs⟩
    rw [hs₁] at hs₂; exact (Prod.mk.inj (Option.some.inj hs₂)).2
  | inShr₁, inShr₂, .borrowMut _ v₀, _, _, _, _, hcan, h₁, h₂ => by
    cases inShr₁ <;> cases inShr₂ <;>
      · rcases h₁ with ⟨_, _, hm₁⟩; rcases h₂ with ⟨_, _, hm₂⟩
        first
        | exact valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.false) (v := v₀) hcan hm₁ hm₂
        | exact valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) (inShr₂ := Bool.true) (v := v₀) hcan hm₁ hm₂
        | exact valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.false) (v := v₀) hcan hm₁ hm₂
        | exact valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.true) (v := v₀) hcan hm₁ hm₂
  | inShr₁, inShr₂, .loanShr _ v₀, _, _, _, _, hcan, h₁, h₂ => by
    cases inShr₁ <;> cases inShr₂ <;>
      exact valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) (inShr₂ := Bool.true) (v := v₀) hcan h₁.2 h₂.2
  | _, _, .bot _, _, _, _, _, hcan, _, _ | _, _, .loanMut _ _, _, _, _, _, hcan, _, _
  | _, _, .ignored _, _, _, _, _, hcan, _, _ => by simp [LLBCSharp.Val.canTakeImmBor] at hcan

private theorem canTakeImmBor_stripLoans_nl :
    ∀ {v : LLBCSharp.Val}, v.canTakeImmBor = Bool.true →
      v.stripLoans.isBot = Bool.false ∧ ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ
  | .loanShr _ w, h => by
    simp only [LLBCSharp.Val.canTakeImmBor] at h
    simpa [LLBCSharp.Val.stripLoans] using canTakeImmBor_stripLoans_nl (v := w) h
  | .bot _, h | .loanMut _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp [LLBCSharp.Val.canTakeImmBor] at h
  | .lit _, _ | .rawPtr _ _ _, _ | .borrowShr _ _, _ | .sym _ _, _ | .symB _ _, _
  | .left _ _, _ | .right _ _, _ | .borrowMut _ _, _ | .pair _ _, _ => by
    simp [LLBCSharp.Val.stripLoans, LLBCSharp.Val.isBot]

theorem evalRval_shrBorrow_nested_sound {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ : LLBCSharp.EnvStateITree Eff} {Ω' : LLBCSharp.State} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v v' : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {isRes : Bool} {Φ : PL.Iris.RtVal → IProp GF}
    (hres : LLBCSharp.ResolvePlace S₀.Ω (if isRes then .mut else .imm) p h)
    (hlook : S₀.Ω.lookup h = some v) (hvalid : v.canTakeImmBor = Bool.true)
    (hloan : LLBCSharp.SharedLoanStepEnvI S₀ v v' ℓ) (hupd : S₀.Ω.update h v' = some Ω')
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (henv : EnvMatchesBMap bMap env)
    (hq_env : ∀ id w ℓ', S₀.Ω id = some w → w.containsBorrowShrRes ℓ' = Bool.true →
      qTargets ℓ' = none ∨ S₀.Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → S₀.Ω.containsLoan ℓ')
    (hno_kp : ∀ A ∈ S₀.Ω.abs, ∀ ℓ_kp σ_old τ_kp,
      LLBCSharp.AbsProj.keyPres ℓ_kp σ_old τ_kp ∈ A.projs → σ_old ∉ stateValSymBs S₀.Ω) :
    ⊢ OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext S₀.Ω S₀.ρ -∗
      EvalRvalContNested γt E uMap bMap ctx qTargets L_ext S_ext L S S_sym S₀.Ω S₀.Ω S₀.ρ
        (if isRes then .reservedBorrow p else .sharedBorrow p)
        (if isRes then .borrowRes ℓ v.ty else .borrowShr ℓ v.ty) Ω' S₀.ρ Φ -∗
      LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimeRval env (ofSymbolicRval (if isRes then .reservedBorrow p else .sharedBorrow p)))
        s E Φ := by
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hres
  have hstrip := canTakeImmBor_stripLoans_nl hvalid
  have hv_root_nb := ResolvePlace.root_isBot_false hres hlook hstrip.1 hid
  have hcl_of : ∀ {Ω₀ : LLBCSharp.State} {h₀ : LLBCSharp.Hole} {ℓ₀ w₀},
      Ω₀.lookup h₀ = some (.loanShr ℓ₀ w₀) → Ω₀.containsLoanShr ℓ₀ := fun hl =>
    (LLBCSharp.State.containsLoanShr_iff_anyValTree _ _).mpr
      (LLBCSharp.State.AnyValTree.of_lookup hl (by simp [LLBCSharp.Val.treeSum, LLBCSharp.fLoanShr]))
  have hΩ'_of : v' = v → Ω' = S₀.Ω := fun hv' => by
    subst hv'
    have := LLBCSharp.State.update_self_of_lookup_uniqueAbsIn (hall.uniqueAbsIn h) hlook
    rw [hupd] at this; exact Option.some.inj this
  iintro Hst HΦ
  icases OwnIntermNested.absAddrAgree $$ Hst with ⟨#Habs_addr, Hst⟩
  unfold OwnIntermNested
  icases Hst with ⟨%edges, ⟨%hpure_raw, %hedge⟩, Henv, Habs, Hpool, Hsb⟩
  have ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hchildTys, hremAbs⟩ := hpure_raw
  have hpure : OwnIntermPureEmptyNested L S S_sym fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ.vars := by
    simp only [List.append_nil] at c2 c3
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
  have ⟨_, hsb_nd, _, _, hls, hcov, hres_p, _, _, _, _, hval0, _, _, _⟩ := hpure
  have hval : ∀ ℓ₀ v_shr, S₀.Ω.findSharedLoanVal? ℓ₀ = some v_shr →
      ∃ u_pl hv_s, S ℓ₀ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S S₀.ρ.vars v_shr u_pl hv_s S_sym :=
    fun ℓ₀ v_shr hf => let ⟨u₀, hv₀, hs₀, _, hm₀⟩ := hval0 ℓ₀ v_shr hf; ⟨u₀, hv₀, hs₀, hm₀⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hid).1 $$ Henv with ⟨Hx, Hdel⟩
  ihave Hx' : (∃ bi v_llbc hv_root,
      ⌜bMap p.rootVar = some bi ∧ (v_root.isBot = Bool.false → S₀.ρ.vars.lookup? (.prog p.rootVar) = some hv_root)⌝ ∗
      ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) ∗
      OwnValLoanFrac γt L S S₀.ρ.vars (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root S_sym) $$ [Hx]
  · dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]; iexact Hx
  icases Hx' with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  icases ownValLoanFrac_valMatchesLLBC_peek_nl $$ Hv with ⟨Hv, %hm_root⟩
  have he_bi := henv.lookup hb
  obtain ⟨u_tr, hu, hm_v, hwp_v⟩ := translatePlace_of_valMatches
    (EnvStepRel.refl S₀.Ω) (fun _ => rfl) hall huniq hall huniq (fun _ _ => rfl) hval hres hlook
    hstrip.1 hstrip.2 hid (hρ_root hv_root_nb) hm_root
  have hwp : translateRvalITree S₀.Ω (if isRes then .reservedBorrow p else .sharedBorrow p) S₀.ρ =
      LeanDev.ITree.ITree.ret hu := by cases isRes <;> exact hwp_v
  have hacc := hasShrLoanAccM_of_pool (γt := γt) (GF := GF) (S_sym := S_sym) (bi := bi) (v_root := v_root) (dq := Iris.DFrac.own 1)
    (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True))
    hall huniq hls hcov hres_p hval
  ihave Hfin : ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac γt L S S₀.ρ.vars (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root S_sym -∗
      ([∗map] id ↦ w ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) S₀.Ω.env (.var p.rootVar),
        OwnIdEntry γt L S S_sym S₀.ρ.vars uMap bMap fracsEnv loanFracsEnv id w) -∗
      OwnAbsListNested γt E L S S_sym S₀.ρ ctx fracsAbsReq fracsAbsOut S₀.Ω.abs (edgesExtraOuts edges) (edgesExtraIns edges) -∗
      shrTokBag γt L S f_pool ls_pool -∗
      symRawShrBagOf γt S_sym (stateValSymBs S₀.Ω) -∗
      OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext S₀.Ω S₀.ρ $$ []
  · iintro Hpt Hv Hdel Habs Hpool Hsb
    ihave Hx : OwnIdEntry γt L S S_sym S₀.ρ.vars uMap bMap fracsEnv loanFracsEnv (.var p.rootVar) v_root $$ [Hpt Hv]
    · dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]
      iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      iframe Hpt Hv
    ihave Henv := (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hid).2 $$ [Hx Hdel]
    · iframe Hx Hdel
    unfold OwnIntermNested
    iexists edges
    isplitl []; · ipureintro; exact ⟨hpure_raw, hedge⟩
    · iframe Henv Habs Hpool Hsb
  rw [toRuntimeRval_shrRes_nl]
  iapply LLBC.Iris.ltwp_place_proj_zero
  iapply (ltwp_resolvePlaceM_cps hres hacc hid he_bi) $$ Hpt Hv [Hpool]
  · iframe Hpool
  iintro %a Hfocus
  iexists a; isplit; · ipureintro; rfl
  dsimp only [PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · have hv_lk : v_root.lookup (holeToValHole h) = some v := by
      have hl' := hlook; rw [State.lookup_eq_root_valLookup, hr_root] at hl'
      simpa [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hid] using hl'
    have hns_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
      rw [toLLBCValHole_insideSharedValue]; exact hns_vh
    rcases hloan with ⟨w, rfl, rfl⟩ | ⟨hnotloan, hfresh, rfl⟩
    · icases (OwnValLoanFrac.lookup_peek_nl hv_lk hns_vh) $$ Hv with
        ⟨%u_llbc, %_, %_, %_, ⟨%hlu, _⟩, Hu, Hrestore_v⟩
      ihave Hpeek_l : (∃ w_llbc, ⌜u_llbc = .loanShr (L ℓ) w_llbc⌝ ∗ OwnValLoanFrac γt L S S₀.ρ.vars _ _ (.loanShr ℓ w) u_llbc _ S_sym) $$ [Hu]
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%qk, %qo, %al, %vin, %flin, %hp, #Had, Hpay⟩
        iexists vin; isplitl []; · ipureintro; exact hp.2.1
        iexists qk, qo, al, vin, flin; iframe Had Hpay; ipureintro; exact hp
      icases Hpeek_l with ⟨%w_llbc, %hu_eq, Hu⟩; subst hu_eq
      ihave Hv := Hrestore_v $$ Hu
      imod (LLBC.Iris.llbcThread_sharedReservedBorrow_reuse (γt := γt) (E := E) isRes hlu hns_llbc) $$ Hha Hpt
        with ⟨%u_anon, Hpt, Hanon, _, #Hvc⟩
      ihave Hst := Hfin $$ Hpt Hv Hdel Habs Hpool Hsb
      rw [hΩ'_of rfl]
      have hm_v1 : S ℓ = some (u_tr, hu) := by split at hm_v <;> exact hm_v.1
      iapply LLBC.Iris.LUpd_intro
      iapply (evalRval_shrBorrow_reuse_finish_nested (hcl_of hlook) hm_v1 hwp) $$ Hst Hanon Hvc HΦ
    · have hfresh_Ω : S₀.Ω.FreshLoan ℓ := hfresh
      have hrel := LLBCSharp.StateRelCoreI.freshSharedLoan hlook hfresh_Ω hupd
        (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl) (hall.uniqueAbsIn h)
        (fun h' heq => LLBCSharp.ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl)) hvalid
      have huniq' : Ω'.UniqueLoanShr := hrel.preserves_uniqueLoanShr hall huniq
      have hfind_self : Ω'.findSharedLoanVal? ℓ = some v :=
        LLBCSharp.State.findSharedLoanVal?_of_lookup_loanShr (huniq' ℓ)
          (LLBCSharp.State.lookup_of_update hupd)
          (LLBCSharp.Hole.uniqueAbsIn_of_update hupd (hall.uniqueAbsIn h))
      have hroot_hole : S₀.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some v_root := by
        rw [hr_root]; exact hid
      obtain ⟨v_r', hv_upd, hΩ'_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_hole).mp hupd
      have hΩ'_eq : Ω' = S₀.Ω.set (.var p.rootVar) v_r' := by
        rw [hr_root] at hΩ'_pre
        change some (S₀.Ω.set (.var p.rootVar) v_r') = some Ω' at hΩ'_pre
        exact Option.some.inj hΩ'_pre.symm
      subst hΩ'_eq
      have hnot_vr : v_root.containsLoan ℓ = Bool.false := by
        cases hc : v_root.containsLoan ℓ with | false => rfl | true =>
          exact False.elim (hfresh_Ω (.inl ⟨.var p.rootVar, v_root, hid, hc⟩))
      have hno_br_st : ¬ S₀.Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan_nl hfresh_Ω
      icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes (by
        rw [valContainsBorrowShrRes_eq]
        cases hcb : v_root.containsBorrowShrRes ℓ with | false => rfl | true =>
          exact False.elim (hno_br_st (.inl ⟨.var p.rootVar, v_root, hid, hcb⟩))))).trans
        BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfr_r⟩
      icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr (by
        cases hcl : v_root.containsLoanShr ℓ with | false => rfl | true =>
          exact False.elim (hfresh_Ω (.inl ⟨.var p.rootVar, v_root, hid,
            LLBCSharp.Val.containsLoan_of_containsLoanShr hcl⟩))))).trans
        BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfl_r⟩
      icases (OwnValLoanFrac.lookup_peek_nl hv_lk hns_vh) $$ Hv with
        ⟨%u_llbc, %hu_lk, %_, %_, ⟨%hlu, %hhl_lk⟩, Hu, Hrestore_v⟩
      icases ownValLoanFrac_valMatchesLLBC_peek_nl $$ Hu with ⟨Hu, %hm_v_lk⟩
      have hhu_eq := valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.false) hvalid hm_v_lk hm_v
      subst hhu_eq
      ihave Hv := Hrestore_v $$ Hu
      have hlin_root : valSymBLinear v_root = Bool.true := by
        dsimp only [valSymBLinear]; rw [decide_eq_true_eq]
        have hperm_sb : (stateValSymBs S₀.Ω).Perm
            (valAllSymBs v_root ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) S₀.Ω.env (.var p.rootVar)) ++
              S₀.Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs)) := by
          dsimp only [stateValSymBs]
          simpa only [List.append_assoc] using List.Perm.append_right _ (stateEnvSymBs_delete hid)
        exact (List.nodup_append.mp (hsb_nd.perm hperm_sb)).1
      imod (llbcThread_sharedReservedBorrow_hole_sym (γt := γt) (E := E) isRes
          hlin_root hv_lk hv_upd hns_vh hnot_vr) $$ Hha Hpt Hv with
        ⟨%ℓ_pl, %u_anon, %u_own, %u_shr, %v_llbc'', %δ, %hu_v, %S_sym',
          ⟨%_, %_, %_, %hhl_v, %hrel_sym⟩, Hpt'', Hanon, #Haddr_pl, #Hvc, Hshr_δ, Hv'⟩
      rw [hhl_lk] at hhl_v; cases hhl_v
      let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_shr.stripShrLoans, hu_lk))
      have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
      have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
      have hS_ℓ : S' ℓ = some (u_shr.stripShrLoans, hu_lk) := ShrCtx.put_self ..
      have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
      have hL'_fresh : ∀ ℓ', S₀.Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh_Ω (he ▸ hc))
      have hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ S₀.Ω.containsLoanShr ℓ' :=
        fun ℓ' hc => hq_env (.var p.rootVar) v_root ℓ' hid (val_lookup_containsBorrowShrRes_nl hv_lk hc)
      have hloc_var : idRtLoc? uMap bMap (.var p.rootVar) = some (.block bi) := by simp [idRtLoc?, hb]
      ihave Hopt' : optPointsToLoc γt (idRtLoc? uMap bMap (.var p.rootVar)) v_llbc'' $$ [Hpt'']
      · rw [hloc_var]; dsimp only [optPointsToLoc]; iexact Hpt''
      have hno_kp_v : ∀ A ∈ S₀.Ω.abs, ∀ ℓ_kp σ_old τ_kp,
          LLBCSharp.AbsProj.keyPres ℓ_kp σ_old τ_kp ∈ A.projs → σ_old ∉ valAllSymBs v := by
        intro A hA ℓ_kp σ_old τ_kp hkp hmem
        apply hno_kp A hA ℓ_kp σ_old τ_kp hkp
        have hc_root : valContainsSymB σ_old v_root = Bool.true :=
          valContainsSymB_of_lookup hv_lk (mem_valAllSymBs_iff.mp hmem)
        dsimp only [stateValSymBs]
        exact List.mem_append_left _ ((stateEnvSymBs_delete hid).mem_iff.mpr
          (List.mem_append_left _ (mem_valAllSymBs_iff.mpr hc_root)))
      ihave Hst' := (OwnIntermNested.reassemble_mint_env (γt := γt) (S_sym := S_sym) (S_sym' := S_sym') (inShr := Bool.false)
        hall hpure hchildTys hremAbs hid hv_lk hv_upd hfresh_Ω hvalid huniq huniq'
        hq_v hL_ext_dom hL_ℓ hL_ne hS_ℓ hS_ne
        (shareSymRel_shrSpineOK hrel_sym)
        (fun σ hnot => shareSymRel_not_mem_eq hrel_sym (fun hm => hnot (mem_valAllSymBs_iff.mpr (valContainsSymB_of_lookup hv_lk (mem_valAllSymBs_iff.mp hm)))))
        hfr_r hfl_r hfind_self hm_v_lk
        (fun _ _ => by simp [hloc_var]) (by rw [hloc_var]; intro hh; cases hh)
        (fun _ => hρ_root hv_root_nb)
        (fun _ _ => OwnAbsListNested.of_shareSymRel hrel_sym hno_kp_v)) $$
        [] Haddr_pl Hshr_δ Hopt' Hv' Hdel [Habs] Hpool Hsb
      · iintro Hsb_in; iapply (symRawShrBagOf_of_shareSymRel_nl hrel_sym) $$ Hsb_in
      · iexists edges; isplitl []; · ipureintro; exact hedge
        · iexact Habs
      have hcl' : (S₀.Ω.set (.var p.rootVar) v_r').containsLoanShr ℓ :=
        hcl_of (LLBCSharp.State.lookup_of_update hupd)
      iapply LLBC.Iris.LUpd_intro
      iapply (evalRval_shrBorrow_reuse_finish_nested hcl' hS_ℓ hwp hL'_fresh
        (fun σ hnv => shareSymRel_not_mem_eq hrel_sym fun hm =>
          hnv (EnvStateITree.containsValsSym_of_lookup hlook
            (valContainsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hm))))) $$ Hst' [Hanon] [] HΦ
      · rw [hL_ℓ]; iexact Hanon
      · rw [hL_ℓ]; iexact Hvc
  · cases atLoan with
    | true =>
      obtain ⟨rfl, rfl⟩ := hh_eq
      rw [hl_loan] at hlook; cases hlook
      rcases hloan with ⟨w, heq, rfl⟩ | ⟨hnotloan, _, _⟩
      · cases heq
        icases (LLBC.Iris.hasShrHoleAddr_agree (GF := GF)) $$ Hsha [] with %ha
        · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
        subst ha
        icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool, _⟩
        imod (LLBC.Iris.llbcThread_alloc_borrowShrRes (γt := γt) (E := E) isRes) $$ Haddr_s with ⟨%u_anon, Hanon, #Hvc⟩
        ihave Hst := Hfin $$ Hpt Hv Hdel Habs Hpool Hsb
        rw [hΩ'_of rfl]
        have hm_v1 : S ℓ = some (u_tr, hu) := by split at hm_v <;> exact hm_v.1
        iapply LLBC.Iris.LUpd_intro
        iapply (evalRval_shrBorrow_reuse_finish_nested (hcl_of hl_loan) hm_v1 hwp) $$ Hst Hanon Hvc HΦ
      · exact absurd rfl (hnotloan ℓ_s w_s)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
      have hl_w : w_s.lookup vh_sub = some v := by
        rw [← lookup_step_loanShr_appendM_nl hl_loan, ← hh_eq]; exact hlook
      icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool, _⟩
      ihave Hst := Hfin $$ Hpt Hv Hdel Habs Hpool Hsb
      rcases hloan with ⟨w, rfl, rfl⟩ | ⟨hnotloan, hfresh, rfl⟩
      · icases OwnIntermNested.peek_nested_loanShr_addr_of_hole_nl hl_loan hl_w hS_s $$
          Haddr_s Hsha Hst with ⟨Hst, #Haddr⟩
        imod (LLBC.Iris.llbcThread_alloc_borrowShrRes (γt := γt) (E := E) isRes) $$ Haddr with ⟨%u_anon, Hanon, #Hvc⟩
        rw [hΩ'_of rfl]
        have hm_v1 : S ℓ = some (u_tr, hu) := by split at hm_v <;> exact hm_v.1
        iapply LLBC.Iris.LUpd_intro
        iapply (evalRval_shrBorrow_reuse_finish_nested (hcl_of hlook) hm_v1 hwp) $$ Hst Hanon Hvc HΦ
      · have hfresh_Ω : S₀.Ω.FreshLoan ℓ := hfresh
        have hrel := LLBCSharp.StateRelCoreI.freshSharedLoan hlook hfresh_Ω hupd
          (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl) (hall.uniqueAbsIn h)
          (fun h' heq => LLBCSharp.ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
            (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl)) hvalid
        have huniq' : Ω'.UniqueLoanShr := hrel.preserves_uniqueLoanShr hall huniq
        have hfind_self : Ω'.findSharedLoanVal? ℓ = some v :=
          LLBCSharp.State.findSharedLoanVal?_of_lookup_loanShr (huniq' ℓ)
            (LLBCSharp.State.lookup_of_update hupd)
            (LLBCSharp.Hole.uniqueAbsIn_of_update hupd (hall.uniqueAbsIn h))
        have hfind_s : S₀.Ω.findSharedLoanVal? ℓ_s = some w_s :=
          State.findSharedLoanVal?_of_lookup (huniq ℓ_s) hl_loan (hall.uniqueAbsIn h_loan)
            (by simp [LLBCSharp.Val.findSharedLoan?])
        have hq_v_shr : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → S₀.Ω.containsLoanShr ℓ' :=
          fun ℓ' hc => hshr_bor ℓ_s w_s ℓ' hfind_s (val_lookup_containsBorrowShrRes_nl hl_w hc)
        have hcl' : Ω'.containsLoanShr ℓ := hcl_of (LLBCSharp.State.lookup_of_update hupd)
        have hh_root : h.root = h_loan.root := by
          have haux : ∀ r : LLBCSharp.ValHole, ((h_loan.step .loanShr).append r).root = h_loan.root := by
            intro r; induction r <;> simp [LLBCSharp.Hole.append, LLBCSharp.Hole.root, *]
          rw [hh_eq, haux]
        have hh_vh : holeToValHole h = ((holeToValHole h_loan).step .loanShr).append vh_sub := by
          have haux : ∀ r : LLBCSharp.ValHole,
              holeToValHole ((h_loan.step .loanShr).append r) =
                ((holeToValHole h_loan).step .loanShr).append r := by
            intro r; induction r <;> simp [LLBCSharp.Hole.append, holeToValHole, LLBCSharp.ValHole.append, *]
          rw [hh_eq, haux]
        cases hr_loan : h_loan.root with
        | id id_r =>
          have hl_ln := hl_loan; rw [State.lookup_eq_root_valLookup, hr_loan] at hl_ln
          dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl_ln
          cases hg_r : S₀.Ω.get? id_r with
          | none => rw [hg_r] at hl_ln; cases hl_ln
          | some v_r =>
            rw [hg_r] at hl_ln; dsimp only [Option.bind] at hl_ln
            have hlk_vr : v_r.lookup (((holeToValHole h_loan).step .loanShr).append vh_sub) = some v := by
              rw [val_lookup_append (u := w_s) (by simp [LLBCSharp.Val.lookup, hl_ln]), hl_w]
            have hroot_h : S₀.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some v_r := by
              rw [hh_root, hr_loan]; exact hg_r
            obtain ⟨v_r', hvu_vr, hΩ'_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_h).mp hupd
            rw [hh_vh] at hvu_vr
            have hΩ'_eq : Ω' = S₀.Ω.set id_r v_r' := by
              rw [hh_root, hr_loan] at hΩ'_pre
              change some (S₀.Ω.set id_r v_r') = some Ω' at hΩ'_pre
              exact Option.some.inj hΩ'_pre.symm
            subst hΩ'_eq
            imod (OwnIntermNested.mint_loanShr_env hall hg_r hl_ln hl_w hlk_vr hvu_vr hfresh_Ω hvalid
              huniq huniq' (fun ℓ' hc => .inr (hq_v_shr ℓ' hc)) hL_ext_dom hfind_self hS_s hmw) $$
              Haddr_s Hsha Hst with
              ⟨%L', %S', %loanFracsEnv', %f_pool', %ls_pool', %u_sub, %hu_v,
                ⟨%hL'_fresh, %hul_sub, %hhl_sub, %hS_ℓ⟩, #Haddr_pl, Hst'⟩
            obtain ⟨u_sub', hu_s, hul_s, hhl_s, hm_v_sub⟩ := ValMatchesLLBCShr.lookup hl_w hmw
            rw [hul_sub] at hul_s; cases hul_s; rw [hhl_sub] at hhl_s; cases hhl_s
            have hhu_eq := valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) hvalid hm_v_sub hm_v
            subst hhu_eq
            imod (LLBC.Iris.llbcThread_alloc_borrowShrRes (γt := γt) (E := E) isRes) $$ Haddr_pl with ⟨%u_anon, Hanon, #Hvc⟩
            iapply LLBC.Iris.LUpd_intro
            iapply (evalRval_shrBorrow_reuse_finish_nested hcl' hS_ℓ hwp hL'_fresh) $$ Hst' Hanon Hvc HΦ
        | abs absId idx =>
          have hl_ln := hl_loan; rw [State.lookup_eq_root_valLookup, hr_loan] at hl_ln
          dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl_ln
          cases hA : S₀.Ω.findAbs? absId with
          | none => rw [hA] at hl_ln; cases hl_ln
          | some A =>
            rw [hA] at hl_ln; dsimp only [Option.bind] at hl_ln
            cases hidx : A.vals[idx]? with
            | none => rw [hidx] at hl_ln; cases hl_ln
            | some z_r =>
              rw [hidx] at hl_ln; dsimp only [Option.bind] at hl_ln
              have hA_find : S₀.Ω.abs.find? (fun B => B.absId == absId) = some A := by
                simpa [LLBCSharp.State.findAbs?] using hA
              have hA_beq := List.find?_some hA_find
              have hA_id : A.absId = absId := beq_iff_eq.mp hA_beq
              subst hA_id
              have hlk_zr : z_r.lookup (((holeToValHole h_loan).step .loanShr).append vh_sub) = some v := by
                rw [val_lookup_append (u := w_s) (by simp [LLBCSharp.Val.lookup, hl_ln]), hl_w]
              have hroot_h : S₀.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some z_r := by
                rw [hh_root, hr_loan]; simp [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hA, hidx]
              obtain ⟨z_r', hvu_zr, hΩ'_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_h).mp hupd
              rw [hh_vh] at hvu_zr
              obtain ⟨hlt_idx, _⟩ := List.getElem?_eq_some_iff.mp hidx
              have hΩ'_eq : Ω' = S₀.Ω.updateAbsVals A.absId (A.vals.set idx z_r') := by
                rw [hh_root, hr_loan] at hΩ'_pre
                simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.update, hA, hlt_idx, ↓reduceIte] at hΩ'_pre
                exact Option.some.inj hΩ'_pre.symm
              subst hΩ'_eq
              obtain ⟨u_sub, hu_s, hul_sub, hhl_sub, hm_v_sub⟩ := ValMatchesLLBCShr.lookup hl_w hmw
              have hhu_eq := valMatchesLLBCAt_data_unique_of_canTakeImmBor_nl (inShr₁ := Bool.true) hvalid hm_v_sub hm_v
              subst hhu_eq
              ihave Hmint := (OwnIntermNested.mint_loanShr_abs hall hA hidx hl_ln hl_w hlk_zr hvu_zr hfresh_Ω hvalid
                huniq huniq' hq_v_shr hL_ext_dom hfind_self hS_s hmw hul_sub hhl_sub hm_v_sub) $$
                Haddr_s Hsha Hst
              ihave Hmint_lup : LLBC.Iris.LUpd γt E _ $$ [Hmint]
              · iapply LLBC.Iris.fupd_LUpd $$ Hmint
              imod Hmint_lup with
                ⟨%L', %S', %fracsAbsReq', %f_pool', %ls_pool', ⟨%hL'_fresh, %hS_ℓ⟩, #Haddr_pl, Hst'⟩
              imod (LLBC.Iris.llbcThread_alloc_borrowShrRes (γt := γt) (E := E) isRes) $$ Haddr_pl with ⟨%u_anon, Hanon, #Hvc⟩
              iapply LLBC.Iris.LUpd_intro
              iapply (evalRval_shrBorrow_reuse_finish_nested hcl' hS_ℓ hwp hL'_fresh) $$ Hst' Hanon Hvc HΦ

theorem evalRval_nested_sound {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvStateITree Eff}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} {Φ : PL.Iris.RtVal → IProp GF}
    (heval : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω) (hwf : S₀.SemWF)
    (henv : EnvMatchesBMap bMap env)
    (hq_bor : ∀ ℓ q, qTargets ℓ = some q → S₀.Ω.containsBorrowShrRes ℓ)
    (hq_env : ∀ id w ℓ', S₀.Ω id = some w → w.containsBorrowShrRes ℓ' = Bool.true →
      qTargets ℓ' = none ∨ S₀.Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₀.Ω.containsLoan ℓ)
    (hno_kp : ∀ A ∈ S₀.Ω.abs, ∀ ℓ_kp σ_old τ_kp,
      LLBCSharp.AbsProj.keyPres ℓ_kp σ_old τ_kp ∈ A.projs → σ_old ∉ stateValSymBs S₀.Ω) :
    ⊢ OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext S₀.Ω S₀.ρ -∗
      EvalRvalContNested γt E uMap bMap ctx qTargets L_ext S_ext L S S_sym S₀.Ω S₀.Ω S₀.ρ rv v S₁.Ω S₁.ρ Φ -∗
      LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimeRval env (ofSymbolicRval rv)) s E Φ := by
  cases heval with
  | sharedBorrow hres hlook hvalid hloan hupd _ =>
    exact evalRval_shrBorrow_nested_sound (isRes := Bool.false) hres hlook hvalid hloan hupd
      hall huniq hshr_bor henv hq_env hL_ext_dom hno_kp
  | reservedBorrow hres hlook hvalid hloan hupd =>
    exact evalRval_shrBorrow_nested_sound (isRes := Bool.true) hres hlook hvalid hloan hupd
      hall huniq hshr_bor henv hq_env hL_ext_dom hno_kp
  | op h =>
    exact evalRval_ops_nested_sound (.op h) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | mutBorrow hr hl hc hfr hu hsz hty =>
    exact evalRval_ops_nested_sound (.mutBorrow (m := m) hr hl hc hfr hu hsz hty)
      (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | unOpNeg h =>
    exact evalRval_ops_nested_sound (.unOpNeg h) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | unOpNot h =>
    exact evalRval_ops_nested_sound (.unOpNot h) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | unOpNegSym h0 h1 h2 =>
    exact evalRval_ops_nested_sound (.unOpNegSym h0 h1 h2) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | unOpNotSym h0 h1 h2 =>
    exact evalRval_ops_nested_sound (.unOpNotSym h0 h1 h2) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | binOpAdd h0 h1 =>
    exact evalRval_ops_nested_sound (.binOpAdd h0 h1) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | binOpSub h0 h1 =>
    exact evalRval_ops_nested_sound (.binOpSub h0 h1) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | binOpMul h0 h1 =>
    exact evalRval_ops_nested_sound (.binOpMul h0 h1) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | binOpLe h0 h1 =>
    exact evalRval_ops_nested_sound (.binOpLe h0 h1) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | binOpEq h0 h1 =>
    exact evalRval_ops_nested_sound (.binOpEq h0 h1) (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | binOpArithSym h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact evalRval_ops_nested_sound (.binOpArithSym h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
      (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom
  | binOpCmpSym h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact evalRval_ops_nested_sound (.binOpCmpSym h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
      (fun p => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom

end NestedEvalRvalShr

/-! ## Section 4: `stmt_assign_nested_sound` -/

section NestedStmtAssign

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
variable {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem OwnStateNested.keep_pure_dom_nl
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜(∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ) ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ)⌝ := by
  have h : OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜(∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ) ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ)⌝ := by
    unfold OwnStateNested; iintro ⟨%edges, %hp, _⟩; ipureintro
    rcases hp with ⟨⟨_, _, _, _, _, _, _, _, _, hqt, _, _, _, hL_ext, _, _, _⟩, _⟩
    exact ⟨fun ℓ q hq => (hqt ℓ q hq).1, fun ℓ ℓ_pl hL => (hL_ext ℓ ℓ_pl hL).1⟩
  exact (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp

private theorem valMatchesLLBCShr_valLiveAgree_nl {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {dv : DataVal},
      ValMatchesLLBCShr L S ρ v u_llbc dv S_sym → ValLiveAgreeData v dv dv
  | .lit _, _, _, _ => .lit _ _
  | .rawPtr _ _ _, _, _, _ => .rawPtr _ _ _ _
  | .bot _, _, _, _ => .bot _ _ _
  | .ignored _, _, _, _ => .ignored _ _ _
  | .loanMut _ _, _, _, _ => .loanMut _ _ _ _
  | .sym _ _, _, _, _ => .sym _ _ _
  | .symB _ _, _, _, _ => .symB _ _ _
  | .borrowShr _ _, _, _, _ => .borrowShr _ _ _
  | .borrowRes _ _, _, _, _ => .borrowRes _ _ _
  | .pair _ _, _, _, ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩ =>
    .pair (valMatchesLLBCShr_valLiveAgree_nl hm₀) (valMatchesLLBCShr_valLiveAgree_nl hm₁)
  | .left _ τ₁, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .left τ₁ (valMatchesLLBCShr_valLiveAgree_nl hm₀)
  | .right _ τ₀, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .right τ₀ (valMatchesLLBCShr_valLiveAgree_nl hm₀)
  | .borrowMut ℓ _, _, _, ⟨_, _, hm₀⟩ => .borrowMut ℓ (valMatchesLLBCShr_valLiveAgree_nl hm₀)
  | .loanShr ℓ _, _, _, ⟨_, hm₀⟩ => .loanShr ℓ (valMatchesLLBCShr_valLiveAgree_nl hm₀)

private theorem valMatchesLLBC_valLiveAgree_nl {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {dv : DataVal},
      ValMatchesLLBCOwn L S ρ v u_llbc dv S_sym → ValLiveAgreeData v dv dv
  | .lit _, _, _, _ => .lit _ _
  | .rawPtr _ _ _, _, _, _ => .rawPtr _ _ _ _
  | .bot _, _, _, _ => .bot _ _ _
  | .ignored _, _, _, _ => .ignored _ _ _
  | .loanMut _ _, _, _, _ => .loanMut _ _ _ _
  | .sym _ _, _, _, _ => .sym _ _ _
  | .symB _ _, _, _, _ => .symB _ _ _
  | .borrowShr _ _, _, _, _ => .borrowShr _ _ _
  | .borrowRes _ _, _, _, _ => .borrowRes _ _ _
  | .pair _ _, _, _, ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩ =>
    .pair (valMatchesLLBC_valLiveAgree_nl hm₀) (valMatchesLLBC_valLiveAgree_nl hm₁)
  | .left _ τ₁, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .left τ₁ (valMatchesLLBC_valLiveAgree_nl hm₀)
  | .right _ τ₀, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .right τ₀ (valMatchesLLBC_valLiveAgree_nl hm₀)
  | .borrowMut ℓ _, _, _, ⟨_, _, hm₀⟩ => .borrowMut ℓ (valMatchesLLBC_valLiveAgree_nl hm₀)
  | .loanShr ℓ _, _, _, ⟨_, hm₀⟩ => .loanShr ℓ (valMatchesLLBCShr_valLiveAgree_nl hm₀)

private theorem ownValFrac_valLiveAgree_nl {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    (v : LLBCSharp.Val) (f : FracMap) (v_llbc : LLBC.Val) (dv : DataVal) :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc dv S_sym ⊢
      ⌜ValLiveAgreeData v dv dv⌝ ∗ OwnValFrac (GF := GF) γt L S ρ f v v_llbc dv S_sym := by
  iintro H
  ihave %hm := OwnValFrac.valMatchesLLBC $$ H
  isplitl []; · ipureintro; exact valMatchesLLBC_valLiveAgree_nl hm
  · iexact H

private theorem valMatchesLLBCShr_bindValSymsData_agree_nl {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {dv : DataVal} (ρ' : DataEnv),
      ValMatchesLLBCShr L S ρ v u_llbc dv S_sym →
      (∀ σ, σ ∈ v.allSyms → (bindValSymsData v dv ρ').lookup? (.sym σ) = ρ.lookup? (.sym σ)) ∧
      (∀ y : VarKey, (∀ σ, σ ∈ v.allSyms → y ≠ .sym σ) → (bindValSymsData v dv ρ').lookup? y = ρ'.lookup? y)
  | .lit _, _, _, ρ', _ | .rawPtr _ _ _, _, _, ρ', _ | .bot _, _, _, ρ', _
  | .ignored _, _, _, ρ', _ | .loanMut _ _, _, _, ρ', _ | .borrowShr _ _, _, _, ρ', _
  | .borrowRes _ _, _, _, ρ', _ =>
    ⟨fun _ h => by simp [LLBCSharp.Val.allSyms] at h, fun _ _ => rfl⟩
  | .sym σ' _, _, _, ρ', hm => by
    refine ⟨fun σ h => ?_, fun y hy => ?_⟩
    · simp only [LLBCSharp.Val.allSyms, List.mem_singleton] at h; subst h
      simp [bindValSymsData, DataEnv.lookup?_set, hm.1]
    · have hne : y ≠ .sym σ' := hy σ' (by simp [LLBCSharp.Val.allSyms])
      simp [bindValSymsData, DataEnv.lookup?_set, hne]
  | .symB σ' _, _, _, ρ', hm => by
    rcases hm with ⟨_, hρ, _⟩
    refine ⟨fun σ h => ?_, fun y hy => ?_⟩
    · simp only [LLBCSharp.Val.allSyms, List.mem_singleton] at h; subst h
      simp [bindValSymsData, DataEnv.lookup?_set, hρ]
    · have hne : y ≠ .sym σ' := hy σ' (by simp [LLBCSharp.Val.allSyms])
      simp [bindValSymsData, DataEnv.lookup?_set, hne]
  | .pair v₀ v₁, _, _, ρ', ⟨_, _, dv₀, dv₁, _, rfl, hm₀, hm₁⟩ => by
    have ih₀ := valMatchesLLBCShr_bindValSymsData_agree_nl ρ' hm₀
    have ih₁ := valMatchesLLBCShr_bindValSymsData_agree_nl (bindValSymsData v₀ dv₀ ρ') hm₁
    refine ⟨fun σ h => ?_, fun y hy => ?_⟩
    · simp only [bindValSymsData]
      by_cases h₁ : σ ∈ v₁.allSyms
      · exact ih₁.1 σ h₁
      · rw [ih₁.2 (.sym σ) (fun σ' hs he => h₁ (by injection he with h; subst h; exact hs))]
        simp only [LLBCSharp.Val.allSyms, List.mem_append] at h
        exact ih₀.1 σ (h.resolve_right h₁)
    · simp only [bindValSymsData]
      rw [ih₁.2 y (fun σ hs => hy σ (by simp [LLBCSharp.Val.allSyms, hs])),
          ih₀.2 y (fun σ hs => hy σ (by simp [LLBCSharp.Val.allSyms, hs]))]
  | .left v _, _, _, ρ', ⟨_, _, dv₀, _, _, rfl, hm₀⟩ =>
    @valMatchesLLBCShr_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀
  | .right v _, _, _, ρ', ⟨_, _, dv₀, _, _, rfl, hm₀⟩ =>
    @valMatchesLLBCShr_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀
  | .borrowMut _ v, _, _, ρ', ⟨_, _, hm₀⟩ =>
    @valMatchesLLBCShr_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀
  | .loanShr _ v, _, _, ρ', ⟨_, hm₀⟩ =>
    @valMatchesLLBCShr_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀

private theorem valMatchesLLBC_bindValSymsData_agree_nl {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {dv : DataVal} (ρ' : DataEnv),
      ValMatchesLLBCOwn L S ρ v u_llbc dv S_sym →
      (∀ σ, σ ∈ v.allSyms → (bindValSymsData v dv ρ').lookup? (.sym σ) = ρ.lookup? (.sym σ)) ∧
      (∀ y : VarKey, (∀ σ, σ ∈ v.allSyms → y ≠ .sym σ) → (bindValSymsData v dv ρ').lookup? y = ρ'.lookup? y)
  | .lit _, _, _, ρ', _ | .rawPtr _ _ _, _, _, ρ', _ | .bot _, _, _, ρ', _
  | .ignored _, _, _, ρ', _ | .loanMut _ _, _, _, ρ', _ | .borrowShr _ _, _, _, ρ', _
  | .borrowRes _ _, _, _, ρ', _ =>
    ⟨fun _ h => by simp [LLBCSharp.Val.allSyms] at h, fun _ _ => rfl⟩
  | .sym σ' _, _, _, ρ', hm => by
    refine ⟨fun σ h => ?_, fun y hy => ?_⟩
    · simp only [LLBCSharp.Val.allSyms, List.mem_singleton] at h; subst h
      simp [bindValSymsData, DataEnv.lookup?_set, hm.1]
    · have hne : y ≠ .sym σ' := hy σ' (by simp [LLBCSharp.Val.allSyms])
      simp [bindValSymsData, DataEnv.lookup?_set, hne]
  | .symB σ' _, _, _, ρ', hm => by
    rcases hm with ⟨_, hρ, _⟩
    refine ⟨fun σ h => ?_, fun y hy => ?_⟩
    · simp only [LLBCSharp.Val.allSyms, List.mem_singleton] at h; subst h
      simp [bindValSymsData, DataEnv.lookup?_set, hρ]
    · have hne : y ≠ .sym σ' := hy σ' (by simp [LLBCSharp.Val.allSyms])
      simp [bindValSymsData, DataEnv.lookup?_set, hne]
  | .pair v₀ v₁, _, _, ρ', ⟨_, _, dv₀, dv₁, _, rfl, hm₀, hm₁⟩ => by
    have ih₀ := valMatchesLLBC_bindValSymsData_agree_nl ρ' hm₀
    have ih₁ := valMatchesLLBC_bindValSymsData_agree_nl (bindValSymsData v₀ dv₀ ρ') hm₁
    refine ⟨fun σ h => ?_, fun y hy => ?_⟩
    · simp only [bindValSymsData]
      by_cases h₁ : σ ∈ v₁.allSyms
      · exact ih₁.1 σ h₁
      · rw [ih₁.2 (.sym σ) (fun σ' hs he => h₁ (by injection he with h; subst h; exact hs))]
        simp only [LLBCSharp.Val.allSyms, List.mem_append] at h
        exact ih₀.1 σ (h.resolve_right h₁)
    · simp only [bindValSymsData]
      rw [ih₁.2 y (fun σ hs => hy σ (by simp [LLBCSharp.Val.allSyms, hs])),
          ih₀.2 y (fun σ hs => hy σ (by simp [LLBCSharp.Val.allSyms, hs]))]
  | .left v _, _, _, ρ', ⟨_, _, dv₀, _, _, rfl, hm₀⟩ =>
    @valMatchesLLBC_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀
  | .right v _, _, _, ρ', ⟨_, _, dv₀, _, _, rfl, hm₀⟩ =>
    @valMatchesLLBC_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀
  | .borrowMut _ v, _, _, ρ', ⟨_, _, hm₀⟩ =>
    @valMatchesLLBC_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀
  | .loanShr _ v, _, _, ρ', ⟨_, hm₀⟩ =>
    @valMatchesLLBCShr_bindValSymsData_agree_nl L S S_sym ρ v _ _ ρ' hm₀

private theorem ownValFrac_bindValSymsData_agree_nl {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    (v : LLBCSharp.Val) (f : FracMap) (v_llbc : LLBC.Val) (dv : DataVal) (ρ' : DataEnv) :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc dv S_sym ⊢
      ⌜(∀ σ, σ ∈ v.allSyms →
            (bindValSymsData v dv ρ').lookup? (.sym σ) = ρ.lookup? (.sym σ)) ∧
       (∀ y : VarKey, (∀ σ, σ ∈ v.allSyms → y ≠ .sym σ) →
            (bindValSymsData v dv ρ').lookup? y = ρ'.lookup? y)⌝ ∗
        OwnValFrac (GF := GF) γt L S ρ f v v_llbc dv S_sym := by
  iintro H
  ihave %hm := OwnValFrac.valMatchesLLBC $$ H
  isplitl []; · ipureintro; exact valMatchesLLBC_bindValSymsData_agree_nl ρ' hm
  · iexact H

private theorem valMatchesLLBCShr_containsSym_lookup?_nl {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {dv : DataVal},
      ValMatchesLLBCShr L S ρ v u_llbc dv S_sym →
      ∀ σ, v.containsSym σ = Bool.true → ∃ dv_s, ρ.lookup? (.sym σ) = some dv_s
  | .lit _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .rawPtr _ _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .bot _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .ignored _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .loanMut _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .borrowShr _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .borrowRes _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .sym σ' _, _, dv, hm, σ, h => by
    simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at h; subst h; exact ⟨dv, hm.1⟩
  | .symB σ' _, _, dv, hm, σ, h => by
    rcases hm with ⟨_, hρ, _⟩
    simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at h; subst h; exact ⟨dv, hρ⟩
  | .pair v₀ v₁, _, _, ⟨_, _, _, _, _, _, hm₀, hm₁⟩, σ, h => by
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at h
    exact h.elim (valMatchesLLBCShr_containsSym_lookup?_nl hm₀ σ)
      (valMatchesLLBCShr_containsSym_lookup?_nl hm₁ σ)
  | .left v _, _, _, ⟨_, _, _, _, _, _, hm₀⟩, σ, h =>
    valMatchesLLBCShr_containsSym_lookup?_nl hm₀ σ h
  | .right v _, _, _, ⟨_, _, _, _, _, _, hm₀⟩, σ, h =>
    valMatchesLLBCShr_containsSym_lookup?_nl hm₀ σ h
  | .borrowMut _ v, _, _, ⟨_, _, hm₀⟩, σ, h =>
    valMatchesLLBCShr_containsSym_lookup?_nl hm₀ σ h
  | .loanShr _ v, _, _, ⟨_, hm₀⟩, σ, h =>
    valMatchesLLBCShr_containsSym_lookup?_nl hm₀ σ h

private theorem valMatchesLLBC_containsSym_lookup?_nl {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {dv : DataVal},
      ValMatchesLLBCOwn L S ρ v u_llbc dv S_sym →
      ∀ σ, v.containsSym σ = Bool.true → ∃ dv_s, ρ.lookup? (.sym σ) = some dv_s
  | .lit _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .rawPtr _ _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .bot _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .ignored _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .loanMut _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .borrowShr _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .borrowRes _ _, _, _, _, _, h => by simp [LLBCSharp.Val.containsSym] at h
  | .sym σ' _, _, dv, hm, σ, h => by
    simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at h; subst h; exact ⟨dv, hm.1⟩
  | .symB σ' _, _, dv, hm, σ, h => by
    rcases hm with ⟨_, hρ, _⟩
    simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at h; subst h; exact ⟨dv, hρ⟩
  | .pair v₀ v₁, _, _, ⟨_, _, _, _, _, _, hm₀, hm₁⟩, σ, h => by
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at h
    exact h.elim (valMatchesLLBC_containsSym_lookup?_nl hm₀ σ)
      (valMatchesLLBC_containsSym_lookup?_nl hm₁ σ)
  | .left v _, _, _, ⟨_, _, _, _, _, _, hm₀⟩, σ, h =>
    valMatchesLLBC_containsSym_lookup?_nl hm₀ σ h
  | .right v _, _, _, ⟨_, _, _, _, _, _, hm₀⟩, σ, h =>
    valMatchesLLBC_containsSym_lookup?_nl hm₀ σ h
  | .borrowMut _ v, _, _, ⟨_, _, hm₀⟩, σ, h =>
    valMatchesLLBC_containsSym_lookup?_nl hm₀ σ h
  | .loanShr _ v, _, _, ⟨_, hm₀⟩, σ, h =>
    valMatchesLLBCShr_containsSym_lookup?_nl hm₀ σ h

private theorem ownValFrac_containsSym_lookup?_nl {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    (v : LLBCSharp.Val) (f : FracMap) (v_llbc : LLBC.Val) (dv : DataVal) :
    OwnValFrac (GF := GF) γt L S ρ f v v_llbc dv S_sym ⊢
      ⌜∀ σ, v.containsSym σ = Bool.true → ∃ dv_s, ρ.lookup? (.sym σ) = some dv_s⌝ ∗
        OwnValFrac (GF := GF) γt L S ρ f v v_llbc dv S_sym := by
  iintro H
  ihave %hm := OwnValFrac.valMatchesLLBC $$ H
  isplitl []; · ipureintro; exact valMatchesLLBC_containsSym_lookup?_nl hm
  · iexact H

private theorem resolvePlace_mut_here_eq_var_nl {Ω : LLBCSharp.State} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    (hr : LLBCSharp.ResolvePlace Ω .mut p h) (hh : holeToValHole h = .here) :
    ∃ τ, p = .var p.rootVar τ := by
  cases hr with
  | base _ => exact ⟨_, rfl⟩
  | projPairFst _ _ | projPairSnd _ _ _ | projSumLeft _ _ | projSumRight _ _
  | derefMutBorrow _ _ _ => simp [holeToValHole] at hh

private theorem canTakeMutBor_containsLoanMut_false_nl {ℓ : LLBCSharp.Loan} :
    ∀ {v : LLBCSharp.Val}, v.canTakeMutBor = Bool.true → v.containsLoanMut ℓ = Bool.false
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ | .symB _ _, _
  | .borrowShr _ _, _ | .borrowRes _ _, _ => rfl
  | .bot _, h | .ignored _, h | .loanMut _ _, h | .loanShr _ _, h => by
    simp [LLBCSharp.Val.canTakeMutBor] at h
  | .left v₀ _, h | .right v₀ _, h => canTakeMutBor_containsLoanMut_false_nl (v := v₀) h
  | .pair v₀ v₁, h => by
    simp only [LLBCSharp.Val.canTakeMutBor, Bool.and_eq_true] at h
    simp [LLBCSharp.Val.containsLoanMut,
      canTakeMutBor_containsLoanMut_false_nl h.1,
      canTakeMutBor_containsLoanMut_false_nl h.2]
  | .borrowMut _ v₀, h => by
    simp only [LLBCSharp.Val.canTakeMutBor] at h
    exact canTakeMutBor_containsLoanMut_false_nl (v := v₀) h

private theorem val_containsLoan_update_or_nl {ℓ : LLBCSharp.Loan} {P : Prop} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (u.containsLoan ℓ = Bool.true → w.containsLoan ℓ = Bool.true ∨ P) →
      v.containsLoan ℓ = Bool.true → v'.containsLoan ℓ = Bool.true ∨ P
  | .here, _, _, _, _, hl, hu, hw, hc => by cases hl; cases hu; exact hw hc
  | .step vh δ, v, u, w, v', hl, hu, hw, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hu
    all_goals
      rcases hm : v.lookup vh with _ | p
      · rw [hm] at hl; cases hl
      rw [hm] at hl hu
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_nl hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => (hw h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_nl hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      exact val_containsLoan_update_or_nl hm hu hw hc
    · cases p <;> try cases hl
      exact val_containsLoan_update_or_nl hm hu hw hc
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_nl hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_nl hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)

private theorem val_containsLoan_lookup_or_update_nl {ℓ : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val}
    (hl : v.lookup vh = some u) (hu : v.update vh w = some v')
    (hc : v.containsLoan ℓ = Bool.true) :
    v'.containsLoan ℓ = Bool.true ∨ u.containsLoan ℓ = Bool.true :=
  val_containsLoan_update_or_nl hl hu Or.inr hc

private theorem val_containsLoan_of_update_rhs_nl {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v w v' : LLBCSharp.Val},
      v.update vh w = some v' → w.containsLoan ℓ = Bool.true → v'.containsLoan ℓ = Bool.true
  | .here, _, _, _, hu, hc => by cases hu; exact hc
  | .step vh δ, v, w, v', hu, hc => by
    cases δ <;> simp only [LLBCSharp.Val.update] at hu
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hu; cases hu
      | some p =>
        rw [hm] at hu
        cases p <;> try cases hu
        dsimp only at hu
        exact val_containsLoan_of_update_rhs_nl hu (by simp [LLBCSharp.Val.containsLoan, hc])

private theorem state_lookup_var_root_nl {Ω : LLBCSharp.State} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {u : LLBCSharp.Val} (hr : LLBCSharp.ResolvePlace Ω .mut p h) (hlook : Ω.lookup h = some u) :
    ∃ v_root, Ω.get? (.var p.rootVar) = some v_root ∧
      v_root.lookup (holeToValHole h) = some u ∧
      (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  have hf := resolvePlace_owned_hole_facts hr (by decide)
  have hroot_id : LLBCSharp.Hole.ofRoot h.root = .id (.var p.rootVar) := by rw [hf.1]; rfl
  rw [State.lookup_eq_root_valLookup, hroot_id] at hlook
  cases hget : Ω.get? (.var p.rootVar) with
  | none =>
    have hb : (Ω.lookup (.id (.var p.rootVar))) = none := hget
    rw [hb, Option.bind_none] at hlook; cases hlook
  | some v_root =>
    have hb : Ω.lookup (.id (.var p.rootVar)) = some v_root := hget
    rw [hb, Option.bind_some] at hlook
    refine ⟨v_root, rfl, hlook, ?_⟩
    rw [toLLBCValHole_insideSharedValue]; exact hf.2

private theorem evalOpEnv_containsLoanMut_false_ag_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) (ℓ : LLBCSharp.Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction h with
  | const _ => rfl
  | copy hread hcopy =>
    clear hread
    induction hcopy with
    | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ _ => rfl
    | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => simpa [LLBCSharp.Val.containsLoanMut] using ih
    | pair _ _ _ ih₀ ih₁ => simp [LLBCSharp.Val.containsLoanMut, ih₀, ih₁]
  | move _ _ hm _ _ => exact canTakeMutBor_containsLoanMut_false_nl hm
  | sumLeft _ ih | sumRight _ ih => simpa [LLBCSharp.Val.containsLoanMut] using ih
  | pair _ _ _ ih₀ ih₁ => simp [LLBCSharp.Val.containsLoanMut, ih₀, ih₁]

private theorem evalRvalEnv_containsLoanMut_false_ag_nl {Eff : LeanDev.ITree.Effect}
    {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvStateITree Eff}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁)
    (ℓ : LLBCSharp.Loan) : v.containsLoanMut ℓ = Bool.false := by
  cases h with
  | op hop => exact evalOpEnv_containsLoanMut_false_ag_nl hop ℓ
  | mutBorrow _ _ hc _ _ _ _ => exact canTakeMutBor_containsLoanMut_false_nl hc
  | _ => rfl

private theorem EvalOpEnvI.containsLoan_sub_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (hev : LLBCSharp.EvalOpEnvI m S₀ op v S₁)
    {ℓ : LLBCSharp.Loan} (hc : S₀.Ω.containsLoan ℓ) :
    S₁.Ω.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  induction hev with
  | const _ => exact Or.inl hc
  | copy _ _ => exact Or.inl hc
  | @move S Ω' p h u hr hl _ hu _ =>
    dsimp only [EnvStateITree.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ :=
      stateUpdate_hole_env hnotAbs (hl : S.Ω.lookup h = some u) hu
    subst hΩ'
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        rcases val_containsLoan_lookup_or_update_nl hv_lk hv_upd hwc with hc' | hu_c
        · exact Or.inl (Or.inl ⟨id', v_root', by change (S.Ω.set id' v_root').get? id' = some v_root'; simp [LLBCSharp.State.set_apply], hc'⟩)
        · exact Or.inr hu_c
      · exact Or.inl (Or.inl ⟨id', w, by change (S.Ω.set id_r v_root').get? id' = some w; simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hw, hwc⟩)
    · exact Or.inl (Or.inr habs)
  | sumLeft _ ih | sumRight _ ih =>
    rcases ih hc with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  | pair h₀ h₁ _ ih₀ ih₁ =>
    rcases ih₀ hc with hc₁ | hv₀
    · rcases ih₁ hc₁ with hc₂ | hv₁
      · exact Or.inl hc₂
      · exact Or.inr (by simp [LLBCSharp.Val.containsLoan, hv₁])
    · exact Or.inr (by simp [LLBCSharp.Val.containsLoan, hv₀])

private theorem state_update_mono_containsLoan_ag_nl {ℓ : LLBCSharp.Loan} :
    ∀ {h : LLBCSharp.Hole} {Ω Ω' : LLBCSharp.State} {u w : LLBCSharp.Val},
      Ω.lookup h = some u → Ω.update h w = some Ω' → h.UniqueAbsIn Ω →
      (u.containsLoan ℓ = Bool.true → w.containsLoan ℓ = Bool.true) →
      Ω.containsLoan ℓ → Ω'.containsLoan ℓ
  | .id id_r, Ω, Ω', u, w, hl, hu, _, hmono, hc => by
    simp only [LLBCSharp.State.lookup] at hl
    simp only [LLBCSharp.State.update, Option.some.injEq] at hu; subst hu
    rcases hc with ⟨id', z, hz, hzc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hl] at hz; cases hz
        exact Or.inl ⟨id', w, LLBCSharp.State.set_self _ _ _, hmono hzc⟩
      · exact Or.inl ⟨id', z, by rw [LLBCSharp.State.set_ne _ _ heq]; exact hz, hzc⟩
    · exact Or.inr habs
  | .abs absId idx, Ω, Ω', u, w, hl, hu, huniq, hmono, hc => by
    dsimp only [LLBCSharp.State.lookup, LLBCSharp.State.update] at hl hu
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hl; cases hl
    | some A =>
      rw [hf] at hl hu; dsimp only at hl hu
      cases hidx : A.vals[idx]? with
      | none => rw [hidx] at hl; cases hl
      | some z₀ =>
        rw [hidx, Option.some.injEq] at hl; subst hl
        have hu_eq : Ω.updateAbsVals absId (A.vals.set idx w) = Ω' := by
          split at hu
          · exact Option.some.inj hu
          · cases hu
        subst hu_eq
        rcases hc with henv | ⟨B, hB, hBc⟩
        · exact Or.inl henv
        · by_cases hb : (B.absId == absId) = Bool.true
          · have hAB : A = B := (eq_of_find?_of_countP_le_one hf huniq hB hb).symm
            subst hAB
            have hmem' : ({ A with vals := A.vals.set idx w } : LLBCSharp.RegionAbs) ∈
                (Ω.updateAbsVals absId (A.vals.set idx w)).abs := by
              simp only [LLBCSharp.State.updateAbsVals]
              exact List.mem_map.mpr ⟨A, hB, by simp [hb]⟩
            simp only [LLBCSharp.RegionAbs.containsLoan, Bool.or_eq_true] at hBc
            rcases hBc with hBc | hkp
            · simp only [LLBCSharp.RegionAbs.containsValsLoan, List.any_eq_true] at hBc
              obtain ⟨y, hy_mem, hyc⟩ := hBc
              obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hy_mem
              refine Or.inr ⟨_, hmem', (Bool.or_eq_true _ _).mpr (Or.inl (List.any_eq_true.mpr ?_))⟩
              have hj_len : j < (A.vals.set idx w).length := by simp [hj_lt]
              refine ⟨(A.vals.set idx w)[j], List.getElem_mem hj_len, ?_⟩
              by_cases hji : j = idx
              · subst hji
                have hz_eq : A.vals[j] = z₀ := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hidx)
                rw [List.getElem_set_self]; exact hmono (hz_eq ▸ hyc)
              · rw [List.getElem_set_ne (Ne.symm hji)]; exact hyc
            · exact Or.inr ⟨_, hmem', (Bool.or_eq_true _ _).mpr (Or.inr hkp)⟩
          · refine Or.inr ⟨B, ?_, hBc⟩
            simp only [LLBCSharp.State.updateAbsVals]
            exact List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hb]⟩
  | .step h₀ δ, Ω, Ω', u, w, hl, hu, huniq, hmono, hc => by
    cases δ <;> simp only [LLBCSharp.State.lookup] at hl <;> simp only [LLBCSharp.State.update] at hu
    all_goals
      rcases hm : Ω.lookup h₀ with _ | p <;> rw [hm] at hl hu
      · cases hl
      · cases p <;> cases hl
        refine state_update_mono_containsLoan_ag_nl hm hu huniq ?_ hc
        simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
        first | exact Or.imp_left hmono | exact Or.imp_right hmono | exact hmono

private theorem evalOpEnvI_containsLoan_of_noLoan_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    {ℓ : LLBCSharp.Loan} (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) (hno : v.containsLoan ℓ = Bool.false)
    (hc : S₀.Ω.containsLoan ℓ) : S₁.Ω.containsLoan ℓ := by
  rcases EvalOpEnvI.containsLoan_sub_nl h hc with h1 | h2
  · exact h1
  · rw [hno] at h2; cases h2

private theorem evalOpEnvI_containsLoan_of_isIntOrSymInt_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) (hv : v.isIntOrSymInt = Bool.true)
    {ℓ : LLBCSharp.Loan} (hc : S₀.Ω.containsLoan ℓ) : S₁.Ω.containsLoan ℓ := by
  refine evalOpEnvI_containsLoan_of_noLoan_nl h ?_ hc
  cases v <;> simp [LLBCSharp.Val.isIntOrSymInt] at hv <;> rfl

private theorem evalRvalEnv_containsLoan_sub_ag_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁)
    (hall : S₀.Ω.AllUniqueAbs)
    {ℓ : LLBCSharp.Loan} (hc : S₀.Ω.containsLoan ℓ) :
    S₁.Ω.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  cases h with
  | op hop => exact EvalOpEnvI.containsLoan_sub_nl hop hc
  | mutBorrow hr hl _ _ hu _ _ =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hl hu
    subst hΩ'
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        rcases val_containsLoan_lookup_or_update_nl hv_lk hv_upd hwc with hc' | hu_c
        · exact Or.inl (Or.inl ⟨id', v_root', LLBCSharp.State.set_self _ _ _, hc'⟩)
        · exact Or.inr (by simp [LLBCSharp.Val.containsLoan, hu_c])
      · exact Or.inl (Or.inl ⟨id', w, by rw [LLBCSharp.State.set_ne _ _ heq]; exact hw, hwc⟩)
    · exact Or.inl (Or.inr habs)
  | unOpNeg hop => exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl hop rfl hc)
  | unOpNot hop => exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl hop rfl hc)
  | unOpNegSym _ hop _ =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl hop rfl hc)
  | unOpNotSym _ hop _ =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl hop rfl hc)
  | binOpAdd h₀ h₁ => exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl h₁ rfl (evalOpEnvI_containsLoan_of_noLoan_nl h₀ rfl hc))
  | binOpSub h₀ h₁ => exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl h₁ rfl (evalOpEnvI_containsLoan_of_noLoan_nl h₀ rfl hc))
  | binOpMul h₀ h₁ => exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl h₁ rfl (evalOpEnvI_containsLoan_of_noLoan_nl h₀ rfl hc))
  | binOpLe h₀ h₁ => exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl h₁ rfl (evalOpEnvI_containsLoan_of_noLoan_nl h₀ rfl hc))
  | binOpEq h₀ h₁ => exact .inl (evalOpEnvI_containsLoan_of_noLoan_nl h₁ rfl (evalOpEnvI_containsLoan_of_noLoan_nl h₀ rfl hc))
  | binOpArithSym _ _ h₀ h₁ hv₀ hv₁ _ _ _ _ =>
    exact .inl (evalOpEnvI_containsLoan_of_isIntOrSymInt_nl h₁ hv₁ (evalOpEnvI_containsLoan_of_isIntOrSymInt_nl h₀ hv₀ hc))
  | binOpCmpSym _ _ h₀ h₁ hv₀ hv₁ _ _ _ _ =>
    exact .inl (evalOpEnvI_containsLoan_of_isIntOrSymInt_nl h₁ hv₁ (evalOpEnvI_containsLoan_of_isIntOrSymInt_nl h₀ hv₀ hc))
  | reservedBorrow hr hl _ hloan hu =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    refine Or.inl (state_update_mono_containsLoan_ag_nl hl hu (hall.uniqueAbsIn _) ?_ hc)
    intro huc; rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact huc
    · simp [LLBCSharp.Val.containsLoan, huc]
  | sharedBorrow hr hl _ hloan hu _ =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    refine Or.inl (state_update_mono_containsLoan_ag_nl hl hu (hall.uniqueAbsIn _) ?_ hc)
    intro huc; rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact huc
    · simp [LLBCSharp.Val.containsLoan, huc]

private theorem state_abs_map_projs_update_ag_nl {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole}
    {w : LLBCSharp.Val} (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map LLBCSharp.RegionAbs.projs = Ω.abs.map LLBCSharp.RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ =>
    simp only [LLBCSharp.State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    dsimp only [LLBCSharp.State.update] at hupd
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hupd; cases hupd
    | some A =>
      rw [hf] at hupd; dsimp only at hupd
      split at hupd <;> try cases hupd
      simp only [LLBCSharp.State.updateAbsVals, List.map_map]
      congr 1; funext B; by_cases he : B.absId = absId <;> simp [he]
  | step h₀ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.update] at hupd
    all_goals
      cases hm : Ω.lookup h₀ with
      | none => rw [hm] at hupd; cases hupd
      | some p =>
        rw [hm] at hupd
        cases p <;> try cases hupd
        exact ih hupd

private theorem CopyValEnvI.containsSym_imp_ag_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ : LLBCSharp.EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S₀ v v' ρ') :
    ∀ {σ : LLBCSharp.SymId}, S₀.Ω.containsSym σ → v'.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ =>
    intro σ _ hv'; simp [LLBCSharp.Val.containsSym] at hv'
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih =>
    intro σ hcs hv'; exact ih hcs hv'
  | pair _ _ _ ih₀ ih₁ =>
    intro σ hcs hv'
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at hv' ⊢
    exact hv'.imp (ih₀ hcs) (ih₁ hcs)
  | sym _ hfr _ _ =>
    intro σ hcs hv'
    simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at hv'
    exact absurd hcs (hv' ▸ hfr)

private theorem EvalOpEnvI.containsValsSym_imp_ag_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) :
    ∀ {σ : LLBCSharp.SymId}, S₀.Ω.containsSym σ → ¬ S₀.Ω.containsValsSym σ →
      v.containsSym σ = Bool.false ∧ ¬ S₁.Ω.containsValsSym σ := by
  induction h with
  | const _ => intro σ _ hnv; exact ⟨rfl, hnv⟩
  | move _ hl _ hupd =>
    intro σ _ hnv
    refine ⟨Bool.eq_false_iff.mpr fun hv => hnv (EnvStateITree.containsValsSym_of_lookup hl hv), fun hc => ?_⟩
    rcases EnvStateITree.containsValsSym_of_update hupd hc with hbot | hΩ
    · cases hbot
    · exact hnv hΩ
  | copy hread hcopy =>
    intro σ hcs hnv
    refine ⟨Bool.eq_false_iff.mpr fun hv' => ?_, hnv⟩
    cases hread with
    | mk _ hlook =>
      exact hnv (EnvStateITree.containsValsSym_of_lookup hlook (CopyValEnvI.containsSym_imp_ag_nl hcopy hcs hv'))
  | sumLeft _ ih | sumRight _ ih => intro σ hcs hnv; exact ih hcs hnv
  | pair h₀ _ _ ih₀ ih₁ =>
    intro σ hcs hnv
    obtain ⟨hv₀, hnv₁⟩ := ih₀ hcs hnv
    have ⟨_, habs₀⟩ := EvalOpEnvI.envStepRel_and_abs h₀
    obtain ⟨hv₁, hnv₂⟩ := ih₁ (by
      rcases hcs with ⟨id, w, _, _⟩ | ⟨A, hA, hAs⟩
      · exact False.elim (hnv (.inl ⟨id, w, ‹_›, ‹_›⟩))
      · exact Or.inr ⟨A, habs₀.symm ▸ hA, hAs⟩) hnv₁
    exact ⟨by simp [LLBCSharp.Val.containsSym, hv₀, hv₁], hnv₂⟩

private theorem evalRvalEnv_abs_projs_and_valsSym_ag_nl {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁) :
    S₁.Ω.abs.map LLBCSharp.RegionAbs.projs = S₀.Ω.abs.map LLBCSharp.RegionAbs.projs ∧
    (∀ σ, (∃ A ∈ S₀.Ω.abs, A.containsSym σ = Bool.true) → ¬ S₀.Ω.containsValsSym σ →
      v.containsSym σ = Bool.false ∧ ¬ S₁.Ω.containsValsSym σ) := by
  cases h with
  | op h₀ =>
    have habs := (EvalOpEnvI.envStepRel_and_abs h₀).2
    refine ⟨congrArg (List.map LLBCSharp.RegionAbs.projs) habs, fun σ ⟨A, hA, hAs⟩ hnv => ?_⟩
    exact EvalOpEnvI.containsValsSym_imp_ag_nl h₀ (.inr ⟨A, hA, hAs⟩) hnv
  | unOpNeg h₀ | unOpNot h₀ =>
    have habs := (EvalOpEnvI.envStepRel_and_abs h₀).2
    refine ⟨congrArg (List.map LLBCSharp.RegionAbs.projs) habs, fun σ ⟨A, hA, hAs⟩ hnv => ?_⟩
    exact ⟨rfl, (EvalOpEnvI.containsValsSym_imp_ag_nl h₀ (.inr ⟨A, hA, hAs⟩) hnv).2⟩
  | unOpNegSym _ h₀ hfr | unOpNotSym _ h₀ hfr =>
    have habs := (EvalOpEnvI.envStepRel_and_abs h₀).2
    refine ⟨congrArg (List.map LLBCSharp.RegionAbs.projs) habs, fun σ ⟨A, hA, hAs⟩ hnv => ?_⟩
    have hsub := EvalOpEnvI.containsValsSym_imp_ag_nl h₀ (.inr ⟨A, hA, hAs⟩) hnv
    refine ⟨Bool.eq_false_iff.mpr fun hv => ?_, hsub.2⟩
    simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at hv
    exact hfr (.inr ⟨A, habs.symm ▸ hA, hv.symm ▸ hAs⟩)
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    have habs₀ := (EvalOpEnvI.envStepRel_and_abs h₀).2
    have habs₁ := (EvalOpEnvI.envStepRel_and_abs h₁).2
    refine ⟨congrArg (List.map LLBCSharp.RegionAbs.projs) (habs₁.trans habs₀), fun σ ⟨A, hA, hAs⟩ hnv => ?_⟩
    have hnv₁ := (EvalOpEnvI.containsValsSym_imp_ag_nl h₀ (.inr ⟨A, hA, hAs⟩) hnv).2
    have hnv₂ := (EvalOpEnvI.containsValsSym_imp_ag_nl h₁ (.inr ⟨A, habs₀.symm ▸ hA, hAs⟩) hnv₁).2
    exact ⟨rfl, hnv₂⟩
  | binOpArithSym _ _ h₀ h₁ _ _ _ hfr _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ hfr _ _ =>
    have habs₀ := (EvalOpEnvI.envStepRel_and_abs h₀).2
    have habs₁ := (EvalOpEnvI.envStepRel_and_abs h₁).2
    refine ⟨congrArg (List.map LLBCSharp.RegionAbs.projs) (habs₁.trans habs₀), fun σ ⟨A, hA, hAs⟩ hnv => ?_⟩
    have hnv₁ := (EvalOpEnvI.containsValsSym_imp_ag_nl h₀ (.inr ⟨A, hA, hAs⟩) hnv).2
    have hnv₂ := (EvalOpEnvI.containsValsSym_imp_ag_nl h₁ (.inr ⟨A, habs₀.symm ▸ hA, hAs⟩) hnv₁).2
    refine ⟨Bool.eq_false_iff.mpr fun hv => ?_, hnv₂⟩
    simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at hv
    exact hfr (.inr ⟨A, habs₁.symm ▸ habs₀.symm ▸ hA, hv.symm ▸ hAs⟩)
  | mutBorrow hr hl _ _ hu _ _ =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := stateUpdate_hole_env hnotAbs hl hu
    refine ⟨rfl, fun σ _ hnv => ⟨Bool.eq_false_iff.mpr fun hv => by
      simp only [LLBCSharp.Val.containsSym] at hv
      exact hnv (EnvStateITree.containsValsSym_of_lookup hl hv), fun hc => by
      rcases EnvStateITree.containsValsSym_of_update hu hc with hlm | hΩ
      · cases hlm
      · exact hnv hΩ⟩⟩
  | reservedBorrow hr hl _ hloan hu =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := stateUpdate_hole_env hnotAbs hl hu
    refine ⟨rfl, fun σ _ hnv => ⟨rfl, fun hc => by
      rcases EnvStateITree.containsValsSym_of_update hu hc with hsh | hΩ
      · rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact hnv (EnvStateITree.containsValsSym_of_lookup hl hsh)
        · exact hnv (EnvStateITree.containsValsSym_of_lookup hl (by simpa [LLBCSharp.Val.containsSym] using hsh))
      · exact hnv hΩ⟩⟩
  | @sharedBorrow _ _ _ _ _ _ _ hl _ hloan hu _ =>
    refine ⟨state_abs_map_projs_update_ag_nl hu, fun σ _ hnv => ⟨rfl, fun hc => ?_⟩⟩
    rcases EnvStateITree.containsValsSym_of_update hu hc with hsh | hΩ
    · rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hnv (EnvStateITree.containsValsSym_of_lookup hl hsh)
      · exact hnv (EnvStateITree.containsValsSym_of_lookup hl (by simpa [LLBCSharp.Val.containsSym] using hsh))
    · exact hnv hΩ

theorem stmt_assign_nested_sound
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {p : LLBCSharp.Place} {rv : LLBCSharp.Rval}
    {h : LLBCSharp.Hole} {v v_p : LLBCSharp.Val} {Ω'' : LLBCSharp.State} {u : LLBCSharp.Unnamed}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hev : LLBCSharp.EvalRvalEnvI .llbcSharp S₀ rv v S₁)
    (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h) (hlook : S₁.Ω.lookup h = some v_p)
    (hv_p_ow : v_p.canOverwriteInAssign = Bool.true)
    (hupd : S₁.Ω.update h v = some Ω'') (hu_none : Ω''.get? (.unnamed u) = none)
    (hv_p_sz : v_p.sizeof = p.ty.sizeof) (hv_sz : v.sizeof = p.ty.sizeof)
    (hwf : S₀.SemWF) (henv : EnvMatchesBMap bMap env)
    (hall₀ : S₀.Ω.AllUniqueAbs) (huniq₁ : S₁.Ω.UniqueLoanShr)
    (hrv : (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₀.Ω.containsLoan ℓ) →
      ∀ Φ' : PL.Iris.RtVal → IProp GF,
        ⊢ OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext S₀.Ω S₀.ρ -∗
          EvalRvalContNested γt E uMap bMap ctx qTargets L_ext S_ext L S S_sym S₀.Ω S₀.Ω S₀.ρ rv v S₁.Ω S₁.ρ Φ' -∗
          LLBC.Iris.LTWP γt (toRuntimeRval env (ofSymbolicRval rv)) s E Φ') :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx)
         (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
         (fracsEnv' loanFracsEnv' : LLBCSharp.Ident → FracMap)
         (fracsAbsReq' fracsAbsOut' : AbsId → FracMap)
         (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan) (ρ_final : SemEnv Eff),
        ⌜(∀ ℓ, S₀.Ω.containsLoan ℓ → L' ℓ = L ℓ) ∧
          ({ Ω := Ω''.set (.unnamed u) v_p, ρ := ρ_final } : LLBCSharp.EnvStateITree Eff).SemWF ∧
          (∀ {R : Type} (k : LLBCSharp.ContITree Eff R) (Φ_panic : IProp GF) (Φ_itree : R → IProp GF),
            LeanDev.ITree.Iris.wpMWith E Φ_panic
              (LLBCSharp.applyAssignITree S₀.Ω p rv v v_p u k S₀.ρ) Φ_itree =
              LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ_final) Φ_itree) ∧
          (∀ σ, ¬ S₀.Ω.containsValsSym σ → S_sym' σ = S_sym σ) ∧
          ((Ω''.set (.unnamed u) v_p).abs.map LLBCSharp.RegionAbs.projs =
            S₀.Ω.abs.map LLBCSharp.RegionAbs.projs) ∧
          (∀ σ, (∃ A ∈ S₀.Ω.abs, A.containsSym σ = Bool.true) → ¬ S₀.Ω.containsValsSym σ →
            ¬ (Ω''.set (.unnamed u) v_p).containsValsSym σ)⌝ -∗
        OwnStateNested (GF := GF) γt E L' S' S_sym' uMap' bMap ctx fracsEnv' loanFracsEnv' fracsAbsReq' fracsAbsOut'
          f_pool' qTargets ls_pool' L_ext S_ext (Ω''.set (.unnamed u) v_p) ρ_final -∗
        Φ .unit) -∗
      LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimeStmt env (.assign (ofSymbolicPlace p) (ofSymbolicRval rv))) s E Φ := by
  iintro Hst HΦ
  icases OwnStateNested.keep_pure_dom_nl $$ Hst with ⟨Hst, _, %hL_ext_dom0⟩
  ihave Hst0 : OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool [] L_ext S_ext S₀.Ω S₀.ρ $$ [Hst]
  · iapply OwnStateNested.to_interm; iexact Hst
  rw [LLBC.Iris.toRuntimeStmt_assign,
    ← show (PL.Iris.EctxItem.storeR (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p))).fillItem
        (toRuntimeRval env (ofSymbolicRval rv)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (toRuntimeRval env (ofSymbolicRval rv)) from rfl]
  iapply (LLBC.Iris.ltwp_bind_fillItem (.storeR _))
  iapply (hrv hL_ext_dom0 _) $$ Hst0
  unfold EvalRvalContNested
  iintro %L' %S' %S_sym' %u_anon %v_llbc_rv %vs_rv %hv_rv %fracsEnv_rv %loanFracsEnv_rv %fracsAbsReq' %fracsAbsOut'
    %f_pool' %f_res %ls_pool' ⟨%hL', _, _, %hwp_rv, %hS_sym'⟩ #Hvc_rv Hanon Hvf_rv Hsb_rv Hint1
  dsimp only [PL.Iris.EctxItem.fillItem]
  ihave ⟨%hv_la, Hvf_rv⟩ := ownValFrac_valLiveAgree_nl v f_res v_llbc_rv hv_rv $$ Hvf_rv
  ihave ⟨%hv_sym, Hvf_rv⟩ := ownValFrac_containsSym_lookup?_nl v f_res v_llbc_rv hv_rv $$ Hvf_rv
  have hv_nosh : valHasNoLoanShr v = Bool.true := evalRvalEnv_valHasNoLoanShr_ag hev
  have hv_lmut : ∀ ℓ, v.containsLoanMut ℓ = Bool.false := evalRvalEnv_containsLoanMut_false_ag_nl hev
  have hrel : EnvStepRel S₀.Ω S₁.Ω := evalRvalEnv_envStepRel_ag hev
  have hρ_ne : ∀ y : VarKey, (∀ σ, y ≠ .sym σ) → S₁.ρ.getVar y = S₀.ρ.getVar y :=
    fun _ hy => evalRvalEnv_lookup?_eq_of_ne_sym_ag hev hy
  have hρ_sym : ∀ σ, S₁.Ω.containsSym σ → S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ) :=
    fun _ hc => evalRvalEnv_lookup?_symVar_eq_of_containsSym_ag hev hc
  have hρ_back_eq : ∀ a, S₁.ρ.getBack a = S₀.ρ.getBack a := evalRvalEnv_getBack_eq_ag hev
  have hρ_eq : assignBindsSyms rv = Bool.false → S₁.ρ = S₀.ρ := evalRvalEnv_rho_eq_of_not_binds_ag hev
  have hwf₁ : S₁.SemWF := hev.preserves_semWF hwf
  obtain ⟨v_root, hroot, hv_look, hns_vh⟩ := state_lookup_var_root_nl hr hlook
  have hroot_hole : S₁.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some v_root := by
    rw [ResolvePlace.root_of_ne_imm hr (by decide)]; exact hroot
  obtain ⟨w_root, hv_upd_sharp, hΩ''_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_hole).mp hupd
  have hΩ'' : Ω'' = S₁.Ω.set (.var p.rootVar) w_root := by
    rw [ResolvePlace.root_of_ne_imm hr (by decide)] at hΩ''_pre
    change some (S₁.Ω.set (.var p.rootVar) w_root) = some Ω'' at hΩ''_pre; cases hΩ''_pre; rfl
  have hL_ext_dom_final : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).containsLoan ℓ := by
    intro ℓ ℓ_pl hLe
    have hne_ur : LLBCSharp.Ident.var p.rootVar ≠ .unnamed u := fun hh => by cases hh
    have hget_w : ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).get? (.var p.rootVar) = some w_root := by
      rw [LLBCSharp.State.set_ne _ _ hne_ur, LLBCSharp.State.set_self]
    have hget_u : ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).get? (.unnamed u) = some v_p :=
      LLBCSharp.State.set_self _ _ _
    rcases evalRvalEnv_containsLoan_sub_ag_nl hev hall₀ (hL_ext_dom0 ℓ ℓ_pl hLe) with hS₁_c | hv_c
    · rcases hS₁_c with ⟨id', val', hg', hval_c⟩ | ⟨A, hA, hAs⟩
      · by_cases hvar : id' = .var p.rootVar
        · subst hvar; rw [hroot] at hg'; cases hg'
          rcases val_containsLoan_lookup_or_update_nl hv_look hv_upd_sharp hval_c with hw_c | hvp_c
          · exact Or.inl ⟨.var p.rootVar, w_root, hget_w, hw_c⟩
          · exact Or.inl ⟨.unnamed u, v_p, hget_u, hvp_c⟩
        · have hne_u : id' ≠ .unnamed u := fun hh => by
            subst hh; have h' := hu_none
            rw [hΩ'', LLBCSharp.State.set_ne _ _ hne_ur.symm] at h'; rw [h'] at hg'; cases hg'
          exact Or.inl ⟨id', val', (state_get?_move_of_ne_ag hne_u hvar).trans hg', hval_c⟩
      · exact Or.inr ⟨A, hA, hAs⟩
    · exact Or.inl ⟨.var p.rootVar, w_root, hget_w, val_containsLoan_of_update_rhs_nl hv_upd_sharp hv_c⟩
  have hu_S₁ : S₁.Ω.get? (.unnamed u) = none := by
    have h' := hu_none; rw [hΩ'', LLBCSharp.State.set_ne _ _ (fun h => by cases h)] at h'; exact h'
  icases OwnIntermNested.move_root_to_unnamed_ag hroot hu_S₁ $$ Hint1 with ⟨Hx, Hclose⟩
  ihave Hx' : (∃ bi v_llbc hv_root,
      ⌜bMap p.rootVar = some bi ∧ (v_root.isBot = Bool.false → S₁.ρ.vars.lookup? (.prog p.rootVar) = some hv_root)⌝ ∗
      (LLBC.Iris.RtLoc.block bi ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) ∗
      OwnValLoanFrac γt L' S' S₁.ρ.vars (fracsEnv_rv (.var p.rootVar)) (loanFracsEnv_rv (.var p.rootVar)) v_root v_llbc hv_root S_sym') $$ [Hx]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexact Hx
  icases Hx' with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
  let ρ_pre_fn : DataVal → SemEnv Eff := fun hv_p =>
    if v_p.isBot = Bool.true then S₀.ρ else S₀.ρ.setVar (.anon u) hv_p
  ihave Hbr : (∃ hv_p hv_upd : DataVal,
      ⌜dataValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd ∧
        (v_p.isBot = Bool.false → dataValLookup? hv_root (holeToValHole h) = some hv_p) ∧
        (assignBindsSyms rv = Bool.true →
          (∀ σ, σ ∈ v.allSyms → (SemEnv.bindValSyms v hv_rv (ρ_pre_fn hv_p)).getVar (.sym σ) = S₁.ρ.getVar (.sym σ)) ∧
          (∀ y : VarKey, (∀ σ, σ ∈ v.allSyms → y ≠ .sym σ) →
            (SemEnv.bindValSyms v hv_rv (ρ_pre_fn hv_p)).getVar y = (ρ_pre_fn hv_p).getVar y)) ∧
        (∀ {R : Type} (k : LLBCSharp.ContITree Eff R) (Φ_panic : IProp GF) (Φ_itree : R → IProp GF),
          LeanDev.ITree.Iris.wpMWith E Φ_panic
            (LLBCSharp.applyAssignITree S₀.Ω p rv v v_p u k S₀.ρ) Φ_itree =
            LeanDev.ITree.Iris.wpMWith E Φ_panic
              (k ((assignSymEnv rv v hv_rv (ρ_pre_fn hv_p)).setVar (.prog p.rootVar) hv_upd)) Φ_itree)⌝ ∗
      OwnValFrac γt L' S' S₁.ρ.vars f_res v v_llbc_rv hv_rv S_sym') $$ [Hvf_rv]
  · by_cases hbot : v_p.isBot = Bool.true
    · have hpre_eq : ρ_pre_fn hv_root = S₀.ρ := ite_eq_left hbot
      ihave ⟨%hbind, Hvf_rv⟩ := ownValFrac_bindValSymsData_agree_nl v f_res v_llbc_rv hv_rv (ρ_pre_fn hv_root).vars $$ Hvf_rv
      by_cases hrbot : v_root.isBot = Bool.true
      · have hh_here : holeToValHole h = .here := by
          cases hvh : holeToValHole h with | here => rfl | step vh' δ =>
            cases v_root with | bot τr => rw [hvh, val_lookup_bot_step] at hv_look; cases hv_look | _ => cases hrbot
        obtain ⟨τp, hp_var⟩ := resolvePlace_mut_here_eq_var_nl hr hh_here
        have hwp_upd : translatePlaceUpdateITree S₀.Ω p (fun _ => .ret hv_rv)
            (assignSymEnv rv v hv_rv S₀.ρ) = LeanDev.ITree.ITree.ret hv_rv := by
          rw [hp_var]; rfl
        have hwp_f : ∀ {R : Type} (k : LLBCSharp.ContITree Eff R) (Φ_panic : IProp GF) (Φ_itree : R → IProp GF),
            LeanDev.ITree.Iris.wpMWith E Φ_panic
              (LLBCSharp.applyAssignITree S₀.Ω p rv v v_p u k S₀.ρ) Φ_itree =
              LeanDev.ITree.Iris.wpMWith E Φ_panic
                (k ((assignSymEnv rv v hv_rv (ρ_pre_fn hv_root)).setVar (.prog p.rootVar) hv_rv)) Φ_itree := by
          intro R k Φ_panic Φ_itree
          simpa only [ρ_pre_fn, hbot, ↓reduceIte] using wpWith_applyAssignITree LeanDev.ITree.Iris.HasMagicSpecs.mspecs E Φ_panic S₀.Ω p rv v v_p u k S₀.ρ
            hv_root (fun hf => by rw [hbot] at hf; cases hf) hwp_rv (fun _ => hv_la) hwp_upd Φ_itree
        iexists hv_root, hv_rv; isplitl []
        · ipureintro; refine ⟨by rw [hh_here]; rfl, ?_, fun _ => hbind, hwp_f⟩
          intro hf; rw [hbot] at hf; cases hf
        · iexact Hvf_rv
      · have hρ_r := hρ_root (Bool.eq_false_iff.mpr hrbot)
        obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := assign_translate_upd_ag
          hm_root (ρ_pre := ρ_pre_fn hv_root) hrel hρ_ne hρ_sym hr hroot hρ_r
          (by rw [hpre_eq]) (fun σ => by rw [hpre_eq]) (fun _ => hbind)
        have hwp_f : ∀ {R : Type} (k : LLBCSharp.ContITree Eff R) (Φ_panic : IProp GF) (Φ_itree : R → IProp GF),
            LeanDev.ITree.Iris.wpMWith E Φ_panic
              (LLBCSharp.applyAssignITree S₀.Ω p rv v v_p u k S₀.ρ) Φ_itree =
              LeanDev.ITree.Iris.wpMWith E Φ_panic
                (k ((assignSymEnv rv v hv_rv (ρ_pre_fn hv_root)).setVar (.prog p.rootVar) hv_upd)) Φ_itree := by
          intro R k Φ_panic Φ_itree
          rw [hpre_eq] at hwp_upd
          simpa only [ρ_pre_fn, hbot, ↓reduceIte] using wpWith_applyAssignITree LeanDev.ITree.Iris.HasMagicSpecs.mspecs E Φ_panic S₀.Ω p rv v v_p u k S₀.ρ
            hv_root (fun hf => by rw [hbot] at hf; cases hf) hwp_rv (fun _ => hv_la) hwp_upd Φ_itree
        iexists hv_root, hv_upd; isplitl []
        · ipureintro; refine ⟨hhu_upd, ?_, fun _ => hbind, hwp_f⟩
          intro hf; rw [hbot] at hf; cases hf
        · iexact Hvf_rv
    · have hv_p_nb : v_p.isBot = Bool.false := Bool.eq_false_iff.mpr hbot
      have hρ_r := hρ_root (val_isBot_false_of_lookup hv_look hv_p_nb)
      have hv_strip : v_p.stripLoans = v_p := by cases v_p with | loanShr _ _ => simp [LLBCSharp.Val.canOverwriteInAssign, LLBCSharp.Val.hasOuterLoan] at hv_p_ow | _ => rfl
      have hv_no_lm : ∀ ℓ τ, v_p.stripLoans ≠ .loanMut ℓ τ := fun ℓ τ heq => by rw [hv_strip] at heq; subst heq; cases hv_p_ow
      obtain ⟨hv_p, hhu_p, hwp_p⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
        hrel hr (by decide) hroot hlook (by rw [hv_strip]; exact hv_p_nb) hv_no_lm
        (by rw [← hρ_ne (.prog p.rootVar) (fun _ hc => by cases hc)]; exact hρ_r) hρ_r
        (fun σ hs => (hρ_sym σ hs).symm)
      have hpre_eq : ρ_pre_fn hv_p = S₀.ρ.setVar (.anon u) hv_p := ite_eq_right hbot
      ihave ⟨%hbind, Hvf_rv⟩ := ownValFrac_bindValSymsData_agree_nl v f_res v_llbc_rv hv_rv (ρ_pre_fn hv_p).vars $$ Hvf_rv
      obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := assign_translate_upd_ag
        (rv := rv) hm_root (ρ_pre := ρ_pre_fn hv_p) hrel hρ_ne hρ_sym hr hroot hρ_r
        (by rw [hpre_eq, SemEnv.getVar_setVar, ite_eq_right (fun he => by cases he)])
        (fun σ => by rw [hpre_eq, SemEnv.getVar_setVar, ite_eq_right (fun he => by cases he)])
        (fun _ => hbind)
      have hwp_upd₀ : translatePlaceUpdateITree S₀.Ω p (fun _ => .ret hv_rv)
          (assignSymEnv rv v hv_rv S₀.ρ) = LeanDev.ITree.ITree.ret hv_upd := by
        refine (translatePlaceUpdateITree_congr_sym_prog S₀.Ω p
          (ρ₁ := assignSymEnv rv v hv_rv S₀.ρ) (ρ₂ := assignSymEnv rv v hv_rv (ρ_pre_fn hv_p))
          (fun x => by
            rw [getVar_assignSymEnv_prog, getVar_assignSymEnv_prog, hpre_eq, SemEnv.getVar_setVar,
              ite_eq_right (fun he => by cases he)])
          (fun σ => ?_) rfl).trans hwp_upd
        by_cases hb_rv : assignBindsSyms rv
        · simp only [assignSymEnv, hb_rv, ↓reduceIte, SemEnv.getVar, SemEnv.bindValSyms]
          exact bindValSymsData_lookup?_sym_congr v hv_rv
            (fun σ' => by rw [hpre_eq, SemEnv.setVar, DataEnv.lookup?_set,
              ite_eq_right (fun he => by cases he)]) σ
        · simp only [assignSymEnv, hb_rv, Bool.false_eq_true, ↓reduceIte, hpre_eq, SemEnv.getVar_setVar]
          rw [ite_eq_right (fun he => by cases he)]
      have hwp_f : ∀ {R : Type} (k : LLBCSharp.ContITree Eff R) (Φ_panic : IProp GF) (Φ_itree : R → IProp GF),
          LeanDev.ITree.Iris.wpMWith E Φ_panic
            (LLBCSharp.applyAssignITree S₀.Ω p rv v v_p u k S₀.ρ) Φ_itree =
            LeanDev.ITree.Iris.wpMWith E Φ_panic
              (k ((assignSymEnv rv v hv_rv (ρ_pre_fn hv_p)).setVar (.prog p.rootVar) hv_upd)) Φ_itree := by
        intro R k Φ_panic Φ_itree
        simpa only [ρ_pre_fn, hbot, ↓reduceIte] using wpWith_applyAssignITree LeanDev.ITree.Iris.HasMagicSpecs.mspecs E Φ_panic
          S₀.Ω p rv v v_p u k S₀.ρ hv_p (fun _ => hwp_p) hwp_rv (fun _ => hv_la) hwp_upd₀ Φ_itree
      iexists hv_p, hv_upd; isplitl []; · ipureintro; refine ⟨hhu_upd, fun _ => hhu_p, fun _ => hbind, hwp_f⟩
      · iexact Hvf_rv
  icases Hbr with ⟨%hv_p, %hv_upd, ⟨%hhu_upd, %hhu_p, %hbind, %hwp_final⟩, Hvf_rv⟩
  obtain ⟨_, hρ_sym_all, hρ_id, hρ_back, hwf_final⟩ :=
    assign_rho_final_props_ag hρ_ne hρ_sym hρ_eq hρ_back_eq hwf₁ hroot hv_look hv_upd_sharp hΩ'' hu_none hv_sym hbind (hv_upd := hv_upd)
  let ρ_final := (assignSymEnv rv v hv_rv (ρ_pre_fn hv_p)).setVar (.prog p.rootVar) hv_upd
  have hρ_anon : v_p.isBot = Bool.false → ρ_final.getVar (.anon u) = some hv_p := fun hnb => by
    have hpre_eq : ρ_pre_fn hv_p = S₀.ρ.setVar (.anon u) hv_p := by simp [ρ_pre_fn, hnb]
    rw [show ρ_final.getVar (.anon u) = (assignSymEnv rv v hv_rv (ρ_pre_fn hv_p)).getVar (.anon u) from by
      simp [ρ_final, SemEnv.getVar_setVar]]
    cases hrv_b : assignBindsSyms rv with
    | false => simp [assignSymEnv, hrv_b, hpre_eq, SemEnv.getVar, SemEnv.setVar]
    | true =>
      simp only [assignSymEnv, hrv_b, ↓reduceIte]
      rw [(hbind hrv_b).2 _ (fun σ _ he => by cases he), hpre_eq]
      simp [SemEnv.getVar, SemEnv.setVar]
  have ⟨habs_projs_S₁, hrv_valsSym⟩ := evalRvalEnv_abs_projs_and_valsSym_ag_nl hev
  have hprojs_final : ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).abs.map LLBCSharp.RegionAbs.projs =
      S₀.Ω.abs.map LLBCSharp.RegionAbs.projs := by
    exact habs_projs_S₁
  have hvalsSym_final : ∀ σ, (∃ A ∈ S₀.Ω.abs, A.containsSym σ = Bool.true) → ¬ S₀.Ω.containsValsSym σ →
      ¬ ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).containsValsSym σ := by
    intro σ hA hnv₀ hc
    obtain ⟨hv_no, hS₁_no⟩ := hrv_valsSym σ hA hnv₀
    rcases EnvStateITree.containsValsSym_set hc with hvp | hΩ''c
    · exact hS₁_no (EnvStateITree.containsValsSym_of_lookup hlook hvp)
    · have hupd' : S₁.Ω.update h v = some (S₁.Ω.set (.var p.rootVar) w_root) := by
        simpa [← hΩ''] using hupd
      rcases EnvStateITree.containsValsSym_of_update hupd' hΩ''c with hvc | hS₁c
      · rw [hv_no] at hvc; cases hvc
      · exact hS₁_no hS₁c
  subst hΩ''
  iapply (stmt_assign_finish_ag_nested hr hlook hupd huniq₁ hroot hv_look hns_vh hv_p_ow hv_nosh hv_lmut hv_upd_sharp hu_none
    hv_p_sz hv_sz hb (henv.lookup hb) hhu_upd hhu_p hρ_anon
    (by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun σ hnfr => hρ_sym_all σ (Or.inl (Classical.not_not.mp hnfr))) (fun σ hc => hρ_sym_all σ (Or.inr hc))
    hρ_id hρ_back hL_ext_dom_final) $$ [HΦ] Hvc_rv Hanon Hvf_rv Hsb_rv Hpt Hv Hclose
  iintro %uMap' %fracsEnv' %loanFracsEnv' Hst_out
  iapply HΦ $$ %L' %S' %S_sym' %uMap' %fracsEnv' %loanFracsEnv' %fracsAbsReq' %fracsAbsOut' %f_pool' %ls_pool' %ρ_final [] Hst_out
  ipureintro; exact ⟨hL', hwf_final, hwp_final, hS_sym', hprojs_final, hvalsSym_final⟩

end NestedStmtAssign

end AssignLift

/-! ## Section 5: `StateProjWF`, `PendingProjWF`, and `evalAssignNestedSoundProp_holds` -/

section NestedEvalAssignProp

open AssignLift

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
variable {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private def pw_countSymBTy_nl (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) : LLBCSharp.Val → Nat
  | .symB σ' τ' => if σ' == σ && τ' == τ then 1 else 0
  | .pair a b => pw_countSymBTy_nl σ τ a + pw_countSymBTy_nl σ τ b
  | .left a _ | .right a _ | .borrowMut _ a | .loanShr _ a => pw_countSymBTy_nl σ τ a
  | _ => 0

private theorem pw_valContainsSymBWithTy_iff_pos_nl (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (v : LLBCSharp.Val) :
    valContainsSymBWithTy v σ τ = Bool.true ↔ 0 < pw_countSymBTy_nl σ τ v := by
  induction v with
  | symB σ' τ' =>
    simp only [valContainsSymBWithTy, pw_countSymBTy_nl]
    cases h : (σ' == σ && τ' == τ) <;> simp
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymBWithTy, Bool.or_eq_true, pw_countSymBTy_nl]
    rw [ih₀, ih₁]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [valContainsSymBWithTy, pw_countSymBTy_nl] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy, pw_countSymBTy_nl]

private theorem pw_valUpdate_countSymBTy_add_nl {v : LLBCSharp.Val} {vh : LLBCSharp.ValHole} :
    ∀ {u w v' : LLBCSharp.Val}, v.lookup vh = some u → v.update vh w = some v' →
      ∀ σ τ, pw_countSymBTy_nl σ τ v' + pw_countSymBTy_nl σ τ u =
        pw_countSymBTy_nl σ τ v + pw_countSymBTy_nl σ τ w := by
  induction vh with
  | here =>
    intro u w v' hl hupd σ τ
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hl hupd; omega
  | step vh δ ih =>
    intro u w v' hl hupd σ τ
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hupd <;>
      cases hp : v.lookup vh with
      | none => rw [hp] at hl; cases hl
      | some par =>
        rw [hp] at hl hupd
        cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hl <;> try contradiction
        all_goals
          subst hl
          have hih := ih hp hupd σ τ
          simp only [pw_countSymBTy_nl] at hih ⊢
          omega

private theorem pw_valUpdate_symBWithTy_iff_nl {v : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    {u w v' : LLBCSharp.Val} (hl : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) :
    (valContainsSymBWithTy v' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true) ↔
      (valContainsSymBWithTy v σ τ = Bool.true ∨ valContainsSymBWithTy w σ τ = Bool.true) := by
  have hadd := pw_valUpdate_countSymBTy_add_nl hl hupd σ τ
  simp only [pw_valContainsSymBWithTy_iff_pos_nl]; omega

private theorem pw_stateUpdate_symBWithTy_iff_nl {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole}
    {u w : LLBCSharp.Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (hnotAbs : h.insideAbs = Bool.false)
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) :
    (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy u σ τ = Bool.true) ↔
      (stateContainsSymBWithTy Ω σ τ ∨ valContainsSymBWithTy w σ τ = Bool.true) := by
  obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hlook hupd
  subst hΩ'
  have hval := pw_valUpdate_symBWithTy_iff_nl hv_lk hv_upd σ τ
  constructor
  · rintro ((⟨id', u', hg, hcu⟩ | ⟨A, hA, u', hu', hcu⟩) | hu)
    · by_cases heq : id' = id_r
      · subst heq; rw [LLBCSharp.State.set_self] at hg; cases hg
        rcases hval.mp (.inl hcu) with hvr | hw
        · exact .inl (.inl ⟨id', v_root, hid, hvr⟩)
        · exact .inr hw
      · exact .inl (.inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hcu⟩)
    · exact .inl (.inr ⟨A, by simpa [LLBCSharp.State.set_abs] using hA, u', hu', hcu⟩)
    · rcases hval.mp (.inr hu) with hvr | hw
      · exact .inl (.inl ⟨id_r, v_root, hid, hvr⟩)
      · exact .inr hw
  · rintro ((⟨id', u', hg, hcu⟩ | ⟨A, hA, u', hu', hcu⟩) | hw)
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hg; cases hg
        rcases hval.mpr (.inl hcu) with hvr' | hu
        · exact .inl (.inl ⟨id', v_root', LLBCSharp.State.set_self .., hvr'⟩)
        · exact .inr hu
      · exact .inl (.inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hcu⟩)
    · exact .inl (.inr ⟨A, by rw [LLBCSharp.State.set_abs]; exact hA, u', hu', hcu⟩)
    · rcases hval.mpr (.inr hw) with hvr' | hu
      · exact .inl (.inl ⟨id_r, v_root', LLBCSharp.State.set_self .., hvr'⟩)
      · exact .inr hu

private theorem state_abs_map_id_projs_update_nl {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole}
    {w : LLBCSharp.Val} (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
  induction h generalizing w Ω' with
  | id _ => simp only [LLBCSharp.State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    dsimp only [LLBCSharp.State.update] at hupd
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hupd; cases hupd
    | some A =>
      rw [hf] at hupd; dsimp only at hupd
      split at hupd <;> try cases hupd
      simp only [LLBCSharp.State.updateAbsVals, List.map_map]
      congr 1; funext B; by_cases he : B.absId = absId <;> simp [he]
  | step h₀ δ ih =>
    cases δ <;> simp only [LLBCSharp.State.update] at hupd
    all_goals
      cases hm : Ω.lookup h₀ with
      | none => rw [hm] at hupd; cases hupd
      | some p =>
        rw [hm] at hupd; cases p <;> try cases hupd
        exact ih hupd

private theorem pw_copyVal_proj_props_nl {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State} {v v' : LLBCSharp.Val}
    (hc : LLBCSharp.CopyVal m Ω v v') :
    (∀ σ, σ ∉ valAllSymBs v') ∧
    (∀ σ τ, valContainsAnySymWithTy v' σ τ = Bool.true →
      ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) ∧
    (∀ σ τ, valContainsSymBWithTy v' σ τ = Bool.false) := by
  induction hc with
  | scalar _ => exact ⟨(fun σ h => by simp [valAllSymBs] at h), (fun σ τ h => by cases h), (fun _ _ => rfl)⟩
  | rawPtr _ _ _ => exact ⟨(fun σ h => by simp [valAllSymBs] at h), (fun σ τ h => by cases h), (fun _ _ => rfl)⟩
  | sharedBorrow _ _ => exact ⟨(fun σ h => by simp [valAllSymBs] at h), (fun σ τ h => by cases h), (fun _ _ => rfl)⟩
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ h => ?_, fun σ τ h => ?_, fun σ τ => ?_⟩
    · simp only [valAllSymBs, List.mem_append] at h
      exact h.elim (fun h0 => ih₀.1 σ h0) (fun h1 => ih₁.1 σ h1)
    · simp only [valContainsAnySymWithTy, Bool.or_eq_true] at h
      exact h.elim (fun h0 => ih₀.2.1 σ τ h0) (fun h1 => ih₁.2.1 σ τ h1)
    · simp [valContainsSymBWithTy, ih₀.2.2 σ τ, ih₁.2.2 σ τ]
  | sym _ hfr _ =>
    refine ⟨fun σ h => by simp [valAllSymBs] at h, fun σ τ h A hA ℓ τ' hkp => ?_, fun _ _ => rfl⟩
    simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    exact hfr (.inr ⟨A, hA, by simp [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)

private theorem allUniqueAbs_of_abs_eq_nl {Ω₁ Ω₂ : LLBCSharp.State}
    (h : Ω₂.abs = Ω₁.abs) (hall : Ω₁.AllUniqueAbs) : Ω₂.AllUniqueAbs := by
  simpa [LLBCSharp.State.AllUniqueAbs, h] using hall

private theorem allUniqueAbs_of_abs_map_id_projs_nl {Ω₁ Ω₂ : LLBCSharp.State}
    (h : Ω₂.abs.map (fun A => (A.absId, A.projs)) = Ω₁.abs.map (fun A => (A.absId, A.projs)))
    (hall : Ω₁.AllUniqueAbs) : Ω₂.AllUniqueAbs := by
  have hid : Ω₂.abs.map LLBCSharp.RegionAbs.absId = Ω₁.abs.map LLBCSharp.RegionAbs.absId := by
    have := congrArg (List.map Prod.fst) h
    simpa [List.map_map, Function.comp_def] using this
  simpa [LLBCSharp.State.AllUniqueAbs, hid] using hall

private theorem pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt_nl
    {v : LLBCSharp.Val} {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    (h : v.isIntOrSymInt = Bool.true) : valContainsSymBWithTy v σ τ = Bool.false := by
  cases v <;> simp [LLBCSharp.Val.isIntOrSymInt] at h <;> rfl

private theorem pw_evalOp_proj_props_nl {m : LLBCSharp.SymMode} {Ω Ω' : LLBCSharp.State}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (hall : Ω.AllUniqueAbs)
    (hev : LLBCSharp.EvalOp m Ω op v Ω') :
    Ω'.abs = Ω.abs ∧
    (∀ σ, (σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧ (σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω)) ∧
    (∀ σ τ, (stateContainsAnySymWithTy Ω' σ τ →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) ∧
      (valContainsAnySymWithTy v σ τ = Bool.true →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs)) ∧
    (∀ σ τ, (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy v σ τ = Bool.true) ↔
      stateContainsSymBWithTy Ω σ τ) := by
  induction hev with
  | const _ =>
    exact ⟨rfl, fun _ => ⟨id, fun h => by simp [valAllSymBs] at h⟩,
      fun _ _ => ⟨Or.inl, fun h => by cases h⟩, fun _ _ => by simp [valContainsSymBWithTy]⟩
  | copy _ hcopy =>
    obtain ⟨h1, h2, h3⟩ := pw_copyVal_proj_props_nl hcopy
    exact ⟨rfl, fun σ => ⟨id, fun hm => False.elim (h1 σ hm)⟩,
      fun _ _ => ⟨Or.inl, fun ht => .inr (h2 _ _ ht)⟩,
      fun σ τ => by simp [h3 σ τ]⟩
  | @move _ _ p h u hr hl _ hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have habs := State.abs_of_update_insideAbs_false hu hna
    refine ⟨habs, fun σ => ⟨fun hm => ?_, fun hm => mem_stateValSymBs_of_lookup hl (mem_valAllSymBs_iff.mp hm)⟩,
      fun σ τ => ⟨fun hm => ?_, fun ht => .inl (stateContainsAnySymWithTy_of_lookup hl ht)⟩,
      fun σ τ => ?_⟩
    · rcases mem_stateValSymBs_of_update hall hu hm with h₀ | hb
      · exact h₀
      · simp [valAllSymBs] at hb
    · rcases stateContainsAnySymWithTy_of_update hall hu hm with h₀ | ht
      · exact .inl h₀
      · simp [valContainsAnySymWithTy] at ht
    · simpa [valContainsSymBWithTy] using (pw_stateUpdate_symBWithTy_iff_nl hl hu hna σ τ)
  | sumLeft _ ih | sumRight _ ih => exact ih hall
  | pair h₀ h₁ _ ih₀ ih₁ =>
    obtain ⟨habs₀, hsb₀, hany₀, hiff₀⟩ := ih₀ hall
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := ih₁ (allUniqueAbs_of_abs_eq_nl habs₀ hall)
    refine ⟨habs₁.trans habs₀, fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => by
        simp only [valAllSymBs, List.mem_append] at hm
        exact hm.elim (hsb₀ σ).2 fun h1 => (hsb₀ σ).1 ((hsb₁ σ).2 h1)⟩,
      fun σ τ => ⟨fun hm => by
        rcases (hany₁ σ τ).1 hm with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp),
        fun ht => by
        simp only [valContainsAnySymWithTy, Bool.or_eq_true] at ht
        rcases ht with ht₀ | ht₁
        · exact (hany₀ σ τ).2 ht₀
        · rcases (hany₁ σ τ).2 ht₁ with h₁' | hkp
          · exact (hany₀ σ τ).1 h₁'
          · exact .inr (habs₀ ▸ hkp)⟩,
      fun σ τ => by
        simp only [valContainsSymBWithTy, Bool.or_eq_true]
        have h0 := hiff₀ σ τ; have h1 := hiff₁ σ τ
        exact ⟨fun hor => hor.elim (fun h2 => (h0.mp (.inl (h1.mp (.inl h2)))))
          (fun hor2 => hor2.elim (fun h2 => h0.mp (.inr h2)) (fun h2 => h0.mp (.inl (h1.mp (.inr h2))))),
          fun h => by
            rcases h0.mpr h with h_mid | hv₀
            · rcases h1.mpr h_mid with h_end | hv₁
              · exact .inl h_end
              · exact .inr (.inr hv₁)
            · exact .inr (.inl hv₀)⟩⟩

private theorem stateContainsSymBWithTy_update_loanShr_mpr_nl {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole}
    {u v' : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hall : Ω.AllUniqueAbs) (hl : Ω.lookup h = some u)
    (hloan : LLBCSharp.SharedLoanStep Ω u v' ℓ)
    (hu : Ω.update h v' = some Ω') (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty)
    (hc : stateContainsSymBWithTy Ω σ τ) :
    stateContainsSymBWithTy Ω' σ τ := by
  have hmono : valContainsSymBWithTy u σ τ = Bool.true → valContainsSymBWithTy v' σ τ = Bool.true := by
    intro hcu; rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hcu
    · simpa [valContainsSymBWithTy] using hcu
  rcases State.update_eq_root_cases hu with
    ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · simp only [LLBCSharp.State.lookup] at hl
    rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A, hA, u', hu', hcu⟩
    · by_cases heq : id' = id
      · subst heq; rw [hg] at hl; cases hl
        exact .inl ⟨id', v', LLBCSharp.State.set_self .., hmono hcu⟩
      · exact .inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hcu⟩
    · exact .inr ⟨A, by rw [LLBCSharp.State.set_abs]; exact hA, u', hu', hcu⟩
  · cases hr : h.root with
    | id id =>
      simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.lookup, LLBCSharp.State.update, Option.some.injEq] at hlook_r hrupd
      subst hrupd
      have hv_lk : v_r.lookup (holeToValHole h) = some u := by
        have := hl; rw [State.lookup_eq_root_valLookup, hr] at this
        simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at this
        rw [hlook_r] at this; exact this
      have hadd := pw_valUpdate_countSymBTy_add_nl hv_lk hv_upd σ τ
      have hu_add : pw_countSymBTy_nl σ τ v' = pw_countSymBTy_nl σ τ u := by
        rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A, hA, u', hu', hcu⟩
      · by_cases heq : id' = id
        · subst heq; rw [hlook_r] at hg; cases hg
          have hvr' : valContainsSymBWithTy v_r' σ τ = Bool.true :=
            (pw_valContainsSymBWithTy_iff_pos_nl σ τ v_r').mpr (by
              have := (pw_valContainsSymBWithTy_iff_pos_nl σ τ v_r).mp hcu; omega)
          exact .inl ⟨id', v_r', LLBCSharp.State.set_self .., hvr'⟩
        · exact .inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hcu⟩
      · exact .inr ⟨A, by rw [LLBCSharp.State.set_abs]; exact hA, u', hu', hcu⟩
    | abs absId idx =>
      simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.lookup] at hlook_r
      simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.update] at hrupd
      cases hfind : Ω.findAbs? absId with
      | none => rw [hfind] at hlook_r; cases hlook_r
      | some A =>
        rw [hfind] at hlook_r hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          have hv_lk : v_r.lookup (holeToValHole h) = some u := by
            have := hl; rw [State.lookup_eq_root_valLookup, hr] at this
            simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at this
            rw [hfind, hlook_r] at this; exact this
          have hadd := pw_valUpdate_countSymBTy_add_nl hv_lk hv_upd σ τ
          have hu_add : pw_countSymBTy_nl σ τ v' = pw_countSymBTy_nl σ τ u := by
            rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          rcases hc with ⟨id', u', hg, hcu⟩ | ⟨B, hB, u', hu', hcu⟩
          · exact .inl ⟨id', u', hg, hcu⟩
          · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
            by_cases hBeq : B.absId == absId
            · have hBA : B = A := eq_of_find?_of_countP_le_one hfind (hall.uniqueAbsAt absId) hB hBeq
              subst hBA; simp only [hBeq, ↓reduceIte]
              obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hu'
              by_cases hji : j = idx
              · subst hji
                have hvr_eq : B.vals[j] = v_r := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hlook_r)
                rw [hvr_eq] at hcu
                have hvr' : valContainsSymBWithTy v_r' σ τ = Bool.true :=
                  (pw_valContainsSymBWithTy_iff_pos_nl σ τ v_r').mpr (by
                    have := (pw_valContainsSymBWithTy_iff_pos_nl σ τ v_r).mp hcu; omega)
                exact ⟨v_r', by simpa [List.mem_iff_getElem] using ⟨j, by simp [hlt], by simp⟩, hvr'⟩
              · exact ⟨B.vals[j], by
                  rw [List.mem_iff_getElem]; exact ⟨j, by simp [hj_lt], by simp [List.getElem_set_ne (Ne.symm hji)]⟩, hcu⟩
            · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact ⟨u', hu', hcu⟩
        · simp [hlt] at hrupd

private theorem pw_stateProjWF_abs_nodup_of_update_loanShr_nl {Ω Ω' : LLBCSharp.State} {h : LLBCSharp.Hole}
    {u v' : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hl : Ω.lookup h = some u)
    (hloan : LLBCSharp.SharedLoanStep Ω u v' ℓ)
    (hu : Ω.update h v' = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) ∧
    (∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup) ∧
    (∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup) ∧
    (∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧
    (∀ σ τ, stateContainsAnySymWithTy Ω' σ τ → stateContainsAnySymWithTy Ω σ τ) ∧
    (∀ σ τ, stateContainsSymBWithTy Ω' σ τ ↔ stateContainsSymBWithTy Ω σ τ) := by
  have hsb_eq : ∀ σ, valContainsSymB σ v' = valContainsSymB σ u := fun σ => by
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hany_eq : ∀ σ τ, valContainsAnySymWithTy v' σ τ = valContainsAnySymWithTy u σ τ := fun σ τ => by
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hty_eq : ∀ σ τ, valContainsSymBWithTy v' σ τ = valContainsSymBWithTy u σ τ := fun σ τ => by
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  refine ⟨state_abs_map_id_projs_update_nl hu,
    RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hl hu
      (by rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.Sublist.refl _) hproj.inSlotNodup,
    RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hl hu
      (by rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      (by rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.Sublist.refl _) hproj.outSlotNodup,
    fun σ hm => by
      rcases mem_stateValSymBs_of_update hall hu hm with h₀ | hv'
      · exact h₀
      · exact mem_stateValSymBs_of_lookup hl (hsb_eq σ ▸ mem_valAllSymBs_iff.mp hv'),
    fun σ τ hm => by
      rcases stateContainsAnySymWithTy_of_update hall hu hm with h₀ | hv'
      · exact h₀
      · exact stateContainsAnySymWithTy_of_lookup hl (hany_eq σ τ ▸ hv'),
    fun σ τ => ⟨fun hc => ?_, stateContainsSymBWithTy_update_loanShr_mpr_nl hall hl hloan hu σ τ⟩⟩
  rcases stateContainsSymBWithTy_of_update hall hu hc with h₀ | hv'
  · exact h₀
  · exact stateContainsSymBWithTy_of_lookup hl (hty_eq σ τ ▸ hv')

private theorem pw_evalRval_proj_props_nl {m : LLBCSharp.SymMode} {Ω Ω' : LLBCSharp.State}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω) (hrv : LLBCSharp.EvalRval m Ω rv v Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) ∧
    (∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup) ∧
    (∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup) ∧
    (∀ σ, (σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧ (σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω)) ∧
    (∀ σ τ, (stateContainsAnySymWithTy Ω' σ τ →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) ∧
      (valContainsAnySymWithTy v σ τ = Bool.true →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs)) ∧
    (∀ σ τ, (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy v σ τ = Bool.true) ↔
      stateContainsSymBWithTy Ω σ τ) := by
  cases hrv with
  | op hev =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props_nl hall hev
    exact ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA), hsb, hany, hiff⟩
  | mutBorrow hr hl _ _ hu _ _ =>
    have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have habs : Ω'.abs = Ω.abs := State.abs_of_update_insideAbs_false hu hnotAbs
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨fun hm => ?_, fun hm => mem_stateValSymBs_of_lookup hl (mem_valAllSymBs_iff.mp hm)⟩,
      fun σ τ => ⟨fun hm => ?_, fun ht => .inl (stateContainsAnySymWithTy_of_lookup hl ht)⟩,
      fun σ τ => ?_⟩
    · rcases mem_stateValSymBs_of_update hall hu hm with h₀ | hb
      · exact h₀
      · simp [valAllSymBs] at hb
    · rcases stateContainsAnySymWithTy_of_update hall hu hm with h₀ | ht
      · exact .inl h₀
      · simp [valContainsAnySymWithTy] at ht
    · simpa [valContainsSymBWithTy] using (pw_stateUpdate_symBWithTy_iff_nl hl hu hnotAbs σ τ)
  | sharedBorrow _ hl _ hloan hu _ =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pw_stateProjWF_abs_nodup_of_update_loanShr_nl hall hproj hl hloan hu
    exact ⟨h1, h2, h3, fun σ => ⟨h4 σ, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => .inl (h5 σ τ hm), fun ht => by cases ht⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using h6 σ τ⟩
  | reservedBorrow _ hl _ hloan hu =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pw_stateProjWF_abs_nodup_of_update_loanShr_nl hall hproj hl hloan hu
    exact ⟨h1, h2, h3, fun σ => ⟨h4 σ, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => .inl (h5 σ τ hm), fun ht => by cases ht⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using h6 σ τ⟩
  | unOpNeg hev | unOpNot hev =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props_nl hall hev
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨(hsb σ).1, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨(hany σ τ).1, fun ht => by cases ht⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using hiff σ τ⟩
  | unOpNegSym _ hev hfr | unOpNotSym _ hev hfr =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props_nl hall hev
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨(hsb σ).1, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨(hany σ τ).1, fun ht => .inr fun A hA ℓ τ' hkp => ?_⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using hiff σ τ⟩
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, _⟩
      exact hfr (.inr ⟨A, habs ▸ hA, by simp [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)
  | binOpAdd hev₀ hev₁ | binOpSub hev₀ hev₁ | binOpMul hev₀ hev₁
  | binOpLe hev₀ hev₁ | binOpEq hev₀ hev₁ =>
    obtain ⟨habs₀, hsb₀, hany₀, hiff₀⟩ := pw_evalOp_proj_props_nl hall hev₀
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := pw_evalOp_proj_props_nl (allUniqueAbs_of_abs_eq_nl habs₀ hall) hev₁
    refine ⟨by rw [habs₁, habs₀], fun A hA => hproj.inSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => by
        rcases (hany₁ σ τ).1 hm with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp),
        fun ht => by cases ht⟩,
      fun σ τ => by
        have h0 := hiff₀ σ τ; have h1 := hiff₁ σ τ
        simp only [valContainsSymBWithTy, Bool.false_eq_true, _root_.or_false] at h0 h1 ⊢
        exact h1.trans h0⟩
  | binOpArithSym _ _ hev₀ hev₁ hv₀ hv₁ _ hfr | binOpCmpSym _ _ hev₀ hev₁ hv₀ hv₁ _ hfr =>
    obtain ⟨habs₀, hsb₀, hany₀, hiff₀⟩ := pw_evalOp_proj_props_nl hall hev₀
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := pw_evalOp_proj_props_nl (allUniqueAbs_of_abs_eq_nl habs₀ hall) hev₁
    refine ⟨by rw [habs₁, habs₀], fun A hA => hproj.inSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => by
        rcases (hany₁ σ τ).1 hm with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp),
        fun ht => .inr fun A hA ℓ τ' hkp => ?_⟩,
      fun σ τ => by
        have h0 := hiff₀ σ τ; have h1 := hiff₁ σ τ
        rw [pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt_nl hv₀] at h0
        rw [pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt_nl hv₁] at h1
        simp only [valContainsSymBWithTy, Bool.false_eq_true, _root_.or_false] at h0 h1 ⊢
        exact h1.trans h0⟩
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, _⟩
      exact hfr (.inr ⟨A, by rw [habs₁, habs₀]; exact hA, by simp [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)

private theorem pw_stateProjWF_of_assign_nl {m : LLBCSharp.SymMode} {Ω Ω' Ω'' : LLBCSharp.State}
    {rv : LLBCSharp.Rval} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v v_p : LLBCSharp.Val} {u : LLBCSharp.Unnamed}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hrv : LLBCSharp.EvalRval m Ω rv v Ω') (hres : LLBCSharp.ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω''.get? (.unnamed u) = none) :
    StateProjWF (Ω''.set (.unnamed u) v_p) := by
  have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have habs_eq : (Ω''.set (.unnamed u) v_p).abs = Ω'.abs := by
    rw [LLBCSharp.State.set_abs, State.abs_of_update_insideAbs_false hupd hnotAbs]
  obtain ⟨hmap, hin_nd, hout_nd, hsb_rv, hany_rv, hiff_rv⟩ := pw_evalRval_proj_props_nl hall hproj hrv
  have hall' : Ω'.AllUniqueAbs := allUniqueAbs_of_abs_map_id_projs_nl hmap hall
  refine StateProjWF.of_projs_preserved hproj (by rw [habs_eq]; exact hmap)
    (fun A hA => hin_nd A (habs_eq ▸ hA)) (fun A hA => hout_nd A (habs_eq ▸ hA)) ?_ ?_ ?_
  · intro σ hm
    rcases mem_stateValSymBs_iff.mp hm with ⟨id', u', hg, hc⟩ | ⟨A, hA, u', hu, hc⟩
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [LLBCSharp.State.set_self] at hg; cases hg
        exact (hsb_rv σ).1 (mem_stateValSymBs_of_lookup hlook hc)
      · have hgm : σ ∈ stateValSymBs Ω'' :=
          mem_stateValSymBs_iff.mpr (.inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hc⟩)
        rcases mem_stateValSymBs_of_update hall' hupd hgm with h₀ | hv
        · exact (hsb_rv σ).1 h₀
        · exact (hsb_rv σ).2 hv
    · have hgm : σ ∈ stateValSymBs Ω'' :=
        mem_stateValSymBs_iff.mpr (.inr ⟨A, by simpa [LLBCSharp.State.set_abs] using hA, u', hu, hc⟩)
      rcases mem_stateValSymBs_of_update hall' hupd hgm with h₀ | hv
      · exact (hsb_rv σ).1 h₀
      · exact (hsb_rv σ).2 hv
  · intro σ τ hc
    have hcm : stateContainsAnySymWithTy Ω'' σ τ ∨ valContainsAnySymWithTy v_p σ τ = Bool.true := by
      rcases hc with ⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu, hct⟩
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [LLBCSharp.State.set_self] at hg; cases hg; exact .inr hct
        · exact .inl (.inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hct⟩)
      · exact .inl (.inr ⟨A, by simpa [LLBCSharp.State.set_abs] using hA, u', hu, hct⟩)
    rcases hcm with h'' | hvp
    · rcases stateContainsAnySymWithTy_of_update hall' hupd h'' with h' | hv
      · exact (hany_rv σ τ).1 h'
      · exact (hany_rv σ τ).2 hv
    · exact (hany_rv σ τ).1 (stateContainsAnySymWithTy_of_lookup hlook hvp)
  · intro σ τ
    have hset_iff : stateContainsSymBWithTy (Ω''.set (.unnamed u) v_p) σ τ ↔
        (stateContainsSymBWithTy Ω'' σ τ ∨ valContainsSymBWithTy v_p σ τ = Bool.true) := by
      constructor
      · rintro (⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu, hct⟩)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [LLBCSharp.State.set_self] at hg; cases hg; exact .inr hct
          · exact .inl (Or.inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hct⟩)
        · exact .inl (Or.inr ⟨A, by simpa [LLBCSharp.State.set_abs] using hA, u', hu, hct⟩)
      · rintro ((⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu, hct⟩) | hvp)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hfresh] at hg; cases hg
          · exact Or.inl ⟨id', u', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg, hct⟩
        · exact Or.inr ⟨A, by rw [LLBCSharp.State.set_abs]; exact hA, u', hu, hct⟩
        · exact Or.inl ⟨.unnamed u, v_p, LLBCSharp.State.set_self .., hvp⟩
    rw [hset_iff, pw_stateUpdate_symBWithTy_iff_nl hlook hupd hnotAbs σ τ, hiff_rv σ τ]

private theorem borrowMut_ignored_lookup_canTakeImmBor_false_nl {ℓ : LLBCSharp.Loan}
    {τ : LLBCSharp.Ty} {vh : LLBCSharp.ValHole} {u : LLBCSharp.Val}
    (hl : (LLBCSharp.Val.borrowMut ℓ (.ignored τ)).lookup vh = some u) :
    u.canTakeImmBor = Bool.false := by
  rcases LLBCSharp.Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
  · simp [LLBCSharp.Val.lookup] at hl; subst hl; rfl
  · rw [LLBCSharp.Val.lookup_prepend] at hl
    cases δ₀ <;> simp [LLBCSharp.Val.lookup] at hl
    rcases LLBCSharp.Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, vh'', rfl⟩
    · simp [LLBCSharp.Val.lookup] at hl; subst hl; rfl
    · rw [LLBCSharp.Val.lookup_prepend] at hl
      cases δ₁ <;> simp [LLBCSharp.Val.lookup] at hl

private theorem state_update_mono_containsLoanMut_nl {ℓ : LLBCSharp.Loan} :
    ∀ {h : LLBCSharp.Hole} {Ω Ω' : LLBCSharp.State} {u w : LLBCSharp.Val},
      Ω.lookup h = some u → Ω.update h w = some Ω' → h.UniqueAbsIn Ω →
      (u.containsLoanMut ℓ = Bool.true → w.containsLoanMut ℓ = Bool.true) →
      Ω.containsLoanMut ℓ → Ω'.containsLoanMut ℓ
  | .id id_r, Ω, Ω', u, w, hl, hu, _, hmono, hc => by
    simp only [LLBCSharp.State.lookup] at hl
    simp only [LLBCSharp.State.update, Option.some.injEq] at hu; subst hu
    rcases hc with ⟨id', z, hz, hzc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hl] at hz; cases hz
        exact .inl ⟨id', w, LLBCSharp.State.set_self .., hmono hzc⟩
      · exact .inl ⟨id', z, by rw [LLBCSharp.State.set_ne _ _ heq]; exact hz, hzc⟩
    · exact .inr habs
  | .abs absId idx, Ω, Ω', u, w, hl, hu, huniq, hmono, hc => by
    dsimp only [LLBCSharp.State.lookup, LLBCSharp.State.update] at hl hu
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hl; cases hl
    | some A =>
      rw [hf] at hl hu; dsimp only at hl hu
      cases hidx : A.vals[idx]? with
      | none => rw [hidx] at hl; cases hl
      | some z₀ =>
        rw [hidx, Option.some.injEq] at hl; subst hl
        have hu_eq : Ω.updateAbsVals absId (A.vals.set idx w) = Ω' := by
          split at hu
          · exact Option.some.inj hu
          · cases hu
        subst hu_eq
        rcases hc with henv | ⟨B, hB, hBc⟩
        · exact .inl henv
        · by_cases hb : (B.absId == absId) = Bool.true
          · have hAB : A = B := (eq_of_find?_of_countP_le_one hf huniq hB hb).symm
            subst hAB
            have hmem' : ({ A with vals := A.vals.set idx w } : LLBCSharp.RegionAbs) ∈
                (Ω.updateAbsVals absId (A.vals.set idx w)).abs := by
              simp only [LLBCSharp.State.updateAbsVals]
              exact List.mem_map.mpr ⟨A, hB, by simp [hb]⟩
            simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_eq_true] at hBc
            obtain ⟨y, hy_mem, hyc⟩ := hBc
            obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hy_mem
            refine .inr ⟨_, hmem', List.any_eq_true.mpr ?_⟩
            have hj_len : j < (A.vals.set idx w).length := by simp [hj_lt]
            refine ⟨(A.vals.set idx w)[j], List.getElem_mem hj_len, ?_⟩
            by_cases hji : j = idx
            · subst hji
              have hz_eq : A.vals[j] = z₀ := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hidx)
              rw [List.getElem_set_self]; exact hmono (hz_eq ▸ hyc)
            · rw [List.getElem_set_ne (Ne.symm hji)]; exact hyc
          · refine .inr ⟨B, ?_, hBc⟩
            simp only [LLBCSharp.State.updateAbsVals]
            exact List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hb]⟩
  | .step h₀ δ, Ω, Ω', u, w, hl, hu, huniq, hmono, hc => by
    cases δ <;> simp only [LLBCSharp.State.lookup] at hl <;> simp only [LLBCSharp.State.update] at hu
    all_goals
      rcases hm : Ω.lookup h₀ with _ | p <;> rw [hm] at hl hu
      · cases hl
      · cases p <;> cases hl
        refine state_update_mono_containsLoanMut_nl hm hu huniq ?_ hc
        simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true]
        first | exact Or.imp_left hmono | exact Or.imp_right hmono | exact hmono

private theorem val_containsLoanMut_update_or_nl {ℓ : LLBCSharp.Loan} {P : Prop} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (u.containsLoanMut ℓ = Bool.true → w.containsLoanMut ℓ = Bool.true ∨ P) →
      v.containsLoanMut ℓ = Bool.true → v'.containsLoanMut ℓ = Bool.true ∨ P
  | .here, _, _, _, _, hl, hu, hw, hc => by cases hl; cases hu; exact hw hc
  | .step vh δ, v, u, w, v', hl, hu, hw, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hu
    all_goals
      rcases hm : v.lookup vh with _ | p
      · rw [hm] at hl; cases hl
      rw [hm] at hl hu
    · cases p <;> try cases hl
      refine val_containsLoanMut_update_or_nl hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => (hw h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
    · cases p <;> try cases hl
      refine val_containsLoanMut_update_or_nl hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      exact val_containsLoanMut_update_or_nl hm hu hw hc
    · cases p <;> try cases hl
      exact val_containsLoanMut_update_or_nl hm hu hw hc
    · cases p <;> try cases hl
      exact val_containsLoanMut_update_or_nl hm hu hw hc
    · cases p <;> try cases hl
      exact val_containsLoanMut_update_or_nl hm hu hw hc

private theorem pendingProjWF_of_evalRval_nl {m : LLBCSharp.SymMode} {Ω Ω' : LLBCSharp.State}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (hall : Ω.AllUniqueAbs) (hpend : Ω.PendingProjWF) (hrv : LLBCSharp.EvalRval m Ω rv v Ω') :
    Ω'.PendingProjWF := by
  have of_op : ∀ {Ω₀ Ω₁ : LLBCSharp.State} {op : LLBCSharp.Operand} {v₀ : LLBCSharp.Val},
      Ω₀.PendingProjWF → LLBCSharp.EvalOp m Ω₀ op v₀ Ω₁ → Ω₁.PendingProjWF :=
    fun hp he => State.PendingProjWF.of_evalOp hp he
  have of_loanShr : ∀ {h : LLBCSharp.Hole} {u v' : LLBCSharp.Val} {ℓ : LLBCSharp.Loan},
      Ω.lookup h = some u → u.canTakeImmBor = Bool.true →
      LLBCSharp.SharedLoanStep Ω u v' ℓ →
      Ω.update h v' = some Ω' → Ω'.PendingProjWF := by
    intro h u v' ℓ hl hv hloan hu
    have hmap := state_abs_map_id_projs_update_nl hu
    have mem_abs_of : ∀ {A' : LLBCSharp.RegionAbs}, A' ∈ Ω'.abs →
        ∃ A ∈ Ω.abs, A'.absId = A.absId ∧ A'.projs = A.projs := by
      intro A' hA'
      have hmem : (A'.absId, A'.projs) ∈ Ω.abs.map (fun A => (A.absId, A.projs)) := by
        rw [← hmap]; exact List.mem_map_of_mem hA'
      obtain ⟨A, hA, hpeq⟩ := List.mem_map.mp hmem
      have hp := Prod.mk.inj hpeq; exact ⟨A, hA, hp.1.symm, hp.2.symm⟩
    have mem_waits : ∀ {A' : LLBCSharp.RegionAbs}, A' ∈ Ω'.abs →
        ∃ A ∈ Ω.abs, A'.absId = A.absId ∧ A'.projs = A.projs ∧ A'.waitsOn = A.waitsOn := by
      intro A' hA'
      rcases State.update_eq_root_cases hu with
        ⟨_, rfl, _, rfl⟩ | ⟨_, _, _, _, hrupd⟩
      · exact ⟨A', by simpa [LLBCSharp.State.set_abs] using hA', rfl, rfl, rfl⟩
      · cases hr : h.root with
        | id _ =>
          simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.update, Option.some.injEq] at hrupd
          subst hrupd; exact ⟨A', by simpa [LLBCSharp.State.set_abs] using hA', rfl, rfl, rfl⟩
        | abs absId idx =>
          simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.update] at hrupd
          cases hfind : Ω.findAbs? absId with
          | none => rw [hfind] at hrupd; cases hrupd
          | some A₀ =>
            rw [hfind] at hrupd; dsimp only at hrupd
            by_cases hlt : idx < A₀.vals.length
            · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
              simp only [LLBCSharp.State.updateAbsVals, List.mem_map] at hA'
              obtain ⟨B, hB, rfl⟩ := hA'
              by_cases hBeq : (B.absId == absId) = Bool.true
              · simp only [hBeq, ↓reduceIte]; exact ⟨B, hB, rfl, rfl, rfl⟩
              · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact ⟨B, hB, rfl, rfl, rfl⟩
            · simp [hlt] at hrupd
    refine {
      loan_ty := fun A' hA' ℓ₀ τ₀ R hp => by
        obtain ⟨A, hA, _, hpeq⟩ := mem_abs_of hA'
        exact hpend.loan_ty A hA ℓ₀ τ₀ R (hpeq ▸ hp)
      loan_borrow := fun A' hA' ℓ₀ τ₀ R hp => by
        obtain ⟨A, hA, _, hpeq, hweq⟩ := mem_waits hA'
        obtain ⟨B, hB, hbm, hBwaits⟩ := hpend.loan_borrow A hA ℓ₀ τ₀ R (hpeq ▸ hp)
        rcases State.update_eq_root_cases hu with
          ⟨_, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
        · exact ⟨B, by rw [LLBCSharp.State.set_abs]; exact hB, hbm, hweq ▸ hBwaits⟩
        · cases hr : h.root with
          | id _ =>
            simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.update, Option.some.injEq] at hrupd
            subst hrupd; exact ⟨B, by rw [LLBCSharp.State.set_abs]; exact hB, hbm, hweq ▸ hBwaits⟩
          | abs absId idx =>
            simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.lookup] at hlook_r
            simp only [LLBCSharp.Hole.ofRoot, hr, LLBCSharp.State.update] at hrupd
            cases hfind : Ω.findAbs? absId with
            | none => rw [hfind] at hlook_r; cases hlook_r
            | some A₀ =>
              rw [hfind] at hlook_r hrupd
              by_cases hlt : idx < A₀.vals.length
              · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
                refine ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_, ?_⟩
                · by_cases hBeq : B.absId == absId
                  · have hBA : B = A₀ := eq_of_find?_of_countP_le_one hfind (hall.uniqueAbsAt absId) hB hBeq
                    subst hBA; simp only [hBeq, ↓reduceIte]
                    obtain ⟨j, hj_lt, hj_val⟩ := List.mem_iff_getElem.mp hbm
                    by_cases hji : j = idx
                    · subst hji
                      have heq_vr : LLBCSharp.Val.borrowMut ℓ₀ (.ignored τ₀) = v_r := by
                        have := (List.getElem?_eq_getElem hj_lt).symm.trans hlook_r
                        rw [hj_val] at this; exact Option.some.inj this
                      have hl_bm := hl
                      rw [State.lookup_eq_root_valLookup, hr] at hl_bm
                      dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl_bm
                      rw [hfind, hlook_r] at hl_bm; dsimp only [Option.bind] at hl_bm
                      rw [← heq_vr] at hl_bm
                      exact absurd hv (by rw [borrowMut_ignored_lookup_canTakeImmBor_false_nl hl_bm]; decide)
                    · rw [List.mem_iff_getElem]
                      exact ⟨j, by simp [hj_lt], by simp [List.getElem_set_ne (Ne.symm hji), hj_val]⟩
                  · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact hbm
                · by_cases hBeq : B.absId == absId <;> simp [hBeq, hweq, hBwaits]
              · simp [hlt] at hrupd
      borrow_ty := fun A' hA' ℓ₀ τ₀ R hp => by
        obtain ⟨A, hA, _, hpeq⟩ := mem_abs_of hA'
        exact hpend.borrow_ty A hA ℓ₀ τ₀ R (hpeq ▸ hp)
      borrow_loan := fun A' hA' ℓ₀ τ₀ R hp => by
        obtain ⟨A, hA, _, hpeq⟩ := mem_abs_of hA'
        have hcm := hpend.borrow_loan A hA ℓ₀ τ₀ R (hpeq ▸ hp)
        refine state_update_mono_containsLoanMut_nl hl hu (hall.uniqueAbsIn h) ?_ hcm
        intro huc; rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact huc
        · simpa [LLBCSharp.Val.containsLoanMut] using huc }
  cases hrv with
  | op hev => exact of_op hpend hev
  | unOpNeg hev | unOpNot hev | unOpNegSym _ hev _ | unOpNotSym _ hev _ => exact of_op hpend hev
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact of_op (of_op hpend h₀) h₁
  | mutBorrow hr hl hc _ hu _ _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have habs : Ω'.abs = Ω.abs := State.abs_of_update_insideAbs_false hu hna
    obtain ⟨id_r, vh, v_r, v_r', _, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hna hl hu
    subst hΩ'
    refine {
      loan_ty := fun A hA => hpend.loan_ty A (habs ▸ hA)
      loan_borrow := fun A hA ℓ τ R hp => by
        obtain ⟨B, hB, hbm, hBw⟩ := hpend.loan_borrow A (habs ▸ hA) ℓ τ R hp
        exact ⟨B, habs ▸ hB, hbm, hBw⟩
      borrow_ty := fun A hA => hpend.borrow_ty A (habs ▸ hA)
      borrow_loan := fun A hA ℓ₀ τ₀ R hp => by
        rcases hpend.borrow_loan A (habs ▸ hA) ℓ₀ τ₀ R hp with ⟨id', w', hg', hwc⟩ | ⟨B, hB, hBc⟩
        · by_cases heq : id' = id_r
          · subst heq; rw [hid] at hg'; cases hg'
            rcases val_containsLoanMut_update_or_nl (P := False) hv_lk hv_upd (fun huc => by
              rw [canTakeMutBor_containsLoanMut_false_nl hc] at huc; cases huc) hwc with hc' | hfl
            · exact .inl ⟨id', v_r', LLBCSharp.State.set_self .., hc'⟩
            · cases hfl
          · exact .inl ⟨id', w', by simpa [LLBCSharp.State.set_ne _ _ heq] using hg', hwc⟩
        · exact .inr ⟨B, by rw [LLBCSharp.State.set_abs]; exact hB, hBc⟩ }
  | sharedBorrow _ hl hv hloan hu _ => exact of_loanShr hl hv hloan hu
  | reservedBorrow _ hl hv hloan hu => exact of_loanShr hl hv hloan hu

private theorem pendingProjWF_of_assign_nl {m : LLBCSharp.SymMode} {Ω Ω' Ω'' : LLBCSharp.State}
    {rv : LLBCSharp.Rval} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v v_p : LLBCSharp.Val} {u : LLBCSharp.Unnamed}
    (hall : Ω.AllUniqueAbs) (hpend : Ω.PendingProjWF)
    (hrv : LLBCSharp.EvalRval m Ω rv v Ω') (hres : LLBCSharp.ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω''.get? (.unnamed u) = none) :
    (Ω''.set (.unnamed u) v_p).PendingProjWF := by
  have hpend' := pendingProjWF_of_evalRval_nl hall hpend hrv
  have hna := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have habs_eq : (Ω''.set (.unnamed u) v_p).abs = Ω'.abs := by
    rw [LLBCSharp.State.set_abs, State.abs_of_update_insideAbs_false hupd hna]
  obtain ⟨id_r, vh, v_r, v_r', _, hid, hv_lk, hv_upd, hΩ''⟩ := stateUpdate_hole_env hna hlook hupd
  subst hΩ''
  have hne_ur : id_r ≠ .unnamed u := fun heq => by
    subst heq
    have h' := hfresh; rw [LLBCSharp.State.set_self] at h'; cases h'
  refine {
    loan_ty := fun A hA => hpend'.loan_ty A (habs_eq ▸ hA)
    loan_borrow := fun A hA ℓ τ R hp => by
      obtain ⟨B, hB, hbm, hBw⟩ := hpend'.loan_borrow A (habs_eq ▸ hA) ℓ τ R hp
      exact ⟨B, habs_eq ▸ hB, hbm, hBw⟩
    borrow_ty := fun A hA => hpend'.borrow_ty A (habs_eq ▸ hA)
    borrow_loan := fun A hA ℓ₀ τ₀ R hp => by
      rcases hpend'.borrow_loan A (habs_eq ▸ hA) ℓ₀ τ₀ R hp with ⟨id', w', hg', hwc⟩ | ⟨B, hB, hBc⟩
      · by_cases heq : id' = id_r
        · subst heq; rw [hid] at hg'; cases hg'
          rcases val_containsLoanMut_update_or_nl hv_lk hv_upd Or.inr hwc with hvr' | hvp
          · exact .inl ⟨id', v_r', by rw [LLBCSharp.State.set_ne _ _ hne_ur, LLBCSharp.State.set_self], hvr'⟩
          · exact .inl ⟨.unnamed u, v_p, LLBCSharp.State.set_self .., hvp⟩
        · have hne_u : id' ≠ .unnamed u := fun hiu => by
            subst hiu; have h' := hfresh
            rw [LLBCSharp.State.set_ne _ _ heq, hg'] at h'; cases h'
          exact .inl ⟨id', w', by rw [LLBCSharp.State.set_ne _ _ hne_u, LLBCSharp.State.set_ne _ _ heq]; exact hg', hwc⟩
      · exact .inr ⟨B, habs_eq ▸ hB, hBc⟩ }

private theorem evalRval_preserves_pendingProjSlotWF {m : LLBCSharp.SymMode} {Ω Ω' : LLBCSharp.State}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (hwf : Ω.PendingProjSlotWF) (hrv : LLBCSharp.EvalRval m Ω rv v Ω') :
    Ω'.PendingProjSlotWF := by
  cases hrv with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    exact hwf.of_abs_projs_eq (by rw [EvalOp.abs_eq h])
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact hwf.of_abs_projs_eq (by rw [EvalOp.abs_eq h₁, EvalOp.abs_eq h₀])
  | mutBorrow _ _ _ _ hu _ _ | sharedBorrow _ _ _ _ hu _ | reservedBorrow _ _ _ _ hu =>
    exact hwf.of_update hu

theorem evalAssignNestedSoundProp_holds {CtxWF : NestedResCtx GF → Prop} :
    EvalAssignNestedSoundProp (GF := GF) Eff CtxWF := by
  intro R γt st E prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
    Ω Ω' Ω'' p rv h v v_p u k hE henv hrv hres hlook hoverwrite hupd hfresh
    hsize_p hsize_v _ _ _ _
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have habs_fin_eq : (Ω''.set (.unnamed u) v_p).abs = Ω'.abs := by
    rw [LLBCSharp.State.set_abs, State.abs_of_update_insideAbs_false hupd hnotAbs]
  have hnone' : Ω' (.unnamed u) = none := State.update_get?_none_of_none hupd hfresh
  have habs_facts := assign_abs_facts (v_p := v_p) (u := u) hrv hres hupd
  istart; unfold StmtGoalNested
  iintro #HAll %ρ %ctx %Φ_panic %Ψ ⟨%hwf, %hctx⟩ Hfr Hwp
  obtain ⟨hu', _⟩ := EvalRval.preserves_loanShr hrv hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hpwf_fin, hu_fin, hclean_fin⟩ :=
    assign_wf_gen hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hrv hres hlook hupd hfresh
  obtain ⟨henv_bor', hshr_bor', _, hv_bor⟩ :=
    EvalRval.preserves_borrowsHaveLoan hrv hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨henv_bor_fin, hshr_bor_fin⟩ :=
    assign_write_borrowsHaveLoan hu' henv_bor' hshr_bor' hlook hupd hfresh hnotAbs hv_bor
  icases OwnStateNestedBaseFrameAt.extract_semWF hwf $$ Hfr with ⟨%hrho, Hfr⟩
  obtain ⟨ρ', hrv_env⟩ := EvalRval.exists_envI (S₀ := { Ω := Ω, ρ := ρ }) hrv hrho
  simp only [EnvStateITree.stepTo] at hrv_env
  irevert Hfr; unfold OwnStateNestedBaseFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  icases OwnStateNested.keep_pure_dom_nl $$ Hown with ⟨Hown, %hq_bor, _⟩
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.lwp_fupd
  iapply LLBC.Iris.ltwp_to_lwp
  iapply (stmt_assign_nested_sound hrv_env hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    hrho henv hwf.wf.allUniqueAbs hu' (fun hL_ext_dom0 Φ' => by
      iintro Hint HΦ'
      iapply (evalRval_nested_sound hrv_env hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
        hwf.sharedLoansBorrowsHaveLoan hrho henv hq_bor
        (fun id w ℓ' hid hc => Or.inr (hwf.envBorrowsHaveLoan id w ℓ' hid hc)) hL_ext_dom0
        hwf.projWF.noKeyPresInValSymBs) $$ Hint HΦ')) $$ Hown
  iintro %L' %S' %S_sym' %uMap' %fracsEnv' %loanFracsEnv' %fracsAbsReq' %fracsAbsOut' %f_pool' %ls_pool' %ρ_final
    ⟨%_, _, %heq_wp, %hS_sym_fin, %habs_projs_eq, %habs_nv_fin⟩ Hown'
  have hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω''.set (.unnamed u) v_p) := by
    intro σ_ext sr hs
    obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ_ext sr hs
    have hA_sym : A.containsSym σ_ext = Bool.true := by
      simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨.projBorrows σ_ext τ R, hp, by simp [LLBCSharp.AbsProj.containsSym]⟩
    refine ⟨?_, ?_, habs_nv_fin σ_ext ⟨A, hA, hA_sym⟩ hnv, (hS_sym_fin σ_ext hnv).trans hss⟩
    · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (habs_projs_eq ▸ List.mem_map_of_mem (f := LLBCSharp.RegionAbs.projs) hA)
      exact ⟨A', hA', τ, R, hp' ▸ hp⟩
    · intro A' hA' p' hp' hpl hpid
      obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (habs_projs_eq.symm ▸ List.mem_map_of_mem (f := LLBCSharp.RegionAbs.projs) hA')
      exact hnl B hB p' (hpB ▸ hp') hpl hpid
  ihave Hfr' : OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx (Ω''.set (.unnamed u) v_p) ρ_final S_sym_ext $$ [Hown']
  · unfold OwnStateNestedBaseFrameAt
    iexists L', S', S_sym', uMap', fracsEnv', loanFracsEnv', fracsAbsReq', fracsAbsOut', f_pool', ls_pool'
    isplitl []; · ipureintro; exact hpin'
    · iexact Hown'
  ihave Hrec := applyAssignITree_recover_abs_symWT habs_facts.1
    (fun σ τ hex => hwf.symWT σ τ (Or.inr hex))
    (fun σ habs => evalRval_abs_disjoint_sym hwf.wf hrv hnone' (by rwa [← habs_fin_eq]))
    heq_wp
  imod Hrec with %habs_sym
  have hproj_fin : StateProjWF (Ω''.set (.unnamed u) v_p) :=
    pw_stateProjWF_of_assign_nl hwf.wf.allUniqueAbs hwf.projWF hrv hres hlook hupd hfresh
  have hwaits_fin : (Ω''.set (.unnamed u) v_p).WaitsOnWF :=
    LLBCSharp.State.WaitsOnWF.set (LLBCSharp.State.WaitsOnWF.of_update
      (LLBCSharp.EvalRval.preserves_waitsOnWF hrv hwf.waitsOnWF) hupd) (.unnamed u) v_p
  have hpend_fin : (Ω''.set (.unnamed u) v_p).PendingProjWF :=
    pendingProjWF_of_assign_nl hwf.wf.allUniqueAbs hwf.pendingProjWF hrv hres hlook hupd hfresh
  have hslot_fin : (Ω''.set (.unnamed u) v_p).PendingProjSlotWF :=
    (evalRval_preserves_pendingProjSlotWF hwf.pendingProjSlotWF hrv).of_update hupd |>.set (.unnamed u) v_p
  icases (NestedReorgBaseWF.of_frame_and_abs hpwf_fin hu_fin hclean_fin (Or.inr henv_bor_fin) hshr_bor_fin
    habs_sym hproj_fin hwaits_fin hpend_fin hslot_fin (habs_facts.2 hwf.absNoNestedRef)) $$ Hfr' with ⟨%hwf_fin, Hfr'⟩
  imodintro
  unfold BranchPostNested; iright; iexists 0, (by simp), (by simp), ρ_final, ctx
  simp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, by simp, hwf_fin, hctx⟩
  isplitl [Hfr']; · iexact Hfr'
  irevert Hwp; rw [heq_wp k Φ_panic Ψ]; iintro Hwp; iexact Hwp

end NestedEvalAssignProp

end LeanDev.LLBCSharp.IrisWP
