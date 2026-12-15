import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift

/-!
# Stage 1b Nested Lifting of `ReorgITreeM.endAbstraction` (`ReorgSoundNestedEndAbsLift`)

Companion module to `ReorgSoundNestedLift` proving soundness of `ReorgITreeM.endAbstraction`
directly over `OwnStateNestedBaseFrameAt` / `NestedReorgBaseWF`:
- `OwnAbsEntryNested.{releaseProj', releaseProjEmpty}`
- `OwnStateNestedBaseFrameAt.{removeAbs_sym, updateAbsProjs, updateAbsProjs_setBack, insert_shr_borrow, insert_mut_borrow_sym, insert_mut_borrow_symB}`
- `reorg_endAbstraction_nested_base_sound` (with `hnoTail_links` on `links` ancestors until Batch 2 Fix #10,
  `hnonNestedOut` on `.borrowMut` slots in `A`, and `hloanChild` on `ctx`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Pure & `OwnValLoanFrac` Helpers -/

section EndAbsPureHelpers

private theorem absProjMutInputs_emp_of_nil_slots' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      ps.filterMap AbsProj.projLoansSlotData? = [] →
      (emp : IProp GF) ⊢ absProjMutInputs γt S_sym ps []
  | [], _ => .rfl
  | .projLoans σ τ R :: ps, h => by
    simp only [List.filterMap_cons, AbsProj.projLoansSlotData?] at h
    cases hgb : giveBackDataTy? R τ with
    | none =>
      simp only [hgb, Option.map_none] at h
      dsimp only [absProjMutInputs]; rw [hgb]; dsimp only
      exact absProjMutInputs_emp_of_nil_slots' (GF := GF) (γt := γt) (S_sym := S_sym) h
    | some _ => simp [hgb] at h
  | .projBorrows _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjMutInputs_emp_of_nil_slots' (ps := ps) (by simpa [AbsProj.projLoansSlotData?] using h)

private theorem absProjShrInputs_emp_of_noProjLoans' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      (emp : IProp GF) ⊢ absProjShrInputs γt S_sym ps
  | [], _ => .rfl
  | .projBorrows _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjShrInputs_emp_of_noProjLoans' (ps := ps) (fun p hp => h p (.tail _ hp))
  | .projLoans _ _ _ :: _, h => by
    have hf := h _ (.head _)
    simp [AbsProj.isProjLoans] at hf

private theorem absProjMutInputs_congr_symCtx' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List AbsProj} {hvs : List DataVal},
      (∀ σ τ R, AbsProj.projLoans σ τ R ∈ ps → (giveBackDataTy? R τ).isSome = Bool.true → S₁ σ = S₀ σ) →
      absProjMutInputs (GF := GF) γt S₀ ps hvs ⊢ absProjMutInputs γt S₁ ps hvs
  | [], [], _ | [], _ :: _, _ => .rfl
  | .projLoans σ τ R :: ps, hvs, h => by
    dsimp only [absProjMutInputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      dsimp only
      exact absProjMutInputs_congr_symCtx' (GF := GF) (γt := γt) (S₀ := S₀) (S₁ := S₁)
        (ps := ps) (hvs := hvs) (fun s t r hm hg => h s t r (.tail _ hm) hg)
    | some _ =>
      dsimp only
      cases hvs with
      | nil => exact .rfl
      | cons hv hvs' =>
        have hS := h σ τ R (.head _) (by simp [hgb])
        have htl := absProjMutInputs_congr_symCtx' (GF := GF) (γt := γt) (S₀ := S₀) (S₁ := S₁)
          (ps := ps) (hvs := hvs') (fun s t r hm hg => h s t r (.tail _ hm) hg)
        dsimp only [projMutAtom]; rw [hS]; exact BI.sep_mono .rfl htl
  | .projBorrows _ _ _ :: ps, hvs, h | .pendingProjLoans _ _ _ :: ps, hvs, h
  | .pendingProjBorrows _ _ _ :: ps, hvs, h =>
    absProjMutInputs_congr_symCtx' (ps := ps) (hvs := hvs) (fun s t r hm hg => h s t r (.tail _ hm) hg)

private theorem absProjShrInputs_congr_symCtx' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ σ τ R, AbsProj.projLoans σ τ R ∈ ps → S₁ σ = S₀ σ) →
      absProjShrInputs (GF := GF) γt S₀ ps ⊢ absProjShrInputs γt S₁ ps
  | [], _ => .rfl
  | .projLoans σ τ R :: ps, h => by
    dsimp only [absProjShrInputs, projShrAtom]
    rw [h σ τ R (.head _)]
    exact BI.sep_mono .rfl (absProjShrInputs_congr_symCtx' (ps := ps) (fun s t r hm => h s t r (.tail _ hm)))
  | .projBorrows _ _ _ :: ps, h | .pendingProjLoans _ _ _ :: ps, h
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjShrInputs_congr_symCtx' (ps := ps) (fun s t r hm => h s t r (.tail _ hm))

private theorem OwnValLoanFrac.of_optShrTok' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} {ℓ : Loan} (τ : Ty) {q : PosFrac} {hv : DataVal}
    (hS : ∃ u_pl, S ℓ = some (u_pl, hv)) :
    optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) ⊢
      OwnValLoanFrac γt L S ρ (FracMap.single ℓ q.toShrFrac) FracMap.empty (.borrowShr ℓ τ) (.borrowShr (L ℓ)) hv S_sym := by
  dsimp only [optShrTok, OwnValLoanFrac]
  iintro ⟨%a_pl, %u_pl, %hv_s, %hSℓ, Hshr, #Haddr⟩
  rcases hS with ⟨u_pl', hS'⟩
  have heq : hv = hv_s := by rw [hS'] at hSℓ; exact (Prod.mk.inj (Option.some.inj hSℓ)).2
  subst heq
  iexists q, a_pl, u_pl, hv; iframe Hshr Haddr; ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩

private theorem zip_eq_zip_take_left {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.zip ys = xs.zip (ys.take xs.length)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons,
      zip_eq_zip_take_left xs ys]

private theorem countP_waitsOn_removeAbs_map (f : RegionAbs → RegionAbs)
    (hf_id : ∀ B, (f B).absId = B.absId) (hf_w : ∀ B, (f B).waitsOn = B.waitsOn)
    (aid : AbsId) : ∀ xs : List RegionAbs,
    ((xs.map f).filter (fun C => C.absId != aid)).countP (fun C => C.waitsOn.contains aid) =
      (xs.filter (fun C => C.absId != aid)).countP (fun C => C.waitsOn.contains aid)
  | [] => rfl
  | B :: xs => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, hf_id]
    cases C_ne : (B.absId != aid)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact countP_waitsOn_removeAbs_map f hf_id hf_w aid xs
    · simp only [↓reduceIte, List.countP_cons, hf_w, countP_waitsOn_removeAbs_map f hf_id hf_w aid xs]

private theorem forall₂_mem_imp' {α β : Type} {l₁ : List α} {l₂ : List β}
    {R S : α → β → Prop} (h : List.Forall₂ R l₁ l₂)
    (himp : ∀ a ∈ l₁, ∀ b, R a b → S a b) : List.Forall₂ S l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | @cons a b _ _ ha _ ih => exact .cons (himp a (.head _) b ha) (ih fun a' ha' => himp a' (.tail _ ha'))

private theorem ReleaseAbsValsI.abs_props' {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    (∀ z ∈ vs, ∀ ℓ, z.containsLoanShr ℓ = Bool.false) ∧
    vs.flatMap activeLoanMutTys = [] ∧
    (vs.flatMap activeBorrowMutTys).length = pairs.length ∧
    (∀ q ∈ shrPairs, Val.borrowShr q.2.1 q.2.2 ∈ vs) := by
  have hnb_cs : ∀ z : Val, z.hasNoLoansOrBorrows = Bool.true → ∀ ℓ, z.containsLoanShr ℓ = Bool.false := fun z hz ℓ => by
    induction z <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
  have hnb_lm : ∀ z : Val, z.hasNoLoansOrBorrows = Bool.true → activeLoanMutTys z = [] := fun z hz => by
    induction z <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]
  have hnb_bm : ∀ z : Val, z.hasNoLoansOrBorrows = Bool.true → activeBorrowMutTys z = [] := fun z hz => by
    induction z <;> simp_all [Val.hasNoLoansOrBorrows, activeBorrowMutTys]
  induction hrel with
  | nil _ => exact ⟨by simp, rfl, rfl, by simp⟩
  | plain hnl _ ih =>
    rcases ih with ⟨hshr, hlm, hbm, hmem⟩
    refine ⟨fun z hz ℓ => ?_, ?_, ?_, fun q hq => .tail _ (hmem q hq)⟩
    · rcases List.mem_cons.mp hz with rfl | htl; exact hnb_cs _ hnl ℓ; exact hshr z htl ℓ
    · simp [hnb_lm _ hnl, hlm]
    · simp [hnb_bm _ hnl, hbm]
  | sharedBorrow _ _ ih =>
    rcases ih with ⟨hshr, hlm, hbm, hmem⟩
    refine ⟨fun z hz ℓ => ?_, ?_, ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | htl; rfl; exact hshr z htl ℓ
    · simp [activeLoanMutTys, hlm]
    · simp [activeBorrowMutTys, hbm]
    · rcases List.mem_cons.mp hq with rfl | htl; exact .head _; exact .tail _ (hmem q htl)
  | mutBorrow _ _ _ _ _ hpl _ ih =>
    rcases ih with ⟨hshr, hlm, hbm, hmem⟩
    have hnl := Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl
    refine ⟨fun z hz ℓ => ?_, ?_, ?_, fun q hq => .tail _ (hmem q hq)⟩
    · rcases List.mem_cons.mp hz with rfl | htl; exact hnb_cs _ hnl ℓ; exact hshr z htl ℓ
    · simp [activeLoanMutTys, hnb_lm _ hnl, hlm]
    · simp [activeBorrowMutTys, hbm]

private theorem ReleaseAbsValsI.mem_shrPairs_of_containsBorrowShrRes'
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsBorrowShrRes ℓ = Bool.true) :
    ∃ u₀ τ₀, (u₀, ℓ, τ₀) ∈ shrPairs := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsBorrowShrRes ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowShrRes]
  induction hrel with
  | nil _ => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl; · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hcz; subst hcz; exact ⟨u₀, τ₀, .head _⟩
    · obtain ⟨u₁, τ₁, hm⟩ := ih htl; exact ⟨u₁, τ₁, .tail _ hm⟩
  | @mutBorrow _ _ _ v' _ _ _ _ _ _ _ _ _ _ _ hpl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · dsimp only [Val.containsBorrowShrRes] at hcz
      rw [hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl)] at hcz; cases hcz
    · exact ih htl

private theorem State.containsSym_set_of_none' {Ω : State} {id : Ident} {w : Val} {σ : SymId}
    (hnone : Ω id = none) (hc : Ω.containsSym σ) : (Ω.set id w).containsSym σ := by
  rcases hc with ⟨id', v, hid, hv⟩ | ⟨B, hB, hv⟩
  · refine .inl ⟨id', v, ?_, hv⟩
    rw [State.set_ne _ _ (fun he => by subst he; rw [hnone] at hid; cases hid)]
    exact hid
  · exact .inr ⟨B, by simpa [State.set] using hB, hv⟩

private theorem ReleaseAbsValsI.not_containsValsSym' {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) {σ : SymId}
    (hcs : Ω.containsSym σ) (hnv : ¬ Ω.containsValsSym σ) :
    ¬ Ω'.containsValsSym σ := by
  induction h with
  | nil _ => exact hnv
  | plain _ _ ih => exact ih hcs hnv
  | sharedBorrow hfresh _ ih =>
    refine ih (State.containsSym_set_of_none' hfresh hcs) ?_
    intro hc
    rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
    · simp [Val.containsSym] at hwc
    · exact hnv hΩc
  | mutBorrow hfreshA hfreshS _ _ _ _ _ ih =>
    refine ih (State.containsSym_set_of_none' hfreshA hcs) ?_
    intro hc
    rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
    · simp only [Val.containsSym, beq_iff_eq] at hwc
      exact hfreshS (hwc ▸ hcs)
    · exact hnv hΩc

private theorem ReleaseAbsProjsI.projBorrows_not_in_projs' {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links)
    {σ : SymId} {τ : Ty} {R : List RegionVar}
    (hm : AbsProj.projBorrows σ τ R ∈ ps)
    (hnl : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) : False := by
  induction hrel with
  | nil _ => cases hm
  | projBorrows hanc _ hprojs _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      have hA_anc := List.mem_of_find?_eq_some hanc
      exact hnl _ hA_anc (.projLoans σ _ _)
        (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_right _ (.head _))) rfl rfl
    · refine ih htl (fun B hB p hp hpl => ?_)
      dsimp only [State.updateAbsProjs] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      split at hp
      · have hA_anc := List.mem_of_find?_eq_some hanc
        refine hnl _ hA_anc p ?_ hpl
        rw [hprojs]
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      · exact hnl B₀ hB₀ p hp hpl
  | projBorrowsEmpty hanc _ hprojs _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      have hA_anc := List.mem_of_find?_eq_some hanc
      exact hnl _ hA_anc (.projLoans σ _ _)
        (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_right _ (.head _))) rfl rfl
    · refine ih htl (fun B hB p hp hpl => ?_)
      dsimp only [State.updateAbsProjs] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      split at hp
      · have hA_anc := List.mem_of_find?_eq_some hanc
        refine hnl _ hA_anc p ?_ hpl
        rw [hprojs]
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      · exact hnl B₀ hB₀ p hp hpl

private theorem ReleaseAbsProjsI.preserves_projBorrows_noProjLoans' {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (hall : Ω.AllUniqueAbs)
    {σ : SymId} (hbor : ∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs)
    (hnol : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) :
    (∃ B ∈ Ω'.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) ∧
      (∀ B ∈ Ω'.abs, ∀ p ∈ B.projs, p.isProjLoans = Bool.true → p.symId ≠ σ) := by
  induction hrel with
  | nil _ => exact ⟨hbor, hnol⟩
  | @projBorrows Ω_c _ _ _ _ _ _ _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ _ ih
  | @projBorrowsEmpty Ω_c _ _ _ _ _ _ _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ _ ih =>
    have hall_next : (Ω_c.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs :=
      by unfold State.AllUniqueAbs; rw [State.abs_map_absId_updateAbsProjs]; exact hall
    refine ih hall_next ?_ ?_
    · obtain ⟨B, hB, τ_b, R_b, hpB⟩ := hbor
      refine ⟨_, List.mem_map_of_mem hB, τ_b, R_b, ?_⟩
      by_cases hBeq : (B.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte]
        have hAncId : A_anc.absId = ancId := by simpa [State.findAbs?] using List.find?_some hanc
        have hA_anc : A_anc ∈ Ω_c.abs := List.mem_of_find?_eq_some hanc
        have hBeqA : B = A_anc :=
          abs_eq_of_nodup_absId hall hB hA_anc ((beq_iff_eq.mp hBeq).trans hAncId.symm)
        subst hBeqA
        rw [hprojs] at hpB
        rcases List.mem_append.mp hpB with h1 | h1
        · rcases List.mem_append.mp h1 with h1' | hfalse
          · exact List.mem_append_left _ h1'
          · simp only [List.mem_singleton] at hfalse; cases hfalse
        · exact List.mem_append_right _ h1
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact hpB
    · intro B hB p hp hpl
      dsimp only [State.updateAbsProjs] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : (B₀.absId == ancId) = Bool.true
      · simp only [hBeq, ↓reduceIte] at hp
        have hA_anc : A_anc ∈ Ω_c.abs := List.mem_of_find?_eq_some hanc
        refine hnol A_anc hA_anc p ?_ hpl
        rw [hprojs]
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hp
        exact hnol B₀ hB₀ p hp hpl

private theorem BindShrReleasesITree.findSharedLoanVal?_of_mem' {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_rem : State} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R}
    (hshr : BindShrReleasesITree Ω_rem shrPairs k k_shr) {q : Unnamed × Loan × Ty}
    (hm : q ∈ shrPairs) : (Ω_rem.findSharedLoanVal? q.2.1).isSome = Bool.true := by
  induction hshr with
  | nil _ => cases hm
    | cons hev htl ih =>
      rcases List.mem_cons.mp hm with rfl | hmem
      · cases hev; rename_i hfind _; rw [hfind]; rfl
      · exact ih hmem

private theorem evalValData_congr_sym {Ω₀ Ω₁ : State} {ρ₀ ρ₁ : DataEnv} {v : Val} {res : Option DataVal}
    (hshr : ∀ ℓ, Ω₁.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₁.lookup? (.sym σ) = ρ₀.lookup? (.sym σ))
    (hev : EvalValData Ω₀ ρ₀ v res) :
    EvalValData Ω₁ ρ₁ v res := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => rw [← hsym]; exact .sym σ τ
  | symB σ τ => rw [← hsym]; exact .symB σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hfind _ ih => exact .borrowShr τ (by rw [hshr]; exact hfind) ih
  | borrowRes τ hfind _ ih => exact .borrowRes τ (by rw [hshr]; exact hfind) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem BindShrReleasesEnvI.exists_of_eval' {Eff : LeanDev.ITree.Effect} {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ : SemEnv Eff}
    (hnd : (shrPairs.map Prod.fst).Nodup)
    (heval : ∀ p ∈ shrPairs, ∃ hv, EvalValData Ω_rem ρ.vars (.borrowShr p.2.1 p.2.2) (some hv)) :
    ∃ ρ_out : SemEnv Eff, BindShrReleasesEnvI Ω_rem shrPairs ρ ρ_out ∧
      (∀ σ, ρ_out.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) ∧
      (∀ x, (∀ q ∈ shrPairs, x ≠ .anon q.1) → ρ_out.vars.lookup? x = ρ.vars.lookup? x) ∧
      (∀ a, ρ_out.getBack a = ρ.getBack a) ∧
      (∀ p ∈ shrPairs, ∃ hv, EvalValData Ω_rem ρ.vars (.borrowShr p.2.1 p.2.2) (some hv) ∧
        ρ_out.vars.lookup? (.anon p.1) = some hv) := by
  induction shrPairs generalizing ρ with
  | nil => exact ⟨ρ, .nil ρ, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => nomatch h⟩
  | cons p rest ih =>
    rcases p with ⟨u, ℓ, τ⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hv, hev⟩ := heval (u, ℓ, τ) (.head _)
    let ρ₁ := ρ.setVarOpt (.anon u) (some hv)
    have hrest_ev : ∀ q ∈ rest, ∃ hv', EvalValData Ω_rem ρ₁.vars (.borrowShr q.2.1 q.2.2) (some hv') := by
      intro q hq
      obtain ⟨hv', h'⟩ := heval q (.tail _ hq)
      exact ⟨hv', evalValData_congr_sym (fun _ => rfl)
        (fun σ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set]) h'⟩
    obtain ⟨ρ_out, hbind, hsym, hunk, hback, hmem⟩ := ih hnd.2 hrest_ev
    refine ⟨ρ_out, .cons hev hbind, fun σ => ?_, fun x hx => ?_, fun a => ?_, fun q hq => ?_⟩
    · exact (hsym σ).trans (by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set])
    · exact (hunk x fun q hq => hx q (.tail _ hq)).trans (by
        simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set, hx _ (.head _)])
    · exact (hback a).trans rfl
    · rcases List.mem_cons.mp hq with rfl | htl
      · refine ⟨hv, hev, (hunk (.anon u) fun q hq => ?_).trans (by simp [ρ₁, SemEnv.setVarOpt])⟩
        intro heq; exact hnd.1 (List.mem_map.mpr ⟨q, hq, (VarKey.anon.inj heq).symm⟩)
      · obtain ⟨hv', hev', hlook'⟩ := hmem q htl
        obtain ⟨hv₀, hev₀⟩ := heval q (.tail _ htl)
        have hd := EvalValData.det hev' (evalValData_congr_sym (fun _ => rfl)
          (fun σ => by simp [ρ₁, SemEnv.setVarOpt, DataEnv.lookup?_set]) hev₀)
        cases hd
        exact ⟨hv', hev₀, hlook'⟩

private theorem vars_applyProjLinksITree' {Eff : LeanDev.ITree.Effect}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {links : List ProjReleaseLink} {ρ ρ' : SemEnv Eff}
    (h : applyProjLinksITree outTable links ρ = some ρ') :
    ρ'.vars = ρ.vars := by
  induction links generalizing ρ with
  | nil => simp only [applyProjLinksITree, Option.some.injEq] at h; subst h; rfl
  | cons link rest ih =>
    dsimp only [applyProjLinksITree] at h
    cases hb : ρ.getBack link.ancId with
    | none => rw [hb] at h; cases h
    | some backAnc => rw [hb] at h; exact (ih h).trans rfl

private theorem applyProjLinksITree_eq_getBack' {Eff : LeanDev.ITree.Effect}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {links : List ProjReleaseLink} {ρ₁ ρ₂ ρ₁' ρ₂' : SemEnv Eff}
    (hgb : ∀ a, ρ₁.getBack a = ρ₂.getBack a)
    (h₁ : applyProjLinksITree outTable links ρ₁ = some ρ₁')
    (h₂ : applyProjLinksITree outTable links ρ₂ = some ρ₂') :
    ∀ a, ρ₁'.getBack a = ρ₂'.getBack a := by
  induction links generalizing ρ₁ ρ₂ with
  | nil => simp only [applyProjLinksITree, Option.some.injEq] at h₁ h₂; subst h₁ h₂; exact hgb
  | cons link rest ih =>
    dsimp only [applyProjLinksITree] at h₁ h₂
    cases hb₁ : ρ₁.getBack link.ancId with
    | none => rw [hb₁] at h₁; cases h₁
    | some b₁ =>
      have hb₂ : ρ₂.getBack link.ancId = some b₁ := (hgb link.ancId).symm.trans hb₁
      rw [hb₁] at h₁; rw [hb₂] at h₂
      refine ih (fun a => ?_) h₁ h₂
      by_cases he : a = link.ancId
      · simp [SemEnv.getBack_setBack, he]
      · simp [SemEnv.getBack_setBack, he, hgb a]

private theorem filterMap_projLoansSlotData?_nil_of_noProjLoans' :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      ps.filterMap AbsProj.projLoansSlotData? = []
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have htl := filterMap_projLoansSlotData?_nil_of_noProjLoans' (ps := ps) fun q hq => h q (.tail _ hq)
    cases p with
    | projLoans _ _ _ => simp [AbsProj.isProjLoans] at hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simpa [AbsProj.projLoansSlotData?] using htl

private theorem updateAbsProjs_abs_map_absId' (Ω : State) (ancId : AbsId) (projs' : List AbsProj) :
    (Ω.updateAbsProjs ancId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsProjs, List.map_map]
  congr 1; funext A; dsimp only [Function.comp_def]
  by_cases h : A.absId == ancId <;> simp [h]

private theorem inSlotData_nodup_remove' (A_anc : RegionAbs)
    (pre suf : List AbsProj) (σ : SymId) (τ' : Ty) (R' : List RegionVar)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hin0 : A_anc.inSlotData.Nodup) :
    ({ A_anc with projs := pre ++ suf }).inSlotData.Nodup := by
  simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, RegionAbs.loansMutData, hprojs,
    List.filterMap_append, List.filterMap_cons, AbsProj.projLoansSlotData?] at hin0 ⊢
  cases hgb : giveBackDataTy? R' τ' with
  | none => simp only [hgb, Option.map_none, List.filterMap_nil, List.append_nil] at hin0; exact hin0
  | some dty =>
    simp only [hgb, Option.map_some, List.filterMap_nil] at hin0
    have hsub : (A_anc.vals.flatMap Val.activeLoansMutData |>.map (fun x => (SlotKey.loan x.1, x.2)) |>.append
        (pre.filterMap AbsProj.projLoansSlotData? ++ suf.filterMap AbsProj.projLoansSlotData?)).Sublist
        (A_anc.vals.flatMap Val.activeLoansMutData |>.map (fun x => (SlotKey.loan x.1, x.2)) |>.append
          (pre.filterMap AbsProj.projLoansSlotData? ++ [(SlotKey.symProj σ R', dty)] ++
            suf.filterMap AbsProj.projLoansSlotData?)) := by
      refine List.Sublist.append (.refl _) ?_
      rw [List.append_assoc]
      exact List.Sublist.append (.refl _) (by simp)
    simpa [RegionAbs.loansMutData] using hsub.nodup hin0

private theorem lookupSlotDataVal_zip_mid' (preSlots sufSlots : List (SlotKey × DataTy))
    (k : SlotKey) (dty : DataTy) (preHVs sufHVs : List DataVal) (dv : DataVal)
    (hnd : (preSlots ++ (k, dty) :: sufSlots).Nodup)
    (hlen_pre : preSlots.length = preHVs.length) :
    lookupSlotDataVal ((preSlots ++ (k, dty) :: sufSlots).zip (preHVs ++ dv :: sufHVs)) (k, dty) = dv := by
  have hnot : (k, dty) ∉ preSlots := fun hm =>
    (List.nodup_append.mp hnd).2.2 (k, dty) hm (k, dty) (.head _) rfl
  have hzip : (preSlots ++ (k, dty) :: sufSlots).zip (preHVs ++ dv :: sufHVs) =
      preSlots.zip preHVs ++ ((k, dty), dv) :: sufSlots.zip sufHVs := by
    rw [List.zip_append hlen_pre, List.zip_cons_cons]
  have hnone : (preSlots.zip preHVs).findSome? (fun (q, d) => if q == (k, dty) then some d else none) = none := by
    rw [List.findSome?_eq_none_iff]
    rintro ⟨q, d⟩ hmem
    have hq_in : q ∈ preSlots := (List.of_mem_zip hmem).1
    have hne : q ≠ (k, dty) := fun he => hnot (he ▸ hq_in)
    simp [hne]
  simp only [lookupSlotDataVal, hzip, List.findSome?_append, hnone, Option.none_or,
    List.findSome?_cons, beq_self_eq_true, ↓reduceIte]

private theorem bindEndAbsPairs_getBack' {Eff : LeanDev.ITree.Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff) (a : AbsId) :
    (bindEndAbsPairs outVals pairs j ρ).getBack a = ρ.getBack a := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons p rest ih => exact ih (j + 1) _

private theorem bindEndAbsPairs_lookup_ne' {Eff : LeanDev.ITree.Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff) {x : VarKey}
    (hx : ∀ p ∈ pairs, x ≠ .sym p.2.1 ∧ x ≠ .anon p.1) :
    (bindEndAbsPairs outVals pairs j ρ).vars.lookup? x = ρ.vars.lookup? x := by
  induction pairs generalizing j ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    refine (ih (j + 1) _ fun q hq => hx q (.tail _ hq)).trans ?_
    simp [SemEnv.setVar, DataEnv.lookup?_set, (hx _ (.head _)).1, (hx _ (.head _)).2]

private theorem bindEndAbsPairs_forall₂' {Eff : LeanDev.ITree.Effect} (outVals : List DataVal)
    (pairs : List (Unnamed × SymId × Ty)) (j : Nat) (ρ : SemEnv Eff)
    (hnd_u : (pairs.map Prod.fst).Nodup) (hnd_sym : (pairs.map fun p => p.2.1).Nodup)
    (hlen : j + pairs.length ≤ outVals.length) :
    List.Forall₂ (fun p hv =>
      (bindEndAbsPairs outVals pairs j ρ).vars.lookup? (.sym p.2.1) = some hv ∧
      (bindEndAbsPairs outVals pairs j ρ).vars.lookup? (.anon p.1) = some hv)
      pairs ((outVals.drop j).take pairs.length) := by
  induction pairs generalizing j ρ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    rw [List.map_cons, List.nodup_cons] at hnd_u hnd_sym
    simp only [List.length_cons] at hlen ⊢
    have hlt : j < outVals.length := by omega
    have htake : (outVals.drop j).take (rest.length + 1) =
        outVals[j] :: (outVals.drop (j + 1)).take rest.length := by
      have hdrop : outVals.drop j = outVals[j] :: outVals.drop (j + 1) := by
        simp
      rw [hdrop]; rfl
    rw [htake]; dsimp only [bindEndAbsPairs]
    refine .cons ⟨?_, ?_⟩ (ih (j + 1) _ hnd_u.2 hnd_sym.2 (by omega))
    · rw [bindEndAbsPairs_lookup_ne' _ _ _ _ fun q hq => ⟨fun h => hnd_sym.1 (List.mem_map.mpr ⟨q, hq, (VarKey.sym.inj h).symm⟩), (VarKey.noConfusion ·)⟩]
      simp [SemEnv.setVar, DataEnv.lookup?_set, List.getElem?_eq_getElem hlt]
    · rw [bindEndAbsPairs_lookup_ne' _ _ _ _ fun q hq => ⟨(VarKey.noConfusion ·), fun h => hnd_u.1 (List.mem_map.mpr ⟨q, hq, (VarKey.anon.inj h).symm⟩)⟩]
      simp [SemEnv.setVar, DataEnv.lookup?_set, List.getElem?_eq_getElem hlt]

private theorem ExtSymCtxPin.of_endAbstraction' {S_sym_ext S_sym S_sym_mid : SymCtx}
    {Ω Ω_mid Ω' : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    (hExt : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hmemA : A ∈ Ω.abs) (hnd_abs : (Ω.abs.map RegionAbs.absId).Nodup)
    (hall_mid : Ω_mid.AllUniqueAbs)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (hS_keep : ∀ s, (¬ (Ω.removeAbs A.absId).FreshSym s ∨ ∃ p ∈ A.projs, p.symId = s) → S_sym_mid s = S_sym s) :
    ExtSymCtxPin S_sym_ext S_sym_mid Ω' := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ_b, R_b, hpB⟩, hnl, hnv, hss⟩ := hExt σ sr hs
  have hnl_mid : ∀ C ∈ Ω_mid.abs, ∀ p ∈ C.projs, p.isProjLoans = Bool.true → p.symId ≠ σ := by
    intro C hC p hp hpl
    rw [ReleaseAbsValsI.abs_eq hrel] at hC
    exact hnl C (List.mem_filter.mp hC).1 p hp hpl
  have hBne : B.absId ≠ A.absId := fun hBA => by
    have hEq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA
    subst B
    exact ReleaseAbsProjsI.projBorrows_not_in_projs' hrelProjs hpB hnl_mid
  have hB_rem : B ∈ (Ω.removeAbs A.absId).abs :=
    List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBne⟩
  have hcs_rem : (Ω.removeAbs A.absId).containsSym σ :=
    .inr ⟨B, hB_rem, by
      dsimp only [RegionAbs.containsSym, RegionAbs.containsProjsSym]
      rw [Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨.projBorrows σ τ_b R_b, hpB, by simp [AbsProj.containsSym]⟩⟩
  have hbor_mid : ∃ C ∈ Ω_mid.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ C.projs :=
    ⟨B, (ReleaseAbsValsI.abs_eq hrel).symm ▸ hB_rem, τ_b, R_b, hpB⟩
  obtain ⟨hbor', hnl'⟩ :=
    ReleaseAbsProjsI.preserves_projBorrows_noProjLoans' hrelProjs hall_mid hbor_mid hnl_mid
  refine ⟨hbor', hnl', ?_, (hS_keep σ (.inl fun hfr => hfr hcs_rem)).trans hss⟩
  have hnv_rem : ¬ (Ω.removeAbs A.absId).containsValsSym σ := by
    intro hc; apply hnv
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨C, hC, hv⟩
    · exact .inl ⟨id, v, hg, hv⟩
    · exact .inr ⟨C, (List.mem_filter.mp hC).1, hv⟩
  have hnv_mid := ReleaseAbsValsI.not_containsValsSym' hrel hcs_rem hnv_rem
  intro hc'
  apply hnv_mid
  rcases hc' with ⟨id, v, hg, hv⟩ | ⟨C', hC', hv⟩
  · exact .inl ⟨id, v, (ReleaseAbsProjsI.env_eq hrelProjs id) ▸ hg, hv⟩
  · obtain ⟨C, hC, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 C' hC'
    exact .inr ⟨C, hC, by simpa [RegionAbs.containsValsSym, hvals] using hv⟩

end EndAbsPureHelpers

/-! ## Section 2: `OwnAbsEntryNested` Lemmas (`releaseProj'`, `releaseProjEmpty`) -/

section NestedAbsProjOps

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem lookupSlotDataVal_append_childOut {pid cid : AbsId} {i : Nat} {dty : DataTy}
    {applied : List ((SlotKey × DataTy) × DataVal)}
    {pfx₀ pfx₁ sfx : List ((SlotKey × DataTy) × DataVal)}
    (hp₀ : ∀ e ∈ pfx₀, e.1.1 ≠ SlotKey.childOut pid cid i)
    (hp₁ : ∀ e ∈ pfx₁, e.1.1 ≠ SlotKey.childOut pid cid i) :
    lookupSlotDataVal (applied ++ (pfx₀ ++ sfx)) (SlotKey.childOut pid cid i, dty) =
      lookupSlotDataVal (applied ++ (pfx₁ ++ sfx)) (SlotKey.childOut pid cid i, dty) := by
  have hnone : ∀ (l : List ((SlotKey × DataTy) × DataVal)),
      (∀ e ∈ l, e.1.1 ≠ SlotKey.childOut pid cid i) →
      l.findSome? (fun x => if (x.1 == (SlotKey.childOut pid cid i, dty)) = Bool.true then some x.2 else none) = none := by
    intro l hl
    rw [List.findSome?_eq_none_iff]
    rintro ⟨⟨k', d'⟩, v'⟩ hm
    have hne : k' ≠ SlotKey.childOut pid cid i := hl _ hm
    have hb : ((k', d') == (SlotKey.childOut pid cid i, dty)) = Bool.false :=
      beq_false_of_ne (fun he => hne (congrArg Prod.fst he))
    simp [hb]
  dsimp only [lookupSlotDataVal]
  simp only [List.findSome?_append, hnone pfx₀ hp₀, hnone pfx₁ hp₁, Option.none_or]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem inSlotData_no_childOut (A : RegionAbs) (hvs : List DataVal) (pid cid : AbsId) (i : Nat) :
    ∀ e ∈ A.inSlotData.zip hvs, e.1.1 ≠ SlotKey.childOut pid cid i := by
  intro e he heq
  have he1 := (List.of_mem_zip he).1
  simp only [RegionAbs.inSlotData, List.mem_append, List.mem_map] at he1
  rcases he1 with ⟨p, _, hp_eq⟩ | hm
  · rw [← hp_eq] at heq; cases heq
  · simp only [RegionAbs.projLoansData, List.mem_filterMap] at hm
    obtain ⟨p, _, hp_p⟩ := hm
    cases p <;> simp [AbsProj.projLoansSlotData?] at hp_p
    obtain ⟨_, _, hp_eq⟩ := hp_p
    rw [← hp_eq] at heq; cases heq

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrInputs_remove_projLoans {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) (pre suf : List AbsProj) :
    absProjShrInputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) ⊣⊢
      projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
  induction pre with
  | nil => exact ⟨.rfl, .rfl⟩
  | cons q _ ih =>
    cases q with
    | projLoans _ _ _ =>
      dsimp only [List.cons_append, absProjShrInputs]
      exact (BI.sep_congr_right ih).trans BI.sep_left_comm
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absProjShrInputs]; exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrOutputs_remove_projLoans {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) (pre suf : List AbsProj) :
    absProjShrOutputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) =
      absProjShrOutputs γt S_sym (pre ++ suf) := by
  induction pre with
  | nil => rfl
  | cons q _ ih =>
    cases q with
    | projBorrows _ _ _ => dsimp only [List.cons_append, absProjShrOutputs]; rw [ih]
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absProjShrOutputs]; exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutOutputs_remove_projLoans {γt : LLBC.ThreadId} {S_sym : SymCtx}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) :
    ∀ (pre suf : List AbsProj) (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
        absProjMutOutputs γt S_sym (pre ++ suf) hvs
  | [], _, _ => rfl
  | .projBorrows _ τq Rq :: pre, suf, hvs => by
    dsimp only [List.cons_append, absProjMutOutputs]
    cases giveBackDataTy? Rq τq with
    | none => dsimp only; exact absProjMutOutputs_remove_projLoans σ τ' R' pre suf hvs
    | some _ =>
      dsimp only
      cases hvs with
      | nil => rfl
      | cons _ hvs' => dsimp only; rw [absProjMutOutputs_remove_projLoans σ τ' R' pre suf hvs']
  | .projLoans _ _ _ :: pre, suf, hvs | .pendingProjLoans _ _ _ :: pre, suf, hvs
  | .pendingProjBorrows _ _ _ :: pre, suf, hvs =>
    absProjMutOutputs_remove_projLoans σ τ' R' pre suf hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_remove_projLoans {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) (pre suf : List AbsProj) :
    absPendingProjShrInputs (GF := GF) γt ctx (pre ++ [.projLoans σ τ' R'] ++ suf) =
      absPendingProjShrInputs γt ctx (pre ++ suf) := by
  induction pre with
  | nil => rfl
  | cons q _ ih =>
    cases q with
    | pendingProjLoans _ _ _ => dsimp only [List.cons_append, absPendingProjShrInputs]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absPendingProjShrInputs]; exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_remove_projLoans {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) :
    ∀ (pre suf : List AbsProj) (hvs : List DataVal),
      absPendingProjInputs (GF := GF) γt ctx (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
        absPendingProjInputs γt ctx (pre ++ suf) hvs
  | [], _, _ => rfl
  | .pendingProjLoans _ τq Rq :: pre, suf, hvs => by
    dsimp only [List.cons_append, absPendingProjInputs]
    cases giveBackDataTy? Rq τq with
    | none => dsimp only; rw [absPendingProjInputs_remove_projLoans σ τ' R' pre suf hvs]
    | some _ =>
      dsimp only
      cases hvs with
      | nil => rfl
      | cons _ hvs' => dsimp only; rw [absPendingProjInputs_remove_projLoans σ τ' R' pre suf hvs']
  | .projLoans _ _ _ :: pre, suf, hvs | .projBorrows _ _ _ :: pre, suf, hvs
  | .pendingProjBorrows _ _ _ :: pre, suf, hvs =>
    absPendingProjInputs_remove_projLoans σ τ' R' pre suf hvs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_remove_projLoans {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    (σ : SymId) (τ' : Ty) (R' : List RegionVar) (pre suf : List AbsProj) :
    absPendingProjShrOutputs (GF := GF) γt M ctx (pre ++ [.projLoans σ τ' R'] ++ suf) =
      absPendingProjShrOutputs γt M ctx (pre ++ suf) := by
  induction pre with
  | nil => rfl
  | cons q _ ih =>
    cases q with
    | pendingProjBorrows _ _ _ => dsimp only [List.cons_append, absPendingProjShrOutputs]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      dsimp only [List.cons_append, absPendingProjShrOutputs]; exact ih

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_remove_projLoans {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    (tbl : List ((SlotKey × DataTy) × DataVal)) (σ : SymId) (τ' : Ty) (R' : List RegionVar) :
    ∀ (pre suf : List AbsProj) (hvs : List DataVal),
      absPendingProjOutputs (GF := GF) γt M ctx tbl (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
        absPendingProjOutputs γt M ctx tbl (pre ++ suf) hvs
  | [], _, _ => rfl
  | .pendingProjBorrows _ τq Rq :: pre, suf, hvs => by
    dsimp only [List.cons_append, absPendingProjOutputs]
    cases giveBackDataTy? Rq τq with
    | none => dsimp only; rw [absPendingProjOutputs_remove_projLoans tbl σ τ' R' pre suf hvs]
    | some _ =>
      dsimp only
      cases hvs with
      | nil => rfl
      | cons _ hvs' => dsimp only; rw [absPendingProjOutputs_remove_projLoans tbl σ τ' R' pre suf hvs']
  | .projLoans _ _ _ :: pre, suf, hvs | .projBorrows _ _ _ :: pre, suf, hvs
  | .pendingProjLoans _ _ _ :: pre, suf, hvs =>
    absPendingProjOutputs_remove_projLoans tbl σ τ' R' pre suf hvs

theorem InterpAbsNested.releaseProj {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List AbsProj} {σ : SymId} {τ' : Ty}
    {R' : List RegionVar} {dty : DataTy} {link : ProjReleaseLink}
    {dv_child : DataVal} {ResShr ResMut : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = some dty)
    (hlink_before : link.inSlotsBefore = A.inSlotData)
    (hlink_after : link.inSlotsAfter = ({ A with projs := pre ++ suf }).inSlotData)
    (hlink_ancSlot : link.ancSlot = .symProj σ R')
    (hlink_dty : link.dty = dty)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
    (hnd : ({ A with projs := pre ++ suf }.inSlotData).Nodup)
    (hloanChild : ∀ ℓ₁ k, ctx.loanChildSlot? ℓ₁ = some k → ∃ pid cid i, k = .childOut pid cid i)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R')
    (hres_mut : ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym ctx { A with projs := pre ++ suf }
        (wrapBackSlot link dv_child v_back) q_req rawHeld appliedTable
        iprop(ResShr ∗ projShrHeld) iprop(ResMut ∗ projMutHeld) resHeld f_out
        extraOuts extraIn extraShrOuts extraShrIn := by
  let A' : RegionAbs := { A with projs := pre ++ suf }
  let preMutSlots := A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)) ++
    pre.filterMap AbsProj.projLoansSlotData?
  let sufMutSlots := suf.filterMap AbsProj.projLoansSlotData?
  have hin_A : A.inSlotData = preMutSlots ++ [(.symProj σ R', dty)] ++ sufMutSlots := by
    simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, hprojs,
      List.filterMap_append, List.filterMap_cons, AbsProj.projLoansSlotData?,
      hgb, Option.map_some, List.filterMap_nil, preMutSlots, sufMutSlots, List.append_assoc]
  have hin_A' : A'.inSlotData = preMutSlots ++ sufMutSlots := by
    simp only [A', RegionAbs.inSlotData, RegionAbs.projLoansData,
      RegionAbs.loansMutData, List.filterMap_append, preMutSlots, sufMutSlots, List.append_assoc]
  have hnot_slot : (.symProj σ R', dty) ∉ preMutSlots ++ sufMutSlots := by
    intro hmem; rw [← hin_A'] at hmem
    simp only [A', RegionAbs.inSlotData, RegionAbs.projLoansData,
      List.mem_append, List.mem_map, List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨_, _⟩, _, heq⟩ | ⟨p, hp, hslot⟩
    · cases heq
    · cases p with
      | projLoans σ₁ τ₁ R₁ =>
        simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hslot
        obtain ⟨_, _, heq⟩ := hslot
        have h1 : σ₁ = σ ∧ R₁ = R' := by
          have hk := congrArg Prod.fst heq
          exact ⟨(SlotKey.symProj.inj hk).1, (SlotKey.symProj.inj hk).2⟩
        exact huniqSlot (.projLoans σ₁ τ₁ R₁) (List.mem_append.mpr hp) ⟨rfl, h1.1, h1.2⟩
      | _ => simp [AbsProj.projLoansSlotData?] at hslot
  have hppj_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    simp only [RegionAbs.pendingProjLoansData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjLoansSlotData?, List.filterMap_nil, List.append_nil]
  have hch_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
  have hwaits_eq : A'.waitsOn = A.waitsOn := rfl
  have hallIn_A_eq : A.allInSlotData ctx.edgeChildTys =
      A.inSlotData ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys) := by
    simp [RegionAbs.allInSlotData, List.append_assoc]
  have hallIn_A'_eq : A'.allInSlotData ctx.edgeChildTys =
      A'.inSlotData ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys) := by
    simp [RegionAbs.allInSlotData, hppj_eq, hch_eq, List.append_assoc]
  have hpbd_eq : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    simp only [RegionAbs.pendingProjBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjBorrowsSlotData?, List.filterMap_nil, List.append_nil]
  have hpbd_all_eq : A'.allOutSlotData = A.allOutSlotData := by
    have hpj : A'.projBorrowsData = A.projBorrowsData := by
      simp only [RegionAbs.projBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
        AbsProj.projBorrowsSlotData?, List.filterMap_nil, List.append_nil]
    have hbm : A'.borrowsMutData = A.borrowsMutData := rfl
    simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, hbm, hpj, hpbd_eq]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    have hpj : A'.projBorrowsData = A.projBorrowsData := by
      simp only [RegionAbs.projBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
        AbsProj.projBorrowsSlotData?, List.filterMap_nil, List.append_nil]
    have h1 : A'.numOutSlots = A'.outSlotData.length := by
      rw [RegionAbs.outSlotData_length A']; dsimp only [RegionAbs.projBorrowsData]
      rw [show A'.numBorrowsMutI = A'.numBorrowsMut from rfl]; exact RegionAbs.numOutSlots_eq A'
    have h2 : A.numOutSlots = A.outSlotData.length := by
      rw [RegionAbs.outSlotData_length A]; dsimp only [RegionAbs.projBorrowsData]
      rw [show A.numBorrowsMutI = A.numBorrowsMut from rfl]; exact RegionAbs.numOutSlots_eq A
    have hout : A'.outSlotData = A.outSlotData := by
      simp only [RegionAbs.outSlotData, show A'.borrowsMutData = A.borrowsMutData from rfl, hpj]
    rw [h1, h2, hout]
  have Hpsi_split : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
      projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym A'.projs := by
    dsimp only [A']; rw [hprojs]; exact absProjShrInputs_remove_projLoans σ τ' R' pre suf
  have Hpso_eq : absProjShrOutputs (GF := GF) γt S_sym A'.projs = absProjShrOutputs γt S_sym A.projs := by
    dsimp only [A']; rw [hprojs]; exact (absProjShrOutputs_remove_projLoans σ τ' R' pre suf).symm
  have Hpout_eq : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A'.projs hvs =
      absProjMutOutputs γt S_sym A.projs hvs := fun hvs => by
    dsimp only [A']; rw [hprojs]; exact (absProjMutOutputs_remove_projLoans σ τ' R' pre suf hvs).symm
  have Hpend_so_eq : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs =
      absPendingProjShrOutputs γt M ctx A.projs := by
    dsimp only [A']; rw [hprojs]; exact (absPendingProjShrOutputs_remove_projLoans σ τ' R' pre suf).symm
  have Hpend_out_eq : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := fun tbl hvs => by
    dsimp only [A']; rw [hprojs]; exact (absPendingProjOutputs_remove_projLoans tbl σ τ' R' pre suf hvs).symm
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_ls Hshr Hraw ⟨HresShr, Hpsh⟩ Hpsi_after Hpend_s' Hch_s HexShr_in
    ihave HshrAtom : projShrAtom γt S_sym σ τ' R' $$ [HresShr]
    · iapply hres_shr; iexact HresShr
    ihave Hpsi_before : absProjShrInputs γt S_sym A.projs $$ [HshrAtom Hpsi_after]
    · iapply Hpsi_split.2; iframe HshrAtom Hpsi_after
    have Hpend_s : absPendingProjShrInputs γt ctx A.projs = absPendingProjShrInputs γt ctx A'.projs := by
      dsimp only [A']; rw [hprojs]; exact absPendingProjShrInputs_remove_projLoans σ τ' R' pre suf
    irevert Hpend_s' Hch_s
    rw [Hpend_s, show A'.absId = A.absId from rfl, show A'.waitsOn = A.waitsOn from rfl]
    iintro Hpend_s' Hch_s
    imod Hrel $$ %hp %ls_in %hnd_ls Hshr Hraw Hpsh Hpsi_before Hpend_s' Hch_s HexShr_in with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    rw [Hpso_eq, Hpend_so_eq, show A'.absId = A.absId from rfl]
    iframe Hpso Hpend_so Hch_so HexShr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %inHVs' %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen', %hls_in⟩
      Hwp Hmut Hpmut' Hpend' Hch' Hch_s' ⟨HresMut, Hpm_held⟩ Hres HexIn' HexShr_in Hshr Hraw ⟨HresShr, Hpsh⟩ Hpsi_after
    ihave HshrAtom : projShrAtom γt S_sym σ τ' R' $$ [HresShr]
    · iapply hres_shr; iexact HresShr
    ihave HmutAtom : projMutAtom γt S_sym σ τ' R' dv_child $$ [HresMut]
    · iapply hres_mut; iexact HresMut
    ihave Hpsi_before : absProjShrInputs γt S_sym A.projs $$ [HshrAtom Hpsi_after]
    · iapply Hpsi_split.2; iframe HshrAtom Hpsi_after
    have hin'_full_len : inHVs'.length =
        A'.inSlotData.length + (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).length := by
      rw [hlen', hallIn_A'_eq, List.length_append]
    have hin'_in_le : A'.inSlotData.length ≤ inHVs'.length := by rw [hin'_full_len]; omega
    let inVals := inHVs'.take A'.inSlotData.length
    let tailVals := inHVs'.drop A'.inSlotData.length
    have hinVals_len : inVals.length = A'.inSlotData.length := List.length_take_of_le hin'_in_le
    have htailVals_len : tailVals.length = (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).length := by
      simp only [tailVals, List.length_drop, hin'_full_len]; omega
    have hin'_split_tail : inHVs' = inVals ++ tailVals := (List.take_append_drop _ _).symm
    have hlm_len : A.loansMutData.length = A.numLoansMut := by
      rw [RegionAbs.loansMutData_length]
    have hpre_lm_len : preMutSlots.length =
        A.numLoansMut + (pre.filterMap AbsProj.projLoansSlotData?).length := by
      simp [preMutSlots, hlm_len]
    have hsuf_len : sufMutSlots.length = (suf.filterMap AbsProj.projLoansSlotData?).length := rfl
    have hnin'_len : A'.inSlotData.length = preMutSlots.length + sufMutSlots.length := by
      rw [hin_A', List.length_append]
    have hpre_le : preMutSlots.length ≤ inVals.length := by rw [hinVals_len, hnin'_len]; omega
    let preHVs := inVals.take preMutSlots.length
    let sufHVs := inVals.drop preMutSlots.length
    have hpreHVs_len : preHVs.length = preMutSlots.length := List.length_take_of_le hpre_le
    have hsufHVs_len : sufHVs.length = sufMutSlots.length := by
      simp only [sufHVs, List.length_drop, hinVals_len, hnin'_len]; omega
    have hinVals_split : inVals = preHVs ++ sufHVs := (List.take_append_drop _ _).symm
    let fullArgs := preHVs ++ dv_child :: sufHVs
    have hfullArgs_len : fullArgs.length = A.inSlotData.length := by
      rw [hin_A]; simp [fullArgs, List.length_append, hpreHVs_len, hsufHVs_len]
    let inHVs := fullArgs ++ tailVals
    have hin_len : inHVs.length = (A.allInSlotData ctx.edgeChildTys).length := by
      rw [hallIn_A_eq]; simp only [inHVs, List.length_append, hfullArgs_len, htailVals_len]
    have hback_eq : wrapBackSlot link dv_child v_back inHVs' = v_back inHVs := by
      dsimp only [wrapBackSlot]
      rw [hlink_before, hlink_after, hlink_ancSlot, hlink_dty, zip_eq_zip_take_left A'.inSlotData inHVs']
      change v_back ((A.inSlotData.map (lookupSlotDataVal
        (((SlotKey.symProj σ R', dty), dv_child) :: A'.inSlotData.zip inVals))) ++ tailVals) =
        v_back (fullArgs ++ tailVals)
      congr 1; congr 1
      rw [hin_A, hin_A', hinVals_split]
      have hzip' : (preMutSlots ++ sufMutSlots).zip (preHVs ++ sufHVs) =
          preMutSlots.zip preHVs ++ sufMutSlots.zip sufHVs := List.zip_append hpreHVs_len.symm
      rw [hzip']
      have hcons_eq : ((SlotKey.symProj σ R', dty), dv_child) :: (preMutSlots.zip preHVs ++ sufMutSlots.zip sufHVs) =
          ([((SlotKey.symProj σ R', dty), dv_child)] ++ preMutSlots.zip preHVs) ++ sufMutSlots.zip sufHVs := by
        simp
      have hdisj_pre : ∀ x ∈ preMutSlots, ∀ q ∈ [((SlotKey.symProj σ R', dty), dv_child)], q.1 ≠ x := by
        intro x hx q hq heq; simp at hq; rcases hq with rfl; dsimp only at heq
        exact hnot_slot (heq ▸ List.mem_append_left _ hx)
      have hdisj_suf : ∀ x ∈ sufMutSlots,
          ∀ q ∈ ([((SlotKey.symProj σ R', dty), dv_child)] ++ preMutSlots.zip preHVs), q.1 ≠ x := by
        intro x hx q hq heq
        rcases List.mem_append.mp hq with h1 | h2
        · simp at h1; rcases h1 with rfl; dsimp only at heq
          exact hnot_slot (heq ▸ List.mem_append_right _ hx)
        · have hx1 := (List.of_mem_zip h2).1
          have hnd' := hnd; rw [hin_A'] at hnd'
          exact (List.nodup_append.mp hnd').2.2 q.1 hx1 x hx heq
      have hnd_pre : preMutSlots.Nodup := by
        have hnd' := hnd; rw [hin_A'] at hnd'; exact (List.nodup_append.mp hnd').1
      have hnd_suf : sufMutSlots.Nodup := by
        have hnd' := hnd; rw [hin_A'] at hnd'; exact (List.nodup_append.mp hnd').2.1
      have hm_pre : preMutSlots.map (lookupSlotDataVal
          (((SlotKey.symProj σ R', dty), dv_child) :: (preMutSlots.zip preHVs ++ sufMutSlots.zip sufHVs))) = preHVs := by
        rw [hcons_eq]
        exact map_lookupSlotDataVal_pfx_zip_append _ preMutSlots preHVs (sufMutSlots.zip sufHVs) hdisj_pre hnd_pre hpreHVs_len
      have hm_suf : sufMutSlots.map (lookupSlotDataVal
          (((SlotKey.symProj σ R', dty), dv_child) :: (preMutSlots.zip preHVs ++ sufMutSlots.zip sufHVs))) = sufHVs := by
        rw [hcons_eq]
        simpa only [List.append_nil] using
          map_lookupSlotDataVal_pfx_zip_append _ sufMutSlots sufHVs [] hdisj_suf hnd_suf hsufHVs_len
      simp only [List.map_append, List.map_cons, List.map_nil,
        lookupSlotDataVal, List.findSome?_cons, beq_self_eq_true, ↓reduceIte]
      have hmk_pre : preMutSlots.map (lookupSlotDataVal
          (((SlotKey.symProj σ R', dty), dv_child) :: (preMutSlots.zip preHVs ++ sufMutSlots.zip sufHVs))) = preHVs := hm_pre
      have hmk_suf : sufMutSlots.map (lookupSlotDataVal
          (((SlotKey.symProj σ R', dty), dv_child) :: (preMutSlots.zip preHVs ++ sufMutSlots.zip sufHVs))) = sufHVs := hm_suf
      rw [hmk_pre, hmk_suf]; simp [fullArgs]
    irevert Hwp; rw [hback_eq]; iintro Hwp
    have hle_m : A.numLoansMut ≤ preMutSlots.length := by rw [hpre_lm_len]; omega
    have hmut_take : inHVs.take A.numLoansMut = inHVs'.take A'.numLoansMut := by
      rw [hin'_split_tail, hinVals_split]; dsimp only [inHVs, fullArgs]
      change ((preHVs ++ dv_child :: sufHVs) ++ tailVals).take A.numLoansMut =
        ((preHVs ++ sufHVs) ++ tailVals).take A.numLoansMut
      simp only [List.append_assoc, List.take_append_of_le_length (by rw [hpreHVs_len]; exact hle_m)]
    have hdrop_in : inHVs.drop A.numLoansMut =
        ((preHVs.drop A.numLoansMut) ++ dv_child :: sufHVs) ++ tailVals := by
      dsimp only [inHVs, fullArgs]
      rw [List.drop_append_of_le_length (by rw [hfullArgs_len, hin_A, List.length_append, List.length_append]; omega),
        List.drop_append_of_le_length (by rw [hpreHVs_len]; exact hle_m), List.append_assoc]
    have hdrop_in' : inHVs'.drop A'.numLoansMut =
        ((preHVs.drop A.numLoansMut) ++ sufHVs) ++ tailVals := by
      rw [hin'_split_tail, hinVals_split]; change ((preHVs ++ sufHVs) ++ tailVals).drop A.numLoansMut = _
      rw [List.drop_append_of_le_length (by rw [List.length_append, hpreHVs_len]; omega),
        List.drop_append_of_le_length (by rw [hpreHVs_len]; exact hle_m), List.append_assoc]
    have hp_pre_len : (preHVs.drop A.numLoansMut).length = (pre.filterMap AbsProj.projLoansSlotData?).length := by
      rw [List.length_drop, hpreHVs_len, hpre_lm_len]; omega
    ihave Hpmut_before : absProjMutInputs γt S_sym A.projs
        ((inHVs.drop A.numLoansMut).take A.projLoansData.length) $$ [HmutAtom Hpmut']
    · have htake_before : (inHVs.drop A.numLoansMut).take A.projLoansData.length =
          (preHVs.drop A.numLoansMut) ++ dv_child :: sufHVs := by
        rw [hdrop_in]; refine List.take_left' ?_
        simp only [RegionAbs.projLoansData, hprojs, List.filterMap_append, List.filterMap_cons,
          AbsProj.projLoansSlotData?, hgb, Option.map_some, List.filterMap_nil,
          List.length_append, List.length_cons, List.length_nil, hp_pre_len, hsufHVs_len, hsuf_len]
        omega
      have htake_after : (inHVs'.drop A'.numLoansMut).take A'.projLoansData.length =
          (preHVs.drop A.numLoansMut) ++ sufHVs := by
        rw [hdrop_in']; refine List.take_left' ?_
        simp only [A', RegionAbs.projLoansData, List.filterMap_append, List.length_append,
          hp_pre_len, hsufHVs_len, hsuf_len]
      rw [htake_before]
      irevert Hpmut'; rw [htake_after]; iintro Hpmut'
      rw [hprojs]
      have hpre_split := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
        (ps₀ := pre) (ps₁ := suf) (hvs₀ := preHVs.drop A.numLoansMut) (hvs₁ := sufHVs) hp_pre_len
      ihave Hsplit : absProjMutInputs γt S_sym pre (preHVs.drop A.numLoansMut) ∗ absProjMutInputs γt S_sym suf sufHVs $$ [Hpmut']
      · iapply hpre_split.1; iexact Hpmut'
      icases Hsplit with ⟨Hpre, Hsuf⟩
      rw [show List.drop A.numLoansMut preHVs ++ dv_child :: sufHVs =
          (List.drop A.numLoansMut preHVs ++ [dv_child]) ++ sufHVs from by simp]
      iapply (absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
        (ps₀ := pre ++ [.projLoans σ τ' R']) (ps₁ := suf)
        (hvs₀ := preHVs.drop A.numLoansMut ++ [dv_child]) (hvs₁ := sufHVs)
        (by simp [AbsProj.projLoansSlotData?, hgb, hp_pre_len])).2
      isplitr [Hsuf]
      · iapply (absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
          (ps₀ := pre) (ps₁ := [.projLoans σ τ' R'])
          (hvs₀ := preHVs.drop A.numLoansMut) (hvs₁ := [dv_child])
          (by simp [hp_pre_len])).2
        isplitl [Hpre]; · iexact Hpre
        · dsimp only [absProjMutInputs]; rw [hgb]; dsimp only
          isplitl [HmutAtom]; · iexact HmutAtom
          · exact .rfl
      · iexact Hsuf
    have hnumIn_A : A.numInSlots = A.inSlotData.length := by
      rw [RegionAbs.inSlotData_length A]; dsimp only [RegionAbs.projLoansData]
      rw [show A.numLoansMutI = A.numLoansMut from rfl]; exact RegionAbs.numInSlots_eq A
    have hnumIn_A' : A'.numInSlots = A'.inSlotData.length := by
      rw [RegionAbs.inSlotData_length A']; dsimp only [RegionAbs.projLoansData]
      rw [show A'.numLoansMutI = A'.numLoansMut from rfl]; exact RegionAbs.numInSlots_eq A'
    have hdrop_numIn : inHVs.drop A.numInSlots = tailVals := by
      dsimp only [inHVs]; rw [hnumIn_A]; exact List.drop_left' hfullArgs_len
    have hdrop_numIn' : inHVs'.drop A'.numInSlots = tailVals := by rw [hnumIn_A']
    ihave Hpend_before : absPendingProjInputs γt ctx A.projs
        ((inHVs.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend']
    · rw [hdrop_numIn, hprojs, absPendingProjInputs_remove_projLoans σ τ' R' pre suf _]
      irevert Hpend'; rw [hdrop_numIn', hppj_eq]; iintro Hpend'; iexact Hpend'
    ihave Hch_before : absChildOutInputs ctx A.absId A.waitsOn
        (inHVs.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch']
    · have hdrop_ch : inHVs.drop (A.numInSlots + A.pendingProjLoansData.length) =
          tailVals.drop A.pendingProjLoansData.length := by rw [← List.drop_drop, hdrop_numIn]
      have hdrop_ch' : inHVs'.drop (A'.numInSlots + A'.pendingProjLoansData.length) =
          tailVals.drop A.pendingProjLoansData.length := by rw [← List.drop_drop, hdrop_numIn', hppj_eq]
      rw [hdrop_ch]; irevert Hch'; rw [hdrop_ch', show A'.absId = A.absId from rfl, hwaits_eq]; iintro Hch'; iexact Hch'
    ihave Hch_s_before : absChildOutShrInputs ctx A.absId A.waitsOn $$ [Hch_s']
    · irevert Hch_s'; rw [show A'.absId = A.absId from rfl, hwaits_eq]; iintro Hch_s'; iexact Hch_s'
    have hzip_A : (A.allInSlotData ctx.edgeChildTys).zip inHVs =
        A.inSlotData.zip fullArgs ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tailVals := by
      rw [hallIn_A_eq]; exact List.zip_append hfullArgs_len.symm
    have hzip_A' : (A'.allInSlotData ctx.edgeChildTys).zip inHVs' =
        A'.inSlotData.zip inVals ++ (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys).zip tailVals := by
      rw [hallIn_A'_eq, hin'_split_tail]; exact List.zip_append hinVals_len.symm
    ihave HexIn_before : extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip inHVs) $$ [HexIn']
    · have hcongr_in : ∀ {pid cid i dty},
          lookupSlotDataVal (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip inHVs') (SlotKey.childOut pid cid i, dty) =
          lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip inHVs) (SlotKey.childOut pid cid i, dty) := by
        intro pid cid i dty
        rw [hzip_A', hzip_A]
        exact lookupSlotDataVal_append_childOut
          (inSlotData_no_childOut A' inVals pid cid i) (inSlotData_no_childOut A fullArgs pid cid i)
      have heq : extraInsEval ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip inHVs') =
          extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip inHVs) := by
        refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
        dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
        rw [List.mem_mapIdx] at hx; obtain ⟨i, _, _, rfl⟩ := hx; exact hcongr_in
      rw [← heq]; iexact HexIn'
    have hmut_tys : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
    irevert Hmut; rw [← hmut_take, hmut_tys]; iintro Hmut
    imod Hfun $$ %inHVs %nestedIns %Φ_panic %Ψ %ls_in %⟨hin_len, hls_in⟩
      Hwp Hmut Hpmut_before Hpend_before Hch_before Hch_s_before Hpm_held Hres HexIn_before
      HexShr_in Hshr Hraw Hpsh Hpsi_before with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, Hres_out, Hrem, Hch_so, Hshr_out, Hpso, Hextra, HexShr_out⟩
    imodintro; iexists allOuts, ls_out
    have hchild_id : (ctx.childTys A'.absId).length = (ctx.childTys A.absId).length := rfl
    isplitl []; · ipureintro; rw [hpbd_all_eq, hchild_id]; exact hout
    rw [hpbd_all_eq, hnout, show regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A from rfl,
      show A'.numBorrowsMut = A.numBorrowsMut from rfl, hmut_take,
      show A'.absId = A.absId from rfl]
    iframe HΨ Hres_out Hrem Hch_so Hshr_out Hextra HexShr_out
    rw [Hpout_eq, Hpso_eq, Hpend_out_eq]
    have hpend_tbl : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip inHVs) A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
        absPendingProjOutputs γt M ctx
        (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip inHVs') A.projs
        ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) := by
      refine absPendingProjOutputs_congr_inTable fun _ _ _ k_s _ hk => ?_
      obtain ⟨pid, cid, i, rfl⟩ := hloanChild _ _ hk
      rw [hzip_A, hzip_A']
      exact lookupSlotDataVal_append_childOut
        (inSlotData_no_childOut A' inVals pid cid i) (inSlotData_no_childOut A fullArgs pid cid i)
    rw [hpend_tbl]; iframe Hbm Hpout Hpend_out Hpso

theorem OwnAbsEntryNested.releaseProj' {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List AbsProj} {σ : SymId} {τ' : Ty}
    {R' : List RegionVar} {dty : DataTy} {link : ProjReleaseLink}
    {dv_child : DataVal} {ResShr ResMut : IProp GF} {backAnc : BackClosure Eff}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = some dty)
    (hlink_before : link.inSlotsBefore = A.inSlotData)
    (hlink_after : link.inSlotsAfter = ({ A with projs := pre ++ suf }).inSlotData)
    (hlink_ancSlot : link.ancSlot = .symProj σ R')
    (hlink_dty : link.dty = dty)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
    (hnd : ({ A with projs := pre ++ suf }.inSlotData).Nodup)
    (hloanChild : ∀ ℓ₁ k, ctx.loanChildSlot? ℓ₁ = some k → ∃ pid cid i, k = .childOut pid cid i)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R')
    (hres_mut : ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child)
    (hback_old : ρ.getBack A.absId = some backAnc)
    (hback_new : ρ'.getBack A.absId = some (wrapBackSlot link dv_child backAnc)) :
    ResShr -∗ ResMut -∗
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out { A with projs := pre ++ suf }
        extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  have hisStatic : ({ A with projs := pre ++ suf } : RegionAbs).isStatic = A.isStatic := rfl
  rw [hisStatic]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro Hrs Hrm ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hlook, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    have hvb : v_back = backAnc := by rw [hback_old] at hlook; cases hlook; rfl
    subst v_back
    isplitl []; · iexact Hag
    iexists (wrapBackSlot link dv_child backAnc), rawHeld, appliedTable,
      iprop(ResShr ∗ projShrHeld), iprop(ResMut ∗ projMutHeld), resHeld
    isplitl []; · ipureintro; exact ⟨hback_new, hq, hdisj, hexIn⟩
    iframe Hraw Hrs Hpsh Hrm Hpmh Hres
    iapply (InterpAbsNested.releaseProj hprojs hgb hlink_before hlink_after hlink_ancSlot hlink_dty
      huniqSlot hnd hloanChild hres_shr hres_mut) $$ Hinterp
  · iintro _ _ ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    rw [hprojs] at hp; simp at hp

theorem InterpAbsNested.releaseProjEmpty {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List AbsProj} {σ : SymId} {τ' : Ty}
    {R' : List RegionVar} {ResShr : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = none)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R') :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym ctx { A with projs := pre ++ suf } v_back q_req rawHeld appliedTable
        iprop(ResShr ∗ projShrHeld) projMutHeld resHeld f_out
        extraOuts extraIn extraShrOuts extraShrIn := by
  let A' : RegionAbs := { A with projs := pre ++ suf }
  have hpj_l : A'.projLoansData = A.projLoansData := by
    simp only [RegionAbs.projLoansData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.projLoansSlotData?, hgb, Option.map_none, List.filterMap_nil, List.append_nil]
  have hpj_b : A'.projBorrowsData = A.projBorrowsData := by
    simp only [RegionAbs.projBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.projBorrowsSlotData?, List.filterMap_nil, List.append_nil]
  have hppj_l : A'.pendingProjLoansData = A.pendingProjLoansData := by
    simp only [RegionAbs.pendingProjLoansData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjLoansSlotData?, List.filterMap_nil, List.append_nil]
  have hppj_b : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    simp only [RegionAbs.pendingProjBorrowsData, A', hprojs, List.filterMap_append, List.filterMap_cons,
      AbsProj.pendingProjBorrowsSlotData?, List.filterMap_nil, List.append_nil]
  have hin_A' : A'.inSlotData = A.inSlotData := by
    simp only [RegionAbs.inSlotData, show A'.loansMutData = A.loansMutData from rfl, hpj_l]
  have hallIn_eq : A'.allInSlotData ctx.edgeChildTys = A.allInSlotData ctx.edgeChildTys := by
    simp only [RegionAbs.allInSlotData, hin_A', hppj_l, show A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys from rfl]
  have hallOut_eq : A'.allOutSlotData = A.allOutSlotData := by
    simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, show A'.borrowsMutData = A.borrowsMutData from rfl, hpj_b, hppj_b]
  have hnin : A'.numInSlots = A.numInSlots := by
    have h1 : A'.numInSlots = A'.inSlotData.length := by
      rw [RegionAbs.inSlotData_length A']; dsimp only [RegionAbs.projLoansData]
      rw [show A'.numLoansMutI = A'.numLoansMut from rfl]; exact RegionAbs.numInSlots_eq A'
    have h2 : A.numInSlots = A.inSlotData.length := by
      rw [RegionAbs.inSlotData_length A]; dsimp only [RegionAbs.projLoansData]
      rw [show A.numLoansMutI = A.numLoansMut from rfl]; exact RegionAbs.numInSlots_eq A
    rw [h1, h2, hin_A']
  have hnout : A'.numOutSlots = A.numOutSlots := by
    have h1 : A'.numOutSlots = A'.outSlotData.length := by
      rw [RegionAbs.outSlotData_length A']; dsimp only [RegionAbs.projBorrowsData]
      rw [show A'.numBorrowsMutI = A'.numBorrowsMut from rfl]; exact RegionAbs.numOutSlots_eq A'
    have h2 : A.numOutSlots = A.outSlotData.length := by
      rw [RegionAbs.outSlotData_length A]; dsimp only [RegionAbs.projBorrowsData]
      rw [show A.numBorrowsMutI = A.numBorrowsMut from rfl]; exact RegionAbs.numOutSlots_eq A
    have hout : A'.outSlotData = A.outSlotData := by
      simp only [RegionAbs.outSlotData, show A'.borrowsMutData = A.borrowsMutData from rfl, hpj_b]
    rw [h1, h2, hout]
  have Hpsi_split : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
      projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym A'.projs := by
    dsimp only [A']; rw [hprojs]; exact absProjShrInputs_remove_projLoans σ τ' R' pre suf
  have Hpmut_eq : ∀ hvs, absProjMutInputs (GF := GF) γt S_sym A'.projs hvs =
      absProjMutInputs γt S_sym A.projs hvs := fun hvs => by
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ (ps₁ ps₂ : List AbsProj) (hvs : List DataVal),
        absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ ps₂) hvs =
        absProjMutInputs γt S_sym (ps₁ ++ [.projLoans σ τ' R'] ++ ps₂) hvs from h pre suf hvs
    intro ps₁ ps₂ hvs; induction ps₁ generalizing hvs with
    | nil => simp [absProjMutInputs, hgb]
    | cons q _ ih =>
      cases q with
      | projLoans σq τq Rq =>
        dsimp only [List.cons_append, absProjMutInputs]
        cases giveBackDataTy? Rq τq with
        | none => dsimp only; exact ih hvs
        | some _ => cases hvs with | nil => rfl | cons _ hvs' => dsimp only; rw [ih hvs']
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        dsimp only [List.cons_append, absProjMutInputs]; exact ih hvs
  have Hpend_s_eq : absPendingProjShrInputs (GF := GF) γt ctx A'.projs = absPendingProjShrInputs γt ctx A.projs := by
    dsimp only [A']; rw [hprojs]; exact (absPendingProjShrInputs_remove_projLoans σ τ' R' pre suf).symm
  have Hpend_in_eq : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A'.projs hvs = absPendingProjInputs γt ctx A.projs hvs := by
    intro hvs; dsimp only [A']; rw [hprojs]
    exact (absPendingProjInputs_remove_projLoans σ τ' R' pre suf hvs).symm
  have Hpso_eq : absProjShrOutputs (GF := GF) γt S_sym A'.projs = absProjShrOutputs γt S_sym A.projs := by
    dsimp only [A']; rw [hprojs]; exact (absProjShrOutputs_remove_projLoans σ τ' R' pre suf).symm
  have Hpout_eq : ∀ hvs, absProjMutOutputs (GF := GF) γt S_sym A'.projs hvs = absProjMutOutputs γt S_sym A.projs hvs := fun hvs => by
    dsimp only [A']; rw [hprojs]; exact (absProjMutOutputs_remove_projLoans σ τ' R' pre suf hvs).symm
  have Hpend_so_eq : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs = absPendingProjShrOutputs γt M ctx A.projs := by
    dsimp only [A']; rw [hprojs]; exact (absPendingProjShrOutputs_remove_projLoans σ τ' R' pre suf).symm
  have Hpend_out_eq : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := fun tbl hvs => by
    dsimp only [A']; rw [hprojs]; exact (absPendingProjOutputs_remove_projLoans tbl σ τ' R' pre suf hvs).symm
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_ls Hshr Hraw ⟨HresShr, Hpsh⟩ Hpsi_after Hpend_s Hch_s HexShr_in
    ihave HshrAtom : projShrAtom γt S_sym σ τ' R' $$ [HresShr]
    · iapply hres_shr; iexact HresShr
    ihave Hpsi_before : absProjShrInputs γt S_sym A.projs $$ [HshrAtom Hpsi_after]
    · iapply Hpsi_split.2; iframe HshrAtom Hpsi_after
    irevert Hpend_s Hch_s; rw [Hpend_s_eq, show A'.absId = A.absId from rfl]; iintro Hpend_s Hch_s
    imod Hrel $$ %hp %ls_in %hnd_ls Hshr Hraw Hpsh Hpsi_before Hpend_s Hch_s HexShr_in with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    rw [Hpso_eq, Hpend_so_eq, show A'.absId = A.absId from rfl]
    iframe Hshr_out Hpso Hpend_so Hch_so HexShr_out
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hls_in⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr Hraw ⟨HresShr, Hpsh⟩ Hpsi_after
    ihave HshrAtom : projShrAtom γt S_sym σ τ' R' $$ [HresShr]
    · iapply hres_shr; iexact HresShr
    ihave Hpsi_before : absProjShrInputs γt S_sym A.projs $$ [HshrAtom Hpsi_after]
    · iapply Hpsi_split.2; iframe HshrAtom Hpsi_after
    rw [hallIn_eq] at hlen
    irevert HexIn Hmut Hpmut Hpend Hch Hch_s
    rw [hallIn_eq, show regionAbsLoanMutTys A' = regionAbsLoanMutTys A from rfl,
      show A'.numLoansMut = A.numLoansMut from rfl, hpj_l, hnin, hppj_l, Hpmut_eq, Hpend_in_eq,
      show A'.absId = A.absId from rfl]
    iintro HexIn Hmut Hpmut Hpend Hch Hch_s
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen, hls_in⟩
      Hwp Hmut Hpmut Hpend Hch Hch_s Hpm Hres HexIn HexShr_in Hshr Hraw Hpsh Hpsi_before with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, Hres_out, Hrem, Hch_so, Hshr_out, Hpso, Hextra, HexShr_out⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; rw [hallOut_eq]; exact hout
    rw [hallOut_eq, show A'.numBorrowsMut = A.numBorrowsMut from rfl, hnout,
      show regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A from rfl,
      Hpout_eq, Hpend_out_eq, Hpso_eq, show A'.absId = A.absId from rfl]
    iframe HΨ Hbm Hpout Hpend_out Hres_out Hrem Hch_so Hshr_out Hpso Hextra HexShr_out

theorem OwnAbsEntryNested.releaseProjEmpty {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List AbsProj} {σ : SymId} {τ' : Ty}
    {R' : List RegionVar} {ResShr : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = none)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R') :
    ResShr -∗
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out { A with projs := pre ++ suf }
        extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  have hisStatic : ({ A with projs := pre ++ suf } : RegionAbs).isStatic = A.isStatic := rfl
  rw [hisStatic]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro Hrs ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      %hmeta, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, iprop(ResShr ∗ projShrHeld), projMutHeld, resHeld
    isplitl []; · ipureintro; exact hmeta
    iframe Hraw Hrs Hpsh Hpmh Hres
    iapply (InterpAbsNested.releaseProjEmpty hprojs hgb hres_shr) $$ Hinterp
  · iintro _ ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    rw [hprojs] at hp; simp at hp

end NestedAbsProjOps

/-! ## Section 3: `OwnStateNested` Structural Operations (`removeAbs_sym`, `updateAbsProjs_setBack`, `insert_*`) -/

section NestedEndAbsStateOps

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem foldEnvFrac_set_of_none' {Ω : State} (fracs : Ident → FracMap)
    {id : Ident} {v : Val} (f_new : FracMap) (hnone : Ω id = none) :
    foldEnvFrac (Ω.set id v).env (fun id' => if id' == id then f_new else fracs id') =
      FracMap.add f_new (foldEnvFrac Ω.env fracs) := by
  have hnone' : Iris.Std.PartialMap.get? (M := StateF) Ω.env id = none := hnone
  dsimp only [State.set]
  rw [foldEnvFrac_insert _ hnone']
  simp only [beq_self_eq_true, ↓reduceIte]
  congr 1
  refine foldEnvFrac_congr fun id' u' hg => ?_
  have hne : id' ≠ id := fun heq => by rw [heq, hnone'] at hg; cases hg
  simp [hne]

private theorem OwnIdEntry.mk_some_loc' {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val}
    {hv : DataVal} {loc : LLBC.Iris.RtLoc}
    (hloc : some loc = idRtLoc? uMap bMap id)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) :
    (loc ↦llbc[γt] v_llbc) -∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym -∗
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  cases id with
  | var x =>
    dsimp only [idRtLoc?] at hloc
    cases hb : bMap x with
    | none => simp [hb] at hloc
    | some bi =>
      simp [hb] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]
      iintro Hpt Hvf; iexists bi, v_llbc, hv
      isplitl []; · ipureintro; exact ⟨hb, hρ⟩
      iframe Hpt Hvf
  | unnamed u =>
    dsimp only [idRtLoc?] at hloc
    cases hu : uMap u with
    | none => simp [hu] at hloc
    | some u_pl =>
      simp [hu] at hloc; subst hloc
      dsimp only [OwnIdEntry, OwnAnonEntry, LLBC.Iris.pointsToAnon]
      rw [hu]; iintro Hpt Hvf; iexists v_llbc, hv
      isplitl []; · ipureintro; exact hρ
      iframe Hpt Hvf

private theorem OwnValLoanFrac.of_optShrTok_abs' {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {ℓ : Loan} (τ : Ty) {q : PosFrac} {hv : DataVal}
    {S_sym : SymCtx} (hS : ∃ u_pl, S ℓ = some (u_pl, hv)) :
    optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) ⊢
      OwnValLoanFrac γt L S ρ (FracMap.single ℓ q.toShrFrac) FracMap.empty (.borrowShr ℓ τ)
        (.borrowShr (L ℓ)) hv S_sym := by
  obtain ⟨u_pl, hSℓ⟩ := hS
  dsimp only [optShrTok, OwnValLoanFrac]
  iintro ⟨%a_pl, %u_pl', %hv_s, %hS', Htok, Haddr⟩
  have heq : u_pl' = u_pl ∧ hv_s = hv := by
    rw [hSℓ] at hS'; cases hS'; exact ⟨rfl, rfl⟩
  rcases heq with ⟨rfl, rfl⟩
  iexists q, a_pl, u_pl', hv_s
  isplitl []; · ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩
  iframe Htok Haddr

theorem OwnAbsListNested.updateAbsProjs {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {projs' : List AbsProj}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with projs := projs' } else B))
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
        { A with projs := projs' } (extraOutsOf A.absId) (extraInOf A.absId)
        (extraShrOutsOf A.absId) (extraShrInOf A.absId) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.filter (fun B => B.absId != A.absId)) extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hmap : rest.map (fun C => if C.absId == A.absId then { C with projs := projs' } else C) = rest :=
        (List.map_congr_left fun C hC => by
          have hne : C.absId ≠ A.absId := fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
          rw [beq_false_of_ne hne]; rfl).trans (List.map_id rest)
      have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      dsimp only [OwnAbsListNested]
      rw [List.map_cons, List.filter_cons, beq_self_eq_true, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hmap, hfilt]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsListNested] at ih ⊢
      rw [List.map_cons, List.filter_cons]
      simp only [beq_false_of_ne hne, bne_iff_ne.mpr hne, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

private theorem OwnStateNested.extract_pure {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜(Ω.abs.map RegionAbs.absId).Nodup ∧
        (stateValSymBs Ω).Nodup ∧
        (∀ σ ∈ stateValSymBs Ω, (S_sym σ).isSome = Bool.true) ∧
        (∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
          ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
        ls_pool.Nodup ∧
        (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
          foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
        (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
          optQpLe (fracsAbsReq A.absId ℓ)
            (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ)) ∧
        (∀ ℓ q, qTargets ℓ = some q →
          Ω.containsBorrowShrRes ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q) ∧
        (∀ ℓ, (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
          (S ℓ).isSome = Bool.true) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
        ShrCtxLocalEvalAgree qTargets Ω ρ.vars S ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
          Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
        (∀ ℓ us, S_ext ℓ = some us →
          (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us) ∧
        (∀ P ∈ Ω.abs,
          (ctx.consumers P.absId).Nodup ∧
          (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ Ω.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
          (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
          ctx.consumers P.absId = P.consumers)⌝ ∗
      OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨%hpure, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  isplitl []; · ipureintro; exact hpure
  iexists edges; isplitl []; · ipureintro; exact ⟨hpure, hedges⟩
  iframe Henv Habs Hpool Hsb

theorem OwnStateNested.removeAbs_sym {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs) (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ B ∈ Ω.abs, A.absId ∉ B.waitsOn) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId) A [] [] [] [] ∗
        symRawShrBagOf γt S_sym (A.vals.flatMap valAllSymBs) ∗
        shrTokBag γt L S f_pool ls_pool ∗
        (∀ f_pool' ls_pool',
          ⌜let Ω' := Ω.removeAbs A.absId
           let f_total' := FracMap.add f_pool'
             (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut))
           ls_pool'.Nodup ∧
           (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool') ∧
           (∀ ℓ, Ω'.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
           (∀ ℓ, (∃ id v, Ω' id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
             f_total' ℓ = foldEnvFrac Ω'.env loanFracsEnv ℓ) ∧
           (∀ ℓ, ∀ B ∈ Ω'.abs, B.containsLoanShr ℓ = Bool.true →
             optQpLe (fracsAbsReq B.absId ℓ) (f_total' ℓ)) ∧
           (∀ ℓ q, qTargets ℓ = some q →
             Ω'.containsBorrowShrRes ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ f_total' ℓ = some q) ∧
           (∀ ℓ, (f_total' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
           (∀ ℓ v_shr, Ω'.findSharedLoanVal? ℓ = some v_shr →
             ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
               ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym) ∧
           ShrCtxLocalEvalAgree qTargets Ω' ρ.vars S ∧
           (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω'.containsLoan ℓ)⌝ -∗
          shrTokBag γt L S f_pool' ls_pool' -∗
          OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' qTargets ls_pool' L_ext S_ext (Ω.removeAbs A.absId) ρ)) := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext,
    %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  have hedges_ne : ∀ e ∈ edges, e.prodId ≠ A.absId ∧ e.consId ≠ A.absId := by
    intro e he
    obtain ⟨⟨P, hP, hp⟩, ⟨C, hC, hc, hcw⟩⟩ := hedges e he
    refine ⟨fun heq => hnoWaiter C hC (heq ▸ hcw), fun heq => ?_⟩
    have hCA := abs_eq_of_nodup_absId hnd hC hmem (hc.trans heq)
    subst C; rw [hwaits] at hcw; cases hcw
  have hexOut_nil : edgesExtraOuts edges A.absId = [] := by
    dsimp only [edgesExtraOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he; simp [(hedges_ne e he).1]
  have hexIn_nil : edgesExtraIns edges A.absId = [] := by
    dsimp only [edgesExtraIns]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he; simp [(hedges_ne e he).2]
  have hexShrOut_nil : edgesExtraShrOuts edges A.absId = [] := by
    dsimp only [edgesExtraShrOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he; simp [(hedges_ne e he).1]
  have hexShrIn_nil : edgesExtraShrIns edges A.absId = [] := by
    dsimp only [edgesExtraShrIns]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he; simp [(hedges_ne e he).2]
  have hedges' : HandoffEdgesWF (Ω.removeAbs A.absId) edges := by
    intro e he
    obtain ⟨⟨P, hP, hp⟩, ⟨C, hC, hc, hcw⟩⟩ := hedges e he
    refine ⟨⟨P, List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr (hp.symm ▸ (hedges_ne e he).1)⟩, hp⟩,
      ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr (hc.symm ▸ (hedges_ne e he).2)⟩, hc, hcw⟩⟩
  icases (OwnAbsListNested.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  rw [hexOut_nil, hexIn_nil, hexShrOut_nil, hexShrIn_nil]
  have hsb_perm : (stateValSymBs Ω).Perm
      ((A.vals.flatMap valAllSymBs) ++ stateValSymBs (Ω.removeAbs A.absId)) := by
    dsimp only [State.removeAbs, stateValSymBs]
    exact (List.Perm.append_left _ (absValSymBs_removeAbs hmem hnd)).trans
      (List.perm_append_comm_assoc _ _ _)
  icases (symRawShrBagOf_perm hsb_perm |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with
    ⟨Hsb_A, Hsb_rem⟩
  isplitl [HA]; · iexact HA
  isplitl [Hsb_A]; · iexact Hsb_A
  isplitl [Hpool]; · iexact Hpool
  iintro %f_pool' %ls_pool' ⟨%hls', %hcov', %hpool_res', %he', %ha', %hqt', %hS', %hval', %hagree', %hL_ext_cl⟩ Hpool'
  have hnd' : ((Ω.removeAbs A.absId).abs.map RegionAbs.absId).Nodup := by
    have hsub : ((Ω.removeAbs A.absId).abs.map RegionAbs.absId).Sublist (Ω.abs.map RegionAbs.absId) :=
      List.Sublist.map _ (List.filter_sublist)
    exact hsub.nodup hnd
  have hsb_nd' : (stateValSymBs (Ω.removeAbs A.absId)).Nodup :=
    (List.nodup_append.mp (hsb_perm.nodup hsb_nd)).2.1
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.removeAbs A.absId), (S_sym σ).isSome = Bool.true :=
    fun σ hm => hsb_some σ (hsb_perm.symm.mem_iff.mp (List.mem_append_right _ hm))
  have hproj_some' : ∀ B ∈ (Ω.removeAbs A.absId).abs, ∀ p ∈ B.projs,
      p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) :=
    fun B hB => hproj_some B (List.mem_filter.mp hB).1
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.removeAbs A.absId).containsLoan ℓ ∧ ¬ (Ω.removeAbs A.absId).containsLoanShr ℓ ∧
      ¬ (Ω.removeAbs A.absId).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨_, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨hL_ext_cl ℓ ℓ_pl hLe, ?_, ?_, hLeq⟩
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnshr (Or.inl ⟨id, u, hg, hc⟩)
      · exact hnshr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnmut (Or.inl ⟨id, u, hg, hc⟩)
      · exact hnmut (Or.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
  have hdag' : ∀ P ∈ (Ω.removeAbs A.absId).abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔
        ∃ C ∈ (Ω.removeAbs A.absId).abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
    intro P hP
    obtain ⟨hnd_c, hmem_c, hed_c, hcon_c⟩ := hdag P (List.mem_filter.mp hP).1
    refine ⟨hnd_c, ?_, hed_c, hcon_c⟩
    intro cid
    constructor
    · intro hcid
      obtain ⟨C, hC, rfl, hcw⟩ := (hmem_c cid).mp hcid
      have hneCA : C.absId ≠ A.absId := by
        intro heq
        have hCA := abs_eq_of_nodup_absId hnd hC hmem heq
        subst C; rw [hwaits] at hcw; cases hcw
      exact ⟨C, List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hneCA⟩, rfl, hcw⟩
    · rintro ⟨C, hC, rfl, hcw⟩
      exact (hmem_c C.absId).mpr ⟨C, (List.mem_filter.mp hC).1, rfl, hcw⟩
  iexists edges
  isplitl []
  · ipureintro
    exact ⟨⟨hnd', hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', he', ha', hqt',
      hS', hval', hagree', hL_ext', hS_ext, hdag'⟩, hedges'⟩
  dsimp only [State.removeAbs]
  iframe Henv Habs_rem Hpool' Hsb_rem

theorem OwnStateNested.updateAbsProjs_setBack {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff} {A : RegionAbs}
    (hmem : A ∈ Ω.abs)
    (hback : ∀ B ∈ Ω.abs, B.absId ≠ A.absId → ρ'.getBack B.absId = ρ.getBack B.absId)
    (hvars : ρ'.vars = ρ.vars) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      iprop(∃ extraOuts extraIn extraShrOuts extraShrIn,
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
          extraOuts extraIn extraShrOuts extraShrIn ∗
        (∀ projs' : List AbsProj,
          ⌜(∀ p ∈ projs', p.isPending = Bool.false →
              ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
           (∀ ℓ, ({ A with projs := projs' } : RegionAbs).containsLoanShr ℓ = A.containsLoanShr ℓ) ∧
           (∀ ℓ, ({ A with projs := projs' } : RegionAbs).containsLoanMut ℓ = A.containsLoanMut ℓ) ∧
           (∀ ℓ, ({ A with projs := projs' } : RegionAbs).containsLoan ℓ = A.containsLoan ℓ)⌝ -∗
          OwnAbsEntryNested γt M L S S_sym ρ' ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId)
            { A with projs := projs' } extraOuts extraIn extraShrOuts extraShrIn -∗
          OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool qTargets ls_pool L_ext S_ext (Ω.updateAbsProjs A.absId projs') ρ')) := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsListNested.focus_abs hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  iexists (edgesExtraOuts edges A.absId), (edgesExtraIns edges A.absId),
    (edgesExtraShrOuts edges A.absId), (edgesExtraShrIns edges A.absId)
  isplitl [HA]; · iexact HA
  iintro %projs' ⟨%hp_some, %hcls, %hclm, %hclo⟩ HA'
  let Ω' := Ω.updateAbsProjs A.absId projs'
  have hnd' : (Ω'.abs.map RegionAbs.absId).Nodup := by
    dsimp only [Ω']; rw [updateAbsProjs_abs_map_absId']; exact hnd
  have hsb_eq : stateValSymBs Ω' = stateValSymBs Ω := by
    dsimp only [stateValSymBs, Ω', State.updateAbsProjs]
    rw [List.flatMap_map]; congr 2; funext (B : RegionAbs)
    by_cases h : B.absId == A.absId <;> simp [h]
  have hcls_eq : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id, u, hg, hc⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBeq; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte] at hc
          exact .inr ⟨B₀, hB₀, (hcls ℓ).symm.trans hc⟩
        · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hc
          exact .inr ⟨B₀, hB₀, hc⟩
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id, u, hg, hc⟩
      · refine .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
          List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        by_cases hBeq : B.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB hmem hBeq; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte]; exact (hcls ℓ).trans hc
        · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hc
  have hclm_eq : ∀ ℓ, Ω'.containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id, u, hg, hc⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBeq : B₀.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem hBeq; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte] at hc
          exact .inr ⟨B₀, hB₀, (hclm ℓ).symm.trans hc⟩
        · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hc
          exact .inr ⟨B₀, hB₀, hc⟩
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id, u, hg, hc⟩
      · refine .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
          List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        by_cases hBeq : B.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB hmem hBeq; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte]; exact (hclm ℓ).trans hc
        · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hc
  have hcbr_eq : ∀ ℓ, Ω'.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id, u, hg, hc⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact .inr ⟨B₀, hB₀, by by_cases h : B₀.absId = A.absId <;> simpa [h, RegionAbs.containsBorrowShrRes] using hc⟩
    · rintro (⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact .inl ⟨id, u, hg, hc⟩
      · refine .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
          List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        by_cases h : B.absId = A.absId <;> simpa [h, RegionAbs.containsBorrowShrRes] using hc
  have hfind_eq : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
    intro ℓ; dsimp only [State.findSharedLoanVal?, Ω', State.updateAbsProjs]
    rw [List.findSome?_map]
    refine congrArg (fun x => _ <|> x)
      (congrArg (fun fn => List.findSome? fn Ω.abs) (funext fun (B : RegionAbs) => ?_))
    by_cases h : B.absId = A.absId <;> simp [h]
  have hfoldAbs : foldAbsFrac Ω'.abs fracsAbsOut = foldAbsFrac Ω.abs fracsAbsOut := by
    have hfold_gen : ∀ xs : List RegionAbs,
        foldAbsFrac (xs.map fun B => if B.absId == A.absId then { B with projs := projs' } else B) fracsAbsOut =
          foldAbsFrac xs fracsAbsOut := by
      intro xs
      induction xs with
      | nil => rfl
      | cons B rest ih =>
        simp only [List.map_cons, foldAbsFrac_cons]
        have hB : (if B.absId == A.absId then { B with projs := projs' } else B).absId = B.absId := by
          by_cases h : B.absId = A.absId <;> simp [h]
        rw [hB, ih]
    exact hfold_gen Ω.abs
  have hedges' : HandoffEdgesWF Ω' edges := by
    intro e he
    obtain ⟨⟨P, hP, hp⟩, ⟨C, hC, hc, hcw⟩⟩ := hedges e he
    refine ⟨⟨if P.absId == A.absId then { P with projs := projs' } else P,
      List.mem_map.mpr ⟨P, hP, rfl⟩, ?_⟩,
      ⟨if C.absId == A.absId then { C with projs := projs' } else C,
      List.mem_map.mpr ⟨C, hC, rfl⟩, ?_, ?_⟩⟩
    · split <;> exact hp
    · split <;> exact hc
    · split <;> exact hcw
  have hdag' : ∀ P ∈ Ω'.abs,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔
        ∃ C ∈ Ω'.abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
    intro P hP
    obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
    obtain ⟨hnd_c, hmem_c, hed_c, hcon_c⟩ := hdag P₀ hP₀
    have hPid : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).absId = P₀.absId := by
      split <;> rfl
    have hPed : ∀ cid, (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).edgeOutTysFor cid =
        P₀.edgeOutTysFor cid := fun cid => by split <;> rfl
    have hPcon : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).consumers = P₀.consumers := by
      split <;> rfl
    refine ⟨by rw [hPid]; exact hnd_c, ?_, fun cid => by rw [hPid, hPed]; exact hed_c cid, by rw [hPid, hPcon]; exact hcon_c⟩
    intro cid
    rw [hPid]
    constructor
    · intro hcid
      obtain ⟨C₀, hC₀, rfl, hcw⟩ := (hmem_c cid).mp hcid
      refine ⟨if C₀.absId == A.absId then { C₀ with projs := projs' } else C₀,
        List.mem_map.mpr ⟨C₀, hC₀, rfl⟩, ?_, ?_⟩
      · split <;> rfl
      · split <;> exact hcw
    · rintro ⟨C, hC, rfl, hcw⟩
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      have hCid : (if C₀.absId == A.absId then { C₀ with projs := projs' } else C₀).absId = C₀.absId := by
        split <;> rfl
      have hCw : P₀.absId ∈ C₀.waitsOn := by split at hcw <;> exact hcw
      rw [hCid]
      exact (hmem_c C₀.absId).mpr ⟨C₀, hC₀, rfl, hCw⟩
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd', hsb_eq ▸ hsb_nd, fun σ hσ => hsb_some σ (hsb_eq ▸ hσ), ?_, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hcls_eq ℓ).mp hc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext,
      hdag'⟩, hedges'⟩
    · intro B hB p hp hnp
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases h : B₀.absId = A.absId
      · simp only [beq_iff_eq.mpr h, ↓reduceIte] at hp; exact hp_some p hp hnp
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hnp
    · intro ℓ h; rw [hfoldAbs]; exact hshr_e ℓ h
    · intro ℓ B hB hcB
      rw [hfoldAbs]
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases h : B₀.absId = A.absId
      · have hBA := abs_eq_of_nodup_absId hnd hB₀ hmem h; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hcB ⊢
        exact hshr_a ℓ B₀ hB₀ ((hcls ℓ).symm.trans hcB)
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hcB ⊢
        exact hshr_a ℓ B₀ hB₀ hcB
    · intro ℓ q hq
      obtain ⟨hcbr, hnshr, hft⟩ := hqt ℓ q hq
      exact ⟨(hcbr_eq ℓ).mpr hcbr, fun hc => hnshr ((hcls_eq ℓ).mp hc), by rw [hfoldAbs]; exact hft⟩
    · intro ℓ hs; rw [hfoldAbs] at hs; exact hS ℓ hs
    · intro ℓ v_shr hf; rw [hfind_eq] at hf
      obtain ⟨u_pl, hv_s, hSℓ, hno, hvm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hno, hvars ▸ hvm⟩
    · exact hagree.congr_state (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ) |>.congr_env
        (fun _ _ => by rw [hvars])
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr ((hcls_eq ℓ).mp hc), fun hm => hnmut ((hclm_eq ℓ).mp hm), hLeq⟩
      rcases hcl with ⟨id, u, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, u, hg, hc⟩
      · refine .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
          List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        by_cases h : B.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hnd hB hmem h; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte]; exact (hclo ℓ).trans hc
        · simp [h, hc]
  irevert Henv; rw [← hvars]; iintro Henv
  rw [show (Ω.updateAbsProjs A.absId projs').env = Ω.env from rfl,
    ← (hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω)]
  iframe Henv Hpool Hsb
  dsimp only [State.updateAbsProjs]
  iapply (OwnAbsListNested.updateAbsProjs hnd hmem).mpr
  isplitl [HA']; · iexact HA'
  · iapply (OwnAbsListNested.congr_env (ρ := ρ) (ρ' := ρ') fun B hB =>
      have hBm := List.mem_filter.mp hB
      hback B hBm.1 (bne_iff_ne.mp hBm.2)) $$ Habs_rem

theorem OwnStateNested.insert_id_sym {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap uMap' : Unnamed → Option LLBC.Unnamed}
    {bMap bMap' : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' qTargets : FracMap} {ls_pool ls_pool' : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {id : Ident} {w : Val} {f_w fl_w : FracMap}
    (hnone : Ω id = none)
    (hsb_nd' : (stateValSymBs (Ω.set id w)).Nodup)
    (hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set id w), (S_sym' σ).isSome = Bool.true)
    (hproj_some' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hsym_env' : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hsym_abs' : ∀ A ∈ Ω.abs, ∀ σ, A.containsProjsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hsym_abs_vals' : ∀ A ∈ Ω.abs, ∀ σ, A.containsValsSym σ = Bool.true → S_sym' σ = S_sym σ)
    (hu_eq : ∀ u', id ≠ .unnamed u' → Ω (.unnamed u') ≠ none → uMap' u' = uMap u')
    (hb_eq : ∀ x', id ≠ .var x' → Ω (.var x') ≠ none → bMap' x' = bMap x')
    (hls' : ls_pool'.Nodup)
    (hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool')
    (hpool_res' : ∀ ℓ, (Ω.set id w).containsLoanShr ℓ → optFracIsPos (f_pool' ℓ))
    (hshr_e' : ∀ ℓ, (∃ id' u', (Ω.set id w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ =
      foldEnvFrac (Ω.set id w).env (fun id' => if id' == id then fl_w else loanFracsEnv id') ℓ)
    (hshr_a' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
          (fun id' => if id' == id then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut)) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      (Ω.set id w).containsBorrowShrRes ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.set id w).env
        (fun id' => if id' == id then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut)) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set id w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym')
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set id w) ρ.vars S)
    (hL_ext_w : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (shrTokBag γt L S f_pool ls_pool -∗ shrTokBag γt L S f_pool' ls_pool') -∗
      symRawShrBagOf γt S_sym' (valAllSymBs w) -∗
      OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id') id w -∗
      OwnStateNested γt M L S S_sym' uMap' bMap' ctx
        (fun id' => if id' == id then f_w else fracsEnv id')
        (fun id' => if id' == id then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' L_ext S_ext (Ω.set id w) ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, _, _, _, _, _, _, _, _, _, _, _, _, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩ Hpool_vs Hsb_w Hw
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.set id w).containsLoan ℓ ∧ ¬ (Ω.set id w).containsLoanShr ℓ ∧
      ¬ (Ω.set id w).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
    obtain ⟨hw_nshr, hw_nmut⟩ := hL_ext_w ℓ ℓ_pl hLe
    refine ⟨?_, ?_, ?_, heqL⟩
    · rcases hcl with ⟨id', u', hg, hc⟩ | hA
      · have hne : id' ≠ id := fun heq => by subst heq; rw [hnone] at hg; cases hg
        exact .inl ⟨id', u', by rw [State.set_apply]; simp [hne, hg], hc⟩
      · exact .inr hA
    · rintro (⟨id', u', hg, hcs⟩ | hA)
      · rw [State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nshr] at hcs; cases hcs
        · exact hnshr (.inl ⟨id', u', hg, hcs⟩)
      · exact hnshr (.inr hA)
    · rintro (⟨id', u', hg, hcm⟩ | hA)
      · rw [State.set_apply] at hg; split at hg
        · cases hg; rw [hw_nmut] at hcm; cases hcm
        · exact hnmut (.inl ⟨id', u', hg, hcm⟩)
      · exact hnmut (.inr hA)
  ihave Hpool' := Hpool_vs $$ Hpool
  iexists edges
  isplitl []
  · ipureintro
    exact ⟨⟨hnd, hsb_nd', hsb_some', hproj_some', hls', hcov', hpool_res', hshr_e', hshr_a',
      hqt', hS', hval', hagree', hL_ext', hS_ext, hdag⟩, hedges⟩
  dsimp only [State.set]
  isplitl [Henv Hw]
  · iapply (BI.BigSepM.bigSepM_insert (M := StateF) hnone).2
    isplitl [Hw]; · iexact Hw
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := StateF) Ω.env id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
            (fun id' => if id' == id then f_w else fracsEnv id')
            (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' := by
        intro id' u' hget'
        have hget'_s : Ω id' = some u' := hget'
        have hne' : id ≠ id' := fun heq => by rw [← heq, hnone] at hget'_s; cases hget'_s
        have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_uMap fun u heq => by subst heq; exact hu_eq u hne' (by simp [hget'_s])
        have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_bMap fun x heq => by subst heq; exact hb_eq x hne' (by simp [hget'_s])
        have h3 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_symCtx fun σ hcs => (hsym_env' id' u' hget'_s σ hcs).symm
        have h4 : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap' bMap' fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ.vars uMap' bMap'
              (fun id' => if id' == id then f_w else fracsEnv id')
              (fun id' => if id' == id then fl_w else loanFracsEnv id') id' u' :=
          OwnIdEntry.congr_frac (by simp [hne'.symm]) (by simp [hne'.symm])
        exact ((h1.trans h2).trans h3).trans h4
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsListNested.congr_symCtx hsym_abs') $$ Habs
  isplitl [Hpool']; · iexact Hpool'
  · have hsb_perm : (stateValSymBs { Ω with env := Iris.Std.PartialMap.insert Ω.env id w }).Perm
        (valAllSymBs w ++ stateValSymBs Ω) := by
      dsimp only [stateValSymBs]; rw [← List.append_assoc]
      exact List.Perm.append_right _ (stateEnvSymBs_insert hnone)
    have hsym_old : ∀ σ ∈ stateValSymBs Ω, S_sym' σ = S_sym σ := by
      intro σ hm
      rcases List.mem_append.mp hm with he | ha
      · obtain ⟨id', u', hg, hcs⟩ := mem_stateEnvSymBs_iff.mp he
        exact hsym_env' id' u' hg σ (valContainsSym_of_valContainsSymB hcs)
      · obtain ⟨A, hA, ha'⟩ := List.mem_flatMap.mp ha
        obtain ⟨u, hu, hus⟩ := List.mem_flatMap.mp ha'
        refine hsym_abs_vals' A hA σ ?_
        simp only [RegionAbs.containsValsSym, List.any_eq_true]
        exact ⟨u, hu, valContainsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hus)⟩
    iapply (symRawShrBagOf_perm hsb_perm).mpr
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_w]; · iexact Hsb_w
    · iapply (symRawShrBagOf_congr_symCtx hsym_old) $$ Hsb

theorem OwnStateNested.insert_shr_borrow {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {τ₀ : Ty} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ : ρ.vars.lookup? (.anon u₀) = some hv) (hS_hv : ∃ u_pl, S ℓ₀ = some (u_pl, hv))
    (hf_pool_ℓ₀ : optFracIsPos (f_pool ℓ₀)) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ')⌝ ∗
        OwnStateNested γt M L S S_sym uMap' bMap ctx fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' L_ext S_ext (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  icases shrTokBag_split_half_pos γt L S hf_pool_ℓ₀ hls hcov $$ Hpool with
    ⟨%q₀, %hfq, Htok, Hpool'⟩
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ₀ then some q₀.half.toShrFrac else f_pool ℓ'
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then none else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u₀ then FracMap.single ℓ₀ q₀.half.toShrFrac else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' =>
    if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
  have hadd_half : FracMap.add f_pool' (FracMap.single ℓ₀ q₀.half.toShrFrac) = f_pool := by
    funext ℓ'; by_cases h : ℓ' = ℓ₀
    · subst h; simp [f_pool', hfq, FracMap.add_apply, FracMap.single, optQpAdd]
    · simp [f_pool', h, FracMap.add_apply, FracMap.single]
  have hfe : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env fracsEnv' =
      FracMap.add (FracMap.single ℓ₀ q₀.half.toShrFrac) (foldEnvFrac Ω.env fracsEnv) :=
    foldEnvFrac_set_of_none' fracsEnv (FracMap.single ℓ₀ q₀.half.toShrFrac) hnone
  have hpe : FracMap.add f_pool' (foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env fracsEnv') =
      FracMap.add f_pool (foldEnvFrac Ω.env fracsEnv) := by
    rw [hfe, ← FracMap.add_assoc, hadd_half]
  have htot : FracMap.add f_pool'
      (FracMap.add (foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env fracsEnv')
        (foldAbsFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).abs fracsAbsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
    change FracMap.add f_pool'
      (FracMap.add (foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env fracsEnv') (foldAbsFrac Ω.abs fracsAbsOut)) = _
    rw [← FracMap.add_assoc, hpe, FracMap.add_assoc]
  have hfle : foldEnvFrac (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).env loanFracsEnv' =
      foldEnvFrac Ω.env loanFracsEnv := by
    rw [foldEnvFrac_set_of_none' loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ) (fun z hz => by rw [hnone] at hz; cases hz) rfl
  have hcls_imp : ∀ ℓ, (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; cases hcw
      · rw [State.set_ne _ _ hid] at hg; exact .inl ⟨id, z, hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀))).Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]; refine List.Perm.append_right _ ?_
    simpa [valAllSymBs] using stateEnvSymBs_insert (env := Ω.env) (v := .borrowShr ℓ₀ τ₀) hnone
  have hpool_pos_pres : ∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ') := by
    intro ℓ' hpos'
    by_cases he : ℓ' = ℓ₀
    · subst he; simp only [f_pool', beq_self_eq_true, ↓reduceIte, optFracIsPos]; exact q₀.half.property
    · simpa [f_pool', he] using hpos'
  have hcov' : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool := by
    intro ℓ hs; by_cases he : ℓ = ℓ₀
    · subst he; exact hcov ℓ (by rw [hfq]; rfl)
    · exact hcov ℓ (by simpa [f_pool', he] using hs)
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).containsLoan ℓ ∧
      ¬ (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).containsLoanShr ℓ ∧
      ¬ (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
    intro ℓ ℓ_pl hLe
    obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
    refine ⟨?_, fun hc => hnshr (hcls_imp ℓ hc), ?_, hLeq⟩
    · rcases hcl with ⟨id, u, hg, hc⟩ | hA
      · have hne : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
        exact .inl ⟨id, u, by rw [State.set_ne _ _ hne]; exact hg, hc⟩
      · exact .inr hA
    · rintro (⟨id, u, hg, hc⟩ | hA)
      · by_cases hid : id = .unnamed u₀
        · subst hid; rw [State.set_self] at hg; cases hg; cases hc
        · rw [State.set_ne _ _ hid] at hg; exact hnmut (.inl ⟨id, u, hg, hc⟩)
      · exact hnmut (.inr hA)
  iexists uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool
  isplitl []; · ipureintro; exact hpool_pos_pres
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_perm.symm.nodup hsb_nd, fun σ hσ => hsb_some σ (hsb_perm.mem_iff.mp hσ), hproj_some,
      hls, hcov', fun ℓ hc => hpool_pos_pres ℓ (hpool_res ℓ (hcls_imp ℓ hc)),
      fun ℓ h => by
        rw [htot, hfle]; apply hshr_e ℓ
        rcases h with ⟨id, w, hg, hcw⟩
        by_cases hid : id = .unnamed u₀
        · subst hid; rw [State.set_self] at hg; cases hg; cases hcw
        · rw [State.set_ne _ _ hid] at hg; exact ⟨id, w, hg, hcw⟩,
      fun ℓ B hB hcB => by rw [htot]; exact hshr_a ℓ B hB hcB,
      fun ℓ q hq => by
        obtain ⟨hcbr, hnshr, hft⟩ := hqt ℓ q hq
        refine ⟨?_, fun hc => hnshr (hcls_imp ℓ hc), by rw [htot]; exact hft⟩
        rcases hcbr with ⟨id, u, hg, hc⟩ | hA
        · have hne : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
          exact .inl ⟨id, u, by rw [State.set_ne _ _ hne]; exact hg, hc⟩
        · exact .inr hA,
      fun ℓ hs => by rw [htot] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => by rw [hfind_set] at hf; exact hval ℓ v_shr hf,
      hagree', hL_ext', hS_ext, hdag⟩, hedges⟩
  ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym
      (stateValSymBs (Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀))) $$ [Hsb]
  · iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb
  dsimp only [State.set]
  isplitl [Henv Htok]
  · iapply (BI.BigSepM.bigSepM_insert (M := StateF) hnone).2
    isplitl [Htok]
    · dsimp only [OwnIdEntry, OwnAnonEntry]
      have hu_none : uMap' u₀ = none := by simp [uMap']
      rw [hu_none]
      iexists (.borrowShr (L ℓ₀)), hv
      isplitl []; · ipureintro; exact ⟨rfl, fun _ => hρ⟩
      simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]
      iapply (OwnValLoanFrac.of_optShrTok_abs' τ₀ hS_hv) $$ Htok
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := StateF) Ω.env id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry γt L S S_sym ρ.vars uMap' bMap fracsEnv' loanFracsEnv' id' u' := by
        intro id' u' hget'
        have hget'_s : Ω id' = some u' := hget'
        have hne' : Ident.unnamed u₀ ≠ id' := fun heq => by rw [← heq, hnone] at hget'_s; cases hget'_s
        have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' :=
          OwnIdEntry.congr_uMap fun u heq => by
            subst heq
            have hne_u : u ≠ u₀ := fun hu_eq => hne' (congrArg Ident.unnamed hu_eq.symm)
            simp [uMap', hne_u]
        have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym ρ.vars uMap' bMap fracsEnv' loanFracsEnv' id' u' :=
          OwnIdEntry.congr_frac (by simp [fracsEnv', hne'.symm]) (by simp [loanFracsEnv', hne'.symm])
        exact h1.trans h2
      iapply (BI.BigSepM.bigSepM_mono hmono) $$ Henv
  iframe Habs Hpool' Hsb'

theorem OwnStateNested.insert_mut_borrow_sym {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ₀ : SymId} {τ₀ : Ty}
    {v_out_llbc : LLBC.Val} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none)
    (hρ_anon : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_sym : ρ.vars.lookup? (.sym σ₀) = some hv)
    (hpl : OwnPlainValTy τ₀ v_out_llbc hv) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_out_llbc) -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap' fracsEnv' loanFracsEnv',
        OwnStateNested γt M L S S_sym uMap' bMap ctx fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ τ₀))) ρ) := by
  let w : Val := .borrowMut ℓ₀ (.sym σ₀ τ₀)
  have hfe :
      let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) w).env fracsEnv' = foldEnvFrac Ω.env fracsEnv := by
    dsimp only; rw [foldEnvFrac_set_of_none' fracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfle :
      let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) w).env loanFracsEnv' = foldEnvFrac Ω.env loanFracsEnv := by
    dsimp only; rw [foldEnvFrac_set_of_none' loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ) (fun z hz => by rw [hnone] at hz; cases hz) rfl
  have hcls_imp : ∀ ℓ, (Ω.set (.unnamed u₀) w).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [w, Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact .inl ⟨id, z, hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hcbr_mono : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.set (.unnamed u₀) w).containsBorrowShrRes ℓ := by
    intro ℓ hc
    rcases hc with ⟨id, z, hg, hcb⟩ | ⟨B, hB, hcb⟩
    · have hne : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
      exact .inl ⟨id, z, by rw [State.set_ne _ _ hne]; exact hg, hcb⟩
    · exact .inr ⟨B, hB, hcb⟩
  have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) w)).Perm (stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]; refine List.Perm.append_right _ ?_
    simpa [w, valAllSymBs] using stateEnvSymBs_insert (env := Ω.env) (v := w) hnone
  iintro Hst Hmut
  ihave Hpack : LLBC.Iris.LUpd γt M (∃ u_pl : LLBC.Unnamed, (u_pl ↦anon[γt] (.borrowMut (L ℓ₀) v_out_llbc))) $$ [Hmut]
  · iapply (LLBC.Iris.LUpd_bupd (LLBC.Iris.llbcThread_pack_anon (v := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [LLBC.Val.isLLBC, hpl.to_ownPlainVal.isLLBC]))) $$ [Hmut]
    dsimp only [LLBC.Iris.mutLoanTok, LLBC.Iris.ownValCellsNoAddr]; iexact Hmut
  imod Hpack with ⟨%u_pl, Hpt⟩
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then some u_pl else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
  icases OwnStateNested.extract_pure $$ Hst with
    ⟨⟨_, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, _, _⟩, Hst⟩
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) w) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  iapply LLBC.Iris.LUpd_intro
  iexists uMap', fracsEnv', loanFracsEnv'
  ihave Hid_bag : (shrTokBag (GF := GF) γt L S f_pool ls_pool -∗ shrTokBag γt L S f_pool ls_pool) $$ []
  · iintro Hbag; iexact Hbag
  ihave Hsb_w : symRawShrBagOf (GF := GF) γt S_sym (valAllSymBs w) $$ []
  · dsimp only [w, valAllSymBs, symRawShrBagOf]; ipureintro; trivial
  ihave Hw : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap' bMap fracsEnv' loanFracsEnv' (.unnamed u₀) w $$ [Hpt]
  · ihave Hpt' : (LLBC.Iris.RtLoc.anon u_pl ↦llbc[γt] (.borrowMut (L ℓ₀) v_out_llbc)) $$ [Hpt]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
    iapply (OwnIdEntry.mk_some_loc' (uMap := uMap') (bMap := bMap)
      (fracs := fracsEnv') (loanFracs := loanFracsEnv')
      (id := .unnamed u₀) (v := w) (loc := .anon u_pl) (v_llbc := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [idRtLoc?, uMap']) (fun _ => hρ_anon)) $$ Hpt'
    simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]
    iapply OwnValLoanFrac.of_borrowMut
    iapply (OwnValLoanFrac.of_sym hρ_sym hpl)
  iapply (OwnStateNested.insert_id_sym (S_sym' := S_sym)
    (uMap' := uMap') (bMap' := bMap) (f_pool' := f_pool) (ls_pool' := ls_pool)
    (f_w := FracMap.empty) (fl_w := FracMap.empty) hnone
    (hsb_perm.symm.nodup hsb_nd) (fun σ hσ => hsb_some σ (hsb_perm.mem_iff.mp hσ))
    hproj_some (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun u' hne _ => by simp [uMap', mt (fun (he : u' = u₀) => congrArg Ident.unnamed he.symm) hne])
    (fun _ _ _ => rfl) hls hcov (fun ℓ hc => hpool_res ℓ (hcls_imp ℓ hc))
    (fun ℓ h => by
      have hfe' := hfe; have hfle' := hfle
      dsimp only at hfe' hfle'; rw [hfe', hfle']; apply hshr_e
      rcases h with ⟨id, z, hg, hcw⟩
      by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [w, Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact ⟨id, z, hg, hcw⟩)
    (fun ℓ B hB hcB => by have hfe' := hfe; dsimp only at hfe'; rw [hfe']; exact hshr_a ℓ B hB hcB)
    (fun ℓ q hq => let ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
      have hfe' := hfe
      ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by dsimp only at hfe'; rw [hfe']; exact hft_q⟩)
    (fun ℓ hs => by have hfe' := hfe; dsimp only at hfe'; rw [hfe'] at hs; exact hS ℓ hs)
    (fun ℓ v_shr hf => by rw [hfind_set] at hf; exact hval ℓ v_shr hf)
    hagree' (fun _ _ _ => ⟨rfl, rfl⟩)) $$ Hst Hid_bag Hsb_w Hw

theorem OwnStateNested.insert_mut_borrow_symB {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {u₀ : Unnamed} {ℓ₀ : Loan} {σ_new : SymId} {τ₀ : Ty}
    {v_out_llbc : LLBC.Val} {shr_new : ShrList} {hv : DataVal}
    (hu : Ω.UniqueLoanShr) (hnone : Ω (.unnamed u₀) = none) (hfresh_σ : Ω.FreshSym σ_new)
    (hρ_anon : ρ.vars.lookup? (.anon u₀) = some hv)
    (hρ_sym : ρ.vars.lookup? (.sym σ_new) = some hv)
    (hmatch : SymTyMatchesOwn τ₀ v_out_llbc hv)
    (htok : SymShrTokMatch shr_new (symShrLeaves τ₀ v_out_llbc hv)) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((L ℓ₀) ↦mut[γt] v_out_llbc) -∗
      symRawShrTokBag γt shr_new -∗
      LLBC.Iris.LUpd γt M iprop(∃ uMap' fracsEnv' loanFracsEnv',
        OwnStateNested γt M L S (S_sym.put σ_new (.owned v_out_llbc shr_new)) uMap' bMap ctx
          fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ₀))) ρ) := by
  let w : Val := .borrowMut ℓ₀ (.symB σ_new τ₀)
  let S_sym' : SymCtx := S_sym.put σ_new (.owned v_out_llbc shr_new)
  have hfe :
      let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) w).env fracsEnv' = foldEnvFrac Ω.env fracsEnv := by
    dsimp only; rw [foldEnvFrac_set_of_none' fracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfle :
      let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
      foldEnvFrac (Ω.set (.unnamed u₀) w).env loanFracsEnv' = foldEnvFrac Ω.env loanFracsEnv := by
    dsimp only; rw [foldEnvFrac_set_of_none' loanFracsEnv FracMap.empty hnone, FracMap.empty_add]
  have hfind_set : ∀ ℓ, (Ω.set (.unnamed u₀) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    State.findSharedLoanVal?_eq_of_set_no_loanShr (hu ℓ) (fun z hz => by rw [hnone] at hz; cases hz) rfl
  have hcls_imp : ∀ ℓ, (Ω.set (.unnamed u₀) w).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id, z, hg, hcw⟩ | ⟨B, hB, hcw⟩)
    · by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [w, Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact .inl ⟨id, z, hg, hcw⟩
    · exact .inr ⟨B, hB, hcw⟩
  have hcbr_mono : ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.set (.unnamed u₀) w).containsBorrowShrRes ℓ := by
    intro ℓ hc
    rcases hc with ⟨id, z, hg, hcb⟩ | ⟨B, hB, hcb⟩
    · have hne : id ≠ .unnamed u₀ := fun heq => by rw [heq, hnone] at hg; cases hg
      exact .inl ⟨id, z, by rw [State.set_ne _ _ hne]; exact hg, hcb⟩
    · exact .inr ⟨B, hB, hcb⟩
  have hsb_perm : (stateValSymBs (Ω.set (.unnamed u₀) w)).Perm (σ_new :: stateValSymBs Ω) := by
    dsimp only [stateValSymBs, State.set]
    simpa [w, valAllSymBs] using List.Perm.append_right _ (stateEnvSymBs_insert (env := Ω.env) (v := w) hnone)
  have hnot_σ : σ_new ∉ stateValSymBs Ω := fun hm => by
    apply hfresh_σ
    rcases List.mem_append.mp hm with he | ha
    · obtain ⟨id', u', hg, hcs⟩ := mem_stateEnvSymBs_iff.mp he
      exact .inl ⟨id', u', hg, valContainsSym_of_valContainsSymB hcs⟩
    · obtain ⟨A, hA, ha'⟩ := List.mem_flatMap.mp ha
      obtain ⟨u, hu', hus⟩ := List.mem_flatMap.mp ha'
      refine .inr ⟨A, hA, ?_⟩
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨u, hu', valContainsSym_of_valContainsSymB (mem_valAllSymBs_iff.mp hus)⟩
  have hne_env : ∀ id' u', Ω id' = some u' → ∀ σ, u'.containsSym σ = Bool.true → σ ≠ σ_new :=
    fun id' u' hg σ hcs heq => hfresh_σ (.inl ⟨id', u', hg, heq ▸ hcs⟩)
  have hne_abs_projs : ∀ A ∈ Ω.abs, ∀ σ, A.containsProjsSym σ = Bool.true → σ ≠ σ_new :=
    fun A hA σ hcs heq => hfresh_σ (.inr ⟨A, hA, by simp [RegionAbs.containsSym, heq ▸ hcs]⟩)
  have hne_abs_vals : ∀ A ∈ Ω.abs, ∀ σ, A.containsValsSym σ = Bool.true → σ ≠ σ_new :=
    fun A hA σ hcs heq => hfresh_σ (.inr ⟨A, hA, by simp [RegionAbs.containsSym, heq ▸ hcs]⟩)
  iintro Hst Hmut Hraw_tok
  ihave Hpack : LLBC.Iris.LUpd γt M (∃ u_pl : LLBC.Unnamed, (u_pl ↦anon[γt] (.borrowMut (L ℓ₀) v_out_llbc))) $$ [Hmut]
  · iapply (LLBC.Iris.LUpd_bupd (LLBC.Iris.llbcThread_pack_anon (v := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [LLBC.Val.isLLBC, hmatch.isLLBC]))) $$ [Hmut]
    dsimp only [LLBC.Iris.mutLoanTok, LLBC.Iris.ownValCellsNoAddr]; iexact Hmut
  imod Hpack with ⟨%u_pl, Hpt⟩
  let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if u' == u₀ then some u_pl else uMap u'
  let fracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == .unnamed u₀ then FracMap.empty else loanFracsEnv id'
  icases OwnStateNested.extract_pure $$ Hst with
    ⟨⟨_, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, _, _⟩, Hst⟩
  have hsb_nd' : (stateValSymBs (Ω.set (.unnamed u₀) w)).Nodup :=
    hsb_perm.symm.nodup (List.nodup_cons.mpr ⟨hnot_σ, hsb_nd⟩)
  have hsb_some' : ∀ σ ∈ stateValSymBs (Ω.set (.unnamed u₀) w), (S_sym' σ).isSome = Bool.true := by
    intro σ hm
    rcases List.mem_cons.mp (hsb_perm.mem_iff.mp hm) with rfl | hm'
    · dsimp only [S_sym']; rw [SymCtx.put_self]; rfl
    · have hne : σ ≠ σ_new := fun he => hnot_σ (he ▸ hm')
      dsimp only [S_sym']; rw [SymCtx.put_ne _ hne]; exact hsb_some σ hm'
  have hproj_some' : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro A hA p hp hnp
    have hne : p.symId ≠ σ_new := hne_abs_projs A hA p.symId (by
      dsimp only [RegionAbs.containsProjsSym]; rw [List.any_eq_true]
      refine ⟨p, hp, ?_⟩
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [AbsProj.symId, AbsProj.containsSym]; exact beq_self_eq_true _
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp)
    dsimp only [S_sym']; rw [SymCtx.put_ne _ hne]; exact hproj_some A hA p hp hnp
  have hval' : ∀ ℓ v_shr, (Ω.set (.unnamed u₀) w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym' := by
    intro ℓ v_shr hf
    rw [hfind_set] at hf
    obtain ⟨u_pl', hv_s', hSℓ, hno, hvm⟩ := hval ℓ v_shr hf
    refine ⟨u_pl', hv_s', hSℓ, hno, ValMatchesLLBCShr.congr_symCtx (fun s hs => ?_) hvm⟩
    have hne : s ≠ σ_new := fun he =>
      not_freshSym_of_findSharedLoanVal? hf (valContainsSym_of_valContainsSymB (he ▸ hs)) hfresh_σ
    dsimp only [S_sym']; exact (SymCtx.put_ne _ hne _).symm
  have hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u₀) w) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_set ℓ) (fun ℓ _ => hfind_set ℓ)
  iapply LLBC.Iris.LUpd_intro
  iexists uMap', fracsEnv', loanFracsEnv'
  ihave Hid_bag : (shrTokBag (GF := GF) γt L S f_pool ls_pool -∗ shrTokBag γt L S f_pool ls_pool) $$ []
  · iintro Hbag; iexact Hbag
  ihave Hsb_w : symRawShrBagOf (GF := GF) γt S_sym' (valAllSymBs w) $$ [Hraw_tok]
  · dsimp only [w, valAllSymBs, symRawShrBagOf, S_sym']
    rw [SymCtx.put_self]; dsimp only [SymReal.shrOrig]
    iframe Hraw_tok
  ihave Hw : OwnIdEntry (GF := GF) γt L S S_sym' ρ.vars uMap' bMap fracsEnv' loanFracsEnv' (.unnamed u₀) w $$ [Hpt]
  · ihave Hpt' : (LLBC.Iris.RtLoc.anon u_pl ↦llbc[γt] (.borrowMut (L ℓ₀) v_out_llbc)) $$ [Hpt]
    · dsimp only [LLBC.Iris.pointsToAnon]; iexact Hpt
    iapply (OwnIdEntry.mk_some_loc' (uMap := uMap') (bMap := bMap)
      (fracs := fracsEnv') (loanFracs := loanFracsEnv')
      (id := .unnamed u₀) (v := w) (loc := .anon u_pl) (v_llbc := .borrowMut (L ℓ₀) v_out_llbc)
      (by simp [idRtLoc?, uMap']) (fun _ => hρ_anon)) $$ Hpt'
    simp only [fracsEnv', loanFracsEnv', beq_self_eq_true, ↓reduceIte]
    iapply OwnValLoanFrac.of_borrowMut
    iapply (OwnValLoanFrac.of_symB hρ_sym (SymCtx.put_self S_sym ..) hmatch htok)
  iapply (OwnStateNested.insert_id_sym (S_sym' := S_sym')
    (uMap' := uMap') (bMap' := bMap) (f_pool' := f_pool) (ls_pool' := ls_pool)
    (f_w := FracMap.empty) (fl_w := FracMap.empty) hnone
    hsb_nd' hsb_some' hproj_some'
    (fun id' u' hg σ hcs => by dsimp only [S_sym']; exact SymCtx.put_ne _ (hne_env id' u' hg σ hcs) _)
    (fun A hA σ hcs => by dsimp only [S_sym']; exact SymCtx.put_ne _ (hne_abs_projs A hA σ hcs) _)
    (fun A hA σ hcs => by dsimp only [S_sym']; exact SymCtx.put_ne _ (hne_abs_vals A hA σ hcs) _)
    (fun u' hne _ => by simp [uMap', mt (fun (he : u' = u₀) => congrArg Ident.unnamed he.symm) hne])
    (fun _ _ _ => rfl) hls hcov (fun ℓ hc => hpool_res ℓ (hcls_imp ℓ hc))
    (fun ℓ h => by
      have hfe' := hfe; have hfle' := hfle
      dsimp only at hfe' hfle'; rw [hfe', hfle']; apply hshr_e
      rcases h with ⟨id, z, hg, hcw⟩
      by_cases hid : id = .unnamed u₀
      · subst hid; rw [State.set_self] at hg; cases hg; simp [w, Val.containsLoanShr] at hcw
      · rw [State.set_ne _ _ hid] at hg; exact ⟨id, z, hg, hcw⟩)
    (fun ℓ B hB hcB => by have hfe' := hfe; dsimp only at hfe'; rw [hfe']; exact hshr_a ℓ B hB hcB)
    (fun ℓ q hq => let ⟨hcbr, hnoc, hft_q⟩ := hqt ℓ q hq
      have hfe' := hfe
      ⟨hcbr_mono ℓ hcbr, fun hc => hnoc (hcls_imp ℓ hc), by dsimp only at hfe'; rw [hfe']; exact hft_q⟩)
    (fun ℓ hs => by have hfe' := hfe; dsimp only at hfe'; rw [hfe'] at hs; exact hS ℓ hs)
    hval' hagree' (fun _ _ _ => ⟨rfl, rfl⟩)) $$ Hst Hid_bag Hsb_w Hw

end NestedEndAbsStateOps

/-! ## Section 4: `releaseAbsVals_insert_loop_nested`, `releaseAbsProjs_loop_nested`, & `reorg_endAbstraction_nested_base_sound` -/

section NestedEndAbsSound

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem absMutBorrowOutputsNested_eq_stage1a'
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.false) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx slots hvs =
        absMutBorrowOutputs γt L slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsNested, absMutBorrowOutputs]
    have htl := absMutBorrowOutputsNested_eq_stage1a' (γt := γt) (L := L)
      (ctx := ctx) (hvs := hvs) (fun p hp => h p (.tail _ hp))
    rw [h (ℓ, τ) (.head _)]
    simp only [Bool.false_eq_true, ↓reduceIte, htl]

private def mergeLoanList' (ls₁ ls₂ : List Loan) : List Loan :=
  ls₂.foldr (fun ℓ acc => if ℓ ∈ acc then acc else ℓ :: acc) ls₁

private theorem mergeLoanList'_nodup {ls₁ ls₂ : List Loan} (hn₁ : ls₁.Nodup) :
    (mergeLoanList' ls₁ ls₂).Nodup := by
  induction ls₂ with
  | nil => exact hn₁
  | cons ℓ tl ih =>
    dsimp only [mergeLoanList', List.foldr_cons]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

private theorem mem_mergeLoanList' {ls₁ ls₂ : List Loan} {ℓ : Loan} :
    ℓ ∈ mergeLoanList' ls₁ ls₂ ↔ ℓ ∈ ls₁ ∨ ℓ ∈ ls₂ := by
  induction ls₂ with
  | nil => simp [mergeLoanList']
  | cons hd tl ih =>
    dsimp only [mergeLoanList', List.foldr_cons]
    split
    · rename_i hmem
      rw [List.mem_cons]
      constructor
      · intro h; rcases ih.mp h with h₁ | h₂; exact Or.inl h₁; exact Or.inr (Or.inr h₂)
      · intro h; apply ih.mpr
        rcases h with h₁ | (rfl | h₂)
        · exact Or.inl h₁
        · exact ih.mp hmem
        · exact Or.inr h₂
    · rw [List.mem_cons]
      dsimp only [mergeLoanList'] at ih
      rw [ih, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h₁ | h₂
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h₁
        · exact Or.inr (Or.inr h₂)
      · intro h
        rcases h with h₁ | (rfl | h₂)
        · exact Or.inr (Or.inl h₁)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h₂)

private theorem shrTokBag_merge' {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f₁ ls₁ ∗ shrTokBag γt L S f₂ ls₂ ⊢
      shrTokBag γt L S (FracMap.add f₁ f₂) (mergeLoanList' ls₁ ls₂) := by
  have hnd : (mergeLoanList' ls₁ ls₂).Nodup := mergeLoanList'_nodup hn₁
  have hm₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList' ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList'.mpr (.inl (hcov₁ ℓ hs))
  have hm₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ mergeLoanList' ls₁ ls₂ :=
    fun ℓ hs => mem_mergeLoanList'.mpr (.inr (hcov₂ ℓ hs))
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add γt L S f₁ f₂ (mergeLoanList' ls₁ ls₂)).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hn₁ hnd hcov₁ hm₁).1 $$ H₁
  · iapply (shrTokBag_relist hn₂ hnd hcov₂ hm₂).1 $$ H₂

private theorem OwnStateNested.weaken_L_ext {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, %h12, %h13, _, %h15⟩, %hed⟩,
    Henv, Habs, Hpool, Hsb⟩
  iexists edges
  isplitl []; · ipureintro; exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, (fun _ _ h => by cases h), h15⟩, hed⟩
  iframe Henv Habs Hpool Hsb

private theorem OwnStateNested.restore_L_ext {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff}
    (hL_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      Ω.containsLoan ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ ⊢
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  dsimp only [OwnStateNested]
  iintro ⟨%edges, ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, %h12, %h13, _, %h15⟩, %hed⟩,
    Henv, Habs, Hpool, Hsb⟩
  iexists edges
  isplitl []; · ipureintro; exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hL_ext, h15⟩, hed⟩
  iframe Henv Habs Hpool Hsb

private theorem activeLoanMutTys_eq_nil_of_hasNoLoansOrBorrows' {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : activeLoanMutTys v = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeLoanMutTys]

private theorem activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows' {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : activeBorrowMutTys v = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeBorrowMutTys]

private theorem ReleaseAbsValsI.containsLoan_imp'
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsLoan ℓ = Bool.true) :
    z.containsBorrowShrRes ℓ = Bool.true ∨ z.containsBorrowMut ℓ = Bool.true := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsLoan ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoan]
  induction hrel with
  | nil _ => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, beq_iff_eq] at hcz
      subst hcz; exact Or.inl (by simp [Val.containsBorrowShrRes])
    · exact ih htl
  | mutBorrow _ _ _ _ _ hpl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsLoan, hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl),
        Bool.or_false, beq_iff_eq] at hcz
      subst hcz; exact Or.inr (by simp [Val.containsBorrowMut])
    · exact ih htl

private theorem ReleaseAbsValsI.containsLoan_of_containsBorrowMut'
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {z : Val} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hz : z ∈ vs) (hcz : z.containsBorrowMut ℓ = Bool.true) :
    Ω'.containsLoan ℓ := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → w.containsBorrowMut ℓ = Bool.false := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowMut]
  induction hrel with
  | nil _ => nomatch hz
  | plain hnl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · rw [hnb _ hnl] at hcz; cases hcz
    · exact ih htl
  | sharedBorrow _ _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp [Val.containsBorrowMut] at hcz
    · exact ih htl
  | @mutBorrow Ω₀ _ ℓ₀ v' _ u₀ σ₀ τ₀ _ _ _ _ hrest _ _ hpl _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · simp only [Val.containsBorrowMut, hnb _ (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hpl),
        Bool.or_false, beq_iff_eq] at hcz
      subst hcz
      have hlook₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ (.sym σ₀ τ₀))) (.unnamed u₀) =
          some (.borrowMut ℓ (.sym σ₀ τ₀)) := by simp [State.set_apply]
      exact Or.inl ⟨.unnamed u₀, .borrowMut ℓ (.sym σ₀ τ₀),
        ReleaseAbsValsI.unnamed_preserved hrest hlook₁, by simp [Val.containsLoan]⟩
    · exact ih htl

private theorem ReleaseAbsValsI.containsLoan_mono'
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs)
    (hcl : Ω.containsLoan ℓ) : Ω'.containsLoan ℓ := by
  rcases hcl with ⟨id, v, hid, hvs⟩ | ⟨B, hB, hBs⟩
  · cases id with
    | var x => exact Or.inl ⟨.var x, v, (ReleaseAbsValsI.var_eq hrel x).symm ▸ hid, hvs⟩
    | unnamed u => exact Or.inl ⟨.unnamed u, v, ReleaseAbsValsI.unnamed_preserved hrel hid, hvs⟩
  · exact Or.inr ⟨B, (ReleaseAbsValsI.abs_eq hrel).symm ▸ hB, hBs⟩

private theorem releaseAbsVals_insert_loop_nested
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {S_ext : ShrCtx}
    {projs : List AbsProj} {Ω₀ Ω₁ : State} {vs₀ : List Val}
    {p₀ : List (Unnamed × SymId × Ty)} {s₀ : List (Unnamed × Loan × Ty)}
    {ρ_out : SemEnv Eff} {retHVs : List DataVal}
    (hrel : ReleaseAbsValsI Ω₀ vs₀ Ω₁ p₀ s₀)
    (hu : Ω₀.UniqueLoanShr)
    (hnn : ∀ z ∈ vs₀, z.hasNoLoans = Bool.true)
    (hshr : ∀ q ∈ s₀, ∃ hv, ρ_out.vars.lookup? (.anon q.1) = some hv ∧
      (∃ u_pl, S q.2.1 = some (u_pl, hv)) ∧ optFracIsPos (f_pool q.2.1))
    (hpair : List.Forall₂ (fun p hv => ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
      ρ_out.vars.lookup? (.anon p.1) = some hv) p₀ retHVs) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool (fun _ => none) S_ext Ω₀ ρ_out -∗
      absMutBorrowOutputs γt L (vs₀.flatMap activeBorrowMutTys) retHVs -∗
      LLBC.Iris.LUpd γt M iprop(∃ S_sym' uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
        ⌜(∀ p ∈ p₀, ∃ hv, ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
            DataValHasTy hv (eraseTyData p.2.2)) ∧
          (∀ s, (¬ Ω₀.FreshSym s ∨ ∃ p ∈ projs, p.symId = s) → S_sym' s = S_sym s)⌝ ∗
        OwnStateNested γt M L S S_sym' uMap' bMap ctx fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool' (fun _ => none) S_ext Ω₁ ρ_out) := by
  induction hrel generalizing S_sym uMap fracsEnv loanFracsEnv f_pool ls_pool retHVs with
  | nil Ω =>
    cases hpair
    iintro Hst _
    iapply LLBC.Iris.LUpd_intro
    iexists S_sym, uMap, fracsEnv, loanFracsEnv, f_pool, ls_pool
    isplitl []
    · ipureintro; exact ⟨(fun _ hp => by cases hp), (fun _ _ => rfl)⟩
    · iexact Hst
  | plain hnl hrest ih =>
    have hbm_nil : activeBorrowMutTys _ = [] := activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows' hnl
    rw [List.flatMap_cons, hbm_nil, List.nil_append]
    exact ih hu (fun z hz => hnn z (.tail _ hz)) hshr hpair
  | @sharedBorrow Ω₀ _ ℓ₀ τ₀ vs u₀ p₀ s₀ hfreshAnon hrest ih =>
    rw [List.flatMap_cons, show activeBorrowMutTys (.borrowShr ℓ₀ τ₀) = [] from rfl, List.nil_append]
    obtain ⟨hv, hρ, hS_hv, hf_pos⟩ := hshr (u₀, ℓ₀, τ₀) (.head _)
    iintro Hst Hout
    icases OwnStateNested.insert_shr_borrow hu hfreshAnon hρ hS_hv hf_pos $$ Hst with
      ⟨%uMap₁, %fracsEnv₁, %loanFracsEnv₁, %f_pool₁, %ls_pool₁, %hf_pres, Hst₁⟩
    have hu₁ : (Ω₀.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).UniqueLoanShr := fun ℓ =>
      (hu ℓ).of_set_zero_general _ (by simp [Val.countLoanShr])
    have hshr₁ : ∀ q ∈ s₀, ∃ hv', ρ_out.vars.lookup? (.anon q.1) = some hv' ∧
        (∃ u_pl, S q.2.1 = some (u_pl, hv')) ∧ optFracIsPos (f_pool₁ q.2.1) := fun q hq =>
      let ⟨hv', hρ', hS', hf'⟩ := hshr q (.tail _ hq)
      ⟨hv', hρ', hS', hf_pres q.2.1 hf'⟩
    ihave Hres := ih hu₁ (fun z hz => hnn z (.tail _ hz)) hshr₁ hpair $$ Hst₁ Hout
    imod Hres with ⟨%S_sym', %uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool',
      ⟨%hp', %hS_keep⟩, Hst'⟩
    iapply LLBC.Iris.LUpd_intro
    iexists S_sym', uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
    isplitl []
    · ipureintro
      refine ⟨hp', fun s hs => hS_keep s ?_⟩
      rcases hs with hnf | hp
      · left; intro hf; apply hnf; intro hc; apply hf
        rcases hc with ⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩
        · by_cases heq : id = .unnamed u₀
          · subst heq; rw [hfreshAnon] at hg; cases hg
          · exact .inl ⟨id, w, by rwa [State.set_ne _ _ heq], hc⟩
        · exact .inr ⟨B, by simpa using hB, hc⟩
      · exact .inr hp
    · iexact Hst'
  | @mutBorrow Ω₀ _ ℓ₀ v' vs u₀ σ₀ τ₀ p₀ s₀ hfreshAnon hfreshSym hrest _ hty hv' _ ih =>
    subst hty
    cases hpair with
    | cons hhd htl =>
      rename_i hv retHVs'
      simp only [List.flatMap_cons, activeBorrowMutTys, List.singleton_append, absMutBorrowOutputs]
      iintro Hst ⟨⟨%v_out_llbc, Hmut, %hpl⟩, Hout⟩
      ihave Hst₁ := OwnStateNested.insert_mut_borrow_sym hu hfreshAnon hhd.2 hhd.1 hpl $$ Hst Hmut
      imod Hst₁ with ⟨%uMap₁, %fracsEnv₁, %loanFracsEnv₁, Hst₁⟩
      irevert Hst₁; dsimp only; iintro Hst₁
      have hu₁ : (Ω₀.set (.unnamed u₀) (.borrowMut ℓ₀ (.sym σ₀ v'.ty))).UniqueLoanShr := fun ℓ =>
        (hu ℓ).of_set_zero_general _ (by simp [Val.countLoanShr])
      ihave Hres := ih hu₁ (fun z hz => hnn z (.tail _ hz)) hshr htl $$ Hst₁ Hout
      imod Hres with ⟨%S_sym', %uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool',
        ⟨%hp', %hS_keep⟩, Hst'⟩
      iapply LLBC.Iris.LUpd_intro
      iexists S_sym', uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
      isplitl []
      · ipureintro
        refine ⟨fun p hp => ?_, fun s hs => hS_keep s ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hmem
          · exact ⟨hv, hhd.1, hpl.valHasType⟩
          · exact hp' p hmem
        · rcases hs with hnf | hp
          · left; intro hf; apply hnf; intro hc; apply hf
            rcases hc with ⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩
            · by_cases heq : id = .unnamed u₀
              · subst heq; rw [hfreshAnon] at hg; cases hg
              · exact .inl ⟨id, w, by rwa [State.set_ne _ _ heq], hc⟩
            · exact .inr ⟨B, by simpa using hB, hc⟩
          · exact .inr hp
      · iexact Hst'

private theorem projShrAtom_of_projMaskMatch {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ τ' : Ty} {R R' : List RegionVar}
    (hmask : projMaskMatch τ R τ' R' = Bool.true) :
    projShrAtom (GF := GF) γt S_sym σ τ R ⊢ projShrAtom γt S_sym σ τ' R' := by
  dsimp only [projShrAtom]
  cases S_sym σ with
  | none => exact .rfl
  | some r => exact (ProjResShr_eq_of_projMaskMatch hmask).1

private theorem projMutAtom_of_projMaskMatch {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ τ' : Ty} {R R' : List RegionVar} {dv : DataVal}
    (hmask : projMaskMatch τ R τ' R' = Bool.true) (hnr : tyNoRawPtrRegions τ = Bool.true) :
    projMutAtom (GF := GF) γt S_sym σ τ R dv ⊢ projMutAtom γt S_sym σ τ' R' dv := by
  dsimp only [projMutAtom]
  cases S_sym σ with
  | none => exact .rfl
  | some r => exact (ProjResMut_eq_of_projMaskMatch hmask hnr).1

private theorem releaseAbsProjs_loop_nested
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan} {S_ext : ShrCtx}
    {outTable : List ((SlotKey × DataTy) × DataVal)}
    {Ω_cur Ω_fin : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrelP : ReleaseAbsProjsI Ω_cur ps Ω_fin links) :
    ∀ {ρ_cur ρ_fin : SemEnv Eff} {prefSlots : List (SlotKey × DataTy)}
      {prefHVs remMutHVs : List DataVal},
      Ω_cur.AllUniqueAbs →
      (∀ B ∈ Ω_cur.abs, B.inSlotData.Nodup) →
      (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      outTable = (prefSlots ++ ps.filterMap AbsProj.projBorrowsSlotData?).zip (prefHVs ++ remMutHVs) →
      (prefSlots ++ ps.filterMap AbsProj.projBorrowsSlotData?).Nodup →
      prefSlots.length = prefHVs.length →
      remMutHVs.length = (ps.filterMap AbsProj.projBorrowsSlotData?).length →
      applyProjLinksITree outTable links ρ_cur = some ρ_fin →
      (∀ ℓ₁ k, ctx.loanChildSlot? ℓ₁ = some k → ∃ pid cid i, k = .childOut pid cid i) →
      OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω_cur ρ_cur -∗
      absProjShrOutputs γt S_sym ps -∗
      absProjMutOutputs γt S_sym ps remMutHVs -∗
      OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool (fun _ => none) S_ext Ω_fin ρ_fin := by
  induction hrelP with
  | nil _ =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs _ _ _ _ _ _ _ happly _
    simp only [applyProjLinksITree, Option.some.injEq] at happly
    subst happly
    iintro Hst _ _
    iexact Hst
  | @projBorrows Ω₀ _ σ τ τ' R R' ps_tail ancId A_anc pre suf dty links₀ hanc _ hprojs huniqSlot _ hmask hnr hdtyChild hdtyAnc hrest ih =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs hall hin_nd hnoLoans
      hout_eq hnd_slots hlen_pre hlen_rem happly hloanChild
    cases remMutHVs with
    | nil => simp [AbsProj.projBorrowsSlotData?, hdtyChild] at hlen_rem
    | cons dv_child remMutHVs_tail =>
      have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
      have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == ancId) hanc)
      cases hback_anc : ρ_cur.getBack ancId with
      | none => simp [applyProjLinksITree, hback_anc] at happly
      | some backAnc =>
        dsimp only [applyProjLinksITree] at happly
        rw [hback_anc] at happly
        have hout_slots_eq : (AbsProj.projBorrows σ τ R :: ps_tail).filterMap AbsProj.projBorrowsSlotData? =
            (.symProj σ R, dty) :: ps_tail.filterMap AbsProj.projBorrowsSlotData? := by
          simp [AbsProj.projBorrowsSlotData?, hdtyChild]
        have hdv_lookup : lookupSlotDataVal outTable (.symProj σ R, dty) = dv_child := by
          rw [hout_eq, hout_slots_eq]
          exact lookupSlotDataVal_zip_mid' prefSlots (ps_tail.filterMap AbsProj.projBorrowsSlotData?)
            (.symProj σ R) dty prefHVs remMutHVs_tail dv_child
            (hout_slots_eq ▸ hnd_slots) hlen_pre
        let link : ProjReleaseLink :=
          { ancId := ancId, childSlot := .symProj σ R, ancSlot := .symProj σ R', dty := dty,
            inSlotsBefore := A_anc.inSlotData, inSlotsAfter := { A_anc with projs := pre ++ suf }.inSlotData }
        let ρ_next := ρ_cur.setBack ancId (wrapBackSlot link dv_child backAnc)
        have happly' : applyProjLinksITree outTable links₀ ρ_next = some ρ_fin := by
          simpa [link, ρ_next, hdv_lookup] using happly
        have hnd_anc' : ({ A_anc with projs := pre ++ suf }).inSlotData.Nodup :=
          inSlotData_nodup_remove' A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc)
        have hall₁ : (Ω₀.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs := by
          unfold State.AllUniqueAbs; rw [updateAbsProjs_abs_map_absId']; exact hall
        have hin_nd₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, B.inSlotData.Nodup := by
          intro B hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBeq : B₀.absId = ancId
          · have hBA : B₀ = A_anc := abs_eq_of_nodup_absId hall hB₀ hmem_anc (hBeq.trans hAid.symm)
            subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]; exact hnd_anc'
          · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hin_nd B₀ hB₀
        dsimp only [absProjShrOutputs, absProjMutOutputs]; rw [hdtyChild]
        iintro Hst ⟨Hrs, Hpsh⟩ ⟨Hrm, Hpmut⟩
        icases OwnStateNested.extract_pure $$ Hst with ⟨⟨_, _, _, %hproj_dom, _⟩, Hst⟩
        have hp_some : ∀ p ∈ pre ++ suf, p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
          intro p hp hnp
          apply hproj_dom A_anc hmem_anc p _ hnp
          rw [hprojs]
          rcases List.mem_append.mp hp with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        have hp_clo : ∀ ℓ', ({ A_anc with projs := pre ++ suf } : RegionAbs).containsLoan ℓ' = A_anc.containsLoan ℓ' := by
          intro ℓ'
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
            hprojs, List.any_append, List.any_cons, AbsProj.containsLoan, Bool.false_or, Bool.or_assoc, List.any_nil]
        icases (OwnStateNested.updateAbsProjs_setBack (ρ := ρ_cur) (ρ' := ρ_next) hmem_anc
          (fun B _ hBne => by
            simp only [ρ_next, SemEnv.getBack_setBack]
            rw [ite_eq_right_iff]; intro he; exact absurd (hAid ▸ he) hBne) rfl) $$ Hst with
          ⟨%extraOuts, %extraIn, %extraShrOuts, %extraShrIn, HA, Hclose⟩
        ihave HA' : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ_next ctx (fracsAbsReq A_anc.absId) (fracsAbsOut A_anc.absId)
            { A_anc with projs := pre ++ suf } extraOuts extraIn extraShrOuts extraShrIn $$ [Hrs Hrm HA]
        · iapply (OwnAbsEntryNested.releaseProj' (link := link) hprojs hdtyAnc rfl rfl rfl rfl huniqSlot hnd_anc'
            hloanChild
            (projShrAtom_of_projMaskMatch hmask) (projMutAtom_of_projMaskMatch hmask hnr)
            (hAid ▸ hback_anc) (by simp [ρ_next, hAid, SemEnv.getBack_setBack])) $$ Hrs Hrm HA
        ihave Hst₁ := Hclose $$ %(pre ++ suf) %⟨hp_some, fun _ => rfl, fun _ => rfl, hp_clo⟩ HA'
        irevert Hst₁; rw [hAid]; iintro Hst₁
        have hout_eq₁ : outTable =
            ((prefSlots ++ [(SlotKey.symProj σ R, dty)]) ++ ps_tail.filterMap AbsProj.projBorrowsSlotData?).zip
              ((prefHVs ++ [dv_child]) ++ remMutHVs_tail) := by
          rw [hout_eq, hout_slots_eq]; simp [List.append_assoc]
        have hnd_slots₁ : ((prefSlots ++ [(SlotKey.symProj σ R, dty)]) ++ ps_tail.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
          simpa [List.append_assoc, hout_slots_eq] using hnd_slots
        have hlen_pre₁ : (prefSlots ++ [(SlotKey.symProj σ R, dty)]).length = (prefHVs ++ [dv_child]).length := by
          simp [hlen_pre]
        have hlen_rem₁ : remMutHVs_tail.length = (ps_tail.filterMap AbsProj.projBorrowsSlotData?).length := by
          rw [hout_slots_eq, List.length_cons, List.length_cons] at hlen_rem; omega
        iapply (ih hall₁ hin_nd₁
          (fun p hp => hnoLoans p (.tail _ hp))
          hout_eq₁ hnd_slots₁ hlen_pre₁ hlen_rem₁ happly'
          hloanChild) $$ Hst₁ Hpsh Hpmut
  | @projBorrowsEmpty Ω₀ _ σ τ τ' R R' ps_tail ancId A_anc pre suf links₀ hanc _ hprojs _ _ hmask hdtyChild hdtyAnc hdtyAnc' _ ih =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs hall hin_nd hnoLoans
      hout_eq hnd_slots hlen_pre hlen_rem happly hloanChild
    have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
    have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == ancId) hanc)
    have hnd_anc' : ({ A_anc with projs := pre ++ suf }).inSlotData.Nodup :=
      inSlotData_nodup_remove' A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc)
    have hall₁ : (Ω₀.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [updateAbsProjs_abs_map_absId']; exact hall
    have hin_nd₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, B.inSlotData.Nodup := by
      intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup_absId hall hB₀ hmem_anc (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]; exact hnd_anc'
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hin_nd B₀ hB₀
    dsimp only [absProjShrOutputs, absProjMutOutputs]; rw [hdtyAnc]
    iintro Hst ⟨Hrs, Hpsh⟩ Hpmut
    icases OwnStateNested.extract_pure $$ Hst with ⟨⟨_, _, _, %hproj_dom, _⟩, Hst⟩
    have hp_some : ∀ p ∈ pre ++ suf, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro p hp hnp
      apply hproj_dom A_anc hmem_anc p _ hnp
      rw [hprojs]
      rcases List.mem_append.mp hp with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    have hp_clo : ∀ ℓ', ({ A_anc with projs := pre ++ suf } : RegionAbs).containsLoan ℓ' = A_anc.containsLoan ℓ' := by
      intro ℓ'
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsProjsLoan,
        hprojs, List.any_append, List.any_cons, AbsProj.containsLoan, Bool.false_or, Bool.or_assoc, List.any_nil]
    icases (OwnStateNested.updateAbsProjs_setBack hmem_anc (fun _ _ _ => rfl) rfl) $$ Hst with
      ⟨%extraOuts, %extraIn, %extraShrOuts, %extraShrIn, HA, Hclose⟩
    ihave HA' : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ_cur ctx (fracsAbsReq A_anc.absId) (fracsAbsOut A_anc.absId)
        { A_anc with projs := pre ++ suf } extraOuts extraIn extraShrOuts extraShrIn $$ [Hrs HA]
    · iapply (OwnAbsEntryNested.releaseProjEmpty hprojs hdtyAnc' (projShrAtom_of_projMaskMatch hmask)) $$ Hrs HA
    ihave Hst₁ := Hclose $$ %(pre ++ suf) %⟨hp_some, fun _ => rfl, fun _ => rfl, hp_clo⟩ HA'
    irevert Hst₁; rw [hAid]; iintro Hst₁
    have hfilt_eq : (AbsProj.projBorrows σ τ R :: ps_tail).filterMap AbsProj.projBorrowsSlotData? =
        ps_tail.filterMap AbsProj.projBorrowsSlotData? := by
      simp [AbsProj.projBorrowsSlotData?, hdtyAnc]
    rw [hfilt_eq] at hout_eq hnd_slots hlen_rem
    iapply (ih hall₁ hin_nd₁
      (fun p hp => hnoLoans p (.tail _ hp))
      hout_eq hnd_slots hlen_pre hlen_rem happly
      hloanChild) $$ Hst₁ Hpsh Hpmut

private theorem zip_take_eq_of_length_le {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.length ≤ ys.length → xs.zip (ys.take xs.length) = xs.zip ys
  | [], _, _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons]
    exact congrArg (_ :: ·) (zip_take_eq_of_length_le xs ys (Nat.le_of_succ_le_succ h))

private theorem bindEndAbsPairs_take_eq {Eff : LeanDev.ITree.Effect} :
    ∀ (pairs : List (Unnamed × SymId × Ty)) (outVals : List DataVal) (j N : Nat) (ρ : SemEnv Eff),
      j + pairs.length ≤ N → N ≤ outVals.length →
      bindEndAbsPairs (outVals.take N) pairs j ρ = bindEndAbsPairs outVals pairs j ρ
  | [], _, _, _, _, _, _ => rfl
  | (u, σ, τ) :: rest, outVals, j, N, ρ, hj, hN => by
    have hjN : j < N := by simp only [List.length_cons] at hj; omega
    have hj_out : j < outVals.length := Nat.lt_of_lt_of_le hjN hN
    have htake : (outVals.take N)[j]? = outVals[j]? := by
      simp [hjN, List.getElem?_eq_getElem hj_out]
    dsimp only [bindEndAbsPairs]; rw [htake]
    exact bindEndAbsPairs_take_eq rest outVals (j + 1) N _ (by simp only [List.length_cons] at hj; omega) hN

private theorem bindEndAbsPairs_lookup_congr {Eff : LeanDev.ITree.Effect} :
    ∀ (outVals : List DataVal) (pairs : List (Unnamed × SymId × Ty)) (j : Nat)
      (ρa ρb : SemEnv Eff) (k : VarKey),
      ρa.vars.lookup? k = ρb.vars.lookup? k →
      (bindEndAbsPairs outVals pairs j ρa).vars.lookup? k =
        (bindEndAbsPairs outVals pairs j ρb).vars.lookup? k
  | _, [], _, _, _, _, hk => hk
  | outVals, (u, σ, _) :: rest, j, ρa, ρb, k, hk => by
    dsimp only [bindEndAbsPairs]
    refine bindEndAbsPairs_lookup_congr outVals rest (j + 1) _ _ k ?_
    dsimp only [SemEnv.setVar]
    rw [DataEnv.lookup?_set, DataEnv.lookup?_set, DataEnv.lookup?_set, DataEnv.lookup?_set]
    split
    · rfl
    · split <;> first | rfl | exact hk

private theorem val_hasNoLoans_containsLoanShr' (ℓ : Loan) :
    ∀ z : Val, z.hasNoLoans = Bool.true → z.containsLoanShr ℓ = Bool.false
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl
  | .loanMut _ _, h => by simp [Val.hasNoLoans] at h
  | .loanShr _ _, h => by simp [Val.hasNoLoans] at h
  | .left z _, h | .right z _, h | .borrowMut _ z, h => val_hasNoLoans_containsLoanShr' ℓ z h
  | .pair z₀ z₁, h => by
    simp only [Val.hasNoLoans, Bool.and_eq_true] at h
    simp only [Val.containsLoanShr, val_hasNoLoans_containsLoanShr' ℓ z₀ h.1,
      val_hasNoLoans_containsLoanShr' ℓ z₁ h.2, Bool.or_self]

private theorem val_containsLoanShr_of_findSharedLoan' (ℓ : Loan) :
    ∀ (z : Val) {w : Val}, z.findSharedLoan? ℓ = some w → z.containsLoanShr ℓ = Bool.true
  | .lit _, _, h | .rawPtr _ _ _, _, h | .bot _, _, h | .loanMut _ _, _, h
  | .borrowShr _ _, _, h | .borrowRes _ _, _, h | .sym _ _, _, h
  | .symB _ _, _, h | .ignored _, _, h => by simp [Val.findSharedLoan?] at h
  | .left z _, _, h | .right z _, _, h | .borrowMut _ z, _, h =>
    val_containsLoanShr_of_findSharedLoan' ℓ z h
  | .pair z₀ z₁, w, h => by
    dsimp only [Val.findSharedLoan?] at h
    cases h₀ : z₀.findSharedLoan? ℓ with
    | some w₀ =>
      simp only [Val.containsLoanShr, val_containsLoanShr_of_findSharedLoan' ℓ z₀ h₀, Bool.true_or]
    | none =>
      simp only [h₀, HOrElse.hOrElse] at h
      simp only [Val.containsLoanShr, val_containsLoanShr_of_findSharedLoan' ℓ z₁ h, Bool.or_true]
  | .loanShr ℓ' w', w, h => by
    dsimp only [Val.findSharedLoan?] at h
    by_cases he : ℓ' = ℓ
    · simp [Val.containsLoanShr, he]
    · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h
      simp [Val.containsLoanShr, val_containsLoanShr_of_findSharedLoan' ℓ w' h]

private theorem val_hasNoLoans_activeLoansMutData' :
    ∀ v : Val, v.hasNoLoans = Bool.true → v.activeLoansMutData = []
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl
  | .loanMut _ _, h => by simp [Val.hasNoLoans] at h
  | .loanShr _ _, h => by simp [Val.hasNoLoans] at h
  | .left v _, h | .right v _, h | .borrowMut _ v, h => val_hasNoLoans_activeLoansMutData' v h
  | .pair v₀ v₁, h => by
    simp only [Val.hasNoLoans, Bool.and_eq_true] at h
    simp only [Val.activeLoansMutData, val_hasNoLoans_activeLoansMutData' v₀ h.1,
      val_hasNoLoans_activeLoansMutData' v₁ h.2, List.append_nil]

private theorem BindShrReleasesITree.exists_unit' {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_rem : State} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R}
    (h : BindShrReleasesITree Ω_rem shrPairs k k_shr) :
    ∃ k_u : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) Unit,
      BindShrReleasesITree Ω_rem shrPairs (fun _ => LeanDev.ITree.ITree.ret ()) k_u := by
  induction h with
  | nil _ => exact ⟨_, .nil _⟩
  | cons he _ ih => exact ⟨_, .cons he ih.choose_spec⟩

private theorem ReleaseAbsValsI.nonNestedOut' {Ω Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) :
    ∀ p ∈ vs.flatMap activeBorrowMutTys,
      isNestedMutSlot p.2 = Bool.false := by
  have hnb : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → activeBorrowMutTys w = [] := by
    intro w hw; induction w <;> simp_all [Val.hasNoLoansOrBorrows, activeBorrowMutTys]
  induction hrel with
  | nil _ => intro _ hp; cases hp
  | plain hnl _ ih =>
    intro p hp
    rw [List.flatMap_cons, hnb _ hnl, List.nil_append] at hp
    exact ih p hp
  | sharedBorrow _ _ ih =>
    intro p hp
    rw [List.flatMap_cons, show activeBorrowMutTys _ = [] from rfl, List.nil_append] at hp
    exact ih p hp
  | @mutBorrow _ _ ℓ₀ v' _ _ _ τ₀ _ _ _ _ _ _ hty _ hnonNested ih =>
    intro p hp
    rw [List.flatMap_cons, show activeBorrowMutTys (.borrowMut ℓ₀ v') = [(ℓ₀, v'.ty)] from rfl,
      List.singleton_append] at hp
    rcases List.mem_cons.mp hp with rfl | htl
    · dsimp only [isNestedMutSlot]; rw [hty]; exact hnonNested
    · exact ih p htl

theorem reorg_endAbstraction_nested_base_sound
    {γt : LLBC.ThreadId} {M : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_sym_ext : SymCtx} {ctx : NestedResCtx GF} {m : SymMode}
    {Ω Ω_mid Ω' : State} {ρ : SemEnv Eff} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {links : List ProjReleaseLink}
    {R : Type} {Φ_fail : LeanDev.ITree.Iris.FailPost GF}
    {k k_shr : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω ρ) (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A) (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hwaits : A.waitsOn = []) (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hrel : ReleaseAbsValsI (Ω.removeAbs A.absId) A.vals Ω_mid pairs shrPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs Ω' links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hnotStatic : A.isStatic = Bool.false)
    (hctx : UniversalNestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (applyReorgEndAbsITree A links pairs k_shr ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF Ω' ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω' ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k ρ') Φ) := by
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hnd_abs : (Ω.abs.map RegionAbs.absId).Nodup := hwf.wf.allUniqueAbs
  have hA_no : ∀ v ∈ A.vals, v.hasNoLoans = Bool.true := by
    intro v hv; have h := hnoLoans
    simp only [RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true] at h
    exact h.1 v hv
  have hA_projs : ∀ p ∈ A.projs, p.isProjLoans = Bool.false ∧ p.isPending = Bool.false := by
    intro p hp; have h := hnoLoans
    simp only [RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true] at h
    have hp' := h.2 p hp
    cases p <;> simp [AbsProj.isActiveProj, AbsProj.isProjLoans, AbsProj.isPending,
      AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp' ⊢
  have hA_no_shr : ∀ ℓ, A.containsLoanShr ℓ = Bool.false := fun ℓ => by
    dsimp only [RegionAbs.containsLoanShr]
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨z, hz, hc⟩ := List.any_eq_true.mp h
    rw [val_hasNoLoans_containsLoanShr' ℓ z (hA_no z hz)] at hc; cases hc
  have ⟨_, hlm_nil, hbm_len, _⟩ := ReleaseAbsValsI.abs_props' hrel
  have ⟨hnd_u_all, hnd_sym_pairs, hpair_props, hshr_props⟩ := ReleaseAbsValsI.props hrel
  have ⟨hnd_pairs_u, hnd_shr_u, hdisj_u⟩ := List.nodup_append.mp hnd_u_all
  have hpl_nil : A.projLoansData = [] := by
    dsimp only [RegionAbs.projLoansData]
    exact filterMap_projLoansSlotData?_nil_of_noProjLoans' fun p hp => (hA_projs p hp).1
  have hppl_nil : A.pendingProjLoansData = [] := by
    dsimp only [RegionAbs.pendingProjLoansData]; rw [List.filterMap_eq_nil_iff]
    intro p hp; cases p with
    | pendingProjLoans _ _ _ => exact absurd (hA_projs _ hp).2 (by simp [AbsProj.isPending, AbsProj.isPendingProjLoans])
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => rfl
  have hppb_nil : A.pendingProjBorrowsData = [] := by
    dsimp only [RegionAbs.pendingProjBorrowsData]; rw [List.filterMap_eq_nil_iff]
    intro p hp; cases p with
    | pendingProjBorrows _ _ _ => exact absurd (hA_projs _ hp).2 (by simp [AbsProj.isPending, AbsProj.isPendingProjBorrows])
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => rfl
  have hvals_lmd_nil : A.vals.flatMap Val.activeLoansMutData = [] := by
    rw [List.flatMap_eq_nil_iff]; intro v hv; exact val_hasNoLoans_activeLoansMutData' v (hA_no v hv)
  have hall_in_nil : A.allInSlotData ctx.edgeChildTys = [] := by
    rw [RegionAbs.allInSlotData_of_no_pending_no_waits ctx.edgeChildTys hppl_nil hwaits]
    simp [RegionAbs.inSlotData, RegionAbs.loansMutData, hvals_lmd_nil, hpl_nil]
  have hall_out_eq : A.allOutSlotData = A.outSlotData := RegionAbs.allOutSlotData_of_no_pending hppb_nil
  iintro Hframe Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hframe with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hExt, ⟨⟨%habs_nd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res,
        %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  ihave Hst_w : OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ $$ [Henv Habs Hpool Hsb]
  · dsimp only [OwnStateNested]
    iexists edges
    isplitl []
    · ipureintro
      exact ⟨⟨habs_nd, hsb_nd, hsb_dom, hproj_dom, hls, hcov, hpool_res,
        hshr_e, hshr_a, hqt, hS, hval, hagree, (fun _ _ h => by cases h), hS_ext, hdag⟩, hedges⟩
    · iframe Henv Habs Hpool Hsb
  icases OwnStateNested.extract_backs $$ Hst_w with ⟨%hbacks, Hst_w⟩
  icases (OwnStateNested.removeAbs_sym hmemA hwaits hnoWaiter) $$ Hst_w with ⟨HA, _Hsb_A, Hpool, Hclose_rem⟩
  irevert HA; dsimp only [OwnAbsEntryNested, InterpAbsNested]; rw [hnotStatic]; simp only [Bool.false_eq_true, ↓reduceIte]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hback_look, %hq_req_sub, _, _⟩, Hraw, Hpsh_held, Hpmut_held, Hres_held, %hf_out_sub, Hinter_both⟩
  icases BI.and_elim_r $$ Hinter_both with Hinter
  have hq_req_none : ∀ ℓ, fracsReq A.absId ℓ = none := fun ℓ => by
    cases h : fracsReq A.absId ℓ
    · rfl
    · have hc := hq_req_sub ℓ (by simp [h]); rw [hA_no_shr ℓ] at hc; cases hc
  have hpairs_bm : pairs.length = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A]; exact hbm_len.symm
  let Ψ_end : List DataVal → IProp GF := fun allOuts =>
    let outVals := allOuts.take A.allOutSlotData.length
    let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
    match applyProjLinksITree (A.outSlotData.zip outVals) links ρ₁ with
    | some ρ₂ => LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_shr ρ₂) Φ
    | none => iprop(|={M}=> False)
  ihave Hwp_app' : LeanDev.ITree.Iris.wpMWithFail M Φ_fail (v_back []) Ψ_end $$ [Hwp]
  · irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.LLBCSharp.IrisWP.wpWithFail_applyReorgEndAbsITree _ M Φ_fail A links pairs k_shr ρ hback_look]
    iintro Hwp
    iapply (LeanDev.ITree.Iris.wpWithFail_mono fun allOuts => by
      by_cases hlen_le : A.allOutSlotData.length ≤ allOuts.length
      · have hzip : A.outSlotData.zip (allOuts.take A.allOutSlotData.length) = A.outSlotData.zip allOuts := by
          rw [← hall_out_eq]; exact zip_take_eq_of_length_le _ _ hlen_le
        have hpairs_le : pairs.length ≤ A.allOutSlotData.length := by
          rw [hall_out_eq, RegionAbs.outSlotData, List.length_append, List.length_map,
            RegionAbs.borrowsMutData_length]
          change pairs.length ≤ A.numBorrowsMut + A.projBorrowsData.length
          rw [← hpairs_bm]; exact Nat.le_add_right _ _
        have hbind : bindEndAbsPairs (allOuts.take A.allOutSlotData.length) pairs 0 ρ =
            bindEndAbsPairs allOuts pairs 0 ρ :=
          bindEndAbsPairs_take_eq pairs allOuts 0 A.allOutSlotData.length ρ (by simpa using hpairs_le) hlen_le
        dsimp only [Ψ_end]
        rw [hzip, hbind]
        cases applyProjLinksITree (A.outSlotData.zip allOuts) links (bindEndAbsPairs allOuts pairs 0 ρ)
        · iintro H; iexact H
        · iintro H; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; iexact H
      · have hlt : allOuts.length ≤ A.allOutSlotData.length := Nat.le_of_not_le hlen_le
        have htake_eq : allOuts.take A.allOutSlotData.length = allOuts := List.take_of_length_le hlt
        dsimp only [Ψ_end]; rw [htake_eq]
        cases applyProjLinksITree (A.outSlotData.zip allOuts) links (bindEndAbsPairs allOuts pairs 0 ρ)
        · iintro H; iexact H
        · iintro H; dsimp only [LeanDev.ITree.Iris.wpMWithFail]; iexact H) $$ Hwp
  ihave Hsq : shrTokBag (GF := GF) γt L S (fracsReq A.absId) [] $$ []
  · dsimp only [shrTokBag]; ipureintro; trivial
  ihave Hmut_in : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (([] : List DataVal).take A.numLoansMut) [] $$ []
  · dsimp only [regionAbsLoanMutTys]; rw [hlm_nil, List.take_nil, absMutLoanInputsNested]
    ipureintro; trivial
  ihave Hpmut_in : absProjMutInputs (GF := GF) γt S_sym A.projs ((([] : List DataVal).drop A.numLoansMut).take A.projLoansData.length) $$ []
  · simp only [hpl_nil, List.length_nil, List.take_zero]
    exact absProjMutInputs_emp_of_nil_slots' hpl_nil
  ihave Hpend_in : absPendingProjInputs (GF := GF) γt ctx A.projs ((([] : List DataVal).drop A.numInSlots).take A.pendingProjLoansData.length) $$ []
  · simp only [hppl_nil, List.length_nil, List.take_zero]
    exact absPendingProjInputs_emp_of_noPending (fun p hp => (Bool.or_eq_false_iff.mp (hA_projs p hp).2).1)
  ihave Hch_in : absChildOutInputs (GF := GF) ctx A.absId A.waitsOn (([] : List DataVal).drop (A.numInSlots + A.pendingProjLoansData.length)) $$ []
  · rw [hwaits, List.drop_nil]; dsimp only [absChildOutInputs]; ipureintro; trivial
  ihave Hch_s_in : absChildOutShrInputs (GF := GF) ctx A.absId A.waitsOn $$ []
  · rw [hwaits]; dsimp only [absChildOutShrInputs]; ipureintro; trivial
  ihave HexIn_in : extraInsEval (GF := GF) ctx A.absId [] (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip []) $$ []
  · dsimp only [extraInsEval, List.foldr_nil]; ipureintro; trivial
  ihave HexShr_in : extraShrEval (GF := GF) [] $$ []
  · dsimp only [extraShrEval, List.foldr_nil]; ipureintro; trivial
  ihave Hpsh_in : absProjShrInputs (GF := GF) γt S_sym A.projs $$ []
  · exact absProjShrInputs_emp_of_noProjLoans' fun p hp => (hA_projs p hp).1
  ihave Hres_vs := Hinter $$ %([] : List DataVal) %([] : List (LLBC.Val × ShrList)) %Φ_fail %Ψ_end %([] : List Loan)
    %⟨by rw [hall_in_nil]; rfl, .nil, fun ℓ h => by rw [hq_req_none ℓ] at h; cases h⟩
    Hwp_app' Hmut_in Hpmut_in Hpend_in Hch_in Hch_s_in Hpmut_held Hres_held HexIn_in HexShr_in Hsq Hraw Hpsh_held Hpsh_in
  ihave Hres_vs' : LLBC.Iris.LUpd γt M _ $$ [Hres_vs]
  · iapply LLBC.Iris.fupd_LUpd $$ Hres_vs
  imod Hres_vs' with ⟨%allOuts, %ls_out, ⟨%hlen_out, %hls_out, %hcov_out⟩,
    HΨ, Hmut_out, Hpmut_out, _Hpend_out, _Hnested_out, _Hrem_abs, _Hch_so, Hbag_out, Hpsh_out, _HexOut, _HexShr_out⟩
  let outVals := allOuts.take A.allOutSlotData.length
  have hlen_outVals : outVals.length = A.outSlotData.length := by
    dsimp only [outVals]; rw [hall_out_eq, List.length_take_of_le (by rw [← hall_out_eq]; omega)]
  have hlen_out_eq : outVals.length = A.numOutSlots := by
    rw [hlen_outVals, RegionAbs.outSlotData_length]; exact (RegionAbs.numOutSlots_eq A).symm
  have hlen_take_bm : (outVals.take A.numBorrowsMut).length = A.numBorrowsMut := by
    rw [List.length_take_of_le]; rw [hlen_out_eq, RegionAbs.numOutSlots_eq A]
    exact Nat.le_add_right _ _
  have hlen_drop_bm : (outVals.drop A.numBorrowsMut).length =
      (A.projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    rw [List.length_drop, hlen_out_eq, RegionAbs.numOutSlots_eq A]
    omega
  let f_pool' := FracMap.add f_pool (fracsOut A.absId)
  let ls_pool' := mergeLoanList' ls_pool ls_out
  ihave Hbag' : shrTokBag (GF := GF) γt L S f_pool' ls_pool' $$ [Hpool Hbag_out]
  · iapply (shrTokBag_merge' hls hls_out hcov hcov_out); iframe Hpool Hbag_out
  have hrem_hls : ls_pool'.Nodup := mergeLoanList'_nodup hls
  have hrem_hcov : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool' := fun ℓ hs => by
    dsimp only [f_pool', FracMap.add_apply] at hs
    cases h₁ : f_pool ℓ <;> cases h₂ : fracsOut A.absId ℓ <;> simp [h₁, h₂, optQpAdd] at hs
    · exact mem_mergeLoanList'.mpr (.inr (hcov_out ℓ (by simp [h₂])))
    · exact mem_mergeLoanList'.mpr (.inl (hcov ℓ (by simp [h₁])))
    · exact mem_mergeLoanList'.mpr (.inl (hcov ℓ (by simp [h₁])))
  have hfold_eq : FracMap.add f_pool' (FracMap.add (foldEnvFrac (Ω.removeAbs A.absId).env fracsEnv)
      (foldAbsFrac (Ω.removeAbs A.absId).abs fracsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsOut)) := by
    dsimp only [f_pool', State.removeAbs]
    rw [foldAbsFrac_removeAbs fracsOut hmemA hnd_abs]
    rw [FracMap.add_assoc f_pool (fracsOut A.absId)]
    congr 1
    rw [← FracMap.add_assoc (fracsOut A.absId) (foldEnvFrac Ω.env fracsEnv),
      FracMap.add_comm (fracsOut A.absId) (foldEnvFrac Ω.env fracsEnv), FracMap.add_assoc]
  have hrem_pool_pos : ∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ) := fun ℓ hpos => by
    obtain ⟨q₁, hq₁⟩ := optFracIsPos_iff.mp hpos
    dsimp only [f_pool', FracMap.add_apply]; rw [hq₁]
    cases h₂ : fracsOut A.absId ℓ with
    | none => simp [optQpAdd]; exact q₁.property
    | some q₂ =>
      simp [optQpAdd]
      exact (q₁.addNFrac q₂.val).property
  have hu_rem : (Ω.removeAbs A.absId).UniqueLoanShr := fun ℓ => (hwf.uniqueLoanShr ℓ).of_removeAbs A.absId
  have hfind_rem : ∀ ℓ, (Ω.removeAbs A.absId).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ => by
    apply Option.ext; intro w
    rw [State.findSharedLoanVal?_eq_some_iff (hu_rem ℓ), State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    constructor
    · rintro (h | ⟨B, hB, z, hz, hfz⟩); exact .inl h; exact .inr ⟨B, (List.mem_filter.mp hB).1, z, hz, hfz⟩
    · rintro (h | ⟨B, hB, z, hz, hfz⟩)
      · exact .inl h
      · by_cases hBA : B.absId = A.absId
        · have hEq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA; subst B
          have hcs := val_containsLoanShr_of_findSharedLoan' ℓ z hfz
          rw [val_hasNoLoans_containsLoanShr' ℓ z (hA_no z hz)] at hcs; cases hcs
        · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, z, hz, hfz⟩
  have hrem_agree : ShrCtxLocalEvalAgree qTargets (Ω.removeAbs A.absId) ρ.vars S :=
    hagree.congr_state (fun ℓ _ _ => hfind_rem ℓ) (fun ℓ _ => hfind_rem ℓ)
  have hcs_rem : ∀ {ℓ}, (Ω.removeAbs A.absId).containsLoanShr ℓ → Ω.containsLoanShr ℓ := fun {ℓ} hc => by
    rcases hc with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · exact .inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
  ihave Hst_rem := Hclose_rem $$ %f_pool' %ls_pool'
    %⟨hrem_hls, hrem_hcov,
      fun ℓ hc => hrem_pool_pos ℓ (hpool_res ℓ (hcs_rem hc)),
      fun ℓ ⟨id, w, hg, hcw⟩ => by rw [hfold_eq]; exact hshr_e ℓ ⟨id, w, hg, hcw⟩,
      fun ℓ B hB hcB => by rw [hfold_eq]; exact hshr_a ℓ B (List.mem_filter.mp hB).1 hcB,
      fun ℓ q hq => by
        obtain ⟨hcbr, hnoc, hft⟩ := hqt ℓ q hq
        rw [hfold_eq]
        refine ⟨?_, fun hc => hnoc (hcs_rem hc), hft⟩
        rcases hcbr with ⟨id, w, hg, hcw⟩ | ⟨B, hB, hcb⟩
        · exact .inl ⟨id, w, hg, hcw⟩
        · by_cases hBA : B.absId = A.absId
          · have hEq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA
            subst B
            simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hcb
            obtain ⟨z, hz, hcz⟩ := hcb
            obtain ⟨u₀, τ₀, hm_shr⟩ := ReleaseAbsValsI.mem_shrPairs_of_containsBorrowShrRes' hrel hz hcz
            have hf := BindShrReleasesITree.findSharedLoanVal?_of_mem' hshr hm_shr
            cases hfd : (Ω.removeAbs A.absId).findSharedLoanVal? ℓ with
            | none => rw [hfd] at hf; cases hf
            | some v_shr =>
              have hfd₀ := (hfind_rem ℓ).symm.trans hfd
              rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hfd₀ with
                ⟨id_w, w_s, hg_w, hfw⟩ | ⟨B', hB', w_s, hw_mem, hfw⟩
              · exact False.elim (hnoc (.inl ⟨id_w, w_s, hg_w, val_containsLoanShr_of_findSharedLoan' ℓ w_s hfw⟩))
              · exact False.elim (hnoc (.inr ⟨B', hB', by
                  simp [RegionAbs.containsLoanShr, List.any_eq_true]
                  exact ⟨w_s, hw_mem, val_containsLoanShr_of_findSharedLoan' ℓ w_s hfw⟩⟩))
          · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcb⟩,
      fun ℓ hs => by rw [hfold_eq] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => by rw [hfind_rem] at hf; exact hval ℓ v_shr hf,
      hrem_agree, fun _ _ h => by cases h⟩ Hbag'
  have heval_shr : ∀ q ∈ shrPairs, ∃ hv,
      EvalValData (Ω.removeAbs A.absId) ρ.vars (.borrowShr q.2.1 q.2.2) (some hv) := fun q hq => by
    have hf := BindShrReleasesITree.findSharedLoanVal?_of_mem' hshr hq
    cases hfd : (Ω.removeAbs A.absId).findSharedLoanVal? q.2.1 with
    | none => rw [hfd] at hf; cases hf
    | some v_shr =>
      have hfd₀ := (hfind_rem q.2.1).symm.trans hfd
      obtain ⟨u_pl, hv_s, hSℓ, _, _⟩ := hval q.2.1 v_shr hfd₀
      have hq_none : qTargets q.2.1 = none := by
        cases hq_t : qTargets q.2.1 with
        | none => rfl
        | some qv =>
          obtain ⟨_, hnoc, _⟩ := hqt q.2.1 qv hq_t
          rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr q.2.1)).mp hfd₀ with
            ⟨id_w, w_s, hg_w, hfw⟩ | ⟨B', hB', w_s, hw_mem, hfw⟩
          · exact absurd (.inl ⟨id_w, w_s, hg_w, val_containsLoanShr_of_findSharedLoan' q.2.1 w_s hfw⟩) hnoc
          · exact absurd (.inr ⟨B', hB', by
              simp [RegionAbs.containsLoanShr, List.any_eq_true]
              exact ⟨w_s, hw_mem, val_containsLoanShr_of_findSharedLoan' q.2.1 w_s hfw⟩⟩) hnoc
      obtain ⟨w, hfd_w, hev_w⟩ := hrem_agree q.2.1 u_pl hv_s hq_none hSℓ
      exact ⟨hv_s, .borrowShr q.2.2 hfd_w hev_w⟩
  obtain ⟨ρ_mid, hbind_env, hsym_mid, hunk_mid, hback_mid, hmem_mid⟩ :=
    BindShrReleasesEnvI.exists_of_eval' hnd_shr_u heval_shr
  have hpairs_len : pairs.length ≤ outVals.length := by
    rw [hlen_outVals, RegionAbs.outSlotData, List.length_append, List.length_map,
      RegionAbs.borrowsMutData_length]
    change pairs.length ≤ A.numBorrowsMut + A.projBorrowsData.length
    rw [← hpairs_bm]; exact Nat.le_add_right _ _
  let ρ₁ := bindEndAbsPairs outVals pairs 0 ρ
  let ρ_out := bindEndAbsPairs outVals pairs 0 ρ_mid
  have hpair_vars : List.Forall₂ (fun p hv => ρ_out.vars.lookup? (.sym p.2.1) = some hv ∧
      ρ_out.vars.lookup? (.anon p.1) = some hv) pairs (outVals.take A.numBorrowsMut) := by
    have hf2 := bindEndAbsPairs_forall₂' outVals pairs 0 ρ_mid hnd_pairs_u hnd_sym_pairs (by simpa using hpairs_len)
    simpa [hpairs_bm] using hf2
  have hshr_vars : ∀ q ∈ shrPairs, ∃ hv, ρ_out.vars.lookup? (.anon q.1) = some hv ∧
      (∃ u_pl, S q.2.1 = some (u_pl, hv)) ∧ optFracIsPos (f_pool' q.2.1) := fun q hq => by
    obtain ⟨hv, heval_q, hlook⟩ := hmem_mid q hq
    have hnone_q : ∀ p ∈ pairs, VarKey.anon q.1 ≠ .sym p.2.1 ∧ VarKey.anon q.1 ≠ .anon p.1 := by
      intro p hp
      refine ⟨(by cases ·), fun heq => hdisj_u p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) (VarKey.anon.inj heq).symm⟩
    have hlook' : ρ_out.vars.lookup? (.anon q.1) = some hv :=
      (bindEndAbsPairs_lookup_ne' outVals pairs 0 ρ_mid hnone_q).trans hlook
    cases heval_q with
    | borrowShr _ hfd hew_q =>
      have hfd₀ := (hfind_rem q.2.1).symm.trans hfd
      obtain ⟨u_pl, hv_s, hSℓ, _, _⟩ := hval q.2.1 _ hfd₀
      have hhv_eq : hv = hv_s := by
        obtain ⟨hv₀, hev₀⟩ := heval_shr q hq
        cases hev₀ with
        | borrowShr _ hfd' hev_w' =>
          rw [hfd] at hfd'; cases hfd'
          have hd := EvalValData.det hew_q hev_w'
          cases hd
          obtain ⟨u_pl', hv_s', hSℓ', _, _⟩ := hval q.2.1 _ hfd₀
          have hq_none : qTargets q.2.1 = none := by
            cases hq_t : qTargets q.2.1 with
            | none => rfl
            | some qv =>
              obtain ⟨_, hnoc, _⟩ := hqt q.2.1 qv hq_t
              rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr q.2.1)).mp hfd₀ with
                ⟨id_w, w_s, hg_w, hfw⟩ | ⟨B', hB', w_s, hw_mem, hfw⟩
              · exact absurd (.inl ⟨id_w, w_s, hg_w, val_containsLoanShr_of_findSharedLoan' q.2.1 w_s hfw⟩) hnoc
              · exact absurd (.inr ⟨B', hB', by
                  simp [RegionAbs.containsLoanShr, List.any_eq_true]
                  exact ⟨w_s, hw_mem, val_containsLoanShr_of_findSharedLoan' q.2.1 w_s hfw⟩⟩) hnoc
          obtain ⟨w'', hfd_w'', hev_w''⟩ := hrem_agree q.2.1 u_pl' hv_s' hq_none hSℓ'
          rw [hfd] at hfd_w''; cases hfd_w''
          have hd2 := EvalValData.det hev_w' hev_w''
          cases hd2; rw [hSℓ] at hSℓ'; cases hSℓ'; rfl
      subst hhv_eq
      have hpos_ℓ : optFracIsPos (f_pool q.2.1) := by
        apply hpool_res q.2.1
        rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr q.2.1)).mp hfd₀ with
          ⟨id_w, w_s, hg_w, hfw⟩ | ⟨B', hB', w_s, hw_mem, hfw⟩
        · exact .inl ⟨id_w, w_s, hg_w, val_containsLoanShr_of_findSharedLoan' q.2.1 w_s hfw⟩
        · exact .inr ⟨B', hB', by
            simp [RegionAbs.containsLoanShr, List.any_eq_true]
            exact ⟨w_s, hw_mem, val_containsLoanShr_of_findSharedLoan' q.2.1 w_s hfw⟩⟩
      exact ⟨hv, hlook', ⟨u_pl, hSℓ⟩, hrem_pool_pos q.2.1 hpos_ℓ⟩
  have hρ_out_sym : ∀ σ', ¬ (Ω.removeAbs A.absId).FreshSym σ' → ρ_out.getVar (.sym σ') = ρ.getVar (.sym σ') := by
    intro σ' hnf
    have hnone_σ : ∀ p ∈ pairs, VarKey.sym σ' ≠ .sym p.2.1 ∧ VarKey.sym σ' ≠ .anon p.1 := by
      intro p hp
      refine ⟨fun he => hnf (VarKey.sym.inj he ▸ (hpair_props p hp).2.1), (by cases ·)⟩
    dsimp only [SemEnv.getVar]
    exact (bindEndAbsPairs_lookup_ne' outVals pairs 0 ρ_mid hnone_σ).trans (hsym_mid σ')
  have hρ_out_id : ∀ id v, (Ω.removeAbs A.absId) id = some v → v.isBot = Bool.false →
      ρ_out.getVar (identKey id) = ρ.getVar (identKey id) := by
    intro id v hid _
    cases id with
    | var x =>
      dsimp only [SemEnv.getVar, identKey]
      exact (bindEndAbsPairs_lookup_ne' outVals pairs 0 ρ_mid (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)).trans
        (hunk_mid (.prog x) (fun _ _ h => by cases h))
    | unnamed u =>
      dsimp only [SemEnv.getVar, identKey]
      have hnp : ∀ p ∈ pairs, VarKey.anon u ≠ .sym p.2.1 ∧ VarKey.anon u ≠ .anon p.1 := fun p hp =>
        ⟨(fun h => by cases h), fun he => by
          have heq := VarKey.anon.inj he; subst heq
          rw [(hpair_props p hp).1] at hid; cases hid⟩
      have hns : ∀ q ∈ shrPairs, VarKey.anon u ≠ .anon q.1 := fun q hq he => by
        have heq := VarKey.anon.inj he; subst heq
        rw [(hshr_props q hq).1] at hid; cases hid
      exact (bindEndAbsPairs_lookup_ne' outVals pairs 0 ρ_mid hnp).trans (hunk_mid (.anon u) hns)
  have hρ_out_back : ∀ B ∈ (Ω.removeAbs A.absId).abs, ρ_out.getBack B.absId = ρ.getBack B.absId := fun B _ =>
    (bindEndAbsPairs_getBack' outVals pairs 0 ρ_mid B.absId).trans (hback_mid B.absId)
  ihave Hst_rem_out : OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsReq fracsOut
      f_pool' qTargets ls_pool' (fun _ => none) S_ext (Ω.removeAbs A.absId) ρ_out $$ [Hst_rem]
  · iapply (OwnStateNested.congr_env hρ_out_sym hρ_out_id
      (fun B hB => by split <;> simp [hρ_out_back B hB])) $$ Hst_rem
  have hmut_eq : absMutBorrowOutputsNested (GF := GF) γt L ctx (regionAbsBorrowMutTys A)
      (outVals.take A.numBorrowsMut) =
      absMutBorrowOutputs γt L (A.vals.flatMap activeBorrowMutTys)
        (outVals.take A.numBorrowsMut) :=
    absMutBorrowOutputsNested_eq_stage1a' (ReleaseAbsValsI.nonNestedOut' hrel)
  irevert Hmut_out; rw [hmut_eq]; iintro Hmut_out
  ihave Hmid_res := releaseAbsVals_insert_loop_nested (projs := A.projs) hrel hu_rem
    hA_no hshr_vars hpair_vars $$ Hst_rem_out Hmut_out
  imod Hmid_res with ⟨%S_sym_mid, %uMap', %fracsEnv', %loanFracsEnv', %f_pool_mid, %ls_pool_mid,
    ⟨%hsym_pairs_out, %hS_keep⟩, Hst_mid⟩
  have hS_projs : ∀ σ' τ' R', AbsProj.projBorrows σ' τ' R' ∈ A.projs → S_sym_mid σ' = S_sym σ' := by
    intro σ' τ' R' hm_pb
    exact hS_keep σ' (.inr ⟨.projBorrows σ' τ' R', hm_pb, rfl⟩)
  ihave Hpsh_mid : absProjShrOutputs (GF := GF) γt S_sym_mid A.projs $$ [Hpsh_out]
  · iapply (absProjShrOutputs_congr_symCtx hS_projs) $$ Hpsh_out
  ihave Hpmut_mid : absProjMutOutputs (GF := GF) γt S_sym_mid A.projs (outVals.drop A.numBorrowsMut) $$ [Hpmut_out]
  · irevert Hpmut_out
    have htake_num : (allOuts.take A.allOutSlotData.length).take A.numOutSlots = outVals := by
      dsimp only [outVals]; exact List.take_of_length_le (Nat.le_of_eq hlen_out_eq)
    rw [htake_num]
    iintro Hpmut_out
    iapply (absProjMutOutputs_congr_symCtx fun σ' τ' R' hm_pb _ => hS_projs σ' τ' R' hm_pb) $$ Hpmut_out
  have hlink_backs_ρ₁ : ∀ link ∈ links, (ρ₁.getBack link.ancId).isSome = Bool.true := fun link hlink => by
    obtain ⟨⟨B, hB, hBid⟩, _⟩ := ReleaseAbsProjsI.links_props hrelProjs link hlink
    rw [ReleaseAbsValsI.abs_eq hrel] at hB
    rw [bindEndAbsPairs_getBack' outVals pairs 0 ρ link.ancId, ← hBid]
    exact hbacks B (List.mem_filter.mp hB).1
  obtain ⟨ρ₂, hlink_app⟩ := applyProjLinksITree_exists_of_backs (A.outSlotData.zip outVals) links ρ₁ hlink_backs_ρ₁
  irevert HΨ; dsimp only [Ψ_end]; rw [hlink_app]; dsimp only; iintro HΨ
  exact (by
    have hbacks_eq : ∀ a, ρ_out.getBack a = ρ₁.getBack a := fun a =>
      (bindEndAbsPairs_getBack' outVals pairs 0 ρ_mid a).trans
        ((hback_mid a).trans (bindEndAbsPairs_getBack' outVals pairs 0 ρ a).symm)
    have hlink_backs_out : ∀ link ∈ links, (ρ_out.getBack link.ancId).isSome = Bool.true := fun link hlink => by
      rw [hbacks_eq]; exact hlink_backs_ρ₁ link hlink
    obtain ⟨ρ_fin, hlink_fin⟩ :=
      applyProjLinksITree_exists_of_backs (A.outSlotData.zip outVals) links ρ_out hlink_backs_out
    have hbacks_fin := applyProjLinksITree_eq_getBack' hbacks_eq hlink_fin hlink_app
    have hall_mid : Ω_mid.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [ReleaseAbsValsI.abs_eq hrel]
      exact (List.filter_sublist.map RegionAbs.absId).nodup hnd_abs
    have hin_nd_mid : ∀ B ∈ Ω_mid.abs, B.inSlotData.Nodup := fun B hB => by
      rw [ReleaseAbsValsI.abs_eq hrel] at hB
      exact hwf.projWF.inSlotNodup B (List.mem_filter.mp hB).1
    have hout_eq_mid : A.outSlotData.zip outVals =
        ((RegionAbs.borrowsMutData A).map (fun x => (SlotKey.loan x.1, x.2)) ++
          A.projs.filterMap AbsProj.projBorrowsSlotData?).zip
          (outVals.take A.numBorrowsMut ++ outVals.drop A.numBorrowsMut) := by
      rw [List.take_append_drop, RegionAbs.outSlotData]; rfl
    have hnd_slots_mid : ((RegionAbs.borrowsMutData A).map (fun x => (SlotKey.loan x.1, x.2)) ++
        A.projs.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
      have hout := hwf.projWF.outSlotNodup A hmemA; rwa [RegionAbs.outSlotData] at hout
    have hlen_pre_mid : ((RegionAbs.borrowsMutData A).map (fun x => (SlotKey.loan x.1, x.2))).length =
        (outVals.take A.numBorrowsMut).length := by
      rw [List.length_map, RegionAbs.borrowsMutData_length]; exact hlen_take_bm.symm
    ihave Hst_out := releaseAbsProjs_loop_nested hrelProjs hall_mid hin_nd_mid
      (fun p hp => (hA_projs p hp).1) hout_eq_mid hnd_slots_mid hlen_pre_mid hlen_drop_bm
      hlink_fin hctx.loanChildSlot_isChildOut $$ Hst_mid Hpsh_mid Hpmut_mid
    have hvars₂ : ρ₂.vars = ρ₁.vars := vars_applyProjLinksITree' hlink_app
    have hvars_fin : ρ_fin.vars = ρ_out.vars := vars_applyProjLinksITree' hlink_fin
    have hvars_ρ₂ : ∀ σ', ¬ (Ω.removeAbs A.absId).FreshSym σ' →
        ρ₂.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := fun σ' hnf => by
      rw [hvars₂]
      refine bindEndAbsPairs_lookup_ne' outVals pairs 0 ρ fun p hp =>
        ⟨fun he => hnf (VarKey.sym.inj he ▸ (hpair_props p hp).2.1), (by cases ·)⟩
    have heval_shr₂ : ∀ q ∈ shrPairs, ∃ hv,
        EvalValData (Ω.removeAbs A.absId) ρ₂.vars (.borrowShr q.2.1 q.2.2) (some hv) := fun q hq => by
      obtain ⟨hv, hev⟩ := heval_shr q hq
      cases hev with
      | borrowShr _ hfd hev_w =>
        exact ⟨hv, .borrowShr q.2.2 hfd (EvalValData.congr_sym hev_w
          (fun σ hc => not_freshSym_of_findSharedLoanVal? hfd hc) fun σ h => (hvars_ρ₂ σ h).symm)⟩
    obtain ⟨ρ_fin', hbind_fin', hsym_fin', hunk_fin', hback_fin', hmem_fin'⟩ :=
      BindShrReleasesEnvI.exists_of_eval' hnd_shr_u heval_shr₂
    irevert HΨ
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.LLBCSharp.IrisWP.wpWithFail_bindShrReleasesITree _ M Φ_fail hshr hbind_fin'
      (fun u ℓ τ hm => heval_shr₂ (u, ℓ, τ) hm) Φ]
    iintro Hk_fin
    have hfin_sym : ∀ σ', ¬ Ω'.FreshSym σ' → ρ_fin'.getVar (.sym σ') = ρ_fin.getVar (.sym σ') := fun σ' _ => by
      dsimp only [SemEnv.getVar]
      rw [hsym_fin' σ', hvars₂, hvars_fin]
      exact bindEndAbsPairs_lookup_congr outVals pairs 0 ρ ρ_mid (.sym σ') (hsym_mid σ').symm
    have hfin_id : ∀ id v, Ω' id = some v → v.isBot = Bool.false →
        ρ_fin'.getVar (identKey id) = ρ_fin.getVar (identKey id) := by
      intro id v _ _
      cases id with
      | var x =>
        dsimp only [SemEnv.getVar, identKey]
        rw [hunk_fin' (.prog x) (fun _ _ h => by cases h), hvars₂, hvars_fin]
        exact bindEndAbsPairs_lookup_congr outVals pairs 0 ρ ρ_mid (.prog x)
          (hunk_mid (.prog x) (fun _ _ h => by cases h)).symm
      | unnamed u =>
        dsimp only [SemEnv.getVar, identKey]
        by_cases hex : ∃ q ∈ shrPairs, q.1 = u
        · obtain ⟨q, hq, rfl⟩ := hex
          obtain ⟨hv_f, hev_f, hlook_f⟩ := hmem_fin' q hq
          obtain ⟨hv_m, hev_m, hlook_m⟩ := hmem_mid q hq
          have hnone_q : ∀ p ∈ pairs, VarKey.anon q.1 ≠ .sym p.2.1 ∧ VarKey.anon q.1 ≠ .anon p.1 := by
            intro p hp
            refine ⟨(fun h => by cases h), fun he => hdisj_u p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
              q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) (VarKey.anon.inj he).symm⟩
          rw [hlook_f, hvars_fin, bindEndAbsPairs_lookup_ne' outVals pairs 0 ρ_mid hnone_q, hlook_m]
          cases hev_f with
          | borrowShr _ hfd_f hew_f =>
            cases hev_m with
            | borrowShr _ hfd_m hew_m =>
              rw [hfd_f] at hfd_m; cases hfd_m
              have hew_m' := EvalValData.congr_sym hew_m
                (fun σ hc => not_freshSym_of_findSharedLoanVal? hfd_f hc) fun σ h => (hvars_ρ₂ σ h).symm
              cases EvalValData.det hew_f hew_m'; rfl
        · have hns : ∀ q ∈ shrPairs, VarKey.anon u ≠ .anon q.1 := fun q hq he =>
            hex ⟨q, hq, (VarKey.anon.inj he).symm⟩
          rw [hunk_fin' (.anon u) hns, hvars₂, hvars_fin]
          exact bindEndAbsPairs_lookup_congr outVals pairs 0 ρ ρ_mid (.anon u) (hunk_mid (.anon u) hns).symm
    have hfin_back : ∀ B ∈ Ω'.abs, ρ_fin'.getBack B.absId = ρ_fin.getBack B.absId := fun B _ =>
      (hback_fin' B.absId).trans (hbacks_fin B.absId).symm
    ihave Hst_fin : OwnStateNested (GF := GF) γt M L S S_sym_mid uMap' bMap ctx fracsEnv' loanFracsEnv'
        fracsReq fracsOut f_pool_mid qTargets ls_pool_mid (fun _ => none) S_ext Ω' ρ_fin' $$ [Hst_out]
    · iapply (OwnStateNested.congr_env hfin_sym hfin_id
        (fun B hB => by split <;> simp [hfin_back B hB])) $$ Hst_out
    have hL_ext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
        Ω'.containsLoan ℓ ∧ ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ L ℓ = ℓ_pl := by
      intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_, heqL⟩
      · rw [ReleaseAbsProjsI.containsLoan_iff hrelProjs ℓ]
        rcases hcl with ⟨id, w, hid, hcw⟩ | ⟨B, hB, hcw⟩
        · cases id with
          | var x => exact Or.inl ⟨.var x, w, (ReleaseAbsValsI.var_eq hrel x).symm ▸ hid, hcw⟩
          | unnamed u => exact Or.inl ⟨.unnamed u, w, ReleaseAbsValsI.unnamed_preserved hrel hid, hcw⟩
        · by_cases hBA : B.absId = A.absId
          · have hEq := abs_eq_of_nodup_absId hnd_abs hB hmemA hBA; subst B
            simp only [RegionAbs.containsLoan, Bool.or_eq_true] at hcw
            rcases hcw with hvals | hprojs
            · simp only [RegionAbs.containsValsLoan, List.any_eq_true] at hvals
              obtain ⟨z, hz, hcz⟩ := hvals
              rcases ReleaseAbsValsI.containsLoan_imp' hrel hz hcz with hcs | hcm
              · obtain ⟨u, τ, hmem⟩ := ReleaseAbsValsI.mem_shrPairs_of_containsBorrowShrRes' hrel hz hcs
                obtain ⟨_, hmem_mid_u⟩ := hshr_props (u, ℓ, τ) hmem
                exact Or.inl ⟨.unnamed u, .borrowShr ℓ τ, hmem_mid_u, by simp [Val.containsLoan]⟩
              · exact ReleaseAbsValsI.containsLoan_of_containsBorrowMut' hrel hz hcm
            · dsimp only [RegionAbs.containsProjsLoan] at hprojs
              rw [List.any_eq_true] at hprojs
              obtain ⟨p, hp, hp_ℓ⟩ := hprojs
              cases p with
              | projLoans _ _ _ | projBorrows _ _ _ =>
                simp [AbsProj.containsLoan] at hp_ℓ
              | pendingProjLoans _ _ _ =>
                exact absurd (hA_projs _ hp).2 (by simp [AbsProj.isPending, AbsProj.isPendingProjLoans])
              | pendingProjBorrows _ _ _ =>
                exact absurd (hA_projs _ hp).2 (by simp [AbsProj.isPending, AbsProj.isPendingProjBorrows])
          · exact Or.inr ⟨B, (ReleaseAbsValsI.abs_eq hrel).symm ▸ List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr hBA⟩, hcw⟩
      · intro hc; apply hnshr
        rw [ReleaseAbsProjsI.containsLoanShr_iff hrelProjs ℓ] at hc
        exact hcs_rem (ReleaseAbsValsI.containsLoanShr_imp hrel hc)
      · intro hc; apply hnmut
        rw [ReleaseAbsProjsI.containsLoanMut_iff hrelProjs ℓ] at hc
        rcases ReleaseAbsValsI.containsLoanMut_imp hrel hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, hBw⟩
        · exact .inl ⟨id, w, hg, hw⟩
        · exact .inr ⟨B, (List.mem_filter.mp hB).1, hBw⟩
    ihave Hst_restored : OwnStateNested (GF := GF) γt M L S S_sym_mid uMap' bMap ctx fracsEnv' loanFracsEnv'
        fracsReq fracsOut f_pool_mid qTargets ls_pool_mid L_ext S_ext Ω' ρ_fin' $$ [Hst_fin]
    · iapply (OwnStateNested.restore_L_ext hL_ext') $$ Hst_fin
    have hsym_pairs_fin : ∀ p ∈ pairs, ∃ hv, ρ_fin'.getVar (.sym p.2.1) = some hv ∧
        DataValHasTy hv (eraseTyData p.2.2) := fun p hp => by
      obtain ⟨hv, hρ_out_sym_p, hty⟩ := hsym_pairs_out p hp
      have hsym_eq : ρ_fin'.getVar (.sym p.2.1) = ρ_fin.getVar (.sym p.2.1) := by
        dsimp only [SemEnv.getVar]
        rw [hsym_fin' p.2.1, hvars₂, hvars_fin]
        exact bindEndAbsPairs_lookup_congr outVals pairs 0 ρ ρ_mid (.sym p.2.1) (hsym_mid p.2.1).symm
      rw [hsym_eq]; dsimp only [SemEnv.getVar]; rw [hvars_fin]
      exact ⟨hv, hρ_out_sym_p, hty⟩
    obtain ⟨k_shr_u, hshr_u⟩ := BindShrReleasesITree.exists_unit' hshr
    have hwf' : NestedReorgBaseWF Ω' ρ_fin' :=
      NestedReorgBaseWF.preserves_endAbstraction hwf hm hA hnoLoans hwaits hnoWaiter
        hrel hrelProjs hshr_u huniq hnotStatic hsym_pairs_fin fun σ' hnf => by
          dsimp only [SemEnv.getVar]
          rw [hsym_fin' σ', hvars₂]
          exact bindEndAbsPairs_lookup_ne' outVals pairs 0 ρ fun p hp =>
            ⟨fun he => hnf (VarKey.sym.inj he ▸ (hpair_props p hp).2.1), (by cases ·)⟩
    have hExt' : ExtSymCtxPin S_sym_ext S_sym_mid Ω' :=
      ExtSymCtxPin.of_endAbstraction' hExt hmemA hnd_abs hall_mid hrel hrelProjs hS_keep
    iapply LLBC.Iris.LUpd_intro
    iexists ρ_fin'
    isplitl []
    · ipureintro; exact hwf'
    · isplitl [Hst_restored]
      · dsimp only [OwnStateNestedBaseFrameAt]
        iexists L, S, S_sym_mid, uMap', fracsEnv', loanFracsEnv', fracsReq, fracsOut, f_pool_mid, ls_pool_mid
        isplitl []; · ipureintro; exact hExt'
        · iexact Hst_restored
      · iexact Hk_fin)

end NestedEndAbsSound

end LeanDev.LLBCSharp.IrisWP
