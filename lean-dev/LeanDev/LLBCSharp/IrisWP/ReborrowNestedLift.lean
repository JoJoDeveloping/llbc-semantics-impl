import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.StateRelReborrowBorrow

/-!
# Stage 1b Nested Lifting of Shared-Borrow Reborrowing (`ReborrowNestedLift`)

Companion module lifting shared-reborrowing helpers and `StateRelITree.reborrowSharedBorrow`
soundness directly onto `OwnStateNestedBaseFrameAt` and `NestedReorgBaseWF`:
1. `OwnAbsEntryNested.postcompose_out`, `rb_abs_rename_nested`, `rb_step_abs_nested`,
   `rb_rewrite_steps_nested`, `rb_rewrite_list_steps_nested`,
   `rblg_abs_frac_none_all_nested`, `rblg_abs_req_dom_nested`,
   `rblg_newAbs_entry_nested`, `OwnAbsListNested.congr_ctx_fresh`.
2. Pure `NestedReorgBaseWF` preservation (`rblb_nested_wf`, `rblg_nested_wf`) and
   `HandoffEdgesWF` preservation under `update` / `RewriteBorrowShr*` / `pushAbs`.
3. `rblb_abs_node_nested`, `rblb_node_update_nested`, `rblg_stage2_abs_nested`.
4. `stateRel_reborrowBorrow_nested_sound`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `OwnAbsEntryNested` / `OwnAbsListNested` Reborrow Primitives -/

private theorem val_containsTopBorrowShrRes_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsTopBorrowShrRes ℓ = u.containsTopBorrowShrRes ℓ) :
    v_r'.containsTopBorrowShrRes ℓ = v_r.containsTopBorrowShrRes ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | loanShr _ z =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', _, rfl⟩; rfl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsTopBorrowShrRes] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsTopBorrowShrRes, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsTopBorrowShrRes, ih₁ hvl hup]

private theorem rb_val_topBorrow_cases {v_r v_r' u w : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hu0 : u.containsTopBorrowShrRes ℓ₀ = Bool.true)
    (hw1 : w.containsTopBorrowShrRes ℓ₁ = Bool.true)
    (huw : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → w.containsTopBorrowShrRes ℓ = u.containsTopBorrowShrRes ℓ) :
    (∀ ℓ, v_r'.containsTopBorrowShrRes ℓ = v_r.containsTopBorrowShrRes ℓ) ∨
    (v_r.containsTopBorrowShrRes ℓ₀ = Bool.true ∧
     v_r'.containsTopBorrowShrRes ℓ₁ = Bool.true ∧
     ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → v_r'.containsTopBorrowShrRes ℓ = v_r.containsTopBorrowShrRes ℓ) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact .inr ⟨hu0, hw1, huw⟩
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | loanShr _ z =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact .inr ⟨hu0, hw1, huw⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', _, rfl⟩; exact .inl fun _ => rfl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact .inr ⟨hu0, hw1, huw⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals
        rcases hvu with ⟨z', hup, rfl⟩
        rcases ih hvl hup with h | ⟨h0, h1, ho⟩
        · exact .inl fun ℓ => by simp [Val.containsTopBorrowShrRes, h ℓ]
        · exact .inr ⟨h0, h1, fun ℓ hn0 hn1 => by simp [Val.containsTopBorrowShrRes, ho ℓ hn0 hn1]⟩
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact .inr ⟨hu0, hw1, huw⟩
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩
        rcases ih₀ hvl hup with h | ⟨h0, h1, ho⟩
        · exact .inl fun ℓ => by simp [Val.containsTopBorrowShrRes, h ℓ]
        · exact .inr ⟨by simp [Val.containsTopBorrowShrRes, h0],
            by simp [Val.containsTopBorrowShrRes, h1],
            fun ℓ hn0 hn1 => by simp [Val.containsTopBorrowShrRes, ho ℓ hn0 hn1]⟩
      · rcases hvu with ⟨z₁', hup, rfl⟩
        rcases ih₁ hvl hup with h | ⟨h0, h1, ho⟩
        · exact .inl fun ℓ => by simp [Val.containsTopBorrowShrRes, h ℓ]
        · exact .inr ⟨by simp [Val.containsTopBorrowShrRes, h0],
            by simp [Val.containsTopBorrowShrRes, h1],
            fun ℓ hn0 hn1 => by simp [Val.containsTopBorrowShrRes, ho ℓ hn0 hn1]⟩

section NestedAbsReborrowPrimitives

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem loansMutData_eq_map_rb (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeLoansMutData, activeLoanMutTys, *]

private theorem borrowsMutData_eq_map_rb (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  rw [List.map_flatMap]; congr 1; funext v
  induction v <;> simp [Val.activeBorrowsMutData, activeBorrowMutTys, *]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absSlotMeta_eq_of_meta_rb {edgeChildTys : AbsId → AbsId → List DataTy}
    {A A' : RegionAbs}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hprojs : A'.projs = A.projs)
    (hwaits : A'.waitsOn = A.waitsOn) :
    A'.numLoansMut = A.numLoansMut ∧
    A'.numBorrowsMut = A.numBorrowsMut ∧
    A'.numInSlots = A.numInSlots ∧
    A'.numOutSlots = A.numOutSlots ∧
    A'.projLoansData = A.projLoansData ∧
    A'.pendingProjLoansData = A.pendingProjLoansData ∧
    A'.allInSlotData edgeChildTys = A.allInSlotData edgeChildTys ∧
    A'.allOutSlotData = A.allOutSlotData := by
  have hnlm : A'.numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A', hmut, regionAbsLoanMutTys_length A]
  have hnbm : A'.numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A', hbor, regionAbsBorrowMutTys_length A]
  have hnin : A'.numInSlots = A.numInSlots := by
    simp [RegionAbs.numInSlots_eq, hnlm, hprojs]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    simp [RegionAbs.numOutSlots_eq, hnbm, hprojs]
  have hpjl : A'.projLoansData = A.projLoansData := by
    simp [RegionAbs.projLoansData, hprojs]
  have hppl : A'.pendingProjLoansData = A.pendingProjLoansData := by
    simp [RegionAbs.pendingProjLoansData, hprojs]
  have hin : A'.allInSlotData edgeChildTys = A.allInSlotData edgeChildTys := by
    have hlm_d : A'.loansMutData = A.loansMutData := by
      rw [loansMutData_eq_map_rb A', loansMutData_eq_map_rb A, hmut]
    simp [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.projLoansData,
      RegionAbs.pendingProjLoansData, RegionAbs.childOutSlotData, hid, hlm_d, hprojs, hwaits]
  have hout : A'.allOutSlotData = A.allOutSlotData := by
    have hbm_d : A'.borrowsMutData = A.borrowsMutData := by
      rw [borrowsMutData_eq_map_rb A', borrowsMutData_eq_map_rb A, hbor]
    simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.projBorrowsData,
      RegionAbs.pendingProjBorrowsData, hbm_d, hprojs]
  exact ⟨hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout⟩

theorem OwnAbsEntryNested.addrAgree {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ⊢
      TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨#Hag, H⟩
  isplitl []; · iexact Hag
  isplitl []; · iexact Hag
  iexact H

theorem OwnAbsEntryNested.extract_static {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ∗
      ⌜A.isStatic = Bool.true →
        A.staticWF = Bool.true ∧ (∀ ℓ, q_req ℓ = none) ∧ (∀ ℓ, f_out ℓ = none)⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntryNested]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro _; ipureintro; intro h; cases h
  · iintro ⟨_, %v_back, _, %hq, %hf, %hwf, _⟩; ipureintro; exact fun _ => ⟨hwf, hq, hf⟩

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valSubholeUpdate_of_lookup_update {v_r v_r' u w : Val} {vh : ValHole}
    (hlook : v_r.lookup vh = some u) (hupd : v_r.update vh w = some v_r') :
    ValSubholeUpdate v_r v_r' u w := by
  induction vh generalizing u w v_r' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook; subst hupd; exact .here _ _
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup, Val.update] at hlook hupd <;>
      (split at hlook <;> try contradiction)
    · rename_i v₀ v₁ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact (ih hp hupd).trans (.fst (.here v₀ w))
    · rename_i v₀ v₁ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact (ih hp hupd).trans (.snd (.here v₁ w))
    · rename_i v₀ τ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact (ih hp hupd).trans (.left (.here v₀ w))
    · rename_i v₀ τ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact (ih hp hupd).trans (.right (.here v₀ w))
    · rename_i ℓ v₀ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact (ih hp hupd).trans (.borrowMut (.here v₀ w))
    · rename_i ℓ v₀ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact (ih hp hupd).trans (.loanShr (.here v₀ w))

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem staticWF_set_loanShr_of_srv {B : RegionAbs} {idx : Nat} {v_r v_r' v w_pay : Val}
    {vh : ValHole} {ℓ₀ ℓ_new : Loan}
    (hidx : B.vals[idx]? = some v_r)
    (hvl : v_r.lookup vh = some (.loanShr ℓ₀ v))
    (hvu : v_r.update vh (.loanShr ℓ_new w_pay) = some v_r')
    (hw_pay : v.isStaticShrPayload = Bool.true →
      (v.outerLoanShr?.isNone = Bool.true → w_pay.outerLoanShr?.isNone = Bool.true) ∧
      w_pay.isStaticShrPayload = Bool.true)
    (hwf : B.staticWF = Bool.true) :
    ({ B with vals := B.vals.set idx v_r' } : RegionAbs).staticWF = Bool.true := by
  obtain ⟨hp, hw, he, hn, hall⟩ := (RegionAbs.staticWF_iff B).mp hwf
  refine (RegionAbs.staticWF_iff _).mpr ⟨hp, hw, he, hn, fun z hz => ?_⟩
  rcases List.mem_or_eq_of_mem_set hz with hz_old | rfl
  · exact hall z hz_old
  · have hvr := hall v_r (List.mem_of_getElem? hidx)
    rcases (valSubholeUpdate_of_lookup_update hvl hvu).isStaticAbsVal_spec hvr with
      ⟨rfl, rfl⟩ | ⟨hup, himp⟩
    · simp only [Val.isStaticAbsVal, Bool.and_eq_true] at hvr ⊢
      exact ⟨(hw_pay hvr.2).1 hvr.1, (hw_pay hvr.2).2⟩
    · refine himp ⟨?_, fun ho => nomatch ho⟩
      simp only [LLBCSharp.Val.isStaticShrPayload, Bool.and_eq_true] at hup ⊢
      exact ⟨(hw_pay hup.2).1 hup.1, (hw_pay hup.2).2⟩

omit [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem eq_none_of_embedLoans_eq_zero {F : FracMap} {w : Val}
    (h : embedLoans F w = 0) {ℓ : Loan} (hc : w.containsLoanShr ℓ = Bool.true) : F ℓ = none := by
  induction w with
  | loanShr ℓ' w' ih =>
    have h1 : optToNFrac (F ℓ') = 0 := by
      ext p; have hp : ((optToNFrac (F ℓ')).fn p).val + ((embedLoans F w').fn p).val = 0 :=
        by simpa [embedLoans, NFrac.add_fn, Qnn.add_val] using congrArg (fun G : NFrac => (G.fn p).val) h
      have hnn₁ := ((optToNFrac (F ℓ')).fn p).property
      have hnn₂ := ((embedLoans F w').fn p).property
      change ((optToNFrac (F ℓ')).fn p).val = 0
      grind
    have h2 : embedLoans F w' = 0 := by
      ext p; have hp : ((optToNFrac (F ℓ')).fn p).val + ((embedLoans F w').fn p).val = 0 :=
        by simpa [embedLoans, NFrac.add_fn, Qnn.add_val] using congrArg (fun G : NFrac => (G.fn p).val) h
      have hnn₁ := ((optToNFrac (F ℓ')).fn p).property
      have hnn₂ := ((embedLoans F w').fn p).property
      change ((embedLoans F w').fn p).val = 0
      grind
    simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc'
    · rw [← nfracToOpt_optToNFrac (F ℓ), h1, nfracToOpt_zero]
    · exact ih h2 hc'
  | pair a b iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with ha | hb
    · exact iha (by ext p; simpa [embedLoans, NFrac.embedStep] using congrArg (fun G : NFrac => (G.fn (.fst :: p)).val) h) ha
    · exact ihb (by ext p; simpa [embedLoans, NFrac.embedStep] using congrArg (fun G : NFrac => (G.fn (.snd :: p)).val) h) hb
  | left a _ ih =>
    exact ih (by ext p; simpa [embedLoans, NFrac.embedStep] using congrArg (fun G : NFrac => (G.fn (.left :: p)).val) h) hc
  | right a _ ih =>
    exact ih (by ext p; simpa [embedLoans, NFrac.embedStep] using congrArg (fun G : NFrac => (G.fn (.right :: p)).val) h) hc
  | borrowMut _ a ih =>
    exact ih (by ext p; simpa [embedLoans, NFrac.embedStep] using congrArg (fun G : NFrac => (G.fn (.borrowMut :: p)).val) h) hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    cases hc

theorem InterpAbsNested.postcompose_out {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx : NestedResCtx GF}
    {A A' : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out f_out' : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hid : A'.absId = A.absId)
    (hmut : regionAbsLoanMutTys A' = regionAbsLoanMutTys A)
    (hbor : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A)
    (hfout' : ∀ ℓ, (f_out' ℓ).isSome = A'.containsTopBorrowShrRes ℓ)
    (hprojs : A'.projs = A.projs := by rfl)
    (hwaits : A'.waitsOn = A.waitsOn := by rfl)
    (hnoPure : A'.noPureShr = A.noPureShr := by rfl) :
    (∀ ls_out,
      ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ -∗
      shrTokBag (GF := GF) γt L S f_out ls_out -∗
      ∃ ls_out',
        ⌜ls_out'.Nodup ∧ (∀ ℓ, (f_out' ℓ).isSome = Bool.true → ℓ ∈ ls_out')⌝ ∗
        shrTokBag γt L S f_out' ls_out') -∗
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
      projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn -∗
    InterpAbsNested γt M L S S_sym ctx A' v_back q_req rawHeld appliedTable
      projShrHeld projMutHeld resHeld f_out' extraOuts extraIn extraShrOuts extraShrIn := by
  obtain ⟨hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout⟩ :=
    absSlotMeta_eq_of_meta_rb (edgeChildTys := ctx.edgeChildTys) hid hmut hbor hprojs hwaits
  dsimp only [InterpAbsNested]
  iintro Hpost ⟨_, Hboth⟩
  rw [hid, hmut, hbor, hprojs, hwaits, hnoPure, hnlm, hnbm, hnin, hnout, hpjl, hppl, hin, hout]
  isplitl []; · ipureintro; exact hfout'
  isplit
  · iintro %hpure_lean %ls_in %hin_p Hreq Hraw Hpsh Hpin Hpp Hch HexShrIn
    ihave Hshr : (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q_req ls_in -∗ rawShrTokBag γt rawHeld -∗ projShrHeld -∗
        absProjShrInputs γt S_sym A.projs -∗ absPendingProjShrInputs γt ctx A.projs -∗
        absChildOutShrInputs ctx A.absId A.waitsOn -∗
        extraShrEval extraShrIn ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            absPendingProjShrOutputs γt M ctx A.projs ∗
            absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) ∗
            extraShrEval extraShrOuts) $$ [Hboth]
    · iapply BI.and_elim_l; iexact Hboth
    ihave Hupd := Hshr $$ %hpure_lean %ls_in %hin_p Hreq Hraw Hpsh Hpin Hpp Hch HexShrIn
    imod Hupd with ⟨%ls_out, %hls_out, Hbag_out, Hpo, Hppo, HchOut, HexShrOut⟩
    ihave Hnew := Hpost $$ %ls_out %hls_out Hbag_out
    icases Hnew with ⟨%ls_out', %hls_out', Hbag_out'⟩
    imodintro
    iexists ls_out'
    isplitl []; · ipureintro; exact hls_out'
    iframe Hbag_out' Hpo Hppo HchOut HexShrOut
  · iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in %hlen Hwp Hmut_in Hp_in Hpp_in Hch_in
      HchShrIn Hpmh Hres HextIn HexShrIn Hreq Hraw Hpsh Hpin
    ihave Hfull : (∀ (allIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF)
        (ls_in : List LLBCSharp.Loan),
        ⌜allIns.length = (A.allInSlotData ctx.edgeChildTys).length ∧
          ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_fail (v_back allIns) Ψ -∗
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns -∗
        absProjMutInputs γt S_sym A.projs
          ((allIns.drop A.numLoansMut).take A.projLoansData.length) -∗
        absPendingProjInputs γt ctx A.projs
          ((allIns.drop A.numInSlots).take A.pendingProjLoansData.length) -∗
        absChildOutInputs ctx A.absId A.waitsOn
          (allIns.drop (A.numInSlots + A.pendingProjLoansData.length)) -∗
        absChildOutShrInputs ctx A.absId A.waitsOn -∗
        projMutHeld -∗ resHeld -∗
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) -∗
        extraShrEval extraShrIn -∗
        shrTokBag γt L S q_req ls_in -∗ rawShrTokBag γt rawHeld -∗
        projShrHeld -∗ absProjShrInputs γt S_sym A.projs ={M}=∗
          ∃ (allOuts : List DataVal) (ls_out : List LLBCSharp.Loan),
            ⌜allOuts.length = A.allOutSlotData.length + (ctx.childTys A.absId).length ∧
              ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ allOuts ∗
            absMutBorrowOutputsNested γt L ctx (regionAbsBorrowMutTys A)
              ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
            absProjMutOutputs γt S_sym A.projs
              (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
            absPendingProjOutputs γt M ctx (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns)
              A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
            absNestedLoanResiduals ctx (regionAbsLoanMutTys A)
              (allIns.take A.numLoansMut) nestedIns ∗
            absChildOutOutputs ctx A.absId (ctx.consumers A.absId) (allOuts.drop A.allOutSlotData.length) ∗
            absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            extraOutsEval ctx A.absId extraOuts (allOuts.drop A.allOutSlotData.length) ∗
            extraShrEval extraShrOuts) $$ [Hboth]
    · iapply BI.and_elim_r; iexact Hboth
    ihave Hupd := Hfull $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %hlen Hwp Hmut_in Hp_in Hpp_in
      Hch_in HchShrIn Hpmh Hres HextIn HexShrIn Hreq Hraw Hpsh Hpin
    imod Hupd with ⟨%allOuts, %ls_out, %hout_p, HΨ, Hbm, Hpm, Hpp, Hnlr, Hrem, HremShr, Hbag_out, Hpo, HextOut, HexShrOut⟩
    ihave Hnew := Hpost $$ %ls_out %hout_p.2 Hbag_out
    icases Hnew with ⟨%ls_out', %hls_out', Hbag_out'⟩
    imodintro
    iexists allOuts, ls_out'
    isplitl []; · ipureintro; exact ⟨hout_p.1, hls_out'⟩
    iframe HΨ Hbm Hpm Hpp Hnlr Hrem HremShr Hbag_out' Hpo HextOut HexShrOut

theorem rb_abs_rename_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {B B' : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    (hid : B'.absId = B.absId)
    (hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B)
    (hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B)
    (hprojs : B'.projs = B.projs)
    (hwaits : B'.waitsOn = B.waitsOn)
    (hb₀ : B.containsTopBorrowShrRes ℓ₀ = Bool.true) (hb₁ : B'.containsTopBorrowShrRes ℓ₁ = Bool.true)
    (hbo : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → B'.containsTopBorrowShrRes ℓ = B.containsTopBorrowShrRes ℓ)
    (hlshr : ∀ ℓ, B'.containsLoanShr ℓ = B.containsLoanShr ℓ)
    (htrip : ∀ ℓs p ℓ, NestedShrTriple B'.vals ℓs p ℓ → NestedShrTriple B.vals ℓs p ℓ)
    (hnoPure : B'.noPureShr = B.noPureShr := by rfl)
    (hregions : B'.regions = B.regions := by rfl) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out B extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req
        (fun ℓ => if ℓ == ℓ₀ then (if B'.containsTopBorrowShrRes ℓ₀ then (f_out ℓ₀).map ShrFrac.half else none)
          else if ℓ == ℓ₁ then optQpAdd (f_out ℓ₁)
            (if B'.containsTopBorrowShrRes ℓ₀ then (f_out ℓ₀).map ShrFrac.half else f_out ℓ₀) else f_out ℓ)
        B' extraOuts extraIn extraShrOuts extraShrIn := by
  have hisStatic : B'.isStatic = B.isStatic := by simp [LLBCSharp.RegionAbs.isStatic, hregions]
  iintro HB
  icases OwnAbsEntryNested.extract_dom $$ HB with ⟨HB, %hdom⟩
  have hf₀ : (f_out ℓ₀).isSome = Bool.true := by rw [hdom.2 ℓ₀]; exact hb₀
  dsimp only [OwnAbsEntryNested]
  rw [hisStatic]
  cases hs : B.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · icases HB with ⟨_, %v_back, _, _, %hf, _⟩
    exfalso; rw [hf ℓ₀] at hf₀; cases hf₀
  icases HB with ⟨#HagB, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %happ, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ HagB
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; rw [hid, hwaits]
    exact ⟨hlook, fun ℓ h => by rw [hlshr]; exact hq ℓ h, happ, hex⟩
  iframe Hraw Hpsh Hpmh Hres
  iapply (InterpAbsNested.postcompose_out hid hmut hbor ?_ hprojs hwaits hnoPure) $$ [] Hinterp
  · intro ℓ
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
      cases hc : B'.containsTopBorrowShrRes ℓ <;> simp [hf₀]
    · by_cases h1 : ℓ = ℓ₁
      · subst h1
        simp only [beq_iff_eq, h0, ↓reduceIte, beq_self_eq_true, hb₁, mrg_optQpAdd_isSome]
        cases B'.containsTopBorrowShrRes ℓ₀ <;> simp [hf₀]
      · simp only [beq_iff_eq, h0, h1, ↓reduceIte]; rw [hdom.2 ℓ, hbo ℓ h0 h1]
  · iintro %ls %hcov Hbag
    iapply (rb_bag_move (GF := GF) (γt := γt) hne hLℓ hSℓ (B'.containsTopBorrowShrRes ℓ₀) hcov.1 hcov.2 hf₀)
    iexact Hbag

theorem rb_step_abs_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {FR : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω' : State} {h : Hole} {w w' : Val} {τ : Ty}
    (hnode : (w = .borrowShr ℓ₀ τ ∧ w' = .borrowShr ℓ₁ τ) ∨ (w = .borrowRes ℓ₀ τ ∧ w' = .borrowRes ℓ₁ τ))
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some w) (hupd : Ω.update h w' = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (FO : AbsId → FracMap) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx FR FO Ω.abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ⊢
      ∃ FO', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          rbAcct ℓ₀ ℓ₁ (foldAbsFrac Ω.abs FO) (foldAbsFrac Ω'.abs FO')⌝ ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR FO' Ω'.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  subst hΩ'; subst hBid
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl w'
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hlshr : ∀ ℓ, B'.containsLoanShr ℓ = B.containsLoanShr ℓ := fun ℓ =>
    list_set_any_eq _ hidx (rb_val_containsLoanShr_of_update hvl hvu
      (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl))
  have htrip_le : ∀ ℓs p ℓ, NestedShrTriple B'.vals ℓs p ℓ → NestedShrTriple B.vals ℓs p ℓ :=
    NestedShrTriple.set_of_le hidx (ShrSkelLe.of_update hvl hvu
      (ShrSkelLe.of_noLoanShr (by rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)))
  iintro Habs
  icases (OwnAbsListNested.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  rcases rb_val_topBorrow_cases (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) hvl hvu
      (by rcases hnode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.containsTopBorrowShrRes])
      (by rcases hnode with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsTopBorrowShrRes])
      (fun ℓ h0 h1 => by
        rcases hnode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Val.containsTopBorrowShrRes, beq_false_of_ne (Ne.symm h0), beq_false_of_ne (Ne.symm h1)])
      with htop_eq | ⟨hv0, hv'1, hvo⟩
  · have hbshr : ∀ ℓ, B'.containsTopBorrowShrRes ℓ = B.containsTopBorrowShrRes ℓ := fun ℓ =>
      list_set_any_eq _ hidx (htop_eq ℓ)
    icases OwnAbsEntryNested.extract_dom $$ HB with ⟨HB, %⟨hdomq, _⟩⟩
    ihave HB' := (OwnAbsEntryNested.congr_abs (A := B) (A' := B') rfl hmut hbor hbshr
      (fun ℓ h => by rw [hlshr ℓ]; exact hdomq ℓ h) rfl rfl htrip_le rfl rfl
      (fun _ hwf => by
        have hvr := ((RegionAbs.staticWF_iff B).mp hwf).2.2.2.2 v_r (List.mem_of_getElem? hidx)
        rcases (valSubholeUpdate_of_lookup_update hvl hvu).isStaticAbsVal_spec hvr with
          ⟨rfl, rfl⟩ | ⟨hup, _⟩
        · rcases hnode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hvr
        · rcases hnode with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hup)) $$ HB
    iexists FO
    isplitl []
    · ipureintro
      refine ⟨rfl, ?_, ?_⟩
      · simp only [State.updateAbsVals, List.map_map]
        refine List.map_congr_left fun C _ => ?_
        by_cases hC : C.absId = B.absId <;> simp [hC]
      · simp only [State.updateAbsVals]; rw [foldAbsFrac_updateAbsVals]; exact rbAcct.refl _ _ _
    · simp only [State.updateAbsVals]
      iapply (OwnAbsListNested.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
      isplitl [HB']; · iexact HB'
      iexact Hrest
  · have hb₀ : B.containsTopBorrowShrRes ℓ₀ = Bool.true :=
      List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hv0⟩
    have hb₁ : B'.containsTopBorrowShrRes ℓ₁ = Bool.true :=
      List.any_eq_true.mpr ⟨v_r', hmem_set, hv'1⟩
    have hbo : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ≠ ℓ₁ → B'.containsTopBorrowShrRes ℓ = B.containsTopBorrowShrRes ℓ :=
      fun ℓ h0 h1 => list_set_any_eq _ hidx (hvo ℓ h0 h1)
    ihave HB' := (rb_abs_rename_nested (B := B) (B' := B') hne hLℓ hSℓ rfl hmut hbor rfl rfl
      hb₀ hb₁ hbo hlshr htrip_le) $$ HB
    iexists (fun a => if a == B.absId then
      (fun ℓ => if ℓ == ℓ₀ then (if B'.containsTopBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else none)
        else if ℓ == ℓ₁ then optQpAdd (FO B.absId ℓ₁)
          (if B'.containsTopBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else FO B.absId ℓ₀)
        else FO B.absId ℓ) else FO a)
    isplitl []
    · ipureintro
      refine ⟨rfl, ?_, ?_⟩
      · simp only [State.updateAbsVals, List.map_map]
        refine List.map_congr_left fun C _ => ?_
        by_cases hC : C.absId = B.absId <;> simp [hC]
      · simp only [State.updateAbsVals]
        rw [foldAbsFrac_updateAbsVals, foldAbsFrac_removeAbs FO hB hnd, foldAbsFrac_removeAbs _ hB hnd]
        have hcongr : foldAbsFrac (Ω.abs.filter fun C => C.absId != B.absId)
            (fun a => if a == B.absId then
              (fun ℓ => if ℓ == ℓ₀ then (if B'.containsTopBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else none)
                else if ℓ == ℓ₁ then optQpAdd (FO B.absId ℓ₁)
                  (if B'.containsTopBorrowShrRes ℓ₀ then (FO B.absId ℓ₀).map ShrFrac.half else FO B.absId ℓ₀)
                else FO B.absId ℓ) else FO a) =
            foldAbsFrac (Ω.abs.filter fun C => C.absId != B.absId) FO := by
          refine foldAbsFrac_congr fun C hC => ?_
          have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
          simp [hne_C]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hcongr]
        refine rbAcct.add_right ⟨fun ℓ h0 h1 => by simp [beq_false_of_ne h0, beq_false_of_ne h1], ?_⟩ _
        simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hne]
        cases B'.containsTopBorrowShrRes ℓ₀
        · simp only [Bool.false_eq_true, ↓reduceIte, optQpAdd_none_left]; exact optQpAdd_comm _ _
        · simp only [↓reduceIte]; exact rb_acct_keep _ _
    · simp only [State.updateAbsVals]
      iapply (OwnAbsListNested.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
      isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
      iapply (OwnAbsListNested.congr_fracs (fun _ _ => rfl) fun C hC => ?_) $$ Hrest
      have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
      simp [hne_C]

theorem rb_rewrite_steps_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {LE : Ident → FracMap} {FR : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀) {Ωa Ωb : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb) :
    ∀ (FE : Ident → FracMap) (FO : AbsId → FracMap), (Ωa.abs.map RegionAbs.absId).Nodup →
      ([∗map] id ↦ v ∈ Ωa.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE LE id v) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR FO Ωa.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf ⊢
      ∃ FE' FO', ⌜Ωb.abs.map RegionAbs.absId = Ωa.abs.map RegionAbs.absId ∧
          rbAcct ℓ₀ ℓ₁ (FracMap.add (foldEnvFrac Ωa.env FE) (foldAbsFrac Ωa.abs FO))
            (FracMap.add (foldEnvFrac Ωb.env FE') (foldAbsFrac Ωb.abs FO'))⌝ ∗
        ([∗map] id ↦ v ∈ Ωb.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap FE' LE id v) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR FO' Ωb.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf := by
  induction hrew with
  | refl =>
    intro FE FO _
    iintro ⟨Henv, Habs⟩; iexists FE, FO; isplitl []; · ipureintro; exact ⟨rfl, rbAcct.refl _ _ _⟩
    iframe Henv Habs
  | @stepShr Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    intro FE FO hnd
    iintro H
    icases (ih FE FO hnd) $$ H with ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    cases hia : h.insideAbs
    · icases (rb_step_env (τ := τ) hne hLℓ hSℓ (Or.inl ⟨rfl, rfl⟩) hia hlook hupd FE₁) $$ Henv₁ with
        ⟨%FE₂, ⟨%habs_eq, %hacc₂⟩, Henv₂⟩
      iexists FE₂, FO₁
      isplitl []
      · ipureintro; refine ⟨by rw [habs_eq, hid₁], hacc₁.trans ?_⟩
        rw [habs_eq]; exact hacc₂.add_right _
      iframe Henv₂; rw [habs_eq]; iexact Habs₁
    · icases (rb_step_abs_nested (τ := τ) hne hLℓ hSℓ (Or.inl ⟨rfl, rfl⟩) hia hlook hupd hnd₁ FO₁) $$ Habs₁ with
        ⟨%FO₂, ⟨%henv_eq, %hid₂, %hacc₂⟩, Habs₂⟩
      iexists FE₁, FO₂
      isplitl []
      · ipureintro; refine ⟨by rw [hid₂, hid₁], hacc₁.trans ?_⟩
        rw [henv_eq]; exact hacc₂.add_left _
      iframe Habs₂; rw [henv_eq]; iexact Henv₁
  | @stepRes Ω₁ Ω₂ h τ _ hlook hupd _ ih =>
    intro FE FO hnd
    iintro H
    icases (ih FE FO hnd) $$ H with ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    cases hia : h.insideAbs
    · icases (rb_step_env (τ := τ) hne hLℓ hSℓ (Or.inr ⟨rfl, rfl⟩) hia hlook hupd FE₁) $$ Henv₁ with
        ⟨%FE₂, ⟨%habs_eq, %hacc₂⟩, Henv₂⟩
      iexists FE₂, FO₁
      isplitl []
      · ipureintro; refine ⟨by rw [habs_eq, hid₁], hacc₁.trans ?_⟩
        rw [habs_eq]; exact hacc₂.add_right _
      iframe Henv₂; rw [habs_eq]; iexact Habs₁
    · icases (rb_step_abs_nested (τ := τ) hne hLℓ hSℓ (Or.inr ⟨rfl, rfl⟩) hia hlook hupd hnd₁ FO₁) $$ Habs₁ with
        ⟨%FO₂, ⟨%henv_eq, %hid₂, %hacc₂⟩, Habs₂⟩
      iexists FE₁, FO₂
      isplitl []
      · ipureintro; refine ⟨by rw [hid₂, hid₁], hacc₁.trans ?_⟩
        rw [henv_eq]; exact hacc₂.add_left _
      iframe Habs₂; rw [henv_eq]; iexact Henv₁

theorem rb_rewrite_list_steps_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {LE : Ident → FracMap} {FR : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {splits : List (Loan × Loan)} {Ωa Ωb : State}
    (hrew : RewriteBorrowShrList splits Ωa Ωb)
    (hpairs : ∀ p ∈ splits, p.2 ≠ p.1 ∧ L p.2 = L p.1 ∧ S p.2 = S p.1) :
    ∀ (FE : Ident → FracMap) (FO : AbsId → FracMap), (Ωa.abs.map RegionAbs.absId).Nodup →
      ([∗map] id ↦ v ∈ Ωa.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE LE id v) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR FO Ωa.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf ⊢
      ∃ FE' FO', ⌜Ωb.abs.map RegionAbs.absId = Ωa.abs.map RegionAbs.absId ∧
          foldEnvFrac Ωb.env LE = foldEnvFrac Ωa.env LE ∧
          rbAcctList splits (FracMap.add (foldEnvFrac Ωa.env FE) (foldAbsFrac Ωa.abs FO))
            (FracMap.add (foldEnvFrac Ωb.env FE') (foldAbsFrac Ωb.abs FO'))⌝ ∗
        ([∗map] id ↦ v ∈ Ωb.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap FE' LE id v) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR FO' Ωb.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf := by
  induction hrew with
  | nil Ω =>
    intro FE FO _
    iintro ⟨Henv, Habs⟩; iexists FE, FO
    isplitl []; · ipureintro; exact ⟨rfl, rfl, .nil _⟩
    iframe Henv Habs
  | @cons ℓ_a ℓ_r rest Ω₀ Ω₁ Ω₂ hstep _ ih =>
    intro FE FO hnd
    have hp0 := hpairs (ℓ_a, ℓ_r) List.mem_cons_self
    have hrew_res := rb_rewriteBorrowShr_toRes hstep
    iintro H
    icases (rb_rewrite_steps_nested hp0.1 hp0.2.1 hp0.2.2 hrew_res FE FO hnd) $$ H with
      ⟨%FE₁, %FO₁, ⟨%hid₁, %hacc₁⟩, Henv₁, Habs₁⟩
    have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := hid₁ ▸ hnd
    have hle₁ : foldEnvFrac Ω₁.env LE = foldEnvFrac Ω₀.env LE := rb_rewrite_foldEnv hrew_res LE
    icases (ih (fun p hp => hpairs p (List.mem_cons_of_mem _ hp)) FE₁ FO₁ hnd₁) $$ [Henv₁ Habs₁] with
      ⟨%FE₂, %FO₂, ⟨%hid₂, %hle₂, %hacc₂⟩, Henv₂, Habs₂⟩
    · iframe Henv₁ Habs₁
    iexists FE₂, FO₂
    isplitl []
    · ipureintro; exact ⟨hid₂.trans hid₁, hle₂.trans hle₁, .cons hacc₁ hacc₂⟩
    · iframe Henv₂ Habs₂

theorem rblg_abs_frac_none_all_nested
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {FR FO : AbsId → FracMap} {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {P : Loan → Prop}
    (hnot : ∀ A ∈ abs, ∀ ℓ, P ℓ → A.containsBorrowShrRes ℓ = Bool.false) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx FR FO abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx FR FO abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ∗
      ⌜∀ ℓ, P ℓ → foldAbsFrac abs FO ℓ = none⌝ := by
  dsimp only [OwnAbsListNested]
  have hmono : ∀ {k A}, abs[k]? = some A →
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (FR A.absId) (FO A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (FR A.absId) (FO A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ∗
        ⌜∀ ℓ, P ℓ → FO A.absId ℓ = none⌝ :=
    fun {k A} hget => by
    have hnone : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (FR A.absId) (FO A.absId) A
        (extraOutsOf A.absId) (extraInOf A.absId) (extraShrOutsOf A.absId) (extraShrInOf A.absId) ⊢
        ⌜∀ ℓ, P ℓ → FO A.absId ℓ = none⌝ := by
      iintro HA
      icases OwnAbsEntryNested.extract_dom $$ HA with ⟨_, %⟨_, hfout⟩⟩
      ipureintro
      intro ℓ hP
      have hfs := hfout ℓ
      rw [RegionAbs.containsTopBorrowShrRes_false_of_containsBorrowShrRes_false
        (hnot A (List.mem_of_getElem? hget) ℓ hP)] at hfs
      cases h : FO A.absId ℓ <;> simp_all
    exact (BI.and_intro .rfl hnone).trans BI.persistent_and_sep_mp
  refine (BI.BigSepL.bigSepL_mono hmono).trans ?_
  refine BI.BigSepL.bigSepL_sep_eqv.1.trans ?_
  refine BI.sep_mono_right <| BI.BigSepL.bigSepL_pure_intro.trans <| BI.pure_mono fun hall ℓ hP => ?_
  refine foldAbsFrac_eq_none_of_forall fun A hmem => ?_
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact hall k A (List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩) ℓ hP

theorem rblg_abs_req_dom_nested
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {FR FO : AbsId → FracMap} {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)} :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx FR FO abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx FR FO abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ∗
      ⌜∀ B ∈ abs, ∀ ℓ, (FR B.absId ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true⌝ := by
  induction abs with
  | nil =>
    dsimp only [OwnAbsListNested]
    iintro Hemp; iframe Hemp; ipureintro; intro _ hB; cases hB
  | cons A rest ih =>
    dsimp only [OwnAbsListNested]
    iintro Hlist
    icases (BI.BigSepL.bigSepL_cons (Φ := fun _ B =>
      OwnAbsEntryNested γt M L S S_sym ρ ctx (FR B.absId) (FO B.absId) B
        (extraOutsOf B.absId) (extraInOf B.absId)
        (extraShrOutsOf B.absId) (extraShrInOf B.absId))).1 $$ Hlist with ⟨HA, Hrest⟩
    icases OwnAbsEntryNested.extract_dom $$ HA with ⟨HA, %⟨hA_dom, _⟩⟩
    ihave Hrest_out : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx FR FO rest extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ∗
        ⌜∀ B ∈ rest, ∀ ℓ, (FR B.absId ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true⌝ $$ [Hrest]
    · iapply ih; dsimp only [OwnAbsListNested]; iexact Hrest
    icases Hrest_out with ⟨Hrest, %hrest_dom⟩
    isplitl [HA Hrest]
    · iapply (BI.BigSepL.bigSepL_cons (Φ := fun _ B =>
        OwnAbsEntryNested γt M L S S_sym ρ ctx (FR B.absId) (FO B.absId) B
          (extraOutsOf B.absId) (extraInOf B.absId)
          (extraShrOutsOf B.absId) (extraShrInOf B.absId))).2
      isplitl [HA]; · iexact HA
      dsimp only [OwnAbsListNested]; iexact Hrest
    · ipureintro
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact hA_dom
      · exact hrest_dom B hB

theorem rblg_newAbs_entry_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {ρ : SemEnv Eff} {fA Gk : FracMap} {lsA : List Loan}
    {ℓ₀ ℓ₁ : Loan} {r : ShrFrac} {v_k : Val}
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
    (hbor : regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] } = [])
    (hcons : ctx.consumers absId = [])
    (hnoStaticReg : regions.contains staticRegion = Bool.false) :
    TriplesAddrAgree (GF := GF) L S (valShrTriples (.loanShr ℓ₀ v_k)) ∗ shrTokBag γt L S fA lsA ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (FracMap.add (FracMap.single ℓ₀ r) Gk)
        (FracMap.add (FracMap.single ℓ₁ (r.addN (embedLoans Gk v_k))) fA)
        { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] } := by
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] }
  have hnolm : ∀ p ∈ regionAbsLoanMutTys A_new, isNestedMutSlot p.2 = Bool.false := by
    change ∀ p ∈ regionAbsLoanMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] }, _
    rw [hmut]; intro _ h; cases h
  have hnobm : ∀ p ∈ regionAbsBorrowMutTys A_new, isNestedMutSlot p.2 = Bool.false := by
    change ∀ p ∈ regionAbsBorrowMutTys { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ τ, .loanShr ℓ₀ v_k], projs := [] }, _
    rw [hbor]; intro _ h; cases h
  have hnotStatic : A_new.isStatic = Bool.false := by
    cases hs : A_new.isStatic
    · rfl
    · rw [RegionAbs.contains_staticRegion_of_isStatic hs] at hnoStaticReg; cases hnoStaticReg
  refine (rblg_newAbs_entry (E := M) hLℓ hSℓ hS₀ hback hlsA hcovA hnb hm hnd hℓ₀ hGk hcbr hmut hbor).trans ?_
  exact OwnAbsEntryNested.of_ownAbsEntry rfl (fun _ h => by cases h) hnolm hnobm hcons hnotStatic

abbrev rbFreshCtx (ctx : NestedResCtx GF) (absId : AbsId) : NestedResCtx GF :=
  { ctx with
    consumers := fun id => if id == absId then [] else ctx.consumers id
    edgeChildTys := fun pid cid => if pid == absId then [] else ctx.edgeChildTys pid cid
    remAbs := fun pid cid outs => if pid == absId then iprop(emp) else ctx.remAbs pid cid outs
    remAbsShr := fun pid cid => if pid == absId then iprop(emp) else ctx.remAbsShr pid cid }

theorem OwnAbsEntryNested.congr_ctx_fresh {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {absId : AbsId} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hne_self : A.absId ≠ absId)
    (hne_waits : absId ∉ A.waitsOn) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ (rbFreshCtx ctx absId) q_req f_out A extraOuts extraIn
        extraShrOuts extraShrIn := by
  let ctx' := rbFreshCtx ctx absId
  change OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn
      extraShrOuts extraShrIn ⊢
    OwnAbsEntryNested γt M L S S_sym ρ ctx' q_req f_out A extraOuts extraIn
      extraShrOuts extraShrIn
  have hcons_eq : ctx'.consumers A.absId = ctx.consumers A.absId := by
    simp [ctx', beq_false_of_ne hne_self]
  have hchild_self : ∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid := fun cid => by
    simp [ctx', beq_false_of_ne hne_self]
  have hchildTys_self : ctx'.childTys A.absId = ctx.childTys A.absId := by
    simp only [NestedResCtx.childTys, hcons_eq]
    congr 1; funext cid; exact hchild_self cid
  have hrem_self : ∀ cid outs, ctx'.remAbs A.absId cid outs = ctx.remAbs A.absId cid outs := fun cid outs => by
    simp [ctx', beq_false_of_ne hne_self]
  have hremShr_self : ∀ cid, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid := fun cid => by
    simp [ctx', beq_false_of_ne hne_self]
  have hchild_mem : ∀ pid ∈ A.waitsOn, ∀ cid, ctx'.edgeChildTys pid cid = ctx.edgeChildTys pid cid :=
    fun pid hc cid => by
    have hne : pid ≠ absId := fun he => hne_waits (he ▸ hc)
    simp [ctx', beq_false_of_ne hne]
  have hrem_mem : ∀ pid ∈ A.waitsOn, ∀ cid outs, ctx'.remAbs pid cid outs = ctx.remAbs pid cid outs :=
    fun pid hc cid outs => by
    have hne : pid ≠ absId := fun he => hne_waits (he ▸ hc)
    simp [ctx', beq_false_of_ne hne]
  have hremShr_mem : ∀ pid ∈ A.waitsOn, ∀ cid, ctx'.remAbsShr pid cid = ctx.remAbsShr pid cid :=
    fun pid hc cid => by
    have hne : pid ≠ absId := fun he => hne_waits (he ▸ hc)
    simp [ctx', beq_false_of_ne hne]
  have hchild_eq : A.childOutSlotData ctx'.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := by
    have hgen : ∀ cids : List AbsId, (∀ pid ∈ cids, pid ∈ A.waitsOn) →
        cids.flatMap (fun pid => (ctx'.edgeChildTys pid A.absId).mapIdx fun i t => (SlotKey.childOut pid A.absId i, t)) =
        cids.flatMap (fun pid => (ctx.edgeChildTys pid A.absId).mapIdx fun i t => (SlotKey.childOut pid A.absId i, t)) := by
      intro cids hsub
      induction cids with
      | nil => rfl
      | cons pid rest ih =>
        simp only [List.flatMap_cons, hchild_mem pid (hsub pid List.mem_cons_self) A.absId,
          ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc))]
    exact hgen A.waitsOn (fun _ h => h)
  have hallIn_eq : A.allInSlotData ctx'.edgeChildTys = A.allInSlotData ctx.edgeChildTys := by
    dsimp only [RegionAbs.allInSlotData]
    rw [hchild_eq]
  have hch_abs_eq : ∀ {cids : List AbsId} {vals : List DataVal},
      (∀ pid ∈ cids, pid ∈ A.waitsOn) →
      absChildOutInputs ctx' A.absId cids vals = absChildOutInputs ctx A.absId cids vals := by
    intro cids vals hsub
    induction cids generalizing vals with
    | nil =>
      cases vals <;> simp [absChildOutInputs]
    | cons pid rest ih =>
      dsimp only [absChildOutInputs]
      rw [hchild_mem pid (hsub pid List.mem_cons_self) A.absId]
      split
      · rw [hrem_mem pid (hsub pid List.mem_cons_self) A.absId,
          ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc))]
      · rfl
  have hchShrIn_eq : ∀ {cids : List AbsId}, (∀ pid ∈ cids, pid ∈ A.waitsOn) →
      absChildOutShrInputs ctx' A.absId cids = absChildOutShrInputs ctx A.absId cids := by
    intro cids hsub
    induction cids with
    | nil => rfl
    | cons pid rest ih =>
      dsimp only [absChildOutShrInputs]
      rw [hremShr_mem pid (hsub pid List.mem_cons_self) A.absId,
        ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc))]
  have hchOut_eq : ∀ {cids : List AbsId} {cvs : List DataVal},
      absChildOutOutputs ctx' A.absId cids cvs = absChildOutOutputs ctx A.absId cids cvs := by
    intro cids cvs
    induction cids generalizing cvs with
    | nil => cases cvs <;> simp [absChildOutOutputs]
    | cons cid rest ih =>
      dsimp only [absChildOutOutputs]
      rw [hchild_self cid]
      split
      · rw [hrem_self cid, ih]
      · rfl
  have hchShrOut_eq : ∀ {cids : List AbsId},
      absChildOutShrOutputs ctx' A.absId cids = absChildOutShrOutputs ctx A.absId cids := by
    intro cids
    induction cids with
    | nil => rfl
    | cons cid rest ih =>
      dsimp only [absChildOutShrOutputs]
      rw [hremShr_self cid, ih]
  have hppShrIn_eq : ∀ {ps : List AbsProj},
      absPendingProjShrInputs γt ctx' ps = absPendingProjShrInputs γt ctx ps := by
    have hpat : ∀ ℓ τ R, pendingProjLoanShrAtom γt ctx' ℓ τ R = pendingProjLoanShrAtom γt ctx ℓ τ R :=
      fun _ _ _ => rfl
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | pendingProjLoans ℓ τ R =>
        dsimp only [absPendingProjShrInputs]; rw [hpat, ih]
      | _ => dsimp only [absPendingProjShrInputs]; exact ih
  have hppIn_eq : ∀ {ps : List AbsProj} {hvs : List DataVal},
      absPendingProjInputs γt ctx' ps hvs = absPendingProjInputs γt ctx ps hvs := by
    have hpat₁ : ∀ ℓ τ R, pendingProjLoanShrAtom γt ctx' ℓ τ R = pendingProjLoanShrAtom γt ctx ℓ τ R :=
      fun _ _ _ => rfl
    have hpat₂ : ∀ ℓ τ R hv, pendingProjLoanAtom γt ctx' ℓ τ R hv = pendingProjLoanAtom γt ctx ℓ τ R hv :=
      fun _ _ _ _ => rfl
    intro ps hvs
    induction ps generalizing hvs with
    | nil => cases hvs <;> simp [absPendingProjInputs]
    | cons p rest ih =>
      cases p with
      | pendingProjLoans ℓ τ R =>
        dsimp only [absPendingProjInputs]
        cases giveBackDataTy? R τ
        · dsimp only; rw [hpat₁, ih]
        · cases hvs
          · rfl
          · dsimp only; rw [hpat₂, ih]
      | _ => dsimp only [absPendingProjInputs]; exact ih
  have hppOut_eq : ∀ {t : List ((SlotKey × DataTy) × DataVal)} {ps : List AbsProj} {hvs : List DataVal},
      absPendingProjOutputs γt M ctx' t ps hvs = absPendingProjOutputs γt M ctx t ps hvs := by
    have hpat₁ : ∀ ℓ τ R, pendingProjBorrowShrAtom γt M ctx' ℓ τ R = pendingProjBorrowShrAtom γt M ctx ℓ τ R :=
      fun _ _ _ => rfl
    have hpat₂ : ∀ ℓ τ R hv1 hv2,
        pendingProjBorrowAtom γt M ctx' ℓ τ R hv1 hv2 = pendingProjBorrowAtom γt M ctx ℓ τ R hv1 hv2 :=
      fun _ _ _ _ _ => rfl
    have hlook_eq : ∀ t ℓ τ, lookupPendingLoanInVal ctx' t ℓ τ = lookupPendingLoanInVal ctx t ℓ τ :=
      fun _ _ _ => rfl
    intro t ps hvs
    induction ps generalizing hvs with
    | nil => cases hvs <;> simp [absPendingProjOutputs]
    | cons p rest ih =>
      cases p with
      | pendingProjBorrows ℓ τ R =>
        dsimp only [absPendingProjOutputs]
        cases giveBackDataTy? R τ
        · dsimp only; rw [hpat₁, ih]
        · cases hvs
          · rfl
          · dsimp only; rw [hlook_eq, hpat₂, ih]
      | _ => dsimp only [absPendingProjOutputs]; exact ih
  have hppShrOut_eq : ∀ {ps : List AbsProj},
      absPendingProjShrOutputs γt M ctx' ps = absPendingProjShrOutputs γt M ctx ps := by
    have hpat : ∀ ℓ τ R, pendingProjBorrowShrAtom γt M ctx' ℓ τ R = pendingProjBorrowShrAtom γt M ctx ℓ τ R :=
      fun _ _ _ => rfl
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      cases p with
      | pendingProjBorrows ℓ τ R =>
        dsimp only [absPendingProjShrOutputs]; rw [hpat, ih]
      | _ => dsimp only [absPendingProjShrOutputs]; exact ih
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · exact .rfl
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %happ, %hex⟩, Hraw, Hpsh, Hpmh, Hres, %hfout, Hboth⟩
  have hexIn_eq : ∀ {t : List ((SlotKey × DataTy) × DataVal)} {xs : List (AbsId × (List DataVal → IProp GF))},
      (∀ p ∈ xs, p.1 ∈ A.waitsOn) →
      extraInsEval ctx' A.absId xs t = extraInsEval ctx A.absId xs t := by
    intro t xs hsub
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      have hp_mem : p.1 ∈ A.waitsOn := hsub p List.mem_cons_self
      dsimp only [extraInsEval, List.foldr_cons]
      have hct : extractChildVals ctx'.edgeChildTys p.1 A.absId t =
          extractChildVals ctx.edgeChildTys p.1 A.absId t := by
        dsimp only [extractChildVals]
        rw [hchild_mem p.1 hp_mem A.absId]
      rw [hct]
      exact congrArg (fun acc => iprop(p.2 (extractChildVals ctx.edgeChildTys p.1 A.absId t) ∗ acc))
        (ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)))
  have hexOut_eq : ∀ {xs : List (AbsId × (List DataVal → IProp GF))} {cvs : List DataVal},
      extraOutsEval ctx' A.absId xs cvs = extraOutsEval ctx A.absId xs cvs := by
    intro xs cvs
    have hsl : ∀ cid, edgeSliceOf ctx' A.absId cid cvs = edgeSliceOf ctx A.absId cid cvs := by
      intro cid
      dsimp only [edgeSliceOf]
      rw [hcons_eq]
      have haux : ∀ cs vs,
          edgeSliceAux ctx'.edgeChildTys A.absId cid cs vs =
          edgeSliceAux ctx.edgeChildTys A.absId cid cs vs := by
        intro cs
        induction cs with
        | nil => intro vs; rfl
        | cons c cs ihc =>
          intro vs
          dsimp only [edgeSliceAux]
          rw [hchild_self c]
          split
          · rfl
          · exact ihc (vs.drop (ctx.edgeChildTys A.absId c).length)
      exact haux (ctx.consumers A.absId) cvs
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      dsimp only [extraOutsEval, List.foldr_cons]
      rw [hsl p.1]
      exact congrArg (fun acc => iprop(p.2 (edgeSliceOf ctx A.absId p.1 cvs) ∗ acc)) ih
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact ⟨hlook, hq, happ, hex⟩
  iframe Hraw Hpsh Hpmh Hres
  isplitl []; · ipureintro; exact hfout
  isplit
  · iintro %hpure_lean %ls_in %hin_p Hreq Hraw' Hpsh' Hpin Hpp Hch HexShrIn
    ihave Hshr : (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ A.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List LLBCSharp.Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q_req ls_in -∗ rawShrTokBag γt rawHeld -∗ projShrHeld -∗
        absProjShrInputs γt S_sym A.projs -∗ absPendingProjShrInputs γt ctx A.projs -∗
        absChildOutShrInputs ctx A.absId A.waitsOn -∗
        extraShrEval extraShrIn ={M}=∗
          ∃ (ls_out : List LLBCSharp.Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            absPendingProjShrOutputs γt M ctx A.projs ∗
            absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) ∗
            extraShrEval extraShrOuts) $$ [Hboth]
    · iapply BI.and_elim_l; iexact Hboth
    rw [hppShrIn_eq, hchShrIn_eq (fun c hc => hc)]
    ihave Hupd := Hshr $$ %hpure_lean %ls_in %hin_p Hreq Hraw' Hpsh' Hpin Hpp Hch HexShrIn
    imod Hupd with ⟨%ls_out, %hls_out, Hbag_out, Hpo, Hppo, HchOut, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    rw [hppShrOut_eq, hcons_eq, hchShrOut_eq]
    iframe Hbag_out Hpo Hppo HchOut HexShrOut
  · iintro %allIns %nestedIns %Φ_fail %Ψ %ls_in %hlen Hwp Hmut_in Hp_in Hpp_in Hch_in
      HchShrIn Hpmh' Hres' HextIn HexShrIn Hreq Hraw' Hpsh' Hpin
    ihave Hfull : (∀ (allIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : List DataVal → IProp GF)
        (ls_in : List LLBCSharp.Loan),
        ⌜allIns.length = (A.allInSlotData ctx.edgeChildTys).length ∧
          ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_fail (v_back allIns) Ψ -∗
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A)
          (allIns.take A.numLoansMut) nestedIns -∗
        absProjMutInputs γt S_sym A.projs
          ((allIns.drop A.numLoansMut).take A.projLoansData.length) -∗
        absPendingProjInputs γt ctx A.projs
          ((allIns.drop A.numInSlots).take A.pendingProjLoansData.length) -∗
        absChildOutInputs ctx A.absId A.waitsOn
          (allIns.drop (A.numInSlots + A.pendingProjLoansData.length)) -∗
        absChildOutShrInputs ctx A.absId A.waitsOn -∗
        projMutHeld -∗ resHeld -∗
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) -∗
        extraShrEval extraShrIn -∗
        shrTokBag γt L S q_req ls_in -∗ rawShrTokBag γt rawHeld -∗
        projShrHeld -∗ absProjShrInputs γt S_sym A.projs ={M}=∗
          ∃ (allOuts : List DataVal) (ls_out : List LLBCSharp.Loan),
            ⌜allOuts.length = A.allOutSlotData.length + (ctx.childTys A.absId).length ∧
              ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ allOuts ∗
            absMutBorrowOutputsNested γt L ctx (regionAbsBorrowMutTys A)
              ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) ∗
            absProjMutOutputs γt S_sym A.projs
              (((allOuts.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut) ∗
            absPendingProjOutputs γt M ctx (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns)
              A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) ∗
            absNestedLoanResiduals ctx (regionAbsLoanMutTys A)
              (allIns.take A.numLoansMut) nestedIns ∗
            absChildOutOutputs ctx A.absId (ctx.consumers A.absId) (allOuts.drop A.allOutSlotData.length) ∗
            absChildOutShrOutputs ctx A.absId (ctx.consumers A.absId) ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym A.projs ∗
            extraOutsEval ctx A.absId extraOuts (allOuts.drop A.allOutSlotData.length) ∗
            extraShrEval extraShrOuts) $$ [Hboth]
    · iapply BI.and_elim_r; iexact Hboth
    rw [hallIn_eq] at hlen ⊢
    rw [hppIn_eq, hch_abs_eq (fun c hc => hc), hchShrIn_eq (fun c hc => hc), hexIn_eq hex]
    ihave Hupd := Hfull $$ %allIns %nestedIns %Φ_fail %Ψ %ls_in %hlen Hwp Hmut_in Hp_in Hpp_in
      Hch_in HchShrIn Hpmh' Hres' HextIn HexShrIn Hreq Hraw' Hpsh' Hpin
    imod Hupd with ⟨%allOuts, %ls_out, %hout_p, HΨ, Hbm, Hpm, Hpp, Hnlr, Hrem, HremShr, Hbag_out, Hpo, HextOut, HexShrOut⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []
    · ipureintro
      rw [hchildTys_self]
      exact hout_p
    have hbm_eq : ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal},
        absMutBorrowOutputsNested (GF := GF) γt L ctx' slots hvs =
          absMutBorrowOutputsNested γt L ctx slots hvs := by
      have hresBor : ctx'.resBor = ctx.resBor := rfl
      intro slots hvs
      induction slots generalizing hvs with
      | nil => cases hvs <;> rfl
      | cons hd rest ih =>
        obtain ⟨ℓ, τ⟩ := hd
        cases hvs with
        | nil => rfl
        | cons hv hvs' =>
          dsimp only [absMutBorrowOutputsNested]
          by_cases hn : isNestedMutSlot τ = Bool.true
          · simp only [hn, ↓reduceIte]; rw [hresBor, ih]
          · simp only [hn, Bool.false_eq_true, ↓reduceIte]; rw [ih]
    have hnlr_eq : ∀ {slots : List (LLBCSharp.Loan × LLBCSharp.Ty)} {hvs : List DataVal}
        {ns : List (LLBC.Val × ShrList)},
        absNestedLoanResiduals ctx' slots hvs ns = absNestedLoanResiduals ctx slots hvs ns := by
      have hresLoan : ∀ ℓ v shr hv, ctx'.resLoan ℓ v shr hv = ctx.resLoan ℓ v shr hv := fun _ _ _ _ => rfl
      intro slots hvs ns
      induction slots generalizing hvs ns with
      | nil => cases hvs <;> cases ns <;> rfl
      | cons hd rest ih =>
        obtain ⟨ℓ, τ⟩ := hd
        cases hvs with
        | nil => rfl
        | cons hv hvs' =>
          dsimp only [absNestedLoanResiduals]
          by_cases hn : isNestedMutSlot τ = Bool.true
          · simp only [hn, ↓reduceIte]
            cases ns with
            | nil => rfl
            | cons p resRest =>
              rcases p with ⟨v_gb, shr_gb⟩
              dsimp only; rw [hresLoan, ih]
          · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact ih
    rw [hbm_eq, hnlr_eq, ← hppOut_eq, hcons_eq, hchOut_eq, hchShrOut_eq, hexOut_eq]
    iframe HΨ Hbm Hpm Hpp Hnlr Hrem HremShr Hbag_out Hpo HextOut HexShrOut

theorem OwnAbsListNested.congr_ctx_fresh {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {absId : AbsId} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hne_all : ∀ B ∈ abs, B.absId ≠ absId ∧ absId ∉ B.waitsOn) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ (rbFreshCtx ctx absId) fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  dsimp only [OwnAbsListNested]
  refine BI.BigSepL.bigSepL_mono fun {k} {B} hk => ?_
  have hB := hne_all B (List.mem_of_getElem? hk)
  exact OwnAbsEntryNested.congr_ctx_fresh hB.1 hB.2

end NestedAbsReborrowPrimitives

/-! ## Section 2: `NestedReorgBaseWF` and `HandoffEdgesWF` Preservation -/

section NestedReborrowWF

theorem rb_abs_map_id_waits_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.waitsOn)) = Ω.abs.map (fun A => (A.absId, A.waitsOn)) := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem rb_abs_map_id_waits_of_rewrite {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb) :
    Ωb.abs.map (fun A => (A.absId, A.waitsOn)) = Ωa.abs.map (fun A => (A.absId, A.waitsOn)) := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact (rb_abs_map_id_waits_of_update hupd).trans ih

theorem rb_abs_map_id_waits_of_rewriteList {splits : List (Loan × Loan)} {Ωa Ωb : State}
    (hrew : RewriteBorrowShrList splits Ωa Ωb) :
    Ωb.abs.map (fun A => (A.absId, A.waitsOn)) = Ωa.abs.map (fun A => (A.absId, A.waitsOn)) := by
  induction hrew with
  | nil => rfl
  | cons hstep _ ih =>
    exact ih.trans (rb_abs_map_id_waits_of_rewrite (rb_rewriteBorrowShr_toRes hstep))

theorem rb_abs_map_id_child_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.edgeOutTys)) = Ω.abs.map (fun A => (A.absId, A.edgeOutTys)) := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem rb_abs_map_id_child_of_rewrite {ℓ₀ ℓ₁ : Loan} {Ωa Ωb : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ωa Ωb) :
    Ωb.abs.map (fun A => (A.absId, A.edgeOutTys)) = Ωa.abs.map (fun A => (A.absId, A.edgeOutTys)) := by
  induction hrew with
  | refl => rfl
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    exact (rb_abs_map_id_child_of_update hupd).trans ih

theorem rb_abs_map_id_child_of_rewriteList {splits : List (Loan × Loan)} {Ωa Ωb : State}
    (hrew : RewriteBorrowShrList splits Ωa Ωb) :
    Ωb.abs.map (fun A => (A.absId, A.edgeOutTys)) = Ωa.abs.map (fun A => (A.absId, A.edgeOutTys)) := by
  induction hrew with
  | nil => rfl
  | cons hstep _ ih =>
    exact ih.trans (rb_abs_map_id_child_of_rewrite (rb_rewriteBorrowShr_toRes hstep))

private theorem rblgRen_borrowMut_ignored_eq {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)}
    {v v' w' : Val} {ℓ : Loan} {τ : Ty}
    (h : RblgRen ℓ₀ ℓ₁ pairs v v' (.borrowMut ℓ (.ignored τ)) w') :
    w' = .borrowMut ℓ (.ignored τ) := by
  cases h with
  | refl => rfl
  | borrowMut _ hsub => cases hsub; rfl

theorem State.WaitsOnWF.of_rblg_pushAbs {Ω_l Ω₃ : State}
    (hwf : Ω_l.WaitsOnWF)
    (hwaits : Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn)))
    {A_new : RegionAbs} (hnew : A_new.waitsOn = []) :
    (Ω₃.pushAbs A_new).WaitsOnWF := by
  have hwf₃ : Ω₃.WaitsOnWF := State.WaitsOnWF.of_abs_waitsOn_preserved hwf
    (fun C' hC' => by
      have hm : (C'.absId, C'.waitsOn) ∈ Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) := by
        rw [← hwaits]; exact List.mem_map_of_mem hC'
      obtain ⟨C, hC, heq⟩ := List.mem_map.mp hm
      exact ⟨C, hC, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩)
    (fun C hC => by
      have hm : (C.absId, C.waitsOn) ∈ Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) := by
        rw [hwaits]; exact List.mem_map_of_mem hC
      obtain ⟨C', hC', heq⟩ := List.mem_map.mp hm
      exact ⟨C', hC', (Prod.mk.inj heq).1⟩)
  exact hwf₃.pushAbs_nil hnew

theorem State.PendingProjWF.of_rblg_pushAbs {Ω_l Ω₃ : State}
    {ℓ₀ ℓ₁ : Loan} {pairs : List (Loan × Loan)} {v v' : Val}
    (hwf : Ω_l.PendingProjWF) (hnd : (Ω_l.abs.map RegionAbs.absId).Nodup)
    (hst : RblgStRen ℓ₀ ℓ₁ pairs v v' Ω_l Ω₃)
    (hlm_prop : ∀ w w', RblgRen ℓ₀ ℓ₁ pairs v v' w w' → ∀ ℓ, w'.containsLoanMut ℓ = w.containsLoanMut ℓ)
    (hprojs : Ω₃.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)))
    (hwaits : Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn)))
    {A_new : RegionAbs} (hnew_projs : A_new.projs = []) :
    (Ω₃.pushAbs A_new).PendingProjWF := by
  have horig : ∀ C ∈ (Ω₃.pushAbs A_new).abs, C ≠ A_new →
      ∃ C₀ ∈ Ω_l.abs, C₀.absId = C.absId ∧ C₀.projs = C.projs ∧ C₀.waitsOn = C.waitsOn := by
    intro C hC hne
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have hm₁ : (C.absId, C.projs) ∈ Ω_l.abs.map (fun A => (A.absId, A.projs)) := by
        rw [← hprojs]; exact List.mem_map_of_mem hC
      obtain ⟨C₀, hC₀, heq₁⟩ := List.mem_map.mp hm₁
      have hm₂ : (C.absId, C.waitsOn) ∈ Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) := by
        rw [← hwaits]; exact List.mem_map_of_mem hC
      obtain ⟨C₁, hC₁, heq₂⟩ := List.mem_map.mp hm₂
      have hid₀ : C₀.absId = C.absId := (Prod.mk.inj heq₁).1
      have hid₁ : C₁.absId = C.absId := (Prod.mk.inj heq₂).1
      have hC₀₁ : C₀ = C₁ := abs_eq_of_nodup_absId hnd hC₀ hC₁ (hid₀.trans hid₁.symm)
      subst hC₀₁
      exact ⟨C₀, hC₀, hid₀, (Prod.mk.inj heq₁).2, (Prod.mk.inj heq₂).2⟩
    · exact absurd rfl hne
  exact {
    loan_ty := fun C hC ℓ τ R hp => by
      by_cases hne : C = A_new
      · subst hne; rw [hnew_projs] at hp; cases hp
      · obtain ⟨C₀, hC₀, _, hpr, _⟩ := horig C hC hne
        exact hwf.loan_ty C₀ hC₀ ℓ τ R (hpr ▸ hp)
    loan_borrow := fun C hC ℓ τ R hp => by
      by_cases hne : C = A_new
      · subst hne; rw [hnew_projs] at hp; cases hp
      · obtain ⟨C₀, hC₀, _, hpr, hw⟩ := horig C hC hne
        obtain ⟨B₀, hB₀, hbm₀, hwaits₀⟩ := hwf.loan_borrow C₀ hC₀ ℓ τ R (hpr ▸ hp)
        obtain ⟨B, hB, hid, hvals⟩ := rblg_forall₂_mem_right hst.abs B₀ hB₀
        obtain ⟨w', hw', hren⟩ := rblg_forall₂_val_mem_right hvals (.borrowMut ℓ (.ignored τ)) hbm₀
        have hweq := rblgRen_borrowMut_ignored_eq hren
        subst hweq
        exact ⟨B, by simp [State.pushAbs, hB], hw', hw ▸ hid.symm ▸ hwaits₀⟩
    borrow_ty := fun C hC ℓ τ R hp => by
      by_cases hne : C = A_new
      · subst hne; rw [hnew_projs] at hp; cases hp
      · obtain ⟨C₀, hC₀, _, hpr, _⟩ := horig C hC hne
        exact hwf.borrow_ty C₀ hC₀ ℓ τ R (hpr ▸ hp)
    borrow_loan := fun C hC ℓ τ R hp => by
      by_cases hne : C = A_new
      · subst hne; rw [hnew_projs] at hp; cases hp
      · obtain ⟨C₀, hC₀, _, hpr, _⟩ := horig C hC hne
        have hcm₀ := hwf.borrow_loan C₀ hC₀ ℓ τ R (hpr ▸ hp)
        have hcm₃ := (hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
          (fun x y hr => hlm_prop x y hr ℓ)).mpr hcm₀
        exact (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsLoanMut ℓ)).mpr (.inl hcm₃)
  }

theorem HandoffEdgesWF.of_rblg_pushAbs {GF : BundledGFunctors} {Ω_l Ω₃ : State}
    {edges : List (HandoffEdge GF)}
    (hedges : HandoffEdgesWF Ω_l edges)
    (hwaits : Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn)))
    {A_new : RegionAbs} :
    HandoffEdgesWF (Ω₃.pushAbs A_new) edges := by
  intro e he
  obtain ⟨⟨P₀, hP₀, hPid₀⟩, ⟨C₀, hC₀, hCid₀, hmem₀⟩⟩ := hedges e he
  have hmP : (P₀.absId, P₀.waitsOn) ∈ Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) := by
    rw [hwaits]; exact List.mem_map_of_mem hP₀
  obtain ⟨P, hP, heqP⟩ := List.mem_map.mp hmP
  have hmC : (C₀.absId, C₀.waitsOn) ∈ Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) := by
    rw [hwaits]; exact List.mem_map_of_mem hC₀
  obtain ⟨C, hC, heqC⟩ := List.mem_map.mp hmC
  exact ⟨⟨P, by simp [State.pushAbs, hP], (Prod.mk.inj heqP).1.trans hPid₀⟩,
    ⟨C, by simp [State.pushAbs, hC], (Prod.mk.inj heqC).1.trans hCid₀,
      (Prod.mk.inj heqC).2 ▸ hmem₀⟩⟩

theorem edgesExtraOuts_fresh_absId {GF : BundledGFunctors} {Ω : State}
    {edges : List (HandoffEdge GF)} (hedges : HandoffEdgesWF Ω edges)
    {absId : AbsId} (hfresh : Ω.FreshAbsId absId) :
    edgesExtraOuts edges absId = [] := by
  dsimp only [edgesExtraOuts]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hc
  obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he
  exact hfresh ⟨P, hP, hPid.trans (beq_iff_eq.mp hc)⟩

theorem edgesExtraIns_fresh_absId {GF : BundledGFunctors} {Ω : State}
    {edges : List (HandoffEdge GF)} (hedges : HandoffEdgesWF Ω edges)
    {absId : AbsId} (hfresh : Ω.FreshAbsId absId) :
    edgesExtraIns edges absId = [] := by
  dsimp only [edgesExtraIns]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hc
  obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he
  exact hfresh ⟨C, hC, hCid.trans (beq_iff_eq.mp hc)⟩

theorem edgesExtraShrOuts_fresh_absId {GF : BundledGFunctors} {Ω : State}
    {edges : List (HandoffEdge GF)} (hedges : HandoffEdgesWF Ω edges)
    {absId : AbsId} (hfresh : Ω.FreshAbsId absId) :
    edgesExtraShrOuts edges absId = [] := by
  dsimp only [edgesExtraShrOuts]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hc
  obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he
  exact hfresh ⟨P, hP, hPid.trans (beq_iff_eq.mp hc)⟩

theorem edgesExtraShrIns_fresh_absId {GF : BundledGFunctors} {Ω : State}
    {edges : List (HandoffEdge GF)} (hedges : HandoffEdgesWF Ω edges)
    {absId : AbsId} (hfresh : Ω.FreshAbsId absId) :
    edgesExtraShrIns edges absId = [] := by
  dsimp only [edgesExtraShrIns]
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e he hc
  obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he
  exact hfresh ⟨C, hC, hCid.trans (beq_iff_eq.mp hc)⟩

private theorem srv_absValNoNestedRef_lift {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v v_k v_f splits) :
    absValNoNestedRef v_k = Bool.true ∧ absValNoNestedRef v_f = Bool.true := by
  induction h <;> simp_all [absValNoNestedRef, absValNoNestedRef_of_isPlainVal]

theorem rblb_nested_wf {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω₂ : State} {ρ ρ' : SemEnv Eff} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {pairs splits : List (Loan × Loan)} {v v_k v_f : Val} {absId : AbsId}
    {regions : List RegionVar} {k_r k_l : ContITree Eff R} {hv_s : DataVal}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hrel : StateRelITree Ω_l
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_k.ty, .loanShr ℓ₁ v_f] }) k_r k_l)
    (hst : RblgStRen ℓ₀ ℓ₀ pairs v v_k Ω_l Ω₂)
    (hpart : SharedReborrowVal Ω_l v v_k v_f splits)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hev_v : EvalValData Ω_l ρ.vars v (some hv_s)) (hbound : SrvBound ρ'.vars v_f hv_s)
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ))
    (hprojs : Ω₂.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)))
    (hwaits : Ω₂.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn))) :
    NestedReorgBaseWF
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_k.ty, .loanShr ℓ₁ v_f] }) ρ' := by
  have hsymv : ∀ σ' τ', valContainsSymWithTy v σ' τ' = Bool.true →
      ∃ hv, ρ.vars.lookup? (.sym σ') = some hv ∧ DataValHasTy hv (eraseTyData τ') := fun σ' τ' h =>
    hwf.symWT σ' τ' (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using h))
  have hfc := srv_symWT_fresh hpart hsymv hev_v hbound
  have hno_sb := srv_no_symB hpart
  have hmut := srv_activeMutData_nil hpart
  have hty_vk := hpart.ty_eq.1
  have hproj₂ : StateProjWF Ω₂ :=
    hst.stateProjWF hwf.wf.allUniqueAbs hwf.projWF hprojs hty_vk
      hno_sb.1 hno_sb.2.1 hmut.1 hmut.2.2.1 hmut.2.1 hmut.2.2.2.1
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_k.ty, .loanShr ℓ₁ v_f] }
  have hproj_new : StateProjWF (Ω₂.pushAbs A_new) := by
    refine hproj₂.pushAbs_empty_projs rfl ?_ ?_ ?_
    · simp [A_new, RegionAbs.inSlotData, RegionAbs.loansMutData, Val.activeLoansMutData, hmut.2.2.2.2.1]
    · simp [A_new, RegionAbs.outSlotData, RegionAbs.borrowsMutData, Val.activeBorrowsMutData, hmut.2.2.2.2.2]
    · intro w hw σ
      simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · simpa [valContainsSymB] using hno_sb.2.2 σ
  refine {
    wf := ⟨hrel.preserves_allUniqueAbs hwf.wf.allUniqueAbs,
      hrel.preserves_noMixedLoans hwf.wf.noMixedLoans,
      hrel.preserves_uniqueSym hwf.wf.uniqueSym,
      hrel.preserves_uniqueLoanMut hwf.wf.uniqueLoanMut,
      hrel.preserves_uniqueBorrowMut hwf.wf.uniqueBorrowMut,
      hrel.preserves_noStackedLoanShr hwf.wf.noStackedLoanShr,
      hrel.preserves_envIsEnvVal hwf.wf.envIsEnvVal,
      hrel.preserves_sharedLoansTyped hwf.wf.allUniqueAbs hwf.wf.sharedLoansTyped⟩
    uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
    loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
    envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
    sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
      hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
    symWT := fun σ τ hc => ?_
    projWF := hproj_new
    waitsOnWF := State.WaitsOnWF.of_rblg_pushAbs hwf.waitsOnWF hwaits rfl
    pendingProjWF := State.PendingProjWF.of_rblg_pushAbs hwf.pendingProjWF hwf.wf.allUniqueAbs hst
      (fun _ _ hr => (RblgRen.props_keep hpart hr).2.1) hprojs hwaits rfl
    pendingProjSlotWF := hrel.preserves_pendingProjSlotWF hwf.wf.allUniqueAbs
      hwf.waitsOnWF hwf.pendingProjWF hwf.wf.uniqueBorrowMut hwf.pendingProjSlotWF
    absNoNestedRef := fun B hB w hw => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
        obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
        rw [(RblgRen.props_keep hpart hr).2.2.2.2.2.2.1]
        exact hwf.absNoNestedRef B₀ hB₀ w₀ hw₀
      · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact (srv_absValNoNestedRef_lift hpart).2
    staticRegionsWF := hrel.preserves_staticRegionsWF hwf.staticRegionsWF
  }
  rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, w, hw, hws⟩
  · obtain ⟨w₀, hg₀, hr⟩ := hst.env_bwd (show Ω₂ id = some w from hg)
    rcases rblg_ren_valContainsSymWithTy hr σ τ hw with hw₀ | hwk
    · have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (.inl ⟨id, w₀, hg₀, containsSym_of_valContainsSymWithTy hw₀⟩)
      change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
      rw [hρ σ hnf]; exact hwf.symWT σ τ (.inl ⟨id, w₀, hg₀, hw₀⟩)
    · have hwv := srv_keep_valContainsSymWithTy hpart σ τ hwk
      have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (EnvStateITree.containsSym_of_lookup hlook (containsSym_of_valContainsSymWithTy hwv))
      change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
      rw [hρ σ hnf]; exact hsymv σ τ hwv
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | hB
    · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
      obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
      rcases rblg_ren_valContainsSymWithTy hr σ τ hws with hws₀ | hwk
      · have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
          hf (.inr ⟨B₀, hB₀, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨w₀, hw₀, containsSym_of_valContainsSymWithTy hws₀⟩⟩)
        change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
        rw [hρ σ hnf]; exact hwf.symWT σ τ (.inr ⟨B₀, hB₀, w₀, hw₀, hws₀⟩)
      · have hwv := srv_keep_valContainsSymWithTy hpart σ τ hwk
        have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (EnvStateITree.containsSym_of_lookup hlook (containsSym_of_valContainsSymWithTy hwv))
        change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
        rw [hρ σ hnf]; exact hsymv σ τ hwv
    · subst B
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
      rcases hw with rfl | rfl
      · simp [valContainsSymWithTy] at hws
      · exact hfc σ τ (by simpa [valContainsSymWithTy] using hws)

theorem rblg_nested_wf {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω₂ : State} {ρ ρ' : SemEnv Eff} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {pairs splits : List (Loan × Loan)} {v v_k v_f : Val} {absId : AbsId}
    {regions : List RegionVar} {k_r k_l : ContITree Eff R} {hv_s : DataVal}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hrel : StateRelITree Ω_l
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f.ty, .loanShr ℓ₀ v_k] }) k_r k_l)
    (hst : RblgStRen ℓ₀ ℓ₁ pairs v v_f Ω_l Ω₂)
    (hpart : SharedReborrowVal Ω_l v v_k v_f splits)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hev_v : EvalValData Ω_l ρ.vars v (some hv_s)) (hbound : SrvBound ρ'.vars v_f hv_s)
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ))
    (hprojs : Ω₂.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)))
    (hwaits : Ω₂.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn))) :
    NestedReorgBaseWF
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f.ty, .loanShr ℓ₀ v_k] }) ρ' := by
  have hsymv : ∀ σ' τ', valContainsSymWithTy v σ' τ' = Bool.true →
      ∃ hv, ρ.vars.lookup? (.sym σ') = some hv ∧ DataValHasTy hv (eraseTyData τ') := fun σ' τ' h =>
    hwf.symWT σ' τ' (stateContainsSymWithTy_of_lookup hlook (by simpa [valContainsSymWithTy] using h))
  have hfc := srv_symWT_fresh hpart hsymv hev_v hbound
  have hno_sb := srv_no_symB hpart
  have hmut := srv_activeMutData_nil hpart
  have hty_vf := hpart.ty_eq.2
  have hproj₂ : StateProjWF Ω₂ :=
    hst.stateProjWF hwf.wf.allUniqueAbs hwf.projWF hprojs hty_vf
      hno_sb.1 hno_sb.2.2 hmut.1 hmut.2.2.2.2.1 hmut.2.1 hmut.2.2.2.2.2
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_f.ty, .loanShr ℓ₀ v_k] }
  have hproj_new : StateProjWF (Ω₂.pushAbs A_new) := by
    refine hproj₂.pushAbs_empty_projs rfl ?_ ?_ ?_
    · simp [A_new, RegionAbs.inSlotData, RegionAbs.loansMutData, Val.activeLoansMutData, hmut.2.2.1]
    · simp [A_new, RegionAbs.outSlotData, RegionAbs.borrowsMutData, Val.activeBorrowsMutData, hmut.2.2.2.1]
    · intro w hw σ
      simp only [A_new, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · simpa [valContainsSymB] using hno_sb.2.1 σ
  refine {
    wf := ⟨hrel.preserves_allUniqueAbs hwf.wf.allUniqueAbs,
      hrel.preserves_noMixedLoans hwf.wf.noMixedLoans,
      hrel.preserves_uniqueSym hwf.wf.uniqueSym,
      hrel.preserves_uniqueLoanMut hwf.wf.uniqueLoanMut,
      hrel.preserves_uniqueBorrowMut hwf.wf.uniqueBorrowMut,
      hrel.preserves_noStackedLoanShr hwf.wf.noStackedLoanShr,
      hrel.preserves_envIsEnvVal hwf.wf.envIsEnvVal,
      hrel.preserves_sharedLoansTyped hwf.wf.allUniqueAbs hwf.wf.sharedLoansTyped⟩
    uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
    loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
    envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
    sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
      hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
    symWT := fun σ τ hc => ?_
    projWF := hproj_new
    waitsOnWF := State.WaitsOnWF.of_rblg_pushAbs hwf.waitsOnWF hwaits rfl
    pendingProjWF := State.PendingProjWF.of_rblg_pushAbs hwf.pendingProjWF hwf.wf.allUniqueAbs hst
      (fun _ _ hr => (RblgRen.props hpart hr).2.1) hprojs hwaits rfl
    pendingProjSlotWF := hrel.preserves_pendingProjSlotWF hwf.wf.allUniqueAbs
      hwf.waitsOnWF hwf.pendingProjWF hwf.wf.uniqueBorrowMut hwf.pendingProjSlotWF
    absNoNestedRef := fun B hB w hw => by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
        obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
        rw [(RblgRen.props hpart hr).2.2.2.2.2.2.1]
        exact hwf.absNoNestedRef B₀ hB₀ w₀ hw₀
      · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact (srv_absValNoNestedRef_lift hpart).1
    staticRegionsWF := hrel.preserves_staticRegionsWF hwf.staticRegionsWF
  }
  rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, w, hw, hws⟩
  · obtain ⟨w₀, hg₀, hr⟩ := hst.env_bwd (show Ω₂ id = some w from hg)
    rcases rblg_ren_valContainsSymWithTy hr σ τ hw with hw₀ | hwf'
    · have hnf : ¬ Ω_l.FreshSym σ := fun hf => hf (.inl ⟨id, w₀, hg₀, containsSym_of_valContainsSymWithTy hw₀⟩)
      change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
      rw [hρ σ hnf]; exact hwf.symWT σ τ (.inl ⟨id, w₀, hg₀, hw₀⟩)
    · exact hfc σ τ hwf'
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | hB
    · obtain ⟨B₀, hB₀, _, hvals⟩ := rblg_forall₂_mem_left hst.abs B hB
      obtain ⟨w₀, hw₀, hr⟩ := rblg_forall₂_val_mem_left hvals w hw
      rcases rblg_ren_valContainsSymWithTy hr σ τ hws with hws₀ | hwf'
      · have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
          hf (.inr ⟨B₀, hB₀, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨w₀, hw₀, containsSym_of_valContainsSymWithTy hws₀⟩⟩)
        change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
        rw [hρ σ hnf]; exact hwf.symWT σ τ (.inr ⟨B₀, hB₀, w₀, hw₀, hws₀⟩)
      · exact hfc σ τ hwf'
    · subst B
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
      rcases hw with rfl | rfl
      · simp [valContainsSymWithTy] at hws
      · have hws' : valContainsSymWithTy v σ τ = Bool.true :=
          srv_keep_valContainsSymWithTy hpart σ τ (by simpa [valContainsSymWithTy] using hws)
        have hnf : ¬ Ω_l.FreshSym σ := fun hf =>
          hf (EnvStateITree.containsSym_of_lookup hlook (containsSym_of_valContainsSymWithTy hws'))
        change ∃ hv, ρ'.vars.lookup? (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)
        rw [hρ σ hnf]; exact hsymv σ τ hws'

end NestedReborrowWF

/-! ## Section 3: Nested Abstraction-Node Update & Stage-2 Rebalancing -/

section NestedNodeRebalance

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem rblb_abs_node_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF} {FR FO : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {ℓ₀ : Loan}
    {Ω Ω' Ω_s : State} {h : Hole} {v v_k v_f : Val} {a₀ : PL.Addr}
    {u_s : LLBC.Val} {hv_s : DataVal} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hm_f : ValMatchesLLBCShr L S ρ.vars v_f u_s hv_s S_sym)
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some (.loanShr ℓ₀ v))
    (hupd : Ω.update h (.loanShr ℓ₀ v_k) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hℓ₀v : ℓ₀ ∉ v.allLoansShr)
    (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hmoved : ∀ ℓ ∈ v_f.allLoansShr, ¬ Ω'.containsLoanShr ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx FR FO Ω.abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      ∃ FR', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ B ∈ Ω'.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₀ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
                FR' B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₀ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR' B.absId ℓ₀ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR B₀.absId ℓ' else none) v_f)))))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR' FO Ω'.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  subst hΩ'
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  have hlm_v := (SharedReborrowVal.noMut hpart).1
  have hbm_v := (SharedReborrowVal.noMut hpart).2.1
  have hlm_k := (SharedReborrowVal.noMut hpart).2.2.1
  have hbm_k := (SharedReborrowVal.noMut hpart).2.2.2.1
  have hty := (SharedReborrowVal.ty_eq hpart).1
  obtain ⟨_, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hcover := srv_loans_cover hpart
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₀ v_k)
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by simp [activeLoanMutTys, hlm_v, hlm_k]))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by simp [activeBorrowMutTys, hbm_v, hbm_k])
        (by simp [Val.ty, hty]))
  have hbshr : ∀ ℓ, B'.containsTopBorrowShrRes ℓ = B.containsTopBorrowShrRes ℓ := fun ℓ =>
    list_set_any_eq _ hidx (val_containsTopBorrowShrRes_of_update hvl hvu rfl)
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hB'₀ : B'.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr])⟩
  have hB₀ : B.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr])⟩
  have hkeep : ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ → ℓ ∉ v_f.allLoansShr →
      B'.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h0 hf
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    by_cases hji : j = idx
    · subst hji; rw [hidx] at hj; cases hj
      refine List.any_eq_true.mpr ⟨v_r', hmem_set, ?_⟩
      cases hw : (Val.loanShr ℓ₀ v).containsLoanShr ℓ with
      | false => exact val_containsLoanShr_update_keep hvl hvu hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h0
        · rcases hcover ℓ hw with hk' | hf'
          · exact rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr, hk'])
          · exact absurd (Val.mem_allLoansShr_iff.mpr hf') hf
    · refine List.any_eq_true.mpr ⟨z, List.mem_of_getElem? (i := j) ?_, hzc⟩
      simp only [B', List.getElem?_set_ne (Ne.symm hji)]; exact hj
  have hsub' : ∀ ℓ, B'.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ →
      B.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd := by
    intro ℓ hc h0
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
    · exact .inl (List.any_eq_true.mpr ⟨z, hz, hzc⟩)
    · rw [hz_eq] at hzc
      cases hw : (Val.loanShr ℓ₀ v_k).containsLoanShr ℓ with
      | false =>
        have hback : v_r'.update (holeToValHole h) (.loanShr ℓ₀ v) = some v_r := by
          rw [Val.update_idem hvu]; exact Val.update_self_of_lookup hvl
        exact .inl (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
          val_containsLoanShr_update_keep hlk'' hback hzc hw⟩)
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h0
        · rcases hk_loans ℓ hw with hv' | hsp'
          · exact .inl (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
              rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hv'])⟩)
          · exact .inr hsp'
  have hB'mem : B' ∈ (Ω.updateAbsVals absId (B.vals.set idx v_r')).abs := by
    simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B', hBid]⟩
  have hf_notB' : ∀ ℓ ∈ v_f.allLoansShr, B'.containsLoanShr ℓ = Bool.false := fun ℓ hf => by
    cases hc : B'.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd (.inr ⟨B', hB'mem, hc⟩) (hmoved ℓ hf)
  obtain ⟨hskf, hskk⟩ := SharedReborrowVal.shrSkel hpart hnd_sp hdisj_sp
  have hnb_f := (SharedReborrowVal.noBorrowMutVal hpart).2.2
  have hf_nd : v_f.allLoansShr.Nodup := (srv_images_nodup hpart hnd_v hnd_sp hdisj_sp).2
  have hℓ₀f : ℓ₀ ∉ v_f.allLoansShr := fun hm =>
    (hf_loans ℓ₀ (Val.mem_allLoansShr_iff.mp hm)).elim hℓ₀v hℓ₀sp
  have hrel_nodes : ∀ ℓ p, valShrNodes v_f ℓ p → NestedShrTriple B.vals ℓ₀ p (splitRen splits ℓ) := fun ℓ p hn =>
    ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ (.inl ⟨rfl, hskf.1 ℓ p hn⟩)⟩
  iintro ⟨#Haddr, Habs⟩
  icases (rblg_abs_req_dom_nested (GF := GF) (M := M)) $$ Habs with ⟨Habs, %hdom_all⟩
  icases (OwnAbsListNested.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntryNested.extract_dom $$ HB with ⟨HB, %⟨hdomq, _⟩⟩
  icases OwnAbsEntryNested.extract_static $$ HB with ⟨HB, %hstatB⟩
  icases OwnAbsEntryNested.addrAgree $$ HB with ⟨#Hag, HB⟩
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L) (S := S) (R := NestedShrTriple B.vals)
      hS₀) $$ [Hag Haddr]
  · iframe Hag Haddr
  ihave #HN := (NodesAddrAgree.transfer (GF := GF) (L := L) (L' := L) (a := a₀) (u := u_s)
      (N := fun ℓ p => NestedShrTriple B.vals ℓ₀ p ℓ) (N' := valShrNodes v_f)
      fun ℓ' p hn => ⟨splitRen splits ℓ', hrel_nodes ℓ' p hn, (rblg_L_origSplit hLs ℓ').symm⟩) $$ HN0
  let Mr : FracMap := fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR B.absId ℓ' else none
  let qr' : FracMap := fun ℓ => if ℓ = ℓ₀ then optQpAdd (FR B.absId ℓ₀) (nfracToOpt (embedLoans Mr v_f))
    else if ℓ ∈ v_f.allLoansShr then none else FR B.absId ℓ
  have hlshr' : ∀ ℓ, (qr' ℓ).isSome = Bool.true → B'.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h0 : ℓ = ℓ₀
    · subst h0; exact hB'₀
    · by_cases hf : ℓ ∈ v_f.allLoansShr
      · simp [qr', h0, hf] at hs
      · simp only [qr', h0, hf, ↓reduceIte] at hs; exact hkeep ℓ (hdomq ℓ hs) h0 hf
  ihave Hconv := rblb_abs_conv (GF := GF) (γt := γt) (E := M) (ρ := ρ.vars) hS₀ hnb_f hm_f hf_nd hℓ₀f
    (g := FR B.absId) (g' := qr') (M := Mr) (fun ℓ => rfl) (by simp [qr'])
    (fun ℓ hf => by have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀f (he ▸ hf); simp [qr', h0, hf])
    (fun ℓ h0 hf => by simp [qr', h0, hf]) $$ [Haddr HN]
  · iframe Haddr HN
  have hvr_sp : ∀ ℓ, v_r.containsLoanShr ℓ = Bool.true → splitRen splits ℓ = ℓ := fun ℓ hc =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact hfr_sp p hp (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
        (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
  have hren0 : splitRen splits ℓ₀ = ℓ₀ := origSplit_eq_self_of_not_mem hℓ₀sp
  have hren : ShrSkelLeR (splitRen splits) v_r' v_r := by
    refine ShrSkelLeR.of_update hvr_sp hvl hvu ⟨fun ℓ p hn => ?_, fun ℓs p ℓ hT => ?_⟩
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · rw [hren0]; exact .inl ⟨rfl, rfl⟩
      · exact .inr (hskk.1 ℓ p hn)
    · rcases hT with ⟨rfl, hn⟩ | hT
      · rw [hren0]; exact .inl ⟨rfl, hskk.1 ℓ p hn⟩
      · exact .inr (hskk.2 ℓs p ℓ hT)
  have hLr : ∀ x, L (splitRen splits x) = L x := rblg_L_origSplit hLs
  have hSr : ∀ x, S (splitRen splits x) = S x := rblg_L_origSplit hSs
  ihave HB' := (OwnAbsEntryNested.precompose_req (A := B) (A' := B') (q_req' := qr') rfl hmut hbor hbshr hlshr'
    (htrip := fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
      · exact ⟨ℓs, ℓ, ⟨z, hz, hT⟩, rfl, rfl, rfl⟩
      · rw [hz_eq] at hT
        exact ⟨_, _, ⟨v_r, List.mem_of_getElem? hidx, hren.2 ℓs p ℓ hT⟩,
          (hLr ℓs).symm, (hLr ℓ).symm, (hSr ℓs).symm⟩)
    (hstatic := fun hs => by
      refine ⟨staticWF_set_loanShr_of_srv hidx hvl hvu (fun hp => by
          have ⟨ho, hk, _⟩ := hpart.isStaticShrPayload_of_isStaticShrPayload hp
          exact ⟨fun h => (ho h).1, hk⟩) (hstatB hs).1, fun hq ℓ => ?_⟩
      have hMr : embedLoans Mr v_f = 0 :=
        embedLoans_eq_zero fun ℓ' _ => by
          dsimp only [Mr]
          split
          · exact hq ℓ'
          · rfl
      dsimp only [qr']
      split
      · simp [hq ℓ₀, hMr, optQpAdd]
      · split
        · rfl
        · exact hq ℓ))
    $$ Hconv HB
  iexists (fun a => if a == B.absId then qr' else FR a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC, ← hBid]
    · intro C hC ℓ hcl
      simp only [State.updateAbsVals, List.mem_map] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      by_cases hCB : C₀.absId = B.absId
      · have hC₀B : C₀ = B := abs_eq_of_nodup_absId hnd hC₀ hB hCB
        subst hC₀B
        simp only [hBid, beq_self_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, hBid, ?_⟩
        by_cases h0 : ℓ = ℓ₀
        · subst h0; exact .inr ⟨rfl, hB₀, hdomq, by simp [qr', Mr]⟩
        · have hf : ℓ ∉ v_f.allLoansShr := fun hf => by
            rw [← hBid] at hcl; rw [hf_notB' ℓ hf] at hcl; cases hcl
          exact .inl ⟨h0, hsub' ℓ (by rw [← hBid] at hcl; exact hcl) h0, by simp [qr', h0, hf]⟩
      · have hne' : C₀.absId ≠ B.absId := hCB
        have hne_id : C₀.absId ≠ absId := fun he => hne' (he.trans hBid.symm)
        simp only [beq_false_of_ne hne', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, ?_⟩
        by_cases h0 : ℓ = ℓ₀
        · subst h0
          have hC₀_mem : C₀ ∈ (Ω.updateAbsVals absId (B.vals.set idx v_r')).abs := by
            simp only [State.updateAbsVals, List.mem_map]
            exact ⟨C₀, hC₀, by simp [beq_false_of_ne hne_id]⟩
          have hzero : embedLoans (fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR C₀.absId ℓ' else none) v_f = 0 :=
            embedLoans_eq_zero fun ℓ' hc' => by
              have hf' : ℓ' ∈ v_f.allLoansShr := Val.mem_allLoansShr_iff.mpr hc'
              simp only [hf', ↓reduceIte]
              cases hfr : FR C₀.absId ℓ' with
              | none => rfl
              | some _ =>
                have hcc := hdom_all C₀ hC₀ ℓ' (by simp [hfr])
                exact absurd (.inr ⟨C₀, hC₀_mem, hcc⟩) (hmoved ℓ' hf')
          exact .inr ⟨rfl, hcl, hdom_all C₀ hC₀, by rw [hzero]; simp [nfracToOpt, optQpAdd_none_right]⟩
        · exact .inl ⟨h0, .inl hcl, rfl⟩
  · isplitl []
    · iapply (TriplesAddrAgree.mono (R := NestedShrTriple B.vals) (R' := valShrTriples (.loanShr ℓ₀ v))
        fun _ _ _ ht => ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ ht⟩)
      iexact Hag
    · rw [← hBid]; dsimp only [State.updateAbsVals]
      iapply (OwnAbsListNested.updateAbsVals hnd hB).mpr
      isplitl [HB']
      · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
      · iapply (OwnAbsListNested.congr_fracs (fracsReq := FR)
          (fracsReq' := fun a => if a == B.absId then qr' else FR a)
          (fun C hC => by simp [beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hC).2)])
          (fun _ _ => rfl))
        iexact Hrest

theorem rblb_node_update_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {FE LE : Ident → FracMap} {FR FO : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {ℓ₀ : Loan}
    {Ω Ω₁ Ω_s : State} {h : Hole} {v v_k v_f : Val} {u_s : LLBC.Val} {hv_s : DataVal} {a₀ : PL.Addr}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hm_f : ValMatchesLLBCShr L S ρ.vars v_f u_s hv_s S_sym)
    (hlook : Ω.lookup h = some (.loanShr ℓ₀ v)) (hupd : Ω.update h (.loanShr ℓ₀ v_k) = some Ω₁)
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hu : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω) (Gf : FracMap)
    (hGf_sp : ∀ ℓ, ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd → Gf ℓ = none)
    (hGf_e : ∀ ℓ ∈ v_f.allLoansShr, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
      (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) → foldEnvFrac Ω.env LE ℓ = Gf ℓ) :
    (L ℓ₀ ↦addr a₀) ∗
      ([∗map] id ↦ w ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE LE id w) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx FR FO Ω.abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf -∗
    LLBC.Iris.LUpd γt M iprop(
      ∃ LE₁ FR₁, ⌜Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ ℓ, (∃ id w, Ω₁ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
            (ℓ ≠ ℓ₀ ∧ ℓ ∉ splits.map Prod.snd ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE ℓ) ∨
            (ℓ = ℓ₀ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ₀ = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ₀ =
                optQpAdd (foldEnvFrac Ω.env LE ℓ₀) (nfracToOpt (embedLoans Gf v_f))) ∨
            (ℓ ∈ splits.map Prod.snd ∧
              (∃ id w, Ω id = some w ∧ w.containsLoanShr (splitRen splits ℓ) = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))) ∧
          (∀ B ∈ Ω₁.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₀ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
                FR₁ B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₀ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR₁ B.absId ℓ₀ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR B₀.absId ℓ' else none) v_f))))) ∧
          (h.insideAbs = Bool.false → ∃ id_r v_r' vh, Ω₁ id_r = some v_r' ∧
            v_r'.lookup vh = some (.loanShr ℓ₀ v_k) ∧ FR₁ = FR ∧
            ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true →
              LE₁ id_r ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        ([∗map] id ↦ w ∈ Ω₁.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap FE LE₁ id w) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR₁ FO Ω₁.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf) := by
  have huniq : h.UniqueAbsIn Ω := State.AllUniqueAbs.uniqueAbsIn hnd h
  obtain ⟨hsp_char, hk_v, hf_v, -⟩ := srv_loansShr_characterization hpart
  have hdisj := srv_loans_disjoint hpart hnd_v hnd_sp hdisj_sp
  have hdisj' : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → v_k.containsLoanShr ℓ = Bool.false := fun ℓ hf => by
    cases hk : v_k.containsLoanShr ℓ
    · rfl
    · exact absurd hf (by rw [hdisj ℓ hk]; simp)
  have hfr_sp' : ∀ ℓ, ℓ ∈ splits.map Prod.snd → ¬ Ω.containsLoan ℓ := fun ℓ hm hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hfr_sp p hp hc
  have hsrc : ∀ ℓ, ℓ ∈ splits.map Prod.snd → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    rw [show splitRen splits p.2 = p.1 from origSplit_eq_of_mem hnd_sp hp]; exact (hsp_char p hp).1
  have hren_v : ∀ ℓ, ℓ ∈ v.allLoansShr → splitRen splits ℓ = ℓ := fun ℓ hm =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
  have hvk₀ : v_k.containsLoanShr ℓ₀ = Bool.false := by
    cases hc : v_k.containsLoanShr ℓ₀
    · rfl
    · exact False.elim ((hk_v ℓ₀ hc).elim hℓ₀v hℓ₀sp)
  have hpos : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hz_vk : ∀ ℓ, ℓ ≠ ℓ₀ → v_k.containsLoanShr ℓ = Bool.false → (Val.loanShr ℓ₀ v_k).countLoanShr ℓ = 0 :=
    fun ℓ hne0 hnk => by
      have : ¬ 1 ≤ v_k.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnk; cases hnk
      simp only [Val.countLoanShr, beq_false_of_ne hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hmoved : ∀ ℓ ∈ v.allLoansShr, v_k.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnk => rblg_zero_of_update (hu ℓ) hlook hupd huniq (hpos ℓ hm)
      (hz_vk ℓ (fun he => hℓ₀v (he ▸ hm)) hnk)
  have hmoved_sp : ∀ ℓ ∈ splits.map Prod.snd, v_k.containsLoanShr ℓ = Bool.false →
      ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm hnk => by
    have hz : IsZeroOf (Val.countLoanShr ℓ) Ω := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfr_sp' ℓ hm (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hz hlook
      hupd huniq ?_)
    rw [hz_vk ℓ (fun he => hℓ₀sp (he ▸ hm)) hnk]; exact Nat.zero_le _
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id_r, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ₁
    have hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => (hu ℓ).1 id_r v_r hget
    obtain ⟨-, hcnt'⟩ := rblg_node_counts hvl hcnt
    obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₀ v_k)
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
    have hfresh_cls : ∀ ℓ ∈ splits.map Prod.snd, ∀ id w, Ω id = some w →
        w.containsLoanShr ℓ = Bool.false := fun ℓ hm id w hg => by
      cases hc : w.containsLoanShr ℓ
      · rfl
      · exact absurd (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩) (hfr_sp' ℓ hm)
    iintro ⟨#Haddr, Henv, Habs⟩
    icases (rblg_env_loanFrac_dom (GF := GF) (env := Ω.env)) $$ Henv with ⟨Henv, %hdom⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    ihave Hres := (rblb_entry_node (GF := GF) (γt := γt) (E := M) hLs hSs hpart hnd_v hnd_sp hdisj_sp hS₀
      hvl hvu hcnt (LE id_r) (fun _ _ => rfl)) $$ Hid
    unfold LLBC.Iris.LUpd
    iintro Hth
    imod Hres $$ Hth with ⟨Hth, Hres⟩
    icases Hres with ⟨%q, %c, %fl', %a₀', ⟨%hLE₀, %hfl', %hc, %hc_o⟩, _, #Hag, Hid'⟩
    let new : FracMap := FracMap.add (FracMap.add (FracMap.single ℓ₀
      (q.addNFrac (embedLoans (movedOnly v_k splits (LE id_r)) v_f)).toShrFrac) fl') c
    ihave Henv₁ : [∗map] id ↦ w ∈ (Ω.set id_r v_r').env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE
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
    have hR : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) →
        foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ = none := fun ℓ hℓ =>
      foldEnvFrac_eq_none_of_forall fun id w hg => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg; split at hg
        · cases hg
        · rename_i hne_id
          have hne' : id ≠ id_r := fun he => hne_id (by subst he; rfl)
          have hd := hdom id w hg ℓ
          have hwc : w.containsLoanShr ℓ = Bool.false := by
            rcases hℓ with h0 | hm | hs
            · exact hother ℓ (.inl h0) id w hne' hg
            · exact hother ℓ (.inr hm) id w hne' hg
            · exact hfresh_cls ℓ hs id w hg
          rw [hwc] at hd
          cases hl : LE id ℓ
          · rfl
          · rw [hl] at hd; cases hd
    have hLEr_fresh : ∀ ℓ ∈ splits.map Prod.snd, LE id_r ℓ = none := fun ℓ hm => by
      have hd := hdom id_r v_r hget ℓ
      rw [hfresh_cls ℓ hm id_r v_r hget] at hd
      cases hl : LE id_r ℓ
      · rfl
      · rw [hl] at hd; cases hd
    have hc_0 : c ℓ₀ = none := by
      cases hcl : c ℓ₀ with
      | none => rfl
      | some _ => exact absurd (hc ℓ₀ (by simp [hcl])) (hcnt' ℓ₀ (.inl rfl))
    have hc_none : ∀ ℓ, (ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) → c ℓ = none := fun ℓ hℓ => by
      rcases hℓ with hm | hs
      · cases hcl : c ℓ with
        | none => rfl
        | some _ => exact absurd (hc ℓ (by simp [hcl])) (hcnt' ℓ (.inr hm))
      · have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀sp (he ▸ hs)
        have hnv : ℓ ∉ v.allLoansShr := fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
        rw [← hc_o ℓ h0 hnv]; exact hLEr_fresh ℓ hs
    have hfoldv : ∀ ℓ ∈ v.allLoansShr, foldEnvFrac Ω.env LE ℓ = LE id_r ℓ := fun ℓ hm => by
      rw [hdel, FracMap.add_apply, hR ℓ (.inr (.inl hm)), optQpAdd_none_right]
    have hD : embedLoans (movedOnly v_k splits (LE id_r)) v_f = embedLoans Gf v_f :=
      embedLoans_congr fun ℓ hf => by
        by_cases hsp : ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
        · rw [hGf_sp ℓ hsp]
          have hc' : v_k.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.fst ∨
              ℓ ∈ splits.map Prod.snd := .inr hsp
          simp only [movedOnly, hc', ↓reduceIte]
        · have hf1 : ℓ ∉ splits.map Prod.fst := fun h' => hsp (.inl h')
          have hs1 : ℓ ∉ splits.map Prod.snd := fun h' => hsp (.inr h')
          have hm : ℓ ∈ v.allLoansShr := (hf_v ℓ hf).resolve_right hs1
          simp only [movedOnly, hdisj' ℓ hf, hf1, hs1, Bool.false_eq_true, _root_.or_false, ↓reduceIte]
          rw [← hGf_e ℓ (Val.mem_allLoansShr_iff.mpr hf) hf1 hs1 ⟨id_r, v_r, hget, hr_cont ℓ (.inr hm)⟩,
            hfoldv ℓ hm]
    have hfold₁ : ∀ ℓ, foldEnvFrac (Ω.set id_r v_r').env (fun id' => if id' == id_r then new else LE id') ℓ =
        optQpAdd (new ℓ) (foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ) :=
      fun ℓ => by dsimp only [State.set]; rw [hset]; rfl
    have hnew_vk : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → new ℓ = LE id_r (splitRen splits ℓ) := fun ℓ hck => by
      have h0 : ℓ ≠ ℓ₀ := fun he => by rw [he, hvk₀] at hck; cases hck
      simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h0, ↓reduceIte, optQpAdd_none_left,
        hfl', hck, hc_none ℓ (hk_v ℓ hck), optQpAdd_none_right]
    have hsk : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hck =>
      (hk_v ℓ hck).elim (fun hm => (hren_v ℓ hm).symm ▸ hm) (hsrc ℓ)
    imodintro
    iframe Hth
    iexists (fun id' => if id' == id_r then new else LE id'), FR
    isplitl []
    · ipureintro
      refine ⟨rfl, fun ℓ ⟨id, w, hg, hcw⟩ => ?_, fun B hB ℓ hcl => ?_, fun _ => ?_⟩
      · have hcl₁ : (Ω.set id_r v_r').containsLoanShr ℓ := .inl ⟨id, w, hg, hcw⟩
        have hsrc_id : (id = id_r ∧ w = v_r') ∨ (id ≠ id_r ∧ Ω id = some w) := by
          by_cases hid : id = id_r
          · subst hid; rw [State.set_self] at hg; cases hg; exact .inl ⟨rfl, rfl⟩
          · rw [State.set_ne Ω v_r' hid] at hg; exact .inr ⟨hid, hg⟩
        by_cases h0 : ℓ = ℓ₀
        · subst h0
          refine .inr (.inl ⟨rfl, ⟨id_r, v_r, hget, hr_cont ℓ (.inl rfl)⟩, ?_⟩)
          rw [hfold₁, hR ℓ (.inl rfl), hdel, FracMap.add_apply, hR ℓ (.inl rfl), hLE₀]
          simp only [new, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte, hfl', hvk₀,
            Bool.false_eq_true, hc_0, optQpAdd_none_right, hD]
          exact rblg_some_addNFrac q _
        · by_cases hs : ℓ ∈ splits.map Prod.snd
          · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
            · have hvk : v_k.containsLoanShr ℓ = Bool.true := by
                rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact hw.resolve_left h0
                · rw [hfresh_cls ℓ hs id v_r hget] at hw; cases hw
              refine .inr (.inr ⟨hs, ⟨id, v_r, hget, hr_cont _ (.inr (hsrc ℓ hs))⟩, ?_⟩)
              rw [hfold₁, hR ℓ (.inr (.inr hs)), optQpAdd_none_right, hnew_vk ℓ hvk,
                hfoldv _ (hsrc ℓ hs)]
            · rw [hfresh_cls ℓ hs id w hg'] at hcw; cases hcw
          · refine .inl ⟨h0, hs, ?_, ?_⟩
            · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
              · rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact ⟨id, v_r, hget, hr_cont ℓ (.inr ((hk_v ℓ (hw.resolve_left h0)).resolve_right hs))⟩
                · exact ⟨id, v_r, hget, hw⟩
              · exact ⟨id, w, hg', hcw⟩
            · rw [hfold₁, hdel, FracMap.add_apply]
              congr 1
              cases hvk : v_k.containsLoanShr ℓ
              · have hnv : ℓ ∉ v.allLoansShr := fun hm => hmoved ℓ hm hvk hcl₁
                simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h0, ↓reduceIte,
                  optQpAdd_none_left, hfl', hvk, Bool.false_eq_true]
                exact (hc_o ℓ h0 hnv).symm
              · rw [hnew_vk ℓ hvk, hren_v ℓ ((hk_v ℓ hvk).resolve_right hs)]
      · have hno0 : B.containsLoanShr ℓ₀ = Bool.false :=
          rblg_env_hole_no_abs hia hlook huniq (hu ℓ₀) (by simp [Val.countLoanShr]) B hB
        exact ⟨B, hB, rfl, .inl ⟨(fun he => by rw [he, hno0] at hcl; cases hcl), .inl hcl, rfl⟩⟩
      · refine ⟨id_r, v_r', holeToValHole h, State.set_self Ω id_r v_r', hlk'', rfl, fun ℓ hck => ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hnew_vk ℓ hck, hfoldv _ (hsk ℓ hck)]
    isplitl []; · iexact Hag
    isplitl [Henv₁]; · iexact Henv₁
    · dsimp only [State.set]; iexact Habs
  | true =>
    have hmf : ∀ ℓ ∈ v_f.allLoansShr, ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm => by
      have hfc := Val.mem_allLoansShr_iff.mp hm
      rcases hf_v ℓ hfc with hv' | hs
      · exact hmoved ℓ hv' (hdisj' ℓ hfc)
      · exact hmoved_sp ℓ hs (hdisj' ℓ hfc)
    iintro ⟨#Haddr, Henv, Habs⟩
    icases (rblb_abs_node_nested (γt := γt) (M := M) (ρ := ρ) (FR := FR) (FO := FO)
      hpart hnd_v hnd_sp hdisj_sp hLs hSs hS₀ hm_f hia hlook hupd hnd hℓ₀v hℓ₀sp hfr_sp
      hmf) $$ [Haddr Habs] with ⟨%FR₁, ⟨%henv, %hids, %hNA⟩, #Hag, Habs₁⟩
    · isplitl []; · iexact Haddr
      iexact Habs
    iapply LLBC.Iris.LUpd_intro
    iexists LE, FR₁
    isplitl []
    · ipureintro
      refine ⟨hids, fun ℓ ⟨id, w, hg, hc⟩ => ?_, hNA, fun h' => by cases h'⟩
      have hg' : Ω id = some w := by
        change Iris.Std.PartialMap.get? (M := StateF) Ω₁.env id = some w at hg
        rw [henv] at hg; exact hg
      have hno0 : w.containsLoanShr ℓ₀ = Bool.false :=
        rblg_abs_hole_no_env hia hlook huniq (hu ℓ₀) (by simp [Val.countLoanShr]) id w hg'
      have h0 : ℓ ≠ ℓ₀ := fun he => by rw [he, hno0] at hc; cases hc
      have hcl : Ω.containsLoan ℓ := .inl ⟨id, w, hg', Val.containsLoan_of_containsLoanShr hc⟩
      exact .inl ⟨h0, fun hs => hfr_sp' ℓ hs hcl, ⟨id, w, hg', hc⟩, by rw [henv]⟩
    isplitl []; · iexact Hag
    rw [henv]; iframe Henv Habs₁

theorem rblg_stage2_abs_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF} {FR FO : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {abs : List RegionAbs} {B : RegionAbs}
    (hnd : (abs.map RegionAbs.absId).Nodup) (hB : B ∈ abs) {ℓ₁ : Loan}
    {a₁ : PL.Addr} {u_s : LLBC.Val} {hv_s : DataVal} (hS₁ : S ℓ₁ = some (u_s, hv_s)) {v_k : Val}
    (hnb : valNoBorrowMutNode v_k = Bool.true) (hm : ValMatchesLLBCShr L S ρ.vars v_k u_s hv_s S_sym)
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
      OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx FR FO abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx (fun a => if a == B.absId then g else FR a) FO abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  iintro ⟨#Haddr, #HN, Habs⟩
  icases (OwnAbsListNested.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntryNested.extract_dom $$ HB with ⟨HB, %⟨hdB, _⟩⟩
  icases OwnAbsEntryNested.extract_static $$ HB with ⟨HB, %hstatB⟩
  have hdom' : ∀ ℓ, (g ℓ).isSome = Bool.true → B.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h : ℓ = ℓ₁ ∨ ℓ ∈ xs.map Prod.snd
    · exact hdom ℓ h hs
    · have h1 : ℓ ≠ ℓ₁ := fun he => h (.inl he)
      have h2 : ℓ ∉ xs.map Prod.snd := fun hm => h (.inr hm)
      rw [← hgo ℓ h1 h2] at hs; exact hdB ℓ hs
  ihave Hconv := rblg_abs_rebalance (GF := GF) (E := M) (ρ := ρ.vars) hS₁ hnb hm hnd_k hℓ₁k xs hxs_A hxs_X
    hxs_nd₁ hxs_nd₂ hxs_LS (g := g) (g' := FR B.absId) hK hbal hg₁ hg'₁
    (fun ℓ h1 h2 => (hgo ℓ h1 h2)) $$ [Haddr HN]
  · iframe Haddr HN
  ihave HB' := (OwnAbsEntryNested.precompose_req (A := B) (A' := B) (q_req' := g) rfl rfl rfl (fun _ => rfl) hdom'
    (hstatic := fun hs => by
      refine ⟨(hstatB hs).1, fun hq => ?_⟩
      have hY_K' : Y = none ∧ nfracToOpt (embedLoans K' v_k) = none := by
        have h := hg'₁.symm.trans (hq ℓ₁)
        cases h1 : Y <;> cases h2 : nfracToOpt (embedLoans K' v_k) <;> simp [h1, h2, optQpAdd] at h
        exact ⟨rfl, rfl⟩
      have hK'_z : embedLoans K' v_k = 0 := by
        rw [← optToNFrac_nfracToOpt (embedLoans K' v_k), hY_K'.2, optToNFrac_none]
      have hK'_none : ∀ a, v_k.containsLoanShr a = Bool.true → K' a = none :=
        fun a ha => eq_none_of_embedLoans_eq_zero hK'_z ha
      have hxs_none : ∀ p ∈ xs, K p.1 = none ∧ g p.2 = none := fun p hp => by
        have h := (hbal p hp).trans (by
          rw [hK'_none p.1 (Val.mem_allLoansShr_iff.mp (hxs_A p hp)), hq p.2])
        cases h1 : K p.1 <;> cases h2 : g p.2 <;> simp [h1, h2, optQpAdd] at h
        exact ⟨rfl, rfl⟩
      have hK_z : embedLoans K v_k = 0 := embedLoans_eq_zero fun a ha => by
        by_cases hm : a ∈ xs.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact (hxs_none p hp).1
        · rw [← hK a hm]; exact hK'_none a ha
      intro ℓ
      by_cases h1 : ℓ = ℓ₁
      · subst h1; rw [hg₁, hY_K'.1, hK_z, nfracToOpt_zero]; rfl
      · by_cases h2 : ℓ ∈ xs.map Prod.snd
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2; exact (hxs_none p hp).2
        · rw [← hgo ℓ h1 h2]; exact hq ℓ))
    $$ Hconv HB
  iapply (OwnAbsListNested.focus_abs hnd hB).2
  isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
  iapply (OwnAbsListNested.congr_fracs (fun C hC => ?_) fun _ _ => rfl) $$ Hrest
  have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
  simp [hne_C]

end NestedNodeRebalance

/-! ## Section 4: `stateRel_reborrowBorrow_nested_sound` -/

section MainNestedBorrow

variable {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
  [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem stateRel_reborrowBorrow_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ctx : NestedResCtx GF}
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {ρ : SemEnv Eff} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (he : HoleOrValITree Ω_l h_loan v f_v) (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l) (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hnoStaticReg : regions.contains staticRegion = Bool.false) {S_sym_ext : SymCtx} :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (bindValSymsITree v_fresh f_v (fun ρ => k_r (ρ.setBack absId (fun _ => LeanDev.ITree.ITree.ret []))) ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF (Ω₃.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh], projs := [] }) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) (Ω₃.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh], projs := [] }) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ) := by
  let A_new : RegionAbs :=
    { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh], projs := [] }
  let ctx' : NestedResCtx GF := rbFreshCtx ctx absId
  have hrel := StateRelITree.reborrowSharedBorrow (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) (regions := regions)
    hlook hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits
    hneSplits hnodupSplits hrewSplits hnoStaticReg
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
    hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfind_v hc)
  obtain ⟨hgk_b, hgf_b, hgk_lm, hgf_lm, -, -, -, -, -, -, -, -, -, -⟩ := srv_general_props hpart
  obtain ⟨hv_lmt, hv_bmt, hk_lmt, hk_bmt, hf_lmt, hf_bmt, -, -, hv_mut⟩ := SharedReborrowVal.noMut hpart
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
  iintro Hfr Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hpin, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hprojs_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
        %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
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
  have hev_v : EvalValData Ω_l ρ.vars v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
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
  icases (freshSharedBorrow_eval_eq_ret hlook he hev_v hS₀) $$ Henv with
    ⟨Henv, %hf_ret⟩
  let clo : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret []
  let ρ' : SemEnv Eff := (SemEnv.bindValSyms v_fresh hv_s ρ).setBack absId clo
  have hfresh_vf := rb_srv_fresh_syms hpart
  have hρ_sym : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ hnf => by
    change (bindValSymsData v_fresh hv_s ρ.vars).lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)
    refine lookup?_bindValSymsData_of_ne _ _ _ fun σ' hσ' heq => hnf ?_
    cases heq; exact hfresh_vf σ (rb_mem_allSyms_iff.mp hσ')
  have hbound : SrvBound ρ'.vars v_fresh hv_s := srv_bound_bind hpart hev_v ρ.vars
  have hwp_eq : bindValSymsITree v_fresh f_v
      (fun ρ => k_r (ρ.setBack absId (fun _ => LeanDev.ITree.ITree.ret []))) ρ = k_r ρ' :=
    bindValSymsITree_eq_semEnv hf_ret (rb_srv_valLiveAgree_fresh hpart hev_v)
  ihave Hwp' : LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ $$ [Hwp]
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
  icases (rblg_abs_frac_none_all_nested (GF := GF) (M := M) (P := fun ℓ => ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd)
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
  have hidρ : ∀ id, ρ'.vars.lookup? (identKey id) = ρ.vars.lookup? (identKey id) := fun id =>
    lookup?_bindValSymsData_identKey v_fresh hv_s ρ.vars id
  have hback : ∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
    have hne' : B.absId ≠ absId := fun h => hfreshAbs ⟨B, hB, h⟩
    simp only [ρ', SemEnv.getBack_setBack, hne', ↓reduceIte, getBack_bindValSyms]
  have hne_abs_waits : ∀ B ∈ Ω_l.abs, B.absId ≠ absId ∧ absId ∉ B.waitsOn := fun B hB =>
    ⟨fun h => hfreshAbs ⟨B, hB, h⟩, fun h => by
      obtain ⟨C, hC, hCid⟩ := hwf.waitsOnWF.targets_exist B hB absId h
      exact hfreshAbs ⟨C, hC, hCid⟩⟩
  ihave Henv' : ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) γt L' S' S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id w)
    $$ [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_l.env) fun {id w} hget =>
      (OwnIdEntry.congr_env (fun _ => hidρ id)
        fun σ hc => (hρ_sym σ fun hf => hf (.inl ⟨id, w, hget, hc⟩)).symm).trans
      ((OwnIdEntry.congr_loanMap fun ℓ hc => hL'_ne ℓ (.inl ⟨id, w, hget, hc⟩)).trans
      (OwnIdEntry.congr_shrCtx fun ℓ hc => hS'_ne ℓ (.inl ⟨id, w, hget, hc⟩)))) $$ Henv
  ihave Habs' : OwnAbsListNested (GF := GF) γt M L' S' S_sym ρ' ctx' fracsReq fracsOut Ω_l.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · iapply ((OwnAbsListNested.congr_ctx_fresh hne_abs_waits).trans
      ((OwnAbsListNested.congr_env hback).trans ((OwnAbsListNested.congr_loanMap fun B hB ℓ hc =>
      hL'_ne ℓ (.inr ⟨B, hB, hc⟩)).trans (OwnAbsListNested.congr_shrCtx fun B hB ℓ hc =>
      hS'_ne ℓ (.inr ⟨B, hB, hc⟩))))) $$ Habs
  have hmem₀ : ℓ₀ ∈ ls_pool := hcov ℓ₀ (by rw [hp₀]; rfl)
  icases (shrTokBag_extract_single γt L S hp₀ hmem₀ hls).1 $$ Hpool with ⟨Htok₀, Hpool⟩
  ihave Htok₀' : (∃ (a_pl : PL.Addr) (u' : LLBC.Val) (hv' : DataVal), ⌜S ℓ₀ = some (u', hv')⌝ ∗
      shrLoanTokFrac γt (L ℓ₀) p₀.toShrFrac u' ∗ (L ℓ₀ ↦addr a_pl)) $$ [Htok₀]
  · dsimp only [optShrTok]; iexact Htok₀
  icases Htok₀' with ⟨%a₀, %u', %hv', %hS', Hshr₀, #Haddr₀⟩
  ihave Hpool := (shrTokBag_extract_single γt L S hp₀ hmem₀ hls).2 $$ [Hshr₀ Hpool]
  · isplitl [Hshr₀]
    · dsimp only [optShrTok]; iexists a₀, u', hv'; iframe Hshr₀ Haddr₀; ipureintro; exact hS'
    · iexact Hpool
  ihave #Haddr₀' : L' ℓ₀ ↦addr a₀ $$ []
  · rw [hL'_ne ℓ₀ hcl₀]; iexact Haddr₀
  let ftot : FracMap := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut))
  let Gfm : FracMap := fun ℓ =>
    if ℓ ∈ v_fresh.allLoansShr ∧ ℓ ∉ splits.map Prod.fst ∧ ℓ ∉ splits.map Prod.snd then ftot ℓ else none
  have hGfm_sp : ∀ ℓ, ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd → Gfm ℓ = none := fun ℓ h => by
    simp only [Gfm, ite_eq_right_iff]; rintro ⟨-, h1, h2⟩; rcases h with h | h <;> contradiction
  have hGfm_e : ∀ ℓ ∈ v_fresh.allLoansShr, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
      (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      foldEnvFrac Ω_l.env loanFracsEnv ℓ = Gfm ℓ := fun ℓ hm hf hs hex => by
    simp only [Gfm, hm, hf, hs, not_false_eq_true, _root_.and_self, ↓reduceIte]; exact (hshr_e ℓ hex).symm
  have hv_bor_cl : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_l.containsLoan ℓ := fun ℓ hc =>
    containsLoan_of_findSharedLoanVal? hfind_v (.inr (rb_containsLoan_of_cbr hc))
  obtain ⟨hmk, hmf, hsubk, hsubf⟩ := srv_valMatches_both (L' := L') (S' := S') (ρ' := ρ'.vars) hpart
    (fun ℓ hc => ⟨hL'_ne ℓ (hv_bor_cl ℓ hc), hS'_ne ℓ (hv_bor_cl ℓ hc)⟩)
    (fun ℓ hm => hS'_ne ℓ (State.containsLoan_of_containsLoanShr (hv_cls ℓ hm)))
    (fun p hp => by simp only [S', (horig_sp p hp).1])
    (fun σ hc => hρ_sym σ (hns_v σ hc)) hm_v hbound
  icases (rblg_abs_req_dom_nested (GF := GF) (M := M)) $$ Habs' with ⟨Habs', %hreqdom⟩
  ihave Hres := (rblb_node_update_nested (GF := GF) (M := M) (uMap := uMap) (bMap := bMap)
      (ctx := ctx') (FE := fracsEnv) (LE := loanFracsEnv) (FR := fracsReq) (FO := fracsOut)
      (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      hpart hnodupInner hnodupSplits hdisj_sp hL'sp hS'sp hS'₀ hmf hlook hupd hnd hℓ₀v hℓ₀sp hfr_sp
      hwf.uniqueLoanShr Gfm hGfm_sp hGfm_e) $$ [Haddr₀' Henv' Habs']
  · isplitl []; · iexact Haddr₀'
    isplitl [Henv']; · iexact Henv'
    iexact Habs'
  unfold LLBC.Iris.LUpd
  iintro Hth
  imod Hres $$ Hth with ⟨Hth, Hres⟩
  icases Hres with ⟨%LE₁, %FR₁, ⟨%hids₁, %hNE, %hNA, %hXenv⟩, #Hag, Henv₁, Habs₁⟩
  have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by rw [hids₁]; exact hnd
  have hrew' := rb_rewriteBorrowShr_toRes hrew
  icases (rb_rewrite_steps_nested (GF := GF) (M := M) (uMap := uMap) (bMap := bMap) (ctx := ctx')
      (LE := LE₁) (FR := FR₁) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      hne hL'₁ hS'₁ hrew' fracsEnv fracsOut hnd₁) $$ [Henv₁ Habs₁] with
    ⟨%FE₂, %FO₂, ⟨%hids₂, %hacct₁⟩, Henv₂, Habs₂⟩
  · isplitl [Henv₁]
    · iexact Henv₁
    · iexact Habs₁
  rw [rb_update_foldEnv hlook hupd fracsEnv, rb_foldAbs_of_ids hids₁] at hacct₁
  have hnd₂ : (Ω₂.abs.map RegionAbs.absId).Nodup := by rw [hids₂]; exact hnd₁
  icases (rb_rewrite_list_steps_nested (GF := GF) (M := M) (uMap := uMap) (bMap := bMap) (ctx := ctx')
      (LE := LE₁) (FR := FR₁) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      hrewSplits
      (fun p hp => ⟨hP_disj p (List.mem_cons_of_mem _ hp) p (List.mem_cons_of_mem _ hp), hL'sp p hp, hS'sp p hp⟩)
      FE₂ FO₂ hnd₂) $$ [Henv₂ Habs₂] with ⟨%FE₃, %FO₃, ⟨%hids₃, %hLEf, %hacct₂⟩, Henv₃, Habs₃⟩
  · isplitl [Henv₂]
    · iexact Henv₂
    · iexact Habs₂
  have hacct := rbAcctList.cons hacct₁ hacct₂
  have hnd₃ : (Ω₃.abs.map RegionAbs.absId).Nodup := by rw [hids₃]; exact hnd₂
  let c : Loan → Bool := fun _ => Bool.false
  let fA : FracMap := FracMap.empty
  have hc_snd : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, c p.2 = Bool.false := fun _ _ => rfl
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
  obtain ⟨r, hr⟩ : ∃ r, optQpAdd (some p₀.toShrFrac.half) (T₃ ℓ₁) = some r := by
    cases T₃ ℓ₁ with
    | none => exact ⟨_, rfl⟩
    | some _ => exact ⟨_, rfl⟩
  let Gf : FracMap := fun ℓ =>
    if ℓ ∈ v_fresh.allLoansShr then optQpAdd (pool₃ ℓ) (optQpAdd (T₃ ℓ) (fA ℓ)) else none
  let D : NFrac := embedLoans Gf v_fresh
  have hst₁₂ : RbStRen ℓ₀ ℓ₁ Ω₁ Ω₂ := RbStRen.of_rewrite hrew' hnd₁
  have hst : RblgStRen ℓ₀ ℓ₀ ((ℓ₀, ℓ₁) :: splits) v v_keep Ω_l Ω₃ :=
    ((RblgStRen.of_step (.node (rb_valRewrites_refl _ _)) hlook hupd hnd).trans_rbStRen hP_disj
      List.mem_cons_self hst₁₂).trans_rewriteList hP_disj (fun p hp => List.mem_cons_of_mem _ hp) hrewSplits hnd₂
  have hne_abs : ∀ B ∈ Ω₃.abs, B.absId ≠ absId := fun B hB he => by
    have hm : B.absId ∈ Ω₃.abs.map RegionAbs.absId := List.mem_map_of_mem hB
    rw [hids₃, hids₂, hids₁] at hm
    obtain ⟨B₀, hB₀, hB₀id⟩ := List.mem_map.mp hm
    exact hfreshAbs ⟨B₀, hB₀, hB₀id.trans he⟩
  let FO'' : AbsId → FracMap := fun a =>
    if a == absId then FracMap.add (FracMap.single ℓ₀ (r.addN D)) fA else FO₃ a
  have hfold := rb_core_fold (Ω₂ := Ω₃) (A := A_new) (FE' := FE₃) (FO' := FO₃) (FO'' := FO'') (pool₃ := pool₃)
    (fNew := FracMap.add (FracMap.single ℓ₀ (r.addN D)) fA) (fun B hB => by simp [FO'', hne_abs B hB])
    (by simp [FO'', A_new])
  obtain ⟨htot, htot₀, htot₁, htot_sp⟩ := rblb_total (f_pool := f_pool) (pool₃ := pool₃) (fA := fA)
    (T := FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) (T' := T₃)
    (p₀ := p₀.toShrFrac) (c := c) hP_fst hP_snd hP_disj hp₀ rfl hc_snd (fun _ => rfl) rfl hacct hT_none hr
  have hsingle_ne : ∀ (x : ShrFrac) ℓ, ℓ ≠ ℓ₀ → FracMap.single ℓ₀ x ℓ = none := fun x ℓ h => by
    simp [FracMap.single, h]
  have hnt : ∀ ℓ, ℓ ≠ ℓ₀ → (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ = optQpAdd (pool₃ ℓ) (optQpAdd (T₃ ℓ) (fA ℓ)) := fun ℓ h0 => by
    rw [hfold ℓ]; simp only [FracMap.add_apply, hsingle_ne _ ℓ h0, optQpAdd_none_left]; rfl
  have htot' : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
        (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ = ftot ℓ := fun ℓ h0 h1 => by
    have hne0 : ℓ ≠ ℓ₀ := fun e => h0 (e ▸ List.mem_cons_self)
    have := htot ℓ h0 h1
    rw [hfold ℓ]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ hne0] at this ⊢; exact this
  have htot₀' : (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ₀ = optQpAdd (ftot ℓ₀) (nfracToOpt D) := by
    rw [hfold ℓ₀]
    simp only [T₃, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte] at htot₀ ⊢
    rw [rblg_total_addN, htot₀]; rfl
  have htot₁' : (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ₁ = some r := by
    have := htot₁
    rw [hfold ℓ₁]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ₁ hne] at this ⊢; exact this
  have hsp_ne₀ : ∀ p ∈ splits, p.1 ≠ ℓ₀ ∧ p.2 ≠ ℓ₀ := fun p hp =>
    ⟨fun e => hℓ₀v (e ▸ hfst_v _ (List.mem_map_of_mem hp)), fun e => hℓ₀sp (e ▸ List.mem_map_of_mem hp)⟩
  have htot_sp' : ∀ p ∈ splits, optQpAdd ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) p.1)
      ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) p.2) = ftot p.1 := fun p hp => by
    have := htot_sp p hp
    rw [hfold p.1, hfold p.2]
    simp only [FracMap.add_apply, hsingle_ne _ p.1 (hsp_ne₀ p hp).1, hsingle_ne _ p.2 (hsp_ne₀ p hp).2]
      at this ⊢
    exact this
  have hf_ne₀ : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ := fun ℓ hc he => by
    rcases hf_v ℓ hc with h | h
    · exact hℓ₀v (he ▸ h)
    · exact hℓ₀sp (he ▸ h)
  have hf_ne₁ : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    rcases hf_v ℓ hc with h | h
    · exact hv_ne₁ ℓ h he
    · exact hℓ₁sp (he ▸ h)
  have hGf_nt : ∀ ℓ ∈ v_fresh.allLoansShr, Gf ℓ = (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ := fun ℓ hm => by
    rw [hnt ℓ (hf_ne₀ ℓ (Val.mem_allLoansShr_iff.mp hm))]; simp only [Gf, hm, ↓reduceIte]
  have hprojs_id₁ : Ω₁.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)) :=
    rb_abs_map_id_projs_of_update hupd
  have hprojs_id₂ : Ω₂.abs.map (fun A => (A.absId, A.projs)) = Ω₁.abs.map (fun A => (A.absId, A.projs)) :=
    rb_abs_map_id_projs_of_rewrite hrew'
  have hprojs_id₃ : Ω₃.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)) :=
    (rb_abs_map_id_projs_of_rewriteList hrewSplits).trans (hprojs_id₂.trans hprojs_id₁)
  have hwaits_id₁ : Ω₁.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) :=
    rb_abs_map_id_waits_of_update hupd
  have hwaits_id₂ : Ω₂.abs.map (fun A => (A.absId, A.waitsOn)) = Ω₁.abs.map (fun A => (A.absId, A.waitsOn)) :=
    rb_abs_map_id_waits_of_rewrite hrew'
  have hwaits_id₃ : Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) :=
    (rb_abs_map_id_waits_of_rewriteList hrewSplits).trans (hwaits_id₂.trans hwaits_id₁)
  have hchild_id₃ : Ω₃.abs.map (fun A => (A.absId, A.edgeOutTys)) =
      Ω_l.abs.map (fun A => (A.absId, A.edgeOutTys)) :=
    (rb_abs_map_id_child_of_rewriteList hrewSplits).trans
      ((rb_abs_map_id_child_of_rewrite hrew').trans (rb_abs_map_id_child_of_update hupd))
  have hwf' := rblb_nested_wf (regions := regions) hwf hrel hst hpart hlook hev_v hbound hρ_sym
    hprojs_id₃ hwaits_id₃
  have hperm_upd : (valAllSymBs (.loanShr ℓ₀ v_keep)).Perm (valAllSymBs (.loanShr ℓ₀ v)) := by
    simp [valAllSymBs, (srv_valAllSymBs_nil hpart).1, (srv_valAllSymBs_nil hpart).2.1]
  have hperm_sb₁ : (stateValSymBs Ω₁).Perm (stateValSymBs Ω_l) :=
    rb_stateValSymBs_perm_of_update hwf.wf.allUniqueAbs hlook hupd hperm_upd
  have hperm_sb₂ : (stateValSymBs Ω₂).Perm (stateValSymBs Ω₁) :=
    rb_stateValSymBs_perm_of_rewrite hrew' hnd₁
  have hperm_sb₃ : (stateValSymBs Ω₃).Perm (stateValSymBs Ω₂) :=
    rb_stateValSymBs_perm_of_rewriteList hrewSplits hnd₂
  have hsb_push : stateValSymBs (Ω₃.pushAbs A_new) = stateValSymBs Ω₃ := by
    simp [A_new, stateValSymBs, State.pushAbs, valAllSymBs, (srv_valAllSymBs_nil hpart).2.2]
  have hperm_sb : (stateValSymBs (Ω₃.pushAbs A_new)).Perm (stateValSymBs Ω_l) := by
    rw [hsb_push]; exact hperm_sb₃.trans (hperm_sb₂.trans hperm_sb₁)
  have hu₃ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₃ := fun ℓ => rb_atMostOne_of_pushAbs (hwf'.uniqueLoanShr ℓ)
  have hrbv : RbvStRen ((ℓ₀, ℓ₁) :: splits) Ω₁ Ω₃ :=
    ((RbvStRen.refl _ Ω₁).trans_rbStRen hP_disj List.mem_cons_self hst₁₂).trans_rewriteList hP_disj
      (fun p hp => List.mem_cons_of_mem _ hp) hrewSplits hnd₂
  have hsp_disj : ∀ p₁ ∈ splits, ∀ p₂ ∈ splits, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
    hP_disj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
  let X : FracMap := swapMap splits Gf
  have hX_pair : ∀ p ∈ splits, X p.1 = Gf p.2 ∧ X p.2 = Gf p.1 := fun p hp =>
    swapMap_pair hnd_fst hnodupSplits hsp_disj hp
  let Gfs : FracMap := fun ℓ => if ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd then Gf ℓ else none
  have hembX : embedLoans X v_keep = embedLoans Gfs v_fresh := by
    refine (embedLoans_eq_of_splits (F_f := Gfs) (F_k := X) hpart hnodupInner (fun ℓ hm hf => ⟨?_, ?_⟩)
      (fun p hp => ?_)).symm
    · have hs : ℓ ∉ splits.map Prod.snd := fun hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
      simp only [Gfs, hf, hs, _root_.or_self, ↓reduceIte]
    · have hs : ℓ ∉ splits.map Prod.snd := fun hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
      exact swapMap_none hf hs
    · have h1 : p.1 ∈ splits.map Prod.fst := List.mem_map_of_mem hp
      have h2 : p.2 ∈ splits.map Prod.snd := List.mem_map_of_mem hp
      simp only [Gfs, h1, h2, _root_.true_or, _root_.or_true, ↓reduceIte]
      exact ⟨(hX_pair p hp).2.symm, (hX_pair p hp).1.symm⟩
  have hD_split : D = embedLoans Gfm v_fresh + embedLoans Gfs v_fresh := by
    rw [← embedLoans_add]
    refine embedLoans_congr fun ℓ hk => ?_
    have hm := Val.mem_allLoansShr_iff.mpr hk
    rw [FracMap.add_apply]
    by_cases hsp : ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
    · rw [hGfm_sp ℓ hsp]; simp only [Gfs, hsp, ↓reduceIte, optQpAdd_none_left]
    · have hf : ℓ ∉ splits.map Prod.fst := fun h' => hsp (.inl h')
      have hs : ℓ ∉ splits.map Prod.snd := fun h' => hsp (.inr h')
      have hv' : ℓ ∈ v.allLoansShr := (hf_v ℓ hk).resolve_right hs
      have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
      have h1 : ℓ ≠ ℓ₁ := hv_ne₁ ℓ hv'
      simp only [Gfs, hf, hs, _root_.or_self, ↓reduceIte, optQpAdd_none_right, Gfm, hm, not_false_eq_true, _root_.and_self]
      rw [hGf_nt ℓ hm]
      exact htot' ℓ (by simp [h0, hf]) (by simp [h1, hs])
  have hLEf' : foldEnvFrac Ω₃.env LE₁ = foldEnvFrac Ω₁.env LE₁ := hLEf.trans (rb_rewrite_foldEnv hrew' LE₁)
  have hpos_node : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hz_vk : ∀ ℓ, ℓ ≠ ℓ₀ → v_keep.containsLoanShr ℓ = Bool.false → (Val.loanShr ℓ₀ v_keep).countLoanShr ℓ = 0 :=
    fun ℓ hne0 hnk => by
      have : ¬ 1 ≤ v_keep.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnk; cases hnk
      simp only [Val.countLoanShr, beq_false_of_ne hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hmovedv : ∀ ℓ ∈ v.allLoansShr, v_keep.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnk => rblg_zero_of_update (hwf.uniqueLoanShr ℓ) hlook hupd huniq (hpos_node ℓ hm)
      (hz_vk ℓ (fun he => hℓ₀v (he ▸ hm)) hnk)
  have hmoved_sp : ∀ ℓ ∈ splits.map Prod.snd, v_keep.containsLoanShr ℓ = Bool.false →
      ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm hnk => by
    have hz : IsZeroOf (Val.countLoanShr ℓ) Ω_l := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfr_sp' ℓ hm (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hz hlook
      hupd huniq ?_)
    rw [hz_vk ℓ (fun he => hℓ₀sp (he ▸ hm)) hnk]; exact Nat.zero_le _
  have hren_v : ∀ ℓ, ℓ ∈ v.allLoansShr → splitRen splits ℓ = ℓ := fun ℓ hm =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
  have hsplit_side : ∀ p ∈ splits, (v_keep.containsLoanShr p.1 = Bool.true ∧ v_fresh.containsLoanShr p.2 = Bool.true)
      ∨ (v_keep.containsLoanShr p.2 = Bool.true ∧ v_fresh.containsLoanShr p.1 = Bool.true) :=
    fun p hp => (hsp_char p hp).2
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
  have hNT_pos : ∀ p ∈ splits, (∃ q : PosFrac, optQpLe (some q.toShrFrac) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) p.1)) ∧
      (∃ q : PosFrac, optQpLe (some q.toShrFrac) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) p.2)) := fun p hp => by
    obtain ⟨h1, h2⟩ := hpool3_pos p hp
    obtain ⟨q1, hq1⟩ := optFracIsPos_iff.mp h1
    obtain ⟨q2, hq2⟩ := optFracIsPos_iff.mp h2
    refine ⟨⟨q1, ?_⟩, ⟨q2, ?_⟩⟩
    · rw [hnt p.1 (hsp_ne₀ p hp).1, ← hq1]; exact optQpLe_add_left _ _
    · rw [hnt p.2 (hsp_ne₀ p hp).2, ← hq2]; exact optQpLe_add_left _ _
  obtain ⟨hskel_f, -⟩ := SharedReborrowVal.shrSkel hpart hnodupSplits hdisj_sp
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L') (S := S')
      (R := valShrTriples (.loanShr ℓ₀ v)) hS'₀) $$ [Hag Haddr₀']
  · iframe Hag Haddr₀'
  ihave #HNf := (NodesAddrAgree.transfer (GF := GF) (L := L') (L' := L') (a := a₀) (u := u_pl)
      (N := fun ℓ p => valShrTriples (.loanShr ℓ₀ v) ℓ₀ p ℓ) (N' := valShrNodes v_fresh)
      fun ℓ' p h => ⟨splitRen splits ℓ', .inl ⟨rfl, hskel_f.1 ℓ' p h⟩, (rblg_L_origSplit hL'sp ℓ').symm⟩) $$ HN0
  ihave #HagF : TriplesAddrAgree (GF := GF) L' S' (valShrTriples (.loanShr ℓ₁ v_fresh)) $$ [Hag]
  · iapply (TriplesAddrAgree.transfer (L := L') (L' := L') (S := S') (S' := S')
      (R := valShrTriples (.loanShr ℓ₀ v)) fun ℓs p ℓ hT => ?_) $$ Hag
    rcases hT with ⟨rfl, hn⟩ | hT
    · exact ⟨ℓ₀, splitRen splits ℓ, .inl ⟨rfl, hskel_f.1 ℓ p hn⟩, hL'₁, (rblg_L_origSplit hL'sp ℓ).symm, hS'₁⟩
    · exact ⟨splitRen splits ℓs, splitRen splits ℓ, .inr (hskel_f.2 ℓs p ℓ hT),
        (rblg_L_origSplit hL'sp ℓs).symm, (rblg_L_origSplit hL'sp ℓ).symm, (rblg_L_origSplit hS'sp ℓs).symm⟩
  ihave Hst2 : ∃ (LE₃ : Ident → FracMap) (FR₃ : AbsId → FracMap),
      ⌜(∀ ℓ, (∃ id w, Ω₃ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
          foldEnvFrac Ω₃.env LE₃ ℓ = (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ) ∧
       (∀ B ∈ Ω₃.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → optQpLe (FR₃ B.absId ℓ) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ))⌝ ∗
      ([∗map] id ↦ w ∈ Ω₃.env, OwnIdEntry (GF := GF) γt L' S' S_sym ρ'.vars uMap bMap FE₃ LE₃ id w) ∗
      OwnAbsListNested (GF := GF) γt M L' S' S_sym ρ' ctx' FR₃ FO₃ Ω₃.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Henv₃ Habs₃]
  · cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_r, v_r', vh, hget₁, hlk₁, hFR₁, hLE₁x⟩ := hXenv hia
      obtain ⟨v_r₃, hget₃, hvr⟩ := hrbv.env_fwd hget₁
      obtain ⟨w₃', hlk₃, hw₃⟩ := rblg_vr_lookup hvr hlk₁
      obtain ⟨w₃, rfl, hvk₃⟩ : ∃ w₃, w₃' = .loanShr ℓ₀ w₃ ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) v_keep w₃ := by
        cases hw₃; exact ⟨_, rfl, by assumption⟩
      have hcw₃ : ∀ ℓ, w₃.containsLoanShr ℓ = v_keep.containsLoanShr ℓ := (rb_valRewrites_props hvk₃).2.1
      have hnd_w₃ : w₃.allLoansShr.Nodup := by rw [rblg_vr_allLoansShr hvk₃]; exact hnd_k
      obtain ⟨id₀, v_r, v_r'', _, hget, hvl, -, -⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      have hexv : ∀ ℓ ∈ v.allLoansShr, ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true := fun ℓ hm =>
        ⟨id₀, v_r, hget, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])⟩
      have hsrc_v : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hc => by
        rcases hk_v ℓ hc with hm | hs
        · rw [hren_v ℓ hm]; exact hm
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq]
          exact (hsp_char q hq).1
      have hLE₁k : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → LE₁ id_r ℓ = ftot (splitRen splits ℓ) :=
        fun ℓ hc => (hLE₁x ℓ hc).trans (hshr_e _ (hexv _ (hsrc_v ℓ hc))).symm
      have hGf_some : ∀ ℓ x, Gf ℓ = some x → ℓ ∈ v_fresh.allLoansShr := fun ℓ x h => by
        simp only [Gf] at h; split at h
        · assumption
        · cases h
      have hXlt : ∀ ℓ ∈ w₃.allLoansShr, ∀ x, X ℓ = some x →
          ∃ g, LE₁ id_r ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val := fun ℓ hm x hx => by
        have hck : v_keep.containsLoanShr ℓ = Bool.true := by
          rw [← hcw₃]; exact Val.mem_allLoansShr_iff.mp hm
        rw [hLE₁k ℓ hck]
        by_cases hs : ℓ ∈ splits.map Prod.snd
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq]
          rw [(hX_pair q hq).2] at hx
          have hk := hGf_some _ _ hx
          rw [hGf_nt _ hk] at hx
          obtain ⟨qq, hqq⟩ := (hNT_pos q hq).2
          exact rblg_strict (htot_sp' q hq) hqq x hx
        · by_cases hf : ℓ ∈ splits.map Prod.fst
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
            rw [show splitRen splits q.1 = q.1 from origSplit_eq_self_of_not_mem hs]
            rw [(hX_pair q hq).1] at hx
            have hk := hGf_some _ _ hx
            rw [hGf_nt _ hk] at hx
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
          rcases hNE ℓ ⟨id, w₁, hg₁, hc₁⟩ with ⟨hℓ0, hns, hexl, hfe⟩ | ⟨hℓeq, hexl, hfe⟩ | ⟨hs, hexl, hfe⟩
          · have hft : foldEnvFrac Ω_l.env loanFracsEnv ℓ = ftot ℓ := (hshr_e ℓ hexl).symm
            have hℓ1 : ℓ ≠ ℓ₁ := by
              obtain ⟨id', w', hg', hc'⟩ := hexl
              exact hfr ℓ (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc'⟩)
            cases hw : w₃.containsLoanShr ℓ
            · have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hmovedv ℓ (hfst_v ℓ hf)
                (by rw [← hcw₃]; exact hw) hcl₁
              rw [hfo ℓ hℓ0 hw, hLEf', hfe, hft]
              exact (htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])).symm
            · rw [hfw ℓ hw, hLEf', hfe, hft]
              by_cases hf : ℓ ∈ splits.map Prod.fst
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
                have hck : v_keep.containsLoanShr q.1 = Bool.true := by rw [← hcw₃]; exact hw
                have hf2 : q.2 ∈ v_fresh.allLoansShr := by
                  rcases hsplit_side q hq with ⟨-, hf2⟩ | ⟨-, hf1⟩
                  · exact Val.mem_allLoansShr_iff.mpr hf2
                  · rw [hdisj q.1 hck] at hf1; cases hf1
                rw [(hX_pair q hq).1, hGf_nt _ hf2]
                exact rblg_sub_eq (htot_sp' q hq)
              · rw [show X ℓ = none from swapMap_none hf hns, optToNFrac_none]
                have : nfracToOpt (NFrac.sub (optToNFrac (ftot ℓ)) 0) = ftot ℓ := by
                  have h' := optQpSub_none_right (ftot ℓ); simp only [optQpSub, optToNFrac_none] at h'; exact h'
                rw [this]; exact (htot' ℓ (by simp [hℓ0, hf]) (by simp [hℓ1, hns])).symm
          · rw [hℓeq, hf₁, hLEf', hfe, htot₀', hD_split, rblg_vr_embedLoans X hvk₃, hembX,
              show foldEnvFrac Ω_l.env loanFracsEnv ℓ₀ = ftot ℓ₀ from (hshr_e ℓ₀ hexl).symm]
            apply optToNFrac_inj
            simp only [optToNFrac_add, optToNFrac_nfracToOpt, NFrac.add_assoc]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
            have hck : v_keep.containsLoanShr q.2 = Bool.true := by
              cases hck' : v_keep.containsLoanShr q.2
              · exact absurd hcl₁ (hmoved_sp q.2 hs hck')
              · rfl
            have hf1 : q.1 ∈ v_fresh.allLoansShr := by
              rcases hsplit_side q hq with ⟨-, hf2⟩ | ⟨-, hf1⟩
              · rw [hdisj q.2 hck] at hf2; cases hf2
              · exact Val.mem_allLoansShr_iff.mpr hf1
            have hren : splitRen splits q.2 = q.1 := origSplit_eq_of_mem hnodupSplits hq
            rw [hren] at hfe hexl
            rw [hfw q.2 (by rw [hcw₃]; exact hck), hLEf', hfe,
              show foldEnvFrac Ω_l.env loanFracsEnv q.1 = ftot q.1 from (hshr_e q.1 hexl).symm,
              (hX_pair q hq).2, hGf_nt _ hf1]
            exact rblg_sub_eq ((optQpAdd_comm _ _).trans (htot_sp' q hq))
        · obtain ⟨B₁, hB₁, hid₁, hvals⟩ := rbv_forall₂_mem_right hrbv.abs B hB
          have hc₁ : B₁.containsLoanShr ℓ = Bool.true :=
            (rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ)
              (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ) hvals).symm.trans hc
          rw [← hid₁]
          obtain ⟨B₀, hB₀, hid₀, hcase⟩ := hNA B₁ hB₁ ℓ hc₁
          rcases hcase with ⟨hℓ0, hcs, hfr₀⟩ | ⟨-, hc₀, -, -⟩
          · rw [hfr₀]
            rcases hcs with hc₀ | hs
            · have hcl₀ : Ω_l.containsLoan ℓ := .inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr hc₀⟩
              have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs hcl₀
              have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl₀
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
      obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h_loan) hvl (.loanShr ℓ₀ v_keep)
      rw [hvu] at hupd''; cases hupd''
      let B₁ : RegionAbs := { B with vals := B.vals.set idx v_r' }
      have hB₁ : B₁ ∈ Ω₁.abs := by
        rw [hΩ₁]; simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B₁, hBid]⟩
      have hmem_set : v_r' ∈ B₁.vals := List.mem_of_getElem? (i := idx) (by
        simp [B₁, (List.getElem?_eq_some_iff.mp hidx).1])
      have hB₁c : ∀ ℓ, (Val.loanShr ℓ₀ v_keep).containsLoanShr ℓ = Bool.true →
          B₁.containsLoanShr ℓ = Bool.true := fun ℓ hc =>
        List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' hc⟩
      obtain ⟨B₃, hB₃, hid₃, hvals₃⟩ := rbv_forall₂_mem_left hrbv.abs B₁ hB₁
      have hB₃c : ∀ ℓ, B₃.containsLoanShr ℓ = B₁.containsLoanShr ℓ := fun ℓ =>
        rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ)
          hvals₃
      obtain ⟨B₀, hB₀, hid₀, hcase₀⟩ := hNA B₁ hB₁ ℓ₀ (hB₁c ℓ₀ (by simp [Val.containsLoanShr]))
      have hB₀B : B₀ = B := abs_eq_of_nodup_absId hnd hB₀ hB (by rw [hid₀])
      subst hB₀B
      obtain ⟨-, hc₀, hdom₀, hFR₁ℓ₀⟩ := hcase₀.resolve_left (fun h => h.1 rfl)
      let orient : Loan × Loan → Loan × Loan := fun p =>
        if v_fresh.containsLoanShr p.1 = Bool.true then (p.1, p.2) else (p.2, p.1)
      have horient : ∀ p, orient p = (p.1, p.2) ∨ orient p = (p.2, p.1) := fun p => by
        simp only [orient]; split
        · exact .inl rfl
        · exact .inr rfl
      obtain ⟨hxs_nd₁, hxs_nd₂⟩ := rblg_orient_nodup orient horient hnd_fst hnodupSplits hsp_disj
      have horient_fk : ∀ p ∈ splits, v_fresh.containsLoanShr (orient p).1 = Bool.true ∧
          v_keep.containsLoanShr (orient p).2 = Bool.true := fun p hp => by
        simp only [orient]
        rcases hsplit_side p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : v_fresh.containsLoanShr p.1 = Bool.false := hdisj p.1 h1
          refine ⟨?_, ?_⟩ <;> simp [this, h1, h2]
        · refine ⟨?_, ?_⟩ <;> simp [h1, h2]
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
      have hfk_ne : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ℓ ∉ v_fresh.allLoansShr := fun ℓ hk hm => by
        have h' := Val.mem_allLoansShr_iff.mp hm
        rw [hdisj ℓ hk] at h'; cases h'
      have hname_ne₀ : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) → ℓ ≠ ℓ₀ := fun ℓ hn he => by
        rcases hn with hf | hs
        · exact hℓ₀v (he ▸ hfst_v _ hf)
        · exact hℓ₀sp (he ▸ hs)
      have hxs_A : ∀ q ∈ splits.map orient, q.1 ∈ v_fresh.allLoansShr := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact Val.mem_allLoansShr_iff.mpr (horient_fk p hp).1
      have hxs_X : ∀ q ∈ splits.map orient, q.2 ∉ v_fresh.allLoansShr ∧ q.2 ≠ ℓ₀ := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        refine ⟨hfk_ne _ (horient_fk p hp).2, hname_ne₀ _ ?_⟩
        rcases horient p with h | h <;> rw [h]
        · exact .inr (List.mem_map_of_mem hp)
        · exact .inl (List.mem_map_of_mem hp)
      have hxs_LS : ∀ q ∈ splits.map orient, L' q.2 = L' q.1 ∧ S' q.2 = S' q.1 := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        rcases horient p with h | h <;> rw [h]
        · exact ⟨hL'sp p hp, hS'sp p hp⟩
        · exact ⟨(hL'sp p hp).symm, (hS'sp p hp).symm⟩
      have hname_A : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) →
          ℓ ∈ v_fresh.allLoansShr → ℓ ∈ (splits.map orient).map Prod.fst := fun ℓ hn hf' => by
        have key : ∀ p ∈ splits, (ℓ = p.1 ∨ ℓ = p.2) → ℓ ∈ (splits.map orient).map Prod.fst := fun p hp he => by
          refine List.mem_map.mpr ⟨orient p, List.mem_map_of_mem hp, ?_⟩
          have hkk := (horient_fk p hp).1; have hff := (horient_fk p hp).2
          rcases horient p with h | h <;> rw [h] at hkk hff ⊢ <;> rcases he with rfl | rfl
          · rfl
          · exact absurd hf' (hfk_ne _ hff)
          · exact absurd hf' (hfk_ne _ hff)
          · rfl
        rcases hn with hf | hs
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact key p hp (.inl rfl)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact key p hp (.inr rfl)
      have hname_X : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) →
          ℓ ∉ v_fresh.allLoansShr → ℓ ∈ (splits.map orient).map Prod.snd := fun ℓ hn hk => by
        have key : ∀ p ∈ splits, (ℓ = p.1 ∨ ℓ = p.2) → ℓ ∈ (splits.map orient).map Prod.snd := fun p hp he => by
          refine List.mem_map.mpr ⟨orient p, List.mem_map_of_mem hp, ?_⟩
          have hkk := (horient_fk p hp).1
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
      have hFR₁_k : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → FR₁ B₁.absId ℓ = fracsReq B₀.absId ℓ :=
        fun ℓ hk => by
          have hcB : B₁.containsLoanShr ℓ = Bool.true := hB₁c ℓ (by simp [Val.containsLoanShr, hk])
          obtain ⟨B₀', hB₀', hid', hcase'⟩ := hNA B₁ hB₁ ℓ hcB
          have hne0 : ℓ ≠ ℓ₀ := fun he => by
            rcases hk_v ℓ hk with h | h
            · exact hℓ₀v (he ▸ h)
            · exact hℓ₀sp (he ▸ h)
          have hB' : B₀' = B₀ := abs_eq_of_nodup_absId hnd hB₀' hB₀ (by rw [hid'])
          subst hB'
          rcases hcase' with ⟨-, -, h⟩ | ⟨h, -⟩
          · exact h
          · exact absurd h hne0
      let Mr : FracMap := fun ℓ' => if ℓ' ∈ v_fresh.allLoansShr then fracsReq B₀.absId ℓ' else none
      let K : FracMap := fun ℓ =>
        if ℓ ∈ v_fresh.allLoansShr ∧ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd)
        then optQpSub (fracsReq B₀.absId (splitRen splits ℓ)) (swapMap splits (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ) else Mr ℓ
      let gnew : FracMap := fun ℓ =>
        if ℓ = ℓ₀ then optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans K v_fresh))
        else if (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_fresh.allLoansShr then
          optQpSub (fracsReq B₀.absId (splitRen splits ℓ))
            (optQpSub (fracsReq B₀.absId (splitRen splits ℓ)) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ))
        else FR₁ B₃.absId ℓ
      have hname_of : ∀ p ∈ splits, ((orient p).1 ∈ splits.map Prod.fst ∨ (orient p).1 ∈ splits.map Prod.snd) ∧
          ((orient p).2 ∈ splits.map Prod.fst ∨ (orient p).2 ∈ splits.map Prod.snd) := fun p hp => by
        rcases horient p with h | h <;> rw [h]
        · exact ⟨.inl (List.mem_map_of_mem hp), .inr (List.mem_map_of_mem hp)⟩
        · exact ⟨.inr (List.mem_map_of_mem hp), .inl (List.mem_map_of_mem hp)⟩
      have hsum_p : ∀ p ∈ splits, optQpLe (fracsReq B₀.absId p.1)
          (optQpAdd ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2)) := fun p hp => by
        have h' : optQpAdd ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2) = ftot p.1 := by
          rcases horient p with h | h <;> rw [h]
          · exact htot_sp' p hp
          · exact (optQpAdd_comm _ _).trans (htot_sp' p hp)
        rw [h']; exact hFR_le p.1
      have hK : ∀ ℓ, ℓ ∉ (splits.map orient).map Prod.fst → Mr ℓ = K ℓ := fun ℓ hn => by
        have hnot : ¬ (ℓ ∈ v_fresh.allLoansShr ∧ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd)) :=
          fun h' => hn (hname_A ℓ h'.2 h'.1)
        simp only [K]
        split
        · next h' => exact absurd h' hnot
        · rfl
      have hK_or : ∀ p ∈ splits, K (orient p).1 = optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2) :=
        fun p hp => by
          simp only [K, Val.mem_allLoansShr_iff.mpr (horient_fk p hp).1, (hname_of p hp).1, _root_.and_self,
            ↓reduceIte, (horient_src p hp).1, horient_swap p hp]
      have hg_or : ∀ p ∈ splits, gnew (orient p).2 =
          optQpSub (fracsReq B₀.absId p.1) (optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2)) :=
        fun p hp => by
          simp only [gnew, hname_ne₀ _ (hname_of p hp).2, (hname_of p hp).2, hfk_ne _ (horient_fk p hp).2,
            not_false_eq_true, _root_.and_self, ↓reduceIte, (horient_src p hp).2]
      have hbal : ∀ q ∈ splits.map orient,
          optQpAdd (K q.1) (gnew q.2) = optQpAdd (Mr q.1) (FR₁ B₃.absId q.2) := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have hfm : (orient p).1 ∈ v_fresh.allLoansShr := Val.mem_allLoansShr_iff.mpr (horient_fk p hp).1
        have hM1 : Mr (orient p).1 = fracsReq B₀.absId (orient p).1 := by simp only [Mr, hfm, ↓reduceIte]
        have hF2 : FR₁ B₃.absId (orient p).2 = fracsReq B₀.absId (orient p).2 := by
          rw [← hid₃]; exact hFR₁_k _ (horient_fk p hp).2
        rw [hK_or p hp, hg_or p hp, (rblg_min_split _ _ _ (hsum_p p hp)).2.2, hM1, hF2]
        have hsnd : fracsReq B₀.absId p.2 = none := hFR_snd p.2 (List.mem_map_of_mem hp)
        rcases horient p with h | h <;> simp only [h, hsnd, optQpAdd_none_left, optQpAdd_none_right]
      have hg'₀ : FR₁ B₃.absId ℓ₀ = optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans Mr v_fresh)) := by
        rw [← hid₃]; exact hFR₁ℓ₀
      have hg₀ : gnew ℓ₀ = optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans K v_fresh)) := by
        simp only [gnew, ↓reduceIte]
      have hgo : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ∉ (splits.map orient).map Prod.snd → FR₁ B₃.absId ℓ = gnew ℓ :=
        fun ℓ h0 h2 => by
          have hnot : ¬ ((ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_fresh.allLoansShr) :=
            fun h' => h2 (hname_X ℓ h'.1 h'.2)
          simp only [gnew, h0, ↓reduceIte]
          split
          · next h' => exact absurd h' hnot
          · rfl
      have hdom : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ (splits.map orient).map Prod.snd) → (gnew ℓ).isSome = Bool.true →
          B₃.containsLoanShr ℓ = Bool.true := fun ℓ hℓ _ => by
        rw [hB₃c]
        rcases hℓ with rfl | hs
        · exact hB₁c _ (by simp [Val.containsLoanShr])
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact hB₁c _ (by simp [Val.containsLoanShr, (horient_fk p hp).2])
      have hℓ₀f : ℓ₀ ∉ v_fresh.allLoansShr := fun hm => hf_ne₀ ℓ₀ (Val.mem_allLoansShr_iff.mp hm) rfl
      have hB₀v : ∀ ℓ ∈ v.allLoansShr, B₀.containsLoanShr ℓ = Bool.true := fun ℓ hm =>
        List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
          rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])⟩
      ihave Habs₄ := (rblg_stage2_abs_nested (GF := GF) (M := M) (ρ := ρ') (ctx := ctx')
          (FR := FR₁) (FO := FO₃)
          (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
          hnd₃ hB₃ hS'₀ (SharedReborrowVal.noBorrowMutVal hpart).2.2 hmf hnd_f hℓ₀f
          (splits.map orient) hxs_A hxs_X hxs_nd₁ hxs_nd₂ hxs_LS (Y := fracsReq B₀.absId ℓ₀) hK hbal hg₀ hg'₀
          hgo hdom) $$ [Habs₃]
      · isplitl []; · iexact Haddr₀'
        isplitl []; · iexact HNf
        iexact Habs₃
      iexists LE₁, (fun a => if a == B₃.absId then gnew else FR₁ a)
      isplitl []
      · ipureintro
        refine ⟨fun ℓ ⟨id, w, hg, hc⟩ => ?_, fun B' hB' ℓ hc => ?_⟩
        · obtain ⟨w₁, hg₁, hr₁⟩ := hrbv.env_bwd hg
          have hc₁ : w₁.containsLoanShr ℓ = Bool.true := by rw [← (rb_valRewrites_props hr₁).2.1 ℓ]; exact hc
          have hnoenv : ∀ ℓ', 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ' →
              ¬ ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ' = Bool.true := fun ℓ' hpos ⟨id', w', hg', hc'⟩ => by
            rw [rblg_abs_hole_no_env hia hlook huniq (hwf.uniqueLoanShr ℓ') hpos id' w' hg'] at hc'; cases hc'
          rcases hNE ℓ ⟨id, w₁, hg₁, hc₁⟩ with ⟨hℓ0, hns, hexl, hfe⟩ | ⟨-, hexl, -⟩ | ⟨hs, hexl, -⟩
          · have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hnoenv ℓ (hpos_node ℓ (hfst_v ℓ hf)) hexl
            have hℓ1 : ℓ ≠ ℓ₁ := by
              obtain ⟨id', w', hg', hc'⟩ := hexl
              exact hfr ℓ (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc'⟩)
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
          obtain ⟨B₀', hB₀', hid₀', hcase⟩ := hNA B₁' hB₁' ℓ hc₁
          have hnf' : ℓ ∉ v_fresh.allLoansShr := fun hf' => by
            have hnk : v_keep.containsLoanShr ℓ = Bool.false := by
              cases h' : v_keep.containsLoanShr ℓ
              · rfl
              · exact absurd hf' (hfk_ne ℓ h')
            rcases hf_v ℓ (Val.mem_allLoansShr_iff.mp hf') with hv' | hs
            · exact hmovedv ℓ hv' hnk hcl₁
            · exact hmoved_sp ℓ hs hnk hcl₁
          have hother : ℓ ≠ ℓ₀ → ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
              optQpLe (FR₁ B'.absId ℓ) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ) := fun hℓ0 hnf hns => by
            rw [← hid₁']
            rcases hcase with ⟨-, hcs, hfr₀⟩ | ⟨h0, -⟩
            · have hc₀' := hcs.resolve_right hns
              have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ (.inr ⟨B₀', hB₀', RegionAbs.containsLoan_of_containsLoanShr hc₀'⟩)
              rw [hfr₀, htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])]
              exact hshr_a ℓ B₀' hB₀' hc₀'
            · exact absurd h0 hℓ0
          by_cases hBB : B'.absId = B₃.absId
          · simp only [hBB, beq_self_eq_true, ↓reduceIte]
            by_cases h0 : ℓ = ℓ₀
            · rw [h0, hg₀, htot₀']
              refine optQpLe_trans (rblg_optQpLe_add_right (hFR_le ℓ₀))
                (rblg_optQpLe_addN (embedLoans_mono (F := K) (G := Gf) fun ℓ' hf' => ?_))
              have hfm : ℓ' ∈ v_fresh.allLoansShr := Val.mem_allLoansShr_iff.mpr hf'
              rw [hGf_nt ℓ' hfm]
              by_cases hn : ℓ' ∈ splits.map Prod.fst ∨ ℓ' ∈ splits.map Prod.snd
              · obtain ⟨q, hq, hq1⟩ := List.mem_map.mp (hname_A ℓ' hn hfm)
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                subst hq1
                rw [hK_or p hp]; exact (rblg_min_split _ _ _ (hsum_p p hp)).1
              · have hf : ℓ' ∉ splits.map Prod.fst := fun h' => hn (.inl h')
                have hs : ℓ' ∉ splits.map Prod.snd := fun h' => hn (.inr h')
                have hv' : ℓ' ∈ v.allLoansShr := (hf_v ℓ' hf').resolve_right hs
                have h0' : ℓ' ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
                have h1' : ℓ' ≠ ℓ₁ := hv_ne₁ ℓ' hv'
                have hKM : K ℓ' = fracsReq B₀.absId ℓ' := by
                  simp only [K, Mr, hfm, hf, hs, _root_.or_self, _root_.and_false, ↓reduceIte]
                rw [hKM, htot' ℓ' (by simp [h0', hf]) (by simp [h1', hs])]
                exact hFR_le ℓ'
            · by_cases hX : (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_fresh.allLoansShr
              · obtain ⟨q, hq, hq2⟩ := List.mem_map.mp (hname_X ℓ hX.1 hX.2)
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                subst hq2
                rw [hg_or p hp]; exact (rblg_min_split _ _ _ (hsum_p p hp)).2.1
              · have hn : ¬ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) := fun h' => hX ⟨h', hnf'⟩
                rw [← hgo ℓ h0 (fun h' => hn (rblg_orient_names orient horient (.inr h'))), ← hBB]
                exact hother h0 (fun h' => hn (.inl h')) (fun h' => hn (.inr h'))
          · simp only [beq_false_of_ne hBB, Bool.false_eq_true, ↓reduceIte]
            have hsame : ∀ ℓ', B₀'.containsLoanShr ℓ' = Bool.true → B₀.containsLoanShr ℓ' = Bool.true → False :=
              fun ℓ' c₁ c₂ => hBB (by
                rw [← hid₁', ← hid₀', rblg_abs_same (hwf.uniqueLoanShr ℓ') hB₀' hB₀ c₁ c₂]; exact hid₃)
            by_cases h0 : ℓ = ℓ₀
            · rcases hcase with ⟨h0', -⟩ | ⟨-, hc₀', -, -⟩
              · exact absurd h0 h0'
              · exact (hsame ℓ₀ hc₀' hc₀).elim
            · by_cases hf : ℓ ∈ splits.map Prod.fst
              · rcases hcase with ⟨-, hcs, -⟩ | ⟨h0', -⟩
                · have hns : ℓ ∉ splits.map Prod.snd := fun hs => by
                    obtain ⟨q₁, hq₁, he₁⟩ := List.mem_map.mp hf
                    obtain ⟨q₂, hq₂, he₂⟩ := List.mem_map.mp hs
                    exact hsp_disj q₂ hq₂ q₁ hq₁ (he₂.trans he₁.symm)
                  exact (hsame ℓ (hcs.resolve_right hns) (hB₀v ℓ (hfst_v ℓ hf))).elim
                · exact absurd h0' h0
              · by_cases hs : ℓ ∈ splits.map Prod.snd
                · rw [← hid₁']
                  rcases hcase with ⟨-, -, hfr₀⟩ | ⟨h0', -⟩
                  · have hnone : fracsReq B₀'.absId ℓ = none := by
                      cases hq : fracsReq B₀'.absId ℓ with
                      | none => rfl
                      | some _ =>
                        exact absurd (.inr ⟨B₀', hB₀', RegionAbs.containsLoan_of_containsLoanShr
                          (hreqdom B₀' hB₀' ℓ (by simp [hq]))⟩) (hfr_sp' ℓ hs)
                    rw [hfr₀, hnone]; trivial
                  · exact absurd h0' h0
                · exact hother h0 hf hs
      isplitl [Henv₃]; · iexact Henv₃
      · iexact Habs₄
  icases Hst2 with ⟨%LE₃, %FR₃, ⟨%hE3, %hA3⟩, Henv₄, Habs₄⟩
  have hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    simp [fA] at h
  have hcbrA : ∀ ℓ, (FracMap.add (FracMap.single ℓ₀ (r.addN D)) fA ℓ).isSome =
      RegionAbs.containsTopBorrowShrRes ℓ A_new := fun ℓ => by
    rw [FracMap.isSome_add]
    by_cases h0 : ℓ = ℓ₀
    · rw [h0]; simp [A_new, RegionAbs.containsTopBorrowShrRes, Val.containsTopBorrowShrRes]
    · simp [A_new, RegionAbs.containsTopBorrowShrRes, Val.containsTopBorrowShrRes, fA,
        beq_false_of_ne h0, beq_false_of_ne (Ne.symm h0)]
  have hmutA : regionAbsLoanMutTys A_new = [] := by
    simp [A_new, regionAbsLoanMutTys, activeLoanMutTys, hf_lmt]
  have hborA : regionAbsBorrowMutTys A_new = [] := by
    simp [A_new, regionAbsBorrowMutTys, activeBorrowMutTys, hf_bmt]
  have hGf_dom : ∀ ℓ, (Gf ℓ).isSome = Bool.true → ℓ ∈ v_fresh.allLoansShr := fun ℓ h => by
    simp only [Gf] at h; split at h
    · assumption
    · simp at h
  have hℓ₁f : ℓ₁ ∉ v_fresh.allLoansShr := fun hm => hf_ne₁ ℓ₁ (Val.mem_allLoansShr_iff.mp hm) rfl
  have hcons_new : ctx'.consumers absId = [] := by simp [ctx']
  ihave HA := (rblg_newAbs_entry_nested (GF := GF) (M := M) (ρ := ρ') (L := L') (S := S')
      (ctx := ctx') (absId := absId) (regions := regions) (τ := v_keep.ty) (r := r) (Gk := Gf) (fA := fA)
      (ℓ₀ := ℓ₁) (ℓ₁ := ℓ₀) (v_k := v_fresh)
      hL'₁.symm hS'₁.symm (hS'₁.trans hS'₀) (by simp [ρ', clo]) hls hcovA
      (SharedReborrowVal.noBorrowMutVal hpart).2.2 hmf hnd_f hℓ₁f hGf_dom hcbrA hmutA hborA
      hcons_new hnoStaticReg) $$ [HagF HfA]
  · isplitl []; · iexact HagF
    iexact HfA
  let FR'' : AbsId → FracMap := fun a => if a == absId then FracMap.add (FracMap.single ℓ₁ r) Gf else FR₃ a
  have hu₁ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := fun ℓ =>
    hrbv.atMostOne_bwd (fun x y hr => (rb_valRewrites_props hr).2.2.2.2.2.1 ℓ) (hu₃ ℓ)
  have hk_none : ∀ ℓ, ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → v_keep.containsLoanShr ℓ = Bool.false :=
    fun ℓ hnv hns => by
      cases hc : v_keep.containsLoanShr ℓ
      · rfl
      · exact absurd (hk_v ℓ hc) (fun h => h.elim hnv hns)
  have hf_none : ∀ ℓ, ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → v_fresh.containsLoanShr ℓ = Bool.false :=
    fun ℓ hnv hns => by
      cases hc : v_fresh.containsLoanShr ℓ
      · rfl
      · exact absurd (hf_v ℓ hc) (fun h => h.elim hnv hns)
  have hf1₀ : Ω₁.findSharedLoanVal? ℓ₀ = some v_keep :=
    State.findSharedLoanVal?_of_lookup_loanShr (hu₁ ℓ₀) (State.lookup_of_update hupd)
      (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
  obtain ⟨w₀k, hf3₀, hvr₀⟩ : ∃ w, Ω₃.findSharedLoanVal? ℓ₀ = some w ∧
      ValRewrites ((ℓ₀, ℓ₁) :: splits) v_keep w := by
    have hrel₁ := hrbv.findSharedLoanVal? (hu₁ ℓ₀)
    rw [hf1₀] at hrel₁
    cases hf : Ω₃.findSharedLoanVal? ℓ₀ with
    | none => rw [hf] at hrel₁; exact hrel₁.elim
    | some w => rw [hf] at hrel₁; exact ⟨w, rfl, hrel₁⟩
  have fo₀ : (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ₀ = some w₀k := by
    rw [rb_find_pushAbs_none (by simp [A_new, Val.findSharedLoan?, beq_false_of_ne hne,
      rb_findSharedLoan?_none (hf_none ℓ₀ hℓ₀v hℓ₀sp)])]
    exact hf3₀
  have hno₁Ω₁ : ¬ Ω₁.containsLoanShr ℓ₁ := by
    have hz : IsZeroOf (Val.countLoanShr ℓ₁) Ω_l := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfreshLoan (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ₁) hz hlook
      hupd huniq ?_)
    rw [hz_vk ℓ₁ hne (hk_none ℓ₁ hℓ₁v hℓ₁sp)]; exact Nat.zero_le _
  have hf3₁ : Ω₃.findSharedLoanVal? ℓ₁ = none := by
    cases hf : Ω₃.findSharedLoanVal? ℓ₁ with
    | none => rfl
    | some w => exact absurd ((hrbv.contains_iff (P := fun w => w.containsLoanShr ℓ₁)
        (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ₁)).mp (rb_cls_of_find hf)) hno₁Ω₁
  have fo₁ : (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ₁ = some v_fresh :=
    rb_find_pushAbs_some hf3₁ (by simp only [A_new, List.findSome?_cons, Val.findSharedLoan?, beq_self_eq_true, ↓reduceIte])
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
      rblgOptRel ℓ₀ ℓ₀ ((ℓ₀, ℓ₁) :: splits) v v_keep (Ω_l.findSharedLoanVal? ℓ)
        ((Ω₃.pushAbs A_new).findSharedLoanVal? ℓ) := fun ℓ hf hs hnv => by
    obtain ⟨h0, -⟩ := hPf' ℓ hf
    obtain ⟨h1, hns⟩ := hPs' ℓ hs
    rw [rb_find_pushAbs_none (by simp [A_new, Val.findSharedLoan?, beq_false_of_ne (Ne.symm h1),
      rb_findSharedLoan?_none (hf_none ℓ hnv hns)])]
    exact RblgStRen.findSharedLoanVal?_keep hpart hst hf hs h0 h0 hnv hns (hwf.uniqueLoanShr ℓ)
  have hcls₃_f : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ¬ Ω₃.containsLoanShr ℓ := fun ℓ hfc h => by
    have h1 := (hrbv.contains_iff (P := fun w => w.containsLoanShr ℓ)
      (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ)).mp h
    have hnk : v_keep.containsLoanShr ℓ = Bool.false := by
      cases hk : v_keep.containsLoanShr ℓ
      · rfl
      · rw [hdisj ℓ hk] at hfc; cases hfc
    rcases hf_v ℓ hfc with hv' | hs
    · exact hmovedv ℓ hv' hnk h1
    · exact hmoved_sp ℓ hs hnk h1
  have fo_f : ∀ ℓ w_f, v_fresh.findSharedLoan? ℓ = some w_f →
      (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ = some w_f := fun ℓ w_f hf => by
    have hc := val_containsLoanShr_of_findSharedLoan? hf
    have hn3 : Ω₃.findSharedLoanVal? ℓ = none := by
      cases h3 : Ω₃.findSharedLoanVal? ℓ with
      | none => rfl
      | some _ => exact absurd (rb_cls_of_find h3) (hcls₃_f ℓ hc)
    exact rb_find_pushAbs_some hn3 (by
      simp only [A_new, List.findSome?_cons, Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hf_ne₁ ℓ hc)),
        Bool.false_eq_true, ↓reduceIte, hf])
  have hk_ne₀ : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ := fun ℓ hk he => by
    rcases hk_v ℓ hk with h | h
    · exact hℓ₀v (he ▸ h)
    · exact hℓ₀sp (he ▸ h)
  have hk_ne₁ : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hk he => by
    rcases hk_v ℓ hk with h | h
    · exact hv_ne₁ ℓ h he
    · exact hℓ₁sp (he ▸ h)
  have fo_k : ∀ ℓ w_k, v_keep.findSharedLoan? ℓ = some w_k →
      ∃ w₃, (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ = some w₃ ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) w_k w₃ :=
    fun ℓ w_k hf => by
      have hc := val_containsLoanShr_of_findSharedLoan? hf
      have hf1 : Ω₁.findSharedLoanVal? ℓ = some w_k :=
        State.findSharedLoanVal?_of_lookup (hu₁ ℓ) (State.lookup_of_update hupd)
          (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
          (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hk_ne₀ ℓ hc)), hf])
      have hrel₁ := hrbv.findSharedLoanVal? (hu₁ ℓ)
      rw [hf1] at hrel₁
      rw [rb_find_pushAbs_none (by simp [A_new, Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hk_ne₁ ℓ hc)),
        rb_findSharedLoan?_none (hdisj ℓ hc)])]
      cases h3 : Ω₃.findSharedLoanVal? ℓ with
      | none => rw [h3] at hrel₁; exact hrel₁.elim
      | some w => rw [h3] at hrel₁; exact ⟨w, rfl, hrel₁⟩
  have hcls_bwd : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      (Ω₃.pushAbs A_new).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hf hs h => by
    obtain ⟨h0, -⟩ := hPf' ℓ hf
    obtain ⟨h1, hns⟩ := hPs' ℓ hs
    by_cases hv : ℓ ∈ v.allLoansShr
    · exact hv_cls ℓ hv
    · rcases (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsLoanShr ℓ)).mp h with h' | h'
      · exact (hst.contains_iff (P := fun w => w.containsLoanShr ℓ)
          (fun x y hr => (RblgRen.props_keep hpart hr).1 ℓ hf hs h0 h0 hv hns)).mp h'
      · simp [A_new, Val.containsLoanShr, beq_false_of_ne h1, hf_none ℓ hv hns] at h'
  have hclm : ∀ ℓ, (Ω₃.pushAbs A_new).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := fun ℓ h => by
    rcases (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsLoanMut ℓ)).mp h with h' | h'
    · exact (hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
        (fun x y hr => (RblgRen.props_keep hpart hr).2.1 ℓ)).mp h'
    · simp [A_new, Val.containsLoanMut, hgf_lm ℓ] at h'
  have hcbr : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      Ω_l.containsBorrowShrRes ℓ → (Ω₃.pushAbs A_new).containsBorrowShrRes ℓ := fun ℓ hf hs h =>
    (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsBorrowShrRes ℓ)).mpr
      (.inl ((hst.contains_iff (P := fun w => w.containsBorrowShrRes ℓ)
        (fun x y hr => (RblgRen.props_keep hpart hr).2.2.1 ℓ hf hs)).mpr h))
  have hcl : ∀ ℓ, ¬ Ω_l.containsLoanShr ℓ → Ω_l.containsLoan ℓ → (Ω₃.pushAbs A_new).containsLoan ℓ :=
    fun ℓ hns' h => by
      have hnv : ℓ ∉ v.allLoansShr := fun hv => hns' (hv_cls ℓ hv)
      have h0 : ℓ ≠ ℓ₀ := fun he => hns' (he ▸ hcs₀)
      have h1 : ℓ ≠ ℓ₁ := hfr ℓ h
      have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs h
      have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hnv (hfst_v ℓ hf)
      rcases (State.containsLoan_iff_five Ω_l ℓ).mp h with hls' | hcbr' | hcm' | hbm' | ⟨A, hA, hkp⟩
      · exact absurd hls' hns'
      · exact (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inl (hcbr ℓ (hPf ℓ h0 hnf) (hPs ℓ h1 hns) hcbr')))
      · refine (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inr (.inl ?_)))
        exact (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsLoanMut ℓ)).mpr
          (.inl ((hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
            (fun x y hr => (RblgRen.props_keep hpart hr).2.1 ℓ)).mpr hcm'))
      · refine (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inr (.inr (.inl ?_))))
        exact (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsBorrowMut ℓ)).mpr
          (.inl ((hst.contains_iff (P := fun w => w.containsBorrowMut ℓ)
            (fun x y hr => (RblgRen.props_keep hpart hr).2.2.2.1 ℓ)).mpr hbm'))
      · refine (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inr (.inr (.inr ?_))))
        have hm : (A.absId, A.projs) ∈ Ω_l.abs.map (fun A => (A.absId, A.projs)) :=
          List.mem_map_of_mem hA
        rw [← hprojs_id₃] at hm
        obtain ⟨A', hA', heq⟩ := List.mem_map.mp hm
        refine ⟨A', ?_, ?_⟩
        · simp [State.pushAbs, hA']
        · have hp_eq : A'.projs = A.projs := (Prod.mk.inj heq).2
          simpa [RegionAbs.containsProjsLoan, hp_eq] using hkp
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
  have hfind_tr : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv? : Option DataVal},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ (ℓ₀, ℓ₁) :: splits) → Ω_l.findSharedLoanVal? ℓ_s = some w →
      EvalValData Ω_l ρ.vars w hv? →
      ∃ w_d, (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ_d = some w_d ∧
        (RblgRen ℓ₀ ℓ₀ ((ℓ₀, ℓ₁) :: splits) v v_keep w w_d ∨
         ∃ w_k w_f sp, SharedReborrowVal Ω_l w w_k w_f sp ∧
           (ValRewrites ((ℓ₀, ℓ₁) :: splits) w_k w_d ∨
            (∃ hv, hv? = some hv ∧ SrvBound ρ'.vars w_f hv ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) w_f w_d))) := by
    intro ℓ_s ℓ_d w hv? hor hf hev
    rcases hor with heq | hp
    · rw [← heq] at hf
      by_cases h0 : ℓ_d = ℓ₀
      · rw [h0] at hf ⊢
        have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
        subst hwv
        exact ⟨w₀k, fo₀, .inr ⟨v_keep, v_fresh, splits, hpart, .inl hvr₀⟩⟩
      · by_cases hv : ℓ_d ∈ v.allLoansShr
        · obtain ⟨w', hw'⟩ := rblg_find_of_cls (Val.mem_allLoansShr_iff.mp hv)
          have hww : w = w' := Option.some.inj (hf.symm.trans (hfl_v ℓ_d w' hv hw'))
          subst hww
          obtain ⟨w_k, w_f, sp, hv_w, hsrv, hev_w', hb_f, hcase⟩ :=
            SharedReborrowVal.eval_bound_sub hpart hnodupInner hnodupSplits hdisj_sp hev_v hbound hw'
          rcases hcase with ⟨hk, -⟩ | ⟨hfr', -⟩ | ⟨ℓ_r, -, hk, -, -, -⟩ | ⟨ℓ_r, -, hfr', -, -, -⟩
          · obtain ⟨w₃, hfo, hvr⟩ := fo_k ℓ_d w_k hk
            exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inl hvr⟩⟩
          · exact ⟨w_f, fo_f ℓ_d w_f hfr', .inr ⟨w_k, w_f, sp, hsrv,
              .inr ⟨hv_w, EvalValData.det hev hev_w', hb_f, rb_valRewrites_refl _ _⟩⟩⟩
          · obtain ⟨w₃, hfo, hvr⟩ := fo_k ℓ_d w_k hk
            exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inl hvr⟩⟩
          · exact ⟨w_f, fo_f ℓ_d w_f hfr', .inr ⟨w_k, w_f, sp, hsrv,
              .inr ⟨hv_w, EvalValData.det hev hev_w', hb_f, rb_valRewrites_refl _ _⟩⟩⟩
        · have hcl' := containsLoan_of_findSharedLoanVal? hf (.inl rfl)
          have h1 : ℓ_d ≠ ℓ₁ := hfr ℓ_d hcl'
          have hns : ℓ_d ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ_d hs hcl'
          have hnf : ℓ_d ∉ splits.map Prod.fst := fun hf' => hv (hfst_v ℓ_d hf')
          have hrelf := fo_o ℓ_d (hPf ℓ_d h0 hnf) (hPs ℓ_d h1 hns) hv
          rw [hf] at hrelf
          cases hfo : (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ_d with
          | none => rw [hfo] at hrelf; exact hrelf.elim
          | some w' => rw [hfo] at hrelf; exact ⟨w', rfl, .inl hrelf⟩
    · rcases List.mem_cons.mp hp with hp0 | hps
      · simp only [Prod.mk.injEq] at hp0
        rw [hp0.1] at hf; rw [hp0.2]
        have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
        subst hwv
        exact ⟨v_fresh, fo₁, .inr ⟨v_keep, v_fresh, splits, hpart,
          .inr ⟨hv_s, EvalValData.det hev hev_v, hbound, rb_valRewrites_refl _ _⟩⟩⟩
      · have hvs : ℓ_s ∈ v.allLoansShr := hfst_v ℓ_s (List.mem_map_of_mem hps)
        obtain ⟨w', hw'⟩ := rblg_find_of_cls (Val.mem_allLoansShr_iff.mp hvs)
        have hww : w = w' := Option.some.inj (hf.symm.trans (hfl_v ℓ_s w' hvs hw'))
        subst hww
        obtain ⟨w_k, w_f, sp, hv_w, hsrv, hev_w', hb_f, hcase⟩ :=
          SharedReborrowVal.eval_bound_split hpart hnodupInner hnodupSplits hdisj_sp hev_v hbound hps hw'
        rcases hcase with ⟨-, hfr'⟩ | ⟨-, hk⟩
        · exact ⟨w_f, fo_f ℓ_d w_f hfr', .inr ⟨w_k, w_f, sp, hsrv,
            .inr ⟨hv_w, EvalValData.det hev hev_w', hb_f, rb_valRewrites_refl _ _⟩⟩⟩
        · obtain ⟨w₃, hfo, hvr⟩ := fo_k ℓ_d w_k hk
          exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inl hvr⟩⟩
  have hagree_tr : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv : DataVal},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ (ℓ₀, ℓ₁) :: splits) → Ω_l.findSharedLoanVal? ℓ_s = some w →
      EvalValData Ω_l ρ.vars w (some hv) →
      ∃ w_d, (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ_d = some w_d ∧ EvalValData (Ω₃.pushAbs A_new) ρ'.vars w_d (some hv) := by
    intro ℓ_s ℓ_d w hv hor hfw' hew
    have hns_w : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
      hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfw' hc)
    obtain ⟨w_d, hfd, hcase⟩ := hfind_tr hor hfw' hew
    refine ⟨w_d, hfd, ?_⟩
    have ht := rblb_evalVal_transport (ℓ₁ := ℓ₁) hpart hev_v hbound hfind_tr hρ_sym hns_w hew
    rcases hcase with hr | ⟨w_k, w_f, sp, hsrv, hr | ⟨hv', hhv, hb, hr⟩⟩
    · exact ht.1 w_d hr
    · exact (ht.2 w_k w_f sp hsrv).1 w_d hr
    · cases hhv; exact (ht.2 w_k w_f sp hsrv).2 _ rfl hb w_d hr
  have hedges' : HandoffEdgesWF (Ω₃.pushAbs A_new) edges :=
    HandoffEdgesWF.of_rblg_pushAbs hedges hwaits_id₃
  have hexOuts_new : edgesExtraOuts edges absId = [] := edgesExtraOuts_fresh_absId hedges hfreshAbs
  have hexIns_new : edgesExtraIns edges absId = [] := edgesExtraIns_fresh_absId hedges hfreshAbs
  have hexShrOuts_new : edgesExtraShrOuts edges absId = [] := edgesExtraShrOuts_fresh_absId hedges hfreshAbs
  have hexShrIns_new : edgesExtraShrIns edges absId = [] := edgesExtraShrIns_fresh_absId hedges hfreshAbs
  imodintro
  isplitl [Hth]; · iexact Hth
  iexists ρ'
  isplitl []
  · ipureintro; exact hwf'
  isplitr [Hwp']
  · dsimp only [OwnStateNestedBaseFrameAt, OwnStateNested]
    iexists L', S', S_sym, uMap, FE₃, LE₃, FR'', FO'', pool₃, ls₃
    isplitl []
    · ipureintro
      refine extSymCtxPin_reborrow hpin hpart hfind_v hupd (.inr rfl) hrbv hprojs_id₃ rfl ?_
      intro w hw σ hpb hnv
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · have hcon : Ω_l.containsSym σ := let ⟨B, hB, τ, R, hp⟩ := hpb; .inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩
        have hv_f : v.containsSym σ = Bool.false :=
          Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_findSharedLoanVal? hfind_v hc)
        simpa [Val.containsSym] using (srv_containsSym_false hpart hcon hv_f).2
    iexists edges
    isplitl []
    · ipureintro
      refine ⟨⟨?_, hperm_sb.nodup_iff.mpr hsb_nd, fun σ hσ => hsb_dom σ (hperm_sb.mem_iff.mp hσ), ?_, hls₃, hcov₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hedges'⟩
      · dsimp only [State.pushAbs]
        rw [List.map_append, List.map_singleton, List.nodup_append, hids₃, hids₂, hids₁]
        refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
        exact hfreshAbs ⟨B, hB, heq⟩
      · intro A hA p hp hnp
        dsimp only [State.pushAbs] at hA
        rcases List.mem_append.mp hA with hA | hA
        · have hm : (A.absId, A.projs) ∈ Ω_l.abs.map (fun A => (A.absId, A.projs)) := by
            rw [← hprojs_id₃]; exact List.mem_map_of_mem hA
          obtain ⟨A₀, hA₀, heq⟩ := List.mem_map.mp hm
          have hp0 : p ∈ A₀.projs := (Prod.mk.inj heq).2 ▸ hp
          exact hprojs_dom A₀ hA₀ p hp0 hnp
        · rw [List.mem_singleton] at hA; subst hA; cases hp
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
          by_cases hℓ1 : ℓ = ℓ₁
          · subst ℓ
            have hGf₁ : Gf ℓ₁ = none := by simp only [Gf, hℓ₁f, ↓reduceIte]
            rw [htot₁']
            simp only [FR'', beq_self_eq_true, ↓reduceIte, FracMap.add_apply, FracMap.single_apply, hGf₁,
              optQpAdd_none_right]
            exact optQpLe_refl _
          · have hfc : v_fresh.containsLoanShr ℓ = Bool.true := by
              simpa [A_new, RegionAbs.containsLoanShr, Val.containsLoanShr, beq_false_of_ne hℓ1] using hc
            have hm := Val.mem_allLoansShr_iff.mpr hfc
            rw [← hGf_nt ℓ hm]
            simp only [FR'', ↓reduceIte, FracMap.add_apply, FracMap.single_apply, beq_iff_eq,
              hℓ1, optQpAdd_none_left]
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
          have hvv : v_shr = v_fresh := (Option.some.inj hf).symm
          subst v_shr
          exact ⟨u_pl, hv_s, by rw [hS'₁, hS'₀], hns_u, hmf⟩
        · by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            rw [fo₀] at hf
            have hvv : v_shr = w₀k := (Option.some.inj hf).symm
            subst v_shr
            exact ⟨u_pl, hv_s, hS'₀, hns_u, ValMatchesLLBCShr.of_valRewrites hLSP hvr₀ hmk⟩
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
                  have hm1 : ValMatchesLLBCShr L' S' ρ'.vars w u hv' S_sym :=
                    ValMatchesLLBCShr.congr_env (fun σ hc => (hρ_sym σ (not_freshSym_of_findSharedLoanVal? hfl hc)).symm)
                      (ValMatchesLLBCShr.congr_shrCtx (fun ℓ' hc =>
                        (hS'_ne ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc))).symm)
                      (ValMatchesLLBCShr.congr_loanMap (fun ℓ' hc =>
                        (hL'_ne ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc))).symm) hmw))
                  exact RblgRen.valMatchesLLBC_keep hpart hLSP hS'sp rfl hS'₀ hrelf hm1
              · obtain ⟨w, hw⟩ := rblg_find_of_cls hfc
                rw [fo_f ℓ w hw] at hf; cases hf
                exact hsubf ℓ _ hw
            · obtain ⟨w, hw⟩ := rblg_find_of_cls hkc
              obtain ⟨w₃, hfo, hvr⟩ := fo_k ℓ w hw
              rw [hfo] at hf; cases hf
              obtain ⟨u, hv', hSℓ, hnsu, hmw⟩ := hsubk ℓ w hw
              exact ⟨u, hv', hSℓ, hnsu, ValMatchesLLBCShr.of_valRewrites hLSP hvr hmw⟩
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
      · intro P hP
        dsimp only [State.pushAbs] at hP
        rcases List.mem_append.mp hP with hP | hP
        · have hne : P.absId ≠ absId := hne_abs P hP
          have hm : (P.absId, P.edgeOutTys) ∈ Ω_l.abs.map (fun A => (A.absId, A.edgeOutTys)) := by
            rw [← hchild_id₃]; exact List.mem_map_of_mem hP
          obtain ⟨P₀, hP₀, heq⟩ := List.mem_map.mp hm
          obtain ⟨hid, hed⟩ := Prod.mk.inj heq
          obtain ⟨hnd_c, hiff_c, hct_c, hcon_c⟩ := hdag P₀ hP₀
          refine ⟨by simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rw [← hid]; exact hnd_c,
            fun cid => ?_,
            fun cid => by
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              rw [← hid, hct_c cid]
              simp [RegionAbs.edgeOutTysFor, hed],
            by
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              rw [← hid, hcon_c]
              simp [RegionAbs.consumers, hed]⟩
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          rw [← hid, hiff_c cid]
          constructor
          · rintro ⟨C₀, hC₀, rfl, hwait₀⟩
            have hmC : (C₀.absId, C₀.waitsOn) ∈ Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) := by
              rw [hwaits_id₃]; exact List.mem_map_of_mem hC₀
            obtain ⟨C, hC, heqC⟩ := List.mem_map.mp hmC
            exact ⟨C, by simp [State.pushAbs, hC], (Prod.mk.inj heqC).1,
              by rw [(Prod.mk.inj heqC).2]; exact hwait₀⟩
          · rintro ⟨C, hC, rfl, hwait⟩
            simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
            rcases hC with hC | rfl
            · have hmC : (C.absId, C.waitsOn) ∈ Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) := by
                rw [← hwaits_id₃]; exact List.mem_map_of_mem hC
              obtain ⟨C₀, hC₀, heqC⟩ := List.mem_map.mp hmC
              exact ⟨C₀, hC₀, (Prod.mk.inj heqC).1,
                by rw [(Prod.mk.inj heqC).2]; exact hwait⟩
            · dsimp only [A_new] at hwait; cases hwait
        · rw [List.mem_singleton] at hP; subst P
          refine ⟨by dsimp only [ctx', A_new]; simp,
            fun cid => ⟨fun hc => by dsimp only [ctx', A_new] at hc; simp at hc, ?_⟩,
            fun cid => by dsimp only [ctx', A_new]; simp [RegionAbs.edgeOutTysFor],
            by dsimp only [ctx', A_new]; simp [RegionAbs.consumers]⟩
          rintro ⟨C, hC, _, hwait⟩
          simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
          rcases hC with hC | rfl
          · have hmC : (C.absId, C.waitsOn) ∈ Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) := by
              rw [← hwaits_id₃]; exact List.mem_map_of_mem hC
            obtain ⟨C₀, hC₀, heqC⟩ := List.mem_map.mp hmC
            have hwait₀ : absId ∈ C₀.waitsOn := by rw [(Prod.mk.inj heqC).2]; exact hwait
            obtain ⟨X, hX, hXid⟩ := hwf.waitsOnWF.targets_exist C₀ hC₀ absId hwait₀
            exact False.elim (hfreshAbs ⟨X, hX, hXid⟩)
          · dsimp only [A_new] at hwait; cases hwait
    isplitl [Henv₄]
    · dsimp only [State.pushAbs]; iexact Henv₄
    isplitl [Habs₄ HA]
    · dsimp only [State.pushAbs]
      iapply (OwnAbsListNested.pushAbs Ω₃.abs A_new (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges)).mpr
      isplitl [Habs₄]
      · iapply (OwnAbsListNested.congr_fracs (fun B hB => by simp [FR'', hne_abs B hB])
          (fun B hB => by simp [FO'', hne_abs B hB])) $$ Habs₄
      · simp only [FR'', FO'', A_new, beq_self_eq_true, ↓reduceIte]
        rw [hexOuts_new, hexIns_new, hexShrOuts_new, hexShrIns_new]
        iexact HA
    isplitl [Hpool₃]
    · iexact Hpool₃
    · iapply (symRawShrBagOf_perm hperm_sb).mpr; iexact Hsb
  · iexact Hwp'

end MainNestedBorrow

end LeanDev.LLBCSharp.IrisWP
