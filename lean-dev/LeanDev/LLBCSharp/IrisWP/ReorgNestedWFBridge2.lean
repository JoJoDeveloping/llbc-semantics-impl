import LeanDev.LLBCSharp.IrisWP.ReorgNestedWFBridge

/-!
# Companion WF Bridge for Guard-Free `ReorgCompleteNested` (`ReorgNestedWFBridge2`)

Proves the pure bridge lemmas eliminating all 9 residual `ReorgITree.Batch3Pending`
guards on `.endAbstractionNested` and `.splitPendingMutBorrow`:
1. `splitPendingSymBMatchesTy_of_argOK`: derives `SplitPendingSymBMatchesTy v_gb τ_in`
   from `SplitPendingArgOK R v_gb τ_in`.
2. `releaseAbsValsNested_notInProjs_nested` and `releaseAbsValsNested_nestedNoRefInRef`:
   extract `hnotInProjs_nested` and `hnestedNoRefInRef` from the Batch 2.5 fields on
   `ReleaseAbsValsNestedI.mutBorrowPending`.
3. `releaseAbsValsNested_resolved_of_pendingProjWF`: derives `hresolved` from
   `Ω.PendingProjWF` + `ReleaseAbsValsNestedI.mutBorrowKeyPres.hnoPendLoan`.
4. `splitPending_noDupPipeProj_of_projWF`: derives `hnoDupPipeProj` from
   `StateProjWF.noProjBorrowsInValSymBs`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-- `SplitPendingArgOK` implies `SplitPendingSymBMatchesTy` directly by induction on `v`. -/
theorem splitPendingSymBMatchesTy_of_argOK {R : List RegionVar} {v : Val} {τ : Ty}
    (h : SplitPendingArgOK R v τ = Bool.true) :
    SplitPendingSymBMatchesTy v τ = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingSymBMatchesTy]
  | loanShr _ _ => simp [SplitPendingArgOK] at h
  | symB _ _ =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at h
    simpa [SplitPendingSymBMatchesTy] using h.1
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp [SplitPendingSymBMatchesTy, ih₀ h.1, ih₁ h.2]
    | _ => simp [SplitPendingArgOK] at h
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h

/-- Every `(u, ℓ, σ, τ) ∈ nestedPairs` in `ReleaseAbsValsNestedI` satisfies
    `(projs.any fun p => p.symId == σ) = Bool.false`. -/
theorem releaseAbsValsNested_notInProjs_nested {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs →
      (projs.any fun p => p.symId == σ) = Bool.false := by
  induction hrel with
  | nil => intro _ _ _ _ h; cases h
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
  | mutBorrowPending _ _ _ _ _ hnotIn _ ih =>
    intro u ℓ σ τ hm
    rcases List.mem_cons.mp hm with hEq | htl
    · rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; exact hnotIn
    · exact ih u ℓ σ τ htl

/-- Every `(u, ℓ, σ, τ) ∈ nestedPairs` in `ReleaseAbsValsNestedI` satisfies
    `tyNoRefInRef τ = Bool.true`. -/
theorem releaseAbsValsNested_nestedNoRefInRef {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → tyNoRefInRef τ = Bool.true := by
  induction hrel with
  | nil => intro _ _ _ _ h; cases h
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
  | mutBorrowPending _ _ _ _ _ _ hnoRef ih =>
    intro u ℓ σ τ hm
    rcases List.mem_cons.mp hm with hEq | htl
    · rcases hEq with ⟨rfl, rfl, rfl, rfl⟩; rw [tyNoRefInRef_eq]; exact hnoRef
    · exact ih u ℓ σ τ htl

private theorem releaseAbsValsNested_resolved_aux {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hpend_ty : ∀ ℓ τ R, (∃ C ∈ Ω₀.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true) :
    ∀ ℓ τ R, (∃ C ∈ Ω₀.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      Val.borrowMut ℓ (.ignored τ) ∈ vs →
      ∃ u σ_new τ', (u, ℓ, σ_new, τ') ∈ nestedPairs := by
  induction hrel with
  | nil => intro _ _ _ _ hv; cases hv
  | plain hpl _ ih =>
    intro ℓ τ R hpend hv
    rcases List.mem_cons.mp hv with rfl | htl
    · simp [Val.hasNoLoansOrBorrows] at hpl
    · exact ih hpend_ty ℓ τ R hpend htl
  | sharedBorrow _ _ ih =>
    intro ℓ τ R hpend hv
    rcases List.mem_cons.mp hv with hEq | htl
    · cases hEq
    · exact ih hpend_ty ℓ τ R hpend htl
  | @mutBorrow _ _ ℓ₀ v' _ _ _ τ₀ _ _ _ _ _ _ _ _ hty _ _ hnn ih =>
    intro ℓ τ R hpend hv
    rcases List.mem_cons.mp hv with hEq | htl
    · cases hEq
      have hteq : τ = τ₀ := hty
      subst hteq
      have ⟨hb, hf⟩ := hpend_ty ℓ₀ τ R hpend
      simp [hb, hf] at hnn
    · exact ih hpend_ty ℓ τ R hpend htl
  | @mutBorrowKeyPres _ _ ℓ₀ _ _ _ τ₀ _ _ _ _ _ _ _ _ _ _ hnoPend ih =>
    intro ℓ τ R hpend hv
    rcases List.mem_cons.mp hv with hEq | htl
    · cases hEq
      obtain ⟨C, hC, hp⟩ := hpend
      have hfalse := hnoPend C hC (.pendingProjLoans ℓ₀ τ₀ R) hp rfl
      simp [AbsProj.containsLoan] at hfalse
    · exact ih hpend_ty ℓ τ R hpend htl
  | @mutBorrowPending Ω_s _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro ℓ τ R hpend hv
    by_cases he : ℓ₀ = ℓ
    · subst he; exact ⟨u₀, σ_new, τ_in, .head _⟩
    · rcases List.mem_cons.mp hv with hEq | htl
      · cases hEq; exact absurd rfl he
      · obtain ⟨C, hC, hp⟩ := hpend
        have hpend_ty' : ∀ ℓ' τ' R',
            (∃ C' ∈ ((Ω_s.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ₀ σ_new).abs,
              AbsProj.pendingProjLoans ℓ' τ' R' ∈ C'.projs) →
            τ'.hasBorrows = Bool.true ∧ τ'.flatMut = Bool.true := by
          intro ℓ' τ' R' ⟨C', hC', hp'⟩
          simp only [State.resolvePendingLoanProjs, State.set, List.mem_map] at hC'
          obtain ⟨C₀, hC₀, rfl⟩ := hC'
          obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp'
          cases q with
          | pendingProjLoans ℓq τq Rq =>
            dsimp [AbsProj.resolvePendingLoan] at hqe
            split at hqe <;> cases hqe
            exact hpend_ty ℓ' τ' R' ⟨C₀, hC₀, hq⟩
          | _ => cases hqe
        have hpend' : ∃ C' ∈ ((Ω_s.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ₀ σ_new).abs,
            AbsProj.pendingProjLoans ℓ τ R ∈ C'.projs := by
          refine ⟨{ C with projs := C.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) },
            List.mem_map.mpr ⟨C, hC, rfl⟩,
            List.mem_map.mpr ⟨.pendingProjLoans ℓ τ R, hp, ?_⟩⟩
          simp [AbsProj.resolvePendingLoan, beq_false_of_ne (Ne.symm he)]
        obtain ⟨u', σ', τ', hm'⟩ := ih hpend_ty' ℓ τ R hpend' htl
        exact ⟨u', σ', τ', .tail _ hm'⟩

/-- Every unresolved `.borrowMut ℓ (.ignored τ)` in `A.vals` backed by a waiting
    `.pendingProjLoans ℓ τ R` is recorded in `nestedPairs`. -/
theorem releaseAbsValsNested_resolved_of_pendingProjWF {Ω Ω_mid : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hpwf : Ω.PendingProjWF)
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs) :
    ∀ ℓ τ R, (∃ C ∈ (Ω.removeAbs A.absId).abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals →
      ∃ u σ_new τ', (u, ℓ, σ_new, τ') ∈ nestedPairs :=
  releaseAbsValsNested_resolved_aux hrel fun ℓ τ R ⟨C, hC, hp⟩ =>
    hpwf.loan_ty C (List.mem_filter.mp hC).1 ℓ τ R hp

private theorem state_abs_map_id_projs_update' {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
  rcases State.update_eq_root_cases hupd with ⟨i, _, _, rfl⟩ | ⟨_, _, _, _, hrupd⟩
  · rfl
  · cases hr : h.root with
    | id i =>
      simp only [Hole.ofRoot, hr, State.update, Option.some.injEq] at hrupd
      subst hrupd; rfl
    | abs aid idx =>
      simp only [Hole.ofRoot, hr, State.update] at hrupd
      cases hfind : Ω.findAbs? aid with
      | none => simp [hfind] at hrupd
      | some A =>
        simp only [hfind] at hrupd
        split at hrupd
        · cases hrupd
          simp only [State.updateAbsVals, List.map_map, Function.comp_def]
          exact List.map_congr_left fun B _ => by split <;> rfl
        · cases hrupd

private theorem splitPendingByTy_mem_projBorrows_containsSymB (R_reg : List RegionVar)
    {v : Val} {τ : Ty} {σ : SymId} {τ_s : Ty} {R : List RegionVar}
    (hm : AbsProj.projBorrows σ τ_s R ∈ (splitPendingByTy R_reg v τ).2.2) :
    valContainsSymB σ v = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | loanShr _ _ =>
    cases τ <;> simp [splitPendingByTy] at hm
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ => dsimp only [splitPendingByTy] at hm; split at hm <;> simp at hm
    | _ => simp [splitPendingByTy] at hm
  | symB σ' _ =>
    dsimp only [splitPendingByTy] at hm; split at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm; simp [valContainsSymB]
    · simp at hm
  | left v₀ _ ih =>
    cases τ with
    | sum τ₀ _ => exact ih hm
    | _ => simp [splitPendingByTy] at hm
  | right v₁ _ ih =>
    cases τ with
    | sum _ τ₁ => exact ih hm
    | _ => simp [splitPendingByTy] at hm
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTy, List.mem_append] at hm
      rcases hm with h0 | h1
      · simp [valContainsSymB, ih₀ h0]
      · simp [valContainsSymB, ih₁ h1]
    | _ => simp [splitPendingByTy] at hm
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTy] at hm
      split at hm
      · simp at hm
      · exact ih hm
    | _ => simp [splitPendingByTy] at hm

private theorem stateContainsSymB_of_lookup' {Ω : State} {h : Hole} {u : Val} {σ : SymId}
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

/-- Fresh `.projBorrows σ τ R` outputs produced by `splitPendingByTy` cannot collide with
    existing `projBorrowsData` slots in `A_pipe`, because `σ` already lies in `stateValSymBs Ω`. -/
theorem splitPending_noDupPipeProj_of_projWF {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole}
    {pipeId : AbsId} {A_pipe : RegionAbs} {ℓ : Loan} {τ_in : Ty} {v_gb : Val}
    {R_reg : List RegionVar}
    (hproj : StateProjWF Ω)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe) :
    ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 →
      (SlotKey.symProj σ R) ∉ A_pipe.projBorrowsData.map Prod.fst := by
  intro σ τ R hmem hslot
  have hcb : valContainsSymB σ v_gb = Bool.true := splitPendingByTy_mem_projBorrows_containsSymB R_reg hmem
  have hsb : σ ∈ stateValSymBs Ω :=
    mem_stateValSymBs_iff.mpr (stateContainsSymB_of_lookup' hbor hcb)
  obtain ⟨⟨k, dty⟩, hk, hkey⟩ := List.mem_map.mp hslot
  obtain ⟨p, hp, hpk⟩ := List.mem_filterMap.mp hk
  cases p with
  | projBorrows σ' τ' R' =>
    simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hpk
    obtain ⟨_, _, heq_kd⟩ := hpk
    injection heq_kd with hk_eq _
    rw [← hk_eq] at hkey
    dsimp only at hkey
    injection hkey with hσ _
    subst hσ
    have hmap : Ω₂.abs.map (fun B => (B.absId, B.projs)) = Ω.abs.map (fun B => (B.absId, B.projs)) := by
      rw [state_abs_map_id_projs_update' hupd₂, state_abs_map_id_projs_update' hupd₁]
    have hpair : (A_pipe.absId, A_pipe.projs) ∈ Ω.abs.map (fun B => (B.absId, B.projs)) := by
      rw [← hmap]; exact List.mem_map_of_mem (List.mem_of_find?_eq_some hpipe)
    obtain ⟨A_pipe₀, hA_pipe₀, hpair_eq⟩ := List.mem_map.mp hpair
    injection hpair_eq with _ hprojs_eq
    exact hproj.noProjBorrowsInValSymBs A_pipe₀ hA_pipe₀ σ' τ' R' (hprojs_eq ▸ hp) hsb
  | _ => simp [AbsProj.projBorrowsSlotData?] at hpk

end LeanDev.LLBCSharp.IrisWP
