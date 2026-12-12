import LeanDev.LLBCSharp.IrisWP.ReorgSoundNested

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section NestedEndAbsSound

private theorem resolvePendingLoanProjs_containsBorrowShrRes_iff {Ω : State} {ℓ ℓ' : Loan} {σ_new : SymId} :
    (Ω.resolvePendingLoanProjs ℓ σ_new).containsBorrowShrRes ℓ' ↔ Ω.containsBorrowShrRes ℓ' := by
  simp only [State.containsBorrowShrRes, State.resolvePendingLoanProjs, State.get?, List.mem_map,
    RegionAbs.containsBorrowShrRes]
  constructor
  · rintro (⟨id, v, hv, hc⟩ | ⟨_, ⟨B, hB, rfl⟩, hBc⟩)
    · exact Or.inl ⟨id, v, hv, hc⟩
    · exact Or.inr ⟨B, hB, hBc⟩
  · rintro (⟨id, v, hv, hc⟩ | ⟨B, hB, hBc⟩)
    · exact Or.inl ⟨id, v, hv, hc⟩
    · exact Or.inr ⟨_, ⟨B, hB, rfl⟩, hBc⟩

private theorem resolvePendingLoanProjs_findSharedLoanVal? {Ω : State} {ℓ ℓ' : Loan} {σ_new : SymId} :
    (Ω.resolvePendingLoanProjs ℓ σ_new).findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ' := by
  simp only [State.findSharedLoanVal?, State.resolvePendingLoanProjs, List.findSome?_map]
  rfl

private theorem resolvePendingLoanProjs_containsLoanMut_iff {Ω : State} {ℓ ℓ' : Loan} {σ_new : SymId} :
    (Ω.resolvePendingLoanProjs ℓ σ_new).containsLoanMut ℓ' ↔ Ω.containsLoanMut ℓ' := by
  simp only [State.containsLoanMut, State.resolvePendingLoanProjs, State.get?, List.mem_map,
    RegionAbs.containsLoanMut]
  constructor
  · rintro (⟨id, v, hv, hc⟩ | ⟨_, ⟨B, hB, rfl⟩, hBc⟩)
    · exact Or.inl ⟨id, v, hv, hc⟩
    · exact Or.inr ⟨B, hB, hBc⟩
  · rintro (⟨id, v, hv, hc⟩ | ⟨B, hB, hBc⟩)
    · exact Or.inl ⟨id, v, hv, hc⟩
    · exact Or.inr ⟨_, ⟨B, hB, rfl⟩, hBc⟩

private theorem resolvePendingLoanProjs_stateValSymBs {Ω : State} {ℓ : Loan} {σ_new : SymId} :
    stateValSymBs (Ω.resolvePendingLoanProjs ℓ σ_new) = stateValSymBs Ω := by
  simp only [stateValSymBs, State.resolvePendingLoanProjs, List.flatMap_map]

private theorem foldAbsFrac_resolvePendingLoanProjs {Ω : State} {ℓ : Loan} {σ_new : SymId}
    {fracsAbsOut : AbsId → FracMap} :
    foldAbsFrac (Ω.resolvePendingLoanProjs ℓ σ_new).abs fracsAbsOut = foldAbsFrac Ω.abs fracsAbsOut := by
  simp only [foldAbsFrac, State.resolvePendingLoanProjs, List.foldr_map]

private theorem handoffEdgesRetiredWF_resolvePendingLoanProjs {retiredId? : Option AbsId}
    {Ω : State} {edges : List (HandoffEdge GF)} {ℓ : Loan} {σ_new : SymId}
    (hwf : HandoffEdgesRetiredWF retiredId? Ω edges) :
    HandoffEdgesRetiredWF retiredId? (Ω.resolvePendingLoanProjs ℓ σ_new) edges := by
  intro e he
  obtain ⟨hprod, C, hC, hCid, hwaits⟩ := hwf e he
  refine ⟨?_, { C with projs := C.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) }, ?_, hCid, hwaits⟩
  · rcases hprod with ⟨P, hP, hPid⟩ | hr
    · exact Or.inl ⟨{ P with projs := P.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
        List.mem_map.mpr ⟨P, hP, rfl⟩, hPid⟩
    · exact Or.inr hr
  · exact List.mem_map.mpr ⟨C, hC, rfl⟩

theorem OwnStateNestedOpen.resolvePendingLoanProjs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : ITree.Effect} [ITree.Iris.HasMagicSpecs GF Eff]
    {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ ρ' : SemEnv Eff} {ℓ : Loan} {σ_new : SymId} {r_new : SymReal}
    (hfresh_abs : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, p.containsSym σ_new = Bool.false)
    (hS_new : S_sym σ_new = some r_new)
    (hspine_new : ∀ B ∈ Ω.abs, ∀ τ R, .pendingProjLoans ℓ τ R ∈ B.projs →
      τ.hasShrBorrows = Bool.false → ShrSpineOK τ r_new.lv = Bool.true)
    (hnd_in_old : ∀ B ∈ Ω.abs, B.inSlotData.Nodup)
    (hnd_ppl_old : ∀ B ∈ Ω.abs, B.pendingProjLoansData.Nodup)
    (hnd_waits_old : ∀ B ∈ Ω.abs, B.waitsOn.Nodup)
    (hρ' : ρ' = Ω.abs.foldl (fun acc C =>
      if (C.projs.any fun p => p.isPendingProjLoans && p.containsLoan ℓ) = Bool.true then
        match acc.getBack C.absId with
        | some backC => acc.setBack C.absId (wrapBackResolvePendingLoan ℓ σ_new C ctx.edgeChildTys backC)
        | none => acc
      else acc) ρ)
    (hresBor : (∀ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr) ∨
      (Ω.abs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum ≤ 1)
    (hresLoan_indep : ∀ ℓ₁ v shr hv₁ hv₂, ctx.resLoan ℓ₁ v shr hv₁ ⊢ ctx.resLoan ℓ₁ v shr hv₂) :
    ⊢ OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ -∗
        ctx.resBor ℓ r_new.lv r_new.shrOrig -∗
        OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext
          (Ω.resolvePendingLoanProjs ℓ σ_new) ρ' := by
  have hvars : ρ'.vars = ρ.vars := by rw [hρ']; exact foldl_resolvePending_vars ctx.edgeChildTys ℓ σ_new Ω.abs ρ
  dsimp only [OwnStateNestedOpen]
  iintro ⟨%hpure, Henv, Habs, Htok, Hbag⟩ Hbor
  rcases hpure with ⟨⟨hnd_abs, hnd_svs, hsvs_dom, hprojs_dom, hnd_ls, hfp_mem, hfp_pos,
    hshr_eq, hreq_le, hq_ok, hft_S, hshr_val, hagree, _hLext, hSext, hcoh⟩, hwf_edges⟩
  have hnd_in : ∀ B ∈ Ω.abs, (RegionAbs.allInSlotData ctx.edgeChildTys
      { B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) }).Nodup := by
    intro B hB
    exact allInSlotData_nodup ctx.edgeChildTys
      (RegionAbs.resolvePending_inSlotData_nodup (hfresh_abs B hB) (hnd_in_old B hB) (hnd_ppl_old B hB))
      (RegionAbs.resolvePending_pendingProjLoansData_nodup (hnd_ppl_old B hB))
      (hnd_waits_old B hB)
  have hprojs_dom' : ∀ A ∈ (Ω.resolvePendingLoanProjs ℓ σ_new).abs,
      ∀ p ∈ A.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro A hA p hp hnp
    simp only [State.resolvePendingLoanProjs, List.mem_map] at hA
    rcases hA with ⟨B, hB, rfl⟩
    simp only [List.mem_map] at hp
    rcases hp with ⟨p₀, hp₀, rfl⟩
    cases p₀ with
    | projLoans σ τ R | projBorrows σ τ R =>
      exact hprojs_dom B hB _ hp₀ rfl
    | pendingProjLoans ℓ' τ R =>
      dsimp only [AbsProj.resolvePendingLoan] at hnp ⊢
      by_cases heq : ℓ' == ℓ
      · simp only [heq, ↓reduceIte, AbsProj.symId, AbsProj.ty]
        exact ⟨r_new, hS_new, fun hno => hspine_new B hB τ R (beq_iff_eq.mp heq ▸ hp₀) hno⟩
      · simp [heq, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
    | pendingProjBorrows ℓ' τ R =>
      simp [AbsProj.resolvePendingLoan, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
  have hpure' :
      ((List.map RegionAbs.absId (Ω.resolvePendingLoanProjs ℓ σ_new).abs).Nodup ∧
        (stateValSymBs (Ω.resolvePendingLoanProjs ℓ σ_new)).Nodup ∧
        (∀ σ, σ ∈ stateValSymBs (Ω.resolvePendingLoanProjs ℓ σ_new) → (S_sym σ).isSome = Bool.true) ∧
        (∀ A ∈ (Ω.resolvePendingLoanProjs ℓ σ_new).abs, ∀ p ∈ A.projs, p.isPending = Bool.false →
          ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
        ls_pool.Nodup ∧
        (∀ ℓ₁, (f_pool ℓ₁).isSome = Bool.true → ℓ₁ ∈ ls_pool) ∧
        (∀ ℓ₁, (Ω.resolvePendingLoanProjs ℓ σ_new).containsLoanShr ℓ₁ → optFracIsPos (f_pool ℓ₁)) ∧
        (∀ ℓ₁, (∃ id v, (Ω.resolvePendingLoanProjs ℓ σ_new).get? id = some v ∧ Val.containsLoanShr ℓ₁ v = Bool.true) →
          f_pool.add ((foldEnvFrac (Ω.resolvePendingLoanProjs ℓ σ_new).env fracsEnv).add
            (foldAbsFrac (Ω.resolvePendingLoanProjs ℓ σ_new).abs fracsAbsOut)) ℓ₁ =
            foldEnvFrac (Ω.resolvePendingLoanProjs ℓ σ_new).env loanFracsEnv ℓ₁) ∧
        (∀ ℓ₁ A, A ∈ (Ω.resolvePendingLoanProjs ℓ σ_new).abs → A.containsLoanShr ℓ₁ = Bool.true →
          optQpLe (fracsAbsReq A.absId ℓ₁)
            (f_pool.add ((foldEnvFrac (Ω.resolvePendingLoanProjs ℓ σ_new).env fracsEnv).add
              (foldAbsFrac (Ω.resolvePendingLoanProjs ℓ σ_new).abs fracsAbsOut)) ℓ₁)) ∧
        (∀ ℓ₁ q, qTargets ℓ₁ = some q →
          (Ω.resolvePendingLoanProjs ℓ σ_new).containsBorrowShrRes ℓ₁ ∧
          ¬(Ω.resolvePendingLoanProjs ℓ σ_new).containsLoanShr ℓ₁ ∧
          f_pool.add ((foldEnvFrac (Ω.resolvePendingLoanProjs ℓ σ_new).env fracsEnv).add
            (foldAbsFrac (Ω.resolvePendingLoanProjs ℓ σ_new).abs fracsAbsOut)) ℓ₁ = some q) ∧
        (∀ ℓ₁, (f_pool.add ((foldEnvFrac (Ω.resolvePendingLoanProjs ℓ σ_new).env fracsEnv).add
            (foldAbsFrac (Ω.resolvePendingLoanProjs ℓ σ_new).abs fracsAbsOut)) ℓ₁).isSome = Bool.true →
          (S ℓ₁).isSome = Bool.true) ∧
        (∀ ℓ₁ v_shr, (Ω.resolvePendingLoanProjs ℓ σ_new).findSharedLoanVal? ℓ₁ = some v_shr →
          ∃ u_pl hv_s, S ℓ₁ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ'.vars v_shr u_pl hv_s S_sym) ∧
        ShrCtxLocalEvalAgree qTargets (Ω.resolvePendingLoanProjs ℓ σ_new) ρ'.vars S ∧
        (∀ ℓ₁ ℓ_pl, (fun _ : Loan => (none : Option LLBC.Loan)) ℓ₁ = some ℓ_pl →
          (Ω.resolvePendingLoanProjs ℓ σ_new).containsLoan ℓ₁ ∧
          ¬(Ω.resolvePendingLoanProjs ℓ σ_new).containsLoanShr ℓ₁ ∧
          ¬(Ω.resolvePendingLoanProjs ℓ σ_new).containsLoanMut ℓ₁ ∧
          L ℓ₁ = ℓ_pl) ∧
        (∀ ℓ₁ us, S_ext ℓ₁ = some us → (qTargets ℓ₁).isSome = Bool.true ∧ S ℓ₁ = some us) ∧
        (∀ P ∈ (Ω.resolvePendingLoanProjs ℓ σ_new).abs,
          (ctx.consumers P.absId).Nodup ∧
          (∀ cid, cid ∈ ctx.consumers P.absId ↔
            ∃ C ∈ (Ω.resolvePendingLoanProjs ℓ σ_new).abs, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
          (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
          ctx.consumers P.absId = P.consumers)) ∧
      HandoffEdgesRetiredWF retiredId? (Ω.resolvePendingLoanProjs ℓ σ_new) edges := by
    refine ⟨⟨?_, ?_, ?_, hprojs_dom', hnd_ls, hfp_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext, ?_⟩,
      handoffEdgesRetiredWF_resolvePendingLoanProjs hwf_edges⟩
    · simpa [State.resolvePendingLoanProjs, List.map_map, Function.comp_def] using hnd_abs
    · simpa [resolvePendingLoanProjs_stateValSymBs] using hnd_svs
    · simpa [resolvePendingLoanProjs_stateValSymBs] using hsvs_dom
    · intro ℓ₁ hc; exact hfp_pos ℓ₁ ((State.resolvePendingLoanProjs_containsLoanShr Ω ℓ ℓ₁ σ_new).mp hc)
    · intro ℓ₁ hex; rw [foldAbsFrac_resolvePendingLoanProjs]; exact hshr_eq ℓ₁ hex
    · intro ℓ₁ A hA hc; rw [foldAbsFrac_resolvePendingLoanProjs]
      simp only [State.resolvePendingLoanProjs, List.mem_map] at hA
      rcases hA with ⟨B, hB, rfl⟩
      exact hreq_le ℓ₁ B hB hc
    · intro ℓ₁ q hq; rw [foldAbsFrac_resolvePendingLoanProjs]
      obtain ⟨hb, hnl, hf⟩ := hq_ok ℓ₁ q hq
      exact ⟨resolvePendingLoanProjs_containsBorrowShrRes_iff.mpr hb,
        fun hc => hnl ((State.resolvePendingLoanProjs_containsLoanShr Ω ℓ ℓ₁ σ_new).mp hc), hf⟩
    · intro ℓ₁ hf; rw [foldAbsFrac_resolvePendingLoanProjs] at hf; exact hft_S ℓ₁ hf
    · intro ℓ₁ v_shr hf
      rw [resolvePendingLoanProjs_findSharedLoanVal?] at hf
      rw [hvars]; exact hshr_val ℓ₁ v_shr hf
    · rw [hvars]
      refine (hagree.congr_state ?_ ?_).congr_env ?_
      · intro ℓ₁ _ _; exact resolvePendingLoanProjs_findSharedLoanVal?
      · intro ℓ₁ _; exact resolvePendingLoanProjs_findSharedLoanVal?
      · intro σ _; rfl
    · intro _ _ hL; cases hL
    · intro P' hP'
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
      obtain ⟨h1, h2, h3, h4⟩ := hcoh P hP
      refine ⟨h1, fun cid => ?_, h3, h4⟩
      constructor
      · intro hc
        obtain ⟨C, hC, hCid, hCw⟩ := (h2 cid).mp hc
        exact ⟨_, List.mem_map_of_mem hC, hCid, hCw⟩
      · rintro ⟨C', hC', hCid, hCw⟩
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
        exact (h2 cid).mpr ⟨C, hC, hCid, hCw⟩
  icases (OwnAbsListNested.resolvePendingLoan hnd_abs hρ' hresBor hnd_in hnd_ppl_old hS_new
      (fun _ _ _ _ _ _ => rfl) hresLoan_indep) $$ Hbor Habs with Habs'
  isplitl []
  · ipureintro; exact hpure'
  rw [hvars, resolvePendingLoanProjs_stateValSymBs]
  dsimp only [State.resolvePendingLoanProjs]
  iframe Henv Habs' Htok Hbag

/-! ### Part B: `releaseAbsValsNested_insert_loop` -/

private theorem state_containsSym_set_none {Ω : State} {id : Ident} {w : Val} {σ : SymId}
    (hcs : Ω.containsSym σ) (hnone : Ω.get? id = none) :
    (Ω.set id w).containsSym σ := by
  rcases hcs with ⟨id', v', hg', hcv⟩ | ⟨B, hB, hcB⟩
  · have hne : id' ≠ id := fun h => by subst h; rw [hnone] at hg'; cases hg'
    refine Or.inl ⟨id', v', ?_, hcv⟩
    rw [State.set_ne Ω w hne]; exact hg'
  · exact Or.inr ⟨B, hB, hcB⟩

private theorem state_containsSym_resolvePending {Ω : State} {ℓ : Loan} {σ_new σ : SymId}
    (hcs : Ω.containsSym σ) :
    (Ω.resolvePendingLoanProjs ℓ σ_new).containsSym σ := by
  rcases hcs with ⟨id', v', hg', hcv⟩ | ⟨B, hB, hcB⟩
  · exact Or.inl ⟨id', v', hg', hcv⟩
  · refine Or.inr ⟨{ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) },
      List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
    simp only [RegionAbs.containsSym, Bool.or_eq_true, RegionAbs.containsValsSym,
      RegionAbs.containsProjsSym, List.any_eq_true] at hcB ⊢
    rcases hcB with ⟨v, hv, hcv⟩ | ⟨p, hp, hcp⟩
    · exact Or.inl ⟨v, hv, hcv⟩
    · refine Or.inr ⟨p.resolvePendingLoan ℓ σ_new, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact hcp
      | pendingProjLoans _ _ _ => simp [AbsProj.containsSym] at hcp

private theorem evalValData_congr_findShared {Ω Ω' : State} {ρ : DataEnv} {v : Val} {dv? : Option DataVal}
    (hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    (hev : EvalValData Ω ρ v dv?) :
    EvalValData Ω' ρ v dv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | bot τ => exact .bot τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ (by rw [hfind]; exact hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ (by rw [hfind]; exact hf) ih
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | ignored τ => exact .ignored τ

private theorem uniqueLoanShr_set_of_noLoanShr {Ω : State} {id : Ident} {w : Val}
    (hu : Ω.UniqueLoanShr) (hno : ∀ ℓ, w.countLoanShr ℓ = 0) :
    (Ω.set id w).UniqueLoanShr :=
  fun ℓ => (hu ℓ).of_set_zero_general id (hno ℓ)

private theorem uniqueLoanShr_resolvePendingLoanProjs {Ω : State} {ℓ : Loan} {σ_new : SymId}
    (hu : Ω.UniqueLoanShr) :
    (Ω.resolvePendingLoanProjs ℓ σ_new).UniqueLoanShr := by
  intro ℓ'
  have hu' := hu ℓ'
  dsimp only [AtMostOneOf, absSumCnt] at hu' ⊢
  simpa [State.resolvePendingLoanProjs, State.get?, List.map_map, Function.comp_def] using hu'

private theorem activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows_local {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : activeBorrowMutTys v = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, activeBorrowMutTys]

private theorem resolvePendingLoanProjs_countP_pending_le {absList : List RegionAbs}
    {ℓ₀ ℓ : Loan} {σ_new : SymId} :
    (List.map (fun C => List.countP (fun p => p.isPendingProjLoans && p.containsLoan ℓ)
      (C.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new))) absList).sum ≤
    (List.map (fun C => List.countP (fun p => p.isPendingProjLoans && p.containsLoan ℓ)
      C.projs) absList).sum := by
  induction absList with
  | nil => simp
  | cons C Cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hc : List.countP (fun p => p.isPendingProjLoans && p.containsLoan ℓ)
        (C.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)) ≤
        List.countP (fun p => p.isPendingProjLoans && p.containsLoan ℓ) C.projs := by
      induction C.projs with
      | nil => simp
      | cons p ps ihp =>
        simp only [List.map_cons, List.countP_cons]
        have hstep : (if ((p.resolvePendingLoan ℓ₀ σ_new).isPendingProjLoans &&
            (p.resolvePendingLoan ℓ₀ σ_new).containsLoan ℓ) = true then 1 else 0) ≤
            (if (p.isPendingProjLoans && p.containsLoan ℓ) = true then 1 else 0) := by
          cases p with
          | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
            simp [AbsProj.resolvePendingLoan, AbsProj.isPendingProjLoans]
          | pendingProjLoans ℓ' _ _ =>
            dsimp only [AbsProj.resolvePendingLoan]
            split <;> simp [AbsProj.isPendingProjLoans, AbsProj.containsLoan]
        omega
    omega

private theorem containsLoanShr_of_findSharedLoanVal?_local {Ω : State} {ℓ : Loan} {v : Val}
    (hf : Ω.findSharedLoanVal? ℓ = some v) : Ω.containsLoanShr ℓ := by
  have h1 : ∀ (u w : Val) (ℓ' : Loan), u.findSharedLoan? ℓ' = some w → u.containsLoanShr ℓ' = Bool.true := by
    intro u w ℓ' hw
    induction u with
    | loanShr ℓ₁ u₁ ih =>
      simp only [Val.findSharedLoan?] at hw
      split at hw
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; simp [Val.containsLoanShr]
      · simp [Val.containsLoanShr, ih hw]
    | borrowMut _ u₁ ih | left u₁ _ ih | right u₁ _ ih =>
      simp only [Val.findSharedLoan?] at hw; simp [Val.containsLoanShr, ih hw]
    | pair u₀ u₁ ih₀ ih₁ =>
      simp only [Val.findSharedLoan?] at hw
      cases h0 : u₀.findSharedLoan? ℓ' with
      | some v₀ =>
        simp only [h0] at hw; cases hw
        simp [Val.containsLoanShr, ih₀ h0]
      | none => simp only [h0] at hw; simp [Val.containsLoanShr, ih₁ hw]
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.findSharedLoan?] at hw
  cases h0 : (FiniteMap.toList Ω.env).findSome? (fun x => x.2.findSharedLoan? ℓ) with
  | some w =>
    simp [State.findSharedLoanVal?, h0] at hf
    rcases List.findSome?_eq_some_iff.mp h0 with ⟨_, ⟨id, u⟩, _, heq, hu, _⟩
    have hm : (id, u) ∈ FiniteMap.toList Ω.env := by rw [heq]; simp
    exact Or.inl ⟨id, u, (LawfulFiniteMap.toList_get (m := Ω.env) (k := id) (v := u)).mp hm, h1 _ _ _ hu⟩
  | none =>
    simp [State.findSharedLoanVal?, h0] at hf
    rcases List.findSome?_eq_some_iff.mp hf with ⟨_, B, _, heqB, hb, _⟩
    have hB : B ∈ Ω.abs := by rw [heqB]; simp
    rcases List.findSome?_eq_some_iff.mp hb with ⟨_, w, _, heqw, hsw, _⟩
    have hw : w ∈ B.vals := by rw [heqw]; simp
    refine Or.inr ⟨B, hB, ?_⟩
    simp [RegionAbs.containsLoanShr]
    exact ⟨w, hw, h1 _ _ _ hsw⟩

theorem releaseAbsValsNested_insert_loop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : ITree.Effect} [ITree.Iris.HasMagicSpecs GF Eff]
    {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym_cur : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF} {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap}
    {ls_pool : List Loan} {S_ext : ShrCtx}
    {projs : List AbsProj} {Ω_cur Ω_mid : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)}
    {borVals : List DataVal} {ρ_cur : SemEnv Eff}
    (hrel : ReleaseAbsValsNestedI projs Ω_cur vs Ω_mid pairs nestedPairs shrPairs)
    (huniq : Ω_cur.UniqueLoanShr)
    (hno_dup_bor : ∀ ℓ', (vs.map (Val.countBorrowMut ℓ')).sum ≤ 1)
    (hrel_nonNested : ∀ u σ τ, (u, σ, τ) ∈ pairs →
      (∀ ℓ, (u, ℓ, σ, τ) ∉ nestedPairs) →
      (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false)
    (hnd_in : ∀ B ∈ Ω_cur.abs, B.inSlotData.Nodup)
    (hnd_ppl : ∀ B ∈ Ω_cur.abs, B.pendingProjLoansData.Nodup)
    (hnd_waits : ∀ B ∈ Ω_cur.abs, B.waitsOn.Nodup)
    (hresBor : ∀ ℓ, (∀ v shr, ctx.resBor ℓ v shr ⊢ ctx.resBor ℓ v shr ∗ ctx.resBor ℓ v shr) ∨
      (Ω_cur.abs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ).sum ≤ 1)
    (hresLoan_indep : ∀ ℓ₁ v shr hv₁ hv₂, ctx.resLoan ℓ₁ v shr hv₁ ⊢ ctx.resLoan ℓ₁ v shr hv₂)
    (hppl_ty : ∀ B ∈ Ω_cur.abs, ∀ u ℓ σ τ_in, (u, ℓ, σ, τ_in) ∈ nestedPairs →
      ∀ τ R, .pendingProjLoans ℓ τ R ∈ B.projs → τ = τ_in)
    (hpairs : List.Forall₂ (fun p hv =>
      ρ_cur.vars.lookup? (.sym p.2.1) = some hv ∧ ρ_cur.vars.lookup? (.anon p.1) = some hv) pairs borVals)
    (hshr : ∀ q ∈ shrPairs, ∃ hv, EvalValData Ω_cur ρ_cur.vars (.borrowShr q.2.1 q.2.2) (some hv) ∧
      ρ_cur.vars.lookup? (.anon q.1) = some hv) :
    ⊢ OwnStateNestedOpen retiredId? edges γt M L S S_sym_cur uMap bMap ctx fracsEnv loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω_cur ρ_cur -∗
        absMutBorrowOutputsNested γt L ctx (vs.flatMap activeBorrowMutTys) borVals -∗
        LLBC.Iris.LUpd γt M
          iprop(∃ S_sym' uMap' fracsEnv' loanFracsEnv' f_pool' ls_pool',
            ⌜∀ σ, ¬Ω_cur.FreshSym σ → S_sym' σ = S_sym_cur σ⌝ ∗
            OwnStateNestedOpen retiredId? edges γt M L S S_sym' uMap' bMap ctx fracsEnv' loanFracsEnv'
              fracsAbsReq fracsAbsOut f_pool' qTargets ls_pool' (fun _ => none) S_ext Ω_mid
              (applyPendingLoanWrapsITree ctx.edgeChildTys Ω_cur.abs nestedPairs ρ_cur)) := by
  induction hrel generalizing S_sym_cur uMap fracsEnv loanFracsEnv f_pool ls_pool borVals ρ_cur with
  | nil Ω₀ =>
    cases hpairs
    simp only [List.flatMap_nil, absMutBorrowOutputsNested, applyPendingLoanWrapsITree]
    iintro Hst _
    iapply LLBC.Iris.LUpd_intro
    iexists S_sym_cur, uMap, fracsEnv, loanFracsEnv, f_pool, ls_pool
    isplitl []
    · ipureintro; exact fun _ _ => rfl
    · iexact Hst
  | @plain Ω₀ Ω_m v vs_rest pairs nestedPairs shrPairs hno hrest ih =>
    simp only [List.flatMap_cons, activeBorrowMutTys_eq_nil_of_hasNoLoansOrBorrows_local hno,
      List.nil_append]
    have hno_dup' : ∀ ℓ', (vs_rest.map (Val.countBorrowMut ℓ')).sum ≤ 1 := fun ℓ' => by
      have h0 := hno_dup_bor ℓ'
      simp only [List.map_cons, List.sum_cons] at h0
      omega
    exact ih huniq hno_dup' hrel_nonNested
      hnd_in hnd_ppl hnd_waits hresBor hppl_ty hpairs hshr
  | @sharedBorrow Ω₀ Ω_m ℓ τ vs_rest u pairs nestedPairs shrPairs_rest hnone hrest ih =>
    simp only [List.flatMap_cons, activeBorrowMutTys, List.nil_append]
    iintro Hst Hbor
    obtain ⟨hv, hev, hρ_u⟩ := hshr (u, ℓ, τ) List.mem_cons_self
    have hfind : ∃ w, Ω₀.findSharedLoanVal? ℓ = some w := by
      cases hev with | borrowShr _ hf _ => exact ⟨_, hf⟩
    rcases hfind with ⟨w, hfind_w⟩
    have hcl : Ω₀.containsLoanShr ℓ := containsLoanShr_of_findSharedLoanVal?_local hfind_w
    icases OwnStateNestedOpen.extract_pure $$ Hst with
      ⟨⟨_, _, _, _, _, _, %hfp_pos, _, _, %hq_ok, _, %hshr_val, %hagree, _, _⟩, Hst⟩
    have hf_pos := hfp_pos ℓ hcl
    obtain ⟨u_pl, hv_s, hS_eq, _, _⟩ := hshr_val ℓ w hfind_w
    have hqt_none : qTargets ℓ = none := by
      cases hqt : qTargets ℓ with
      | none => rfl
      | some q => exact absurd hcl (hq_ok ℓ q hqt).2.1
    obtain ⟨w', hfind_w', hev_s⟩ := hagree ℓ u_pl hv_s hqt_none hS_eq
    have hw_eq : w' = w := Option.some.inj (hfind_w'.symm.trans hfind_w)
    rw [hw_eq] at hev_s
    have hev_w : EvalValData Ω₀ ρ_cur.vars w (some hv) := by
      cases hev with | borrowShr _ hf hev' => rw [hfind_w] at hf; cases hf; exact hev'
    have hhv_eq : hv_s = hv := by
      have hdet := EvalValData.det hev_s hev_w
      cases hdet; rfl
    subst hhv_eq
    icases (OwnStateNestedOpen.insert_shr_borrow huniq hnone hρ_u ⟨u_pl, hS_eq⟩ hf_pos) $$ Hst with
      ⟨%uMap₁, %fracsEnv₁, %loanFracsEnv₁, %f_pool₁, %ls_pool₁, _, Hst₁⟩
    have huniq₁ : (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)).UniqueLoanShr :=
      uniqueLoanShr_set_of_noLoanShr huniq (fun _ => by simp [Val.countLoanShr])
    have hno_dup' : ∀ ℓ', (vs_rest.map (Val.countBorrowMut ℓ')).sum ≤ 1 := fun ℓ' => by
      have h0 := hno_dup_bor ℓ'
      simp only [List.map_cons, List.sum_cons] at h0
      omega
    have hfind_eq : ∀ ℓ', (Ω₀.set (.unnamed u) (.borrowShr ℓ τ)).findSharedLoanVal? ℓ' =
        Ω₀.findSharedLoanVal? ℓ' :=
      fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (huniq ℓ')
        (fun w_old hw => by rw [hnone] at hw; cases hw) (by simp [Val.containsLoanShr])
    have hshr₁ : ∀ q ∈ shrPairs_rest, ∃ hv', EvalValData (Ω₀.set (.unnamed u) (.borrowShr ℓ τ))
        ρ_cur.vars (.borrowShr q.2.1 q.2.2) (some hv') ∧ ρ_cur.vars.lookup? (.anon q.1) = some hv' := by
      intro q hq
      obtain ⟨hv', hev', hlk'⟩ := hshr q (List.mem_cons_of_mem _ hq)
      exact ⟨hv', evalValData_congr_findShared hfind_eq hev', hlk'⟩
    icases (ih huniq₁ hno_dup' hrel_nonNested
        hnd_in hnd_ppl hnd_waits hresBor hppl_ty hpairs hshr₁) $$ Hst₁ Hbor with Hupd
    iapply LLBC.Iris.LUpd_bind $$ Hupd
    iintro ⟨%S_sym', %uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool', %hS_pres, Hst'⟩
    iapply LLBC.Iris.LUpd_intro
    iexists S_sym', uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
    isplitl []
    · ipureintro
      exact fun σ hnf => hS_pres σ (fun h => hnf (fun hc => h (state_containsSym_set_none hc hnone)))
    · dsimp only [State.set] at *; iexact Hst'
  | @mutBorrow Ω₀ Ω_m ℓ v' vs_rest u σ τ pairs_rest nestedPairs shrPairs
      hnone hfresh hrest hsz hty hpl hnonNested ih =>
    cases hpairs with
    | cons hhd hpairs' =>
      rcases hhd with ⟨hρ_σ, hρ_u⟩
      have hprops_full := ReleaseAbsValsNestedI.props (.mutBorrow hnone hfresh hrest hsz hty hpl hnonNested)
      have hprops_rest := ReleaseAbsValsNestedI.props hrest
      have hnd_sym := hprops_full.2.1
      have hnn : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false := by
        apply hrel_nonNested u σ τ List.mem_cons_self
        intro ℓ' hm_n
        have hm_p := hprops_rest.2.2.2.1 _ hm_n
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_sym
        exact hnd_sym.1 ⟨(u, σ, τ), hm_p, rfl⟩
      have hnested_false : isNestedMutSlot τ = Bool.false := hnn
      simp only [List.flatMap_cons, activeBorrowMutTys, List.singleton_append, hty,
        absMutBorrowOutputsNested, hnested_false, Bool.false_eq_true, ↓reduceIte]
      iintro Hst ⟨⟨%v_out_llbc, Hmut, %hplain⟩, Hbor_rest⟩
      have hsz_out : v_out_llbc.sizeof = τ.sizeof := (SymTyMatchesOwn.of_ownPlainValTy hplain).sizeof_eq
      icases (OwnStateNestedOpen.insert_mut_borrow_sym huniq hnone hρ_u hρ_σ hplain hsz_out) $$ Hst Hmut with
        Hupd₁
      iapply LLBC.Iris.LUpd_bind $$ Hupd₁
      iintro ⟨%uMap₁, _, Hst₁⟩
      have huniq₁ : (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).UniqueLoanShr :=
        uniqueLoanShr_set_of_noLoanShr huniq (fun _ => by simp [Val.countLoanShr])
      have hno_dup' : ∀ ℓ', (vs_rest.map (Val.countBorrowMut ℓ')).sum ≤ 1 := fun ℓ' => by
        have h0 := hno_dup_bor ℓ'
        simp only [List.map_cons, List.sum_cons] at h0
        omega
      have hrel_nn₁ : ∀ u' σ' τ', (u', σ', τ') ∈ pairs_rest →
          (∀ ℓ', (u', ℓ', σ', τ') ∉ nestedPairs) →
          (τ'.hasBorrows && τ'.nestedMutShapeOk) = Bool.false :=
        fun u' σ' τ' hp hne => hrel_nonNested u' σ' τ' (List.mem_cons_of_mem _ hp) hne
      have hfind_eq : ∀ ℓ', (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).findSharedLoanVal? ℓ' =
          Ω₀.findSharedLoanVal? ℓ' :=
        fun ℓ' => State.findSharedLoanVal?_eq_of_set_no_loanShr (huniq ℓ')
          (fun w_old hw => by rw [hnone] at hw; cases hw) (by simp [Val.containsLoanShr])
      have hshr₁ : ∀ q ∈ shrPairs, ∃ hv', EvalValData (Ω₀.set (.unnamed u) (.borrowMut ℓ (.sym σ τ)))
          ρ_cur.vars (.borrowShr q.2.1 q.2.2) (some hv') ∧ ρ_cur.vars.lookup? (.anon q.1) = some hv' := by
        intro q hq
        obtain ⟨hv', hev', hlk'⟩ := hshr q hq
        exact ⟨hv', evalValData_congr_findShared hfind_eq hev', hlk'⟩
      icases (ih huniq₁ hno_dup' hrel_nn₁
          hnd_in hnd_ppl hnd_waits hresBor hppl_ty hpairs' hshr₁) $$ Hst₁ Hbor_rest with Hupd
      iapply LLBC.Iris.LUpd_bind $$ Hupd
      iintro ⟨%S_sym', %uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool', %hS_pres, Hst'⟩
      iapply LLBC.Iris.LUpd_intro
      iexists S_sym', uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
      isplitl []
      · ipureintro
        exact fun σ' hnf => hS_pres σ' (fun h => hnf (fun hc => h (state_containsSym_set_none hc hnone)))
      · dsimp only [State.set] at *; iexact Hst'
  | @mutBorrowPending Ω₀ Ω_m ℓ u σ_new τ_in vs_rest pairs_rest nestedPairs_rest shrPairs
      ht1 ht2 hnone hfresh hrest hnotInProjs hnoRefInRef ih =>
    cases hpairs with
    | cons hhd hpairs' =>
      rcases hhd with ⟨hρ_σ, hρ_u⟩
      have hrel_this := ReleaseAbsValsNestedI.mutBorrowPending ht1 ht2 hnone hfresh hrest hnotInProjs hnoRefInRef
      have hnested_true : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, ht1, ht2]
      simp only [List.flatMap_cons, activeBorrowMutTys, Val.ty, List.singleton_append,
        absMutBorrowOutputsNested, hnested_true, ↓reduceIte]
      iintro Hst ⟨⟨%v_new, %shr_new, Hmut, Htok, Hbor_ℓ, %hmatch, %htok_m⟩, Hbor_rest⟩
      have hsz_out : v_new.sizeof = τ_in.sizeof := hmatch.sizeof_eq
      icases (OwnStateNestedOpen.insert_mut_borrow_symB huniq hnone hfresh hρ_u hρ_σ hmatch hsz_out htok_m)
          $$ Hst Hmut Htok with Hupd₁
      iapply LLBC.Iris.LUpd_bind $$ Hupd₁
      iintro ⟨%uMap₁, %S_sym₁, ⟨_, %hS₁_ne, %hS₁_new⟩, Hst₁⟩
      let Ω₁ := Ω₀.set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))
      let ρ₁ := Ω₁.abs.foldl (fun acc C =>
        if (C.projs.any fun p => p.isPendingProjLoans && p.containsLoan ℓ) = Bool.true then
          match acc.getBack C.absId with
          | some backC => acc.setBack C.absId (wrapBackResolvePendingLoan ℓ σ_new C ctx.edgeChildTys backC)
          | none => acc
        else acc) ρ_cur
      have hfresh_abs : ∀ B ∈ Ω₁.abs, ∀ p ∈ B.projs, p.containsSym σ_new = Bool.false := by
        intro B hB p hp
        cases h : p.containsSym σ_new with
        | false => rfl
        | true =>
          exfalso
          exact hfresh (Or.inr ⟨B, hB, by
            simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]
            right; refine ⟨p, hp, ?_⟩
            cases p <;> simp [AbsProj.containsSym, AbsProj.symId?] at h ⊢ <;> exact h.symm⟩)
      have hres_step := OwnStateNestedOpen.resolvePendingLoanProjs hfresh_abs hS₁_new
          (fun B hB τ R hp hno => by
            have hτ : τ = τ_in := hppl_ty B hB u ℓ σ_new τ_in List.mem_cons_self τ R hp
            subst hτ
            exact ShrSpineOK_of_SymTyMatchesOwn hmatch hno)
          hnd_in hnd_ppl hnd_waits rfl
          (hresBor ℓ) hresLoan_indep (retiredId? := retiredId?) (edges := edges) (γt := γt) (M := M) (L := L)
          (S := S) (uMap := uMap₁) (bMap := bMap)
          (fracsEnv := fun id' => if (id' == Ident.unnamed u) = true then FracMap.empty else fracsEnv id')
          (loanFracsEnv := fun id' => if (id' == Ident.unnamed u) = true then FracMap.empty else loanFracsEnv id')
          (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut) (f_pool := f_pool) (qTargets := qTargets)
          (ls_pool := ls_pool) (S_ext := S_ext) (ρ := ρ_cur)
      dsimp only [SymReal.lv, SymReal.shrOrig] at hres_step
      icases hres_step $$ Hst₁ Hbor_ℓ with Hst₂
      let Ω₂ := Ω₁.resolvePendingLoanProjs ℓ σ_new
      have huniq₂ : Ω₂.UniqueLoanShr :=
        uniqueLoanShr_resolvePendingLoanProjs (uniqueLoanShr_set_of_noLoanShr huniq (fun _ => by simp [Val.countLoanShr]))
      have hno_dup' : ∀ ℓ', (vs_rest.map (Val.countBorrowMut ℓ')).sum ≤ 1 := fun ℓ' => by
        have h0 := hno_dup_bor ℓ'
        simp only [List.map_cons, List.sum_cons] at h0
        omega
      have hrel_nn₂ : ∀ u' σ' τ', (u', σ', τ') ∈ pairs_rest →
          (∀ ℓ', (u', ℓ', σ', τ') ∉ nestedPairs_rest) →
          (τ'.hasBorrows && τ'.nestedMutShapeOk) = Bool.false :=
        fun u' σ' τ' hp hne =>
          hrel_nonNested u' σ' τ' (List.mem_cons_of_mem _ hp) (fun ℓ' hm => by
            rcases List.mem_cons.mp hm with h_eq | hm_r
            · cases h_eq
              have hnd_sym := (ReleaseAbsValsNestedI.props hrel_this).2.1
              simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_sym
              exact hnd_sym.1 ⟨(u, σ_new, τ_in), hp, rfl⟩
            · exact hne ℓ' hm_r)
      have hnd_in₂ : ∀ B ∈ Ω₂.abs, B.inSlotData.Nodup := by
        intro B hB
        simp only [Ω₂, State.resolvePendingLoanProjs, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        exact RegionAbs.resolvePending_inSlotData_nodup (hfresh_abs B₀ hB₀) (hnd_in B₀ hB₀) (hnd_ppl B₀ hB₀)
      have hnd_ppl₂ : ∀ B ∈ Ω₂.abs, B.pendingProjLoansData.Nodup := by
        intro B hB
        simp only [Ω₂, State.resolvePendingLoanProjs, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        exact RegionAbs.resolvePending_pendingProjLoansData_nodup (hnd_ppl B₀ hB₀)
      have hnd_waits₂ : ∀ B ∈ Ω₂.abs, B.waitsOn.Nodup := by
        intro B hB
        simp only [Ω₂, State.resolvePendingLoanProjs, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        exact hnd_waits B₀ hB₀
      have hresBor₂ : ∀ ℓ', (∀ v shr, ctx.resBor ℓ' v shr ⊢ ctx.resBor ℓ' v shr ∗ ctx.resBor ℓ' v shr) ∨
          (Ω₂.abs.map fun C => C.projs.countP fun p => p.isPendingProjLoans && p.containsLoan ℓ').sum ≤ 1 := by
        intro ℓ'
        rcases hresBor ℓ' with hdup | hle
        · exact Or.inl hdup
        · refine Or.inr ?_
          simp only [Ω₂, State.resolvePendingLoanProjs, List.map_map, Function.comp_def]
          exact Nat.le_trans resolvePendingLoanProjs_countP_pending_le hle
      have hvars₁ : ρ₁.vars = ρ_cur.vars := foldl_resolvePending_vars ctx.edgeChildTys ℓ σ_new Ω₁.abs ρ_cur
      have hpairs₂ := hpairs'
      simp only [← hvars₁] at hpairs₂
      have hfind_eq : ∀ ℓ', Ω₂.findSharedLoanVal? ℓ' = Ω₀.findSharedLoanVal? ℓ' := by
        intro ℓ'
        rw [resolvePendingLoanProjs_findSharedLoanVal?]
        exact State.findSharedLoanVal?_eq_of_set_no_loanShr (huniq ℓ')
          (fun w_old hw => by rw [hnone] at hw; cases hw) (by simp [Val.containsLoanShr])
      have hshr₂ : ∀ q ∈ shrPairs, ∃ hv', EvalValData Ω₂ ρ₁.vars (.borrowShr q.2.1 q.2.2) (some hv') ∧
          ρ₁.vars.lookup? (.anon q.1) = some hv' := by
        intro q hq
        obtain ⟨hv', hev', hlk'⟩ := hshr q hq
        rw [hvars₁]
        exact ⟨hv', evalValData_congr_findShared hfind_eq hev', hlk'⟩
      have hppl_ty₂ : ∀ B ∈ Ω₂.abs, ∀ u' ℓ' σ' τ'_in, (u', ℓ', σ', τ'_in) ∈ nestedPairs_rest →
          ∀ τ' R', .pendingProjLoans ℓ' τ' R' ∈ B.projs → τ' = τ'_in := by
        intro B hB u' ℓ' σ' τ'_in hmn τ' R' hp'
        simp only [Ω₂, State.resolvePendingLoanProjs, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        simp only [List.mem_map] at hp'
        rcases hp' with ⟨p₀, hp₀, hpeq⟩
        cases p₀ with
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
          cases hpeq
        | pendingProjLoans ℓ₀ τ₀ R₀ =>
          dsimp only [AbsProj.resolvePendingLoan] at hpeq
          split at hpeq <;> cases hpeq
          exact hppl_ty B₀ hB₀ u' ℓ' σ' τ'_in (List.mem_cons_of_mem _ hmn) τ' R' hp₀
      icases (ih huniq₂ hno_dup' hrel_nn₂
          hnd_in₂ hnd_ppl₂ hnd_waits₂ hresBor₂ hppl_ty₂ hpairs₂ hshr₂) $$ Hst₂ Hbor_rest with Hupd
      iapply LLBC.Iris.LUpd_bind $$ Hupd
      iintro ⟨%S_sym', %uMap', %fracsEnv', %loanFracsEnv', %f_pool', %ls_pool', %hS_pres, Hst'⟩
      iapply LLBC.Iris.LUpd_intro
      iexists S_sym', uMap', fracsEnv', loanFracsEnv', f_pool', ls_pool'
      isplitl []
      · ipureintro
        intro σ' hnf
        have hne : σ' ≠ σ_new := fun heq => hnf (heq ▸ hfresh)
        rw [hS_pres σ' (fun h => hnf (fun hc => h (state_containsSym_resolvePending (state_containsSym_set_none hc hnone)))),
          hS₁_ne σ' hne]
      · dsimp only [applyPendingLoanWrapsITree, Ω₂, Ω₁, State.resolvePendingLoanProjs, State.set, ρ₁]
        iexact Hst'

/-! ### Part C: Nested `ReleaseAbsProjsI` Soundness (`projBorrows`, `projBorrowsEmpty`) -/

private theorem lookupSlotDataVal_remove_mid
    (l₀ l₁ : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    (e : (LLBCSharp.SlotKey × DataTy) × DataVal)
    (q : LLBCSharp.SlotKey × DataTy) (hne : e.1 ≠ q) :
    lookupSlotDataVal (l₀ ++ [e] ++ l₁) q = lookupSlotDataVal (l₀ ++ l₁) q := by
  simp [lookupSlotDataVal, List.findSome?_append, hne]

private theorem lookupSlotDataVal_zip_congr_forall₂
    {s₀ s₁ : List (LLBCSharp.SlotKey × DataTy)} {vals : List DataVal}
    {q : LLBCSharp.SlotKey × DataTy}
    (hf : List.Forall₂ (fun a b => (a ≠ q ∧ b ≠ q) ∨ a = b) s₀ s₁) :
    (s₀.zip vals).findSome? (fun (x, dv) => if x == q then some dv else none) =
      (s₁.zip vals).findSome? (fun (x, dv) => if x == q then some dv else none) := by
  induction hf generalizing vals with
  | nil => rfl
  | @cons a b sa sb hab _ ih =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      dsimp only [List.zip_cons_cons, List.findSome?]
      rcases hab with ⟨ha, hb⟩ | rfl
      · simp only [beq_false_of_ne ha, beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · cases (a == q)
        · exact ih
        · rfl

private theorem lookupSlotDataVal_append_zip_congr
    (t : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
    {s₀ s₁ : List (LLBCSharp.SlotKey × DataTy)} {vals : List DataVal}
    {q : LLBCSharp.SlotKey × DataTy}
    (hf : List.Forall₂ (fun a b => (a ≠ q ∧ b ≠ q) ∨ a = b) s₀ s₁) :
    lookupSlotDataVal (t ++ s₀.zip vals) q = lookupSlotDataVal (t ++ s₁.zip vals) q := by
  dsimp only [lookupSlotDataVal]
  rw [List.findSome?_append, List.findSome?_append, lookupSlotDataVal_zip_congr_forall₂ hf]

private theorem forall₂_append_congr {α : Type _} {R : α → α → Prop}
    {a₀ a₁ b₀ b₁ : List α} (h₀ : List.Forall₂ R a₀ b₀) (h₁ : List.Forall₂ R a₁ b₁) :
    List.Forall₂ R (a₀ ++ a₁) (b₀ ++ b₁) := by
  induction h₀ with
  | nil => exact h₁
  | cons ha _ ih => exact .cons ha ih

private theorem forall₂_refl_inr {α : Type _} (R : α → α → Prop) (xs : List α) :
    List.Forall₂ (fun a b => R a b ∨ a = b) xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.inr rfl) ih

private theorem absPendingProjShrInputs_congr_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {f : LLBCSharp.AbsProj → LLBCSharp.AbsProj}
    (hf : ∀ p, (∀ ℓ τ R, p ≠ .pendingProjLoans ℓ τ R) → ∀ ℓ τ R, f p ≠ .pendingProjLoans ℓ τ R)
    (hfp : ∀ ℓ τ R, f (.pendingProjLoans ℓ τ R) = .pendingProjLoans ℓ τ R) :
    ∀ ps, absPendingProjShrInputs (GF := GF) γt ctx (ps.map f) =
      absPendingProjShrInputs γt ctx ps
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons]
    have ih := absPendingProjShrInputs_congr_nonPending (γt := γt) (ctx := ctx) hf hfp ps
    by_cases hp : ∃ ℓ τ R, p = .pendingProjLoans ℓ τ R
    · obtain ⟨ℓ, τ, R, rfl⟩ := hp
      rw [hfp]; dsimp only [absPendingProjShrInputs]; rw [ih]
    · have hnp : ∀ ℓ τ R, f p ≠ .pendingProjLoans ℓ τ R :=
        hf p fun ℓ τ R h => hp ⟨ℓ, τ, R, h⟩
      have hlhs : absPendingProjShrInputs (GF := GF) γt ctx (f p :: ps.map f) =
          absPendingProjShrInputs γt ctx (ps.map f) := by
        cases hq : f p with
        | pendingProjLoans ℓ τ R => exact absurd hq (hnp ℓ τ R)
        | _ => rfl
      have hrhs : absPendingProjShrInputs (GF := GF) γt ctx (p :: ps) =
          absPendingProjShrInputs γt ctx ps := by
        cases hq : p with
        | pendingProjLoans ℓ τ R => exact absurd hq (fun h => hp ⟨ℓ, τ, R, h⟩)
        | _ => rfl
      rw [hlhs, hrhs, ih]

private theorem absPendingProjShrOutputs_congr_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {M : CoPset} {ctx : NestedResCtx GF} {f : LLBCSharp.AbsProj → LLBCSharp.AbsProj}
    (hf : ∀ p, (∀ ℓ τ R, p ≠ .pendingProjBorrows ℓ τ R) → ∀ ℓ τ R, f p ≠ .pendingProjBorrows ℓ τ R)
    (hfp : ∀ ℓ τ R, f (.pendingProjBorrows ℓ τ R) = .pendingProjBorrows ℓ τ R) :
    ∀ ps, absPendingProjShrOutputs (GF := GF) γt M ctx (ps.map f) =
      absPendingProjShrOutputs γt M ctx ps
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons]
    have ih := absPendingProjShrOutputs_congr_nonPending (γt := γt) (M := M) (ctx := ctx) hf hfp ps
    by_cases hp : ∃ ℓ τ R, p = .pendingProjBorrows ℓ τ R
    · obtain ⟨ℓ, τ, R, rfl⟩ := hp
      rw [hfp]; dsimp only [absPendingProjShrOutputs]; rw [ih]
    · have hnp : ∀ ℓ τ R, f p ≠ .pendingProjBorrows ℓ τ R :=
        hf p fun ℓ τ R h => hp ⟨ℓ, τ, R, h⟩
      have hlhs : absPendingProjShrOutputs (GF := GF) γt M ctx (f p :: ps.map f) =
          absPendingProjShrOutputs γt M ctx (ps.map f) := by
        cases hq : f p with
        | pendingProjBorrows ℓ τ R => exact absurd hq (hnp ℓ τ R)
        | _ => rfl
      have hrhs : absPendingProjShrOutputs (GF := GF) γt M ctx (p :: ps) =
          absPendingProjShrOutputs γt M ctx ps := by
        cases hq : p with
        | pendingProjBorrows ℓ τ R => exact absurd hq (fun h => hp ⟨ℓ, τ, R, h⟩)
        | _ => rfl
      rw [hlhs, hrhs, ih]

private theorem absPendingProjInputs_congr_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {f : LLBCSharp.AbsProj → LLBCSharp.AbsProj}
    (hf : ∀ p, (∀ ℓ τ R, p ≠ .pendingProjLoans ℓ τ R) → ∀ ℓ τ R, f p ≠ .pendingProjLoans ℓ τ R)
    (hfp : ∀ ℓ τ R, f (.pendingProjLoans ℓ τ R) = .pendingProjLoans ℓ τ R) :
    ∀ ps hvs, absPendingProjInputs (GF := GF) γt ctx (ps.map f) hvs =
      absPendingProjInputs γt ctx ps hvs
  | [], _ => rfl
  | p :: ps, hvs => by
    rw [List.map_cons]
    by_cases hp : ∃ ℓ τ R, p = .pendingProjLoans ℓ τ R
    · obtain ⟨ℓ, τ, R, rfl⟩ := hp
      rw [hfp]; dsimp only [absPendingProjInputs]
      cases giveBackDataTy? R τ
      · dsimp only
        rw [absPendingProjInputs_congr_nonPending (γt := γt) (ctx := ctx) hf hfp ps hvs]
      · cases hvs with
        | nil => rfl
        | cons _ hvs' =>
          dsimp only
          rw [absPendingProjInputs_congr_nonPending (γt := γt) (ctx := ctx) hf hfp ps hvs']
    · have hnp : ∀ ℓ τ R, f p ≠ .pendingProjLoans ℓ τ R :=
        hf p fun ℓ τ R h => hp ⟨ℓ, τ, R, h⟩
      have hlhs : absPendingProjInputs (GF := GF) γt ctx (f p :: ps.map f) hvs =
          absPendingProjInputs γt ctx (ps.map f) hvs := by
        cases hq : f p with
        | pendingProjLoans ℓ τ R => exact absurd hq (hnp ℓ τ R)
        | _ => rfl
      have hrhs : absPendingProjInputs (GF := GF) γt ctx (p :: ps) hvs =
          absPendingProjInputs γt ctx ps hvs := by
        cases hq : p with
        | pendingProjLoans ℓ τ R => exact absurd hq (fun h => hp ⟨ℓ, τ, R, h⟩)
        | _ => rfl
      rw [hlhs, hrhs]
      exact absPendingProjInputs_congr_nonPending (γt := γt) (ctx := ctx) hf hfp ps hvs

private theorem absPendingProjOutputs_congr_nonPending {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {f : LLBCSharp.AbsProj → LLBCSharp.AbsProj}
    (hf : ∀ p, (∀ ℓ τ R, p ≠ .pendingProjBorrows ℓ τ R) → ∀ ℓ τ R, f p ≠ .pendingProjBorrows ℓ τ R)
    (hfp : ∀ ℓ τ R, f (.pendingProjBorrows ℓ τ R) = .pendingProjBorrows ℓ τ R) :
    ∀ ps hvs, absPendingProjOutputs (GF := GF) γt M ctx inTable (ps.map f) hvs =
      absPendingProjOutputs γt M ctx inTable ps hvs
  | [], _ => rfl
  | p :: ps, hvs => by
    rw [List.map_cons]
    by_cases hp : ∃ ℓ τ R, p = .pendingProjBorrows ℓ τ R
    · obtain ⟨ℓ, τ, R, rfl⟩ := hp
      rw [hfp]; dsimp only [absPendingProjOutputs]
      cases giveBackDataTy? R τ
      · dsimp only
        rw [absPendingProjOutputs_congr_nonPending (γt := γt) (M := M) (ctx := ctx) hf hfp ps hvs]
      · cases hvs with
        | nil => rfl
        | cons _ hvs' =>
          dsimp only
          rw [absPendingProjOutputs_congr_nonPending (γt := γt) (M := M) (ctx := ctx) hf hfp ps hvs']
    · have hnp : ∀ ℓ τ R, f p ≠ .pendingProjBorrows ℓ τ R :=
        hf p fun ℓ τ R h => hp ⟨ℓ, τ, R, h⟩
      have hlhs : absPendingProjOutputs (GF := GF) γt M ctx inTable (f p :: ps.map f) hvs =
          absPendingProjOutputs γt M ctx inTable (ps.map f) hvs := by
        cases hq : f p with
        | pendingProjBorrows ℓ τ R => exact absurd hq (hnp ℓ τ R)
        | _ => rfl
      have hrhs : absPendingProjOutputs (GF := GF) γt M ctx inTable (p :: ps) hvs =
          absPendingProjOutputs γt M ctx inTable ps hvs := by
        cases hq : p with
        | pendingProjBorrows ℓ τ R => exact absurd hq (fun h => hp ⟨ℓ, τ, R, h⟩)
        | _ => rfl
      rw [hlhs, hrhs]
      exact absPendingProjOutputs_congr_nonPending (γt := γt) (M := M) (ctx := ctx) hf hfp ps hvs

theorem InterpAbsNested.releaseProj_n {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {dty : DataTy} {link : ProjReleaseLink}
    {dv_child : DataVal} {ResShr ResMut : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = some dty)
    (hlink_before : link.inSlotsBefore = A.inSlotData)
    (hlink_after : link.inSlotsAfter = ({ A with projs := pre ++ suf }).inSlotData)
    (hlink_ancSlot : link.ancSlot = .symProj σ R')
    (hlink_dty : link.dty = dty)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
    (hnd : ({ A with projs := pre ++ suf }.allInSlotData ctx.edgeChildTys).Nodup)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R')
    (hres_mut : ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child)
    (hnot_loan : ∀ ℓ τ R k, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
      ctx.loanChildSlot? ℓ = some k → k ≠ .symProj σ R') :
    let extraSlots := A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym ctx { A with projs := pre ++ suf }
        (wrapBackSlotNested extraSlots link dv_child v_back) q_req rawHeld appliedTable
        iprop(ResShr ∗ projShrHeld) iprop(ResMut ∗ projMutHeld) resHeld f_out extraOuts extraIn
        extraShrOuts extraShrIn := by
  intro extraSlots
  let A' : RegionAbs := { A with projs := pre ++ suf }
  let preMutSlots := A.loansMutData.map (fun (ℓ, τ) => (LLBCSharp.SlotKey.loan ℓ, τ)) ++
    pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?
  let sufMutSlots := suf.filterMap LLBCSharp.AbsProj.projLoansSlotData?
  have hpendL : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [A', LLBCSharp.RegionAbs.pendingProjLoansData]
    rw [hprojs]; simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?]
  have hpendB : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [A', LLBCSharp.RegionAbs.pendingProjBorrowsData]
    rw [hprojs]; simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjBorrowsSlotData?]
  have hchildOut_eq : A'.childOutSlotData ctx.edgeChildTys = A.childOutSlotData ctx.edgeChildTys := rfl
  have hin_A : A.inSlotData = preMutSlots ++ [(.symProj σ R', dty)] ++ sufMutSlots := by
    simp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData, hprojs,
      List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?,
      hgb, Option.map_some, List.filterMap_nil, preMutSlots, sufMutSlots, List.append_assoc]
  have hin_A' : A'.inSlotData = preMutSlots ++ sufMutSlots := by
    simp only [A', LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData,
      LLBCSharp.RegionAbs.loansMutData, List.filterMap_append, preMutSlots, sufMutSlots,
      List.append_assoc]
  have hall_in_A : A.allInSlotData ctx.edgeChildTys =
      preMutSlots ++ [(.symProj σ R', dty)] ++ (sufMutSlots ++ extraSlots) := by
    simp only [LLBCSharp.RegionAbs.allInSlotData, hin_A, extraSlots, List.append_assoc]
  have hall_in_A' : A'.allInSlotData ctx.edgeChildTys = preMutSlots ++ (sufMutSlots ++ extraSlots) := by
    simp only [LLBCSharp.RegionAbs.allInSlotData, hin_A', hpendL, hchildOut_eq, extraSlots, List.append_assoc]
  have hnot_slot : (.symProj σ R', dty) ∉ preMutSlots ++ (sufMutSlots ++ extraSlots) := by
    intro hmem
    rw [← List.append_assoc, ← hin_A'] at hmem
    rcases List.mem_append.mp hmem with hin | hex
    · rcases mem_inSlotData_slotKey hin with ⟨ℓ, hEq⟩ | ⟨σ₁, R₁, hEq⟩
      · cases hEq
      · rw [hin_A'] at hin
        rcases List.mem_append.mp hin with hpre | hsuf
        · simp only [preMutSlots, List.mem_append, List.mem_map, List.mem_filterMap] at hpre
          rcases hpre with ⟨⟨ℓ, _⟩, _, hEq'⟩ | ⟨p, hp, hslot⟩
          · cases hEq'
          · cases p with
            | projLoans σ₂ τ₂ R₂ =>
              simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hslot
              obtain ⟨_, _, hEq'⟩ := hslot; cases hEq'
              exact huniqSlot (.projLoans σ τ₂ R') (List.mem_append_left _ hp) ⟨rfl, rfl, rfl⟩
            | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hslot
        · simp only [sufMutSlots, List.mem_filterMap] at hsuf
          obtain ⟨p, hp, hslot⟩ := hsuf
          cases p with
          | projLoans σ₂ τ₂ R₂ =>
            simp only [LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hslot
            obtain ⟨_, _, hEq'⟩ := hslot; cases hEq'
            exact huniqSlot (.projLoans σ τ₂ R') (List.mem_append_right _ hp) ⟨rfl, rfl, rfl⟩
          | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hslot
    · rcases List.mem_append.mp hex with hpl | hco
      · obtain ⟨ℓ', R'', hEq⟩ := mem_pendingProjLoansData_slotKey hpl; cases hEq
      · obtain ⟨cid, i, hEq⟩ := mem_childOutSlotData_slotKey hco; cases hEq
  have hlen_pre_eq : preMutSlots.length = A.numLoansMut + (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length := by
    simp only [preMutSlots, List.length_append, List.length_map, LLBCSharp.RegionAbs.loansMutData_length,
      LLBCSharp.RegionAbs.numLoansMut]
  have hnin_A' : A.numInSlots = A'.numInSlots + 1 := by
    simp only [LLBCSharp.RegionAbs.numInSlots, hin_A, hin_A', List.length_append, List.length_singleton]
    omega
  have hnout_eq : A'.numOutSlots = A.numOutSlots := by
    simp only [RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length, A', hprojs,
      List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?,
      List.filterMap_nil, List.length_append]
    rfl
  have hall_out_eq : A'.allOutSlotData = A.allOutSlotData := by
    simp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.projBorrowsData, hpendB]
    dsimp only [A']; rw [hprojs]
    simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
  have hpend_in_eq : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A'.projs hvs =
      absPendingProjInputs γt ctx A.projs hvs := by
    intro hvs; dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps hvs, absPendingProjInputs (GF := GF) γt ctx (ps ++ suf) hvs =
        absPendingProjInputs γt ctx (ps ++ [.projLoans σ τ' R'] ++ suf) hvs from h pre hvs
    intro ps hvs
    induction ps generalizing hvs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjLoans ℓ₁ τ₁ R₁ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjInputs]
        cases giveBackDataTy? R₁ τ₁
        · dsimp only; rw [ih hvs]
        · cases hvs with
          | nil => rfl
          | cons _ _ => dsimp only; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs
  have hpend_shr_in_eq : absPendingProjShrInputs (GF := GF) γt ctx A'.projs =
      absPendingProjShrInputs γt ctx A.projs := by
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps, absPendingProjShrInputs (GF := GF) γt ctx (ps ++ suf) =
        absPendingProjShrInputs γt ctx (ps ++ [.projLoans σ τ' R'] ++ suf) from h pre
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjLoans _ _ _ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjShrInputs]; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact ih
  have hpend_shr_out_eq : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs =
      absPendingProjShrOutputs γt M ctx A.projs := by
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps, absPendingProjShrOutputs (GF := GF) γt M ctx (ps ++ suf) =
        absPendingProjShrOutputs γt M ctx (ps ++ [.projLoans σ τ' R'] ++ suf) from h pre
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjBorrows _ _ _ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjShrOutputs]; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => exact ih
  have hpend_out_eq : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := by
    intro tbl hvs; dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl (ps ++ suf) hvs =
        absPendingProjOutputs γt M ctx tbl (ps ++ [.projLoans σ τ' R'] ++ suf) hvs from h pre hvs
    intro ps hvs
    induction ps generalizing hvs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjBorrows ℓ₁ τ₁ R₁ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjOutputs]
        cases giveBackDataTy? R₁ τ₁
        · dsimp only; rw [ih hvs]
        · cases hvs with
          | nil => rfl
          | cons _ _ => dsimp only; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => exact ih hvs
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []
  · ipureintro; intro ℓ
    have hc : A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := by
      simp only [A', LLBCSharp.RegionAbs.containsTopBorrowShrRes]
    rw [hc, hfout]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_in Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi' Hpshr_in Hcshr HexShrIn
    ihave Hshr_atom := hres_shr $$ Hres_s
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    irevert Hpshr_in; rw [hpend_shr_in_eq]; iintro Hpshr_in
    imod Hrel $$ %hp %ls_in %hnd_in Hshr Hraw Hpsh Hpsi Hpshr_in Hcshr HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpshr_out, Hcshr_out, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    isplitl [Hpso]
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso
    · rw [hpend_shr_out_eq]; iframe Hpshr_out Hcshr_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %remVals %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen_rem, %hnd_in, %hcov_in⟩
      Hwp Hmut Hpmut' Hpend Hchild Hchild_s ⟨Hres_m, Hpm⟩ Hres HexIn HexShrIn Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi'
    let fullArgs := remVals.take preMutSlots.length ++ [dv_child] ++ remVals.drop preMutSlots.length
    have hwrap_eq : wrapBackSlotNested extraSlots link dv_child v_back remVals = v_back fullArgs := by
      dsimp only [wrapBackSlotNested]
      rw [hlink_before, hlink_after, hlink_ancSlot, hlink_dty, hin_A, hin_A']
      have hlen_rem' : remVals.length = (preMutSlots ++ (sufMutSlots ++ extraSlots)).length := by
        rw [← hall_in_A']; exact hlen_rem
      have hins := list_map_lookupSlotDataVal_insert (pre := preMutSlots) (suf := sufMutSlots ++ extraSlots)
        (k := (.symProj σ R', dty)) (dv := dv_child) hnot_slot (hall_in_A' ▸ hnd) hlen_rem'
      dsimp only [fullArgs]
      simpa only [List.append_assoc] using congrArg v_back hins
    have hlen_pre_le : preMutSlots.length ≤ remVals.length := by
      rw [hlen_rem, hall_in_A']; simp only [List.length_append]; omega
    have hnl : A'.numLoansMut = A.numLoansMut := rfl
    have hnin_le : preMutSlots.length ≤ A'.numInSlots := by
      rw [RegionAbs.numInSlots_eq, hlen_pre_eq, hnl]
      dsimp only [A', LLBCSharp.RegionAbs.projLoansData]; simp [List.filterMap_append]
    have hnl_le : A.numLoansMut ≤ preMutSlots.length := by
      rw [hlen_pre_eq]; exact Nat.le_add_right _ _
    have hlen_full : fullArgs.length = (A.allInSlotData ctx.edgeChildTys).length := by
      have hall_len : (A.allInSlotData ctx.edgeChildTys).length = (A'.allInSlotData ctx.edgeChildTys).length + 1 := by
        simp only [hall_in_A, hall_in_A', List.length_append, List.length_singleton]; omega
      have hlen_rem' : remVals.length = (A'.allInSlotData ctx.edgeChildTys).length := hlen_rem
      simp only [fullArgs, List.length_append, List.length_singleton, List.length_take_of_le hlen_pre_le,
        List.length_drop]
      omega
    have htake_full : fullArgs.take A.numLoansMut = remVals.take A.numLoansMut := by
      simp only [fullArgs, List.append_assoc, List.take_append_of_le_length
        (by rw [List.length_take_of_le hlen_pre_le]; exact hnl_le)]
      exact List.take_take.trans (by simp [Nat.min_eq_left hnl_le])
    have hdrop_numIn : fullArgs.drop A.numInSlots = remVals.drop A'.numInSlots := by
      have hlen_t : (remVals.take preMutSlots.length ++ [dv_child]).length = preMutSlots.length + 1 := by
        rw [List.length_append, List.length_singleton, List.length_take_of_le hlen_pre_le]
      rw [hnin_A', show fullArgs = (remVals.take preMutSlots.length ++ [dv_child]) ++ remVals.drop preMutSlots.length from rfl,
        List.drop_append]
      rw [List.drop_eq_nil_of_le (by rw [hlen_t]; exact Nat.add_le_add_right hnin_le 1), List.nil_append,
        hlen_t, List.drop_drop]
      congr 1; omega
    have hproj_A' : A'.projLoansData.length = (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length +
        (suf.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length := by
      dsimp only [A', LLBCSharp.RegionAbs.projLoansData]; simp [List.filterMap_append]
    have hdrop_proj : (fullArgs.drop A.numLoansMut).take A.projLoansData.length =
        ((remVals.drop A.numLoansMut).take (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length) ++
          [dv_child] ++
          (((remVals.drop A.numLoansMut).take A'.projLoansData.length).drop
            (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length) := by
      let n₁ := A.numLoansMut
      let n₂ := (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length
      let n₃ := (suf.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length
      have hlen_t0 : (remVals.take preMutSlots.length).length = n₁ + n₂ := by
        rw [List.length_take_of_le hlen_pre_le, hlen_pre_eq]
      have hlen_t : (remVals.take preMutSlots.length ++ [dv_child]).length = n₁ + n₂ + 1 := by
        rw [List.length_append, List.length_singleton, hlen_t0]
      have hdrop₁ : fullArgs.drop n₁ =
          (remVals.drop n₁).take n₂ ++ dv_child :: remVals.drop (n₁ + n₂) := by
        change ((remVals.take preMutSlots.length ++ [dv_child]) ++ remVals.drop preMutSlots.length).drop n₁ = _
        rw [List.drop_append, hlen_t, Nat.sub_eq_zero_of_le (by omega),
          List.drop_zero, List.drop_append, hlen_t0, Nat.sub_eq_zero_of_le (Nat.le_add_right n₁ n₂),
          List.drop_zero, List.drop_take, hlen_pre_eq, Nat.add_sub_cancel_left]
        change List.take n₂ (List.drop n₁ remVals) ++ [dv_child] ++ List.drop (n₁ + n₂) remVals = _
        simp only [List.append_assoc, List.singleton_append]
      have hproj_A : A.projLoansData.length = n₂ + 1 + n₃ := by
        dsimp only [LLBCSharp.RegionAbs.projLoansData]; rw [hprojs]
        simp [List.filterMap_append, LLBCSharp.AbsProj.projLoansSlotData?, hgb, n₂, n₃]; omega
      have hn₂_le : n₂ ≤ (remVals.drop n₁).length := by
        have hlen_rem' : remVals.length = (A'.allInSlotData ctx.edgeChildTys).length := hlen_rem
        have hlen_app : (preMutSlots ++ (sufMutSlots ++ extraSlots)).length =
            preMutSlots.length + (sufMutSlots ++ extraSlots).length := List.length_append
        rw [List.length_drop, hlen_rem', hall_in_A', hlen_app, hlen_pre_eq]
        dsimp only [n₁, n₂]; omega
      have htake_eq : ((remVals.drop n₁).take n₂).length = n₂ := List.length_take_of_le hn₂_le
      rw [hdrop₁, hproj_A, List.take_append, htake_eq, List.take_take,
        Nat.min_eq_right (Nat.le_trans (Nat.le_add_right n₂ 1) (Nat.le_add_right _ n₃))]
      have hsub : n₂ + 1 + n₃ - n₂ = n₃ + 1 := by omega
      rw [hsub, List.take_succ_cons]
      have h1 : (remVals.drop (n₁ + n₂)).take n₃ =
          ((remVals.drop n₁).take (n₂ + n₃)).drop n₂ := by
        rw [List.drop_take, Nat.add_sub_cancel_left, List.drop_drop]
      rw [h1, ← hproj_A']; simp only [List.append_assoc, List.singleton_append]; rfl
    have hplen_le : A'.projLoansData.length ≤ (remVals.drop A'.numLoansMut).length := by
      have hlen_rem' : remVals.length = (A'.allInSlotData ctx.edgeChildTys).length := hlen_rem
      have hlen_app1 : (preMutSlots ++ (sufMutSlots ++ extraSlots)).length =
          preMutSlots.length + (sufMutSlots ++ extraSlots).length := List.length_append
      have hlen_app2 : (sufMutSlots ++ extraSlots).length = sufMutSlots.length + extraSlots.length := List.length_append
      rw [List.length_drop, hlen_rem', hall_in_A', hlen_app1, hlen_app2, hlen_pre_eq, hproj_A', hnl]
      dsimp only [sufMutSlots]
      omega
    have hpmut_split := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps₀ := pre) (ps₁ := suf)
      (hvs₀ := ((remVals.drop A'.numLoansMut).take A'.projLoansData.length).take
        (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (hvs₁ := ((remVals.drop A'.numLoansMut).take A'.projLoansData.length).drop
        (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (List.length_take_of_le (by
        rw [List.length_take_of_le hplen_le, hproj_A']; exact Nat.le_add_right _ _))
    rw [List.take_append_drop] at hpmut_split
    have htake_take_eq : ((remVals.drop A'.numLoansMut).take A'.projLoansData.length).take
        (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length =
        (remVals.drop A.numLoansMut).take (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length := by
      rw [hnl, List.take_take, Nat.min_eq_left (by rw [hproj_A']; exact Nat.le_add_right _ _)]
    have hpmut_full := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
      (ps₀ := pre) (ps₁ := [.projLoans σ τ' R'] ++ suf)
      (hvs₀ := (remVals.drop A.numLoansMut).take (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (hvs₁ := dv_child :: ((remVals.drop A.numLoansMut).take A'.projLoansData.length).drop
        (pre.filterMap LLBCSharp.AbsProj.projLoansSlotData?).length)
      (List.length_take_of_le (by
        rw [List.length_drop, hlen_rem, hall_in_A', List.length_append, hlen_pre_eq]; omega))
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    have hzip_eq :
        ((A.allInSlotData ctx.edgeChildTys).zip fullArgs) =
          (preMutSlots.zip (remVals.take preMutSlots.length)) ++
            [(((.symProj σ R', dty), dv_child))] ++
            ((sufMutSlots ++ extraSlots).zip (remVals.drop preMutSlots.length)) ∧
        ((A'.allInSlotData ctx.edgeChildTys).zip remVals) =
          (preMutSlots.zip (remVals.take preMutSlots.length)) ++
            ((sufMutSlots ++ extraSlots).zip (remVals.drop preMutSlots.length)) := by
      have hlen1 : preMutSlots.length = (remVals.take preMutSlots.length).length :=
        (List.length_take_of_le hlen_pre_le).symm
      have hlen2 : (sufMutSlots ++ extraSlots).length = (remVals.drop preMutSlots.length).length := by
        have hlen_rem' : remVals.length = (A'.allInSlotData ctx.edgeChildTys).length := hlen_rem
        have hlen_app : (preMutSlots ++ (sufMutSlots ++ extraSlots)).length =
            preMutSlots.length + (sufMutSlots ++ extraSlots).length := List.length_append
        rw [List.length_drop, hlen_rem', hall_in_A', hlen_app]; omega
      constructor
      · rw [hall_in_A]
        change ((preMutSlots ++ [(LLBCSharp.SlotKey.symProj σ R', dty)]) ++ (sufMutSlots ++ extraSlots)).zip
          ((remVals.take preMutSlots.length ++ [dv_child]) ++ remVals.drop preMutSlots.length) = _
        have hlen1' : (preMutSlots ++ [(LLBCSharp.SlotKey.symProj σ R', dty)]).length =
            (remVals.take preMutSlots.length ++ [dv_child]).length :=
          (@List.length_append _ preMutSlots [(LLBCSharp.SlotKey.symProj σ R', dty)]).trans
            ((congrArg (· + 1) hlen1).trans (@List.length_append _ (remVals.take preMutSlots.length) [dv_child]).symm)
        rw [List.zip_append hlen1', List.zip_append hlen1]
        rfl
      · rw [hall_in_A', ← List.take_append_drop preMutSlots.length remVals]
        rw [List.zip_append hlen1, List.take_append_drop]
    have hzip_lookup_ne : ∀ (q : LLBCSharp.SlotKey × DataTy), q.1 ≠ .symProj σ R' →
        lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullArgs) q =
        lookupSlotDataVal (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip remVals) q := by
      intro q hnq
      rw [hzip_eq.1, hzip_eq.2, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc appliedTable]
      exact lookupSlotDataVal_remove_mid (appliedTable ++ preMutSlots.zip (remVals.take preMutSlots.length))
        ((sufMutSlots ++ extraSlots).zip (remVals.drop preMutSlots.length))
        (((.symProj σ R', dty), dv_child)) q (fun h => hnq (congrArg Prod.fst h).symm)
    irevert Hwp; rw [hwrap_eq]; iintro Hwp
    have hmut_eq : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A') (remVals.take A'.numLoansMut) nestedIns =
        absMutLoanInputsNested γt L (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) nestedIns := by
      change absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (remVals.take A.numLoansMut) nestedIns = _
      rw [htake_full]
    irevert Hmut; rw [hmut_eq]; iintro Hmut0
    ihave Hmut_atom := hres_mut $$ Hres_m
    icases hpmut_split.mp $$ Hpmut' with ⟨Hpm_pre, Hpm_suf⟩
    irevert Hpm_pre; rw [htake_take_eq]; iintro Hpm_pre
    ihave Hpmut0 : absProjMutInputs (GF := GF) γt S_sym A.projs
        ((fullArgs.drop A.numLoansMut).take A.projLoansData.length) $$
        [Hpm_pre Hmut_atom Hpm_suf]
    · rw [hdrop_proj, hprojs]
      simp only [List.append_assoc, List.singleton_append]
      rw [List.singleton_append] at hpmut_full
      iapply hpmut_full.mpr
      isplitl [Hpm_pre]; · iexact Hpm_pre
      dsimp only [List.singleton_append, absProjMutInputs]; rw [hgb]; dsimp only
      irevert Hpm_suf; rw [hnl]; iintro Hpm_suf
      iframe Hmut_atom Hpm_suf
    have hpend_drop_eq : (A'.numInSlots : Nat) = A'.numInSlots := rfl
    irevert Hpend Hchild HexIn
    have hpend_arg : (remVals.drop A'.numInSlots).take A'.pendingProjLoansData.length =
        (fullArgs.drop A.numInSlots).take A.pendingProjLoansData.length := by
      rw [hdrop_numIn, hpendL]
    have hchild_arg : remVals.drop (A'.numInSlots + A'.pendingProjLoansData.length) =
        fullArgs.drop (A.numInSlots + A.pendingProjLoansData.length) := by
      rw [← List.drop_drop, ← List.drop_drop, hdrop_numIn, hpendL]
    have hexIn_eq : extraInsEval (GF := GF) ctx A'.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip remVals) =
        extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullArgs) := by
      refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
      dsimp only [extractChildVals]; apply List.map_congr_left; intro q hq
      rw [List.mem_mapIdx] at hq; obtain ⟨i, _, rfl⟩ := hq
      exact (hzip_lookup_ne (.childOut p.1 A.absId i, (ctx.edgeChildTys p.1 A.absId)[i]) (fun h => by cases h)).symm
    rw [hpend_in_eq, hpend_arg, hchild_arg, hexIn_eq]
    iintro Hpend0 Hchild0 HexIn0
    ihave Hshr_atom := hres_shr $$ Hres_s
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    imod Hfun $$ %fullArgs %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_full, hnd_in, hcov_in⟩
      Hwp Hmut0 Hpmut0 Hpend0 Hchild0 Hchild_s Hpm Hres HexIn0 HexShrIn Hshr Hraw Hpsh Hpsi0 with
      ⟨%allOuts, %ls_out, ⟨%hret, %hnodup_out, %hcov_out⟩, HΨ, Hkp, Hpout, Hpout_pend, Hres_out, Hrem, Hrem_s, Hshr_out, Hpso, HexOut, HexShrOut⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []
    · ipureintro; rw [hall_out_eq]; exact ⟨hret, hnodup_out, hcov_out⟩
    have hres_out_eq : absNestedLoanResiduals (GF := GF) ctx (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) nestedIns =
        absNestedLoanResiduals ctx (regionAbsLoanMutTys A') (remVals.take A'.numLoansMut) nestedIns := by
      change absNestedLoanResiduals (GF := GF) ctx (regionAbsLoanMutTys A) (fullArgs.take A.numLoansMut) nestedIns =
        absNestedLoanResiduals ctx (regionAbsLoanMutTys A) (remVals.take A.numLoansMut) nestedIns
      rw [htake_full]
    irevert Hres_out; rw [hres_out_eq]; iintro Hres_out
    iframe HΨ Hres_out
    have hnb_eq : A'.numBorrowsMut = A.numBorrowsMut := rfl
    have hbm_eq : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    isplitl [Hkp]
    · rw [hall_out_eq, hnb_eq, hbm_eq]; iexact Hkp
    isplitl [Hpout]
    · have hpout_eq : ∀ (pre suf : List LLBCSharp.AbsProj) (hvs : List DataVal),
          absProjMutOutputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
          absProjMutOutputs γt S_sym (pre ++ suf) hvs := by
        intro pre suf hvs
        induction pre generalizing hvs with
        | nil => rfl
        | cons q qs ih =>
          cases q with
          | projBorrows s t r =>
            dsimp only [List.cons_append, absProjMutOutputs]
            cases giveBackDataTy? r t with
            | none => exact ih hvs
            | some _ => cases hvs with
              | nil => rfl
              | cons hv hvs' => dsimp only; rw [ih hvs']
          | _ => exact ih hvs
      rw [hall_out_eq, hnout_eq, hnb_eq, hprojs, hpout_eq]; iexact Hpout
    isplitl [Hpout_pend]
    · rw [hall_out_eq, hnout_eq, hpend_out_eq]
      have hcongr_out : absPendingProjOutputs (GF := GF) γt M ctx
            (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip fullArgs) A.projs
            ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
          absPendingProjOutputs γt M ctx
            (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip remVals) A.projs
            ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) :=
        absPendingProjOutputs_congr_inTable fun ℓ τ R k hm hk => (hzip_lookup_ne _ (hnot_loan ℓ τ R k hm hk)).symm
      rw [hcongr_out]; iexact Hpout_pend
    isplitl [Hrem]; · rw [hall_out_eq]; iexact Hrem
    isplitl [Hrem_s]; · iexact Hrem_s
    isplitl [Hshr_out]; · iexact Hshr_out
    isplitl [Hpso]
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
            pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso
    · rw [hall_out_eq]; iframe HexOut HexShrOut

theorem OwnAbsEntryNested.releaseProj'_n {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {dty : DataTy} {link : ProjReleaseLink}
    {dv_child : DataVal} {ResShr ResMut : IProp GF} {backAnc : BackClosure Eff}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = some dty)
    (hlink_before : link.inSlotsBefore = A.inSlotData)
    (hlink_after : link.inSlotsAfter = ({ A with projs := pre ++ suf }).inSlotData)
    (hlink_ancSlot : link.ancSlot = .symProj σ R')
    (hlink_dty : link.dty = dty)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoans = Bool.true ∧ p.symId = σ ∧ p.regions = R'))
    (hnd : ({ A with projs := pre ++ suf }.allInSlotData ctx.edgeChildTys).Nodup)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R')
    (hres_mut : ResMut ⊢ projMutAtom γt S_sym σ τ' R' dv_child)
    (hnot_loan : ∀ ℓ τ R k, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
      ctx.loanChildSlot? ℓ = some k → k ≠ .symProj σ R')
    (hback_old : ρ.getBack A.absId = some backAnc)
    (hback_new : ρ'.getBack A.absId =
      some (wrapBackSlotNested (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys) link dv_child backAnc)) :
    ResShr -∗ ResMut -∗
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn -∗
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out { A with projs := pre ++ suf }
        extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested]
  have hisStatic : ({ A with projs := pre ++ suf } : RegionAbs).isStatic = A.isStatic := rfl
  rw [hisStatic]
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro Hrs Hrm ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      ⟨%hlook, %hq, %happ, %hex⟩, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    have hvb : v_back = backAnc := by rw [hback_old] at hlook; cases hlook; rfl
    subst v_back
    isplitl []; · iexact Hag
    iexists (wrapBackSlotNested (A.pendingProjLoansData ++ A.childOutSlotData ctx.edgeChildTys) link dv_child backAnc),
      rawHeld, appliedTable, iprop(ResShr ∗ projShrHeld), iprop(ResMut ∗ projMutHeld), resHeld
    isplitl []; · ipureintro; exact ⟨hback_new, hq, happ, hex⟩
    iframe Hraw Hrs Hpsh Hrm Hpmh Hres
    iapply (InterpAbsNested.releaseProj_n hprojs hgb hlink_before hlink_after hlink_ancSlot hlink_dty
      huniqSlot hnd hres_shr hres_mut hnot_loan) $$ Hinterp
  · iintro _ _ ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    rw [hprojs] at hp; simp at hp

theorem InterpAbsNested.releaseProjEmpty_n {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF} {f_out : FracMap}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {ResShr : IProp GF}
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hgb : giveBackDataTy? R' τ' = none)
    (hres_shr : ResShr ⊢ projShrAtom γt S_sym σ τ' R') :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn ⊢
      InterpAbsNested γt M L S S_sym ctx { A with projs := pre ++ suf }
        v_back q_req rawHeld appliedTable iprop(ResShr ∗ projShrHeld) projMutHeld resHeld f_out
        extraOuts extraIn extraShrOuts extraShrIn := by
  let A' : RegionAbs := { A with projs := pre ++ suf }
  have hpendL : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [A', LLBCSharp.RegionAbs.pendingProjLoansData]
    rw [hprojs]; simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?]
  have hpendB : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [A', LLBCSharp.RegionAbs.pendingProjBorrowsData]
    rw [hprojs]; simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjBorrowsSlotData?]
  have hprojL : A'.projLoansData = A.projLoansData := by
    dsimp only [A', LLBCSharp.RegionAbs.projLoansData]
    rw [hprojs]; simp [List.filterMap_append, LLBCSharp.AbsProj.projLoansSlotData?, hgb]
  have hin : A'.inSlotData = A.inSlotData := by
    dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.loansMutData]
    change _ ++ A'.projLoansData = _ ++ A.projLoansData; rw [hprojL]
  have hall_in : A'.allInSlotData ctx.edgeChildTys = A.allInSlotData ctx.edgeChildTys := by
    dsimp only [LLBCSharp.RegionAbs.allInSlotData]; rw [hin, hpendL]; rfl
  have hnin : A'.numInSlots = A.numInSlots := by
    dsimp only [LLBCSharp.RegionAbs.numInSlots]; rw [hin]
  have hnout : A'.numOutSlots = A.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, ← regionAbsBorrowMutTys_length,
      ← regionAbsBorrowMutTys_length]
    have hbor_eq : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    rw [hbor_eq]; dsimp only [A']; rw [hprojs]
    simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
  have hall_out : A'.allOutSlotData = A.allOutSlotData := by
    dsimp only [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.projBorrowsData]
    rw [hpendB]; dsimp only [A']; rw [hprojs]
    simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projBorrowsSlotData?]
  have hpend_in_eq : ∀ hvs, absPendingProjInputs (GF := GF) γt ctx A'.projs hvs =
      absPendingProjInputs γt ctx A.projs hvs := by
    intro hvs; dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps hvs, absPendingProjInputs (GF := GF) γt ctx (ps ++ suf) hvs =
        absPendingProjInputs γt ctx (ps ++ [.projLoans σ τ' R'] ++ suf) hvs from h pre hvs
    intro ps hvs
    induction ps generalizing hvs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjLoans ℓ₁ τ₁ R₁ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjInputs]
        cases giveBackDataTy? R₁ τ₁
        · dsimp only; rw [ih hvs]
        · cases hvs with | nil => rfl | cons _ _ => dsimp only; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs
  have hpend_shr_in_eq : absPendingProjShrInputs (GF := GF) γt ctx A'.projs =
      absPendingProjShrInputs γt ctx A.projs := by
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps, absPendingProjShrInputs (GF := GF) γt ctx (ps ++ suf) =
        absPendingProjShrInputs γt ctx (ps ++ [.projLoans σ τ' R'] ++ suf) from h pre
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjLoans _ _ _ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjShrInputs]; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact ih
  have hpend_shr_out_eq : absPendingProjShrOutputs (GF := GF) γt M ctx A'.projs =
      absPendingProjShrOutputs γt M ctx A.projs := by
    dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps, absPendingProjShrOutputs (GF := GF) γt M ctx (ps ++ suf) =
        absPendingProjShrOutputs γt M ctx (ps ++ [.projLoans σ τ' R'] ++ suf) from h pre
    intro ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjBorrows _ _ _ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjShrOutputs]; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => exact ih
  have hpend_out_eq : ∀ tbl hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl A'.projs hvs =
      absPendingProjOutputs γt M ctx tbl A.projs hvs := by
    intro tbl hvs; dsimp only [A']; rw [hprojs]
    suffices h : ∀ ps hvs, absPendingProjOutputs (GF := GF) γt M ctx tbl (ps ++ suf) hvs =
        absPendingProjOutputs γt M ctx tbl (ps ++ [.projLoans σ τ' R'] ++ suf) hvs from h pre hvs
    intro ps hvs
    induction ps generalizing hvs with
    | nil => rfl
    | cons q qs ih =>
      cases q with
      | pendingProjBorrows ℓ₁ τ₁ R₁ =>
        dsimp only [List.cons_append, List.append_assoc, absPendingProjOutputs]
        cases giveBackDataTy? R₁ τ₁
        · dsimp only; rw [ih hvs]
        · cases hvs with | nil => rfl | cons _ _ => dsimp only; rw [ih]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => exact ih hvs
  dsimp only [InterpAbsNested]
  iintro ⟨%hfout, Hboth⟩
  isplitl []
  · ipureintro; intro ℓ
    have hc : A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := by
      simp only [A', LLBCSharp.RegionAbs.containsTopBorrowShrRes]
    rw [hc, hfout]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_in Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi' Hpshr_in Hcshr HexShrIn
    ihave Hshr_atom := hres_shr $$ Hres_s
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    irevert Hpshr_in; rw [hpend_shr_in_eq]; iintro Hpshr_in
    imod Hrel $$ %hp %ls_in %hnd_in Hshr Hraw Hpsh Hpsi Hpshr_in Hcshr HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpshr_out, Hcshr_out, HexShrOut⟩
    imodintro
    iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    isplitl [Hshr_out]; · iexact Hshr_out
    isplitl [Hpso]
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso
    · rw [hpend_shr_out_eq]; iframe Hpshr_out Hcshr_out HexShrOut
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp Hwp Hmut Hpmut' Hpend Hchild Hchild_s Hpm Hres HexIn HexShrIn Hshr Hraw ⟨Hres_s, Hpsh⟩ Hpsi'
    have hpmut_eq : absProjMutInputs (GF := GF) γt S_sym A.projs ((allIns.drop A.numLoansMut).take A.projLoansData.length) =
        absProjMutInputs γt S_sym A'.projs ((allIns.drop A'.numLoansMut).take A'.projLoansData.length) := by
      have hnl : A'.numLoansMut = A.numLoansMut := rfl
      have hpl : A'.projLoansData.length = A.projLoansData.length := congrArg List.length hprojL
      rw [hnl, hpl]; dsimp only [A']; rw [hprojs]
      exact absProjMutInputs_insert_empty hgb pre suf _
    have hp_all : allIns.length = (A.allInSlotData ctx.edgeChildTys).length ∧
        ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in) := by
      rw [← hall_in]; exact hp
    irevert Hmut Hpmut' Hpend Hchild HexIn
    have hnl : A'.numLoansMut = A.numLoansMut := rfl
    have hm_eq : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
    rw [hm_eq, ← hpmut_eq, hnl, hpend_in_eq, hnin, hpendL, hall_in]
    iintro Hmut Hpmut Hpend Hchild HexIn
    ihave Hshr_atom := hres_shr $$ Hres_s
    have hpsi_eq : absProjShrInputs (GF := GF) γt S_sym A.projs ⊣⊢
        projShrAtom γt S_sym σ τ' R' ∗ absProjShrInputs γt S_sym (pre ++ suf) := by
      rw [hprojs, List.append_assoc]
      exact (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ' R'] ++ suf)).trans
        ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrInputs]; exact .rfl)).trans
          (BI.sep_left_comm.trans (BI.sep_congr_right (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)))
    ihave Hpsi : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hshr_atom Hpsi']
    · iapply hpsi_eq.mpr; iframe Hshr_atom Hpsi'
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hp_all Hwp Hmut Hpmut Hpend Hchild Hchild_s Hpm Hres HexIn HexShrIn Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hret, %hnd_out, %hcov_out⟩, HΨ, Hkp, Hpout, Hpout_pend, Hres_out, Hrem, Hrem_s, Hshr_out, Hpso, HexOut, HexShrOut⟩
    imodintro
    iexists allOuts, ls_out
    isplitl []
    · ipureintro; rw [hall_out]; exact ⟨hret, hnd_out, hcov_out⟩
    iframe HΨ Hres_out
    have hnb : A'.numBorrowsMut = A.numBorrowsMut := rfl
    have hbm : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
    isplitl [Hkp]; · rw [hall_out, hnb, hbm]; iexact Hkp
    isplitl [Hpout]
    · have hpout_eq : ∀ (pre suf : List LLBCSharp.AbsProj) (hvs : List DataVal),
          absProjMutOutputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ' R'] ++ suf) hvs =
          absProjMutOutputs γt S_sym (pre ++ suf) hvs := by
        intro pre suf hvs
        induction pre generalizing hvs with
        | nil => rfl
        | cons q qs ih =>
          cases q with
          | projBorrows s t r =>
            dsimp only [List.cons_append, absProjMutOutputs]
            cases giveBackDataTy? r t with
            | none => exact ih hvs
            | some _ => cases hvs with
              | nil => rfl
              | cons hv hvs' => dsimp only; rw [ih hvs']
          | _ => exact ih hvs
      rw [hall_out, hnout, hnb, hprojs, hpout_eq]; iexact Hpout
    isplitl [Hpout_pend]
    · rw [hall_out, hnout, hpend_out_eq]; iexact Hpout_pend
    isplitl [Hrem]; · rw [hall_out]; iexact Hrem
    isplitl [Hrem_s]; · iexact Hrem_s
    isplitl [Hshr_out]; · iexact Hshr_out
    isplitl [Hpso]
    · have hpso_iff : absProjShrOutputs (GF := GF) γt S_sym A.projs ⊣⊢
          absProjShrOutputs γt S_sym (pre ++ suf) := by
        rw [hprojs, List.append_assoc]
        exact (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym)
            pre ([.projLoans σ τ' R'] ++ suf)).trans
          ((BI.sep_congr_right (by dsimp only [List.singleton_append, absProjShrOutputs]; exact .rfl)).trans
            (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre suf).symm)
      iapply hpso_iff.mp $$ Hpso
    · rw [hall_out]; iframe HexOut HexShrOut

theorem OwnAbsEntryNested.releaseProjEmpty_n {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    {pre suf : List LLBCSharp.AbsProj} {σ : LLBCSharp.SymId} {τ' : LLBCSharp.Ty}
    {R' : List LLBCSharp.RegionVar} {ResShr : IProp GF}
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
  cases hs : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro Hrs ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
      %hpure, Hraw, Hpsh, Hpmh, Hres, Hinterp⟩
    isplitl []; · iexact Hag
    iexists v_back, rawHeld, appliedTable, iprop(ResShr ∗ projShrHeld), projMutHeld, resHeld
    isplitl []; · ipureintro; exact hpure
    iframe Hraw Hrs Hpsh Hpmh Hres
    iapply (InterpAbsNested.releaseProjEmpty_n hprojs hgb hres_shr) $$ Hinterp
  · iintro _ ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A).mp hwf).1
    rw [hprojs] at hp; simp at hp

private theorem OwnStateNestedOpen.updateAbsProjs_setBack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs} {projs' : List LLBCSharp.AbsProj}
    {back' : BackClosure Eff}
    (hmem : A ∈ Ω.abs)
    (hp_some : ∀ p ∈ projs', p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) :
    let ρ' := ρ.setBack A.absId back'
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ -∗
      (OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
          (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) -∗
        OwnAbsEntryNested γt M L S S_sym ρ' ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId)
          { A with projs := projs' } (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) -∗
      OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext
        (Ω.updateAbsProjs A.absId projs') ρ' := by
  intro ρ'
  unfold OwnStateNestedOpen
  iintro ⟨⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_env, %hshr_abs,
      %hqt, %hS, %hval, %hagree, _, %hS_ext, %hcoh⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩ Hstep
  icases (OwnAbsListNested.focus_abs_n hnd hmem).mp $$ Habs with ⟨HA, Habs_rem⟩
  ihave HA' := Hstep $$ HA
  have hmap_id : (Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    dsimp only [LLBCSharp.State.updateAbsProjs]; rw [List.map_map]
    exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
  have hnd' : ((Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId).Nodup := hmap_id ▸ hnd
  have hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω :=
    stateValSymBs_updateAbsProjs Ω A.absId projs'
  have hcbr_eq : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
    intro ℓ; simp only [LLBCSharp.State.containsBorrowShrRes, LLBCSharp.State.updateAbsProjs,
      LLBCSharp.RegionAbs.containsBorrowShrRes]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hcls_eq : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
    intro ℓ; simp only [LLBCSharp.State.containsLoanShr, LLBCSharp.State.updateAbsProjs,
      LLBCSharp.RegionAbs.containsLoanShr]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hfind_eq' : ∀ ℓ, (Ω.updateAbsProjs A.absId projs').findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
    intro ℓ; dsimp only [LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.updateAbsProjs]
    congr 1; simp only [List.findSome?_map]; funext _
    apply congrArg (fun fn => List.findSome? fn Ω.abs)
    funext B; dsimp only [Function.comp_apply]; split <;> rfl
  have hfold_eq : foldAbsFrac (Ω.updateAbsProjs A.absId projs').abs fracsAbsOut = foldAbsFrac Ω.abs fracsAbsOut := by
    dsimp only [foldAbsFrac, LLBCSharp.State.updateAbsProjs]; rw [List.foldr_map]
    congr 1; funext B; split <;> simp
  have hedges' : HandoffEdgesRetiredWF retiredId? (Ω.updateAbsProjs A.absId projs') edges := by
    intro e he
    obtain ⟨hP | hr, C, hC, hCid, hCw⟩ := hedges e he
    · refine ⟨.inl ?_, ?_⟩
      · obtain ⟨P, hP, hPid⟩ := hP
        refine ⟨_, List.mem_map_of_mem hP, ?_⟩; split <;> exact hPid
      · refine ⟨_, List.mem_map_of_mem hC, ?_⟩; split <;> exact ⟨hCid, hCw⟩
    · refine ⟨.inr hr, _, List.mem_map_of_mem hC, ?_⟩; split <;> exact ⟨hCid, hCw⟩
  isplitl []
  · ipureintro
    refine ⟨⟨hnd', hsb_eq ▸ hsb_nd, fun σ hm => hsb_some σ (hsb_eq ▸ hm),
      fun B hB p hp hnp => ?_,
      hls, hcov, fun ℓ hc => hpool_res ℓ ((hcls_eq ℓ).mp hc),
      fun ℓ h => by rw [hfold_eq]; exact hshr_env ℓ h,
      fun ℓ B hB hc => ?_,
      fun ℓ q hq => by
        rw [hfold_eq]
        exact ⟨(hcbr_eq ℓ).mpr (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls_eq ℓ).mp hc), (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hfold_eq] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind_eq' ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind_eq' ℓ) (fun ℓ _ => hfind_eq' ℓ),
      (fun _ _ h => by cases h),
      hS_ext,
      (fun P hP => by
        obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
        have hid_eq : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).absId = P₀.absId := by
          split <;> rfl
        have hed_eq : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).edgeOutTys = P₀.edgeOutTys := by
          split <;> rfl
        have hcons_eq : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).consumers = P₀.consumers := by
          simp only [RegionAbs.consumers, hed_eq]
        have hedFor_eq : ∀ cid, (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).edgeOutTysFor cid =
            P₀.edgeOutTysFor cid := fun cid => by simp only [RegionAbs.edgeOutTysFor, hed_eq]
        obtain ⟨h1, h2, h3, h4⟩ := hcoh P₀ hP₀
        rw [hid_eq, hcons_eq]
        refine ⟨h1, fun cid => ?_, fun cid => by rw [hedFor_eq]; exact h3 cid, h4⟩
        constructor
        · intro hc
          obtain ⟨C₀, hC₀, hCid, hCw⟩ := (h2 cid).mp hc
          refine ⟨_, List.mem_map_of_mem hC₀, ?_, ?_⟩ <;> split <;> assumption
        · rintro ⟨C, hC, hCid, hCw⟩
          obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
          exact (h2 cid).mpr ⟨C₀, hC₀, by split at hCid <;> exact hCid, by split at hCw <;> exact hCw⟩)⟩, hedges'⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = A.absId
      · simp only [beq_iff_eq.mpr hBeq, ↓reduceIte] at hp; exact hp_some p hp hnp
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hp; exact hproj_some B₀ hB₀ p hp hnp
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = A.absId
      · have hBA : B₀ = A := abs_eq_of_nodup hnd hB₀ hmem hBeq
        subst hBA; simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢
        rw [hfold_eq]; exact hshr_abs ℓ B₀ hB₀ hc
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        rw [hfold_eq]; exact hshr_abs ℓ B₀ hB₀ hc
  isplitl [Henv]
  · dsimp only [LLBCSharp.State.updateAbsProjs, ρ', LLBCSharp.SemEnv.setBack]
    iexact Henv
  have hmem' : { A with projs := projs' } ∈ (Ω.updateAbsProjs A.absId projs').abs :=
    List.mem_map.mpr ⟨A, hmem, by simp⟩
  have hfilt : (Ω.updateAbsProjs A.absId projs').abs.filter (fun B => B.absId != A.absId) =
      Ω.abs.filter (fun B => B.absId != A.absId) := by
    dsimp only [LLBCSharp.State.updateAbsProjs]; rw [List.filter_map]
    have hcomp : ((fun B : RegionAbs => B.absId != A.absId) ∘ fun B : RegionAbs => if B.absId == A.absId then { B with projs := projs' } else B) =
        fun B : RegionAbs => B.absId != A.absId := by
      funext B; dsimp only [Function.comp_def]; by_cases h : B.absId = A.absId <;> simp [h]
    rw [hcomp]
    have hm : List.map (fun B => if B.absId == A.absId then { B with projs := projs' } else B)
          (Ω.abs.filter fun B => B.absId != A.absId) =
        Ω.abs.filter fun B => B.absId != A.absId := by
      refine (List.map_congr_left ?_).trans (List.map_id _)
      intro B hB
      have hne : (B.absId != A.absId) = Bool.true := (List.mem_filter.mp hB).2
      simp [bne_iff_ne.mp hne]
    exact hm
  ihave Habs_rem' : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx fracsAbsReq fracsAbsOut
      ((Ω.updateAbsProjs A.absId projs').abs.filter fun B => B.absId != A.absId)
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs_rem]
  · rw [hfilt]
    iapply (OwnAbsListNested.congr_env fun B hB => by
      rw [SemEnv.getBack_setBack]
      have hne : B.absId ≠ A.absId := bne_iff_ne.mp (List.mem_filter.mp hB).2
      simp [hne]) $$ Habs_rem
  isplitl [HA' Habs_rem']
  · iapply (OwnAbsListNested.focus_abs_n hnd' hmem').mpr
    dsimp only; iframe HA' Habs_rem'
  · rw [hsb_eq]; iframe Hpool Hsb

private theorem OwnStateNestedOpen.updateAbsProjs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff} {A : RegionAbs} {projs' : List LLBCSharp.AbsProj}
    (hmem : A ∈ Ω.abs)
    (hp_some : ∀ p ∈ projs', p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) :
    OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω ρ -∗
      (OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
          (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) -∗
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsAbsReq A.absId) (fracsAbsOut A.absId)
          { A with projs := projs' } (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
          (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId)) -∗
      OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext
        (Ω.updateAbsProjs A.absId projs') ρ := by
  iintro Hst Hstep
  icases OwnStateNestedOpen.extract_backs $$ Hst with ⟨%hbacks, Hst⟩
  cases hback : ρ.getBack A.absId with
  | none => exact absurd (hbacks A hmem) (by simp [hback])
  | some back =>
    have hback_eq : ∀ id : AbsId, (ρ.setBack A.absId back).getBack id = ρ.getBack id := by
      intro id; rw [SemEnv.getBack_setBack]
      by_cases h : id = A.absId
      · simp [h, hback]
      · simp [h]
    ihave Hst' := (OwnStateNestedOpen.updateAbsProjs_setBack (back' := back) hmem hp_some) $$ Hst [Hstep]
    · iintro HA
      ihave HA' := Hstep $$ HA
      iapply (OwnAbsEntryNested.congr_env (A := { A with projs := projs' }) (hback_eq A.absId)) $$ HA'
    · iapply (OwnStateNestedOpen.congr_env (ρ := ρ.setBack A.absId back) (ρ' := ρ)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun B _ => by split <;> simp [hback_eq B.absId])) $$ Hst'

private theorem inSlotData_nodup_rename (A : RegionAbs) (σ_old σ_new : LLBCSharp.SymId)
    (hnd : A.inSlotData.Nodup)
    (hno : ∀ p ∈ A.projs, p.isProjLoans = Bool.true → p.symId ≠ σ_new) :
    ({ A with projs := A.projs.map (fun (p : LLBCSharp.AbsProj) => match p with
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p) }).inSlotData.Nodup := by
  let renameF : LLBCSharp.AbsProj → LLBCSharp.AbsProj := fun
    | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
    | p => p
  dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData,
    LLBCSharp.RegionAbs.loansMutData] at hnd ⊢
  rw [List.nodup_append] at hnd ⊢
  refine ⟨hnd.1, ?_, fun x hx y hy hxy => ?_⟩
  · have hndp := hnd.2.1
    change ((A.projs.map renameF).filterMap LLBCSharp.AbsProj.projLoansSlotData?).Nodup
    suffices h : ∀ ps : List LLBCSharp.AbsProj,
        (ps.filterMap LLBCSharp.AbsProj.projLoansSlotData?).Nodup →
        (∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId ≠ σ_new) →
        ((ps.map renameF).filterMap LLBCSharp.AbsProj.projLoansSlotData?).Nodup from
      h A.projs hndp hno
    intro ps hnd_ps hno_ps
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      have ih' := ih (by
          dsimp only [List.filterMap_cons] at hnd_ps
          cases hsp : LLBCSharp.AbsProj.projLoansSlotData? p
          · rw [hsp] at hnd_ps; exact hnd_ps
          · rw [hsp] at hnd_ps; exact (List.nodup_cons.mp hnd_ps).2)
        (fun q hq hql => hno_ps q (.tail _ hq) hql)
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only [renameF]
        by_cases heq : σ' = σ_old
        · rw [heq]
          simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? R' τ' with
          | none => exact ih'
          | some dty =>
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih'⟩
            rw [List.mem_filterMap] at hm
            obtain ⟨q, hq, hqm⟩ := hm
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            cases q₀ with
            | projLoans σ₀ τ₀ R₀ =>
              dsimp only [renameF] at hqm
              by_cases heq₀ : σ₀ = σ_old
              · rw [heq₀] at hqm
                simp only [beq_self_eq_true, ↓reduceIte, LLBCSharp.AbsProj.projLoansSlotData?,
                  Option.map_eq_some_iff] at hqm
                obtain ⟨dty₀, hgb₀, hpair⟩ := hqm
                have hR : R₀ = R' := (LLBCSharp.SlotKey.symProj.inj (Prod.mk.inj hpair).1).2
                have hdt : dty₀ = dty := (Prod.mk.inj hpair).2
                subst hR; subst hdt
                dsimp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?] at hnd_ps
                rw [heq, hgb] at hnd_ps
                exact (List.nodup_cons.mp hnd_ps).1
                  (List.mem_filterMap.mpr ⟨.projLoans σ₀ τ₀ R₀, hq₀, by
                    simp [LLBCSharp.AbsProj.projLoansSlotData?, heq₀, hgb₀]⟩)
              · simp only [beq_false_of_ne heq₀, Bool.false_eq_true, ↓reduceIte,
                  LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqm
                obtain ⟨_, _, hpair⟩ := hqm
                exact hno_ps (.projLoans σ₀ τ₀ R₀) (.tail _ hq₀) rfl
                  (LLBCSharp.SlotKey.symProj.inj (Prod.mk.inj hpair).1).1
            | _ => dsimp only [renameF] at hqm; simp [LLBCSharp.AbsProj.projLoansSlotData?] at hqm
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? R' τ' with
          | none => exact ih'
          | some dty =>
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih'⟩
            rw [List.mem_filterMap] at hm
            obtain ⟨q, hq, hqm⟩ := hm
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            cases q₀ with
            | projLoans σ₀ τ₀ R₀ =>
              dsimp only [renameF] at hqm
              by_cases heq₀ : σ₀ = σ_old
              · rw [heq₀] at hqm
                simp only [beq_self_eq_true, ↓reduceIte, LLBCSharp.AbsProj.projLoansSlotData?,
                  Option.map_eq_some_iff] at hqm
                obtain ⟨_, _, hpair⟩ := hqm
                exact hno_ps (.projLoans σ' τ' R') (.head _) rfl
                  (LLBCSharp.SlotKey.symProj.inj (Prod.mk.inj hpair).1).1.symm
              · simp only [beq_false_of_ne heq₀, Bool.false_eq_true, ↓reduceIte,
                  LLBCSharp.AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hqm
                obtain ⟨dty₀, hgb₀, hpair⟩ := hqm
                dsimp only [List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?] at hnd_ps
                rw [hgb] at hnd_ps
                exact (List.nodup_cons.mp hnd_ps).1
                  (List.mem_filterMap.mpr ⟨.projLoans σ₀ τ₀ R₀, hq₀, by
                    simp [LLBCSharp.AbsProj.projLoansSlotData?, hgb₀, hpair]⟩)
            | _ => dsimp only [renameF] at hqm; simp [LLBCSharp.AbsProj.projLoansSlotData?] at hqm
      | _ =>
        rw [List.map_cons]; dsimp only [renameF, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
        exact ih'
  · subst hxy
    rw [List.mem_map] at hx; obtain ⟨⟨ℓ, _⟩, _, hEq⟩ := hx
    rw [List.mem_filterMap] at hy; obtain ⟨q, _, hqm⟩ := hy
    cases q with
    | projLoans _ _ _ =>
      dsimp only [LLBCSharp.AbsProj.projLoansSlotData?] at hqm
      obtain ⟨_, _, hEq2⟩ := Option.map_eq_some_iff.mp hqm
      exact absurd (hEq.trans hEq2.symm) (by intro h; cases h)
    | _ => simp [LLBCSharp.AbsProj.projLoansSlotData?] at hqm

private theorem inSlotData_nodup_remove (A : RegionAbs) (pre suf : List LLBCSharp.AbsProj)
    (σ : LLBCSharp.SymId) (τ' : LLBCSharp.Ty) (R' : List LLBCSharp.RegionVar)
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf) (hnd : A.inSlotData.Nodup) :
    ({ A with projs := pre ++ suf }).inSlotData.Nodup := by
  dsimp only [LLBCSharp.RegionAbs.inSlotData, LLBCSharp.RegionAbs.projLoansData,
    LLBCSharp.RegionAbs.loansMutData] at hnd ⊢
  rw [hprojs] at hnd
  have hsub : (A.loansMutData.map (fun (x : LLBCSharp.Loan × DataTy) => (LLBCSharp.SlotKey.loan x.1, x.2)) ++
      (pre ++ suf).filterMap LLBCSharp.AbsProj.projLoansSlotData?).Sublist
      (A.loansMutData.map (fun (x : LLBCSharp.Loan × DataTy) => (LLBCSharp.SlotKey.loan x.1, x.2)) ++
      (pre ++ [LLBCSharp.AbsProj.projLoans σ τ' R'] ++ suf).filterMap LLBCSharp.AbsProj.projLoansSlotData?) := by
    refine List.Sublist.append (List.Sublist.refl _) ?_
    simp only [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.projLoansSlotData?]
    cases giveBackDataTy? R' τ' with
    | none =>
      rw [Option.map_none]; simp only [List.filterMap_nil, List.append_nil]; exact List.Sublist.refl _
    | some dty =>
      rw [Option.map_some, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
  exact hsub.nodup hnd

private theorem pendingProjLoansData_nodup_rename (A : RegionAbs) (σ_old σ_new : LLBCSharp.SymId)
    (hnd : A.pendingProjLoansData.Nodup) :
    ({ A with projs := A.projs.map (fun (p : LLBCSharp.AbsProj) => match p with
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p) }).pendingProjLoansData.Nodup := by
  have heq : ({ A with projs := A.projs.map (fun (p : LLBCSharp.AbsProj) => match p with
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p) }).pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [LLBCSharp.RegionAbs.pendingProjLoansData]
    induction A.projs with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.map_cons]; dsimp only
        by_cases hσ : σ' = σ_old
        · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.pendingProjLoansSlotData?]; exact ih
        · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.pendingProjLoansSlotData?]; exact ih
      | pendingProjLoans ℓ₁ τ₁ R₁ =>
        simp only [List.map_cons, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?]
        cases giveBackDataTy? R₁ τ₁
        · simp only [Option.map_none]; exact ih
        · simp only [Option.map_some]; rw [ih]
      | _ =>
        rw [List.map_cons, List.filterMap_cons]
        dsimp only [LLBCSharp.AbsProj.pendingProjLoansSlotData?]; exact ih
  rw [heq]; exact hnd

private theorem pendingProjLoansData_nodup_remove (A : RegionAbs) (pre suf : List LLBCSharp.AbsProj)
    (σ : LLBCSharp.SymId) (τ' : LLBCSharp.Ty) (R' : List LLBCSharp.RegionVar)
    (hprojs : A.projs = pre ++ [.projLoans σ τ' R'] ++ suf) (hnd : A.pendingProjLoansData.Nodup) :
    ({ A with projs := pre ++ suf }).pendingProjLoansData.Nodup := by
  have heq : ({ A with projs := pre ++ suf }).pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [LLBCSharp.RegionAbs.pendingProjLoansData]; rw [hprojs]
    simp [List.filterMap_append, List.filterMap_cons, LLBCSharp.AbsProj.pendingProjLoansSlotData?]
  rw [heq]; exact hnd

private theorem lookupSlotDataVal_zip_mid (pref suf : List (LLBCSharp.SlotKey × DataTy))
    (sk : LLBCSharp.SlotKey) (dty : DataTy) (prefV sufV : List DataVal) (v : DataVal)
    (hnd : (pref ++ (sk, dty) :: suf).Nodup) (hlen : pref.length = prefV.length) :
    lookupSlotDataVal ((pref ++ (sk, dty) :: suf).zip (prefV ++ v :: sufV)) (sk, dty) = v := by
  have hzip : (pref ++ (sk, dty) :: suf).zip (prefV ++ v :: sufV) =
      pref.zip prefV ++ ((sk, dty), v) :: suf.zip sufV := List.zip_append hlen
  dsimp only [lookupSlotDataVal]
  rw [hzip, List.findSome?_append]
  have hpref : (pref.zip prefV).findSome? (fun (q, dv) => if q == (sk, dty) then some dv else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro x hx
    have hnot : (sk, dty) ∉ pref := fun hm =>
      (List.nodup_append.mp hnd).2.2 (sk, dty) hm (sk, dty) List.mem_cons_self rfl
    have hx1 : x.1 ∈ pref := List.of_mem_zip hx |>.1
    have hne : x.1 ≠ (sk, dty) := fun heq => hnot (heq ▸ hx1)
    simp [beq_false_of_ne hne]
  rw [hpref]; simp

theorem releaseAbsProjsNested_loop {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {retiredId? : Option AbsId} {edges : List (HandoffEdge GF)}
    {γt : LLBC.ThreadId} {M : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan} {S_ext : ShrCtx}
    {outTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)}
    {Ω_cur Ω_fin : State} {ps : List LLBCSharp.AbsProj}
    {links : List ProjReleaseLink}
    (hrelP : ReleaseAbsProjsI Ω_cur ps Ω_fin links) :
    ∀ {ρ_cur ρ_fin : SemEnv Eff} {prefSlots : List (LLBCSharp.SlotKey × DataTy)}
      {prefHVs remMutHVs : List DataVal},
      Ω_cur.AllUniqueAbs →
      (∀ B ∈ Ω_cur.abs, B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup) →
      (∀ B ∈ Ω_cur.abs, ∀ ℓ τ R k, LLBCSharp.AbsProj.pendingProjBorrows ℓ τ R ∈ B.projs →
        ctx.loanChildSlot? ℓ = some k → ∃ pid cid i, k = .childOut pid cid i) →
      (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      outTable = (prefSlots ++ ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).zip (prefHVs ++ remMutHVs) →
      (prefSlots ++ ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).Nodup →
      prefSlots.length = prefHVs.length →
      remMutHVs.length = (ps.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length →
      applyProjLinksNestedITree ctx.edgeChildTys Ω_fin.abs outTable links ρ_cur = some ρ_fin →
      OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω_cur ρ_cur -∗
      absProjShrOutputs γt S_sym ps -∗
      absProjMutOutputs γt S_sym ps remMutHVs -∗
      OwnStateNestedOpen retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext Ω_fin ρ_fin := by
  induction hrelP with
  | nil _ =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs _ _ _ _ _ _ _ _ happly
    simp only [applyProjLinksNestedITree, Option.some.injEq] at happly
    subst happly
    iintro Hst _ _
    iexact Hst
  | @projBorrows Ω₀ Ω_end σ τ τ' R R' ps_tail ancId A_anc pre suf dty links hanc huniq hprojs huniqSlot hul hmask hnr hdtyChild hdtyAnc hrest ih =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs hall hin_nd hloanChild hnoLoans
      hout_eq hnd_slots hlen_pre hlen_rem happly
    cases remMutHVs with
    | nil => simp [LLBCSharp.AbsProj.projBorrowsSlotData?, hdtyChild] at hlen_rem
    | cons dv_child remMutHVs_tail =>
      have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
      have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == ancId) hanc)
      cases hback_anc : ρ_cur.getBack ancId with
      | none => simp [applyProjLinksNestedITree, hback_anc] at happly
      | some backAnc =>
        dsimp only [applyProjLinksNestedITree] at happly
        rw [hback_anc] at happly
        have hout_slots_eq : (LLBCSharp.AbsProj.projBorrows σ τ R :: ps_tail).filterMap LLBCSharp.AbsProj.projBorrowsSlotData? =
            (.symProj σ R, dty) :: ps_tail.filterMap LLBCSharp.AbsProj.projBorrowsSlotData? := by
          simp [LLBCSharp.AbsProj.projBorrowsSlotData?, hdtyChild]
        have hdv_lookup : lookupSlotDataVal outTable (.symProj σ R, dty) = dv_child := by
          rw [hout_eq, hout_slots_eq]
          exact lookupSlotDataVal_zip_mid prefSlots _ (.symProj σ R) dty prefHVs remMutHVs_tail dv_child
            (hout_slots_eq ▸ hnd_slots) hlen_pre
        dsimp only at happly
        rw [hdv_lookup] at happly
        have hnd_in_anc' : ({ A_anc with projs := pre ++ suf }).inSlotData.Nodup :=
          inSlotData_nodup_remove A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc).1
        have hpnd_anc' : ({ A_anc with projs := pre ++ suf }).pendingProjLoansData.Nodup :=
          pendingProjLoansData_nodup_remove A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc).2.1
        have hnd_all_anc' : ({ A_anc with projs := pre ++ suf }.allInSlotData ctx.edgeChildTys).Nodup :=
          allInSlotData_nodup ctx.edgeChildTys hnd_in_anc' hpnd_anc' (hin_nd A_anc hmem_anc).2.2
        have hall₁ : (Ω₀.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs :=
          updateAbsProjs_allUniqueAbs Ω₀ ancId (pre ++ suf) hall
        have hin_nd₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs,
            B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup := by
          intro B hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBeq : B₀.absId = ancId
          · have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ hmem_anc (hBeq.trans hAid.symm)
            subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]
            exact ⟨hnd_in_anc', hpnd_anc', (hin_nd B₀ hB₀).2.2⟩
          · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hin_nd B₀ hB₀
        have hloanChild₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, ∀ ℓ' τ' R' k,
            LLBCSharp.AbsProj.pendingProjBorrows ℓ' τ' R' ∈ B.projs →
            ctx.loanChildSlot? ℓ' = some k → ∃ pid cid i, k = .childOut pid cid i := by
          intro B hB ℓ' τ' R' k hm hk
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBeq : B₀.absId = ancId
          · have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ hmem_anc (hBeq.trans hAid.symm)
            subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte] at hm
            refine hloanChild B₀ hB₀ ℓ' τ' R' k ?_ hk
            rw [hprojs]; simp only [List.mem_append] at hm ⊢
            rcases hm with h1 | h2; exact .inl (.inl h1); exact .inr h2
          · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hm
            exact hloanChild B₀ hB₀ ℓ' τ' R' k hm hk
        have hrel_tot : ReleaseAbsProjsI Ω₀ (.projBorrows σ τ R :: ps_tail) Ω_end
            ({ ancId := ancId, inSlotsBefore := A_anc.inSlotData,
               inSlotsAfter := ({ A_anc with projs := pre ++ suf }).inSlotData,
               ancSlot := .symProj σ R', dty := dty, childSlot := .symProj σ R } :: links) :=
          .projBorrows hanc huniq hprojs huniqSlot hul hmask hnr hdtyChild hdtyAnc hrest
        have hinv := ReleaseAbsProjsI.abs_extra_inv hall hrel_tot
        obtain ⟨B_fin, hB_fin, hBid, hBw, hBp⟩ := hinv.2 A_anc hmem_anc
        have hfind_fin : Ω_end.abs.find? (fun B => B.absId == ancId) = some B_fin := by
          have hall_fin : Ω_end.AllUniqueAbs := by
            have hinv_all : ∀ {Ω_a Ω_b : State} {ps_x : List LLBCSharp.AbsProj} {lk_x},
                ReleaseAbsProjsI Ω_a ps_x Ω_b lk_x → Ω_a.AllUniqueAbs → Ω_b.AllUniqueAbs := by
              intro Ω_a Ω_b ps_x lk_x hr hu
              induction hr with
              | nil => exact hu
              | projBorrows _ _ _ _ _ _ _ _ _ _ ih_r => exact ih_r (updateAbsProjs_allUniqueAbs _ _ _ hu)
              | projBorrowsEmpty _ _ _ _ _ _ _ _ _ _ ih_r => exact ih_r (updateAbsProjs_allUniqueAbs _ _ _ hu)
            exact hinv_all hrest hall₁
          cases hf : Ω_end.abs.find? (fun B => B.absId == ancId) with
          | none =>
            have hne : (B_fin.absId == ancId) = Bool.false :=
              Bool.eq_false_iff.mpr (List.find?_eq_none.mp hf B_fin hB_fin)
            have heq_id : B_fin.absId = ancId := hBid.symm.trans hAid
            simp [heq_id] at hne
          | some B_f =>
            have hB_f_mem := List.mem_of_find?_eq_some hf
            have hB_f_id : B_f.absId = ancId := eq_of_beq (List.find?_some (p := fun B : RegionAbs => B.absId == ancId) hf)
            have hB_eq : B_f = B_fin := abs_eq_of_nodup hall_fin hB_f_mem hB_fin (hB_f_id.trans (hBid.symm.trans hAid).symm)
            rw [hB_eq]
        have hextra_B : B_fin.pendingProjLoansData ++ B_fin.childOutSlotData ctx.edgeChildTys =
            A_anc.pendingProjLoansData ++ A_anc.childOutSlotData ctx.edgeChildTys := by
          dsimp only [LLBCSharp.RegionAbs.childOutSlotData]
          rw [← hBid, ← hBw, ← hBp]
        rw [hfind_fin] at happly
        dsimp only at happly
        rw [hextra_B] at happly
        let link : ProjReleaseLink :=
          { ancId := ancId
            inSlotsBefore := A_anc.inSlotData
            inSlotsAfter := ({ A_anc with projs := pre ++ suf }).inSlotData
            ancSlot := .symProj σ R'
            dty := dty
            childSlot := .symProj σ R }
        dsimp only [absProjShrOutputs, absProjMutOutputs]
        rw [hdtyChild]
        dsimp only
        iintro Hst ⟨Hrs_atom, Hpsh_tl⟩ ⟨Hrm_atom, Hpmut_tl⟩
        icases OwnStateNestedOpen.extract_pure $$ Hst with ⟨%hpure_st, Hst⟩
        have hproj_dom := hpure_st.2.2.2.1
        have hp_some : ∀ p ∈ pre ++ suf, p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
          intro p hp hnp
          refine hproj_dom A_anc hmem_anc p ?_ hnp
          rw [hprojs]; simp only [List.mem_append] at hp ⊢
          rcases hp with h1 | h2; exact .inl (.inl h1); exact .inr h2
        ihave Hst₁ : OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext
            (Ω₀.updateAbsProjs A_anc.absId (pre ++ suf))
            (ρ_cur.setBack A_anc.absId (wrapBackSlotNested (A_anc.pendingProjLoansData ++ A_anc.childOutSlotData ctx.edgeChildTys)
              link dv_child backAnc)) $$
            [Hst Hrs_atom Hrm_atom]
        · iapply (OwnStateNestedOpen.updateAbsProjs_setBack (back' := wrapBackSlotNested
              (A_anc.pendingProjLoansData ++ A_anc.childOutSlotData ctx.edgeChildTys) link dv_child backAnc)
              hmem_anc hp_some) $$ Hst
          iintro HA
          have hres_shr : projShrAtom (GF := GF) γt S_sym σ τ R ⊢ projShrAtom γt S_sym σ τ' R' := by
            dsimp only [projShrAtom]
            cases S_sym σ with
            | none => exact .rfl
            | some r => exact (ProjResShr_eq_of_projMaskMatch hmask).mp
          have hres_mut : projMutAtom (GF := GF) γt S_sym σ τ R dv_child ⊢ projMutAtom γt S_sym σ τ' R' dv_child := by
            dsimp only [projMutAtom]
            cases S_sym σ with
            | none => exact .rfl
            | some r => exact (ProjResMut_eq_of_projMaskMatch hmask hnr).mp
          have hback_new : (ρ_cur.setBack A_anc.absId (wrapBackSlotNested
                (A_anc.pendingProjLoansData ++ A_anc.childOutSlotData ctx.edgeChildTys) link dv_child backAnc)).getBack A_anc.absId =
              some (wrapBackSlotNested (A_anc.pendingProjLoansData ++ A_anc.childOutSlotData ctx.edgeChildTys) link dv_child backAnc) := by
            simp [SemEnv.getBack_setBack]
          have hnot_loan : ∀ ℓ₁ τ₁ R₁ k, LLBCSharp.AbsProj.pendingProjBorrows ℓ₁ τ₁ R₁ ∈ A_anc.projs →
              ctx.loanChildSlot? ℓ₁ = some k → k ≠ .symProj σ R' := by
            intro ℓ₁ τ₁ R₁ k hm hk heq
            obtain ⟨pid, cid, i, rfl⟩ := hloanChild A_anc hmem_anc ℓ₁ τ₁ R₁ k hm hk
            cases heq
          iapply (OwnAbsEntryNested.releaseProj'_n (link := link) hprojs hdtyAnc rfl rfl rfl rfl huniqSlot hnd_all_anc'
            hres_shr hres_mut hnot_loan (hAid ▸ hback_anc) hback_new) $$ Hrs_atom Hrm_atom HA
        irevert Hst₁; rw [hAid]; iintro Hst₁
        have hout_eq' : outTable = ((prefSlots ++ [(LLBCSharp.SlotKey.symProj σ R, dty)]) ++
            ps_tail.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).zip ((prefHVs ++ [dv_child]) ++ remMutHVs_tail) := by
          simpa [hout_slots_eq, List.append_assoc] using hout_eq
        have hnd_slots' : ((prefSlots ++ [(LLBCSharp.SlotKey.symProj σ R, dty)]) ++
            ps_tail.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).Nodup := by
          simpa [hout_slots_eq, List.append_assoc] using hnd_slots
        have hlen_pre' : (prefSlots ++ [(LLBCSharp.SlotKey.symProj σ R, dty)]).length = (prefHVs ++ [dv_child]).length := by
          simp [hlen_pre]
        have hlen_rem' : remMutHVs_tail.length = (ps_tail.filterMap LLBCSharp.AbsProj.projBorrowsSlotData?).length := by
          simpa [hout_slots_eq] using hlen_rem
        iapply (ih hall₁ hin_nd₁ hloanChild₁
          (fun p hp => hnoLoans p (.tail _ hp))
          hout_eq' hnd_slots' hlen_pre' hlen_rem' happly) $$ Hst₁ Hpsh_tl Hpmut_tl
  | @projBorrowsEmpty Ω₀ _ σ τ τ' R R' ps_tail ancId A_anc pre suf _ hanc _ hprojs huniqSlot _ hmask hnr hdtyChild hdtyAnc hrest ih =>
    intro ρ_cur ρ_fin prefSlots prefHVs remMutHVs hall hin_nd hloanChild hnoLoans
      hout_eq hnd_slots hlen_pre hlen_rem happly
    have hmem_anc : A_anc ∈ Ω₀.abs := List.mem_of_find?_eq_some hanc
    have hAid : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == ancId) hanc)
    have hall₁ : (Ω₀.updateAbsProjs ancId (pre ++ suf)).AllUniqueAbs :=
      updateAbsProjs_allUniqueAbs Ω₀ ancId (pre ++ suf) hall
    have hin_nd₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs,
        B.inSlotData.Nodup ∧ B.pendingProjLoansData.Nodup ∧ B.waitsOn.Nodup := by
      intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ hmem_anc (hBeq.trans hAid.symm)
        subst B₀; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte]
        exact ⟨inSlotData_nodup_remove A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc).1,
          pendingProjLoansData_nodup_remove A_anc pre suf σ τ' R' hprojs (hin_nd A_anc hmem_anc).2.1,
          (hin_nd A_anc hmem_anc).2.2⟩
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]; exact hin_nd B₀ hB₀
    have hloanChild₁ : ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, ∀ ℓ' τ' R' k,
        LLBCSharp.AbsProj.pendingProjBorrows ℓ' τ' R' ∈ B.projs →
        ctx.loanChildSlot? ℓ' = some k → ∃ pid cid i, k = .childOut pid cid i := by
      intro B hB ℓ' τ' R' k hm hk
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBeq : B₀.absId = ancId
      · have hBA : B₀ = A_anc := abs_eq_of_nodup hall hB₀ hmem_anc (hBeq.trans hAid.symm)
        subst hBA; simp only [beq_iff_eq.mpr hBeq, ↓reduceIte] at hm
        refine hloanChild B₀ hB₀ ℓ' τ' R' k ?_ hk
        rw [hprojs]; simp only [List.mem_append] at hm ⊢
        rcases hm with h1 | h2; exact .inl (.inl h1); exact .inr h2
      · simp only [beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte] at hm
        exact hloanChild B₀ hB₀ ℓ' τ' R' k hm hk
    have hout_slots_eq : (LLBCSharp.AbsProj.projBorrows σ τ R :: ps_tail).filterMap LLBCSharp.AbsProj.projBorrowsSlotData? =
        ps_tail.filterMap LLBCSharp.AbsProj.projBorrowsSlotData? := by
      simp [LLBCSharp.AbsProj.projBorrowsSlotData?, hdtyChild]
    dsimp only [absProjShrOutputs, absProjMutOutputs]
    rw [hdtyChild]
    dsimp only
    iintro Hst ⟨Hrs_atom, Hpsh_tl⟩ Hpmut_tl
    icases OwnStateNestedOpen.extract_pure $$ Hst with ⟨%hpure_st, Hst⟩
    have hproj_dom := hpure_st.2.2.2.1
    have hp_some : ∀ p ∈ pre ++ suf, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
      intro p hp hnp
      refine hproj_dom A_anc hmem_anc p ?_ hnp
      rw [hprojs]; simp only [List.mem_append] at hp ⊢
      rcases hp with h1 | h2; exact .inl (.inl h1); exact .inr h2
    ihave Hst₁ : OwnStateNestedOpen (GF := GF) retiredId? edges γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool (fun _ => none) S_ext
        (Ω₀.updateAbsProjs A_anc.absId (pre ++ suf)) ρ_cur $$ [Hst Hrs_atom]
    · iapply (OwnStateNestedOpen.updateAbsProjs hmem_anc hp_some) $$ Hst
      iintro HA
      have hres_shr : projShrAtom (GF := GF) γt S_sym σ τ R ⊢ projShrAtom γt S_sym σ τ' R' := by
        dsimp only [projShrAtom]
        cases S_sym σ with
        | none => exact .rfl
        | some r => exact (ProjResShr_eq_of_projMaskMatch hmask).mp
      iapply (OwnAbsEntryNested.releaseProjEmpty_n hprojs hdtyAnc hres_shr) $$ Hrs_atom HA
    irevert Hst₁; rw [hAid]; iintro Hst₁
    iapply (ih hall₁ hin_nd₁ hloanChild₁
      (fun p hp => hnoLoans p (.tail _ hp))
      (hout_slots_eq ▸ hout_eq) (hout_slots_eq ▸ hnd_slots) hlen_pre
      (hout_slots_eq ▸ hlen_rem) happly) $$ Hst₁ Hpsh_tl Hpmut_tl


end NestedEndAbsSound

end LeanDev.LLBCSharp.IrisWP
