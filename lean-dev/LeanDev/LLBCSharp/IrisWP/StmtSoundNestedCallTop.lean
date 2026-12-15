import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallMain

/-!
# Stage 1b Top-Level Nested Call Soundness (`StmtSoundNestedCallTop`)

Completes Section 3 of the Stage 1b nested call soundness development:
1. `OwnIntermNested.pushAbsList_nested`, `callSymbolic_translate_upd_nl`,
   and flat-to-nested argument/output adapters.
2. Post-call installation for both nested (`InstSig.mkNested`) and flat (`InstSig.mk`) calls
   into `OwnStateNestedBaseFrameAt` and `NestedReorgBaseWF`.
3. Top-level theorems `symEvalStmt_call_nested_sound`,
   `symEvalStmt_call_flat_in_nested_sound`, `box_leak_mut_wellShapedNested2Sig`, and
   `box_leak_mut_retNestedChildMatchesErase`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: `OwnIntermNested.pushAbsList_nested` & ITree Call Helpers -/

section NestedCallTopHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem rawShrTokBag_split3_ns {γt : LLBC.ThreadId}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    (hperm : shrRets.Perm
      ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeafN.shrRets)) :
    rawShrTokBag (GF := GF) γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeafN.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  iintro Hraw
  ihave Hsplit := (rawShrTokBag_perm (hperm.map _)).mp $$ Hraw
  irevert Hsplit; rw [List.map_append]; iintro Hsplit
  icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hsplit with ⟨Hshrs, HsymBs⟩
  irevert Hshrs; rw [List.map_map]; dsimp only [Function.comp_def]; iintro Hshrs
  icases rawShrTokBag_split_half_ns $$ Hshrs with ⟨Hv, Hp⟩
  iframe Hv Hp HsymBs

theorem OwnAbsListNested.congr_extra {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs}
    {extraOuts₀ extraIn₀ extraOuts₁ extraIn₁ : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts₀ extraShrIn₀ extraShrOuts₁ extraShrIn₁ : AbsId → List (AbsId × IProp GF)}
    (h : ∀ A ∈ abs, extraOuts₁ A.absId = extraOuts₀ A.absId ∧ extraIn₁ A.absId = extraIn₀ A.absId ∧
      extraShrOuts₁ A.absId = extraShrOuts₀ A.absId ∧ extraShrIn₁ A.absId = extraShrIn₀ A.absId) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOuts₀ extraIn₀ extraShrOuts₀ extraShrIn₀ ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOuts₁ extraIn₁ extraShrOuts₁ extraShrIn₁ := by
  dsimp only [OwnAbsListNested]
  refine BI.BigSepL.bigSepL_mono fun {k A} hk => ?_
  obtain ⟨ho, hi, hso, hsi⟩ := h A (List.mem_of_getElem? hk)
  rw [ho, hi, hso, hsi]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_perm_nl {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {xs ys : List SymId} (hp : xs.Perm ys) :
    symRawShrBagOf (GF := GF) γt S_sym xs ⊢ symRawShrBagOf γt S_sym ys := by
  induction hp with
  | nil => exact .rfl
  | cons _ _ ih => exact BI.sep_mono .rfl ih
  | swap _ _ _ =>
    dsimp only [symRawShrBagOf]
    iintro ⟨H1, H2, H3⟩; iframe H2 H1 H3
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_split_perm_nl {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {xs ys zs : List SymId} (hp : (ys ++ zs).Perm xs) :
    symRawShrBagOf (GF := GF) γt S_sym xs ⊢
      symRawShrBagOf γt S_sym ys ∗ symRawShrBagOf γt S_sym zs :=
  (symRawShrBagOf_perm_nl hp.symm).trans (symRawShrBagOf_append _ _).mp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_congr_symCtx_nl {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {xs : List SymId}, (∀ σ ∈ xs, S₁ σ = S₀ σ) →
      symRawShrBagOf (GF := GF) γt S₀ xs ⊢ symRawShrBagOf γt S₁ xs
  | [], _ => .rfl
  | σ :: xs, h => by
    dsimp only [symRawShrBagOf]
    rw [h σ List.mem_cons_self]
    exact BI.sep_mono .rfl (symRawShrBagOf_congr_symCtx_nl fun σ' h' => h σ' (List.mem_cons_of_mem _ h'))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem symRawShrBagOf_put_ne_nl {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {r : SymReal} :
    ∀ {xs : List SymId}, σ ∉ xs →
      symRawShrBagOf (GF := GF) γt S_sym xs ⊢ symRawShrBagOf γt (S_sym.put σ r) xs :=
  fun hnin => symRawShrBagOf_congr_symCtx_nl fun σ' h' =>
    SymCtx.put_ne (σ := σ) (σ' := σ') S_sym (fun heq => hnin (heq ▸ h')) r

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem rawShrTokBag_symBs_to_symRawShrBagOf_aux_ns {γt : LLBC.ThreadId} :
    ∀ (xs : ShrList),
      rawShrTokBag (GF := GF) γt (xs.map fun x => (x.1, x.2.1.toShrFrac, x.2.2)) ⊢
        symRawShrTokBag γt xs
  | [] => .rfl
  | (_, _, _) :: rest => BI.sep_mono .rfl (rawShrTokBag_symBs_to_symRawShrBagOf_aux_ns rest)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem rawShrTokBag_symBs_to_symRawShrBagOf_ns {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeafN}, (bs.map RetSymBLeafN.σ).Nodup →
      rawShrTokBag (GF := GF) γt
          ((bs.flatMap RetSymBLeafN.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        symRawShrBagOf γt (overrideSymCtxN S_sym bs) (bs.map RetSymBLeafN.σ)
  | [], _ => .rfl
  | b :: bs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.map_append, List.map_cons, symRawShrBagOf, overrideSymCtxN,
      SymCtx.put_self]
    iintro Hraw
    icases (rawShrTokBag_append_ns (GF := GF) (γt := γt) _ _).mp $$ Hraw with ⟨Hb, Hrest⟩
    isplitl [Hb]
    · cases hreal : b.real with
      | owned lv shrOrig =>
        have hwf := b.real_wf; simp only [hreal] at hwf
        rcases hwf with ⟨_, _, _, hshr_eq, _⟩
        dsimp only [SymReal.shrOrig]; rw [hshr_eq]
        have heq_map : (b.shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
            (b.shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)).map fun x => (x.1, x.2.1.toShrFrac, x.2.2) := by
          rw [List.map_map]; rfl
        irevert Hb; rw [heq_map]; iintro Hb
        iapply rawShrTokBag_symBs_to_symRawShrBagOf_aux_ns; iexact Hb
      | shared u_pl shrOrig =>
        have hwf := b.real_wf; simp only [hreal] at hwf
        rcases hwf with ⟨_, hshr_eq, _, _⟩
        rw [hshr_eq]; exact BI.Affine.affine
    · iapply (symRawShrBagOf_put_ne_nl (S_sym := overrideSymCtxN S_sym bs) (r := b.real) hnd.1)
      iapply (rawShrTokBag_symBs_to_symRawShrBagOf_ns hnd.2) $$ Hrest

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrFoldNested_half_apply (shrs : List RetShrLeafN) (ℓ : Loan) :
    shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)) ℓ =
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).map ShrFrac.half := by
  induction shrs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, shrFoldNested, List.foldr_cons, FracMap.add_apply] at ih ⊢
    rw [ih, optQpAdd_map_half]
    by_cases h : ℓ = e.ℓ_out <;> simp [FracMap.single_apply, h, PosFrac.half_toShrFrac]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrFoldNested_half_add_self (shrs : List RetShrLeafN) :
    FracMap.add (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) =
      shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) := by
  funext ℓ
  change optQpAdd _ _ = _
  rw [shrFoldNested_half_apply, optQpAdd_half_self]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrFoldNested_ret_add_pool (shrs : List RetShrLeafN) :
    FracMap.add
      (shrFoldNested ((shrs.filter RetShrLeafN.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl))) =
      shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) := by
  induction shrs with
  | nil => rfl
  | cons e rest ih =>
    cases hr : e.isInRet
    · simp only [List.filter_cons, hr, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        shrFoldNested, List.foldr_cons]
      rw [← FracMap.add_assoc, FracMap.add_comm _ (FracMap.single _ _), FracMap.add_assoc]
      congr 1
    · simp only [List.filter_cons, hr, ↓reduceIte, List.map_cons, shrFoldNested, List.foldr_cons]
      have hhalf : FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac)
          (FracMap.single e.ℓ_out e.q.half.toShrFrac) =
          FracMap.single e.ℓ_out e.q.toShrFrac := by
        funext ℓ; change optQpAdd _ _ = _
        by_cases h : ℓ = e.ℓ_out
        · subst h
          have h1 : FracMap.single e.ℓ_out e.q.half.toShrFrac e.ℓ_out =
              (some e.q.toShrFrac).map ShrFrac.half := by
            simp [FracMap.single, PosFrac.half_toShrFrac]
          have h2 : FracMap.single e.ℓ_out e.q.toShrFrac e.ℓ_out = some e.q.toShrFrac := by
            simp [FracMap.single]
          rw [h1, h2, optQpAdd_half_self]
        · simp [FracMap.single, h, optQpAdd]
      calc FracMap.add
            (FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac)
              (shrFoldNested ((rest.filter RetShrLeafN.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))))
            (FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac)
              (shrFoldNested (rest.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl))))
        _ = FracMap.add
              (FracMap.add (FracMap.single e.ℓ_out e.q.half.toShrFrac)
                (FracMap.single e.ℓ_out e.q.half.toShrFrac))
              (FracMap.add
                (shrFoldNested ((rest.filter RetShrLeafN.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
                (shrFoldNested (rest.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl)))) := by
            ac_rfl
        _ = FracMap.add (FracMap.single e.ℓ_out e.q.toShrFrac)
              (shrFoldNested (rest.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) := by
            rw [hhalf, ih]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrFoldNested_isPos_of_mem {xs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {x : RegionVar × Loan × PosFrac × LLBC.Val} (hx : x ∈ xs) :
    optFracIsPos (shrFoldNested xs x.2.1) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    dsimp only [shrFoldNested, List.foldr_cons]
    rw [FracMap.add_apply]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hs : FracMap.single x.2.1 x.2.2.1.toShrFrac x.2.1 = some x.2.2.1.toShrFrac := by
        simp [FracMap.single]
      rw [hs]; exact optFracIsPos_add_left (optFracIsPos_some_toShrFrac _)
    · exact optFracIsPos_add_right (ih hx')

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem foldAbsFrac_congr_nl {f₀ f₁ : AbsId → FracMap} :
    ∀ {abs : List RegionAbs}, (∀ A ∈ abs, f₁ A.absId = f₀ A.absId) →
      foldAbsFrac abs f₁ = foldAbsFrac abs f₀
  | [], _ => rfl
  | A :: abs, h => by
    change FracMap.add (f₁ A.absId) (foldAbsFrac abs f₁) = FracMap.add (f₀ A.absId) (foldAbsFrac abs f₀)
    rw [h A List.mem_cons_self, foldAbsFrac_congr_nl fun B hB => h B (List.mem_cons_of_mem _ hB)]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem foldAbsFrac_append_nl (abs₁ abs₂ : List RegionAbs) (f : AbsId → FracMap) :
    foldAbsFrac (abs₁ ++ abs₂) f = FracMap.add (foldAbsFrac abs₁ f) (foldAbsFrac abs₂ f) := by
  induction abs₁ with
  | nil => simp [foldAbsFrac, FracMap.empty_add]
  | cons A abs₁ ih =>
    change FracMap.add (f A.absId) (foldAbsFrac (abs₁ ++ abs₂) f) =
      FracMap.add (FracMap.add (f A.absId) (foldAbsFrac abs₁ f)) (foldAbsFrac abs₂ f)
    rw [ih, FracMap.add_assoc]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem optQpAdd_eq_none_iff_nl {a b : Option ShrFrac} :
    optQpAdd a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [optQpAdd]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrTokBag_merge_nl {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hnd₁ : ls₁.Nodup) (hnd₂ : ls₂.Nodup)
    (hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls₁)
    (hcov₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f₁ ls₁ ∗ shrTokBag γt L S f₂ ls₂ ⊢
      shrTokBag γt L S (FracMap.add f₁ f₂) (dedupLoansN (ls₁ ++ ls₂)) := by
  have hnd : (dedupLoansN (ls₁ ++ ls₂)).Nodup := nodup_dedupLoansN _
  have hm₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ dedupLoansN (ls₁ ++ ls₂) := fun ℓ hs =>
    mem_dedupLoansN.mpr (List.mem_append_left _ (hcov₁ ℓ hs))
  have hm₂ : ∀ ℓ, (f₂ ℓ).isSome = Bool.true → ℓ ∈ dedupLoansN (ls₁ ++ ls₂) := fun ℓ hs =>
    mem_dedupLoansN.mpr (List.mem_append_right _ (hcov₂ ℓ hs))
  iintro ⟨H₁, H₂⟩
  iapply (shrTokBag_add γt L S f₁ f₂ (dedupLoansN (ls₁ ++ ls₂))).mpr
  isplitl [H₁]
  · iapply (shrTokBag_relist hnd₁ hnd hcov₁ hm₁).1 $$ H₁
  · iapply (shrTokBag_relist hnd₂ hnd hcov₂ hm₂).1 $$ H₂

theorem OwnIntermNested.fresh_none_nl {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List Loan}
    {symBs_held : List SymId} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hq : qTargets ℓ = none) :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ∗
      ⌜f_held ℓ = none ∧ f_pool ℓ = none ∧
        foldEnvFrac Ω.env fracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsOut ℓ = none ∧
        foldEnvFrac Ω.env loanFracsEnv ℓ = none⌝ := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨%hp, %hedge⟩, Henv, Habs, Hpool, Hsb⟩
  rcases hp with ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hres, hshr_e, hshr_a,
    hqt, hS, hval, hagree, hLext, hSext⟩
  have htot : FracMap.add f_held (FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) ℓ = none := by
    cases hh : FracMap.add f_held (FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) ℓ with
    | none => rfl
    | some _ =>
      have his : (FracMap.add f_held (FracMap.add f_pool
          (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) ℓ).isSome = Bool.true := by
        rw [hh]; rfl
      rcases Option.isSome_iff_exists.mp (hS ℓ his) with ⟨⟨u_pl, hv_s⟩, hSℓ⟩
      obtain ⟨_, hfind, _⟩ := hagree ℓ u_pl hv_s hq hSℓ
      exact False.elim (hfresh (containsLoan_of_findSharedLoanVal? hfind (Or.inl rfl)))
  simp only [FracMap.add_apply, optQpAdd_eq_none_iff_nl] at htot
  icases (bigSepM_OwnIdEntry_loanFrac_none (fun id v hget => by
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact False.elim (hfresh (Or.inl ⟨id, v, hget, Val.containsLoan_of_containsLoanShr hc⟩))))
    $$ Henv with ⟨Henv, %hfl⟩
  isplitl [Henv Habs Hpool Hsb]
  · iexists edges; isplitl []
    · ipureintro
      exact ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov, hres, hshr_e, hshr_a,
        hqt, hS, hval, hagree, hLext, hSext⟩, hedge⟩
    · iframe Henv Habs Hpool Hsb
  · ipureintro; exact ⟨htot.1, htot.2.1, htot.2.2.1, htot.2.2.2, hfl⟩

theorem OwnIntermNested.fresh_none_all_nl {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List Loan}
    {symBs_held : List SymId} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    ∀ ls : List Loan, (∀ ℓ ∈ ls, Ω.FreshLoan ℓ) → (∀ ℓ ∈ ls, qTargets ℓ = none) →
      OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
        OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ∗
        ⌜∀ ℓ ∈ ls, f_held ℓ = none ∧ f_pool ℓ = none ∧
          foldEnvFrac Ω.env fracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsOut ℓ = none ∧
          foldEnvFrac Ω.env loanFracsEnv ℓ = none⌝
  | [], _, _ => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; intro _ h; cases h
  | ℓ :: rest, hfr, hq => by
    iintro H
    icases OwnIntermNested.fresh_none_nl (hfr ℓ (.head _)) (hq ℓ (.head _)) $$ H with ⟨H, %hℓ⟩
    icases OwnIntermNested.fresh_none_all_nl rest (fun ℓ' hm => hfr ℓ' (.tail _ hm))
      (fun ℓ' hm => hq ℓ' (.tail _ hm)) $$ H with ⟨H, %hrest⟩
    isplitl [H]; · iexact H
    · ipureintro; intro ℓ' hm
      exact (List.mem_cons.mp hm).elim (fun heq => heq ▸ hℓ) (fun hm' => hrest ℓ' hm')

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared :
    ∀ {τ : Ty} {u : LLBC.Val} {hv : DataVal},
      τ.canUnfoldShared = Bool.true → OwnPlainValTy τ u hv → ShrPlainValTy τ u hv
  | .bool, _, _, _, hp => by obtain ⟨b, rfl, rfl⟩ := hp.inv_bool; exact .bool b
  | .int, _, _, _, hp => by obtain ⟨n, rfl, rfl⟩ := hp.inv_int; exact .int n
  | .unit, _, _, _, hp => by obtain ⟨rfl, rfl⟩ := hp.inv_unit; exact .unit
  | .pair _ _, _, _, hunf, hp => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := hp.inv_pair
    exact .pair (ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared hunf.1 h₀)
      (ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared hunf.2 h₁)
  | .ref _ _, _, _, _, hp => by cases hp
  | .rawPtr _, _, _, hunf, _ | .refMut _ _, _, _, hunf, _ | .sum _ _, _, _, hunf, _
  | .unsafeCell _, _, _, hunf, _ | .adt _, _, _, hunf, _ => by simp [Ty.canUnfoldShared] at hunf

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatch_llbcHasNoLoanShr {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv → u_pl.hasNoLoanShr = Bool.true
  | _, _, _, _, .sym _ hunf _ hp _ => (ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared hunf hp).hasNoLoanShr
  | _, _, _, _, .pair h₀ h₁ => by
    simp [LLBC.Val.hasNoLoanShr, retUnfoldedValMatch_llbcHasNoLoanShr h₀,
      retUnfoldedValMatch_llbcHasNoLoanShr h₁]
  | _, _, _, _, .borrowShr _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatch_valMatchesLLBCShr {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {syms : List RetSymLeafN} {shrs : List RetShrLeafN}
    (hsyms : ∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv)
    (hshrs_L : ∀ e ∈ shrs, L e.ℓ_out = e.ℓ_pl)
    (hshrs_S : ∀ e ∈ shrs, S e.ℓ_out = some (e.u_pl, e.hv)) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv → ValMatchesLLBCShr L S ρ v u_pl hv S_sym
  | _, _, _, _, @RetUnfoldedValMatch.sym _ _ τ_s σ_s u_s hv_s _ hunf hm hp hsz => by
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    have hget : ρ.lookup? (.sym σ_s) = some hv_s := by rw [← heq.1, ← heq.2.2]; exact hsyms s hs
    exact ⟨hget, ownPlainValTy_to_shrPlainValTy_of_canUnfoldShared hunf hp, hsz⟩
  | _, _, _, _, .pair h₀ h₁ =>
    ⟨_, _, _, _, rfl, rfl,
      retUnfoldedValMatch_valMatchesLLBCShr hsyms hshrs_L hshrs_S h₀,
      retUnfoldedValMatch_valMatchesLLBCShr hsyms hshrs_L hshrs_S h₁⟩
  | _, _, _, _, .borrowShr hm => by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2, h3, _⟩ := heq
    exact ⟨e.u_pl, by rw [← h1, ← h2, hshrs_L e he], by rw [← h1, ← h3, hshrs_S e he]⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatch_evalValData {Ω : State} {ρ : DataEnv}
    {syms : List RetSymLeafN} {shrs : List RetShrLeafN}
    (hsyms : ∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv)
    (hfsl_mem : ∀ e ∈ shrs, Ω.findSharedLoanVal? e.ℓ_out = some e.v_in)
    (hshr_match : ∀ e ∈ shrs,
      if e.isUnfolded then RetUnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ e.τ ∧ ρ.lookup? (.sym e.σ) = some e.hv) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv → EvalValData Ω ρ v (some hv)
  | _, _, _, _, @RetUnfoldedValMatch.sym _ _ τ_s σ_s u_s hv_s _ _ hm _ _ => by
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    have hget : ρ.lookup? (.sym σ_s) = some hv_s := by rw [← heq.1, ← heq.2.2]; exact hsyms s hs
    simpa [hget] using EvalValData.sym (Ω := Ω) (ρ := ρ) σ_s τ_s
  | .pair τ₀ τ₁, _, _, _, .pair h₀ h₁ =>
    .pair (retUnfoldedValMatch_evalValData hsyms hfsl_mem hshr_match h₀)
      (retUnfoldedValMatch_evalValData hsyms hfsl_mem hshr_match h₁)
  | .ref ρ₀ τ_in, _, _, _, .borrowShr hm => by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, _, h3, h4⟩ := heq
    subst h1 h3 h4
    have hsm := hshr_match e he
    cases hu : e.isUnfolded
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
      obtain ⟨hvin, hget⟩ := hsm
      refine .borrowShr _ (hfsl_mem e he) ?_
      rw [hvin]
      cases htb : e.τ.hasBorrows
      · simp only [Val.mkSym, htb, Bool.false_eq_true, ↓reduceIte]
        simpa [hget] using EvalValData.sym (Ω := Ω) (ρ := ρ) e.σ e.τ
      · simp only [Val.mkSym, htb, ↓reduceIte]
        simpa [hget] using EvalValData.symB (Ω := Ω) (ρ := ρ) e.σ e.τ
    · simp only [hu, ↓reduceIte] at hsm
      exact .borrowShr _ (hfsl_mem e he)
        (retUnfoldedValMatch_evalValData hsyms hfsl_mem hshr_match hsm)
  termination_by τ _ _ _ _ => sizeOf τ

theorem OwnIntermNested.pushAbsList_nested {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx ctx' : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool' qTargets : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_n : State} {ρ_n ρ_abs : SemEnv Eff}
    {As : List RegionAbs} {v_out : Val}
    {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {newEdges : List (HandoffEdge GF)}
    (hsym_eq : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hid_eq : ∀ id v, Ω_n id = some v → v.isBot = Bool.false →
      ρ_abs.getVar (identKey id) = ρ_n.getVar (identKey id))
    (hback_eq : ∀ A ∈ Ω_n.abs, ρ_abs.getBack A.absId = ρ_n.getBack A.absId)
    (hL_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ)
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafN.σ → S_sym' σ = S_sym σ)
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hctx_old : ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId))
    (hdag_As : ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers)
    (hΩ_waits : Ω_n.WaitsOnWF)
    (hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As, C.waitsOn.contains A.absId = Bool.false)
    (hnewEdges_wf : HandoffEdgesWF (Ω_n.pushAbsList As) newEdges)
    (hnewEdges_fresh : ∀ e ∈ newEdges,
      e.prodId ∉ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∉ Ω_n.abs.map RegionAbs.absId)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hsymBs_nd : (symBs.map RetSymBLeafN.σ).Nodup)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafN.σ))
    (hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)))
    (hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId)
    (hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId)
    (hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ))
    (hfold_As : foldAbsFrac As fracsOut' = shrFoldNested inShrs)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hin_shr : ∀ x ∈ inShrs, Ω_n.containsLoanShr x.2.1)
    (hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafN.ℓ_out)
    (hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false)
    (hfsl_mem : ∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some e.v_in)
    (hfsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out →
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ)
    (hsyms_get : ∀ s ∈ syms, ρ_abs.getVar (.sym s.σ) = some s.hv)
    (he_sym : ∀ e ∈ shrs,
      if e.isUnfolded then
        RetUnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
      else
        e.v_in = Val.mkSym e.σ e.τ ∧ ρ_abs.getVar (.sym e.σ) = some e.hv ∧
          (if e.τ.hasBorrows = Bool.true then
            SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
              ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
          else ShrPlainValTy e.τ e.u_pl e.hv) ∧ e.u_pl.sizeof = e.τ.sizeof)
    (hshrs_nd : (shrs.map RetShrLeafN.ℓ_out).Nodup)
    (hS_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out → S' ℓ = S ℓ)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ)
    (hL_ext_not_shrs : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafN.ℓ_out) :
    let f_ret := shrFoldNested ((shrs.filter RetShrLeafN.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))
    let f_half := shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl))
    let ls_pool' := dedupLoansN (ls_pool ++ shrs.map RetShrLeafN.ℓ_out)
    OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
        (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) -∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, (if e.isInRet then e.q.half else e.q).toShrFrac, e.u_pl)) -∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeafN.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      symRawShrBagOf γt S_sym' (valAllSymBs v_out) ∗
      OwnIntermNested γt E L' S' S_sym' uMap bMap ctx' fracsEnv' loanFracsEnv fracsReq' fracsOut'
        (FracMap.add f_half f_pool') f_ret qTargets ls_pool' (valAllSymBs v_out) L_ext S_ext
        (Ω_n.pushAbsList As) ρ_abs := by
  intro f_ret f_half ls_pool'
  have hLS_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ ∧ S' ℓ = S ℓ := fun ℓ hc =>
    ⟨hL_old ℓ hc, hS_old ℓ hc⟩
  have hS_sym_old : ∀ σ, ¬ Ω_n.FreshSym σ → S_sym' σ = S_sym σ := fun σ hnf =>
    hS_sym_not σ fun hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact hnf (hsymBs_fresh b hb)
  iintro Hint Habs_As Hraw_half Hraw_sb
  ihave Hint := OwnIntermNested.congr_env hsym_eq hid_eq hback_eq $$ Hint
  have hqt_fresh : OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_abs ⊢
      ⌜∀ ℓ ∈ shrs.map RetShrLeafN.ℓ_out, qTargets ℓ = none⌝ ∗
      OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_abs := by
    unfold OwnIntermNested
    iintro ⟨%edges, ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %hqt, %h11, %h12, %h13, %h14, %h15, %hdag⟩, %hedge⟩, Hrest⟩
    isplitl []
    · ipureintro; intro ℓ hmem
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      cases hq : qTargets e.ℓ_out with
      | none => rfl
      | some q =>
        rcases hqt e.ℓ_out q hq with ⟨hbor | hin, hnshr, _⟩
        · exact False.elim (he_fl e he (containsLoan_of_containsBorrowShrRes_state hbor))
        · obtain ⟨x, hx, heq_x⟩ := (shrFoldNested_isSome_iff inShrs e.ℓ_out).mp hin
          exact False.elim (hnshr (heq_x ▸ hin_shr x hx))
    · iexists edges; isplitl []
      · ipureintro; exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hqt, h11, h12, h13, h14, h15, hdag⟩, hedge⟩
      · iexact Hrest
  icases hqt_fresh $$ Hint with ⟨%hq_fr, Hint⟩
  icases OwnIntermNested.fresh_none_all_nl (shrs.map RetShrLeafN.ℓ_out)
    (fun ℓ hm => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact he_fl e he) hq_fr $$ Hint
    with ⟨Hint, %hnone_fr⟩
  unfold OwnIntermNested
  icases Hint with ⟨%edges, ⟨⟨%hnd_n, %hsb_nd_n, %hsb_some_n, %hprojs_some_n, %hls_nd, %hcov_p,
      %hpool_ls, %henv_ls, %habs_ls, %hqt, %hS_dom, %hfsl_n, %hagree_n, %hL_ext, %hS_ext,
      %hdag_n⟩, %hedge_n⟩,
    Henv, Habs_n, Hpool, Hsb_n⟩
  let f_full := shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))
  let f_total_n := FracMap.add (shrFoldNested inShrs)
    (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_n.env fracsEnv') (foldAbsFrac Ω_n.abs fracsAbsOut)))
  have hft_eq : FracMap.add f_ret
      (FracMap.add (FracMap.add f_half f_pool')
        (FracMap.add (foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv')
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) =
      FracMap.add f_full f_total_n := by
    dsimp only [State.pushAbsList]
    rw [foldAbsFrac_append_nl, foldAbsFrac_congr_nl hout_old, hfold_As]
    calc FracMap.add f_ret (FracMap.add (FracMap.add f_half f_pool')
          (FracMap.add (foldEnvFrac Ω_n.env fracsEnv') (FracMap.add (foldAbsFrac Ω_n.abs fracsAbsOut) (shrFoldNested inShrs))))
      _ = FracMap.add (FracMap.add f_ret f_half) f_total_n := by dsimp only [f_total_n]; ac_rfl
      _ = FracMap.add f_full f_total_n := by rw [shrFoldNested_ret_add_pool]
  have hf_full_none : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out → f_full ℓ = none := fun ℓ hnot => by
    cases hf : f_full ℓ with
    | none => rfl
    | some _ =>
      obtain ⟨_, hx, rfl⟩ := (shrFoldNested_isSome_iff (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).mp
        (by dsimp only [f_full] at hf; simp [hf])
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact absurd (List.mem_map_of_mem he) hnot
  have hsb_state_eq : stateValSymBs (Ω_n.pushAbsList As) =
      stateValSymBs Ω_n ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
    dsimp only [stateValSymBs, State.pushAbsList]; simp [List.flatMap_append, List.append_assoc]
  have hAs_sb_nd : (As.flatMap (fun A => A.vals.flatMap valAllSymBs)).Nodup :=
    ((List.nodup_append.mp ((hval_split_perm.symm.trans hval_exp_perm).nodup_iff.mpr hsymBs_nd)).2).1
  have hAs_sb_sub : ∀ σ ∈ As.flatMap (fun A => A.vals.flatMap valAllSymBs), σ ∈ symBs.map RetSymBLeafN.σ :=
    fun σ hm => hval_exp_perm.mem_iff.mp (hval_split_perm.mem_iff.mpr (List.mem_append_right _ hm))
  ihave Hsb_exp : symRawShrBagOf γt S_sym' (valAllSymBs (v_out.expandShrLoans As)) $$ [Hraw_sb]
  · iapply (symRawShrBagOf_perm_nl hval_exp_perm.symm)
    iapply (symRawShrBagOf_congr_symCtx_nl (S₀ := overrideSymCtxN S_sym symBs) (S₁ := S_sym')
      fun σ hm => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
        exact (hS_sym_sb b hb).trans (overrideSymCtxN_mem (S_sym := S_sym) hsymBs_nd hb).symm)
    iapply (rawShrTokBag_symBs_to_symRawShrBagOf_ns (S_sym := S_sym) hsymBs_nd) $$ Hraw_sb
  icases (symRawShrBagOf_split_perm_nl hval_split_perm.symm) $$ Hsb_exp with ⟨Hsb_vout, Hsb_As⟩
  isplitl [Hsb_vout]; · iexact Hsb_vout
  iexists (edges ++ newEdges)
  dsimp only [State.pushAbsList]
  isplitl []
  · ipureintro
    refine ⟨⟨?_, ?_, ?_, ?_, nodup_dedupLoansN _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd_n, hAs_nd, fun _ ha _ hb heq => ?_⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hb
      exact hAs_fresh A hA (heq ▸ ha)
    · have hperm_held : (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Perm
          (stateValSymBs Ω_n ++ symBs.map RetSymBLeafN.σ) := by
        rw [hsb_state_eq, List.append_assoc]
        exact .append .rfl (List.perm_append_comm.trans (hval_split_perm.symm.trans hval_exp_perm))
      change (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Nodup
      rw [hperm_held.nodup_iff, List.nodup_append]
      refine ⟨(List.nodup_append.mp hsb_nd_n).1, hsymBs_nd, fun σ h1 σ₂ h2 heq => ?_⟩
      subst heq
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      exact hsymBs_fresh b hb (mem_stateValSymBs_imp_containsSym h1)
    · have hperm_held : (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Perm
          (stateValSymBs Ω_n ++ symBs.map RetSymBLeafN.σ) := by
        rw [hsb_state_eq, List.append_assoc]
        exact .append .rfl (List.perm_append_comm.trans (hval_split_perm.symm.trans hval_exp_perm))
      change ∀ σ ∈ stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out, (S_sym' σ).isSome = Bool.true
      intro σ hmem
      rcases List.mem_append.mp (hperm_held.mem_iff.mp hmem) with h1 | h2
      · rw [hS_sym_old σ fun hf => hf (mem_stateValSymBs_imp_containsSym h1)]
        exact hsb_some_n σ (List.mem_append_left _ h1)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
        rw [hS_sym_sb b hb]; rfl
    · intro A hA p hp hnp
      rcases List.mem_append.mp hA with hA_n | hA_As
      · rw [hS_sym_old p.symId fun hf => hf (.inr ⟨A, hA_n, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl⟩⟩)]
        exact hprojs_some_n A hA_n p hp hnp
      · exact hAs_projs_some A hA_As p hp hnp
    · intro ℓ hs
      rw [FracMap.add_apply] at hs
      cases hh : f_half ℓ with
      | some _ =>
        obtain ⟨_, hx, rfl⟩ := (shrFoldNested_isSome_iff
            (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl)) ℓ).mp
          (by dsimp only [f_half] at hh; simp [hh])
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact mem_dedupLoansN.mpr (List.mem_append_right _ (List.mem_map_of_mem he))
      | none =>
        rw [hh, optQpAdd_none_left] at hs
        exact mem_dedupLoansN.mpr (List.mem_append_left _ (hcov_p ℓ hs))
    · intro ℓ hcls
      rw [FracMap.add_apply]
      rcases hcls with hE | ⟨A, hA, hc⟩
      · exact optFracIsPos_add_right (hpool_ls ℓ (.inl hE))
      · rcases List.mem_append.mp hA with hA_n | hA_As
        · exact optFracIsPos_add_right (hpool_ls ℓ (.inr ⟨A, hA_n, hc⟩))
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hAs_ls_iff ℓ).mp ⟨A, hA_As, hc⟩)
          exact optFracIsPos_add_left
            (shrFoldNested_isPos_of_mem (x := (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl))
              (List.mem_map_of_mem he))
    · intro ℓ ⟨id, v, hg, hc⟩
      rw [show f_ret.add ((f_half.add f_pool').add ((foldEnvFrac Ω_n.env fracsEnv').add
          (foldAbsFrac (Ω_n.abs ++ As) fracsOut'))) =
        f_ret.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) from rfl, hft_eq]
      have hcl : Ω_n.containsLoan ℓ := State.containsLoan_of_containsLoanShr (.inl ⟨id, v, hg, hc⟩)
      have hnot : ℓ ∉ shrs.map RetShrLeafN.ℓ_out := fun hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact he_fl e he hcl
      rw [FracMap.add_apply, hf_full_none ℓ hnot, optQpAdd_none_left]
      exact henv_ls ℓ ⟨id, v, hg, hc⟩
    · intro ℓ A hA hc
      rw [show f_ret.add ((f_half.add f_pool').add ((foldEnvFrac Ω_n.env fracsEnv').add
          (foldAbsFrac (Ω_n.abs ++ As) fracsOut'))) =
        f_ret.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) from rfl, hft_eq]
      rcases List.mem_append.mp hA with hA_n | hA_As
      · rw [hreq_old A hA_n, FracMap.add_apply]
        exact optQpLe_trans (habs_ls ℓ A hA_n hc) (optQpLe_add_right _ _)
      · rw [FracMap.add_apply]
        exact optQpLe_trans (hreq_new A hA_As ℓ) (optQpLe_add_left _ _)
    · intro ℓ q hq
      obtain ⟨hbor_or, hnshr, hft_q⟩ := hqt ℓ q hq
      have hbor_n : Ω_n.containsBorrowShrRes ℓ :=
        hbor_or.elim id fun hin => by
          obtain ⟨x, hx, heq_x⟩ := (shrFoldNested_isSome_iff inShrs ℓ).mp hin
          exact absurd (heq_x ▸ hin_shr x hx) hnshr
      have hcl : Ω_n.containsLoan ℓ := containsLoan_of_containsBorrowShrRes_state hbor_n
      have hnot : ℓ ∉ shrs.map RetShrLeafN.ℓ_out := fun hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact he_fl e he hcl
      refine ⟨.inl (hbor_n.imp id fun ⟨B, hB, hc⟩ => ⟨B, List.mem_append_left _ hB, hc⟩), ?_, ?_⟩
      · rintro (hE | ⟨A, hA, hc⟩)
        · exact hnshr (.inl hE)
        · rcases List.mem_append.mp hA with hA_n | hA_As
          · exact hnshr (.inr ⟨A, hA_n, hc⟩)
          · exact hnot ((hAs_ls_iff ℓ).mp ⟨A, hA_As, hc⟩)
      · change (f_ret.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut')))) ℓ = some q
        rw [hft_eq, FracMap.add_apply, hf_full_none ℓ hnot, optQpAdd_none_left]; exact hft_q
    · intro ℓ hs
      change ((f_ret.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut')))) ℓ).isSome = Bool.true at hs
      rw [hft_eq, FracMap.add_apply] at hs
      by_cases hm : ℓ ∈ shrs.map RetShrLeafN.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        simp [hS_shrs e he]
      · rw [hf_full_none ℓ hm, optQpAdd_none_left] at hs
        have hnot_cl : (S' ℓ).isSome = Bool.true := by
          rcases Option.isSome_iff_exists.mp (hS_dom ℓ hs) with ⟨⟨u_pl, hv_s⟩, hSℓ⟩
          cases hq : qTargets ℓ with
          | none =>
            obtain ⟨_, hfind, _⟩ := hagree_n ℓ u_pl hv_s hq hSℓ
            rw [hS_old ℓ (containsLoan_of_findSharedLoanVal? hfind (Or.inl rfl)), hSℓ]; rfl
          | some q =>
            have hbor := (hqt ℓ q hq).1.elim id fun hin => by
              obtain ⟨x, hx, heq_x⟩ := (shrFoldNested_isSome_iff inShrs ℓ).mp hin
              exact False.elim ((hqt ℓ q hq).2.1 (heq_x ▸ hin_shr x hx))
            rw [hS_old ℓ (containsLoan_of_containsBorrowShrRes_state hbor), hSℓ]; rfl
        exact hnot_cl
    · intro ℓ v_shr hf
      by_cases hm : ℓ ∈ shrs.map RetShrLeafN.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        change (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some v_shr at hf
        rw [hfsl_mem e he] at hf; cases hf
        have hsm := he_sym e he
        cases hu : e.isUnfolded
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
          obtain ⟨hvin, hρ_s, hp_s, hsz_s⟩ := hsm
          rw [hvin]
          cases htb : e.τ.hasBorrows
          · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hp_s
            refine ⟨e.u_pl, e.hv, hS_shrs e he, hp_s.hasNoLoanShr, ?_⟩
            simp only [Val.mkSym, htb, Bool.false_eq_true, ↓reduceIte, ValMatchesLLBCShr]
            exact ⟨hρ_s, hp_s, hsz_s⟩
          · simp only [htb, ↓reduceIte] at hp_s
            obtain ⟨hs_s, htop_s, b, hb, hb_σ, hb_τ, hb_hv, hb_real⟩ := hp_s
            refine ⟨e.u_pl, e.hv, hS_shrs e he, hs_s.hasNoLoanShr, ?_⟩
            simp only [Val.mkSym, htb, ↓reduceIte, ValMatchesLLBCShr]
            refine ⟨[], hρ_s, ?_, hs_s, ?_, hsz_s⟩
            · rw [← hb_σ, hS_sym_sb b hb, hb_real]
            · rw [symShrLeaves_eq_nil_of_hasTopRef_false_of_flatMut htop_s (hb_τ ▸ b.flatMut)]
              exact SymShrTokMatch.nil_iff.mpr rfl
        · simp only [hu, ↓reduceIte] at hsm
          exact ⟨e.u_pl, e.hv, hS_shrs e he, retUnfoldedValMatch_llbcHasNoLoanShr hsm,
            retUnfoldedValMatch_valMatchesLLBCShr hsyms_get hL_shrs hS_shrs hsm⟩
      · change (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = some v_shr at hf
        rw [hfsl_not ℓ hm] at hf
        obtain ⟨u_pl, hv_s, hSℓ, hns, hvm⟩ := hfsl_n ℓ v_shr hf
        refine ⟨u_pl, hv_s, (hS_old ℓ (containsLoan_of_findSharedLoanVal? hf (Or.inl rfl))).trans hSℓ,
          hns, ValMatchesLLBCShr.congr_symCtx (fun σ hc =>
            (hS_sym_old σ (not_freshSym_of_findSharedLoanVal? hf (valContainsSym_of_valContainsSymB hc))).symm)
            (ValMatchesLLBCShr.congr_LS ?_ ?_ hvm)⟩
        · intro ℓ' hc; exact (hLS_old ℓ' (containsLoan_of_findSharedLoanVal? hf (.inr hc))).1.symm
        · intro ℓ' hc; exact (hLS_old ℓ' (containsLoan_of_findSharedLoanVal? hf (.inr hc))).2.symm
    · intro ℓ u_pl hv_s hq0 hSℓ
      by_cases hm : ℓ ∈ shrs.map RetShrLeafN.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rw [hS_shrs e he] at hSℓ; cases hSℓ
        refine ⟨e.v_in, hfsl_mem e he, ?_⟩
        have hsm := he_sym e he
        cases hu : e.isUnfolded
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
          rw [hsm.1, ← hsm.2.1]
          cases htb : e.τ.hasBorrows
          · simp only [Val.mkSym, htb, Bool.false_eq_true, ↓reduceIte]; exact .sym e.σ e.τ
          · simp only [Val.mkSym, htb, ↓reduceIte]; exact .symB e.σ e.τ
        · simp only [hu, ↓reduceIte] at hsm
          refine retUnfoldedValMatch_evalValData hsyms_get hfsl_mem (fun e' he' => ?_) hsm
          have hsm' := he_sym e' he'
          cases hu' : e'.isUnfolded
          · simp only [hu', Bool.false_eq_true, ↓reduceIte] at hsm' ⊢
            exact ⟨hsm'.1, hsm'.2.1⟩
          · simp only [hu', ↓reduceIte] at hsm' ⊢; exact hsm'
      · rw [hS_not ℓ hm] at hSℓ
        obtain ⟨v_s, hfind, hvm⟩ := hagree_n ℓ u_pl hv_s hq0 hSℓ
        refine ⟨v_s, (hfsl_not ℓ hm).trans hfind,
          evalVal_congr_findSharedLoanVal? hvm (fun ℓ' hc => containsBorrowShrRes_of_findSharedLoanVal? hfind hc)
            fun ℓ' hbor => hfsl_not ℓ' fun hm' => by
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm'
              exact he_fl e he (containsLoan_of_containsBorrowShrRes_state hbor)⟩
    · intro ℓ ℓ_pl hLe
      obtain ⟨hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, ?_, (hL_ext_not ℓ ℓ_pl hLe).trans heqL⟩
      · rintro (hE | ⟨A, hA, hc⟩)
        · exact hnshr (.inl hE)
        · rcases List.mem_append.mp hA with hA_n | hA_As
          · exact hnshr (.inr ⟨A, hA_n, hc⟩)
          · exact absurd ((hAs_ls_iff ℓ).mp ⟨A, hA_As, hc⟩) (hL_ext_not_shrs ℓ ℓ_pl hLe)
      · rintro (hE | ⟨A, hA, hc⟩)
        · exact hnmut (.inl hE)
        · rcases List.mem_append.mp hA with hA_n | hA_As
          · exact hnmut (.inr ⟨A, hA_n, hc⟩)
          · exact absurd (hL_ext_not_As ℓ ℓ_pl hLe A hA_As) (by simp [hc])
    · intro ℓ us hSe
      obtain ⟨hqs, hSℓ⟩ := hS_ext ℓ us hSe
      refine ⟨hqs, ?_⟩
      rcases Option.isSome_iff_exists.mp hqs with ⟨q, hq⟩
      have hbor := (hqt ℓ q hq).1.elim id fun hin => by
        obtain ⟨x, hx, heq_x⟩ := (shrFoldNested_isSome_iff inShrs ℓ).mp hin
        exact False.elim ((hqt ℓ q hq).2.1 (heq_x ▸ hin_shr x hx))
      exact (hS_old ℓ (containsLoan_of_containsBorrowShrRes_state hbor)).trans hSℓ
    · intro P hP
      rcases List.mem_append.mp hP with hP_n | hP_As
      · obtain ⟨hnd_P, hcons_P, hect_P, hcons_eq_P⟩ := hdag_n P hP_n
        have hctxP := hctx_old P hP_n
        have hcons_self : ctx'.consumers P.absId = ctx.consumers P.absId := hctxP.2.2.2.2.1
        refine ⟨hcons_self ▸ hnd_P, fun cid => ?_, fun cid => ?_, hcons_self.trans hcons_eq_P⟩
        · rw [hcons_self, hcons_P]
          constructor
          · rintro ⟨C, hC, rfl, hCw⟩; exact ⟨C, List.mem_append_left _ hC, rfl, hCw⟩
          · rintro ⟨C, hC, rfl, hCw⟩
            rcases List.mem_append.mp hC with hC_n | hC_As
            · exact ⟨C, hC_n, rfl, hCw⟩
            · have hnf := hAs_no_wait_old P hP_n C hC_As
              simp only [List.contains_eq_mem, decide_eq_false_iff_not] at hnf
              exact absurd hCw hnf
        · rw [hctxP.2.2.2.2.2.1 cid, hect_P cid]
      · obtain ⟨hnd_P, hcons_P, hect_P, hcons_eq_P⟩ := hdag_As P hP_As
        refine ⟨hnd_P, fun cid => ?_, hect_P, hcons_eq_P⟩
        rw [hcons_P]
        constructor
        · rintro ⟨C, hC, rfl, hCw⟩; exact ⟨C, List.mem_append_right _ hC, rfl, hCw⟩
        · rintro ⟨C, hC, rfl, hCw⟩
          rcases List.mem_append.mp hC with hC_n | hC_As
          · obtain ⟨D, hD, hDeq⟩ := hΩ_waits.targets_exist C hC_n P.absId hCw
            exact False.elim (hAs_fresh P hP_As (hDeq ▸ List.mem_map_of_mem hD))
          · exact ⟨C, hC_As, rfl, hCw⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedge_n e h1
        exact ⟨⟨P, List.mem_append_left _ hP, hPid⟩, ⟨C, List.mem_append_left _ hC, hCid, hCw⟩⟩
      · exact hnewEdges_wf e h2
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono fun {id v} hget => ?_) $$ Henv
    refine (OwnIdEntry.congr_loanMap (fun ℓ hc => hL_old ℓ (.inl ⟨id, v, hget, hc⟩))).trans
      ((OwnIdEntry.congr_shrCtx fun ℓ hc => hS_old ℓ (.inl ⟨id, v, hget, hc⟩)).trans
        (OwnIdEntry.congr_symCtx fun σ hc => (hS_sym_old σ fun hf => hf (.inl ⟨id, v, hget, hc⟩)).symm))
  isplitl [Habs_n Habs_As]
  · ihave Habs_n' : OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' Ω_n.abs
        (edgesExtraOuts (edges ++ newEdges)) (edgesExtraIns (edges ++ newEdges))
        (edgesExtraShrOuts (edges ++ newEdges)) (edgesExtraShrIns (edges ++ newEdges)) $$ [Habs_n]
    · iapply (OwnAbsListNested.congr_extra (extraOuts₀ := edgesExtraOuts edges)
        (extraIn₀ := edgesExtraIns edges) (extraOuts₁ := edgesExtraOuts (edges ++ newEdges))
        (extraIn₁ := edgesExtraIns (edges ++ newEdges))
        (extraShrOuts₀ := edgesExtraShrOuts edges) (extraShrIn₀ := edgesExtraShrIns edges)
        (extraShrOuts₁ := edgesExtraShrOuts (edges ++ newEdges))
        (extraShrIn₁ := edgesExtraShrIns (edges ++ newEdges)) fun A hA => by
        simp only [edgesExtraOuts, edgesExtraIns, edgesExtraShrOuts, edgesExtraShrIns, List.filter_append]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1
        · have hnil : List.filter (fun e => e.prodId == A.absId) newEdges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              exact fun heq => (hnewEdges_fresh e he).1 (heq ▸ List.mem_map_of_mem hA)
          rw [hnil, List.append_nil]
        · have hnil : List.filter (fun e => e.consId == A.absId) newEdges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              exact fun heq => (hnewEdges_fresh e he).2 (heq ▸ List.mem_map_of_mem hA)
          rw [hnil, List.append_nil]
        · have hnil : List.filter (fun e => e.prodId == A.absId) newEdges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              exact fun heq => (hnewEdges_fresh e he).1 (heq ▸ List.mem_map_of_mem hA)
          rw [hnil, List.append_nil]
        · have hnil : List.filter (fun e => e.consId == A.absId) newEdges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              exact fun heq => (hnewEdges_fresh e he).2 (heq ▸ List.mem_map_of_mem hA)
          rw [hnil, List.append_nil])
      iapply (OwnAbsListNested.congr_ctx_on_stmt
        (fun A hA => (hctx_old A hA).1) (fun A hA => (hctx_old A hA).2.1)
        (fun A hA => (hctx_old A hA).2.2.1) (fun A hA => (hctx_old A hA).2.2.2.1)
        (fun A hA => (hctx_old A hA).2.2.2.2.1)
        (fun A hA cid _ => (hctx_old A hA).2.2.2.2.2.1 cid)
        (fun A hA pid hpid => (hctx_old A hA).2.2.2.2.2.2.1 pid hpid)
        (fun A hA cid hcid => (hctx_old A hA).2.2.2.2.2.2.2.1 cid hcid)
        (fun A hA pid hpid => (hctx_old A hA).2.2.2.2.2.2.2.2.1 pid hpid)
        (fun A hA cid hcid => (hctx_old A hA).2.2.2.2.2.2.2.2.2.1 cid hcid)
        (fun A hA pid hpid => (hctx_old A hA).2.2.2.2.2.2.2.2.2.2 pid hpid))
      iapply (OwnAbsListNested.congr_fracs (fun A hA => hreq_old A hA) (fun A hA => hout_old A hA))
      iapply (OwnAbsListNested.congr_symCtx fun A hA σ hc =>
        hS_sym_old σ fun hf => hf (.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, hc, Bool.or_true]⟩))
      iapply (OwnAbsListNested.congr_shrCtx fun A hA ℓ hcl =>
        hS_old ℓ (.inr ⟨A, hA, hcl⟩))
      iapply (OwnAbsListNested.congr_loanMap fun A hA ℓ hc =>
        hL_old ℓ (.inr ⟨A, hA, hc⟩)) $$ Habs_n
    ihave Habs_As' : OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts (edges ++ newEdges)) (edgesExtraIns (edges ++ newEdges))
        (edgesExtraShrOuts (edges ++ newEdges)) (edgesExtraShrIns (edges ++ newEdges)) $$ [Habs_As]
    · iapply (OwnAbsListNested.congr_extra (extraOuts₀ := edgesExtraOuts newEdges)
        (extraIn₀ := edgesExtraIns newEdges) (extraOuts₁ := edgesExtraOuts (edges ++ newEdges))
        (extraIn₁ := edgesExtraIns (edges ++ newEdges))
        (extraShrOuts₀ := edgesExtraShrOuts newEdges) (extraShrIn₀ := edgesExtraShrIns newEdges)
        (extraShrOuts₁ := edgesExtraShrOuts (edges ++ newEdges))
        (extraShrIn₁ := edgesExtraShrIns (edges ++ newEdges)) fun A hA => by
        simp only [edgesExtraOuts, edgesExtraIns, edgesExtraShrOuts, edgesExtraShrIns, List.filter_append]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1
        · have hnil : List.filter (fun e => e.prodId == A.absId) edges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedge_n e he
              exact fun heq => hAs_fresh A hA (by rw [← heq, ← hPid]; exact List.mem_map_of_mem hP)
          rw [hnil, List.nil_append]
        · have hnil : List.filter (fun e => e.consId == A.absId) edges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedge_n e he
              exact fun heq => hAs_fresh A hA (by rw [← heq, ← hCid]; exact List.mem_map_of_mem hC)
          rw [hnil, List.nil_append]
        · have hnil : List.filter (fun e => e.prodId == A.absId) edges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedge_n e he
              exact fun heq => hAs_fresh A hA (by rw [← heq, ← hPid]; exact List.mem_map_of_mem hP)
          rw [hnil, List.nil_append]
        · have hnil : List.filter (fun e => e.consId == A.absId) edges = [] :=
            List.filter_eq_nil_iff.mpr fun e he => by
              simp only [beq_iff_eq]
              obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedge_n e he
              exact fun heq => hAs_fresh A hA (by rw [← heq, ← hCid]; exact List.mem_map_of_mem hC)
          rw [hnil, List.nil_append]) $$ Habs_As
    unfold OwnAbsListNested
    iapply (BI.BigSepL.bigSepL_append).mpr
    iframe Habs_n' Habs_As'
  isplitl [Hpool Hraw_half]
  · have hf_pool_cl : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → Ω_n.containsLoan ℓ := by
      intro ℓ hs
      have hopt_r : ∀ a b : Option ShrFrac, b.isSome = Bool.true → (optQpAdd a b).isSome = Bool.true := by
        intro a b hb; cases a <;> cases b <;> simp_all [optQpAdd]
      have hopt_l : ∀ a b : Option ShrFrac, a.isSome = Bool.true → (optQpAdd a b).isSome = Bool.true := by
        intro a b ha; cases a <;> cases b <;> simp_all [optQpAdd]
      have htot_is : (f_total_n ℓ).isSome = Bool.true :=
        hopt_r _ _ (hopt_l _ _ hs)
      rcases Option.isSome_iff_exists.mp (hS_dom ℓ htot_is) with ⟨⟨u_pl, hv_s⟩, hSℓ⟩
      cases hq : qTargets ℓ with
      | none =>
        obtain ⟨v_s, hfind, _⟩ := hagree_n ℓ u_pl hv_s hq hSℓ
        exact containsLoan_of_findSharedLoanVal? hfind (Or.inl rfl)
      | some q =>
        rcases (hqt ℓ q hq).1 with hbor | hin
        · exact containsLoan_of_containsBorrowShrRes_state hbor
        · obtain ⟨x, hx, heq_x⟩ := (shrFoldNested_isSome_iff inShrs ℓ).mp hin
          exact State.containsLoan_of_containsLoanShr (heq_x ▸ hin_shr x hx)
    have hmap_shrs : (shrs.map fun e => (e.ℓ_pl, (if e.isInRet then e.q.half else e.q).toShrFrac, e.u_pl)) =
        (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl)).map
          (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp_def, hL_shrs e he]
    ihave Hpool' : shrTokBag γt L' S' f_pool' ls_pool $$ [Hpool]
    · iapply (shrTokBag_congr_loanMap fun ℓ _ hs => (hL_old ℓ (hf_pool_cl ℓ hs)).symm)
      iapply (shrTokBag_congr_shrCtx fun ℓ _ hs => (hS_old ℓ (hf_pool_cl ℓ hs)).symm)
      iexact Hpool
    irevert Hraw_half; rw [hmap_shrs]; iintro Hraw_half
    icases (rawShrTokBag_ent_shrTokBag (GF := GF) (γt := γt) (L := L') (S := S')
        (xs := shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl)) fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact ⟨e.hv, hS_shrs e he⟩) $$ Hraw_half with ⟨%ls_h, ⟨%hls_h_nd, %hls_h_cov⟩, Hhalf_bag⟩
    have hf_half_cov : ∀ ℓ, (f_half ℓ).isSome = Bool.true → ℓ ∈ shrs.map RetShrLeafN.ℓ_out := fun ℓ hs => by
      obtain ⟨_, hx, rfl⟩ := (shrFoldNested_isSome_iff _ ℓ).mp hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem he
    ihave Hhalf_bag' : shrTokBag γt L' S' f_half (shrs.map RetShrLeafN.ℓ_out) $$ [Hhalf_bag]
    · iapply (shrTokBag_relist hls_h_nd hshrs_nd hls_h_cov hf_half_cov).1 $$ Hhalf_bag
    rw [FracMap.add_comm f_half f_pool']
    iapply (shrTokBag_merge_nl hls_nd hshrs_nd hcov_p hf_half_cov)
    iframe Hpool' Hhalf_bag'
  · dsimp only [State.pushAbsList] at hsb_state_eq; rw [hsb_state_eq]
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_n]
    · iapply (symRawShrBagOf_congr_symCtx_nl fun σ hm =>
        hS_sym_old σ fun hf => hf (mem_stateValSymBs_imp_containsSym hm)) $$ Hsb_n
    · iexact Hsb_As

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ProjOutput.valHasNoLoanShr_and_noLoanMut_nl {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → valHasNoLoanShr v = Bool.true ∧ ∀ ℓ, v.containsLoanMut ℓ = Bool.false
  | _, _, _, .symbolic _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, .pair h₀ h₁ _ =>
    let ⟨hs₀, hm₀⟩ := ProjOutput.valHasNoLoanShr_and_noLoanMut_nl h₀
    let ⟨hs₁, hm₁⟩ := ProjOutput.valHasNoLoanShr_and_noLoanMut_nl h₁
    ⟨by simp [valHasNoLoanShr, hs₀, hs₁], fun ℓ => by simp [Val.containsLoanMut, hm₀ ℓ, hm₁ ℓ]⟩
  | _, _, _, .shared _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, .sharedUnfold _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, .mut _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, .symProj _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ProjOutputNested.valHasNoLoanShr_and_noLoanMut_nl {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputNested Ω τ v A P → valHasNoLoanShr v = Bool.true ∧ ∀ ℓ, v.containsLoanMut ℓ = Bool.false
  | _, _, _, _, .base h => ProjOutput.valHasNoLoanShr_and_noLoanMut_nl h
  | _, _, _, _, .pair h₀ h₁ _ =>
    let ⟨hs₀, hm₀⟩ := ProjOutputNested.valHasNoLoanShr_and_noLoanMut_nl h₀
    let ⟨hs₁, hm₁⟩ := ProjOutputNested.valHasNoLoanShr_and_noLoanMut_nl h₁
    ⟨by simp [valHasNoLoanShr, hs₀, hs₁], fun ℓ => by simp [Val.containsLoanMut, hm₀ ℓ, hm₁ ℓ]⟩
  | _, _, _, _, .refMutNested _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valMatchesLLBCShr_valLiveAgree_nl {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : Val} {u_pl : LLBC.Val} {dv : DataVal},
      ValMatchesLLBCShr L S ρ v u_pl dv S_sym → ValLiveAgreeData v dv dv
  | .lit l, _, dv, _ => .lit l dv
  | .rawPtr bi off τ, _, dv, _ => .rawPtr bi off τ dv
  | .sym σ τ, _, dv, _ => .sym σ τ dv
  | .symB σ τ, _, dv, _ => .symB σ τ dv
  | .bot τ, _, dv, _ => .bot τ dv dv
  | .loanMut ℓ τ, _, dv, _ => .loanMut ℓ τ dv dv
  | .ignored τ, _, dv, _ => .ignored τ dv dv
  | .borrowShr ℓ τ, _, dv, _ => .borrowShr ℓ τ dv
  | .borrowRes ℓ τ, _, dv, _ => .borrowRes ℓ τ dv
  | .pair _ _, _, _, ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩ =>
    .pair (valMatchesLLBCShr_valLiveAgree_nl hm₀) (valMatchesLLBCShr_valLiveAgree_nl hm₁)
  | .left _ τ₁, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .left τ₁ (valMatchesLLBCShr_valLiveAgree_nl hm₀)
  | .right _ τ₀, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .right τ₀ (valMatchesLLBCShr_valLiveAgree_nl hm₀)
  | .borrowMut ℓ _, _, _, ⟨_, _, hm₀⟩ => .borrowMut ℓ (valMatchesLLBCShr_valLiveAgree_nl hm₀)
  | .loanShr ℓ _, _, _, ⟨_, hm₀⟩ => .loanShr ℓ (valMatchesLLBCShr_valLiveAgree_nl hm₀)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valMatchesLLBCOwn_valLiveAgree_nl {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} :
    ∀ {v : Val} {u_pl : LLBC.Val} {dv : DataVal},
      ValMatchesLLBCOwn L S ρ v u_pl dv S_sym → ValLiveAgreeData v dv dv
  | .lit l, _, dv, _ => .lit l dv
  | .rawPtr bi off τ, _, dv, _ => .rawPtr bi off τ dv
  | .sym σ τ, _, dv, _ => .sym σ τ dv
  | .symB σ τ, _, dv, _ => .symB σ τ dv
  | .bot τ, _, dv, _ => .bot τ dv dv
  | .loanMut ℓ τ, _, dv, _ => .loanMut ℓ τ dv dv
  | .ignored τ, _, dv, _ => .ignored τ dv dv
  | .borrowShr ℓ τ, _, dv, _ => .borrowShr ℓ τ dv
  | .borrowRes ℓ τ, _, dv, _ => .borrowRes ℓ τ dv
  | .pair _ _, _, _, ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩ =>
    .pair (valMatchesLLBCOwn_valLiveAgree_nl hm₀) (valMatchesLLBCOwn_valLiveAgree_nl hm₁)
  | .left _ τ₁, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .left τ₁ (valMatchesLLBCOwn_valLiveAgree_nl hm₀)
  | .right _ τ₀, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .right τ₀ (valMatchesLLBCOwn_valLiveAgree_nl hm₀)
  | .borrowMut ℓ _, _, _, ⟨_, _, hm₀⟩ => .borrowMut ℓ (valMatchesLLBCOwn_valLiveAgree_nl hm₀)
  | .loanShr ℓ _, _, _, ⟨_, hm₀⟩ => .loanShr ℓ (valMatchesLLBCShr_valLiveAgree_nl hm₀)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valLiveAgreeData_mkSym_nl (σ : SymId) (τ : Ty) (dv : DataVal) :
    ValLiveAgreeData (Val.mkSym σ τ) dv dv := by
  cases h : τ.hasBorrows <;> simp only [Val.mkSym, h, Bool.false_eq_true, ↓reduceIte]
  · exact .sym σ τ dv
  · exact .symB σ τ dv

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valLiveAgreeData_retUnfolded_expand_nl (As : List RegionAbs)
    {syms : List RetSymLeafN} {shrs : List RetShrLeafN}
    (h_exp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in)
    (h_match : ∀ e ∈ shrs,
      if e.isUnfolded then RetUnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ e.τ) :
    ∀ (fuel : Nat) {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv' : DataVal} (hv : DataVal),
      RetUnfoldedValMatch syms shrs τ v u_pl hv' →
      DataValHasTy hv (eraseTyData τ) →
      ValLiveAgreeData (v.expandShrLoansAux As fuel) hv hv
  | 0, _, _, _, _, hv, huv, hty => by
    rw [Val.expandShrLoansAux_zero]
    induction huv generalizing hv with
    | sym => exact .sym _ _ hv
    | borrowShr => exact .borrowShr _ _ hv
    | pair _ _ ih₀ ih₁ =>
      cases hty with
      | pair hty₀ hty₁ => exact .pair (ih₀ _ hty₀) (ih₁ _ hty₁)
  | fuel + 1, τ, v, u_pl, hv', hv, huv, hty => by
    induction huv generalizing hv with
    | sym => exact .sym _ _ hv
    | pair _ _ ih₀ ih₁ =>
      cases hty with
      | pair hty₀ hty₁ =>
        rw [Val.expandShrLoansAux_pair]
        exact .pair (ih₀ _ hty₀) (ih₁ _ hty₁)
    | @borrowShr ρ₀ τ_in ℓ_out ℓ_pl hv_e hm =>
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, _, _, h4⟩ := heq
      subst h1 h4
      rw [Val.expandShrLoansAux_borrowShr_of_some (h_exp e he)]
      have hsm := h_match e he
      cases hu : e.isUnfolded
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
        rw [hsm, Val.expandShrLoansAux_mkSym]
        exact valLiveAgreeData_mkSym_nl e.σ e.τ hv
      · simp only [hu, ↓reduceIte] at hsm
        exact valLiveAgreeData_retUnfolded_expand_nl As h_exp h_match fuel hv hsm hty

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dataValHasTy_of_projOutput_retUnfolded_nl {Ω : State}
    {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ_e : Ty} {v : Val} {u_pl : LLBC.Val} {hv' : DataVal}
      {τ_p : Ty} {A_p : RegionVar → List Val × List AbsProj} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ_e v u_pl hv' →
      ProjOutput Ω τ_p v A_p →
      τ_p.canUnfoldShared = Bool.true →
      DataValHasTy hv (eraseTyData τ_p) →
      DataValHasTy hv (eraseTyData τ_e)
  | _, _, _, _, _, _, _, .sym _ _ _ _ _, hp, _, hty => by
    cases hp with
    | symbolic _ _ => exact hty
  | _, _, _, _, _, _, _, .pair h₀ h₁, hp, hunf, hty => by
    cases hp with
    | pair hp₀ hp₁ _ =>
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
      cases hty with
      | pair hty₀ hty₁ =>
        exact .pair (dataValHasTy_of_projOutput_retUnfolded_nl h₀ hp₀ hunf.1 hty₀)
          (dataValHasTy_of_projOutput_retUnfolded_nl h₁ hp₁ hunf.2 hty₁)
  | _, _, _, _, _, _, _, .borrowShr _, hp, hunf, hty => by
    cases hp with
    | shared _ _ _ _ _ => exact hty
    | sharedUnfold _ _ _ _ _ => exact hty

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutput_expandShrLoans_valLiveAgree_nl {Ω : State} (As : List RegionAbs)
    {syms : List RetSymLeafN} {shrs : List RetShrLeafN}
    (h_exp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in)
    (h_match : ∀ e ∈ shrs,
      if e.isUnfolded then RetUnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ e.τ) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj}
      {v_llbc : LLBC.Val} {hv : DataVal},
      ProjOutput Ω τ v_out A_out →
      TyMatchesLLBC τ v_llbc hv →
      (∀ r ℓ w, .loanShr ℓ w ∈ (A_out r).1 → ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.v_in = w) →
      ValLiveAgreeData (v_out.expandShrLoans As) hv hv
  | _, _, _, _, _, .symbolic _ _, _, _ => by simp [Val.expandShrLoans_sym, ValLiveAgreeData.sym]
  | _, _, _, _, _, .«mut» _ _ _, _, _ => by
    simp [Val.expandShrLoans_borrowMut, Val.expandShrLoans_sym,
      ValLiveAgreeData.borrowMut, ValLiveAgreeData.sym]
  | _, _, _, _, _, .symProj _ _ _ _ _, _, _ => by
    simp [Val.expandShrLoans_symB, ValLiveAgreeData.symB]
  | _, _, _, _, hv, @ProjOutput.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ _, _, hshrs => by
    obtain ⟨e, he, hℓ, hw⟩ := hshrs ρ₀ ℓ₀ (Val.mkSym σ τ₀) (by simp)
    subst hℓ
    rw [Val.expandShrLoans_borrowShr_of_some (h_exp e he), hw, Val.expandShrLoansAux_mkSym]
    exact valLiveAgreeData_mkSym_nl σ τ₀ hv
  | _, _, _, _, hv, @ProjOutput.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in hbor hunf _ hinner _, htm, hshrs => by
    obtain ⟨e, he, hℓ, hw⟩ := hshrs ρ₀ ℓ₀ v_in (by simp)
    subst hℓ
    rw [Val.expandShrLoans_borrowShr_of_some (h_exp e he)]
    have hsm := h_match e he
    cases hu : e.isUnfolded
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
      rw [hsm, Val.expandShrLoansAux_mkSym]
      exact valLiveAgreeData_mkSym_nl e.σ e.τ hv
    · simp only [hu, ↓reduceIte] at hsm
      rw [hw] at hsm
      have hty_in : DataValHasTy hv (eraseTyData τ₀) := by
        cases htm with
        | plain hnb _ => cases hnb
        | shr hnb => rw [hnb] at hbor; cases hbor
        | shrProj _ _ hdt => exact hdt
      have hty_e := dataValHasTy_of_projOutput_retUnfolded_nl hsm hinner hunf hty_in
      rw [← hw] at hsm
      exact valLiveAgreeData_retUnfolded_expand_nl As h_exp h_match _ hv hsm hty_e
  | _, _, _, _, _, .pair h₀ h₁ _, htm, hshrs => by
    obtain ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    rw [Val.expandShrLoans_pair]
    exact .pair
      (projOutput_expandShrLoans_valLiveAgree_nl As h_exp h_match h₀ hm₀ fun r ℓ w hw =>
        hshrs r ℓ w (List.mem_append_left _ hw))
      (projOutput_expandShrLoans_valLiveAgree_nl As h_exp h_match h₁ hm₁ fun r ℓ w hw =>
        hshrs r ℓ w (List.mem_append_right _ hw))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutputNested_expandShrLoans_valLiveAgree_nl {Ω : State} (As : List RegionAbs)
    {syms : List RetSymLeafN} {shrs : List RetShrLeafN}
    (h_exp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in)
    (h_match : ∀ e ∈ shrs,
      if e.isUnfolded then RetUnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ e.τ) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
      {v_llbc : LLBC.Val} {hv : DataVal},
      ProjOutputNested Ω τ v_out A_out P_out →
      TyMatchesLLBC τ v_llbc hv →
      (∀ r ℓ w, .loanShr ℓ w ∈ (A_out r).1 → ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.v_in = w) →
      ValLiveAgreeData (v_out.expandShrLoans As) hv hv
  | _, _, _, _, _, _, .base h, htm, hshrs =>
      projOutput_expandShrLoans_valLiveAgree_nl As h_exp h_match h htm hshrs
  | _, _, _, _, _, _, .refMutNested _ _ _ _ _ _, _, _ => by
      simp [Val.expandShrLoans_borrowMut, Val.expandShrLoans_symB,
        ValLiveAgreeData.borrowMut, ValLiveAgreeData.symB]
  | _, _, _, _, _, _, .pair h₀ h₁ _, htm, hshrs => by
    obtain ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    rw [Val.expandShrLoans_pair]
    exact .pair
      (projOutputNested_expandShrLoans_valLiveAgree_nl As h_exp h_match h₀ hm₀ fun r ℓ w hw =>
        hshrs r ℓ w (List.mem_append_left _ hw))
      (projOutputNested_expandShrLoans_valLiveAgree_nl As h_exp h_match h₁ hm₁ fun r ℓ w hw =>
        hshrs r ℓ w (List.mem_append_right _ hw))

private theorem callSymbolic_resolvePlace_here_eq_var_nl {Ω : State} {p : Place} {h : Hole}
    (hr : ResolvePlace Ω .mut p h) (hh : holeToValHole h = .here) :
    ∃ τp, p = .var p.rootVar τp ∧ h = .id (.var p.rootVar) := by
  cases hr with
  | base _ => exact ⟨_, rfl, rfl⟩
  | projPairFst | projPairSnd | projSumLeft | projSumRight | derefMutBorrow => cases hh

private theorem val_lookup_bot_step_none (τ : Ty) :
    ∀ (vh : ValHole) (δ : ValStep), (Val.bot τ).lookup (vh.step δ) = none
  | .here, δ => by cases δ <;> rfl
  | .step vh' δ', δ => by
    have ih := val_lookup_bot_step_none τ vh' δ'
    cases δ <;> simp [Val.lookup, ih]

theorem callSymbolic_translate_upd_nl
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω_tr Ω_n : State} {ρ_tr ρ_n : SemEnv Eff}
    {As : List RegionAbs} {dest : Place} {h : Hole} {v_out v_root v_p : Val}
    {v_llbc : LLBC.Val} {hv_root hv_ret : DataVal}
    (hstep_tr : EnvStepRel Ω_tr Ω_n)
    (hr_abs : ResolvePlace (Ω_n.pushAbsList As) .mut dest h)
    (hroot : Ω_n.get? (.var dest.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hm_root : ValMatchesLLBCOwn L S ρ_n.vars v_root v_llbc hv_root S_sym)
    (hρ_root_n : v_root.isBot = Bool.false → ρ_n.getVar (.prog dest.rootVar) = some hv_root)
    (hρ_tr_prog : ∀ x, ρ_tr.getVar (.prog x) = ρ_n.getVar (.prog x))
    (hρ_tr_sym : ∀ σ, Ω_n.containsSym σ → ρ_tr.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (h_exp_fresh : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ) :
    ∃ hv_root',
      dataValUpdate? hv_root (holeToValHole h) hv_ret = some hv_root' ∧
      translatePlaceUpdateITree Ω_tr dest (fun _ => .ret hv_ret)
        (SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_tr) =
        LeanDev.ITree.ITree.ret hv_root' := by
  have hr_n : ResolvePlace Ω_n .mut dest h := resolvePlace_pushAbsList_of_ne_imm_nl (by decide) hr_abs
  by_cases hrbot : v_root.isBot = Bool.true
  · have hh_here : holeToValHole h = .here := by
      cases hvh : holeToValHole h with
      | here => rfl
      | step vh' δ =>
        cases v_root with
        | bot τb => rw [hvh, val_lookup_bot_step_none τb] at hv_look; cases hv_look
        | _ => cases hrbot
    obtain ⟨τp, hp_var, _⟩ := callSymbolic_resolvePlace_here_eq_var_nl hr_n hh_here
    refine ⟨hv_ret, ?_, ?_⟩
    · rw [hh_here]; rfl
    · rw [hp_var]; rfl
  · have hnb : v_root.isBot = Bool.false := Bool.eq_false_iff.mpr hrbot
    have hρ_r := hρ_root_n hnb
    refine ValMatchesLLBC.translatePlaceUpdate_of_envStepRel hm_root hstep_tr hr_n (by decide)
      hroot ?_ hρ_r ?_ rfl
    · simp only [getVar_bindValSyms_prog, hρ_tr_prog dest.rootVar, hρ_r]
    · intro σ hc
      have hnot : (v_out.expandShrLoans As).containsSym σ = Bool.false := by
        cases hcs : (v_out.expandShrLoans As).containsSym σ with
        | false => rfl
        | true => exact False.elim (h_exp_fresh σ hcs hc)
      rw [getVar_bindValSyms_sym_of_containsSym_false _ _ _ hnot, hρ_tr_sym σ hc]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem WellTypedArgs.to_nested {Ω : State} {regions : List RegionVar} :
    ∀ {vs : List Val} {τs : List Ty},
      WellTypedArgs Ω regions vs τs →
      WellTypedArgsNested Ω regions vs τs
  | _, _, .nil => .nil
  | _, _, .cons hh ht => .cons (.base hh) (WellTypedArgs.to_nested ht)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjInputs.to_nested {Ω : State} {ρ : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj},
      ProjInputs Ω ρ vs τs vals projs →
      ProjInputsNested Ω ρ vs τs vals [] projs []
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hh ht => by
    simpa only [List.nil_append] using ProjInputsNested.cons (.base hh) (ProjInputs.to_nested ht)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_containsLoan_update_or_top {ℓ : Loan} {P : Prop} :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (u.containsLoan ℓ = Bool.true → w.containsLoan ℓ = Bool.true ∨ P) →
      v.containsLoan ℓ = Bool.true → v'.containsLoan ℓ = Bool.true ∨ P
  | .here, _, _, _, _, hl, hu, hw, hc => by cases hl; cases hu; exact hw hc
  | .step vh δ, v, u, w, v', hl, hu, hw, hc => by
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hu
    all_goals
      rcases hm : v.lookup vh with _ | p
      · rw [hm] at hl; cases hl
      rw [hm] at hl hu
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => (hw h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      exact val_containsLoan_update_or_top hm hu hw hc
    · cases p <;> try cases hl
      exact val_containsLoan_update_or_top hm hu hw hc
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      refine val_containsLoan_update_or_top hm hu ?_ hc
      simp only [Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem evalOp_containsLoan_sub_nl {m : SymMode} {Ω₀ Ω₁ : State}
    {op : Operand} {v : Val} (hev : EvalOp m Ω₀ op v Ω₁)
    {ℓ : Loan} (hc : Ω₀.containsLoan ℓ) :
    Ω₁.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  induction hev with
  | const _ | copy _ _ => exact .inl hc
  | @move Ω _ p h u hr hl _ hu _ =>
    have hna := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨id_r, v_root, v_root', _, hid, hv_lk, hv_upd, rfl⟩ :=
      id_lookup_update_of_insideAbs_false hna hl hu
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        rcases val_containsLoan_update_or_top hv_lk hv_upd Or.inr hwc with hc' | hu_c
        · exact .inl (.inl ⟨id', v_root', State.set_self .., hc'⟩)
        · exact .inr hu_c
      · exact .inl (.inl ⟨id', w, by rwa [State.set_ne _ _ heq], hwc⟩)
    · exact .inl (.inr (by simpa [State.set_abs] using habs))
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ ih₀ ih₁ =>
    rcases ih₀ hc with h1 | h2
    · exact (ih₁ h1).imp id fun hc1 => by simp [Val.containsLoan, hc1]
    · exact .inr (by simp [Val.containsLoan, h2])

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem callSymbolic_L_ext_not_nl {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val}
    {retTy : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {L_ext : Loan → Option LLBC.Loan}
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (_hout : ProjOutputNested Ω_n retTy v_out A_out P_out)
    (hb : RetOutBundleNested retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hm_fl : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hdisj : ∀ v ∈ argVals, ∀ ℓ,
      v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ → v.containsLoan ℓ = Bool.false) :
    ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ℓ ∉ muts.map RetMutLeafN.ℓ_out ++ shrs.map RetShrLeafN.ℓ_out := fun ℓ ℓ_pl hLe hm => by
  have hor : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val},
      EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_a.containsLoan ℓ →
        Ω_b.containsLoan ℓ ∨ ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
    intro _ _ _ _ ha hc₀; induction ha with
    | nil _ => exact .inl hc₀
    | cons hop _ ih =>
      exact (evalOp_containsLoan_sub_nl hop hc₀).elim
        (fun h₁ => (ih h₁).imp id fun ⟨v', hm', hc⟩ => ⟨v', .tail _ hm', hc⟩)
        (fun hv => .inr ⟨_, .head _, hv⟩)
  have hvo : AbsMap.containsLoan A_out ℓ ∧ Ω_n.FreshLoan ℓ := by
    rcases List.mem_append.mp hm with hm_m | hm_e
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm_m
      have hw : Val.loanMut m.ℓ_out m.τ ∈ (A_out m.ρ).1 :=
        (hb.out_mem m.ρ (.loanMut m.ℓ_out m.τ)).mpr (.inr ⟨m, hm', rfl, rfl⟩)
      exact ⟨⟨m.ρ, .inl ⟨_, hw, by simp [Val.containsLoan]⟩⟩, hm_fl m hm'⟩
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hm_e
      have hw : Val.loanShr e.ℓ_out e.v_in ∈ (A_out e.ρ).1 :=
        (hb.out_mem e.ρ (.loanShr e.ℓ_out e.v_in)).mpr (.inl ⟨e, he', rfl, rfl⟩)
      exact ⟨⟨e.ρ, .inl ⟨_, hw, by simp [Val.containsLoan]⟩⟩, he_fl e he'⟩
  rcases hor hargs (hL_ext_dom0 ℓ ℓ_pl hLe) with hc_n | ⟨v, hv_m, hv_c⟩
  · exact hvo.2 hc_n
  · have := hdisj v hv_m ℓ (.inr hvo.1); rw [this] at hv_c; cases hv_c

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hasNestedMut_false_guards (r : RegionVar) :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false →
      τ.nestedMutInnerDataTysAt r = [] ∧ τ.nestedParamInnerClean r = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => ⟨rfl, rfl⟩
  | .ref _ τ₀, h | .unsafeCell τ₀, h => by
    simp only [Ty.hasNestedMut] at h
    exact ⟨rfl, rfl⟩
  | .pair τ₀ τ₁, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
    obtain ⟨h0a, h0b⟩ := hasNestedMut_false_guards r h.1
    obtain ⟨h1a, h1b⟩ := hasNestedMut_false_guards r h.2
    exact ⟨by simp [Ty.nestedMutInnerDataTysAt, h0a, h1a],
      by simp [Ty.nestedParamInnerClean, h0b, h1b]⟩
  | .sum τ₀ τ₁, _ => ⟨rfl, rfl⟩
  | .refMut ρ' τ_in, h => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
    refine ⟨?_, ?_⟩
    · simp only [Ty.nestedMutInnerDataTysAt]
      rcases h.1 with hb | hf
      · simp [hb]
      · simp [hf]
    · simp only [Ty.nestedParamInnerClean]
      rcases h.1 with hb | hf
      · simp [hb]
      · simp [hf]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedArgMutOrderAux_of_hasNestedMut_false (r : RegionVar) :
    ∀ {v : Val} {τ : Ty}, τ.hasNestedMut = Bool.false →
      valHasConcreteNestedMutAt r v τ = Bool.false ∧
      valHasSymNestedMutAt r v τ = Bool.false ∧
      nestedArgMutOrderAux r v τ = Bool.true
  | v, .pair τ₀ τ₁, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at h
      obtain ⟨hc0, hs0, ho0⟩ := nestedArgMutOrderAux_of_hasNestedMut_false r (v := v₀) (τ := τ₀) h.1
      obtain ⟨hc1, hs1, ho1⟩ := nestedArgMutOrderAux_of_hasNestedMut_false r (v := v₁) (τ := τ₁) h.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [valHasConcreteNestedMutAt, Bool.or_eq_false_iff]; exact ⟨hc0, hc1⟩
      · simp only [valHasSymNestedMutAt, Bool.or_eq_false_iff]; exact ⟨hs0, hs1⟩
      · simp only [nestedArgMutOrderAux, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
        exact ⟨⟨ho0, ho1⟩, .inl hs0⟩
    | _ => simp [valHasConcreteNestedMutAt, valHasSymNestedMutAt, nestedArgMutOrderAux]
  | v, .refMut ρ' τ_in, h => by
    cases v with
    | borrowMut _ v_in =>
      simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
      rcases h.1 with hb | hf
      · exact ⟨by simp [valHasConcreteNestedMutAt, hb], by simp [valHasSymNestedMutAt, hb],
          by simp [nestedArgMutOrderAux, hb]⟩
      · exact ⟨by simp [valHasConcreteNestedMutAt, hf], by simp [valHasSymNestedMutAt, hf],
          by simp [nestedArgMutOrderAux, hf]⟩
    | _ => simp [valHasConcreteNestedMutAt, valHasSymNestedMutAt, nestedArgMutOrderAux]
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _ | _, .sum _ _, _
  | _, .ref _ _, _ | _, .unsafeCell _, _ | _, .adt _, _ =>
    ⟨by cases ‹Val› <;> rfl, by cases ‹Val› <;> rfl, by cases ‹Val› <;> rfl⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedArgMutOrderListAux_of_hasNestedMut_false (r : RegionVar) :
    ∀ {vs : List Val} {τs : List Ty}, vs.length = τs.length →
      τs.all (fun τ => !τ.hasNestedMut) = Bool.true →
      nestedArgMutOrderListAux r vs τs = Bool.true
  | [], [], _, _ => rfl
  | v :: vs, τ :: τs, hlen, hnn => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnn
    obtain ⟨_, hs, ho⟩ := nestedArgMutOrderAux_of_hasNestedMut_false r (v := v) (τ := τ) hnn.1
    have hrest := nestedArgMutOrderListAux_of_hasNestedMut_false r (Nat.succ.inj hlen) hnn.2
    simp only [nestedArgMutOrderListAux, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨ho, ?_⟩, hrest⟩
    simp [hs]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedParamInnerClean_eq_true_of_collectNestedOuter_nil {r : RegionVar} :
    ∀ {τ : Ty}, τ.collectNestedOuterRegions r = [] → Ty.nestedParamInnerClean r τ = Bool.true
  | .pair τ₀ τ₁, h => by
    have hmem : ∀ x, x ∉ τ₀.collectNestedOuterRegions r ++ τ₁.collectNestedOuterRegions r := by
      intro x hm
      have : x ∈ (τ₀.collectNestedOuterRegions r ++ τ₁.collectNestedOuterRegions r).eraseDups :=
        List.mem_eraseDups.mpr hm
      dsimp only [Ty.collectNestedOuterRegions] at h
      rw [h] at this; cases this
    have h0 : τ₀.collectNestedOuterRegions r = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => hmem x (List.mem_append_left _ hx)
    have h1 : τ₁.collectNestedOuterRegions r = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => hmem x (List.mem_append_right _ hx)
    simp [Ty.nestedParamInnerClean,
      nestedParamInnerClean_eq_true_of_collectNestedOuter_nil h0,
      nestedParamInnerClean_eq_true_of_collectNestedOuter_nil h1]
  | .refMut ρ' τ_in, h => by
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · dsimp only [Ty.collectNestedOuterRegions] at h
      rw [hcond] at h
      simp only [↓reduceIte] at h
      have hmem : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions r).eraseDups :=
        List.mem_eraseDups.mpr List.mem_cons_self
      rw [h] at hmem; cases hmem
    · simp [Ty.nestedParamInnerClean, hcond]
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .sum _ _, _
  | .ref _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ws2_callArgsNested_guards {regions : List RegionVar} {paramTys : List Ty}
    {retTy : Ty} {argVals : List Val}
    (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (_hlen : argVals.length = paramTys.length) :
    paramTys.all Ty.noNestedMutInSum = Bool.true ∧
    (∀ r ∈ regions, paramTys.flatMap (Ty.nestedMutInnerDataTysAt r) = [] ∨
      paramTys.all (fun τ => !τ.mayEmitDirectMutProj r) = Bool.true) ∧
    (∀ r ∈ regions, paramTys.all (Ty.nestedParamInnerClean r) = Bool.true) := by
  refine ⟨List.all_eq_true.mpr (wellShapedNested2Sig_params_noNestedMutInSum hne hws2), ?_, ?_⟩
  · intro r hr
    by_cases hr_ni : r ∈ nestedInnerRegionsOf regions paramTys retTy
    · rcases wellShapedNested2Sig_param_directMut hne hws2 hr_ni with h_emp | h_all
      · exact .inl (List.isEmpty_iff.mp h_emp)
      · exact .inr (List.all_eq_true.mpr fun τ hτ => by simp [h_all τ hτ])
    · refine .inl (List.flatMap_eq_nil_iff.mpr fun τ hτ => ?_)
      have hout := (outerRegionsOfInnerTys_eq_nil_of_not_inner hr hr_ni).1 τ hτ
      exact nestedMutInnerDataTysAt_eq_nil_of_collectNestedOuter_nil hout
  · intro r hr
    rw [List.all_eq_true]
    by_cases hr_ni : r ∈ nestedInnerRegionsOf regions paramTys retTy
    · exact wellShapedNested2Sig_nestedParamInnerClean hne hws2 hr_ni
    · intro τ hτ
      have hout := (outerRegionsOfInnerTys_eq_nil_of_not_inner hr hr_ni).1 τ hτ
      exact nestedParamInnerClean_eq_true_of_collectNestedOuter_nil hout

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem borrowsOutAt_eq_nested (r : RegionVar) :
    ∀ (τ : Ty) (v_llbc : LLBC.Val),
      llbcBorrowsOutAtNested r τ v_llbc = llbcBorrowsOutAt r τ v_llbc
  | τ, v_llbc => by
    cases τ with
    | pair τ₀ τ₁ =>
      cases v_llbc <;> simp [llbcBorrowsOutAtNested, llbcBorrowsOutAt, borrowsOutAt_eq_nested r]
    | _ => cases v_llbc <;> rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem borrowsOutListAtNested_eq (r : RegionVar) :
    ∀ (ps : List (Var × Ty)) (llbcs : List LLBC.Val),
      llbcBorrowsOutListAtNested r ps llbcs = llbcBorrowsOutListAt r ps llbcs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | (_, τ) :: ps, v_l :: vs_l => by
    simp only [llbcBorrowsOutListAtNested, llbcBorrowsOutListAt,
      borrowsOutAt_eq_nested r τ v_l, borrowsOutListAtNested_eq r ps vs_l]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem filter_contains_filter_eq {α : Type _} [BEq α] [LawfulBEq α]
    (xs : List α) (p : α → Bool) :
    xs.filter (fun x => (xs.filter p).contains x) = xs.filter p :=
  List.filter_congr fun x hx => by
    cases hpx : p x <;> simp [List.mem_filter, hx, hpx]

theorem bindCallBacks_buildNestedAbsList_hback
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    (hndR : regions.Nodup) (hsub : ∀ r ∈ nestedInner, r ∈ regions) (hndNI : nestedInner.Nodup)
    (hlenA : absIds.length = regions.length) (hlenP : pipeIds.length = nestedInner.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup) :
    let As := buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
    ∀ (backs : List (BackClosure Eff)) (ρ_in ρ_out : SemEnv Eff),
      backs.length = regions.length + (regions.filter (fun r => nestedInner.contains r)).length →
      bindCallBacks As backs ρ_in = some ρ_out →
      ∀ entry ∈ pairRegionsWithNestedBacks regions nestedInner backs,
        let aid_m := (lookupRegionAbsId? (absIds.zip regions) entry.1).getD 0
        let aid_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) entry.1).getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] => ρ_out.getBack aid_p = some bp ∧ ρ_out.getBack aid_m = some bm
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_out.getBack aid_m = some bm
          | _ => False := by
  intro As backs ρ_in ρ_out hlen_b hbind entry hentry
  have hnd_As : (As.map RegionAbs.absId).Nodup :=
    (buildNestedAbsList_nodup_absId regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs hndR hsub hndNI hlenA hlenP hnd_ids).1
  let mkList : List RegionVar → List RegionAbs := fun rs =>
    rs.flatMap fun ρ =>
      let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
      if nestedInner.contains ρ then
        let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
        let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
        [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
              waitsOn := pipeWaits, edgeOutTys := [(id_main, [])] },
          { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [id_pipe] } ]
      else
        let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, [])
        [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [], edgeOutTys := outEdges } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure Eff)) (ρ_cur : SemEnv Eff),
      ((mkList rs).map RegionAbs.absId).Nodup →
      bs.length = rs.length + (rs.filter (fun r => nestedInner.contains r)).length →
      bindCallBacks (mkList rs) bs ρ_cur = some ρ_out →
      ∀ e ∈ pairRegionsWithNestedBacks rs nestedInner bs,
        let aid_m := (lookupRegionAbsId? (absIds.zip regions) e.1).getD 0
        let aid_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) e.1).getD 0
        if e.2.1 then
          match e.2.2 with
          | [bp, bm] => ρ_out.getBack aid_p = some bp ∧ ρ_out.getBack aid_m = some bm
          | _ => False
        else
          match e.2.2 with
          | [bm] => ρ_out.getBack aid_m = some bm
          | _ => False := by
    intro rs
    induction rs with
    | nil =>
      intro bs _ _ _ _ e he
      cases he
    | cons r rs ih =>
      intro bs ρ_cur hnd_r hlen_r hbind_r e he
      by_cases hni : nestedInner.contains r = Bool.true
      · have hlen_ge : 2 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte, List.length_cons] at hlen_r
          omega
        rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
        · simp at hlen_ge
        · simp at hlen_ge
        · simp only [mkList, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
            List.map_cons, List.nodup_cons] at hnd_r hbind_r
          have hnd_p := hnd_r.1
          have hnd_m := hnd_r.2.1
          have hnd_tl := hnd_r.2.2
          dsimp only [bindCallBacks] at hbind_r
          simp only [pairRegionsWithNestedBacks, hni, ↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he_tl
          · refine ⟨?_, ?_⟩
            · rw [getBack_bindCallBacks_of_not_mem hbind_r (fun hm => hnd_p (List.mem_cons_of_mem _ hm))]
              have hne : (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0 ≠
                  (lookupRegionAbsId? (absIds.zip regions) r).getD 0 :=
                fun heq => hnd_p (by simp [heq])
              simp [SemEnv.getBack, SemEnv.setBack, hne]
            · rw [getBack_bindCallBacks_of_not_mem hbind_r hnd_m]
              simp [SemEnv.getBack, SemEnv.setBack]
          · refine ih rest ((ρ_cur.setBack _ bp).setBack _ bm) hnd_tl ?_ hbind_r e he_tl
            simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen_r
            omega
      · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        rcases bs with _ | ⟨bm, rest⟩
        · simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hlen_r
          omega
        · simp only [mkList, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.singleton_append, List.map_cons, List.nodup_cons] at hnd_r hbind_r
          have hnd_m := hnd_r.1
          have hnd_tl := hnd_r.2
          dsimp only [bindCallBacks] at hbind_r
          simp only [pairRegionsWithNestedBacks, hnf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he_tl
          · dsimp only
            rw [getBack_bindCallBacks_of_not_mem hbind_r hnd_m]
            simp [SemEnv.getBack, SemEnv.setBack]
          · refine ih rest (ρ_cur.setBack _ bm) hnd_tl ?_ hbind_r e he_tl
            simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hlen_r
            omega
  exact hgo regions backs ρ_in hnd_As hlen_b hbind entry hentry

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem funDecl_nestedInnerRegions_eq (fd : FunDecl) :
    fd.nestedInnerRegions = nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
  dsimp only [FunDecl.nestedInnerRegions, nestedInnerRegionsOf]
  congr 1; funext ρ
  dsimp only [isNestedInnerRegion, outerRegionsOfInner]
  rw [List.flatMap_map, List.flatMap_map]

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem bindCallBacksNestedAux_exists_of_buildNestedAbsList
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (As : List RegionAbs)
    (hAs_eq : As = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr)
    (backs : List (BackClosure Eff)) (ρ_in : SemEnv Eff)
    (hlen_b : backs.length = fd.regions.length +
      (fd.regions.filter (fun r => fd.nestedInnerRegions.contains r)).length) :
    ∃ ρ_out, bindCallBacksNestedAux fd fd.regions As backs ρ_in = some ρ_out := by
  let mkList : List RegionVar → List RegionAbs := fun rs =>
    rs.flatMap fun ρ =>
      let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
      if fd.nestedInnerRegions.contains ρ then
        let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0
        let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
        [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
              waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
          { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
      else
        let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe =>
            (id_pipe, outerEdgeTys ρ r_in)
        [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure Eff)) (ρ_cur : SemEnv Eff),
      bs.length = rs.length + (rs.filter (fun r => fd.nestedInnerRegions.contains r)).length →
      ∃ ρ_out, bindCallBacksNestedAux fd rs (mkList rs) bs ρ_cur = some ρ_out := by
    intro rs
    induction rs with
    | nil =>
      intro bs ρ_cur hb
      cases bs with
      | nil => exact ⟨ρ_cur, rfl⟩
      | cons _ _ => simp at hb
    | cons r rs ih =>
      intro bs ρ_cur hb
      by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
      · have hge : 2 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hb; omega
        rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
        · simp at hge
        · simp at hge
        · simp only [bindCallBacksNestedAux, mkList, List.flatMap_cons, hni, ↓reduceIte,
            List.cons_append, List.nil_append]
          refine ih rest _ ?_
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hb
          omega
      · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        rcases bs with _ | ⟨bm, rest⟩
        · simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hb
          omega
        · simp only [bindCallBacksNestedAux, mkList, List.flatMap_cons, hnf, Bool.false_eq_true,
            ↓reduceIte, List.singleton_append]
          refine ih rest _ ?_
          simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hb
          omega
  rw [hAs_eq]
  exact hgo fd.regions backs ρ_in hlen_b

omit hlc GF [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem bindCallBacksNestedAux_buildNestedAbsList_hback
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hndR : fd.regions.Nodup) (hsub : ∀ r ∈ fd.nestedInnerRegions, r ∈ fd.regions)
    (hndNI : fd.nestedInnerRegions.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = fd.nestedInnerRegions.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup) :
    let As := buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr
    ∀ (backs : List (BackClosure Eff)) (ρ_in ρ_out : SemEnv Eff),
      backs.length = fd.regions.length +
        (fd.regions.filter (fun r => fd.nestedInnerRegions.contains r)).length →
      bindCallBacksNestedAux fd fd.regions As backs ρ_in = some ρ_out →
      ∀ entry ∈ pairRegionsWithNestedBacks fd.regions fd.nestedInnerRegions backs,
        let aid_m := (lookupRegionAbsId? (absIds.zip fd.regions) entry.1).getD 0
        let aid_p := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) entry.1).getD 0
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
              let A_m : RegionAbs := ⟨aid_m, [entry.1], mainVals entry.1, mainProjs entry.1,
                [aid_p], [], noPureShr⟩
              let srcTys := fd.mainOutDataTysAt entry.1
              let tgtTys := A_m.allOutSlotData.map Prod.snd
              ρ_out.getBack aid_p = some bp ∧
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] => ρ_out.getBack aid_m = some bm
          | _ => False := by
  intro As backs ρ_in ρ_out hlen_b hbind entry hentry
  have hnd_As : (As.map RegionAbs.absId).Nodup :=
    (buildNestedAbsList_nodup_absId fd.regions fd.nestedInnerRegions absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs hndR hsub hndNI hlenA hlenP hnd_ids
      pipeChildTys outerEdgeTys noPureShr).1
  let mkList : List RegionVar → List RegionAbs := fun rs =>
    rs.flatMap fun ρ =>
      let id_main := (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0
      if fd.nestedInnerRegions.contains ρ then
        let id_pipe := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0
        let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip fd.regions))
        [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
              waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
          { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
      else
        let outEdges := (fd.nestedInnerRegions.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r_in).map fun id_pipe =>
            (id_pipe, outerEdgeTys ρ r_in)
        [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
              waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure Eff)) (ρ_cur : SemEnv Eff),
      ((mkList rs).map RegionAbs.absId).Nodup →
      bs.length = rs.length + (rs.filter (fun r => fd.nestedInnerRegions.contains r)).length →
      bindCallBacksNestedAux fd rs (mkList rs) bs ρ_cur = some ρ_out →
      ∀ e ∈ pairRegionsWithNestedBacks rs fd.nestedInnerRegions bs,
        let aid_m := (lookupRegionAbsId? (absIds.zip fd.regions) e.1).getD 0
        let aid_p := (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) e.1).getD 0
        if e.2.1 then
          match e.2.2 with
          | [bp, bm] =>
              let A_m : RegionAbs := ⟨aid_m, [e.1], mainVals e.1, mainProjs e.1,
                [aid_p], [], noPureShr⟩
              let srcTys := fd.mainOutDataTysAt e.1
              let tgtTys := A_m.allOutSlotData.map Prod.snd
              ρ_out.getBack aid_p = some bp ∧
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match e.2.2 with
          | [bm] => ρ_out.getBack aid_m = some bm
          | _ => False := by
    intro rs
    induction rs with
    | nil => intro bs _ _ _ _ e he; cases he
    | cons r rs ih =>
      intro bs ρ_cur hnd_r hlen_r hbind_r e he
      by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
      · have hlen_ge : 2 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen_r; omega
        rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
        · simp at hlen_ge
        · simp at hlen_ge
        · simp only [mkList, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
            List.map_cons, List.nodup_cons] at hnd_r
          have hnd_p := hnd_r.1
          have hnd_m := hnd_r.2.1
          have hnd_tl := hnd_r.2.2
          dsimp only [bindCallBacksNestedAux, mkList] at hbind_r
          simp only [List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append] at hbind_r
          simp only [pairRegionsWithNestedBacks, hni, ↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he_tl
          · refine ⟨?_, ?_⟩
            · rw [getBack_bindCallBacksNestedAux_of_not_mem hbind_r
                (fun hm => hnd_p (List.mem_cons_of_mem _ hm))]
              have hne : (lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) r).getD 0 ≠
                  (lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0 :=
                fun heq => hnd_p (by simp [heq])
              simp [SemEnv.getBack, SemEnv.setBack, hne]
            · rw [getBack_bindCallBacksNestedAux_of_not_mem hbind_r hnd_m]
              simp [SemEnv.getBack, SemEnv.setBack]
          · refine ih rest _ hnd_tl ?_ hbind_r e he_tl
            simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen_r; omega
      · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        rcases bs with _ | ⟨bm, rest⟩
        · simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hlen_r
          omega
        · simp only [mkList, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.singleton_append, List.map_cons, List.nodup_cons] at hnd_r
          have hnd_m := hnd_r.1
          have hnd_tl := hnd_r.2
          dsimp only [bindCallBacksNestedAux, mkList] at hbind_r
          simp only [List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.singleton_append] at hbind_r
          simp only [pairRegionsWithNestedBacks, hnf, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he_tl
          · dsimp only
            rw [getBack_bindCallBacksNestedAux_of_not_mem hbind_r hnd_m]
            simp [SemEnv.getBack, SemEnv.setBack]
          · refine ih rest _ hnd_tl ?_ hbind_r e he_tl
            simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hlen_r; omega
  exact hgo fd.regions backs ρ_in hnd_As hlen_b hbind entry hentry

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_projs_eq_nil_of_canUnfoldShared {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs → τ.canUnfoldShared = Bool.true → projs = []
  | _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, .pair h₀ h₁, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [projInput_projs_eq_nil_of_canUnfoldShared h₀ hunf.1,
      projInput_projs_eq_nil_of_canUnfoldShared h₁ hunf.2]
  | _, _, _, _, .sumLeft _ _ _, hunf | _, _, _, _, .sumRight _ _ _, hunf => by
    simp [Ty.canUnfoldShared] at hunf
  | _, _, _, _, .shared _, _ | _, _, _, _, .sharedOpaque _ _ _ _ _, _ => rfl
  | _, _, _, _, .sharedNested _ hunf_in _ _ hinner, _ =>
    projInput_projs_eq_nil_of_canUnfoldShared hinner hunf_in
  | _, _, _, _, .mut _, hunf => by simp [Ty.canUnfoldShared] at hunf
  | _, τ_s, _, _, .symProj _ _ _ hhead _, hunf => by
    cases τ_s <;> simp_all [Ty.isSymProjHead, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInput_vals_clean {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      (∀ w ∈ vals, valAllSymBs w = [] ∧ (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
        (∀ ℓ, w.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, w.containsLoanMut ℓ = Bool.false)) ∧
      (∀ p ∈ projs, p.isPending = Bool.false → p.symId ∈ valAllSymBs v)
  | _, _, _, _, .ignore _ =>
      ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, .pair h₀ h₁ => by
    obtain ⟨hv₀, hp₀⟩ := projInput_vals_clean h₀
    obtain ⟨hv₁, hp₁⟩ := projInput_vals_clean h₁
    refine ⟨fun w hw => (List.mem_append.mp hw).elim (hv₀ w) (hv₁ w), fun p hp hnp => ?_⟩
    rcases List.mem_append.mp hp with hp' | hp'
    · exact List.mem_append_left _ (hp₀ p hp' hnp)
    · exact List.mem_append_right _ (hp₁ p hp' hnp)
  | _, _, _, _, .sumLeft h _ _ => by simpa [valAllSymBs] using projInput_vals_clean h
  | _, _, _, _, .sumRight h _ _ => by simpa [valAllSymBs] using projInput_vals_clean h
  | _, _, _, _, .shared _ =>
      ⟨fun w hw => (by
        simp only [List.mem_singleton] at hw; subst hw
        exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩),
       fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, .sharedOpaque _ _ _ _ _ =>
      ⟨fun w hw => (by
        split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        · cases hw),
       fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, .sharedNested _ hunf_in _ _ hinner => by
    obtain ⟨hv, _⟩ := projInput_vals_clean hinner
    have hp_nil := projInput_projs_eq_nil_of_canUnfoldShared hinner hunf_in
    refine ⟨fun w hw => ?_, fun p hp _ => by rw [hp_nil] at hp; cases hp⟩
    rcases List.mem_append.mp hw with hw_head | hw_in
    · split at hw_head
      · simp only [List.mem_singleton] at hw_head; subst hw_head
        exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      · cases hw_head
    · exact hv w hw_in
  | _, _, _, _, .mut _ =>
      ⟨fun w hw => (by
        simp only [List.mem_singleton] at hw; subst hw
        exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩),
       fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, .symProj _ _ _ _ _ =>
      ⟨fun _ h => False.elim (List.not_mem_nil h), fun p hp _ => (by
        simp only [List.mem_singleton] at hp; subst hp
        simp [AbsProj.symId, valAllSymBs])⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputNested_vals_clean {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      (∀ w ∈ dir ++ nest, valAllSymBs w = [] ∧ (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
        (∀ ℓ, w.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, w.containsLoanMut ℓ = Bool.false)) ∧
      (∀ p ∈ projs, p.isPending = Bool.false → p.symId ∈ valAllSymBs v) ∧
      (∀ p ∈ pipe, p.isPending = Bool.true)
  | _, _, _, _, _, _, _, .base h => by
    obtain ⟨hv, hp⟩ := projInput_vals_clean h
    exact ⟨fun w hw => by simp only [List.append_nil] at hw; exact hv w hw, hp,
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, _, _, _, .pair h₀ h₁ => by
    obtain ⟨hv₀, hp₀, hpi₀⟩ := projInputNested_vals_clean h₀
    obtain ⟨hv₁, hp₁, hpi₁⟩ := projInputNested_vals_clean h₁
    refine ⟨fun w hw => ?_, fun p hp hnp => ?_, fun p hp => ?_⟩
    · simp only [List.mem_append] at hw
      rcases hw with (h | h) | (h | h)
      · exact hv₀ w (List.mem_append_left _ h)
      · exact hv₁ w (List.mem_append_left _ h)
      · exact hv₀ w (List.mem_append_right _ h)
      · exact hv₁ w (List.mem_append_right _ h)
    · rcases List.mem_append.mp hp with hp' | hp'
      · exact List.mem_append_left _ (hp₀ p hp' hnp)
      · exact List.mem_append_right _ (hp₁ p hp' hnp)
    · exact (List.mem_append.mp hp).elim (hpi₀ p) (hpi₁ p)
  | _, _, _, _, _, _, _, .sumLeft h _ _ => by simpa [valAllSymBs] using projInputNested_vals_clean h
  | _, _, _, _, _, _, _, .sumRight h _ _ => by simpa [valAllSymBs] using projInputNested_vals_clean h
  | _, _, _, _, _, _, _, .mutNested _ _ _ h => by
    obtain ⟨hv, hp, hpi⟩ := projInputNested_vals_clean h
    refine ⟨fun w hw => ?_, fun p hpm hnp => ?_, fun p hpm => ?_⟩
    · rcases List.mem_append.mp hw with hw' | hw'
      · split at hw'
        · simp only [List.mem_singleton] at hw'; subst hw'
          exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        · cases hw'
      · split at hw'
        · cases hw'
        · exact hv w hw'
    · split at hpm
      · cases hpm
      · exact hp p hpm hnp
    · split at hpm
      · rcases List.mem_append.mp hpm with h1 | h2
        · simp only [List.mem_singleton] at h1; subst h1; rfl
        · exact hpi p h2
      · cases hpm
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _ =>
    ⟨fun _ h => False.elim (List.not_mem_nil h), fun p hp _ => (by
      simp only [List.mem_singleton] at hp; subst hp
      simp [AbsProj.symId, valAllSymBs]), fun _ h => False.elim (List.not_mem_nil h)⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputsNested_vals_clean {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      (∀ w ∈ dir ++ nest, valAllSymBs w = [] ∧ (∀ ℓ, w.findSharedLoan? ℓ = none) ∧
        (∀ ℓ, w.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, w.containsLoanMut ℓ = Bool.false)) ∧
      (∀ p ∈ projs, p.isPending = Bool.false → p.symId ∈ vs.flatMap valAllSymBs) ∧
      (∀ p ∈ pipe, p.isPending = Bool.true)
  | _, _, _, _, _, _, .nil =>
      ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, _, _, .cons hh ht => by
    obtain ⟨hv₀, hp₀, hpi₀⟩ := projInputNested_vals_clean hh
    obtain ⟨hv₁, hp₁, hpi₁⟩ := projInputsNested_vals_clean ht
    refine ⟨fun w hw => ?_, fun p hp hnp => ?_, fun p hp => ?_⟩
    · simp only [List.mem_append] at hw
      rcases hw with (h | h) | (h | h)
      · exact hv₀ w (List.mem_append_left _ h)
      · exact hv₁ w (List.mem_append_left _ h)
      · exact hv₀ w (List.mem_append_right _ h)
      · exact hv₁ w (List.mem_append_right _ h)
    · rcases List.mem_append.mp hp with hp' | hp'
      · exact List.mem_append_left _ (hp₀ p hp' hnp)
      · exact List.mem_append_right _ (hp₁ p hp' hnp)
    · exact (List.mem_append.mp hp).elim (hpi₀ p) (hpi₁ p)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem canUnfoldShared_hasTopRef_of_hasBorrows_nl :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.true → τ.hasTopRef = Bool.true
  | .bool, _, hb | .int, _, hb | .unit, _, hb => by simp [Ty.hasBorrows] at hb
  | .pair τ₀ τ₁, hunf, hb => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp only [Ty.hasBorrows, Bool.or_eq_true] at hb
    simp only [Ty.hasTopRef, Bool.or_eq_true]
    rcases hb with hb₀ | hb₁
    · exact .inl (canUnfoldShared_hasTopRef_of_hasBorrows_nl hunf.1 hb₀)
    · exact .inr (canUnfoldShared_hasTopRef_of_hasBorrows_nl hunf.2 hb₁)
  | .ref _ _, _, _ => rfl
  | .rawPtr _, hunf, _ | .refMut _ _, hunf, _ | .sum _ _, hunf, _
  | .unsafeCell _, hunf, _ | .adt _, hunf, _ => by simp [Ty.canUnfoldShared] at hunf

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutput_canUnfoldShared_valAllSymBs_base_nl {Ω : State}
    {regions : List RegionVar} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → τ.canUnfoldShared = Bool.true →
      valAllSymBs v = [] ∧ ∀ r ∈ regions, (A r).1.flatMap valAllSymBs = []
  | _, _, _, .symbolic _ _, _ => ⟨rfl, fun _ _ => rfl⟩
  | _, _, _, .pair h₀ h₁ _, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    obtain ⟨hv₀, ha₀⟩ := projOutput_canUnfoldShared_valAllSymBs_base_nl (regions := regions) h₀ hunf.1
    obtain ⟨hv₁, ha₁⟩ := projOutput_canUnfoldShared_valAllSymBs_base_nl (regions := regions) h₁ hunf.2
    refine ⟨by simp [valAllSymBs, hv₀, hv₁], fun r hr => ?_⟩
    simp [List.flatMap_append, ha₀ r hr, ha₁ r hr]
  | _, _, _, @ProjOutput.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ hnoTopRef, hunf => by
    dsimp only [Ty.canUnfoldShared] at hunf
    have hnb : τ₀.hasBorrows = Bool.false := by
      cases htb : τ₀.hasBorrows
      · rfl
      · rw [canUnfoldShared_hasTopRef_of_hasBorrows_nl hunf htb] at hnoTopRef; cases hnoTopRef
    refine ⟨rfl, fun r _ => ?_⟩
    dsimp only; split <;> simp [Val.mkSym, hnb, valAllSymBs]
  | _, _, _, @ProjOutput.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ hunf_in _ hinner _, _ => by
    obtain ⟨hv_in, ha_in⟩ := projOutput_canUnfoldShared_valAllSymBs_base_nl (regions := regions) hinner hunf_in
    refine ⟨rfl, fun r hr => ?_⟩
    dsimp only; rw [List.flatMap_append]
    have ha_head : (if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []).flatMap valAllSymBs = [] := by
      split <;> simp [valAllSymBs, hv_in]
    rw [ha_head, ha_in r hr]; rfl
  | _, _, _, .mut _ _ _, hunf => by simp [Ty.canUnfoldShared] at hunf
  | τ_s, _, _, .symProj _ _ _ hhead _, hunf => by
    cases τ_s <;> simp_all [Ty.isSymProjHead, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutput_canUnfoldShared_valAllSymBs_aux_nl {Ω : State}
    {regions : List RegionVar} {As : List RegionAbs} :
    ∀ (fuel : Nat) {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → τ.canUnfoldShared = Bool.true →
      (∀ r ∈ τ.allRegions, r ∈ regions) →
      (∀ r ∈ regions, ∀ ℓ w, .loanShr ℓ w ∈ (A r).1 →
        As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) →
      valAllSymBs (v.expandShrLoansAux As fuel) = []
  | 0, _, _, _, h, hunf, _, _ => by
    rw [Val.expandShrLoansAux_zero]
    exact (projOutput_canUnfoldShared_valAllSymBs_base_nl (regions := regions) h hunf).1
  | fuel + 1, _, _, _, .symbolic _ _, _, _, _ => by
    rw [Val.expandShrLoansAux_sym]; rfl
  | fuel + 1, _, _, _, .pair h₀ h₁ _, hunf, hregs, hfsl => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    rw [Val.expandShrLoansAux_pair, valAllSymBs,
      projOutput_canUnfoldShared_valAllSymBs_aux_nl (fuel + 1) h₀ hunf.1
        (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
        (fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_left _ hw)),
      projOutput_canUnfoldShared_valAllSymBs_aux_nl (fuel + 1) h₁ hunf.2
        (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
        (fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw))]
    rfl
  | fuel + 1, _, _, _, @ProjOutput.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ hnoTopRef, hunf, hregs, hfsl => by
    dsimp only [Ty.canUnfoldShared] at hunf
    have hnb : τ₀.hasBorrows = Bool.false := by
      cases htb : τ₀.hasBorrows
      · rfl
      · rw [canUnfoldShared_hasTopRef_of_hasBorrows_nl hunf htb] at hnoTopRef; cases hnoTopRef
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf := hfsl ρ₀ hρ₀ ℓ₀ (Val.mkSym σ τ₀) (by simp)
    rw [Val.expandShrLoansAux_borrowShr_of_some hf, Val.expandShrLoansAux_mkSym]
    simp [Val.mkSym, hnb, valAllSymBs]
  | fuel + 1, _, _, _, @ProjOutput.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ hunf_in _ hinner _, _, hregs, hfsl => by
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf := hfsl ρ₀ hρ₀ ℓ₀ v_in (by simp)
    rw [Val.expandShrLoansAux_borrowShr_of_some hf]
    exact projOutput_canUnfoldShared_valAllSymBs_aux_nl fuel hinner hunf_in
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw)
  | _, _, _, _, .mut _ _ _, hunf, _, _ => by simp [Ty.canUnfoldShared] at hunf
  | _, τ_s, _, _, .symProj _ _ _ hhead _, hunf, _, _ => by
    cases τ_s <;> simp_all [Ty.isSymProjHead, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutput_valAllSymBs_expandShrLoans_perm_nl {Ω : State}
    {regions : List RegionVar} {As : List RegionAbs} (hndR : regions.Nodup) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v_out A_out →
      (∀ r ∈ τ.allRegions, r ∈ regions) →
      (∀ r ∈ regions, ∀ ℓ w, .loanShr ℓ w ∈ (A_out r).1 →
        As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) →
      (valAllSymBs (v_out.expandShrLoans As)).Perm
        (valAllSymBs v_out ++ regions.flatMap fun r => (A_out r).1.flatMap valAllSymBs)
  | _, _, _, .symbolic _ _, _, _ => by
    rw [Val.expandShrLoans_sym]; simp [valAllSymBs]
  | _, _, _, .symProj _ _ _ _ _, _, _ => by
    rw [Val.expandShrLoans_symB]; simp only [valAllSymBs]
    rw [List.flatMap_eq_nil_iff.mpr fun _ _ => List.flatMap_eq_nil_iff.mpr fun _ hw => by
      split at hw <;> simp at hw, List.append_nil]
  | _, _, _, .«mut» _ _ _, _, _ => by
    rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_sym]; simp only [valAllSymBs]
    rw [List.flatMap_eq_nil_iff.mpr (fun r _ => by split <;> simp [valAllSymBs]), List.append_nil]
  | _, _, _, @ProjOutput.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ _, hregs, hfsl => by
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) = some (Val.mkSym σ τ₀) :=
      hfsl ρ₀ hρ₀ ℓ₀ _ (by simp)
    have hflat_eq : ∀ (rs : List RegionVar), rs.Nodup → ρ₀ ∈ rs →
        (rs.flatMap fun r => (if r == ρ₀ then [Val.loanShr ℓ₀ (Val.mkSym σ τ₀)] else []).flatMap valAllSymBs) =
          valAllSymBs (Val.mkSym σ τ₀) := by
      intro rs hnd_rs hmem_rs
      induction rs with
      | nil => cases hmem_rs
      | cons r rs ih =>
        rw [List.nodup_cons] at hnd_rs
        rw [List.flatMap_cons]
        rcases List.mem_cons.mp hmem_rs with rfl | hrs
        · have hnil : (rs.flatMap fun r' =>
              (if r' == ρ₀ then [Val.loanShr ℓ₀ (Val.mkSym σ τ₀)] else []).flatMap valAllSymBs) = [] :=
            List.flatMap_eq_nil_iff.mpr fun r' hr' => by
              have hne : r' ≠ ρ₀ := fun (h : r' = ρ₀) => hnd_rs.1 (h ▸ hr')
              simp [beq_false_of_ne hne]
          simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hnil, valAllSymBs]
        · have hne : r ≠ ρ₀ := fun h => hnd_rs.1 (h ▸ hrs)
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]
          exact ih hnd_rs.2 hrs
    rw [Val.expandShrLoans_borrowShr_of_some hf, Val.expandShrLoansAux_mkSym]
    simp only [hflat_eq regions hndR hρ₀, valAllSymBs, List.nil_append]
    exact List.Perm.refl _
  | _, _, _, @ProjOutput.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ hunf _ hinner _, hregs, hfsl => by
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf := hfsl ρ₀ hρ₀ ℓ₀ v_in (by simp)
    have hlhs : valAllSymBs ((Val.borrowShr ℓ₀ τ₀).expandShrLoans As) = [] := by
      rw [Val.expandShrLoans_borrowShr_of_some hf]
      exact projOutput_canUnfoldShared_valAllSymBs_aux_nl (absListLoanShrCount As) hinner hunf
        (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
        fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw)
    have hbase := projOutput_canUnfoldShared_valAllSymBs_base_nl (regions := regions) hinner hunf
    have hrhs : (regions.flatMap fun r =>
        ((if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []) ++ (A_in r).1).flatMap valAllSymBs) = [] :=
      List.flatMap_eq_nil_iff.mpr fun r hr => by
        rw [List.flatMap_append]
        have hh : (if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []).flatMap valAllSymBs = [] := by
          split <;> simp [valAllSymBs, hbase.1]
        rw [hh, hbase.2 r hr]; rfl
    rw [hlhs, valAllSymBs, hrhs, List.nil_append]
  | _, _, _, @ProjOutput.pair _ _ _ _ _ A₀ A₁ h₀ h₁ _, hregs, hfsl => by
    have h0 := projOutput_valAllSymBs_expandShrLoans_perm_nl hndR h₀
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_left _ hw)
    have h1 := projOutput_valAllSymBs_expandShrLoans_perm_nl hndR h₁
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw)
    rw [Val.expandShrLoans_pair]; simp only [valAllSymBs]
    have hcat : (regions.flatMap fun r => ((A₀ r).1 ++ (A₁ r).1).flatMap valAllSymBs).Perm
        ((regions.flatMap fun r => (A₀ r).1.flatMap valAllSymBs) ++
         (regions.flatMap fun r => (A₁ r).1.flatMap valAllSymBs)) := by
      clear h0 h1 hregs hfsl hndR
      induction regions with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons]
        rw [List.flatMap_append]
        refine (List.Perm.append .rfl ih).trans ?_
        exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
    exact ((h0.append h1).trans (List.perm_iff_count.mpr fun a => by
      simp only [List.count_append]; omega)).trans (List.Perm.append .rfl hcat.symm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutputNested_valAllSymBs_expandShrLoans_perm {Ω : State}
    {regions : List RegionVar} {As : List RegionAbs} (hndR : regions.Nodup) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj},
      ProjOutputNested Ω τ v_out A_out P_out →
      (∀ r ∈ τ.allRegions, r ∈ regions) →
      (∀ r ∈ regions, ∀ ℓ w, .loanShr ℓ w ∈ (A_out r).1 →
        As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) →
      (valAllSymBs (v_out.expandShrLoans As)).Perm
        (valAllSymBs v_out ++ regions.flatMap fun r => (A_out r).1.flatMap valAllSymBs)
  | _, _, _, _, .base h, hregs, hfsl =>
      projOutput_valAllSymBs_expandShrLoans_perm_nl hndR h hregs hfsl
  | _, _, _, _, .refMutNested _ _ _ _ _ _, _, _ => by
    rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_symB]; simp only [valAllSymBs]
    rw [List.flatMap_eq_nil_iff.mpr (fun r _ => by split <;> simp [valAllSymBs]), List.append_nil]
  | _, _, _, _, @ProjOutputNested.pair _ _ _ _ _ A₀ A₁ _ _ h₀ h₁ _, hregs, hfsl => by
    have h0 := projOutputNested_valAllSymBs_expandShrLoans_perm hndR h₀
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_left _ hw)
    have h1 := projOutputNested_valAllSymBs_expandShrLoans_perm hndR h₁
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw)
    rw [Val.expandShrLoans_pair]; simp only [valAllSymBs]
    have hcat : (regions.flatMap fun r => ((A₀ r).1 ++ (A₁ r).1).flatMap valAllSymBs).Perm
        ((regions.flatMap fun r => (A₀ r).1.flatMap valAllSymBs) ++
         (regions.flatMap fun r => (A₁ r).1.flatMap valAllSymBs)) := by
      clear h0 h1 hregs hfsl hndR
      induction regions with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons]
        rw [List.flatMap_append]
        refine (List.Perm.append .rfl ih).trans ?_
        exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
    exact ((h0.append h1).trans (List.perm_iff_count.mpr fun a => by
      simp only [List.count_append]; omega)).trans (List.Perm.append .rfl hcat.symm)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nodup_eq_of_mem_map {α β : Type} (f : α → β) {xs : List α}
    (hnd : (xs.map f).Nodup) {x₁ x₂ : α} (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs) (heq : f x₁ = f x₂) :
    x₁ = x₂ := by
  induction xs with
  | nil => cases hx₁
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx₁ with rfl | h1 <;> rcases List.mem_cons.mp hx₂ with rfl | h2
    · rfl
    · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem h2))
    · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem h1))
    · exact ih hnd.2 h1 h2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem findSome?_eq_some_of_mem_unique {α β : Type} (f : α → Option β) {xs : List α}
    {x₀ : α} {y : β} (hx₀ : x₀ ∈ xs) (hf₀ : f x₀ = some y)
    (huniq : ∀ x ∈ xs, f x = none ∨ f x = some y) :
    xs.findSome? f = some y := by
  induction xs with
  | nil => cases hx₀
  | cons a xs ih =>
    simp only [List.findSome?_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hx_tail
    · rw [hf₀]
    · cases hfa : f a with
      | none => exact ih hx_tail fun x hx => huniq x (List.mem_cons_of_mem _ hx)
      | some z =>
        rcases huniq a List.mem_cons_self with hn | hs
        · rw [hn] at hfa; cases hfa
        · rw [hfa] at hs; exact hs

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem findSharedLoanVal?_pushAbsList_main {Ω_n : State}
    {regions : List RegionVar} {As : List RegionAbs}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {shrs : List RetShrLeafN} {muts : List RetMutLeafN}
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (he_reg : ∀ e ∈ shrs, e.ρ ∈ regions)
    (hshrs_nd : (shrs.map RetShrLeafN.ℓ_out).Nodup)
    (hin_clean : ∀ r ∈ regions, ∀ w ∈ (A_in r).1, ∀ ℓ, w.findSharedLoan? ℓ = none)
    (he_vin_no_lshr : ∀ e ∈ shrs, ∀ ℓ, e.v_in.findSharedLoan? ℓ = none)
    (hout_mem : ∀ r w, w ∈ (A_out r).1 ↔
      (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out e.v_in) ∨
      (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ))
    (hAs_mem : ∀ e ∈ shrs, ∃ A ∈ As, A.vals = (A_in e.ρ).1 ++ (A_out e.ρ).1)
    (hAs_shape : ∀ A ∈ As, A.vals = [] ∨ ∃ r ∈ regions, A.vals = (A_in r).1 ++ (A_out r).1) :
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in) ∧
    (∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some e.v_in) ∧
    (∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out →
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ) := by
  have hpush_fsl : ∀ ℓ, (Ω_n.pushAbsList As).findSharedLoanVal? ℓ =
      (Ω_n.findSharedLoanVal? ℓ <|> As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ))) := by
    intro ℓ
    simp only [State.findSharedLoanVal?, State.pushAbsList, List.findSome?_append,
      HOrElse.hOrElse, OrElse.orElse]
    cases (Iris.Std.FiniteMap.toList (M := StateF) Ω_n.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) <;>
    cases Ω_n.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) <;> rfl
  have hout_char : ∀ r ℓ w, w ∈ (A_out r).1 →
      w.findSharedLoan? ℓ = none ∨ ∃ e ∈ shrs, e.ρ = r ∧ e.ℓ_out = ℓ ∧ w.findSharedLoan? ℓ = some e.v_in := by
    intro r ℓ w hw
    rcases (hout_mem r w).mp hw with ⟨e, he, rfl, rfl⟩ | ⟨m, _, rfl, rfl⟩
    · by_cases hℓ : e.ℓ_out = ℓ
      · subst hℓ; exact .inr ⟨e, he, rfl, rfl, by simp [Val.findSharedLoan?]⟩
      · exact .inl (by simp [Val.findSharedLoan?, beq_false_of_ne hℓ, he_vin_no_lshr e he ℓ])
    · exact .inl rfl
  have hA_char : ∀ A ∈ As, ∀ ℓ, A.vals.findSome? (Val.findSharedLoan? ℓ) = none ∨
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ A.vals.findSome? (Val.findSharedLoan? ℓ) = some e.v_in := by
    intro A hA ℓ
    rcases hAs_shape A hA with hnil | ⟨r, hr, hvals⟩
    · left; simp [hnil]
    · rw [hvals, List.findSome?_append]
      have h1 : (A_in r).1.findSome? (Val.findSharedLoan? ℓ) = none :=
        List.findSome?_eq_none_iff.mpr fun w hw => hin_clean r hr w hw ℓ
      rw [h1, Option.none_or]
      cases hf : (A_out r).1.findSome? (Val.findSharedLoan? ℓ) with
      | none => exact .inl rfl
      | some u =>
        obtain ⟨w, hw, hfw⟩ := List.exists_of_findSome?_eq_some hf
        rcases hout_char r ℓ w hw with hn | ⟨e, he, _, hℓ, hfw'⟩
        · rw [hn] at hfw; cases hfw
        · exact .inr ⟨e, he, hℓ, by rw [← hfw, hfw']⟩
  have hnot_mem : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none := fun ℓ hnot =>
    List.findSome?_eq_none_iff.mpr fun A hA => by
      rcases hA_char A hA ℓ with h | ⟨e, he, rfl, _⟩
      · exact h
      · exact absurd (List.mem_map_of_mem he) hnot
  have hmem : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in := fun e he => by
    obtain ⟨A₀, hA₀, hvals₀⟩ := hAs_mem e he
    have hw₀ : Val.loanShr e.ℓ_out e.v_in ∈ (A_out e.ρ).1 :=
      (hout_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    have h1 : (A_in e.ρ).1.findSome? (Val.findSharedLoan? e.ℓ_out) = none :=
      List.findSome?_eq_none_iff.mpr fun w hw => hin_clean e.ρ (he_reg e he) w hw e.ℓ_out
    have hfA₀ : A₀.vals.findSome? (Val.findSharedLoan? e.ℓ_out) = some e.v_in := by
      rw [hvals₀, List.findSome?_append, h1, Option.none_or]
      refine findSome?_eq_some_of_mem_unique _ hw₀ (by simp [Val.findSharedLoan?]) fun w hw => ?_
      rcases hout_char e.ρ e.ℓ_out w hw with hn | ⟨e', he', _, hℓ, hfw⟩
      · exact .inl hn
      · have heq := nodup_eq_of_mem_map RetShrLeafN.ℓ_out hshrs_nd he' he hℓ
        subst heq; exact .inr hfw
    refine findSome?_eq_some_of_mem_unique _ hA₀ hfA₀ fun A hA => ?_
    rcases hA_char A hA e.ℓ_out with hn | ⟨e', he', hℓ, hfa⟩
    · exact .inl hn
    · have heq := nodup_eq_of_mem_map RetShrLeafN.ℓ_out hshrs_nd he' he hℓ
      subst heq; exact .inr hfa
  refine ⟨hmem, fun e he => ?_, fun ℓ hnot => ?_⟩
  · have hnone_n : Ω_n.findSharedLoanVal? e.ℓ_out = none := by
      cases hf : Ω_n.findSharedLoanVal? e.ℓ_out with
      | none => rfl
      | some u => exact False.elim (he_fl e he (containsLoan_of_findSharedLoanVal? hf (.inl rfl)))
    rw [hpush_fsl, hnone_n, hmem e he]; rfl
  · rw [hpush_fsl, hnot_mem ℓ hnot]
    cases Ω_n.findSharedLoanVal? ℓ <;> rfl

end NestedCallTopHelpers

/-! ## Section 2: Post-Call Installation (`call_flat_in_nested_post_assign` & `call_nested_post_assign`) -/

section NestedCallPostAssign

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem val_containsLoan_false_of_isPlainVal_nl {ℓ : Loan} :
    ∀ {v : Val}, v.isPlainVal = Bool.true → v.containsLoan ℓ = Bool.false
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsLoan, val_containsLoan_false_of_isPlainVal_nl h.1,
      val_containsLoan_false_of_isPlainVal_nl h.2]
  | .left v _, h => val_containsLoan_false_of_isPlainVal_nl (v := v) h
  | .right v _, h => val_containsLoan_false_of_isPlainVal_nl (v := v) h
  | .symB _ _, h | .bot _, h | .ignored _, h | .loanMut _ _, h | .loanShr _ _, h
  | .borrowMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h => by simp [Val.isPlainVal] at h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wellTypedArg_containsLoan_false_of_hasNoBorrows_nl {Ω : State} {regions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {ℓ : Loan},
      WellTypedArg Ω regions v τ → v.hasNoBorrows = Bool.true → v.containsLoan ℓ = Bool.false
  | _, _, _, .symbolic _ hp _ _, _ => val_containsLoan_false_of_isPlainVal_nl hp
  | _, _, _, .pair h₀ h₁, hnb => by
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at hnb
    simp [Val.containsLoan, wellTypedArg_containsLoan_false_of_hasNoBorrows_nl h₀ hnb.1,
      wellTypedArg_containsLoan_false_of_hasNoBorrows_nl h₁ hnb.2]
  | _, _, _, .sumLeft hinner _, hnb => by
    simpa [Val.containsLoan] using wellTypedArg_containsLoan_false_of_hasNoBorrows_nl hinner hnb
  | _, _, _, .sumRight hinner _, hnb => by
    simpa [Val.containsLoan] using wellTypedArg_containsLoan_false_of_hasNoBorrows_nl hinner hnb
  | _, _, _, .shared .., hnb => by simp [Val.hasNoBorrows] at hnb
  | _, _, _, .sharedOpaque .., hnb => by simp [Val.hasNoBorrows] at hnb
  | _, _, _, .sharedNested .., hnb => by simp [Val.hasNoBorrows] at hnb
  | _, _, _, .«mut» .., hnb => by simp [Val.hasNoBorrows] at hnb

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wellTypedArgNested_containsLoan_false_of_hasNoBorrows_nl {Ω : State} {regions : List RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {ℓ : Loan},
      WellTypedArgNested Ω regions allowAny v τ → v.hasNoBorrows = Bool.true →
      v.containsLoan ℓ = Bool.false
  | _, _, _, _, .base hwt, hnb => wellTypedArg_containsLoan_false_of_hasNoBorrows_nl hwt hnb
  | _, _, _, _, .pair h₀ h₁, hnb => by
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at hnb
    simp [Val.containsLoan, wellTypedArgNested_containsLoan_false_of_hasNoBorrows_nl h₀ hnb.1,
      wellTypedArgNested_containsLoan_false_of_hasNoBorrows_nl h₁ hnb.2]
  | _, _, _, _, .sumLeft hinner _, hnb => by
    simpa [Val.containsLoan] using wellTypedArgNested_containsLoan_false_of_hasNoBorrows_nl hinner hnb
  | _, _, _, _, .sumRight hinner _, hnb => by
    simpa [Val.containsLoan] using wellTypedArgNested_containsLoan_false_of_hasNoBorrows_nl hinner hnb
  | _, _, _, _, .mutNested .., hnb => by simp [Val.hasNoBorrows] at hnb

theorem getVar_bindValSyms_anon_nl (v : Val) (dv : DataVal) (ρ : SemEnv Eff) (u : Unnamed) :
    (SemEnv.bindValSyms v dv ρ).getVar (.anon u) = ρ.getVar (.anon u) := by
  have hdata : ∀ {v : Val} {dv : DataVal} {vars : DataEnv},
      (bindValSymsData v dv vars).lookup? (.anon u) = vars.lookup? (.anon u) := by
    intro v
    induction v with
    | sym σ _ | symB σ _ =>
      intro dv vars; simp [bindValSymsData, DataEnv.lookup?_set]
    | pair v₀ v₁ ih₀ ih₁ =>
      intro dv vars; cases dv <;> simp only [bindValSymsData] <;> rw [ih₁, ih₀]
    | left v _ ih =>
      intro dv vars; cases dv <;> simp only [bindValSymsData] <;> exact ih
    | right v _ ih =>
      intro dv vars; cases dv <;> simp only [bindValSymsData] <;> exact ih
    | borrowMut _ v ih | loanShr _ v ih =>
      intro dv vars; exact ih
    | lit _ | rawPtr _ _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
      intro dv vars; rfl
  exact hdata

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wellTypedArg_projInputNested_containsLoan_nl {Ω : State} {regions : List RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {ℓ : Loan},
      WellTypedArg Ω regions v τ → v.containsLoan ℓ = Bool.true →
      Ω.containsLoan ℓ ∨
      (∃ r ∈ regions, τ.containsRegion r = Bool.true ∧ ∀ dir nest projs pipe,
        ProjInputNested Ω r allowAny v τ dir nest projs pipe →
        ∃ w ∈ (dir ++ nest).flatMap Val.flattenProjInput, w.containsLoan ℓ = Bool.true) := by
  intro allowAny v τ ℓ hw
  induction hw with
  | symbolic _ hp _ _ =>
    intro hc; rw [val_containsLoan_false_of_isPlainVal_nl hp] at hc; cases hc
  | symProj _ _ _ _ _ _ =>
    intro hc; cases hc
  | pair _ _ ih₀ ih₁ =>
    intro hc
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · rcases ih₀ hc₀ with hΩ | ⟨r, hr, hreg₀, h0⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₀], fun dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | base hpi_b =>
          cases hpi_b with
          | ignore hno => simp [Ty.containsRegion, hreg₀] at hno
          | pair hp₀ _ =>
            obtain ⟨w, hw, hwc⟩ := h0 _ _ _ _ (.base hp₀)
            exact ⟨w, by
              simp only [List.append_nil, List.flatMap_append, List.mem_append] at hw ⊢
              exact .inl hw, hwc⟩
        | pair hp₀ _ =>
          obtain ⟨w, hw, hwc⟩ := h0 _ _ _ _ hp₀
          refine ⟨w, ?_, hwc⟩
          simp only [List.flatMap_append, List.mem_append] at hw ⊢
          rcases hw with h_d | h_n
          · exact .inl (.inl h_d)
          · exact .inr (.inl h_n)
    · rcases ih₁ hc₁ with hΩ | ⟨r, hr, hreg₁, h1⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₁], fun dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | base hpi_b =>
          cases hpi_b with
          | ignore hno => simp [Ty.containsRegion, hreg₁] at hno
          | pair _ hp₁ =>
            obtain ⟨w, hw, hwc⟩ := h1 _ _ _ _ (.base hp₁)
            exact ⟨w, by
              simp only [List.append_nil, List.flatMap_append, List.mem_append] at hw ⊢
              exact .inr hw, hwc⟩
        | pair _ hp₁ =>
          obtain ⟨w, hw, hwc⟩ := h1 _ _ _ _ hp₁
          refine ⟨w, ?_, hwc⟩
          simp only [List.flatMap_append, List.mem_append] at hw ⊢
          rcases hw with h_d | h_n
          · exact .inl (.inr h_d)
          · exact .inr (.inr h_n)
  | sumLeft _ _ ih =>
    intro hc
    rcases ih hc with hΩ | ⟨r, hr, hreg₀, h0⟩
    · exact .inl hΩ
    · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₀], fun dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | base hpi_b =>
        cases hpi_b with
        | ignore hno => simp [Ty.containsRegion, hreg₀] at hno
        | sumLeft hp₀ _ _ => exact h0 _ _ _ _ (.base hp₀)
      | sumLeft hp₀ _ _ => exact h0 _ _ _ _ hp₀
  | sumRight _ _ ih =>
    intro hc
    rcases ih hc with hΩ | ⟨r, hr, hreg₁, h1⟩
    · exact .inl hΩ
    · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₁], fun dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | base hpi_b =>
        cases hpi_b with
        | ignore hno => simp [Ty.containsRegion, hreg₁] at hno
        | sumRight hp₁ _ _ => exact h1 _ _ _ _ (.base hp₁)
      | sumRight hp₁ _ _ => exact h1 _ _ _ _ hp₁
  | @shared ℓ' ρ τ_in _ _ hmem _ _ _ _ _ =>
    intro hc
    simp only [Val.containsLoan] at hc
    refine .inr ⟨ρ, hmem, by simp [Ty.containsRegion], fun dir nest projs pipe hpi => ?_⟩
    cases hpi with
    | base hpi_b =>
      cases hpi_b with
      | ignore hno => simp [Ty.containsRegion] at hno
      | shared _ | sharedOpaque _ _ _ _ _ =>
        exact ⟨.borrowShr ℓ' τ_in, by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc]⟩
      | sharedNested _ _ _ _ _ =>
        exact ⟨.borrowShr ℓ' τ_in, by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc]⟩
  | @sharedOpaque ℓ' ρ τ_b τ_in _ _ _ hmem _ _ _ _ _ _ _ =>
    intro hc
    simp only [Val.containsLoan] at hc
    refine .inr ⟨ρ, hmem, by simp [Ty.containsRegion], fun dir nest projs pipe hpi => ?_⟩
    cases hpi with
    | base hpi_b =>
      cases hpi_b with
      | ignore hno => simp [Ty.containsRegion] at hno
      | shared _ =>
        exact ⟨.borrowShr ℓ' τ_b, by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc]⟩
      | sharedOpaque _ _ _ _ _ | sharedNested _ _ _ _ _ =>
        exact ⟨.borrowShr ℓ' τ_in, by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc]⟩
  | @sharedNested ℓ' ρ τ_b τ_in _ _ hmem _ _ _ _ _ _ =>
    intro hc
    simp only [Val.containsLoan] at hc
    refine .inr ⟨ρ, hmem, by simp [Ty.containsRegion], fun dir nest projs pipe hpi => ?_⟩
    cases hpi with
    | base hpi_b =>
      cases hpi_b with
      | ignore hno => simp [Ty.containsRegion] at hno
      | shared _ =>
        exact ⟨.borrowShr ℓ' τ_b, by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc]⟩
      | sharedOpaque _ _ _ _ _ | sharedNested _ _ _ _ _ =>
        exact ⟨.borrowShr ℓ' τ_in, by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc]⟩
  | @«mut» ℓ' _ ρ τ_in hmem _ hp _ _ =>
    intro hc
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc_ℓ | hc_v
    · refine .inr ⟨ρ, hmem, by simp [Ty.containsRegion], fun dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | base hpi_b =>
        cases hpi_b with
        | ignore hno => simp [Ty.containsRegion] at hno
        | «mut» _ =>
          exact ⟨.borrowMut ℓ' (.ignored τ_in), by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc_ℓ]⟩
      | mutNested _ _ _ _ =>
        exact ⟨.borrowMut ℓ' (.ignored τ_in), by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc_ℓ]⟩
    · rw [val_containsLoan_false_of_isPlainVal_nl hp] at hc_v; cases hc_v
  | @staticShared ℓ' _ h_loan v_shr _ _ hloan _ _ _ _ =>
    intro hc
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    exact .inl (State.containsLoan_of_containsLoanShr
      ((State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr]))))
  | @staticMut ℓ' v₀ τ_m A _ hA _ hloan hp _ _ _ =>
    intro hc
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc_v
    · refine .inl (.inr ⟨A, hA, ?_⟩)
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨.loanMut ℓ τ_m, hloan, by simp [Val.containsLoan]⟩
    · rw [val_containsLoan_false_of_isPlainVal_nl hp] at hc_v; cases hc_v

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wellTypedArgNested_projInput_containsLoan_nl {Ω : State} {regions : List RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {ℓ : Loan},
      WellTypedArgNested Ω regions allowAny v τ → v.containsLoan ℓ = Bool.true →
      Ω.containsLoan ℓ ∨
      (∃ r ∈ regions, τ.containsRegion r = Bool.true ∧ ∀ dir nest projs pipe,
        ProjInputNested Ω r allowAny v τ dir nest projs pipe →
        ∃ w ∈ (dir ++ nest).flatMap Val.flattenProjInput, w.containsLoan ℓ = Bool.true)
  | _, _, _, _, .base hwt, hc => wellTypedArg_projInputNested_containsLoan_nl hwt hc
  | _, _, _, _, .symProjInner _ _ _ _ _ _, hc => by cases hc
  | _, _, _, _, .pair h₀ h₁, hc => by
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · rcases wellTypedArgNested_projInput_containsLoan_nl h₀ hc₀ with hΩ | ⟨r, hr, hreg₀, hfn⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₀], fun dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | base hpi_b =>
          cases hpi_b with
          | ignore hno => simp [Ty.containsRegion, hreg₀] at hno
          | pair hp₀ _ =>
            obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ (.base hp₀)
            exact ⟨w, by
              simp only [List.append_nil, List.flatMap_append, List.mem_append] at hw ⊢
              exact .inl hw, hwc⟩
        | pair hp₀ _ =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ hp₀
          refine ⟨w, ?_, hwc⟩
          simp only [List.flatMap_append, List.mem_append] at hw ⊢
          rcases hw with h_d | h_n
          · exact .inl (.inl h_d)
          · exact .inr (.inl h_n)
    · rcases wellTypedArgNested_projInput_containsLoan_nl h₁ hc₁ with hΩ | ⟨r, hr, hreg₁, hfn⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₁], fun dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | base hpi_b =>
          cases hpi_b with
          | ignore hno => simp [Ty.containsRegion, hreg₁] at hno
          | pair _ hp₁ =>
            obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ (.base hp₁)
            exact ⟨w, by
              simp only [List.append_nil, List.flatMap_append, List.mem_append] at hw ⊢
              exact .inr hw, hwc⟩
        | pair _ hp₁ =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ hp₁
          refine ⟨w, ?_, hwc⟩
          simp only [List.flatMap_append, List.mem_append] at hw ⊢
          rcases hw with h_d | h_n
          · exact .inl (.inr h_d)
          · exact .inr (.inr h_n)
  | _, _, _, _, .sumLeft h₀ _, hc => by
    rcases wellTypedArgNested_projInput_containsLoan_nl h₀ hc with hΩ | ⟨r, hr, hreg₀, hfn⟩
    · exact .inl hΩ
    · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₀], fun dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | base hpi_b =>
        cases hpi_b with
        | ignore hno => simp [Ty.containsRegion, hreg₀] at hno
        | sumLeft hp₀ _ _ => exact hfn _ _ _ _ (.base hp₀)
      | sumLeft hp₀ _ _ => exact hfn _ _ _ _ hp₀
  | _, _, _, _, .sumRight h₁ _, hc => by
    rcases wellTypedArgNested_projInput_containsLoan_nl h₁ hc with hΩ | ⟨r, hr, hreg₁, hfn⟩
    · exact .inl hΩ
    · refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg₁], fun dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | base hpi_b =>
        cases hpi_b with
        | ignore hno => simp [Ty.containsRegion, hreg₁] at hno
        | sumRight hp₁ _ _ => exact hfn _ _ _ _ (.base hp₁)
      | sumRight hp₁ _ _ => exact hfn _ _ _ _ hp₁
  | _, _, _, _, @WellTypedArgNested.mutNested _ _ _ ℓ' v_in ρ' τ_in hmem hbor hflat hnoSelf hinner, hc => by
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc_ℓ | hc_v
    · refine .inr ⟨ρ', hmem, by simp [Ty.containsRegion], fun dir nest projs pipe hpi => ?_⟩
      cases hpi with
      | base hpi_b =>
        cases hpi_b with
        | ignore hno => simp [Ty.containsRegion] at hno
        | «mut» _ =>
          exact ⟨.borrowMut ℓ' (.ignored τ_in), by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc_ℓ]⟩
      | mutNested _ _ _ _ =>
        exact ⟨.borrowMut ℓ' (.ignored τ_in), by simp [Val.flattenProjInput], by simp [Val.containsLoan, hc_ℓ]⟩
    · rcases wellTypedArgNested_projInput_containsLoan_nl hinner hc_v with hΩ | ⟨r, hr, hreg_in, hfn⟩
      · exact .inl hΩ
      · have hne : r ≠ ρ' := fun heq => by subst heq; rw [hnoSelf] at hreg_in; cases hreg_in
        refine .inr ⟨r, hr, by simp [Ty.containsRegion, hreg_in], fun dir nest projs pipe hpi => ?_⟩
        cases hpi with
        | base hpi_b =>
          cases hpi_b with
          | ignore hno => simp [Ty.containsRegion, hreg_in] at hno
          | «mut» hnb =>
            rw [wellTypedArgNested_containsLoan_false_of_hasNoBorrows_nl hinner hnb] at hc_v; cases hc_v
        | mutNested _ _ _ hp_in =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ hp_in
          refine ⟨w, ?_, hwc⟩
          simpa [beq_false_of_ne hne] using hw

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wellTypedArgsNested_projInputs_containsLoan_nl {Ω : State}
    {regions : List RegionVar} :
    ∀ {vs : List Val} {τs : List Ty},
      WellTypedArgsNested Ω regions vs τs →
      ∀ {v : Val}, v ∈ vs → ∀ {ℓ : Loan}, v.containsLoan ℓ = Bool.true →
        Ω.containsLoan ℓ ∨
        (∃ r ∈ regions, ∀ dir nest projs pipe,
          ProjInputsNested Ω r vs τs dir nest projs pipe →
          ∃ w ∈ (dir ++ nest).flatMap Val.flattenProjInput, w.containsLoan ℓ = Bool.true)
  | _, _, .nil, _, hv, _, _ => by cases hv
  | _ :: _, _ :: _, .cons hwt htl, v, hv, ℓ, hc => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · rcases wellTypedArgNested_projInput_containsLoan_nl hwt hc with hΩ | ⟨r, hr, _, hfn⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, fun dir nest projs pipe hps => ?_⟩
        cases hps with | cons hp₀ _ =>
          obtain ⟨w, hw, hwc⟩ := hfn _ _ _ _ hp₀
          refine ⟨w, ?_, hwc⟩
          simp only [List.flatMap_append, List.mem_append] at hw ⊢
          rcases hw with h_d | h_n
          · exact .inl (.inl h_d)
          · exact .inr (.inl h_n)
    · rcases wellTypedArgsNested_projInputs_containsLoan_nl htl hv' hc with hΩ | ⟨r, hr, hrest⟩
      · exact .inl hΩ
      · refine .inr ⟨r, hr, fun dir nest projs pipe hps => ?_⟩
        cases hps with | cons _ hp_tl =>
          obtain ⟨w, hw, hwc⟩ := hrest _ _ _ _ hp_tl
          refine ⟨w, ?_, hwc⟩
          simp only [List.flatMap_append, List.mem_append] at hw ⊢
          rcases hw with h_d | h_n
          · exact .inl (.inr h_d)
          · exact .inr (.inr h_n)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem callSymbolic_L_ext_dom_final_nl {Ω₀ Ω_n Ω_abs Ω' : State}
    {args : List Operand} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {dest : Place} {h : Hole} {u : Unnamed}
    {L_ext : Loan → Option LLBC.Loan}
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hAs_cov : ∀ v ∈ argVals, ∀ ℓ, v.containsLoan ℓ = Bool.true →
      Ω_n.containsLoan ℓ ∨ ∃ A ∈ As, ∃ w ∈ A.vals, w.containsLoan ℓ = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ) :
    ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω'.set (.unnamed u) v_p).containsLoan ℓ := by
  intro ℓ ℓ_pl hLe
  have hor : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val},
      EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_a.containsLoan ℓ →
        Ω_b.containsLoan ℓ ∨ ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
    intro _ _ _ _ ha hc₀; induction ha with
    | nil _ => exact .inl hc₀
    | cons hop _ ih =>
      exact (evalOp_containsLoan_sub_nl hop hc₀).elim
        (fun h₁ => (ih h₁).imp id fun ⟨v', hm', hc⟩ => ⟨v', .tail _ hm', hc⟩)
        (fun hv => .inr ⟨_, .head _, hv⟩)
  have hc_abs : Ω_abs.containsLoan ℓ := by
    rw [habs]
    rcases hor hargs (hL_ext_dom0 ℓ ℓ_pl hLe) with hn | ⟨v, hv, hvc⟩
    · exact hn.imp id fun ⟨A, hA, hc⟩ => ⟨A, List.mem_append_left _ hA, hc⟩
    · rcases hAs_cov v hv ℓ hvc with hn | ⟨A, hA, w, hw, hwc⟩
      · exact hn.imp id fun ⟨A, hA, hc⟩ => ⟨A, List.mem_append_left _ hA, hc⟩
      · refine .inr ⟨A, List.mem_append_right _ hA, ?_⟩
        simp only [RegionAbs.containsLoan, Bool.or_eq_true, RegionAbs.containsValsLoan, List.any_eq_true]
        exact .inl ⟨w, hw, hwc⟩
  have hf := resolvePlace_owned_hole_facts hres (by decide)
  have hroot_id : Hole.ofRoot h.root = .id (.var dest.rootVar) := by rw [hf.1]; rfl
  obtain ⟨v_root, hv_root⟩ := ResolvePlace.rootVar_lookup_isSome hres
  have hv_look : v_root.lookup (holeToValHole h) = some v_p := by
    have hl := hlook
    rw [State.lookup_eq_root_valLookup, hroot_id] at hl
    change (Ω_abs.get? (.var dest.rootVar)).bind (·.lookup (holeToValHole h)) = some v_p at hl
    rw [hv_root] at hl; exact hl
  have hlook_root : Ω_abs.lookup (Hole.ofRoot h.root) = some v_root := by
    rw [hroot_id]; exact hv_root
  obtain ⟨w_root, hw_upd, hupd_root⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
  have hΩ'_eq : Ω' = Ω_abs.set (.var dest.rootVar) w_root := by
    rw [hroot_id] at hupd_root
    simp only [State.update, State.set, Option.some.injEq] at hupd_root
    exact hupd_root.symm
  rw [hΩ'_eq]
  rcases hc_abs with ⟨id', val', hg', hval_c⟩ | ⟨A, hA, hAs⟩
  · by_cases hvar : id' = .var dest.rootVar
    · subst hvar; rw [hv_root] at hg'; cases hg'
      rcases val_containsLoan_update_or_top hv_look hw_upd (fun hh => .inr hh) hval_c with hw_c | hp_c
      · have hne : Ident.var dest.rootVar ≠ .unnamed u := fun hh => by cases hh
        exact .inl ⟨.var dest.rootVar, w_root, by rw [State.set_ne _ _ hne, State.set_self], hw_c⟩
      · exact .inl ⟨.unnamed u, v_p, State.set_self _ _ _, hp_c⟩
    · have hu : id' ≠ .unnamed u := fun heq => by
        subst heq
        have hnone : (Ω_abs.set (.var dest.rootVar) w_root) (.unnamed u) = none := hΩ'_eq ▸ hfresh
        rw [State.set_ne _ _ (fun hh => by cases hh)] at hnone
        change Ω_abs.get? (.unnamed u) = none at hnone
        rw [hnone] at hg'; cases hg'
      exact .inl ⟨id', val', by rw [State.set_ne _ _ hu, State.set_ne _ _ hvar]; exact hg', hval_c⟩
  · refine .inr ⟨A, ?_, hAs⟩
    simpa [State.set_abs] using hA

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutput_sizeof_eq {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → v.sizeof = τ.sizeof
  | _, _, _, .symbolic _ _ => rfl
  | _, _, _, .«mut» _ _ _ => rfl
  | _, _, _, .shared _ _ _ _ _ => rfl
  | _, _, _, .sharedUnfold _ _ _ _ _ => rfl
  | _, _, _, .symProj _ _ _ _ _ => rfl
  | _, _, _, .pair h₀ h₁ _ => by simp [Val.sizeof, Ty.sizeof, projOutput_sizeof_eq h₀, projOutput_sizeof_eq h₁]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutputNested_sizeof_eq {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputNested Ω τ v A P → v.sizeof = τ.sizeof
  | _, _, _, _, .base h => projOutput_sizeof_eq h
  | _, _, _, _, .refMutNested _ _ _ _ _ _ => rfl
  | _, _, _, _, .pair h₀ h₁ _ => by
    simp [Val.sizeof, Ty.sizeof, projOutputNested_sizeof_eq h₀, projOutputNested_sizeof_eq h₁]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutputNested_valLiveAgree_nl {Ω : State} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
      {v_llbc : LLBC.Val} {dv : DataVal},
      ProjOutputNested Ω τ v_out A_out P_out →
      TyMatchesLLBC τ v_llbc dv →
      ValLiveAgreeData v_out dv dv
  | _, _, _, _, _, dv, .base (.symbolic _ _), _ => .sym _ _ dv
  | _, _, _, _, _, dv, .base (.«mut» _ _ _), _ => .borrowMut _ (.sym _ _ dv)
  | _, _, _, _, _, dv, .base (.symProj _ _ _ _ _), _ => .symB _ _ dv
  | _, _, _, _, _, dv, .base (.shared _ _ _ _ _), _ => .borrowShr _ _ dv
  | _, _, _, _, _, dv, .base (.sharedUnfold _ _ _ _ _), _ => .borrowShr _ _ dv
  | _, _, _, _, _, dv, .base (.pair h₀ h₁ _), htm => by
    obtain ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    exact .pair (projOutputNested_valLiveAgree_nl (.base h₀) hm₀)
      (projOutputNested_valLiveAgree_nl (.base h₁) hm₁)
  | _, _, _, _, _, dv, .refMutNested _ _ _ _ _ _, _ => .borrowMut _ (.symB _ _ dv)
  | _, _, _, _, _, dv, .pair h₀ h₁ _, htm => by
    obtain ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    exact .pair (projOutputNested_valLiveAgree_nl h₀ hm₀) (projOutputNested_valLiveAgree_nl h₁ hm₁)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valContainsSym_of_valContainsSymWithTy_nl {w : Val} {σ : SymId} {τ : Ty} :
    valContainsSymWithTy w σ τ = Bool.true → w.containsSym σ = Bool.true := by
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    intro h; cases h
  | sym σ' τ' | symB σ' τ' =>
    intro h; simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.containsSym, h.1]
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [valContainsSymWithTy, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; exact ih h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatch_valContainsSymWithTy_nl {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ_e : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal} {σ : SymId} {τ : Ty},
      RetUnfoldedValMatch syms shrs τ_e v u_pl hv →
      valContainsSymWithTy v σ τ = Bool.true →
      ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ
  | _, _, _, _, _, _, .sym _ _ hm _ _, hc => by
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    exact ⟨s, hs, heq.1.trans hc.1, heq.2.1.trans hc.2⟩
  | _, _, _, _, _, _, .pair h₀ h₁, hc => by
    simp only [valContainsSymWithTy, Bool.or_eq_true] at hc
    exact hc.elim (retUnfoldedValMatch_valContainsSymWithTy_nl h₀)
      (retUnfoldedValMatch_valContainsSymWithTy_nl h₁)
  | _, _, _, _, _, _, .borrowShr _, hc => by cases hc

theorem callSymbolic_shrs_sym_nl {retTy : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {As : List RegionAbs} {ρ_backs ρ_abs : SemEnv Eff}
    (hb : RetOutBundleNested retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hfsl_mem : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in)
    (hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs) :
    ∀ s ∈ syms, ρ_abs.getVar (.sym s.σ) = some s.hv ∧ DataValHasTy s.hv (eraseTyData s.τ) := by
  have hbind := (hb.bind_syms As ρ_backs.vars hfsl_mem).1
  intro s hs
  have hget : ρ_abs.getVar (.sym s.σ) = some s.hv := by
    rw [hρ_abs_eq]; simp only [SemEnv.getVar, SemEnv.bindValSyms]
    exact hbind s hs
  exact ⟨hget, hb.sym_ty s hs⟩

theorem callSymbolic_abs_sym_wf_nl {Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {As : List RegionAbs}
    {A_in A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_out v_p : Val} {u : Unnamed} {dest : Place} {h : Hole} {retTy : Ty}
    {v_ret_llbc : LLBC.Val} {hv_ret hv_upd : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {ρ_n ρ_backs ρ_abs : SemEnv Eff}
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω_abs.update h v_out = some Ω')
    (habs_n_wf : ∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_n.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (hρ_abs_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hb : RetOutBundleNested retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hA_in_clean : ∀ r ∈ regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false)
    (hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨
      ∃ r ∈ regions, A.vals = (A_in r).1 ++ (A_out r).1)
    (hfsl_mem : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in)
    (hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs) :
    ∀ σ τ, (∃ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, (ρ_abs.setVar (.prog dest.rootVar) hv_upd).getVar (.sym σ) = some hv ∧
        DataValHasTy hv (eraseTyData τ) := by
  have hno_sym_mkSym : ∀ {σ' : SymId} {τ' : Ty} {σ : SymId} {τ : Ty},
      valContainsSymWithTy (Val.mkSym σ' τ') σ τ = Bool.true → σ = σ' ∧ τ = τ' := by
    intro σ' τ' σ τ hc
    have hm : Val.mkSym σ' τ' = if τ'.hasBorrows = Bool.true then .symB σ' τ' else .sym σ' τ' := rfl
    rw [hm] at hc
    cases hbor : τ'.hasBorrows
    · simp only [hbor, Bool.false_eq_true, ↓reduceIte, valContainsSymWithTy, Bool.and_eq_true,
        beq_iff_eq] at hc
      exact ⟨hc.1.symm, hc.2.symm⟩
    · simp only [hbor, ↓reduceIte, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1.symm, hc.2.symm⟩
  have hsyms_sym := callSymbolic_shrs_sym_nl hb hfsl_mem hρ_abs_eq
  have hout_val_sym : ∀ {r : RegionVar} {w : Val} {σ : SymId} {τ : Ty},
      w ∈ (A_out r).1 → valContainsSymWithTy w σ τ = Bool.true →
      ∃ hv, (ρ_abs.setVar (.prog dest.rootVar) hv_upd).getVar (.sym σ) = some hv ∧
        DataValHasTy hv (eraseTyData τ) := by
    intro r w σ τ hw_out hc
    rcases (hb.out_mem r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · have hsm := hb.shr_match e he
      cases hu : e.isUnfolded
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
        have hvin : e.v_in = Val.mkSym e.σ e.τ := hsm.1
        have hhc : valContainsSymWithTy (Val.mkSym e.σ e.τ) σ τ = Bool.true := hvin ▸ hc
        obtain ⟨rfl, rfl⟩ := hno_sym_mkSym hhc
        obtain ⟨s, hs, heqs⟩ := List.mem_map.mp hsm.2.2.2.2.1
        simp only [Prod.mk.injEq] at heqs
        obtain ⟨hget, hty⟩ := hsyms_sym s hs
        rw [heqs.1] at hget
        rw [heqs.2.1] at hty
        exact ⟨s.hv, by simpa [SemEnv.getVar, SemEnv.setVar] using hget, hty⟩
      · simp only [hu, ↓reduceIte] at hsm
        obtain ⟨s, hs, rfl, rfl⟩ := retUnfoldedValMatch_valContainsSymWithTy_nl hsm.2.2.2.2 hc
        obtain ⟨hget, hty⟩ := hsyms_sym s hs
        exact ⟨s.hv, by simpa [SemEnv.getVar, SemEnv.setVar] using hget, hty⟩
    · cases hc
  intro σ τ ⟨A, hA, w, hw, hc⟩
  rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs] at hA
  change A ∈ Ω_n.abs ++ As at hA
  rcases List.mem_append.mp hA with hA_n | hA_As
  · have hcs := valContainsSym_of_valContainsSymWithTy_nl hc
    have hnf_n : ¬ Ω_n.FreshSym σ := fun hf => hf (.inr ⟨A, hA_n, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨w, hw, hcs⟩⟩)
    obtain ⟨hv, hρ_n, hty⟩ := habs_n_wf σ τ ⟨A, hA_n, w, hw, hc⟩
    exact ⟨hv, by simpa [SemEnv.getVar, SemEnv.setVar] using (hρ_abs_nf σ hnf_n).trans hρ_n, hty⟩
  · rcases hAs_shape A hA_As with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
    · rw [hnil] at hw; cases hw
    · rw [hvals] at hw; exact hout_val_sym hw hc
    · rw [hvals] at hw
      rcases List.mem_append.mp hw with hw_in | hw_out
      · rw [hA_in_clean r hr w hw_in σ τ] at hc; cases hc
      · exact hout_val_sym hw_out hc

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem val_countLoanShr_eq_zero_of_noLoanShr_nl {ℓ : Loan} :
    ∀ {v : Val}, valHasNoLoanShr v = Bool.true → v.countLoanShr ℓ = 0
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ | .symB _ _, _ | .bot _, _ | .ignored _, _
  | .borrowShr _ _, _ | .borrowRes _ _, _ | .loanMut _ _, _ => rfl
  | .loanShr _ _, h => by simp [valHasNoLoanShr] at h
  | .pair v₀ v₁, h => by
    simp only [valHasNoLoanShr, Bool.and_eq_true] at h
    simp [Val.countLoanShr, val_countLoanShr_eq_zero_of_noLoanShr_nl h.1,
      val_countLoanShr_eq_zero_of_noLoanShr_nl h.2]
  | .left v _, h => val_countLoanShr_eq_zero_of_noLoanShr_nl (v := v) h
  | .right v _, h => val_countLoanShr_eq_zero_of_noLoanShr_nl (v := v) h
  | .borrowMut _ v, h => val_countLoanShr_eq_zero_of_noLoanShr_nl (v := v) h

def branchPostSingleNested {R : Type} (CtxWF : NestedResCtx GF → Prop)
    (γt : LLBC.ThreadId) (E : CoPset) (bMap : Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx) (S_sym_ext : SymCtx)
    (Ω_fin : State) (k : ContITree Eff R)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : R → IProp GF) (w : PL.Iris.RtVal) : IProp GF :=
  iprop((⌜w = .eff .abort⌝ ∗ Φ_fail.onAbort) ∨
    ∃ (ρ' : SemEnv Eff) (ctx' : NestedResCtx GF),
      ⌜w = .unit ∧ NestedReorgBaseWF Ω_fin ρ' ∧ CtxWF ctx'⌝ ∗
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_fin ρ' S_sym_ext ∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Ψ)

theorem call_post_assign_core
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {ctx ctx' : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool' : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ_n ρ_abs ρ_backs : SemEnv Eff}
    {dest : Place} {h : Hole} {u : Unnamed} {v_out v_p : Val}
    {regions : List RegionVar}
    {As : List RegionAbs}
    {A_in A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {retTy : Ty} {v_ret_llbc : LLBC.Val} {vs_ret : PL.PLVal} {hv_ret dv_p : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {newEdges : List (HandoffEdge GF)}
    {R : Type} {k : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF}
    (CtxWF : NestedResCtx GF → Prop) (hCtxWF' : CtxWF ctx')
    (henv : EnvMatchesBMap bMap env)
    (hstep_n : EnvStepRel Ω₀ Ω_n)
    (hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_n.getVar (.prog x))
    (hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_n.getVar (.anon u'))
    (hρ_backs_back_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_n.getBack A.absId)
    (hρ_peek_dest : v_p.isBot = Bool.false →
      ρ_n.getVar (.anon u) = some dv_p ∧
      ∃ hv_r, ρ_n.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some dv_p)
    (habs_n_wf : ∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_n.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hret_llbc_wf : v_ret_llbc.isLLBC = Bool.true ∧ v_ret_llbc.hasOuterLoan = Bool.false ∧
      v_ret_llbc.sizeof = retTy.sizeof ∧ vs_ret.length = retTy.sizeof)
    (htm_ret : TyMatchesLLBC retTy v_ret_llbc hv_ret)
    (hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p))
    (hΩ_fin : PartialStateWF (Ω'.set (.unnamed u) v_p))
    (hu_fin : (Ω'.set (.unnamed u) v_p).UniqueLoanShr)
    (hclean_fin : (Ω'.set (.unnamed u) v_p).LoanShrClean)
    (hebor_fin : (Ω'.set (.unnamed u) v_p).EnvBorrowsHaveLoan)
    (hsbor_fin : (Ω'.set (.unnamed u) v_p).SharedLoansBorrowsHaveLoan)
    (hproj_fin : StateProjWF (Ω'.set (.unnamed u) v_p))
    (hwaits_fin : (Ω'.set (.unnamed u) v_p).WaitsOnWF)
    (hpend_fin : (Ω'.set (.unnamed u) v_p).PendingProjWF)
    (hslot_fin : (Ω'.set (.unnamed u) v_p).PendingProjSlotWF)
    (habs_nr_fin : ∀ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hstatic_fin : (Ω'.set (.unnamed u) v_p).StaticRegionsWF)
    (hL_ext_dom_fin : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω'.set (.unnamed u) v_p).containsLoan ℓ)
    (hout : ProjOutputNested Ω_n retTy v_out A_out P_out)
    (hb : RetOutBundleNested retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hA_in_clean : ∀ r ∈ regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false)
    (hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨
      ∃ r ∈ regions, A.vals = (A_in r).1 ++ (A_out r).1)
    (hL_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ)
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out → S' ℓ = S ℓ)
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafN.σ → S_sym' σ = S_sym σ)
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hctx_old : ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId))
    (hdag_As : ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers)
    (hΩ_waits : Ω_n.WaitsOnWF)
    (hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As, C.waitsOn.contains A.absId = Bool.false)
    (hnewEdges_wf : HandoffEdgesWF (Ω_n.pushAbsList As) newEdges)
    (hnewEdges_fresh : ∀ e ∈ newEdges,
      e.prodId ∉ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∉ Ω_n.abs.map RegionAbs.absId)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hsymBs_nd : (symBs.map RetSymBLeafN.σ).Nodup)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafN.σ))
    (hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)))
    (hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId)
    (hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId)
    (hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ))
    (hfold_As : foldAbsFrac As fracsOut' = shrFoldNested inShrs)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hin_shr : ∀ x ∈ inShrs, Ω_n.containsLoanShr x.2.1)
    (hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafN.ℓ_out)
    (hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false)
    (hfsl_mem : ∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some e.v_in)
    (hfsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafN.ℓ_out →
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ)
    (hshrs_nd : (shrs.map RetShrLeafN.ℓ_out).Nodup)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ)
    (hL_ext_not_shrs : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafN.ℓ_out)
    (h_exp_fresh : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ)
    (h_exp_bind : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in)
    (hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs) :
    let f_ret := shrFoldNested ((shrs.filter RetShrLeafN.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))
    OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
        (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) -∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, (if e.isInRet then e.q.half else e.q).toShrFrac, e.u_pl)) -∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeafN.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      OwnValFrac γt L' S' ρ_abs.vars f_ret v_out v_ret_llbc hv_ret S_sym' -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs)
        Ψ -∗
      LLBC.Iris.LWP γt
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
        (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_fail Ψ w) := by
  intro f_ret
  let f_half := shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl))
  iintro Hint Habs_As Hraw_half Hraw_sb Hown_ret Hvf_ret Hwp_k
  have hsym_eq : ∀ σ, Ω_n.containsSym σ → ρ_abs.getVar (.sym σ) = ρ_n.getVar (.sym σ) := by
    intro σ hc
    have hnot : (v_out.expandShrLoans As).containsSym σ = Bool.false := by
      cases hcs : (v_out.expandShrLoans As).containsSym σ with
      | false => rfl
      | true => exact False.elim (h_exp_fresh σ hcs hc)
    rw [hρ_abs_eq, getVar_bindValSyms_sym_of_containsSym_false _ _ _ hnot, hρ_backs_sym]
  have hid_eq : ∀ id v, Ω_n.get? id = some v → v.isBot = Bool.false →
      ρ_abs.getVar (identKey id) = ρ_n.getVar (identKey id) := by
    intro id _ _ _
    cases id with
    | var x => dsimp only [identKey]; rw [hρ_abs_eq, getVar_bindValSyms_prog, hρ_backs_prog]
    | unnamed u' =>
      dsimp only [identKey]
      rw [hρ_abs_eq, getVar_bindValSyms_anon_nl]
      exact hρ_backs_anon u'
  have hback_eq : ∀ A ∈ Ω_n.abs, ρ_abs.getBack A.absId = ρ_n.getBack A.absId := fun A hA => by
    rw [hρ_abs_eq]; exact hρ_backs_back_old A hA
  have hsyms_sym := callSymbolic_shrs_sym_nl hb h_exp_bind hρ_abs_eq
  have he_sym_full : ∀ e ∈ shrs,
      if e.isUnfolded then
        RetUnfoldedValMatch syms shrs e.τ e.v_in e.u_pl e.hv
      else
        e.v_in = Val.mkSym e.σ e.τ ∧ ρ_abs.getVar (.sym e.σ) = some e.hv ∧
          (if e.τ.hasBorrows = Bool.true then
            SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
              ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
          else ShrPlainValTy e.τ e.u_pl e.hv) ∧ e.u_pl.sizeof = e.τ.sizeof := fun e he => by
    have hsm := hb.shr_match e he
    cases hu : e.isUnfolded
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm ⊢
      obtain ⟨s, hs, heqs⟩ := List.mem_map.mp hsm.2.2.2.2.1
      simp only [Prod.mk.injEq] at heqs
      have hget : ρ_abs.getVar (.sym e.σ) = some e.hv := by
        rw [← heqs.1, ← heqs.2.2]; exact (hsyms_sym s hs).1
      exact ⟨hsm.1, hget, hsm.2.2.2.2.2, hsm.2.2.2.1⟩
    · simp only [hu, ↓reduceIte] at hsm ⊢; exact hsm.2.2.2.2
  icases OwnIntermNested.pushAbsList_nested (inSymBs := inSymBs) (syms := syms)
      (fun σ hnf => hsym_eq σ (Classical.not_not.mp hnf)) hid_eq hback_eq hL_old hS_old hS_sym_not
      hL_shrs hS_shrs hS_sym_sb hctx_old hdag_As hΩ_waits hAs_no_wait_old hnewEdges_wf hnewEdges_fresh hAs_nd hAs_fresh hsymBs_nd hsymBs_fresh
      hval_exp_perm hval_split_perm hAs_projs_some hreq_old hout_old hreq_new hfold_As
      he_fl hin_shr hAs_ls_iff hL_ext_not_As hfsl_mem hfsl_not (fun s hs => (hsyms_sym s hs).1) he_sym_full hshrs_nd
      hS_not hL_ext_not hL_ext_not_shrs $$ Hint Habs_As Hraw_half Hraw_sb with
    ⟨Hsb_out, Hint_abs⟩
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hf := resolvePlace_owned_hole_facts hres (by decide)
  have hroot_id : Hole.ofRoot h.root = .id (.var dest.rootVar) := by rw [hf.1]; rfl
  obtain ⟨v_root, hv_root_abs⟩ := ResolvePlace.rootVar_lookup_isSome hres
  have hv_root_n : Ω_n.get? (.var dest.rootVar) = some v_root := by
    rw [habs] at hv_root_abs; exact hv_root_abs
  have hv_look : v_root.lookup (holeToValHole h) = some v_p := by
    have hl := hlook
    rw [State.lookup_eq_root_valLookup, hroot_id] at hl
    change (Ω_abs.get? (.var dest.rootVar)).bind (·.lookup (holeToValHole h)) = some v_p at hl
    rw [hv_root_abs] at hl; exact hl
  have hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
    have hns := ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
    rw [toLLBCValHole_insideSharedValue, holeToValHole_insideSharedValue]
    exact hns
  have hlook_root : Ω_abs.lookup (Hole.ofRoot h.root) = some v_root := by
    rw [hroot_id]; exact hv_root_abs
  obtain ⟨w_root, hw_upd, hupd_root⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
  have hΩ'_eq : Ω' = Ω_abs.set (.var dest.rootVar) w_root := by
    rw [hroot_id] at hupd_root
    simp only [State.update, State.set, Option.some.injEq] at hupd_root
    exact hupd_root.symm
  have hupd_abs : Ω_abs.update h v_out = some (Ω_abs.set (.var dest.rootVar) w_root) := hΩ'_eq ▸ hupd
  have hu_abs_none : Ω_abs.get? (.unnamed u) = none := by
    have h1 : (Ω_abs.set (.var dest.rootVar) w_root) (.unnamed u) = none := hΩ'_eq ▸ hfresh
    rw [State.set_ne _ _ (fun hh => by cases hh)] at h1
    exact h1
  have hu_fin_none : (Ω_abs.set (.var dest.rootVar) w_root).get? (.unnamed u) = none := hΩ'_eq ▸ hfresh
  have ⟨hv_nosh, hv_lmut⟩ := ProjOutputNested.valHasNoLoanShr_and_noLoanMut_nl hout
  have huniq_abs : Ω_abs.UniqueLoanShr := fun ℓ => by
    have hv_out0 : v_out.countLoanShr ℓ = 0 := val_countLoanShr_eq_zero_of_noLoanShr_nl hv_nosh
    obtain ⟨hf_b, _⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ)
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    obtain ⟨id₀, v₀, v₀', hv₀_g, hΩ'_set, _, hbal⟩ := hf_b hnotAbs
    have hid₀_ne_u : id₀ ≠ .unnamed u := fun heq => by
      subst heq
      have hu_n' : (Ω_abs.set (.unnamed u) v₀') (.unnamed u) = none := hΩ'_set ▸ hfresh
      rw [State.set_self] at hu_n'; cases hu_n'
    have hfin_u : (Ω'.set (.unnamed u) v_p).get? (.unnamed u) = some v_p := State.set_self _ _ _
    have hfin_id₀ : (Ω'.set (.unnamed u) v_p).get? id₀ = some v₀' := by
      rw [State.set_ne _ _ hid₀_ne_u, hΩ'_set, State.set_self]
    have hget_other : ∀ id' v', id' ≠ id₀ → Ω_abs.get? id' = some v' →
        (Ω'.set (.unnamed u) v_p).get? id' = some v' := by
      intro id' v' hne hg'
      have hu' : id' ≠ .unnamed u := fun heq => by subst heq; rw [hu_abs_none] at hg'; cases hg'
      rw [State.set_ne _ _ hu', hΩ'_set, State.set_ne _ _ hne]
      exact hg'
    rcases hu_fin ℓ with ⟨hcnt, hpair, habs_f, hcross⟩
    have hcnt0 := hcnt _ _ hfin_id₀
    have hcntu := hcnt _ _ hfin_u
    have hle_sum : v₀'.countLoanShr ℓ + v_p.countLoanShr ℓ ≤ 1 := by
      by_cases hp0 : v₀'.countLoanShr ℓ = 0
      · omega
      · have hpz := hpair id₀ (.unnamed u) v₀' v_p hid₀_ne_u hfin_id₀ hfin_u (by omega)
        omega
    have hv₀_eq : v₀.countLoanShr ℓ = v₀'.countLoanShr ℓ + v_p.countLoanShr ℓ := by omega
    have habs_eq : (Ω'.set (.unnamed u) v_p).abs = Ω_abs.abs := by
      rw [State.set_abs, hΩ'_set, State.set_abs]
    refine ⟨fun id' v hg => ?_, fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ => ?_, habs_eq ▸ habs_f, ?_⟩
    · by_cases heq : id' = id₀
      · subst heq; rw [hv₀_g] at hg; injection hg with hv; subst hv; omega
      · exact hcnt id' v (hget_other id' v heq hg)
    · by_cases heq₁ : id₁ = id₀
      · rw [heq₁, hv₀_g] at h₁; injection h₁ with hv₁; subst hv₁
        have h₂' := hget_other id₂ v₂ (Ne.symm (heq₁ ▸ hne)) h₂
        have hid₂_ne_u : id₂ ≠ .unnamed u := fun heq => by subst heq; rw [hu_abs_none] at h₂; cases h₂
        by_cases hp_v' : v₀'.countLoanShr ℓ = 0
        · have hp_p : 1 ≤ v_p.countLoanShr ℓ := by omega
          have := hpair (.unnamed u) id₂ v_p v₂ (Ne.symm hid₂_ne_u) hfin_u h₂' hp_p
          omega
        · have := hpair id₀ id₂ v₀' v₂ (heq₁ ▸ hne) hfin_id₀ h₂' (by omega)
          omega
      · have h₁' := hget_other id₁ v₁ heq₁ h₁
        by_cases heq₂ : id₂ = id₀
        · rw [heq₂, hv₀_g] at h₂; injection h₂ with hv₂; subst hv₂
          have h10 : 1 ≤ v₁.countLoanShr ℓ := hp₁
          have h₂a := hpair id₁ id₀ v₁ v₀' (heq₂ ▸ hne) h₁' hfin_id₀ h10
          have hid₁_ne_u : id₁ ≠ .unnamed u := fun heq => by subst heq; rw [hu_abs_none] at h₁; cases h₁
          have h₂b := hpair id₁ (.unnamed u) v₁ v_p hid₁_ne_u h₁' hfin_u h10
          omega
        · exact hpair id₁ id₂ v₁ v₂ hne h₁' (hget_other id₂ v₂ heq₂ h₂) hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      have ha' : 1 ≤ absSumCnt (Val.countLoanShr ℓ) (Ω'.set (.unnamed u) v_p).abs := habs_eq ▸ ha
      by_cases heq : id' = id₀
      · rw [heq, hv₀_g] at hg; injection hg with hv; subst hv
        by_cases hp' : 1 ≤ v₀'.countLoanShr ℓ
        · exact hcross ⟨⟨id₀, v₀', hfin_id₀, hp'⟩, ha'⟩
        · exact hcross ⟨⟨.unnamed u, v_p, hfin_u, by omega⟩, ha'⟩
      · exact hcross ⟨⟨id', v, hget_other id' v heq hg, hp⟩, ha'⟩
  irevert Hint_abs; rw [← habs]; iintro Hint_abs
  icases OwnIntermNested.move_root_to_unnamed_ag hv_root_abs hu_abs_none $$ Hint_abs with
    ⟨Hid_root, Hclose_ag⟩
  ihave Hid_root' : (∃ bi v_llbc_root hv_root,
      ⌜bMap dest.rootVar = some bi ∧
        (v_root.isBot = Bool.false → ρ_abs.vars.lookup? (.prog dest.rootVar) = some hv_root)⌝ ∗
      (LLBC.Iris.RtLoc.block bi ↦llbc[γt]{Iris.DFrac.own 1} v_llbc_root) ∗
      OwnValLoanFrac γt L' S' ρ_abs.vars (fracsEnv' (.var dest.rootVar)) (loanFracsEnv (.var dest.rootVar))
        v_root v_llbc_root hv_root S_sym') $$ [Hid_root]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexact Hid_root
  icases Hid_root' with ⟨%bi, %v_llbc_root, %hv_root, ⟨%hb_bi, %hρ_root_abs⟩, Hpt, Hvlf⟩
  have hρ_tr_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_abs.vars.lookup? (.prog x) := fun x => by
    change ρ_backs.getVar (.prog x) = ρ_abs.getVar (.prog x)
    rw [hρ_abs_eq, getVar_bindValSyms_prog]
  have hρ_tr_sym : ∀ σ, Ω_n.containsSym σ →
      ρ_backs.getVar (.sym σ) = ρ_abs.vars.lookup? (.sym σ) := fun σ hc => by
    change ρ_backs.getVar (.sym σ) = ρ_abs.getVar (.sym σ)
    rw [hρ_abs_eq, getVar_bindValSyms_sym_of_containsSym_false _ _ _ (by
      cases hcs : (v_out.expandShrLoans As).containsSym σ with
      | false => rfl
      | true => exact False.elim (h_exp_fresh σ hcs hc))]
  ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hvlf
  obtain ⟨hv_root', hhu_upd, hwp_upd⟩ := callSymbolic_translate_upd_nl (hv_ret := hv_ret)
    hstep_n (habs ▸ hres) hv_root_n hv_look hm_root (fun hnb => hρ_root_abs hnb)
    hρ_tr_prog hρ_tr_sym h_exp_fresh
  have hag_ret : ValLiveAgreeData (v_out.expandShrLoans As) hv_ret hv_ret := by
    refine projOutputNested_expandShrLoans_valLiveAgree_nl As (syms := syms) h_exp_bind (fun e he => ?_) hout htm_ret
      fun r ℓ w hw => ?_
    · have hsm := hb.shr_match e he
      cases hu : e.isUnfolded
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm ⊢; exact hsm.1
      · simp only [hu, ↓reduceIte] at hsm ⊢; exact hsm.2.2.2.2
    · rcases (hb.out_mem r _).mp hw with ⟨e, he, _, heq⟩ | ⟨m, _, _, heq⟩
      · cases heq; exact ⟨e, he, rfl, rfl⟩
      · cases heq
  have hcall_eq := callRunContITree_eq Ω₀ dest As v_out k ρ_backs ρ_backs
    hag_ret (fun _ => rfl) (fun _ => rfl) hwp_upd
  rw [hcall_eq]
  let ρ_final := ρ_abs.setVar (.prog dest.rootVar) hv_root'
  have hhu_p : v_p.isBot = Bool.false → dataValLookup? hv_root (holeToValHole h) = some dv_p := by
    intro hnb
    obtain ⟨_, hv_r, hρ_r, hlu⟩ := hρ_peek_dest hnb
    have hv_r_nb : v_root.isBot = Bool.false := by
      cases hv_k : v_root with
      | bot _ =>
        cases hvh : holeToValHole h with
        | here =>
          rw [hv_k, hvh] at hv_look
          simp only [Val.lookup, Option.some.injEq] at hv_look
          subst hv_look; cases hnb
        | step vh' δ => rw [hv_k, hvh, val_lookup_bot_step_none] at hv_look; cases hv_look
      | _ => rfl
    have hρ_a : ρ_abs.getVar (.prog dest.rootVar) = some hv_root := hρ_root_abs hv_r_nb
    have hρ_a' : ρ_abs.getVar (.prog dest.rootVar) = some hv_r := by
      rw [hρ_abs_eq, getVar_bindValSyms_prog, hρ_backs_prog, hρ_r]
    rw [hρ_a'] at hρ_a; cases hρ_a; exact hlu
  have hret_sz_dest : v_ret_llbc.sizeof = dest.ty.sizeof ∧ vs_ret.length = dest.ty.sizeof := by
    have hsz_eq : retTy.sizeof = dest.ty.sizeof := (projOutputNested_sizeof_eq hout).symm.trans hsize_v
    exact ⟨hret_llbc_wf.2.2.1.trans hsz_eq, hret_llbc_wf.2.2.2.trans hsz_eq⟩
  iapply LLBC.Iris.ltwp_to_lwp
  imod (LLBC.Iris.llbcThread_pack_anon_ownVal hret_llbc_wf.1) $$ Hown_ret with
    ⟨%u_ret, #Hvc_ret, Hanon_ret⟩
  ihave Hpost : (∀ (uMap' : Unnamed → Option LLBC.Unnamed)
        (fracsEnv' loanFracsEnv' : Ident → FracMap),
      OwnStateNested γt E L' S' S_sym' uMap' bMap ctx' fracsEnv' loanFracsEnv' fracsReq' fracsOut'
          (FracMap.add f_half f_pool') qTargets (dedupLoansN (ls_pool ++ shrs.map RetShrLeafN.ℓ_out))
          L_ext S_ext ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p) ρ_final -∗
        branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_fail Ψ .unit) $$ [Hwp_k]
  · iintro %uMap' %fracsEnv'' %loanFracsEnv' Hown_fin
    have hρ_final_abs_sym : ∀ σ τ,
        (∃ A ∈ ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p).abs,
          ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
        ∃ hv, ρ_final.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
      intro σ τ ⟨A, hA, w, hw, hc⟩
      exact callSymbolic_abs_sym_wf_nl habs hnotAbs hupd habs_n_wf
        (fun σ' hnf => hsym_eq σ' (Classical.not_not.mp hnf)) hb hA_in_clean hAs_shape
        h_exp_bind hρ_abs_eq σ τ ⟨A, hΩ'_eq ▸ hA, w, hw, hc⟩
    ihave Hfr_fin : OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
        ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p) ρ_final S_sym_ext $$ [Hown_fin]
    · unfold OwnStateNestedBaseFrameAt
      iexists L', S', S_sym', uMap', fracsEnv'', loanFracsEnv', fracsReq', fracsOut',
        (FracMap.add f_half f_pool'), (dedupLoansN (ls_pool ++ shrs.map RetShrLeafN.ℓ_out))
      isplitl []
      · ipureintro; exact hΩ'_eq ▸ hpin'
      · iexact Hown_fin
    icases (NestedReorgBaseWF.of_frame_and_abs_nl (hΩ'_eq ▸ hΩ_fin) (hΩ'_eq ▸ hu_fin)
        (hΩ'_eq ▸ hclean_fin) (hΩ'_eq ▸ hebor_fin) (hΩ'_eq ▸ hsbor_fin) hρ_final_abs_sym
        (hΩ'_eq ▸ hproj_fin) (hΩ'_eq ▸ hwaits_fin) (hΩ'_eq ▸ hpend_fin)
        (hΩ'_eq ▸ hslot_fin) (hΩ'_eq ▸ habs_nr_fin) (hΩ'_eq ▸ hstatic_fin)) $$ Hfr_fin with
      ⟨%hnwf_fin, Hfr_fin⟩
    dsimp only [branchPostSingleNested]
    iright
    iexists ρ_final, ctx'
    isplitl []
    · ipureintro; exact ⟨rfl, hΩ'_eq ▸ hnwf_fin, hCtxWF'⟩
    · isplitl [Hfr_fin]
      · rw [← hΩ'_eq]; iexact Hfr_fin
      · irevert Hwp_k; rw [← hρ_abs_eq]; iintro Hwp_k; iexact Hwp_k
  iapply (stmt_assign_nested_finish (S₁ := { Ω := Ω_abs, ρ := ρ_abs }) (ρ_final := ρ_final)
    hres hlook hupd_abs huniq_abs hv_root_abs hv_look hns_vh hoverwrite
    hv_nosh hv_lmut hw_upd hu_fin_none hsize_p hsize_v hb_bi (henv dest.rootVar bi hb_bi)
    hhu_upd hhu_p
    (fun hnb => by
      dsimp only [ρ_final]
      rw [show (ρ_abs.setVar (.prog dest.rootVar) hv_root').getVar (.anon u) =
          ρ_abs.getVar (.anon u) from by simp [SemEnv.getVar, SemEnv.setVar],
        hρ_abs_eq, getVar_bindValSyms_anon_nl, hρ_backs_anon u]
      exact (hρ_peek_dest hnb).1)
    (by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun _ _ => by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun _ _ => by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun id' u' _ hne _ => by
      cases id' with
      | var x =>
        have hne_x : x ≠ dest.rootVar := fun heq => hne (heq ▸ rfl)
        simp [ρ_final, identKey, SemEnv.getVar, SemEnv.setVar, hne_x]
      | unnamed _ => simp [ρ_final, identKey, SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set])
    (fun _ _ => rfl)
    (fun ℓ ℓ_pl hLe => hΩ'_eq ▸ hL_ext_dom_fin ℓ ℓ_pl hLe))
    $$ Hpost Hvc_ret Hanon_ret Hvf_ret Hsb_out Hpt Hvlf Hclose_ag

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valNoNestedLoanShr_of_containsLoanShr_false :
    ∀ {w : Val}, (∀ ℓ, w.containsLoanShr ℓ = Bool.false) → valNoNestedLoanShr w = Bool.true
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _
  | .borrowShr _ _, _ | .borrowRes _ _, _ | .sym _ _, _ | .symB _ _, _
  | .ignored _, _ => rfl
  | .left v _, hc =>
    valNoNestedLoanShr_of_containsLoanShr_false (w := v) fun ℓ => by
      simpa [Val.containsLoanShr] using hc ℓ
  | .right v _, hc =>
    valNoNestedLoanShr_of_containsLoanShr_false (w := v) fun ℓ => by
      simpa [Val.containsLoanShr] using hc ℓ
  | .borrowMut _ v, hc =>
    valNoNestedLoanShr_of_containsLoanShr_false (w := v) fun ℓ => by
      simpa [Val.containsLoanShr] using hc ℓ
  | .pair v₀ v₁, hc => by
    simp only [valNoNestedLoanShr, Bool.and_eq_true]
    exact ⟨valNoNestedLoanShr_of_containsLoanShr_false fun ℓ => by
        have := hc ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at this; exact this.1,
      valNoNestedLoanShr_of_containsLoanShr_false fun ℓ => by
        have := hc ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at this; exact this.2⟩
  | .loanShr ℓ₀ _, hc => by
    have := hc ℓ₀
    simp [Val.containsLoanShr] at this

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem fracMap_add_empty_left_nl (f : FracMap) :
    FracMap.add FracMap.empty f = f := by
  funext ℓ
  cases hf : f ℓ <;> simp [FracMap.add, FracMap.empty, optQpAdd, hf]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem shrFoldNested_regions_sum {regions : List RegionVar} (hnd : regions.Nodup)
    {xs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hmem : ∀ x ∈ xs, x.1 ∈ regions) :
    (regions.foldl (fun acc r => FracMap.add acc (shrFoldNested (xs.filter fun x => x.1 == r)))
      FracMap.empty) = shrFoldNested xs := by
  have hadd_empty_right : ∀ f : FracMap, FracMap.add f FracMap.empty = f := fun f => by
    funext ℓ; cases hf : f ℓ <;> simp [FracMap.add, FracMap.empty, optQpAdd, hf]
  have hgen : ∀ (rs : List RegionVar) (acc : FracMap), rs.Nodup →
      (rs.foldl (fun a r => FracMap.add a (shrFoldNested (xs.filter fun x => x.1 == r))) acc) =
      FracMap.add acc (shrFoldNested (xs.filter fun x => rs.contains x.1)) := by
    intro rs
    induction rs with
    | nil =>
      intro acc _
      have hnil : xs.filter (fun x => ([] : List RegionVar).contains x.1) = [] := by
        simp [List.filter_eq_nil_iff]
      rw [hnil]; exact (hadd_empty_right acc).symm
    | cons r rs ih =>
      intro acc hnd_r
      simp only [List.nodup_cons] at hnd_r
      simp only [List.foldl_cons]
      rw [ih (FracMap.add acc (shrFoldNested (xs.filter fun x => x.1 == r))) hnd_r.2, FracMap.add_assoc]
      congr 1
      have hcons : ∀ x xs, shrFoldNested (x :: xs) =
          FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs) := fun _ _ => rfl
      clear ih acc hmem
      induction xs with
      | nil => exact hadd_empty_right FracMap.empty
      | cons x xs ihx =>
        simp only [List.filter_cons]
        by_cases hxr : x.1 = r
        · have hne : rs.contains x.1 = Bool.false :=
            Bool.eq_false_iff.mpr fun h => hnd_r.1 (hxr ▸ List.mem_of_elem_eq_true h)
          have hxr_c : (r :: rs).contains x.1 = Bool.true := List.elem_eq_true_of_mem (hxr ▸ .head _)
          have hxr_b : (x.1 == r) = Bool.true := beq_iff_eq.mpr hxr
          simp only [hxr_b, ↓reduceIte, hne, Bool.false_eq_true, hxr_c]
          rw [hcons, hcons, FracMap.add_assoc, ihx]
        · have hxr_f : (x.1 == r) = Bool.false := beq_false_of_ne hxr
          by_cases hxrs : rs.contains x.1 = Bool.true
          · have hxr_c : (r :: rs).contains x.1 = Bool.true :=
              List.elem_eq_true_of_mem (.tail _ (List.mem_of_elem_eq_true hxrs))
            simp only [hxr_f, Bool.false_eq_true, ↓reduceIte, hxrs, hxr_c]
            rw [hcons, hcons, ← FracMap.add_assoc, FracMap.add_comm (shrFoldNested _), FracMap.add_assoc, ihx]
          · have hxrs_f : rs.contains x.1 = Bool.false := Bool.eq_false_iff.mpr hxrs
            have hxr_c : (r :: rs).contains x.1 = Bool.false := Bool.eq_false_iff.mpr fun hm => by
              rcases List.mem_cons.mp (List.contains_iff_mem.mp hm) with h0 | h1
              · exact hxr h0
              · exact hxrs (List.contains_iff_mem.mpr h1)
            simp only [hxr_f, Bool.false_eq_true, ↓reduceIte, hxrs_f, hxr_c]
            exact ihx
  rw [hgen regions FracMap.empty hnd, fracMap_add_empty_left_nl]
  have hfil : xs.filter (fun x => regions.contains x.1) = xs :=
    List.filter_eq_self.mpr fun x hx => List.elem_iff.mpr (hmem x hx)
  rw [hfil]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flat_foldAbsFrac_override
    {base : AbsId → FracMap} {absIds : List AbsId} {regions : List RegionVar}
    {valF : RegionVar → List Val} {projF : RegionVar → List AbsProj}
    (hnd_ids : absIds.Nodup) (hlen : absIds.length = regions.length)
    (fR : RegionVar → FracMap) (noPureShr : Bool := Bool.false) :
    let As := (absIds.zip regions).map fun (id, ρ) =>
      RegionAbs.mk id [ρ] (valF ρ) (projF ρ) [] [] noPureShr
    let fracs := overrideAbsFracN base ((absIds.zip regions).map fun (id, ρ) => (id, fR ρ))
    foldAbsFrac As fracs =
      regions.foldl (fun acc r => FracMap.add acc (fR r)) FracMap.empty := by
  intro As fracs
  have hnd_pairs : (((absIds.zip regions).map fun (id, ρ) => (id, fR ρ)).map Prod.fst).Nodup := by
    have hmap : (((absIds.zip regions).map fun p => (p.1, fR p.2)).map Prod.fst) = absIds := by
      rw [List.map_map]
      have : (Prod.fst ∘ fun p : AbsId × RegionVar => (p.1, fR p.2)) = Prod.fst := rfl
      rw [this, List.map_fst_zip (by omega)]
    rw [hmap]; exact hnd_ids
  have hfold_init : ∀ (rs : List RegionVar) (a b : FracMap),
      rs.foldl (fun acc r => FracMap.add acc (fR r)) (FracMap.add a b) =
        FracMap.add b (rs.foldl (fun acc r => FracMap.add acc (fR r)) a) := by
    intro rs; induction rs with
    | nil => intro a b; exact FracMap.add_comm a b
    | cons r rs ih =>
      intro a b
      simp only [List.foldl_cons]
      rw [FracMap.add_assoc, FracMap.add_comm b (fR r), ← FracMap.add_assoc]
      exact ih (FracMap.add a (fR r)) b
  suffices hgen : ∀ (pairs : List (AbsId × RegionVar)) (acc : FracMap),
      (∀ p ∈ pairs, (p.1, fR p.2) ∈ ((absIds.zip regions).map fun q => (q.1, fR q.2))) →
      let As' := pairs.map fun (id, ρ) =>
        RegionAbs.mk id [ρ] (valF ρ) (projF ρ) [] [] noPureShr
      As'.foldr (fun (A : RegionAbs) a => FracMap.add (fracs A.absId) a) acc =
        (pairs.map Prod.snd).foldl (fun a r => FracMap.add a (fR r)) acc by
    have h := hgen (absIds.zip regions) FracMap.empty fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [List.map_snd_zip (by omega)] at h
    dsimp only [As, foldAbsFrac]; exact h
  intro pairs
  induction pairs with
  | nil => intro acc _; rfl
  | cons p ps ih =>
    intro acc hsub
    simp only [List.map_cons, List.foldr_cons, List.foldl_cons]
    have hfrac : fracs p.1 = fR p.2 := overrideAbsFracN_mem hnd_pairs (hsub p List.mem_cons_self)
    rw [hfrac, ih acc fun q hq => hsub q (List.mem_cons_of_mem _ hq), hfold_init]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem effBackHVs_default_len {Eff : ITree.Effect} (regions nestedInner : List RegionVar) :
    (regions.flatMap (fun r =>
      if nestedInner.contains r then [unitBackITreeNested (Eff := Eff), unitBackITreeNested]
      else [unitBackITreeNested])).length =
      regions.length + (regions.filter (fun r => nestedInner.contains r)).length := by
  induction regions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.filter_cons]
    split <;> simp_all <;> omega

theorem pairRegionsWithNestedBacks_default_hback
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    (hndR : regions.Nodup) (hsub : ∀ r ∈ nestedInner, r ∈ regions) (hndNI : nestedInner.Nodup)
    (hlenA : absIds.length = regions.length) (hlenP : pipeIds.length = nestedInner.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hno_bm : ∀ A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs,
      A.borrowMutDataTys = [])
    (ρ_in : SemEnv Eff) :
    let As := buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
    let effBacks := regions.flatMap fun r =>
      if nestedInner.contains r then [unitBackITreeNested (Eff := Eff), unitBackITreeNested]
      else [unitBackITreeNested]
    let ρ_out := bindDefaultCallBacks As ρ_in
    ∀ entry ∈ pairRegionsWithNestedBacks regions nestedInner effBacks,
      let aid_m := (lookupRegionAbsId? (absIds.zip regions) entry.1).getD 0
      let aid_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) entry.1).getD 0
      if entry.2.1 then
        match entry.2.2 with
        | [bp, bm] => ρ_out.getBack aid_p = some bp ∧ ρ_out.getBack aid_m = some bm
        | _ => False
      else
        match entry.2.2 with
        | [bm] => ρ_out.getBack aid_m = some bm
        | _ => False := by
  intro As effBacks ρ_out entry hentry
  have hnd_As : (As.map RegionAbs.absId).Nodup :=
    (buildNestedAbsList_nodup_absId regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs hndR hsub hndNI hlenA hlenP hnd_ids).1
  have hmem_gen : ∀ {rs : List RegionVar} {bs : List (BackClosure Eff)},
      entry ∈ pairRegionsWithNestedBacks rs nestedInner bs →
      entry.1 ∈ rs := by
    intro rs; induction rs with
    | nil => intro bs h; cases h
    | cons r rs ih =>
      intro bs h
      dsimp only [pairRegionsWithNestedBacks] at h
      split at h
      · cases bs with
        | nil => cases h
        | cons _ bs' =>
          cases bs' with
          | nil => cases h
          | cons _ bs'' =>
            rcases List.mem_cons.mp h with rfl | htl
            · exact .head _
            · exact .tail _ (ih htl)
      · cases bs with
        | nil => cases h
        | cons _ bs' =>
          rcases List.mem_cons.mp h with rfl | htl
          · exact .head _
          · exact .tail _ (ih htl)
  have hr_in : entry.1 ∈ regions := hmem_gen hentry
  have hshape_gen : ∀ (rs : List RegionVar) (e : RegionVar × Bool × List (BackClosure Eff)),
      e ∈ pairRegionsWithNestedBacks rs nestedInner (rs.flatMap fun r =>
        if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested]
        else [unitBackITreeNested]) →
      e.2.1 = nestedInner.contains e.1 ∧
      (if e.2.1 then e.2.2 = [unitBackITreeNested, unitBackITreeNested]
       else e.2.2 = [unitBackITreeNested]) := by
    intro rs; induction rs with
    | nil => intro e h; cases h
    | cons r rs ih =>
      intro e h
      simp only [List.flatMap_cons, pairRegionsWithNestedBacks] at h
      by_cases hni : nestedInner.contains r = Bool.true
      · simp only [hni, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons] at h
        rcases h with rfl | htl
        · exact ⟨by simpa using List.contains_iff_mem.mp hni, by simp⟩
        · exact ih e htl
      · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        have hnm : r ∉ nestedInner := fun hm => hni (List.contains_iff_mem.mpr hm)
        simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.mem_cons] at h
        rcases h with rfl | htl
        · exact ⟨by simp [hnm], by simp⟩
        · exact ih e htl
  obtain ⟨he_ni, he_bs⟩ := hshape_gen regions entry hentry
  have hdef : ∀ (A : RegionAbs), A ∈ As → ρ_out.getBack A.absId = some unitBackITreeNested := fun A hA => by
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hA
    have hk_s : As[k]? = some As[k] := List.getElem?_eq_some_iff.mpr ⟨hk_lt, rfl⟩
    have hgb := getBack_bindDefaultCallBacks_of_nodup As ρ_in hnd_As hk_s
    have hbm := hno_bm _ (List.getElem_mem hk_lt)
    change ρ_out.getBack As[k].absId = some unitBackITreeNested
    rw [hgb, hbm]; rfl
  have hsplit : buildNestedAbsList regions nestedInner absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs =
      regions.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        if nestedInner.contains ρ then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions))
          [ RegionAbs.mk id_pipe [ρ] (pipeVals ρ) (pipeProjs ρ) pipeWaits [(id_main, [])] Bool.false,
            RegionAbs.mk id_main [ρ] (mainVals ρ) (mainProjs ρ) [id_pipe] [] Bool.false ]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, [])
          [ RegionAbs.mk id_main [ρ] (mainVals ρ) (mainProjs ρ) [] outEdges Bool.false ] := rfl
  have hmem_main : RegionAbs.mk ((lookupRegionAbsId? (absIds.zip regions) entry.1).getD 0)
      [entry.1] (mainVals entry.1) (mainProjs entry.1)
      (if nestedInner.contains entry.1 then
        [(lookupRegionAbsId? (pipeIds.zip nestedInner) entry.1).getD 0] else [])
      (if nestedInner.contains entry.1 then [] else
        (nestedInner.filter (fun r_in => (outerOf r_in).contains entry.1)).filterMap fun r_in =>
          (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, []))
      Bool.false ∈ As := by
    change _ ∈ As; dsimp only [As]; rw [hsplit]
    refine List.mem_flatMap.mpr ⟨entry.1, hr_in, ?_⟩
    by_cases hm : entry.1 ∈ nestedInner
    · simp [hm]
    · simp [hm]
  by_cases he1 : entry.2.1 = Bool.true
  · simp only [he1, ↓reduceIte] at he_bs ⊢
    rw [he_bs]
    have he_ni' : nestedInner.contains entry.1 = Bool.true := he_ni.symm.trans he1
    have hmem_e : entry.1 ∈ nestedInner := List.contains_iff_mem.mp he_ni'
    have hmem_pipe : RegionAbs.mk ((lookupRegionAbsId? (pipeIds.zip nestedInner) entry.1).getD 0)
        [entry.1] (pipeVals entry.1) (pipeProjs entry.1)
        ((outerOf entry.1).filterMap (lookupRegionAbsId? (absIds.zip regions)))
        [(((lookupRegionAbsId? (absIds.zip regions) entry.1).getD 0), [])] Bool.false ∈ As := by
      dsimp only [As]; rw [hsplit]
      refine List.mem_flatMap.mpr ⟨entry.1, hr_in, ?_⟩
      simp [hmem_e]
    refine ⟨hdef _ hmem_pipe, ?_⟩
    have hm := hdef _ hmem_main
    simpa [he_ni'] using hm
  · have hef : entry.2.1 = Bool.false := Bool.eq_false_iff.mpr he1
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at he_bs ⊢
    rw [he_bs]
    have he_ni' : nestedInner.contains entry.1 = Bool.false := he_ni.symm.trans hef
    have hm := hdef _ hmem_main
    simpa [he_ni'] using hm

theorem absProjShrInputs_nil_of_noProjLoans {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have htl := absProjShrInputs_nil_of_noProjLoans (γt := γt) (S_sym := S_sym)
      (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases p with
    | projLoans _ _ _ => cases hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact htl

theorem absProjShrOutputs_nil_of_noProjBorrows {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isProjBorrows = Bool.false) →
      absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have htl := absProjShrOutputs_nil_of_noProjBorrows (γt := γt) (S_sym := S_sym)
      (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases p with
    | projBorrows _ _ _ => cases hp
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact htl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem val_containsSym_of_mem_valAllSymBs {σ : SymId} :
    ∀ {w : Val}, σ ∈ valAllSymBs w → w.containsSym σ = Bool.true
  | .symB σ' _, hm => by
    simp only [valAllSymBs, List.mem_singleton] at hm
    subst hm; simp [Val.containsSym]
  | .pair v₀ v₁, hm => by
    simp only [valAllSymBs, List.mem_append] at hm
    rcases hm with h₀ | h₁
    · simp [Val.containsSym, val_containsSym_of_mem_valAllSymBs h₀]
    · simp [Val.containsSym, val_containsSym_of_mem_valAllSymBs h₁]
  | .left v _, hm | .right v _, hm | .borrowMut _ v, hm | .loanShr _ v, hm => by
    simpa [Val.containsSym] using val_containsSym_of_mem_valAllSymBs (w := v) hm
  | .lit _, hm | .rawPtr _ _ _, hm | .bot _, hm | .loanMut _ _, hm
  | .borrowShr _ _, hm | .borrowRes _ _, hm | .sym _ _, hm | .ignored _, hm => by
    simp [valAllSymBs] at hm

theorem absProjMutOutputs_congr_symCtx_nl {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List AbsProj} (_hS : ∀ p ∈ ps, p.isPending = Bool.false → S₀ p.symId = S₁ p.symId)
      (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S₀ ps hvs = absProjMutOutputs γt S₁ ps hvs
  | [], _, hvs => by cases hvs <;> rfl
  | p :: ps, hS, hvs => by
    have htl := fun hvs' => absProjMutOutputs_congr_symCtx_nl (γt := γt) (ps := ps)
      (fun q hq => hS q (List.mem_cons_of_mem _ hq)) hvs'
    cases p with
    | projBorrows σ τ R =>
      have heq : S₀ σ = S₁ σ := hS (.projBorrows σ τ R) List.mem_cons_self rfl
      cases hvs with
      | nil =>
        simp only [absProjMutOutputs]
        cases giveBackDataTy? R τ
        · simp [htl []]
        · rfl
      | cons hv hvs' =>
        simp only [absProjMutOutputs, projMutAtom]
        rw [heq]
        cases giveBackDataTy? R τ <;> simp [htl]
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact htl hvs

theorem absProjShrOutputs_congr_symCtx_nl {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List AbsProj} (_hS : ∀ p ∈ ps, p.isPending = Bool.false → S₀ p.symId = S₁ p.symId),
      absProjShrOutputs (GF := GF) γt S₀ ps = absProjShrOutputs γt S₁ ps
  | [], _ => rfl
  | p :: ps, hS => by
    have htl := absProjShrOutputs_congr_symCtx_nl (γt := γt) (ps := ps)
      fun q hq => hS q (List.mem_cons_of_mem _ hq)
    cases p with
    | projBorrows σ τ R =>
      have heq : S₀ σ = S₁ σ := hS (.projBorrows σ τ R) List.mem_cons_self rfl
      dsimp only [absProjShrOutputs, projShrAtom]; rw [heq, htl]
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [absProjShrOutputs, projShrAtom]; rw [htl]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem list_sum_pos_mem_local : ∀ {xs : List Nat}, 0 < xs.sum → ∃ n ∈ xs, 0 < n
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : 0 < x
    · exact ⟨x, .head _, hx⟩
    · simp only [List.sum_cons] at h
      obtain ⟨n, hn, hpos⟩ := list_sum_pos_mem_local (xs := xs) (by omega)
      exact ⟨n, .tail _ hn, hpos⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem instSig_inProjs_not_fresh_nl {Ω : State} {inProjs : List AbsProj}
    (hpart : InstSig.projPartitionOk Ω inProjs = Bool.true)
    {p : AbsProj} (hp : p ∈ inProjs)
    (hnl : p.isProjLoans = Bool.false) (hnp : p.isPending = Bool.false) :
    ¬ Ω.FreshSym p.symId := by
  cases p with
  | projBorrows σ τ R => exact InstSig.projPartitionOk_not_fresh hpart hp
  | projLoans _ _ _ => cases hnl
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hnp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMut_of_nestedMutShapeOk_hasNestedMut_false :
    ∀ {τ : Ty}, τ.nestedMutShapeOk = Bool.true → τ.hasNestedMut = Bool.false → τ.flatMut = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair _ _, hs, hn => by
    simp only [Ty.nestedMutShapeOk, Ty.hasNestedMut, Bool.and_eq_true, Bool.or_eq_false_iff] at hs hn
    simp [Ty.flatMut, flatMut_of_nestedMutShapeOk_hasNestedMut_false hs.1 hn.1,
      flatMut_of_nestedMutShapeOk_hasNestedMut_false hs.2 hn.2]
  | .sum _ _, hs, hn => by
    simp only [Ty.nestedMutShapeOk, Ty.hasNestedMut, Bool.and_eq_true, Bool.or_eq_false_iff] at hs hn
    simp [Ty.flatMut, flatMut_of_nestedMutShapeOk_hasNestedMut_false hs.1 hn.1,
      flatMut_of_nestedMutShapeOk_hasNestedMut_false hs.2 hn.2]
  | .ref _ _, hs, _ | .unsafeCell _, hs, _ | .adt _, hs, _ => hs
  | .refMut _ τ_in, hs, hn => by
    dsimp only [Ty.nestedMutShapeOk] at hs
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have hfl := flatMut_of_nestedMutShapeOk_hasNestedMut_false hs hn.2
    rcases hn.1 with hnb | hbad
    · simp [Ty.flatMut, hnb]
    · rw [hfl] at hbad; cases hbad

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem isNestedMutSlot_false_of_refMut_hasNestedMut_false {ρ' : RegionVar} {τ_b : Ty}
    (hnn : (Ty.refMut ρ' τ_b).hasNestedMut = Bool.false) : isNestedMutSlot τ_b = Bool.false := by
  simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnn
  dsimp only [isNestedMutSlot]
  cases hnb : τ_b.hasBorrows
  · rfl
  · cases hsh : τ_b.nestedMutShapeOk
    · rfl
    · have hfl := flatMut_of_nestedMutShapeOk_hasNestedMut_false hsh hnn.2
      rcases hnn.1 with hf | hf <;> simp [hnb, hfl] at hf

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_borrowMut_eq_nil_of_canUnfoldShared {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs → τ.canUnfoldShared = Bool.true →
      vals.flatMap activeBorrowMutTys = []
  | _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, .pair h₀ h₁, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [List.flatMap_append, projInput_borrowMut_eq_nil_of_canUnfoldShared h₀ hunf.1,
      projInput_borrowMut_eq_nil_of_canUnfoldShared h₁ hunf.2]
  | _, _, _, _, .sumLeft _ _ _, hunf | _, _, _, _, .sumRight _ _ _, hunf => by
    simp [Ty.canUnfoldShared] at hunf
  | _, _, _, _, .shared _, _ => rfl
  | _, _, _, _, .sharedOpaque _ _ _ _ _, _ => by
    simp only [List.flatMap_eq_nil_iff]; intro w hw; split at hw <;> simp_all [activeBorrowMutTys]
  | _, _, _, _, .sharedNested (ρ_b := ρ₀) (τ_in := τ₀) (ℓ := ℓ₀) (hbor := _) (hunf := hunf_in) (heq := _) (hfind := _) (hinner := hinner), _ => by
    rw [List.flatMap_append]
    have hh : (if r == ρ₀ then [Val.borrowShr ℓ₀ τ₀] else []).flatMap activeBorrowMutTys = [] := by
      split <;> rfl
    rw [hh, projInput_borrowMut_eq_nil_of_canUnfoldShared hinner hunf_in]; rfl
  | _, _, _, _, .mut _, hunf => by simp [Ty.canUnfoldShared] at hunf
  | _, τ_s, _, _, .symProj _ _ _ hhead _, hunf => by
    cases τ_s <;> simp_all [Ty.isSymProjHead, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInput_borrowMut_facts_nl {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput Ω r v τ vals projs →
      τ.hasNestedMut = Bool.false →
      ∀ ℓ τ_b, (ℓ, τ_b) ∈ vals.flatMap activeBorrowMutTys →
        v.containsLoan ℓ = Bool.true ∧ isNestedMutSlot τ_b = Bool.false
  | _, _, _, _, .ignore _, _, _, _, hm => by cases hm
  | _, _, _, _, .pair h₀ h₁, hnn, ℓ, τ_b, hm => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    simp only [List.flatMap_append, List.mem_append] at hm
    rcases hm with hm₀ | hm₁
    · obtain ⟨hl, hn⟩ := projInput_borrowMut_facts_nl h₀ hnn.1 ℓ τ_b hm₀
      exact ⟨by simp [Val.containsLoan, hl], hn⟩
    · obtain ⟨hl, hn⟩ := projInput_borrowMut_facts_nl h₁ hnn.2 ℓ τ_b hm₁
      exact ⟨by simp [Val.containsLoan, hl], hn⟩
  | _, _, _, _, .sumLeft h _ _, hnn, ℓ, τ_b, hm => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    obtain ⟨hl, hn⟩ := projInput_borrowMut_facts_nl h hnn.1 ℓ τ_b hm
    exact ⟨by simp [Val.containsLoan, hl], hn⟩
  | _, _, _, _, .sumRight h _ _, hnn, ℓ, τ_b, hm => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    obtain ⟨hl, hn⟩ := projInput_borrowMut_facts_nl h hnn.2 ℓ τ_b hm
    exact ⟨by simp [Val.containsLoan, hl], hn⟩
  | _, _, _, _, .shared _, _, _, _, hm => by simp [activeBorrowMutTys] at hm
  | _, _, _, _, .sharedOpaque _ _ _ _ _, _, _, _, hm => by
    simp only [List.mem_flatMap] at hm
    obtain ⟨w, hw, _⟩ := hm
    split at hw <;> simp_all [activeBorrowMutTys]
  | _, _, _, _, .sharedNested (ρ_b := ρ₀) (τ_in := τ₀) (ℓ := ℓ₀) (hbor := _) (hunf := hunf_in) (heq := _) (hfind := _) (hinner := hinner), _, ℓ, τ_b, hm => by
    rw [List.flatMap_append] at hm
    have hh : (if r == ρ₀ then [Val.borrowShr ℓ₀ τ₀] else []).flatMap activeBorrowMutTys = [] := by
      split <;> rfl
    rw [hh, projInput_borrowMut_eq_nil_of_canUnfoldShared hinner hunf_in] at hm
    cases hm
  | _, _, _, _, .mut _, hnn, ℓ, τ_b, hm => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, activeBorrowMutTys,
      List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨by simp [Val.containsLoan], isNestedMutSlot_false_of_refMut_hasNestedMut_false hnn⟩
  | _, _, _, _, .symProj _ _ _ _ _, _, _, _, hm => by cases hm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputs_borrowMut_facts_nl {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj},
      ProjInputs Ω r vs τs vals projs →
      τs.all (fun τ => !τ.hasNestedMut) = Bool.true →
      ∀ ℓ τ_b, (ℓ, τ_b) ∈ vals.flatMap activeBorrowMutTys →
        (∃ v ∈ vs, v.containsLoan ℓ = Bool.true) ∧ isNestedMutSlot τ_b = Bool.false
  | _, _, _, _, .nil, _, _, _, hm => by cases hm
  | _, _, _, _, .cons hh ht, hall, ℓ, τ_b, hm => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
    simp only [List.flatMap_append, List.mem_append] at hm
    rcases hm with hm₀ | hm₁
    · obtain ⟨hl, hn⟩ := projInput_borrowMut_facts_nl hh hall.1 ℓ τ_b hm₀
      exact ⟨⟨_, .head _, hl⟩, hn⟩
    · obtain ⟨⟨v, hv, hl⟩, hn⟩ := projInputs_borrowMut_facts_nl ht hall.2 ℓ τ_b hm₁
      exact ⟨⟨v, .tail _ hv, hl⟩, hn⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutput_loanMut_eq_nil_of_canUnfoldShared {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → τ.canUnfoldShared = Bool.true →
      activeLoanMutTys v = [] ∧ ∀ r, (A r).1.flatMap activeLoanMutTys = []
  | _, _, _, .symbolic _ _, _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, .pair h₀ h₁ _, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    obtain ⟨hv₀, ha₀⟩ := projOutput_loanMut_eq_nil_of_canUnfoldShared h₀ hunf.1
    obtain ⟨hv₁, ha₁⟩ := projOutput_loanMut_eq_nil_of_canUnfoldShared h₁ hunf.2
    exact ⟨by simp [activeLoanMutTys, hv₀, hv₁], fun r => by simp [List.flatMap_append, ha₀ r, ha₁ r]⟩
  | _, _, _, @ProjOutput.shared _ ρ₀ τ₀ σ _ _ _ _ _ hnoTopRef, hunf => by
    dsimp only [Ty.canUnfoldShared] at hunf
    have hnb : τ₀.hasBorrows = Bool.false := by
      cases htb : τ₀.hasBorrows
      · rfl
      · rw [canUnfoldShared_hasTopRef_of_hasBorrows_nl hunf htb] at hnoTopRef; cases hnoTopRef
    refine ⟨rfl, fun r => ?_⟩
    dsimp only; split <;> simp [Val.mkSym, hnb, activeLoanMutTys]
  | _, _, _, @ProjOutput.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ hunf_in _ hinner _, _ => by
    obtain ⟨hv_in, ha_in⟩ := projOutput_loanMut_eq_nil_of_canUnfoldShared hinner hunf_in
    refine ⟨rfl, fun r => ?_⟩
    dsimp only; rw [List.flatMap_append]
    have hh : (if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []).flatMap activeLoanMutTys = [] := by
      split <;> simp [activeLoanMutTys, hv_in]
    rw [hh, ha_in r]; rfl
  | _, _, _, .mut _ _ _, hunf => by simp [Ty.canUnfoldShared] at hunf
  | τ_s, _, _, .symProj _ _ _ hhead _, hunf => by
    cases τ_s <;> simp_all [Ty.isSymProjHead, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutput_loanMut_isNestedMutSlot_false_nl {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A_out → τ.hasNestedMut = Bool.false →
      ∀ r ℓ τ_m, (ℓ, τ_m) ∈ (A_out r).1.flatMap activeLoanMutTys → isNestedMutSlot τ_m = Bool.false
  | _, _, _, .symbolic _ _, _, _, _, _, hm => by cases hm
  | _, _, _, .pair h₀ h₁ _, hnn, r, ℓ, τ_m, hm => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnn
    simp only [List.flatMap_append, List.mem_append] at hm
    rcases hm with hm₀ | hm₁
    · exact projOutput_loanMut_isNestedMutSlot_false_nl h₀ hnn.1 r ℓ τ_m hm₀
    · exact projOutput_loanMut_isNestedMutSlot_false_nl h₁ hnn.2 r ℓ τ_m hm₁
  | _, _, _, .shared _ _ _ _ _, _, _, _, _, hm => by
    simp only [List.mem_flatMap] at hm
    obtain ⟨w, hw, hwp⟩ := hm
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      dsimp only [Val.mkSym] at hwp
      split at hwp <;> simp [activeLoanMutTys] at hwp
    · cases hw
  | _, _, _, @ProjOutput.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ hunf_in _ hinner _, _, r, ℓ, τ_m, hm => by
    obtain ⟨hv_in, ha_in⟩ := projOutput_loanMut_eq_nil_of_canUnfoldShared hinner hunf_in
    dsimp only at hm; rw [List.flatMap_append] at hm
    have hh : (if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []).flatMap activeLoanMutTys = [] := by
      split <;> simp [activeLoanMutTys, hv_in]
    rw [hh, ha_in r] at hm; cases hm
  | _, _, _, .mut _ _ _, hnn, r, ℓ, τ_m, hm => by
    simp only [List.mem_flatMap] at hm
    obtain ⟨w, hw, hwp⟩ := hm
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      simp only [activeLoanMutTys, List.mem_singleton, Prod.mk.injEq] at hwp
      rcases hwp with ⟨rfl, rfl⟩
      exact isNestedMutSlot_false_of_refMut_hasNestedMut_false hnn
    · cases hw
  | _, _, _, .symProj _ _ _ _ _, _, _, _, _, hm => by
    simp only [List.mem_flatMap] at hm
    obtain ⟨w, hw, _⟩ := hm
    split at hw <;> cases hw

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → llbcMutProjSlotsAt r τ v = []
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _ => by cases v <;> rfl
  | .pair τ₀ τ₁, v, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    cases v <;> simp [llbcMutProjSlotsAt,
      llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false hb.1,
      llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false hb.2]
  | .sum τ₀ τ₁, v, hb => by
    dsimp only [llbcMutProjSlotsAt]; rw [hb]; rfl
  | .ref _ _, _, hb | .refMut _ _, _, hb => by simp [Ty.hasBorrows] at hb
  | .unsafeCell _, _, _ => rfl
  | .adt s, _, hb => by
    have hbf : s.hasBorrows = Bool.false := hb
    dsimp only [llbcMutProjSlotsAt]; rw [hbf]; rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutput_projs_eq_nil_of_hasBorrows_false {Ω : State} {r : RegionVar} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v_out A_out → τ.hasBorrows = Bool.false → (A_out r).2 = []
  | _, _, _, .symbolic _ _, _ => rfl
  | _, _, _, .pair h₀ h₁ _, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [projOutput_projs_eq_nil_of_hasBorrows_false h₀ hb.1,
      projOutput_projs_eq_nil_of_hasBorrows_false h₁ hb.2]
  | _, _, _, .shared _ _ _ _ _, _ => rfl
  | _, _, _, .sharedUnfold hbor _ _ _ _, hb => by simp [Ty.hasBorrows] at hb
  | _, _, _, .mut _ _ _, _ => rfl
  | _, _, _, .symProj hbor _ _ _ _, hb => by
    rw [hb] at hbor; cases hbor

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutput_projs_eq_nil_of_canUnfoldShared {Ω : State} {r : RegionVar} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v_out A_out → τ.canUnfoldShared = Bool.true → (A_out r).2 = []
  | _, _, _, .symbolic _ _, _ => rfl
  | _, _, _, .pair h₀ h₁ _, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp [projOutput_projs_eq_nil_of_canUnfoldShared h₀ hunf.1,
      projOutput_projs_eq_nil_of_canUnfoldShared h₁ hunf.2]
  | _, _, _, .shared _ _ _ _ _, _ => rfl
  | _, _, _, .sharedUnfold _ hunf_in _ hinner _, _ =>
    projOutput_projs_eq_nil_of_canUnfoldShared hinner hunf_in
  | _, _, _, .mut _ _ _, hunf => by simp [Ty.canUnfoldShared] at hunf
  | τ_s, _, _, .symProj _ _ _ hhead _, hunf => by
    cases τ_s <;> simp_all [Ty.isSymProjHead, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutput_projLoansSlotData_len_nl {Ω : State} {r : RegionVar} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj}
      {v_llbc : LLBC.Val} {hv : DataVal},
      ProjOutput Ω τ v_out A_out → TyMatchesLLBC τ v_llbc hv →
      ((A_out r).2.filterMap AbsProj.projLoansSlotData?).length = (llbcMutProjSlotsAt r τ v_llbc).length
  | τ_s, _, _, v_l, _, .symbolic hnb _, htm => by
    simp [llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false hnb]
  | _, _, _, _, _, hpair@(.pair h₀ h₁ _), htm => by
    cases htm with
    | plain hb =>
      rw [projOutput_projs_eq_nil_of_hasBorrows_false hpair hb,
        llbcMutProjSlotsAt_eq_nil_of_hasBorrows_false hb]
      rfl
    | pair htm₀ htm₁ =>
      simp only [List.filterMap_append, List.length_append, llbcMutProjSlotsAt]
      rw [projOutput_projLoansSlotData_len_nl h₀ htm₀, projOutput_projLoansSlotData_len_nl h₁ htm₁]
  | _, _, _, _, _, .shared _ _ _ _ _, htm => by
    cases htm <;> simp_all [llbcMutProjSlotsAt]
  | _, _, _, _, _, .sharedUnfold _ hunf_in _ hinner _, htm => by
    rw [projOutput_projs_eq_nil_of_canUnfoldShared hinner hunf_in]
    cases htm <;> simp_all [llbcMutProjSlotsAt]
  | _, _, _, _, _, .mut _ _ _, htm => by
    cases htm <;> simp_all [llbcMutProjSlotsAt]
  | τ_s, _, _, v_l, _, .symProj hbor _ _ hhead _, htm => by
    cases τ_s with
    | sum τ₀ τ₁ =>
      cases htm with
      | plain hb => rw [hb] at hbor; cases hbor
      | left _ _ | right _ _ =>
        by_cases hcr : (τ₀.sum τ₁).containsRegion r = Bool.true
        · simp only [hcr, ↓reduceIte, llbcMutProjSlotsAt, hbor, Bool.true_and,
            List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?]
          cases giveBackDataTy? [r] (τ₀.sum τ₁) <;> simp
        · have hcf : (τ₀.sum τ₁).containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          have hgb0 : giveBackDataTy? [r] (τ₀.sum τ₁) = none :=
            giveBackDataTy?_eq_none_of_containsAnyRegion_false (by simpa [Ty.containsAnyRegion] using hcf)
          simp [hcr, llbcMutProjSlotsAt, hgb0]
    | adt s =>
      cases htm with
      | plain hb => rw [hb] at hbor; cases hbor
      | adt hb _ _ _ =>
        by_cases hcr : (Ty.adt s).containsRegion r = Bool.true
        · simp only [hcr, ↓reduceIte, llbcMutProjSlotsAt,
            List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?]
          simp only [hb, Bool.true_and]
          cases giveBackDataTy? [r] (.adt s) <;> simp
        · have hcf : (Ty.adt s).containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          have hgb0 : giveBackDataTy? [r] (.adt s) = none :=
            giveBackDataTy?_eq_none_of_containsAnyRegion_false (by simpa [Ty.containsAnyRegion] using hcf)
          simp [hcr, llbcMutProjSlotsAt, hgb0]
    | bool | int | unit | rawPtr _ | pair _ _ | ref _ _ | refMut _ _ | unsafeCell _ =>
      cases hhead

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutput_projs_symId_mem_nl {Ω : State} {r : RegionVar} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {p : AbsProj},
      ProjOutput Ω τ v_out A_out → p ∈ (A_out r).2 → p.symId ∈ valAllSymBs v_out
  | _, _, _, _, .symbolic _ _, hp => by cases hp
  | _, _, _, _, .pair h₀ h₁ _, hp => by
    simp only [valAllSymBs, List.mem_append]
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact .inl (projOutput_projs_symId_mem_nl h₀ hp₀)
    · exact .inr (projOutput_projs_symId_mem_nl h₁ hp₁)
  | _, _, _, _, .shared _ _ _ _ _, hp => by cases hp
  | _, _, _, _, .sharedUnfold _ hunf_in _ hinner _, hp => by
    rw [projOutput_projs_eq_nil_of_canUnfoldShared hinner hunf_in] at hp; cases hp
  | _, _, _, _, .mut _ _ _, hp => by cases hp
  | _, _, _, _, .symProj _ _ _ _ _, hp => by
    dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp
      simp [AbsProj.symId, valAllSymBs]
    · cases hp

private theorem flat_call_region_shr_in
    {γt : LLBC.ThreadId} {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {r : RegionVar} {A_r : RegionAbs} {A_in A_out : RegionVar → List Val × List AbsProj}
    {fd : FunDecl} {v_ret_llbc : LLBC.Val} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN} {req_r : FracMap}
    (noPureShr : Bool := Bool.false)
    (hAr : A_r = RegionAbs.mk A_r.absId [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr)
    (hreq_eq : req_r = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hshrRets_perm : shrRets.Perm
      ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeafN.shrRets))
    (hret_ps_in : ∀ r' (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      absProjShrInputs (GF := GF) γt S_s (A_out r').2 ⊢
        rawShrTokBag γt (shrTokAt r' (symBs.flatMap RetSymBLeafN.shrRets)) ∗
          concreteProjShr γt r' (adtShrSlotsAt r' fd.retTy v_ret_llbc ++
            llbcNestedAdtShrSlotsAt r' fd.retTy v_ret_llbc))
    (ls_in : List Loan) :
    iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (req_r ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
      shrTokBag (GF := GF) γt L' S' req_r ls_in ∗ absProjShrInputs γt S_sym' A_r.projs) ⊢
      iprop(rawShrTokBag γt (shrTokAt r shrRets) ∗
        concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc)) := by
  iintro ⟨⟨%hnd_in, %hcov_in⟩, Htok_in, Hps_in⟩
  rw [hreq_eq]
  have he_sub : ∀ e ∈ shrs.filter (fun e => e.ρ == r),
      e.ℓ_out ∈ ls_in ∧ ∃ hv_s, S' e.ℓ_out = some (e.u_pl, hv_s) := fun e he => by
    have he_m := (List.mem_filter.mp he).1
    have hsome : (shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e =>
        (e.ρ, e.ℓ_out, e.q, e.u_pl)) e.ℓ_out).isSome = Bool.true :=
      (shrFoldNested_isSome_iff _ e.ℓ_out).mpr ⟨_, List.mem_map_of_mem he, rfl⟩
    exact ⟨hcov_in e.ℓ_out (hreq_eq ▸ hsome), e.hv, hS_shrs e he_m⟩
  have hiff := shrTokBag_shrFoldNested_iff_rawShrTokBag (GF := GF) (γt := γt) (L := L') (S := S')
    (xs := (shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))
    (ls := ls_in) hnd_in (fun ℓ h => hcov_in ℓ (hreq_eq ▸ h))
    (fun x hx => by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact he_sub e he)
  ihave Hraw_shrs := hiff.mp $$ Htok_in
  have hmap_eq : ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
      (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
      shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) := by
    clear hiff he_sub hcov_in hnd_in hreq_eq
    dsimp only [shrTokAt]
    suffices hgen : ∀ (es : List RetShrLeafN), (∀ e ∈ es, L' e.ℓ_out = e.ℓ_pl) →
        ((es.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
          (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        ((es.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)).filter fun x => x.1 == r).map
          (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) from hgen shrs hL_shrs
    intro es hLs; induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.filter_cons, List.map_cons]
      by_cases her : (e.ρ == r) = Bool.true
      · simp only [her, ↓reduceIte, List.map_cons, hLs e List.mem_cons_self]
        congr 1; exact ih fun e' he' => hLs e' (List.mem_cons_of_mem _ he')
      · have hef : (e.ρ == r) = Bool.false := Bool.eq_false_iff.mpr her
        simp only [hef, Bool.false_eq_true, ↓reduceIte]
        exact ih fun e' he' => hLs e' (List.mem_cons_of_mem _ he')
  rw [hmap_eq]
  irevert Hps_in; rw [hAr]; dsimp only; iintro Hps_in
  icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') (A_in r).2 (A_out r).2).mp $$
    Hps_in with ⟨_, Hps_in⟩
  ihave ⟨Hsb_r, Hps_out⟩ := hret_ps_in r S_sym' hS_sym_sb $$ Hps_in
  have hperm_r : (shrTokAt r shrRets).Perm
      (shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
        shrTokAt r (symBs.flatMap RetSymBLeafN.shrRets)) := by
    have hp := ((hshrRets_perm.filter (fun x => x.1 == r)).map
      fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
    simpa [shrTokAt, List.filter_append, List.map_append] using hp
  have hnil_adt := llbcNestedAdtShrSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_ret_llbc) hnn_ret
  rw [hnil_adt, List.append_nil]
  isplitr [Hps_out]
  · iapply (rawShrTokBag_perm hperm_r.symm).mp
    iapply (rawShrTokBag_append_ns _ _).mpr
    isplitl [Hraw_shrs]; iexact Hraw_shrs; iexact Hsb_r
  · iexact Hps_out

private theorem flat_call_region_shr_out
    {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {r : RegionVar} {A_r : RegionAbs} {A_in A_out : RegionVar → List Val × List AbsProj}
    {fd : FunDecl} {Ω_n : State} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs' : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {out_r : FracMap}
    (noPureShr : Bool := Bool.false)
    (hr : r ∈ fd.regions)
    (hr_ns : r ≠ staticRegion)
    (hAr : A_r = RegionAbs.mk A_r.absId [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr)
    (hout_eq : out_r = shrFoldNested (inShrs'.filter fun x => x.1 == r))
    (hpin_nested : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
      (A_in r).1 [] (A_in r).2 [])
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_sym_in_eq : ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs'.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs', x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hL_in_s : ∀ x ∈ inShrs', L' x.2.1 = L x.2.1)
    (h_no_pb_out : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false)
    (h_nn_adt_nil : (fd.params.zip arg_llbcs |>.flatMap
        fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
      (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt r q.1.2 q.2))
    (h_ext_ps_out : ∀ r' ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r' argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r' symShrs) ∗
        concreteProjShr γt r' (fd.params.zip arg_llbcs |>.flatMap
          (fun q => adtShrSlotsAt r' q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r' q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in) :
    iprop(rawShrTokBag (GF := GF) γt (shrTokAt r allShrs) ∗
      concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt r q.1.2 q.2)) ⊢
      iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (out_r ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
        shrTokBag γt L' S' out_r ls_out ∗ absProjShrOutputs γt S_sym' A_r.projs) := by
  iintro ⟨Hraw_all, Hps_in⟩
  let xs_r := inShrs'.filter fun x => x.1 == r
  let ls_out := dedupLoansN (xs_r.map (·.2.1))
  have hmap_xs : shrTokAt r (inShrs'.map fun x => (x.1, L' x.2.1, x.2.2)) =
      xs_r.map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2) := by
    dsimp only [shrTokAt, xs_r]
    suffices hgen : ∀ (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)),
        ((xs.map fun x => (x.1, L' x.2.1, x.2.2)).filter fun x => x.1 == r).map
          (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        (xs.filter fun x => x.1 == r).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2) from
      hgen inShrs'
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hxr : (x.1 == r) = Bool.true
      · simp [hxr, ih]
      · simp [hxr, ih]
  have hperm_r : (shrTokAt r allShrs).Perm
      (xs_r.map (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ++ shrTokAt r symShrs) := by
    rw [← shrTokAt_filter_nonStatic_eq hr_ns allShrs]
    have hin_eq : inShrs'.map (fun x => (x.1, L' x.2.1, x.2.2)) =
        inShrs'.map (fun x => (x.1, L x.2.1, x.2.2)) := by
      apply List.map_congr_left; intro x hx; rw [hL_in_s x hx]
    rw [← hmap_xs, hin_eq]
    have hp := ((hperm_all.filter (fun x => x.1 == r)).map
      fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))
    simpa [shrTokAt, List.filter_append, List.map_append] using hp
  ihave Hraw_p := (rawShrTokBag_perm hperm_r).mp $$ Hraw_all
  ihave Hraw_app := (rawShrTokBag_append_ns _ _).mp $$ Hraw_p
  icases Hraw_app with ⟨Htok_in, Htok_sym⟩
  have hnd_out : ls_out.Nodup := nodup_dedupLoansN _
  have hcov_out : ∀ ℓ, (out_r ℓ).isSome = Bool.true → ℓ ∈ ls_out := fun ℓ hs => by
    rw [hout_eq] at hs
    obtain ⟨x, hx, rfl⟩ := (shrFoldNested_isSome_iff xs_r ℓ).mp hs
    exact mem_dedupLoansN.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hS_xs : ∀ x ∈ xs_r, x.2.1 ∈ ls_out ∧ ∃ hv_s, S' x.2.1 = some (x.2.2.2, hv_s) := fun x hx => by
    have hx_m := (List.mem_filter.mp hx).1
    obtain ⟨_, hcx, hv_s, hSx⟩ := hin_shr_info x hx_m
    exact ⟨mem_dedupLoansN.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩), hv_s,
      (hS_old x.2.1 (State.containsLoan_of_containsLoanShr hcx)).trans hSx⟩
  have hiff := shrTokBag_shrFoldNested_iff_rawShrTokBag (GF := GF) (γt := γt) (L := L') (S := S')
    (xs := xs_r) (ls := ls_out) hnd_out (fun ℓ h => hcov_out ℓ (hout_eq.symm ▸ h)) hS_xs
  ihave Hbag := hiff.mpr $$ Htok_in
  irevert Hbag; rw [← hout_eq]; iintro Hbag
  iexists ls_out; isplitl []
  · ipureintro; exact ⟨hnd_out, hcov_out⟩
  · isplitl [Hbag]; iexact Hbag
    rw [hAr]; dsimp only
    iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym') (A_in r).2 (A_out r).2).mpr
    rw [absProjShrOutputs_nil_of_noProjBorrows h_no_pb_out]
    isplitr []
    · rw [absProjShrOutputs_congr_symCtx_nl (fun p hp _ => hS_sym_in_eq p hp)]
      iapply (h_ext_ps_out r hr (A_in r).1 [] (A_in r).2 [] hpin_nested)
      rw [h_nn_adt_nil]; isplitl [Htok_sym]; iexact Htok_sym; iexact Hps_in
    · ipureintro; trivial

private theorem flat_call_region_mut_in
    {γt : LLBC.ThreadId} {S_sym' : SymCtx} {r : RegionVar}
    {A_r : RegionAbs} {A_in A_out : RegionVar → List Val × List AbsProj}
    {fd : FunDecl} {v_ret_llbc : LLBC.Val} {symBs : List RetSymBLeafN}
    (noPureShr : Bool := Bool.false)
    (hAr : A_r = RegionAbs.mk A_r.absId [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (h_no_pl_in : ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false)
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hret_pm_in : ∀ r' (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      ∀ hvs : List DataVal,
        hvs.length = (llbcMutProjSlotsAt r' fd.retTy v_ret_llbc ++
          llbcNestedRetMutProjSlotsAt r' fd.retTy v_ret_llbc).length →
        absProjMutInputs (GF := GF) γt S_s (A_out r').2 hvs ⊢
          concreteProjMut γt r' (llbcMutProjSlotsAt r' fd.retTy v_ret_llbc ++
            llbcNestedRetMutProjSlotsAt r' fd.retTy v_ret_llbc) hvs)
    (hvs : List DataVal)
    (hlen_m : hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length) :
    absProjMutInputs (GF := GF) γt S_sym' A_r.projs hvs ⊢
      concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc) hvs := by
  have h_noPL := absProjMutInputs_of_noProjLoans (GF := GF) (γt := γt) (S_sym := S_sym') h_no_pl_in
  have happ := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
    (ps₀ := (A_in r).2) (ps₁ := (A_out r).2) (hvs₀ := []) (hvs₁ := hvs) (by rw [h_noPL.1]; rfl)
  rw [List.nil_append] at happ
  have hnil : llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc = [] :=
    llbcNestedParamMutSlotsAt_eq_nil_of_hasNestedMut_false (r := r) (v := v_ret_llbc) hnn_ret
  have h_ret := hret_pm_in r S_sym' hS_sym_sb hvs (by rw [hnil, List.append_nil]; exact hlen_m)
  rw [hnil, List.append_nil] at h_ret
  rw [hAr]; dsimp only
  exact (happ.mp.trans ((BI.sep_mono h_noPL.2.mp .rfl).trans BI.emp_sep.mp)).trans h_ret

private theorem flat_call_region_mut_out
    {γt : LLBC.ThreadId} {S_sym S_sym' : SymCtx} {r : RegionVar}
    {Ω_n : State} {A_r : RegionAbs} {A_in A_out : RegionVar → List Val × List AbsProj}
    {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    (noPureShr : Bool := Bool.false)
    (hr : r ∈ fd.regions)
    (hAr : A_r = RegionAbs.mk A_r.absId [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr)
    (hpin_nested : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
      (A_in r).1 [] (A_in r).2 [])
    (hS_sym_in_eq : ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (h_no_pb_out : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false)
    (hpb_len : (A_r.projs.filterMap AbsProj.projBorrowsSlotData?).length =
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)
    (h_nn_sym_nil : (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
      fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [])
    (h_ext_pm_out : ∀ r' ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r' argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r' q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r' q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r'
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r' q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r' q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs)
    (hvs : List DataVal)
    (hlen_o : hvs.length = (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length) :
    concreteProjMut (GF := GF) γt r
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
      absProjMutOutputs γt S_sym' A_r.projs hvs := by
  have h_out := concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows
    (GF := GF) (γt := γt) (S_sym := S_sym') (r := r) h_no_pb_out
  have hpb_in : hvs.length = ((A_in r).2.filterMap AbsProj.projBorrowsSlotData?).length := by
    have hout0 : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] := h_out.1
    have h1 : A_r.projs.filterMap AbsProj.projBorrowsSlotData? =
        (A_in r).2.filterMap AbsProj.projBorrowsSlotData? := by
      rw [hAr]; dsimp only; rw [List.filterMap_append, hout0, List.append_nil]
    rw [← h1, hpb_len]; exact hlen_o
  have hap := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
    (ps₀ := (A_in r).2) (ps₁ := (A_out r).2) (hvs₀ := hvs) (hvs₁ := []) hpb_in
  rw [List.append_nil] at hap
  have h_ext := h_ext_pm_out r hr (A_in r).1 [] (A_in r).2 [] hpin_nested hvs
    (by rw [h_nn_sym_nil, List.append_nil]; exact hlen_o)
  rw [h_nn_sym_nil, List.append_nil] at h_ext
  rw [← absProjMutOutputs_congr_symCtx_nl (fun p hp _ => hS_sym_in_eq p hp)] at h_ext
  have h_out2 : (emp : IProp GF) ⊢ absProjMutOutputs γt S_sym' (A_out r).2 [] := by
    iintro _; iapply h_out.2; dsimp only [concreteProjMut]; ipureintro; trivial
  rw [hAr]; dsimp only
  exact BI.sep_emp.mpr.trans ((BI.sep_mono h_ext h_out2).trans hap.mpr)

private theorem absMutLoanInputs_map_loans_nl {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots₀ : List (Loan × Ty)} {slots₁ : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      List.Forall₂ (fun a b => L a.1 = b.1 ∧ a.2 = b.2) slots₀ slots₁ →
      absMutLoanInputs (GF := GF) γt L slots₀ hvs = absMutLoanInputs γt id slots₁ hvs
  | [], [], [], .nil => rfl
  | [], [], _ :: _, .nil => rfl
  | _ :: _, _ :: _, [], .cons _ _ => rfl
  | (_, _) :: _, (_, _) :: _, _ :: _, .cons hhead htail => by
    obtain ⟨h1, h2⟩ := hhead
    dsimp only at h1 h2; subst h2
    simp only [absMutLoanInputs, id_eq, h1, absMutLoanInputs_map_loans_nl htail]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem activeLoanMutTys_eq_nil_of_clean :
    ∀ {v : Val}, (∀ ℓ, v.containsLoanMut ℓ = Bool.false) → activeLoanMutTys v = []
  | .loanMut ℓ _, hcm => by have := hcm ℓ; simp [Val.containsLoanMut] at this
  | .pair v₀ v₁, hcm => by
    simp only [activeLoanMutTys]
    exact List.append_eq_nil_iff.mpr
      ⟨activeLoanMutTys_eq_nil_of_clean (v := v₀) (fun ℓ => by
          have := hcm ℓ; simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at this; exact this.1),
       activeLoanMutTys_eq_nil_of_clean (v := v₁) (fun ℓ => by
          have := hcm ℓ; simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at this; exact this.2)⟩
  | .left v _, hcm | .right v _, hcm | .borrowMut _ v, hcm | .loanShr _ v, hcm =>
    activeLoanMutTys_eq_nil_of_clean (v := v) fun ℓ => by simpa [Val.containsLoanMut] using hcm ℓ
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl

private theorem flat_call_region_shr_flags
    {Ω_n : State} {r : RegionVar} {A_r : RegionAbs} {A_in A_out : RegionVar → List Val × List AbsProj}
    {fd : FunDecl} {argVals : List Val}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrs : List RetShrLeafN} {muts : List RetMutLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs' : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {req_r out_r : FracMap}
    (noPureShr : Bool := Bool.false)
    (hr : r ∈ fd.regions)
    (hAr : A_r = RegionAbs.mk A_r.absId [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr)
    (hreq_eq : req_r = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_eq : out_r = shrFoldNested (inShrs'.filter fun x => x.1 == r))
    (hpin_nested : ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
      (A_in r).1 [] (A_in r).2 [])
    (hb : RetOutBundleNested fd.retTy v_out A_out (fun _ => []) v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (h_no_bsr_out : ∀ v ∈ (A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false)
    (h_in_bsr : ∀ r' ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r' argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs', x.1 = r' ∧ x.2.1 = ℓ) :
    (∀ ℓ, (req_r ℓ).isSome = Bool.true → A_r.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, (out_r ℓ).isSome = A_r.containsTopBorrowShrRes ℓ) := by
  constructor
  · intro ℓ hsome; rw [hreq_eq] at hsome
    obtain ⟨_, hx, heq_l⟩ := (shrFoldNested_isSome_iff _ ℓ).mp hsome
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    dsimp only at heq_l; subst heq_l
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    have he_r' : e.ρ = r := by simpa using he_r
    rw [hAr]
    refine regionAbs_containsLoanShr_of_mem_vals (List.mem_append_right _
      ((hb.out_mem r _).mpr (.inl ⟨e, he_m, he_r', rfl⟩))) (by simp [Val.containsLoanShr])
  · intro ℓ; rw [hout_eq, hAr]
    change (shrFoldNested (inShrs'.filter fun x => x.1 == r) ℓ).isSome =
      ((A_in r).1 ++ (A_out r).1).any (Val.containsTopBorrowShrRes ℓ)
    have h2 : (A_out r).1.any (Val.containsTopBorrowShrRes ℓ) = Bool.false :=
      List.any_eq_false.mpr fun v hv hc => by rw [h_no_bsr_out v hv ℓ] at hc; cases hc
    have h1_eq : (A_in r).1.any (Val.containsTopBorrowShrRes ℓ) = (A_in r).1.any (Val.containsBorrowShrRes ℓ) := by
      have hgen : ∀ (xs : List Val), (∀ w ∈ xs, ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) →
          xs.any (Val.containsTopBorrowShrRes ℓ) = xs.any (Val.containsBorrowShrRes ℓ) := by
        intro xs hclean
        induction xs with
        | nil => rfl
        | cons v vs ih =>
          have htop := Val.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr (ℓ := ℓ)
            fun ℓ' => hclean v List.mem_cons_self ℓ'
          simp only [List.any_cons, htop]
          congr 1; exact ih fun w hw => hclean w (List.mem_cons_of_mem _ hw)
      exact hgen _ fun w hw =>
        (projInputsNested_vals_clean hpin_nested).1 w (List.mem_append_left _ hw) |>.2.2.1
    rw [List.any_append, h2, Bool.or_false, h1_eq]
    have hiff := h_in_bsr r hr (A_in r).1 [] (A_in r).2 [] hpin_nested ℓ
    rw [List.append_nil] at hiff
    cases hs : (shrFoldNested (inShrs'.filter fun x => x.1 == r) ℓ).isSome with
    | true =>
      obtain ⟨x, hx, rfl⟩ := (shrFoldNested_isSome_iff _ ℓ).mp hs
      obtain ⟨hx_m, hx_r⟩ := List.mem_filter.mp hx
      have hx_r' : x.1 = r := by simpa using hx_r
      exact (hiff.mpr ⟨x, hx_m, hx_r', rfl⟩).symm
    | false =>
      symm; apply Bool.eq_false_iff.mpr; intro htrue
      obtain ⟨x, hx_m, hx_r, rfl⟩ := hiff.mp htrue
      have hmem_f : x ∈ inShrs'.filter (fun x => x.1 == r) := List.mem_filter.mpr ⟨hx_m, by simp [hx_r]⟩
      have hsm := (shrFoldNested_isSome_iff (inShrs'.filter fun x => x.1 == r) x.2.1).mpr
        ⟨x, hmem_f, rfl⟩
      rw [hs] at hsm; cases hsm

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatch_activeBorrowMutTys_nl {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv → activeBorrowMutTys v = []
  | _, _, _, _, .sym _ _ _ _ _ | _, _, _, _, .borrowShr _ => rfl
  | _, _, _, _, .pair h₀ h₁ => by
    simp [activeBorrowMutTys, retUnfoldedValMatch_activeBorrowMutTys_nl h₀,
      retUnfoldedValMatch_activeBorrowMutTys_nl h₁]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatch_valHasNoLoanShr_nl {syms : List RetSymLeafN} {shrs : List RetShrLeafN} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatch syms shrs τ v u_pl hv → valHasNoLoanShr v = Bool.true
  | _, _, _, _, .sym _ _ _ _ _ | _, _, _, _, .borrowShr _ => rfl
  | _, _, _, _, .pair h₀ h₁ => by
    simp [valHasNoLoanShr, retUnfoldedValMatch_valHasNoLoanShr_nl h₀,
      retUnfoldedValMatch_valHasNoLoanShr_nl h₁]

theorem flat_call_region_pure
    {L L' : Loan → LLBC.Loan} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {fracsReq' fracsOut' : AbsId → FracMap}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {absIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs' : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {effBackHVs : List (BackClosure Eff)}
    (hlen_abs : absIds.length = fd.regions.length)
    (hlen_eff : effBackHVs.length = fd.regions.length)
    (_hwt_args : WellTypedArgs Ω_n fd.regions argVals (fd.params.map Prod.snd))
    (hpin_f : ∀ r ∈ fd.regions, ProjInputs Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 (A_in r).2)
    (hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [])
    (hpout_f : ProjOutput Ω_n fd.retTy v_out A_out)
    (htm_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hb : RetOutBundleNested fd.retTy v_out A_out (fun _ => []) v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hL_muts : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (_hS_sym_in_eq : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hback_new : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2)
    (hfracs_req_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsReq' aid = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hfracs_out_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsOut' aid = shrFoldNested (inShrs'.filter fun x => x.1 == r))
    (h_pb_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length)
    (h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys))
    (hL_not_in_r : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).1.flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (h_nn_sym_nil : ∀ r, (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
      fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [])
    {aid : AbsId} {r : RegionVar} {bhv : BackClosure Eff}
    (noPureShr : Bool := Bool.false)
    (hq : (aid, r, bhv) ∈ absIds.zip (fd.regions.zip effBackHVs)) :
    let A_r : RegionAbs := RegionAbs.mk aid [r]
      ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr
    r ∈ fd.regions ∧
    ρ_abs.getBack aid = some bhv ∧
    fracsReq' aid = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ∧
    fracsOut' aid = shrFoldNested (inShrs'.filter fun x => x.1 == r) ∧
    (∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false) ∧
    (∀ v ∈ (A_out r).1, ∀ ℓ, v.containsTopBorrowShrRes ℓ = Bool.false) ∧
    (∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false) ∧
    List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2)
      (regionAbsLoanMutTys A_r) (llbcLoansAt r fd.retTy v_ret_llbc) ∧
    List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      (llbcBorrowsOutListAt r fd.params arg_llbcs)
      (regionAbsBorrowMutTys A_r) ∧
    (A_r.projs.filterMap AbsProj.projLoansSlotData?).length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length ∧
    (A_r.projs.filterMap AbsProj.projBorrowsSlotData?).length =
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length := by
  intro A_r
  obtain ⟨k_idx, hk_len, hget⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_zip, hlen_abs, hlen_eff, Nat.min_self] at hk_len
  have hget_aid : absIds[k_idx]'(hlen_abs ▸ hk_len) = aid := by
    simpa [List.getElem_zip] using congrArg Prod.fst hget
  have hget_r : fd.regions[k_idx]? = some r := by
    have hr_g : (fd.regions.zip effBackHVs)[k_idx]'(by simp [hlen_eff, hk_len]) = (r, bhv) := by
      simpa [List.getElem_zip] using congrArg Prod.snd hget
    have := congrArg Prod.fst hr_g
    rw [List.getElem_zip] at this
    exact List.getElem?_eq_some_iff.mpr ⟨hk_len, this⟩
  have hr : r ∈ fd.regions := by
    obtain ⟨hk_lt, h_eq⟩ := List.getElem?_eq_some_iff.mp hget_r
    exact h_eq ▸ List.getElem_mem hk_lt
  have hmem_zip : (aid, r) ∈ absIds.zip fd.regions := by
    refine List.mem_iff_getElem.mpr ⟨k_idx, by simp [hlen_abs, hk_len], ?_⟩
    simp [List.getElem_zip, hget_aid, (List.getElem?_eq_some_iff.mp hget_r).2]
  have h_no_bms_out : ∀ v ∈ (A_out r).1, activeBorrowMutTys v = [] := fun v hv => by
    rcases (hb.out_mem r v).mp hv with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · have hsm := hb.shr_match e he
      cases hu : e.isUnfolded
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
        rw [hsm.1]; dsimp only [Val.mkSym]; cases e.τ.hasBorrows <;> rfl
      · simp only [hu, ↓reduceIte] at hsm
        dsimp only [activeBorrowMutTys]
        exact retUnfoldedValMatch_activeBorrowMutTys_nl hsm.2.2.2.2
    · rfl
  have h_no_pb_out : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false :=
    fun p hp => by
      obtain ⟨_, _, rfl, _⟩ := ProjOutput.projs_in_abs hpout_f r p hp; rfl
  have h_no_in_lm : ∀ v ∈ (A_in r).1, activeLoanMutTys v = [] := fun v hv =>
    activeLoanMutTys_eq_nil_of_clean
      ((projInputsNested_vals_clean (hpin_nested r hr)).1 v (List.mem_append_left _ hv) |>.2.2.2)
  have h_loans_slots : List.Forall₂ (fun a b => L' a.1 = b.1 ∧ a.2 = b.2)
      (regionAbsLoanMutTys A_r) (llbcLoansAt r fd.retTy v_ret_llbc) := by
    have hm_eq : regionAbsLoanMutTys A_r = (A_out r).1.flatMap activeLoanMutTys := by
      simp only [regionAbsLoanMutTys, A_r, List.flatMap_append]
      rw [List.flatMap_eq_nil_iff.mpr h_no_in_lm, List.nil_append]
    rw [hm_eq, hb.mut_out r, hb.mut_llbc r]
    suffices hgen : ∀ (ms : List RetMutLeafN), (∀ m ∈ ms, L' m.ℓ_out = m.ℓ_pl) →
        List.Forall₂ (fun (a : Loan × Ty) (b : LLBC.Loan × Ty) => L' a.1 = b.1 ∧ a.2 = b.2)
          (ms.map fun m => (m.ℓ_out, m.τ)) (ms.map fun m => (m.ℓ_pl, m.τ)) from
      hgen _ fun m hm => hL_muts m (List.mem_filter.mp hm).1
    intro ms hms; induction ms with
    | nil => exact .nil
    | cons m ms ih =>
      exact .cons ⟨hms m List.mem_cons_self, rfl⟩ (ih fun m' hm' => hms m' (List.mem_cons_of_mem _ hm'))
  have hbm_eq_r : regionAbsBorrowMutTys A_r = (A_in r).1.flatMap activeBorrowMutTys := by
    simp only [regionAbsBorrowMutTys, A_r, List.flatMap_append]
    rw [List.flatMap_eq_nil_iff.mpr h_no_bms_out, List.append_nil]
  have hbor_fa_orig_r := h_bor_fa r hr (A_in r).1 [] (A_in r).2 [] (hpin_nested r hr)
  rw [borrowsOutListAtNested_eq r fd.params arg_llbcs] at hbor_fa_orig_r
  have hbor_fa_L' : List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2)
      (llbcBorrowsOutListAt r fd.params arg_llbcs)
      (regionAbsBorrowMutTys A_r) := by
    rw [hbm_eq_r]
    suffices hgen : ∀ (kps : List (LLBC.Loan × Ty)) (sls : List (Loan × Ty)),
        List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2) kps sls →
        (∀ sl ∈ sls, L' sl.1 = L sl.1) →
        List.Forall₂ (fun kp sl => kp.1 = L' sl.1 ∧ kp.2 = sl.2) kps sls from
      hgen _ _ hbor_fa_orig_r (hL_not_in_r r hr)
    intro kps sls hfa hL_s
    induction hfa with
    | nil => exact .nil
    | @cons kp sl kps sls hhead htail ih =>
      exact .cons ⟨hhead.1.trans (hL_s sl List.mem_cons_self).symm, hhead.2⟩
        (ih fun sl' hsl' => hL_s sl' (List.mem_cons_of_mem _ hsl'))
  refine ⟨hr, hback_new _ hq, hfracs_req_eq aid r hmem_zip, hfracs_out_eq aid r hmem_zip,
    fun p hp => by obtain ⟨_, _, rfl, _⟩ := ProjInputs.projs_in_abs (hpin_f r hr) p hp; rfl,
    fun v hv ℓ => by
      rcases (hb.out_mem r v).mp hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · rfl
      · rfl,
    h_no_pb_out, h_loans_slots, hbor_fa_L', ?_, ?_⟩
  · have hin0 : (A_in r).2.filterMap AbsProj.projLoansSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨_, _, rfl, _⟩ := ProjInputs.projs_in_abs (hpin_f r hr) p hp; rfl
    simp only [A_r, List.filterMap_append, hin0, List.nil_append]
    exact projOutput_projLoansSlotData_len_nl hpout_f htm_ret
  · have hout0 : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨_, _, rfl, _⟩ := ProjOutput.projs_in_abs hpout_f r p hp; rfl
    simp only [A_r, List.filterMap_append, hout0, List.append_nil]
    have h_pb := h_pb_len r hr (A_in r).1 [] (A_in r).2 [] (hpin_nested r hr)
    rw [h_nn_sym_nil r, List.append_nil] at h_pb
    exact h_pb

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flat_call_region_step_head
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S_sym S_sym' : SymCtx}
    {ρ_abs : SemEnv Eff} {fracsReq' fracsOut' : AbsId → FracMap}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {absIds : List AbsId}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {muts : List RetMutLeafN} {shrs : List RetShrLeafN} {syms : List RetSymLeafN} {symBs : List RetSymBLeafN}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs' : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {effBackHVs : List (BackClosure Eff)}
    (hlen_abs : absIds.length = fd.regions.length)
    (hlen_eff : effBackHVs.length = fd.regions.length)
    (hwt_args : WellTypedArgs Ω_n fd.regions argVals (fd.params.map Prod.snd))
    (hpin_f : ∀ r ∈ fd.regions, ProjInputs Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 (A_in r).2)
    (hpin_nested : ∀ r ∈ fd.regions, ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [])
    (hpout_f : ProjOutput Ω_n fd.retTy v_out A_out)
    (htm_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hb : RetOutBundleNested fd.retTy v_out A_out (fun _ => []) v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hL_muts : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl)
    (hS_sym_in_eq : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hback_new : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2)
    (hfracs_req_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsReq' aid = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hfracs_out_eq : ∀ aid r, (aid, r) ∈ absIds.zip fd.regions →
      fracsOut' aid = shrFoldNested (inShrs'.filter fun x => x.1 == r))
    (h_in_bsr : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, (ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ) = Bool.true ↔
        ∃ x ∈ inShrs', x.1 = r ∧ x.2.1 = ℓ)
    (h_pb_len : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2))).length)
    (h_bor_fa : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      List.Forall₂ (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys))
    (hL_not_in_r : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).1.flatMap activeBorrowMutTys, L' p.1 = L p.1)
    (h_nn_sym_nil : ∀ r, (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
      fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [])
    {aid : AbsId} {r : RegionVar} {bhv : BackClosure Eff}
    (noPureShr : Bool := Bool.false)
    (hq : (aid, r, bhv) ∈ absIds.zip (fd.regions.zip effBackHVs)) :
    let A : RegionAbs := RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1)
      ((A_in r).2 ++ (A_out r).2) [] [] noPureShr
    ρ_abs.getBack aid = some bhv ∧
    (∀ ℓ, (fracsReq' aid ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
    (∀ ℓ, (fracsOut' aid ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
    (∀ hvs, absMutLoanInputs (GF := GF) γt L' (regionAbsLoanMutTys A) hvs ⊢
      absMutLoanInputs (GF := GF) γt id (llbcLoansAt r fd.retTy v_ret_llbc) hvs) ∧
    (llbcLoansAt r fd.retTy v_ret_llbc).length = A.numLoansMut ∧
    A.numBorrowsMut = (llbcBorrowsOutListAt r fd.params arg_llbcs).length ∧
    (A.projs.filterMap AbsProj.projLoansSlotData?).length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length ∧
    (A.projs.filterMap AbsProj.projBorrowsSlotData?).length =
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length ∧
    (∀ hvs, hvs.length = A.numBorrowsMut →
      concreteAbsMutOutputs (GF := GF) γt
        (llbcBorrowsOutListAt r fd.params arg_llbcs) hvs ⊢
        absMutBorrowOutputs γt L' (regionAbsBorrowMutTys A) hvs) ∧
    (∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true) := by
  intro A
  obtain ⟨hr, hback_q, hreq_eq, hout_eq, _, h_no_bsr_out, _,
      h_loans_slots, hbor_fa_L', hpl_len, hpb_len⟩ :=
    flat_call_region_pure (noPureShr := noPureShr) hlen_abs hlen_eff hwt_args hpin_f hpin_nested hpout_f htm_ret hb
      hL_muts hS_sym_in_eq hback_new hfracs_req_eq hfracs_out_eq h_pb_len h_bor_fa hL_not_in_r
      h_nn_sym_nil hq
  have ⟨hshr_req_f, hshr_out_f⟩ := flat_call_region_shr_flags (noPureShr := noPureShr) hr (A_r := A) rfl hreq_eq hout_eq
    (hpin_nested r hr) hb h_no_bsr_out h_in_bsr
  refine ⟨hback_q, hshr_req_f, hshr_out_f, ?_, h_loans_slots.length_eq.symm.trans (regionAbsLoanMutTys_length A),
    (regionAbsBorrowMutTys_length A).symm.trans hbor_fa_L'.length_eq.symm, hpl_len, hpb_len, ?_, ?_⟩
  · intro hvs; rw [absMutLoanInputs_map_loans_nl h_loans_slots]
  · intro hvs _; exact concreteAbsMutOutputs_ent_absMutBorrowOutputs hbor_fa_L'
  · intro w hw
    rcases List.mem_append.mp hw with hw_in | hw_out
    · exact valNoNestedLoanShr_of_containsLoanShr_false
        ((projInputsNested_vals_clean (hpin_nested r hr)).1 w (List.mem_append_left _ hw_in) |>.2.2.1)
    · rcases (hb.out_mem r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · have hsm := hb.shr_match e he
        cases hu : e.isUnfolded
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsm
          rw [hsm.1]; dsimp only [valNoNestedLoanShr, Val.mkSym]; cases e.τ.hasBorrows <;> rfl
        · simp only [hu, ↓reduceIte] at hsm
          exact retUnfoldedValMatch_valHasNoLoanShr_nl hsm.2.2.2.2
      · rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flat_call_region_step_mut
    {γt : LLBC.ThreadId}
    {S_sym S_sym' : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {symBs : List RetSymBLeafN}
    {aid : AbsId} {r : RegionVar}
    (noPureShr : Bool := Bool.false)
    (hr : r ∈ fd.regions)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hpin_nested : ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [])
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_in_eq : ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (h_no_pl_in : ∀ p ∈ (A_in r).2, p.isProjLoans = Bool.false)
    (h_no_pb_out : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false)
    (hpb_len : ((RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] [] noPureShr).projs.filterMap
      AbsProj.projBorrowsSlotData?).length =
      (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)
    (h_nn_sym_nil : (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
      fun q => llbcNestedParamMutSlotsSym r q.1.2 q.2.1 q.2.2) = [])
    (h_ext_pm_out : ∀ r' ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r' argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length = ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r' q.1.2 q.2)) ++
          (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r' q.1.2 q.2.1 q.2.2))).length →
        concreteProjMut (GF := GF) γt r'
          ((fd.params.zip arg_llbcs |>.flatMap (fun q => llbcMutProjSlotsAt r' q.1.2 q.2)) ++
           (fd.params.zip (argVals.zip arg_llbcs) |>.flatMap
            (fun q => llbcNestedParamMutSlotsSym r' q.1.2 q.2.1 q.2.2))) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in hvs)
    (hret_pm_in : ∀ r' (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      ∀ hvs : List DataVal,
        hvs.length = (llbcMutProjSlotsAt r' fd.retTy v_ret_llbc ++
          llbcNestedRetMutProjSlotsAt r' fd.retTy v_ret_llbc).length →
        absProjMutInputs (GF := GF) γt S_s (A_out r').2 hvs ⊢
          concreteProjMut γt r' (llbcMutProjSlotsAt r' fd.retTy v_ret_llbc ++
            llbcNestedRetMutProjSlotsAt r' fd.retTy v_ret_llbc) hvs) :
    let A : RegionAbs := RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1)
      ((A_in r).2 ++ (A_out r).2) [] [] noPureShr
    (∀ hvs, hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length →
      absProjMutInputs (GF := GF) γt S_sym' A.projs hvs ⊢
        concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc) hvs) ∧
    (∀ hvs, hvs.length = (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
      concreteProjMut (GF := GF) γt r
        (fd.params.zip arg_llbcs |>.flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
        absProjMutOutputs γt S_sym' A.projs hvs) := by
  intro A
  exact ⟨flat_call_region_mut_in (noPureShr := noPureShr) (A_r := A) rfl hnn_ret h_no_pl_in hS_sym_sb hret_pm_in,
    flat_call_region_mut_out (noPureShr := noPureShr) hr (A_r := A) rfl hpin_nested hS_sym_in_eq h_no_pb_out hpb_len h_nn_sym_nil h_ext_pm_out⟩

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flat_call_region_step_shr
    {γt : LLBC.ThreadId}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {Ω_n : State} {fd : FunDecl} {argVals : List Val} {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val}
    {A_in A_out : RegionVar → List Val × List AbsProj}
    {shrs : List RetShrLeafN} {symBs : List RetSymBLeafN}
    {shrRets symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs' : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {aid : AbsId} {r : RegionVar} {req_r out_r : FracMap}
    (noPureShr : Bool := Bool.false)
    (hr : r ∈ fd.regions)
    (hr_ns : r ≠ staticRegion)
    (hnn_ret : fd.retTy.hasNestedMut = Bool.false)
    (hpin_nested : ProjInputsNested Ω_n r argVals
      (fd.params.map Prod.snd) (A_in r).1 [] (A_in r).2 [])
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hS_sym_in_eq : ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hreq_eq : req_r = shrFoldNested ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_eq : out_r = shrFoldNested (inShrs'.filter fun x => x.1 == r))
    (h_no_pb_out : ∀ p ∈ (A_out r).2, p.isProjBorrows = Bool.false)
    (hshrRets_perm : shrRets.Perm
      ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeafN.shrRets))
    (hperm_all : (allShrs.filter (·.1 != staticRegion)).Perm
      (inShrs'.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_shr_info : ∀ x ∈ inShrs', x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hL_in_s : ∀ x ∈ inShrs', L' x.2.1 = L x.2.1)
    (h_nn_adt_nil : (fd.params.zip arg_llbcs |>.flatMap
        fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
      (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt r q.1.2 q.2))
    (h_ext_ps_out : ∀ r' ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsNested Ω_n r' argVals (fd.params.map Prod.snd)
        ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r' symShrs) ∗
        concreteProjShr γt r' (fd.params.zip arg_llbcs |>.flatMap
          (fun q => adtShrSlotsAt r' q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r' q.1.2 q.2)) ⊢
        absProjShrOutputs (GF := GF) γt S_sym projs_in)
    (hret_ps_in : ∀ r' (S_s : SymCtx), (∀ b ∈ symBs, S_s b.σ = some b.real) →
      absProjShrInputs (GF := GF) γt S_s (A_out r').2 ⊢
        rawShrTokBag γt (shrTokAt r' (symBs.flatMap RetSymBLeafN.shrRets)) ∗
          concreteProjShr γt r' (adtShrSlotsAt r' fd.retTy v_ret_llbc ++
            llbcNestedAdtShrSlotsAt r' fd.retTy v_ret_llbc)) :
    let A : RegionAbs := RegionAbs.mk aid [r] ((A_in r).1 ++ (A_out r).1)
      ((A_in r).2 ++ (A_out r).2) [] [] noPureShr
    (∀ ls_in,
      iprop(⌜ls_in.Nodup ∧ (∀ ℓ, (req_r ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ ∗
        shrTokBag (GF := GF) γt L' S' req_r ls_in ∗ absProjShrInputs γt S_sym' A.projs) ⊢
        iprop(rawShrTokBag γt (shrTokAt r shrRets) ∗
          concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc))) ∧
    (iprop(rawShrTokBag (GF := GF) γt (shrTokAt r allShrs) ∗
        concreteProjShr γt r (fd.params.zip arg_llbcs |>.flatMap fun q => adtShrSlotsAt r q.1.2 q.2)) ⊢
      iprop(∃ ls_out, ⌜ls_out.Nodup ∧ (∀ ℓ, (out_r ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
        shrTokBag γt L' S' out_r ls_out ∗ absProjShrOutputs γt S_sym' A.projs)) := by
  intro A
  exact ⟨fun ls_in => flat_call_region_shr_in (noPureShr := noPureShr) (A_r := A) (req_r := req_r) rfl hreq_eq hnn_ret hL_shrs
      hS_shrs hS_sym_sb hshrRets_perm hret_ps_in ls_in,
    flat_call_region_shr_out (noPureShr := noPureShr) hr hr_ns (A_r := A) (out_r := out_r) rfl hout_eq hpin_nested
      hS_old hS_sym_in_eq hperm_all hin_shr_info hL_in_s h_no_pb_out h_nn_adt_nil h_ext_ps_out⟩

end NestedCallPostAssign

/-! ## Section 5: `ShrSpineOK` Extraction for Input Projections -/

mutual
private theorem llbcTyList_hasShrBorrows_eq_of_eqUpToRegions_ct :
    ∀ {τs τs' : LLBC.TyList}, LLBC.TyList.EqUpToRegions τs τs' → τs.hasShrBorrows = τs'.hasShrBorrows
  | _, _, .nil => rfl
  | _, _, .cons h₀ h₁ => by
    simp [LLBC.TyList.hasShrBorrows, llbcTy_hasShrBorrows_eq_of_eqUpToRegions_ct h₀,
      llbcTyList_hasShrBorrows_eq_of_eqUpToRegions_ct h₁]

private theorem llbcAdtSpec_hasShrBorrows_eq_of_eqUpToRegions_ct :
    ∀ {s s' : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s s' → s.hasShrBorrows = s'.hasShrBorrows
  | _, _, .mk _ hargs => by
    simp [LLBC.AdtSpec.hasShrBorrows, llbcTyList_hasShrBorrows_eq_of_eqUpToRegions_ct hargs]

private theorem llbcTy_hasShrBorrows_eq_of_eqUpToRegions_ct :
    ∀ {τ τ' : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ τ' → τ.hasShrBorrows = τ'.hasShrBorrows
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _ | _, _, .ref _ _ _ => rfl
  | _, _, .unsafeCell h | _, _, .refMut _ _ h => by
    simp [LLBC.Ty.hasShrBorrows, llbcTy_hasShrBorrows_eq_of_eqUpToRegions_ct h]
  | _, _, .pair h₀ h₁ | _, _, .sum h₀ h₁ => by
    simp [LLBC.Ty.hasShrBorrows, llbcTy_hasShrBorrows_eq_of_eqUpToRegions_ct h₀,
      llbcTy_hasShrBorrows_eq_of_eqUpToRegions_ct h₁]
  | _, _, .adt h_adt => llbcAdtSpec_hasShrBorrows_eq_of_eqUpToRegions_ct h_adt
end

private theorem hasShrBorrows_eq_of_eqUpToRegions_ct {τ τ' : Ty} (h : EqUpToRegions τ τ') :
    τ.hasShrBorrows = τ'.hasShrBorrows := by
  induction h with
  | bool | int | unit | rawPtr | ref => rfl
  | unsafeCell _ ih | refMut _ _ _ ih => simp [Ty.hasShrBorrows, ih]
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [Ty.hasShrBorrows, ih₀, ih₁]
  | adt h_adt => exact llbcAdtSpec_hasShrBorrows_eq_of_eqUpToRegions_ct h_adt

private theorem shrSpineOK_eq_of_eqUpToRegions_ct {τ τ' : Ty} (h : EqUpToRegions τ τ') (v : LLBC.Val) :
    ShrSpineOK τ v = ShrSpineOK τ' v := by
  induction h generalizing v with
  | bool | int | unit | rawPtr | unsafeCell | adt | ref | refMut => rfl
  | pair _ _ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ => simp [ShrSpineOK, ih₀ v₀, ih₁ v₁]
    | _ => simp [ShrSpineOK]
  | sum _ _ ih₀ ih₁ =>
    cases v with
    | left v₀ _ => exact ih₀ v₀
    | right v₁ _ => exact ih₁ v₁
    | _ => simp [ShrSpineOK]

theorem valMatchesLLBCOwn_projInput_shrSpine
    {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {ρ_arg : DataEnv} {u : LLBC.Val} {hv : DataVal}
      {vals : List Val} {projs : List AbsProj},
      ValMatchesLLBCOwn L S ρ_arg v u hv S_sym →
      ProjInput Ω r v τ vals projs →
      ∀ p ∈ projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)
  | _, _, _, _, _, _, _, _, .ignore _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, _, _, _, _, _, hm, .pair h₀ h₁, p, hp, hnp => by
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact valMatchesLLBCOwn_projInput_shrSpine hm₀ h₀ p hp₀ hnp
    · exact valMatchesLLBCOwn_projInput_shrSpine hm₁ h₁ p hp₁ hnp
  | _, _, _, _, _, _, _, hm, .sumLeft hinner _ _, p, hp, hnp => by
    rcases hm with ⟨u₀, _, hv₀, rfl, _, rfl, hm₀⟩
    exact valMatchesLLBCOwn_projInput_shrSpine hm₀ hinner p hp hnp
  | _, _, _, _, _, _, _, hm, .sumRight hinner _ _, p, hp, hnp => by
    rcases hm with ⟨u₁, _, hv₁, rfl, _, rfl, hm₁⟩
    exact valMatchesLLBCOwn_projInput_shrSpine hm₁ hinner p hp hnp
  | _, _, _, _, _, _, _, _, .shared _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, _, _, _, _, _, _, .sharedOpaque _ _ _ _ _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, _, _, _, _, _, _, .sharedNested _ hunf_in _ _ hinner, p, hp, _ => by
    rw [projInput_projs_eq_nil_of_canUnfoldShared hinner hunf_in] at hp; cases hp
  | _, _, _, _, _, _, _, _, .mut _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, ρ_arg, u, hv, _, _, hm, .symProj _ _ heq _ _, p, hp, _ => by
    rcases hm with ⟨shrOrig, _, hS, hty, _⟩
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨.owned u shrOrig, hS, fun hno => ?_⟩
    dsimp only [AbsProj.ty, SymReal.lv] at hno ⊢
    rw [← shrSpineOK_eq_of_eqUpToRegions_ct heq]
    exact ShrSpineOK_of_SymTyMatchesOwn hty (by rw [hasShrBorrows_eq_of_eqUpToRegions_ct heq]; exact hno)

theorem valMatchesLLBCOwn_projInputNested_shrSpine
    {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {ρ_arg : DataEnv} {u : LLBC.Val} {hv : DataVal}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ValMatchesLLBCOwn L S ρ_arg v u hv S_sym →
      ProjInputNested Ω r allowAny v τ dir nest projs pipe →
      ∀ p ∈ projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)
  | _, _, _, _, _, _, _, _, _, _, hm, .base hb, p, hp, hnp =>
    valMatchesLLBCOwn_projInput_shrSpine hm hb p hp hnp
  | _, _, _, _, _, _, _, _, _, _, hm, .pair h₀ h₁, p, hp, hnp => by
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact valMatchesLLBCOwn_projInputNested_shrSpine hm₀ h₀ p hp₀ hnp
    · exact valMatchesLLBCOwn_projInputNested_shrSpine hm₁ h₁ p hp₁ hnp
  | _, _, _, _, _, _, _, _, _, _, hm, .sumLeft hinner _ _, p, hp, hnp => by
    rcases hm with ⟨u₀, _, hv₀, rfl, _, rfl, hm₀⟩
    exact valMatchesLLBCOwn_projInputNested_shrSpine hm₀ hinner p hp hnp
  | _, _, _, _, _, _, _, _, _, _, hm, .sumRight hinner _ _, p, hp, hnp => by
    rcases hm with ⟨u₁, _, hv₁, rfl, _, rfl, hm₁⟩
    exact valMatchesLLBCOwn_projInputNested_shrSpine hm₁ hinner p hp hnp
  | _, _, _, _, _, _, _, _, _, _, hm, .mutNested _ _ _ hinner, p, hp, hnp => by
    rcases hm with ⟨u_in, rfl, hm_in⟩
    split at hp
    · cases hp
    · exact valMatchesLLBCOwn_projInputNested_shrSpine hm_in hinner p hp hnp
  | _, _, _, _, u, hv, _, _, _, _, hm, .symProjInner _ _ heq _, p, hp, _ => by
    rcases hm with ⟨shrOrig, _, hS, hty, _⟩
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨.owned u shrOrig, hS, fun hno => ?_⟩
    dsimp only [AbsProj.ty, SymReal.lv] at hno ⊢
    rw [← shrSpineOK_eq_of_eqUpToRegions_ct heq]
    exact ShrSpineOK_of_SymTyMatchesOwn hty (by rw [hasShrBorrows_eq_of_eqUpToRegions_ct heq]; exact hno)

theorem valMatchesLLBCOwn_projInputsNested_shrSpine
    {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {us : List (LLBC.Val × DataVal)}
      {dir nest : List Val} {projs pipe : List AbsProj},
      (∀ q ∈ vs.zip us, ∃ ρ_arg, ValMatchesLLBCOwn L S ρ_arg q.1 q.2.1 q.2.2 S_sym) →
      vs.length = us.length →
      ProjInputsNested Ω r vs τs dir nest projs pipe →
      ∀ p ∈ projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)
  | [], [], _, _, _, _, _, _, _, .nil, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _ :: _, _ :: _, [], _, _, _, _, _, hlen, .cons _ _, _, _, _ => by cases hlen
  | v :: vs, τ :: τs, (u, hv) :: us, _, _, _, _, hm, hlen, .cons hh ht, p, hp, hnp => by
    obtain ⟨ρ_arg, hm_hd⟩ := hm (v, (u, hv)) (by simp)
    have hm_tl : ∀ q ∈ vs.zip us, ∃ ρ_arg, ValMatchesLLBCOwn L S ρ_arg q.1 q.2.1 q.2.2 S_sym :=
      fun q hq => hm q (by simp [hq])
    rcases List.mem_append.mp hp with hp_hd | hp_tl
    · exact valMatchesLLBCOwn_projInputNested_shrSpine hm_hd hh p hp_hd hnp
    · exact valMatchesLLBCOwn_projInputsNested_shrSpine hm_tl (by simp at hlen; exact hlen) ht p hp_tl hnp

theorem ownValFrac_list_valMatchesLLBC_peek {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} :
    ∀ (xs : List (Val × FracMap × LLBC.Val × DataVal × PL.PLVal × LLBC.Unnamed)),
      ([∗list] p ∈ xs,
        LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
        symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
        (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ⊢
      ([∗list] p ∈ xs,
        LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
        symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
        (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ∗
      ⌜∀ p ∈ xs, ∃ ρ_arg, ValMatchesLLBCOwn L S ρ_arg p.1 p.2.2.1.stripShrLoans p.2.2.2.1 S_sym⌝
  | [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; intro _ hm; cases hm
  | x :: xs => by
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨⟨Hc, Ha, Hs, Hvf_ex⟩, Htl⟩
    have Hvf_rw :
        (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg x.2.1 x.1 x.2.2.1 x.2.2.2.1 S_sym) ⊢
          ∃ ρ_arg f_loan, OwnValLoanFrac (GF := GF) γt L S ρ_arg x.2.1 f_loan x.1 x.2.2.1 x.2.2.2.1 S_sym := by
      dsimp only [OwnValFrac]; iintro H'; iexact H'
    icases Hvf_rw $$ Hvf_ex with ⟨%ρ_arg, %fl, Hvf⟩
    ihave %hm_x := OwnValLoanFrac.valMatchesLLBC $$ Hvf
    icases (ownValFrac_list_valMatchesLLBC_peek xs) $$ Htl with ⟨Htl', %hm_xs⟩
    isplitl [Hc Ha Hs Hvf Htl']
    · iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hc Ha Hs Hvf]
      · isplitl [Hc]; · iexact Hc
        isplitl [Ha]; · iexact Ha
        isplitl [Hs]; · iexact Hs
        · have Hvf_back :
              OwnValLoanFrac (GF := GF) γt L S ρ_arg x.2.1 fl x.1 x.2.2.1 x.2.2.2.1 S_sym ⊢
                ∃ ρ_arg', OwnValFrac (GF := GF) γt L S ρ_arg' x.2.1 x.1 x.2.2.1 x.2.2.2.1 S_sym := by
            dsimp only [OwnValFrac]; iintro H'; iexists ρ_arg, fl; iexact H'
          iapply Hvf_back $$ Hvf
      · iexact Htl'
    · ipureintro
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_tl
      · exact ⟨ρ_arg, hm_x⟩
      · exact hm_xs p hp_tl

end LeanDev.LLBCSharp.IrisWP
