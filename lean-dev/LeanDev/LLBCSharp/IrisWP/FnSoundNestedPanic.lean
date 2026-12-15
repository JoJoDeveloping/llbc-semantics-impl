import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedMultiWait
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetPipe
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetHelpers
import LeanDev.LLBCSharp.StateWF.PanicWF

/-!
# Stage 1a & Stage 1b Panic-Exit Soundness (`FnSoundNestedPanic`)

Companion module to `FnSoundNestedMain` proving callee `.eff .panic` and `.eff .abort` exit
extraction into `funSpecPostNested`:
1. `finalSymPanic_env_extract`: pure `.bot`-return-state environment decomposition of
   `OwnStateNestedBaseFrameAt` at `fd_sym.finalSymState (.bot fd_sym.retTy) A_sig`.
2. `finalSymPanic_mk_exit_to_funSpecPostNested` & `finalSym_mk_exit_to_funSpecPostNested`:
   Stage 1a `FinalSymPanic.mk` (`.panic`) + `FinalSym.mk` (`.ret`) + `.abort` exit soundness.
3. `finalSymPanic_mkNested_exit_to_funSpecPostNested`: Stage 1b `FinalSymPanic.mkNested`
   `.panic`-branch exit soundness over `buildNestedAbsList` / `pairRegionsWithNestedBacks`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Stage 1a `FinalSymPanic.mk` Exit Soundness -/

section Stage1aPanicExit

private theorem retProjBundleNested_emp_p (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) :
    RetProjBundleNested L S S_sym .unit (fun _ => ([], [])) (fun _ => [])
      (.lit .unit) (.lit .unit) (retShrEnvFold []) FracMap.empty [] [] [] [] [] :=
  { ty_match := .plain rfl .unit, shr_match := .nil, f_bor_eq := rfl, f_loan_empty := rfl,
    shrs_nodup := .nil, shr_LS := by nofun, v_in_noBorrowMut := by nofun, symB_S := by nofun,
    nestedSymB_S := by nofun, shrRets_perm := .nil, mut_llbc := fun _ => rfl, mut_out := fun _ => rfl,
    mut_nested_props := by nofun,
    out_mem := fun _ _ => Iff.intro (fun h => by cases h) (fun h => by rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h),
    out_projs_mem := fun _ _ => Iff.intro (fun h => by cases h) (fun ⟨_, h, _⟩ => by cases h),
    pipe_projs_eq := fun _ => rfl, pipe_llbc_eq := fun _ => rfl, projLoans_len := fun _ => rfl }

private theorem regionPoolInFrac_le_pool_emp_p (shrs : List InitShrLeaf)
    (fracsAbsReq : AbsId → FracMap) (f_pool : FracMap) (r : RegionVar) (id_r : AbsId) (ℓ : Loan) :
    optQpLe (regionPoolInFrac [] shrs fracsAbsReq f_pool r id_r ℓ) (f_pool ℓ) := by
  dsimp only [regionPoolInFrac]
  by_cases hm_ret : ℓ ∈ ((([] : List RetShrLeaf).filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret)
  · cases hm_ret
  · simp only [hm_ret, ↓reduceIte]
    by_cases hm_ext : ℓ ∈ ((shrs.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext)
    · simp only [hm_ext, ↓reduceIte]; exact optQpLe_refl _
    · simp only [hm_ext, ↓reduceIte]; exact optQpLe_none _

theorem finalSymPanic_mk_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E) {CtxInv : NestedResCtx GF → State → Prop}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    {prog : Prog} {fd : LLBC.FunDecl} {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (_hlen_llbcs : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ Ω' Ω₁_p : State}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hfinal_p : FinalSymPanic (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁_p)
    {k_p : ContITree Eff (FnOutcome Eff)}
    (hrel_p : StateRelITree Ω' Ω₁_p (finalContPanicITree (toSymbolicFunDecl fd) absIds) k_p)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup) (hwf_reg : (toSymbolicFunDecl fd).regionsStaticWF = Bool.true)
    {A_out : RegionVar → List Val × List AbsProj}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs
      i.shrArgs muts paramShrs syms symBs)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2))
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    {ρ' : SemEnv Eff} {ctx' : NestedResCtx GF}
    (hrwf' : NestedReorgBaseWF Ω' ρ') (hctx' : CtxInv ctx' Ω') :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt γt E (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx' Ω' ρ' (initExtSymCtx symBs) -∗
      LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (k_p ρ') i.Ψ_itree -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof (.val (.eff .panic)))
        st E (funSpecPostNested γt E i) := by
  let fd_sym := toSymbolicFunDecl fd
  have hlen_abs : absIds.length = fd_sym.regions.length := InitSym.regions_length hinit
  have hnd_abs : absIds.Nodup := InitSym.absIds_nodup hinit
  obtain ⟨hmap_m, hmap_s⟩ := InitParamsBundle.maps_agree_ns hb hdisjExt
  cases hfinal_p with
  | mkNested hne _ _ _ _ _ _ _ _ _ _ _ => exact absurd hnested hne
  | @mk A_sig hA_sig _ _ hnoStaticReg _ =>
    have hA_sig' : A_sig = (absIds.zip fd_sym.regions).map (fun p =>
        RegionAbs.mk p.1 [p.2] (A_ext p.2).1 (A_ext p.2).2 [] [] Bool.false) := by
      rw [hA_sig]
      exact List.map_congr_left fun p _ => rfl
    iintro Hfr Hwp
    iapply LLBC.Iris.LUpd_lwp
    imod (hstateRel hsub hrel_p hrwf' hctx') $$ Hfr Hwp with ⟨%ρ₁, %ctx₁, %⟨hrwf₁, _⟩, Hfr₁, Hwp₁⟩
    icases (finalSymPanic_env_extract hnodupVars hb.symBs_ext_nodup hrwf₁) $$ Hfr₁ with
      ⟨%L, %S, %S_sym, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %edges,
        %⟨hS_ext, hls_nd, hcov_pool, _hshr_a, hqt, hL_ext, hS_ext_map,
          hedges, hfout_dom, hdag, _⟩,
        Hpool, Habs⟩
    have hedges_nil : edges = [] := by
      cases hedges_eq : edges with
      | nil => rfl
      | cons e es =>
        exfalso
        obtain ⟨_, ⟨C, hC_mem, _, hC_waits⟩⟩ := hedges e (hedges_eq ▸ .head _)
        rw [FunDecl.finalSymState_abs, hA_sig'] at hC_mem
        rcases List.mem_map.mp hC_mem with ⟨_, _, rfl⟩
        cases hC_waits
    irevert Habs; rw [hedges_nil]; iintro Habs
    have hA_ids : A_sig.map RegionAbs.absId = absIds := by
      rw [hA_sig', List.map_map]
      have heq_map : (RegionAbs.absId ∘ fun (p : AbsId × RegionVar) =>
          RegionAbs.mk p.1 [p.2] (A_ext p.2).1 (A_ext p.2).2 [] [] Bool.false) = Prod.fst := rfl
      rw [heq_map, List.map_fst_zip (Nat.le_of_eq hlen_abs)]
    have hA_nd : (A_sig.map RegionAbs.absId).Nodup := hA_ids ▸ hnd_abs
    have hb_ret_emp := retProjBundleNested_emp_p L S S_sym
    have hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
        (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
        (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)) := fun r w hw =>
      (hb.ext_mem r w).mp hw |>.elim .inl fun ⟨m, _, _, h⟩ => .inr ⟨m.ℓ_ext, m.τ, h⟩
    have hB_shape : ∀ B ∈ A_sig,
        (∃ id_b r_b, (id_b, r_b) ∈ absIds.zip fd_sym.regions ∧ B.absId = id_b ∧
          ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
            ∃ w ∈ ([] : List Val) ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
        (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false) := fun B hB => by
      rw [hA_sig'] at hB; rcases List.mem_map.mp hB with ⟨⟨id_b, r_b⟩, hz, rfl⟩
      exact .inl ⟨id_b, r_b, hz, rfl, fun _ hc => List.any_eq_true.mp hc⟩
    have hmain_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions → ∃ A ∈ A_sig, A.absId = id_r :=
      fun id_r r hz => ⟨_, hA_sig' ▸ List.mem_map.mpr ⟨(id_r, r), hz, rfl⟩, rfl⟩
    obtain ⟨_, _, hfa_in⟩ := finalSym_absFrac_values_gen hb_ret_emp hb.shrs_ext_nodup
      hext_shr_mem hlen_abs hnd_abs hnodupReg hnoStaticReg (by nofun) hA_nd hfout_dom hB_shape hmain_mem
    have hnd_pairs_r : ((absIds.zip fd_sym.regions).map Prod.snd).Nodup := by
      rw [List.map_snd_zip (Nat.le_of_eq hlen_abs.symm)]; exact hnodupReg
    ihave Hpools := shrTokBag_split_regions_ns (shrs_ret := []) hls_nd hcov_pool .nil hb.shrs_ext_nodup
      (by nofun) hnd_pairs_r
      (fun p hp => ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hp).2)
      (fun ⟨id_r, r⟩ _ ℓ => regionPoolInFrac_le_pool_emp_p paramShrs.flatten fracsAbsReq f_pool r id_r ℓ) $$ Hpool
    irevert Habs; rw [hA_sig']; unfold OwnAbsListNested; rw [BI.BigSepL.bigSepL_map]; iintro Habs
    have hA_ext_noLoan : ∀ r w, w ∈ (A_ext r).1 → activeLoanMutTys w = [] := fun r w hw => by
      rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [activeLoanMutTys]
    have hprojs_ext_only : ∀ r p, p ∈ (A_ext r).2 → ∃ σ τ, p = .projBorrows σ τ [r] := fun r p hp => by
      rw [hb.ext_projs_eq] at hp
      rcases List.mem_map.mp hp with ⟨b, _, rfl⟩; exact ⟨b.σ_ext, b.τ, rfl⟩
    have hctx_ct : ∀ p ∈ absIds.zip fd_sym.regions, ctx₁.childTys p.1 = [] := fun p hp => by
      have hP := hdag (RegionAbs.mk p.1 [p.2] (A_ext p.2).1 (A_ext p.2).2 [] [] Bool.false)
        (by rw [hA_sig']; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [NestedResCtx.childTys, hP.2.2.2, RegionAbs.consumers]
    have Hloop : ∀ (qs : List (AbsId × RegionVar)),
        (∀ p ∈ qs, p ∈ absIds.zip fd_sym.regions) →
        ([∗list] x ∈ qs, OwnAbsEntryNested (GF := GF) (Eff := Eff) γt E L S S_sym ρ₁ ctx₁
            (fracsAbsReq x.1) (fracsAbsOut x.1)
            (RegionAbs.mk x.1 [x.2] (A_ext x.2).1 (A_ext x.2).2 [] [] Bool.false)
            (edgesExtraOuts [] x.1) (edgesExtraIns [] x.1)
            (edgesExtraShrOuts [] x.1) (edgesExtraShrIns [] x.1)) ∗
          ([∗list] x ∈ qs, shrTokBag γt L S
            (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool x.2 x.1)
            (regionPoolInLs [] paramShrs.flatten x.2)) ⊢
          [∗list] p ∈ qs, ∃ v_back, ⌜ρ₁.getBack p.1 = some v_back⌝ ∗
            ConcreteAbsInterpProjG (GF := GF) γt E p.2
              [] [] []
              (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.2 q.1.2 q.2))
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.2 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.2 q.1.2 q.2)
              [] (shrTokAt p.2 i.shrArgs) v_back (LeanDev.ITree.Iris.pureShrM GF Eff) := by
      intro qs
      induction qs with
      | nil => intro _; iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons hd tl ih =>
        rcases hd with ⟨id_r, r⟩
        intro hmem
        have hz : (id_r, r) ∈ absIds.zip fd_sym.regions := hmem (id_r, r) (.head _)
        have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hz).2
        iintro ⟨Habs_l, Hpool_l⟩
        icases BI.BigSepL.bigSepL_cons.mp $$ Habs_l with ⟨Habs_hd, Habs_tl⟩
        icases BI.BigSepL.bigSepL_cons.mp $$ Hpool_l with ⟨Hpool_hd, Hpool_tl⟩
        irevert Habs_hd Hpool_hd; dsimp only; iintro Habs_hd Hpool_hd
        icases ownAbsEntryNested_extract_qreq_dom_static $$ Habs_hd with ⟨Habs_hd, %hqreq_dom⟩
        have hreq_le : ∀ ℓ, optQpLe (fracsAbsReq id_r ℓ)
            (FracMap.add (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool r id_r)
              (retShrFold (([] : List RetShrLeaf).filter fun e => e.ρ == r)) ℓ) := by
          intro ℓ
          cases hq : fracsAbsReq id_r ℓ with
          | none => exact optQpLe_none _
          | some _ =>
            exfalso
            have hcls := hqreq_dom ℓ (by rw [hq]; rfl)
            dsimp only [RegionAbs.containsLoanShr] at hcls
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hcls
            rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hwc
        have hshr_perm_out : (shrTokAt r i.shrArgs).Perm
            (((paramShrs.flatten.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
              shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) := by
          have h1 := shrTokAt_perm r hb.shrArgs_perm
          rw [shrTokAt_append_ns] at h1
          simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
        have hbor_noBor : ∀ p ∈ ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2),
            p.2.hasBorrows = Bool.false := by
          intro p hp
          rw [hb.mut_llbc r] at hp
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
          exact hb.mut_noBor m (List.mem_filter.mp hm).1
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Habs_hd Hpool_hd]
        · ihave Houter := outer_entry_to_ConcreteAbsInterpOuterNestedG
            (GF := GF) (E := E) (ρ₁ := ρ₁)
            (resBor := fun _ _ _ => iprop(emp)) (resLoan := fun _ _ _ _ => iprop(emp))
            (outerChildEdge := fun _ _ _ => iprop(emp)) (outerChildEdgeShr := fun _ _ => iprop(emp))
            (waitingInners := []) (A_out_ret_vals := []) (A_out_ret_projs := [])
            (outerEdgeOutTys := []) (edges := [])
            (muts_ret := []) (shrs_ret := []) (symBs_ret := []) (nestedSymBs_ret := [])
            (shrRets := []) (loansIn := []) (projMutIn := []) (projShrIn := [])
            hne_r (show ctx₁.childTys id_r = [] from hctx_ct (id_r, r) hz) rfl
            (by iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
            (by iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
            (fun _ _ _ _ _ _ => by iintro _; ipureintro; trivial)
            (by nofun) (by nofun) (hA_ext_noLoan r) rfl rfl (hb.mut_llbc r) (hb.mut_ext r)
            (fun m hm hne_m => hL_ext m.ℓ_ext m.ℓ_pl ((hmap_m m hm).2.2.1 hne_m))
            (by nofun) (hprojs_ext_only r)
            (fun hvs hlen => by
              rw [List.eq_nil_of_length_eq_zero hlen]
              dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial)
            (by dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial)
            (hpmut_ext r S_sym hS_ext) (hpshr_ext r S_sym hS_ext)
            .nil hshr_perm_out hreq_le
            (fun e hei hr_e => by
              have hne_e : e.ρ ≠ staticRegion := hr_e.symm ▸ hne_r
              dsimp only [regionPoolInFrac]
              have hnm : e.ℓ_ext ∉ ((([] : List RetShrLeaf).filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret) := by
                nofun
              have hmem_ext : e.ℓ_ext ∈ ((paramShrs.flatten.filter fun x => x.ρ == r).map InitShrLeaf.ℓ_ext) :=
                List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hei, beq_iff_eq.mpr hr_e⟩, rfl⟩
              simp only [hnm, ↓reduceIte, hmem_ext]
              have h_ext_q : shrExtFullFold paramShrs.flatten e.ℓ_ext = some e.q.toShrFrac :=
                shrExtFullFold_apply_mem_nonStatic hb.shrs_ext_nodup hei hne_e
              have hft := (hqt e.ℓ_ext e.q.toShrFrac h_ext_q).2.2
              rw [hfa_in id_r r hz e hei hr_e] at hft
              exact hft)
            (by nofun) .nil
            (fun e hei hne_e => ⟨hL_ext e.ℓ_ext e.ℓ_pl ((hmap_s e hei).2.2.1 hne_e),
              hS_ext_map e.ℓ_ext (e.u_pl, e.hv) ((hmap_s e hei).2.2.2.2.2.2.1 hne_e)⟩)
            hb.shrs_ext_nodup (by nofun) rfl (hb.projBorrows_len r)
            (fun w hw e _ _ => by
              rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
            (fun w hw _ hc => by
              rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hc)
            Bool.false $$ [Habs_hd Hpool_hd]
          · isplitl [Habs_hd]; · dsimp only [List.nil_append]; iexact Habs_hd
            · iexact Hpool_hd
          icases Houter with ⟨%v_b, %hvb, Hout_c⟩
          iexists v_b
          isplitl []; · ipureintro; exact hvb
          iapply (concreteAbsInterpOuterNestedG_to_concreteProjG_panic hbor_noBor)
          irevert Hout_c
          simp only [shrTokAt, List.filter_nil, List.map_nil, Bool.not_false, Bool.true_and, fd_sym]
          iintro Hout_c; iexact Hout_c
        · iapply ih (fun q hq => hmem q (.tail _ hq)); iframe Habs_tl Hpool_tl
    ihave Hconcs_zip := Hloop (absIds.zip fd_sym.regions) (fun _ h => h) $$ [Habs Hpools]
    · iframe Habs Hpools
    icases bigSepL_zip_extract_backs_p (P := fun r b =>
        ConcreteAbsInterpProjG (GF := GF) γt E r [] [] []
          (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2))
          ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
          ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
          [] (shrTokAt r i.shrArgs) b (LeanDev.ITree.Iris.pureShrM GF Eff))
      hlen_abs $$ Hconcs_zip with ⟨%bs, %⟨hblen, hlook⟩, Hconcs⟩
    have hconcs_lift : ∀ (qs : List (RegionVar × BackClosure Eff)),
        ([∗list] p ∈ qs,
          ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
            (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2))
            (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2))
            (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2))
            [] (shrTokAt p.1 i.shrArgs) p.2 (LeanDev.ITree.Iris.pureShrM GF Eff)) ⊢
        ([∗list] p ∈ qs,
          ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
            (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2))
            (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2))
            (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2))
            [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
      intro qs
      rcases hshr_pure with ⟨hno_shr, hnil⟩ | hpure
      · induction qs with
        | nil => exact .rfl
        | cons q qs ih =>
          iintro H
          icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hhd]
          · dsimp only [ConcreteAbsInterpProjG]
            isplit
            · iintro _ _
              imodintro
              rw [hnil]
              isplitl []
              · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
              · iapply (concreteProjShr_flatMap_emp_of_all_hasShrBorrows_false γt q.1 hno_shr)
                ipureintro; trivial
            · icases BI.and_elim_r $$ Hhd with Hr; iexact Hr
          · iapply ih; iexact Htl
      · rw [hpure]
    ihave Hconcs' := hconcs_lift _ $$ Hconcs
    iapply LLBC.Iris.LUpd_intro
    iapply LLBC.Iris.lwp_callWrap_panic
    iintro !>
    have hflat_fd : fd_sym.isStage1aFlatSig = Bool.true :=
      isStage1aFlatSig_of_initSym_mk hinit hnested hwf_reg
    have hflat_i : i.fd.isStage1aFlatSig = Bool.true := by rw [hi_fd]; exact hflat_fd
    unfold funSpecPostNested
    simp only [hflat_i, ↓reduceIte]
    rw [hi_fd]
    rw [show (!fd_sym.emitBack) = Bool.true from rfl]
    have hfinish_list : ∀ {bs' : List (BackClosure Eff)},
        ([∗list] p ∈ fd_sym.regions.zip bs',
          ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
            ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true) ⊢
        ([∗list] p ∈ fd_sym.regions.zip bs',
          if fd_sym.hasProjSig then
            ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
              (llbcBorrowsOutListAt p.1 fd_sym.params i.arg_llbcs)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true
          else
            ConcreteAbsInterpG γt E []
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
      intro bs'
      cases hp : fd_sym.hasProjSig
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [FunDecl.hasProjSig, Bool.or_eq_false_iff] at hp
        have hps_np : ∀ p ∈ fd_sym.params, p.2.hasProjTy = Bool.false := fun p hpm =>
          Bool.eq_false_iff.mpr fun ht => absurd (List.any_eq_false.mp hp.2 p hpm) (by simp [ht])
        have hpm_p : ∀ r, ((fd_sym.params.zip i.arg_llbcs).flatMap
            (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) = [] := fun r =>
          List.flatMap_eq_nil_iff.mpr fun q hq =>
            llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false q.2 (hps_np q.1 (List.of_mem_zip hq).1)
        have hps_p : ∀ r, ((fd_sym.params.zip i.arg_llbcs).flatMap
            (fun q => adtShrSlotsAt r q.1.2 q.2)) = [] := fun r =>
          List.flatMap_eq_nil_iff.mpr fun q hq =>
            adtShrSlotsAt_eq_nil_of_hasProjTy_false q.2 (hps_np q.1 (List.of_mem_zip hq).1)
        simp only [hpm_p, hps_p]
        generalize fd_sym.regions.zip bs' = qs
        induction qs with
        | nil => exact .rfl
        | cons x xs ih =>
          iintro Hlist
          icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hh, Ht⟩
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hh]; · iapply concreteAbsInterpProjG_to_concreteAbsInterpG_p; iexact Hh
          · iapply ih; iexact Ht
      · simp only [↓reduceIte, llbcBorrowsOutListAt_eq_flatMap]; exact .rfl
    have hparamShape : ∀ p ∈ fd_sym.params, p.2.staticShapeOk = Bool.true :=
      FunDecl.regionsStaticWF_params_staticShapeOk hwf_reg
    cases hm : fd_sym.hasNonStaticMutSignature
    · have hwp_eq := wpWithFail_finalContPanicITree
        (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
        E i.Φ_fail fd_sym absIds ρ₁ (backs := []) (by simp [hm]) i.Ψ_itree
      have hnorm_nil : normalizeFinalBacksPanic fd_sym ([] : List (BackClosure Eff)) = [] := by
        dsimp only [normalizeFinalBacksPanic]; split <;> rfl
      irevert Hwp₁
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      rw [hwp_eq, hnorm_nil]
      iintro Hwp₁
      obtain ⟨hno_p, _⟩ := Bool.or_eq_false_iff.mp hm
      iexists ([] : List (BackClosure Eff))
      isplitl []; · ipureintro; rfl
      isplitl [Hwp₁]; · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hwp₁
      simp only [Bool.false_eq_true, ↓reduceIte]
      iapply hfinish_list
      have hunit : ∀ (rs : List RegionVar) (bs' : List (BackClosure Eff)),
          (∀ r ∈ rs, r ≠ staticRegion) →
          rs.length = bs'.length →
          ([∗list] p ∈ rs.zip bs',
            ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true) ⊢
          ([∗list] p ∈ rs.zip (rs.map fun _ => unitBackITreeNested (Eff := Eff)),
            ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
        intro rs bs' hrs_ns hrl
        induction rs generalizing bs' with
        | nil => cases bs' with | nil => exact .rfl | cons => simp at hrl
        | cons r rs ih =>
          cases bs' with
          | nil => simp at hrl
          | cons b bs_tl =>
            have hne_r : r ≠ staticRegion := hrs_ns r (.head _)
            simp only [List.map_cons, List.zip_cons_cons]
            iintro Hlist
            icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhd, Htl⟩
            iapply BI.BigSepL.bigSepL_cons.mpr
            isplitl [Hhd]
            · have hl_p : ((fd_sym.params.zip i.arg_llbcs).flatMap
                  (fun q => llbcLoansAt r q.1.2 q.2)) = [] :=
                List.flatMap_eq_nil_iff.mpr fun q hq =>
                  llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false hne_r q.2
                    (List.any_eq_false.mp hno_p q.1 (List.of_mem_zip hq).1 |> Bool.eq_false_iff.mpr)
              have hpm_p : ((fd_sym.params.zip i.arg_llbcs).flatMap
                  (fun q => llbcMutProjSlotsAt r q.1.2 q.2)) = [] :=
                List.flatMap_eq_nil_iff.mpr fun q hq =>
                  llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false q.2
                    (hparamShape q.1 (List.of_mem_zip hq).1)
                    (List.any_eq_false.mp hno_p q.1 (List.of_mem_zip hq).1 |> Bool.eq_false_iff.mpr)
              dsimp only [ConcreteAbsInterpProjG]
              isplit
              · icases BI.and_elim_l $$ Hhd with Hl; iexact Hl
              · icases BI.and_elim_l $$ Hhd with Hl
                iintro %loanHVs %Φ_fail %Ψ %hlen Hwp ⟨_, _, Hshr, Hpsi⟩
                have hlvs_nil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen
                subst hlvs_nil
                irevert Hwp
                dsimp only [LeanDev.ITree.Iris.wpMWithFail, unitBackITreeNested]
                rw [LeanDev.ITree.Iris.wpWithFail_ret]
                iintro Hwp
                imod Hwp with HΨ_u
                imod Hl $$ %rfl [Hshr Hpsi] with ⟨Hshr_out, Hpsi_out⟩
                · iframe Hshr Hpsi
                · imodintro
                  iexists ([] : List DataVal)
                  isplitl []; · ipureintro; simp [hl_p, hpm_p]
                  isplitl [HΨ_u]; · iexact HΨ_u
                  isplitl []; · simp [hl_p, concreteAbsMutOutputs]; ipureintro; trivial
                  isplitl []; · simp [hl_p, hpm_p, concreteProjMut]; ipureintro; trivial
                  iframe Hshr_out Hpsi_out
            · iapply (ih bs_tl (fun r' hr' => hrs_ns r' (.tail _ hr')) (Nat.succ.inj hrl)); iexact Htl
      iapply (hunit fd_sym.regions bs
        (fun _ hr => ne_staticRegion_of_mem_regions hnoStaticReg hr) hblen.symm)
      iexact Hconcs'
    · have hwp_eq := wpWithFail_finalContPanicITree
        (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
        E i.Φ_fail fd_sym absIds ρ₁ (backs := bs) (by simp [hm, hlook]) i.Ψ_itree
      irevert Hwp₁
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      rw [hwp_eq]
      iintro Hwp₁
      let bs_norm := normalizeFinalBacksPanic fd_sym bs
      have hnorm_eq : bs_norm = bs.map (normalizeBackIn []) := by
        dsimp only [bs_norm, normalizeFinalBacksPanic]; simp [hblen]
      have hlen_norm : bs_norm.length = fd_sym.regions.length := by
        rw [hnorm_eq, List.length_map, hblen]
      iexists bs_norm
      isplitl []; · ipureintro; simp [hlen_norm, fd_sym]
      isplitl [Hwp₁]; · simp only [↓reduceIte]; iexact Hwp₁
      simp only [↓reduceIte]
      iapply hfinish_list
      rw [hnorm_eq]
      have hnorm_list : ∀ (rs : List RegionVar) (bs' : List (BackClosure Eff)),
          rs.length = bs'.length →
          ([∗list] p ∈ rs.zip bs',
            ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true) ⊢
          ([∗list] p ∈ rs.zip (bs'.map (normalizeBackIn [])),
            ConcreteAbsInterpProjG (GF := GF) γt E p.1 [] [] []
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
              [] (shrTokAt p.1 i.shrArgs) p.2 Bool.true) := by
        intro rs bs' hrl
        induction rs generalizing bs' with
        | nil => cases bs' with | nil => exact .rfl | cons => simp at hrl
        | cons r rs ih =>
          cases bs' with
          | nil => simp at hrl
          | cons b bs_tl =>
            simp only [List.map_cons, List.zip_cons_cons]
            iintro Hlist
            icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨Hhd, Htl⟩
            iapply BI.BigSepL.bigSepL_cons.mpr
            isplitl [Hhd]; · iapply concreteAbsInterpProjG_normalizeBackIn_empty_p; iexact Hhd
            · iapply (ih bs_tl (Nat.succ.inj hrl)); iexact Htl
      iapply (hnorm_list fd_sym.regions bs hblen.symm)
      iexact Hconcs'

theorem finalSym_mk_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E) {CtxInv : NestedResCtx GF → State → Prop}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    {prog : Prog} {fd : LLBC.FunDecl} {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hlen_llbcs : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup) (hwf_reg : (toSymbolicFunDecl fd).regionsStaticWF = Bool.true)
    {A_out : RegionVar → List Val × List AbsProj}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs
      i.shrArgs muts paramShrs syms symBs)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2))
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.params.length) (hl_loc_len : localBlocks'.length = fd.locals.length)
    {S : List (Outcome × State)} {K : List (ContITree Eff (FnOutcome Eff))} (hlen_SK : S.length = K.length)
    (hexit : ∀ (idx : Nat) (hidx : idx < S.length),
      (∃ Ω' Ω₁_p, S[idx]'hidx = (.panic, Ω') ∧ FinalSymPanic (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁_p ∧
        StateRelITree Ω' Ω₁_p (finalContPanicITree (toSymbolicFunDecl fd) absIds) (K[idx]'(hlen_SK ▸ hidx))) ∨
      (∃ Ω' Ω₁, S[idx]'hidx = (.ret, Ω') ∧ FinalSym (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁ ∧
        StateRelITree Ω' Ω₁ (finalContITree (toSymbolicFunDecl fd) absIds) (K[idx]'(hlen_SK ▸ hidx))))
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) (w : PL.Iris.RtVal) :
    BranchNestedInvPost CtxInv γt E (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
      (initExtSymCtx symBs) S K i.Φ_fail i.Ψ_itree w ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof (.val w))
        st E (funSpecPostNested γt E i) := by
  dsimp only [BranchNestedInvPost]
  iintro (⟨%hw, Habort⟩ | ⟨%idx, %hi, %hk, %ρ', %ctx', %⟨hw_eq, hrwf', hctx'⟩, Hfr, Hwp⟩)
  · subst hw; iapply LLBC.Iris.lwp_callWrap_abort; iintro !>
    dsimp only [funSpecPostNested]; imodintro; iexact Habort
  · have hk_sub : (K[idx]'hk) ρ' = (K[idx]'(hlen_SK ▸ hi)) ρ' := rfl
    irevert Hwp; rw [hk_sub]; iintro Hwp
    rcases hexit idx hi with ⟨Ω', Ω₁_p, hs_eq, hfinal_p, hrel_p⟩ | ⟨Ω', Ω₁, hs_eq, hfinal, hrel⟩
    · have hw_p : w = .eff .panic := by rw [hw_eq, hs_eq]; rfl
      subst hw_p; have hs_snd : (S[idx]'hi).2 = Ω' := congrArg Prod.snd hs_eq
      irevert Hfr; rw [hs_snd]; iintro Hfr
      iapply (finalSymPanic_mk_exit_to_funSpecPostNested hsub hstateRel hi_fd hlen_llbcs
        hinit hfinal_p hrel_p hnested hnodupVars hnodupReg hwf_reg hb hpmut_ext hpshr_ext hdisjExt
        hshr_pure (hs_snd ▸ hrwf') (hs_snd ▸ hctx')) $$ Hfr Hwp
    · have hw_r : w = .eff .ret := by rw [hw_eq, hs_eq]; rfl
      subst hw_r; have hs_snd : (S[idx]'hi).2 = Ω' := congrArg Prod.snd hs_eq
      irevert Hfr; rw [hs_snd]; iintro Hfr
      iapply (finalSym_mk_ret_exit_to_funSpecPostNested hsub hstateRel hi_fd hlen_llbcs
        hinit hfinal hrel hnested hnodupVars hnodupReg hwf_reg hb hpmut_ext hpshr_ext hdisjExt
        hb_len hl_loc_len hshr_pure (hs_snd ▸ hrwf') (hs_snd ▸ hctx')) $$ Hfr Hwp

theorem finalSymPanic_mk_exit_to_funSpecPost {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E) {CtxInv : NestedResCtx GF → State → Prop}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    {prog : Prog} {fd : LLBC.FunDecl} {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hlen_llbcs : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ Ω' Ω₁_p : State}
    (hinit : InitSym (toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀)
    (hfinal_p : FinalSymPanic (toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁_p)
    {k_p : ContITree Eff (FnOutcome Eff)}
    (hrel_p : StateRelITree Ω' Ω₁_p (finalContPanicITree (toSymbolicFunDecl fd) absIds) k_p)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup) (hwf_reg : (toSymbolicFunDecl fd).regionsStaticWF = Bool.true)
    {A_out : RegionVar → List Val × List AbsProj}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundle (toSymbolicFunDecl fd).params A_ext paramVals A_out i.arg_llbcs i.arg_hvs
      i.shrArgs muts paramShrs syms symBs)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2))
    (hdisjExt : ∀ ℓ, AbsMap.containsLoan A_ext ℓ → ¬ AbsMap.containsLoan A_out ℓ)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    {ρ' : SemEnv Eff} {ctx' : NestedResCtx GF} (hrwf' : NestedReorgBaseWF Ω' ρ') (hctx' : CtxInv ctx' Ω') :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt γt E (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx' Ω' ρ' (initExtSymCtx symBs) -∗
      LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (k_p ρ') i.Ψ_itree -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof (.val (.eff .panic)))
        st E (funSpecPost γt E i) := by
  let i_nest : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
    ⟨i.fnName, i.fd, i.hfd, i.arg_pls, i.arg_llbcs, i.arg_hvs, i.shrArgs, i.hlen_pls, i.Φ_fail, i.Ψ_itree⟩
  have hflat_i : i_nest.fd.isStage1aFlatSig = Bool.true := by
    dsimp only [i_nest]; rw [hi_fd]; exact isStage1aFlatSig_of_initSym_mk hinit hnested hwf_reg
  rw [← funSpecPostNested_eq_funSpecPost γt E i_nest hflat_i]
  exact finalSymPanic_mk_exit_to_funSpecPostNested hsub hstateRel (i := i_nest) hi_fd hlen_llbcs
    hinit hfinal_p hrel_p hnested hnodupVars hnodupReg hwf_reg hb hpmut_ext hpshr_ext hdisjExt
    hshr_pure hrwf' hctx'

end Stage1aPanicExit

/-! ## Section 3: Stage 1b `FinalSymPanic.mkNested` Exit Extraction (`finalSymPanic_mkNested_exit_to_funSpecPostNested`) -/

section Stage1bPanicExit

private abbrev pipeRegAbsP (nestedInner regions : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (A_ext_pipe : RegionVar → List AbsProj)
    (links : RegionVar → List InternalLink) (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  { absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0, regions := [r],
    vals := (links r).flatMap InternalLink.pipeVals,
    projs := A_ext_pipe r ++ (links r).flatMap (InternalLink.pipeProjs r),
    waitsOn := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions)),
    edgeOutTys := [((lookupRegionAbsId? (absIds.zip regions) r).getD 0, [])], noPureShr := noPureShr }

private abbrev mainRegAbsP (nestedInner regions : List RegionVar) (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar) (A_ext : RegionVar → List Val × List AbsProj)
    (links : RegionVar → List InternalLink) (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  { absId := (lookupRegionAbsId? (absIds.zip regions) r).getD 0, regions := [r],
    vals := (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals,
    projs := (A_ext r).2 ++ (links r).flatMap (InternalLink.mainProjs r),
    waitsOn := if nestedInner.contains r then [(lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0] else [],
    edgeOutTys := if nestedInner.contains r then [] else
      (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, []),
    noPureShr := noPureShr }

private abbrev pipeInterpP {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF) (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF) (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val) (r : RegionVar) (b_pipe : BackClosure Eff) : IProp GF :=
  let outerOf := outerRegionsOfInnerTys (fd_sym.params.map Prod.snd) fd_sym.retTy
  let outerParents := ((outerOf r).filter (fun ρ' => fd_sym.regions.contains ρ')).map (fun ρ' => (ρ', 0))
  ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
    (llbcNestedPendingLoansListAt r fd_sym.params arg_llbcs) outerParents []
    (fd_sym.remSlotTysPanicFor r).length b_pipe (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)

private abbrev mainInterpP {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF) (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r [] [] [] (fd_sym.remSlotTysPanicFor r).length
    (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
    (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
      ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2))
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)
    [] (shrTokAt r shrArgs) b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)

private abbrev outerInterpP {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  let nestedInner := nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy
  let outerOf := outerRegionsOfInnerTys (fd_sym.params.map Prod.snd) fd_sym.retTy
  ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r
    (nestedInner.filter fun ρ_in => (outerOf ρ_in).contains r) [] [] []
    (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
    [] (shrTokAt r shrArgs) 0 b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)

private def adaptWrapNestedPanic {E : LeanDev.ITree.Effect} (fd : FunDecl) :
    List (AbsId × RegionVar) → List (BackClosure E) → List (BackClosure E)
  | [], _ => []
  | (_, r) :: ps, bs =>
    if fd.nestedInnerRegions.contains r then
      match bs with
      | b_pipe :: b_main :: bs_tl =>
        (fun pipeIns => b_pipe (pipeIns.take (fd.pipeInPendLenAt r))) :: b_main :: adaptWrapNestedPanic fd ps bs_tl
      | _ => bs
    else
      match bs with
      | b_outer :: bs_tl => b_outer :: adaptWrapNestedPanic fd ps bs_tl
      | _ => bs

private theorem adaptWrapNestedPanic_length {E : LeanDev.ITree.Effect} (fd : FunDecl) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      bs.length = (ps.flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [0, 1] else [0]).length →
      (adaptWrapNestedPanic fd ps bs).length = bs.length
  | [], bs, h => by simp at h; subst h; rfl
  | (_, r) :: ps, bs, h => by
    dsimp only [adaptWrapNestedPanic]
    by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
    · rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
      · simp only [List.length_nil] at h; omega
      · simp only [List.length_cons, List.length_nil] at h; omega
      · simp only [List.length_cons] at h ⊢
        rw [adaptWrapNestedPanic_length fd ps bs_tl (by omega)]
    · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      cases bs with
      | nil => simp only [List.length_nil] at h; omega
      | cons b_o bs_tl =>
        simp only [List.length_cons] at h ⊢
        rw [adaptWrapNestedPanic_length fd ps bs_tl (by omega)]

private theorem adaptWrapNestedPanic_eq_adaptFinalBacksNestedPanicAux {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (Ω₁_p : State) (id_p : RegionVar → AbsId) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      (∀ p ∈ ps, p.2 ∈ fd.regions) →
      bs.length = (ps.flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [0, 1] else [0]).length →
      adaptWrapNestedPanic fd ps bs =
        adaptFinalBacksNestedPanicAux fd Ω₁_p (ps.map Prod.snd)
          (ps.flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [id_p p.2, p.1] else [p.1]) bs
  | [], bs, _, h => by simp at h; subst h; rfl
  | (id_m, r) :: ps, bs, hsub, h => by
    have hr : r ∈ fd.regions := hsub (id_m, r) (.head _)
    have his : isNestedInnerRegion fd.params fd.retTy r = fd.nestedInnerRegions.contains r := by
      cases hc : isNestedInnerRegion fd.params fd.retTy r with
      | true => exact (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hr, hc⟩)).symm
      | false =>
        symm; cases hb : fd.nestedInnerRegions.contains r with
        | false => rfl
        | true => exfalso; rw [(List.mem_filter.mp (List.contains_iff_mem.mp hb)).2] at hc; cases hc
    dsimp only [adaptWrapNestedPanic]
    by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
    · have his_t : isNestedInnerRegion fd.params fd.retTy r = Bool.true := his.trans hni
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
      · simp only [List.length_nil] at h; omega
      · simp only [List.length_cons, List.length_nil] at h; omega
      · simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
          adaptFinalBacksNestedPanicAux, his_t]
        congr 2
        exact adaptWrapNestedPanic_eq_adaptFinalBacksNestedPanicAux fd Ω₁_p id_p ps bs_tl
          (fun p hp => hsub p (.tail _ hp)) (by simp only [List.length_cons] at h; omega)
    · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      have his_f : isNestedInnerRegion fd.params fd.retTy r = Bool.false := his.trans hnf
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      cases bs with
      | nil => simp only [List.length_nil] at h; omega
      | cons b_o bs_tl =>
        simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append, adaptFinalBacksNestedPanicAux, his_f]
        congr 1
        exact adaptWrapNestedPanic_eq_adaptFinalBacksNestedPanicAux fd Ω₁_p id_p ps bs_tl
          (fun p hp => hsub p (.tail _ hp)) (by simp only [List.length_cons] at h; omega)

theorem mkNestedPanic_regions_extract {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fd : SafeFunDecl} {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hlen_llbcs : fd.toSymbolicFunDecl.params.length = i.arg_llbcs.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      fd.toSymbolicFunDecl.params (i.arg_llbcs.zip i.arg_hvs))
    {absIds pipeIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj}
    {P_ext A_ext_pipe : RegionVar → List AbsProj} {paramVals : List Val}
    {links : RegionVar → List InternalLink} {A_sig : List RegionAbs}
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hlenAbs : absIds.length = fd.toSymbolicFunDecl.regions.length)
    (hlenPipe : pipeIds.length = fd.toSymbolicFunDecl.nestedInnerRegions.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hlinksValid : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions, ∀ l ∈ links ρ, (l.dataTy ρ).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      (links ρ).filterMap (InternalLink.dataTy ρ) = fd.toSymbolicFunDecl.remSlotTysPanicFor ρ)
    (hA_sig_eq : A_sig = buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds fd.toSymbolicFunDecl.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      (fun _ => []) (fun _ _ => []) (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee))
    (hnodupReg : fd.toSymbolicFunDecl.regions.Nodup) (hwf_reg : fd.toSymbolicFunDecl.regionsStaticWF = Bool.true)
    (hws2 : wellShapedNested2Sig fd.toSymbolicFunDecl.regions (fd.toSymbolicFunDecl.params.map Prod.snd)
      fd.toSymbolicFunDecl.retTy = Bool.true)
    {A_out_params : RegionVar → List Val × List AbsProj} {P_out_params : RegionVar → List AbsProj}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested fd.toSymbolicFunDecl.params A_ext P_ext paramVals
      A_out_params P_out_params i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs)
    (hA_ext_pipe_eq : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      A_ext_pipe r = (P_ext r ++ P_out_params r).filter AbsProj.isPendingProjLoans)
    (hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2))
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan} {edges : List (HandoffEdge GF)}
    (hsym_ctx : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    (hls_pool_nd : ls_pool.Nodup) (hls_pool_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hshr_out_sum : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ) = some q)
    (hL_agree : ∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl)
    (hS_agree : ∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us)
    (hedges_wf : HandoffEdgesWF (fd.toSymbolicFunDecl.finalSymState (.bot fd.toSymbolicFunDecl.retTy) A_sig) edges)
    (hfrac_out_cov : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hdag : ∀ P ∈ A_sig, (ctx₁.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧ ctx₁.consumers P.absId = P.consumers)
    (hlinks_outer_nil : ∀ r, r ∉ fd.toSymbolicFunDecl.nestedInnerRegions → links r = [])
    (houter_subsingleton : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions, (fd.toSymbolicFunDecl.outerRegionsOfInner r).length ≤ 1)
    (hlinks_clean : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions, sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ) :
    let fd_sym := fd.toSymbolicFunDecl
    let nestedInner := nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy
    let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
      match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
      | some m => ctx₁.resBor m.ℓ_ext v shr
      | none => iprop(emp)
    let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun _ _ _ _ => iprop(emp)
    let remAbs : RegionVar → List DataVal → IProp GF := fun r hvs =>
      let id_p := (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegions) r).getD 0
      let id_m := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
      iprop(remLinksRes (GF := GF) γt L S_sym r (links r) hvs ∗ ctx₁.remAbs id_p id_m [] ∗
        extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [])
    let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
      retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegions absIds pipeIds
    let remAbsShr : RegionVar → IProp GF := fun r =>
      let id_p := (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegions) r).getD 0
      let id_m := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
      iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p))
    let outerChildEdgeShr : RegionVar → RegionVar → IProp GF :=
      retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegions absIds pipeIds
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ∃ (backs : List (BackClosure Eff)),
        ⌜backs.length = (if fd_sym.hasNonStaticMutSignature then fd_sym.regions.length + nestedInner.length else 0) ∧
          lookupBacksITree ρ₁ (A_sig.map RegionAbs.absId) = some backs ∧
          (adaptFinalBacksNestedPanic fd_sym (fd_sym.finalSymState (.bot fd_sym.retTy) A_sig)
            (A_sig.map RegionAbs.absId) backs).length = backs.length⌝ ∗
        ([∗list] entry ∈ pairRegionsWithNestedBacks fd_sym.regions nestedInner
            (if fd_sym.hasNonStaticMutSignature then
              normalizeFinalBacksNestedPanic fd_sym
                (adaptFinalBacksNestedPanic fd_sym (fd_sym.finalSymState (.bot fd_sym.retTy) A_sig)
                  (A_sig.map RegionAbs.absId) backs)
             else
              fd_sym.regions.flatMap fun r =>
                if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                iprop(pipeInterpP γt E resBor resLoan remAbs outerChildEdge
                    remAbsShr outerChildEdgeShr fd_sym i.arg_llbcs r b_pipe ∗
                  mainInterpP γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs r b_main)
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                outerInterpP γt E resBor resLoan outerChildEdge outerChildEdgeShr
                  fd_sym i.arg_llbcs i.shrArgs r b_main
            | _ => iprop(False)) := by
  let fd_sym := fd.toSymbolicFunDecl
  let Ω₁_p := fd_sym.finalSymState (.bot fd_sym.retTy) A_sig
  have hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false :=
    FunDecl.regionsStaticWF_not_contains_static hwf_reg
  have hparamShapeAll : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
    regionsStaticWF_params_staticShapeOk_all hwf_reg
  have hparamShape : ∀ p ∈ fd_sym.params, p.2.staticShapeOk = Bool.true :=
    FunDecl.regionsStaticWF_params_staticShapeOk hwf_reg
  have hretShape : fd_sym.retTy.staticShapeOk = Bool.true :=
    FunDecl.regionsStaticWF_ret_staticShapeOk hwf_reg
  have hregs_p_ns : ∀ p ∈ fd_sym.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_sym.regions :=
    FunDecl.regionsStaticWF_params_nonStaticRegions hwf_reg
  have hhasMut : fd_sym.hasNonStaticMutSignature = Bool.true :=
    hasNonStaticMutSignature_true_of_nestedInner_ne_nil fd_sym hne hparamShapeAll hretShape
  have hnoPure_sym : (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee) = Bool.true := by
    simp [fd_sym, hhasMut]
  rw [hnoPure_sym] at hA_sig_eq
  let nestedInner := fd_sym.nestedInnerRegions
  let outerOf := outerRegionsOfInnerTys (fd_sym.params.map Prod.snd) fd_sym.retTy
  have houter_of_eq : fd_sym.outerRegionsOfInner = outerOf := by
    funext r
    dsimp only [FunDecl.outerRegionsOfInner, outerOf, outerRegionsOfInnerTys, outerRegionsOfInner]
    congr 1; congr 1
    have go_ps : ∀ ps : List (Var × Ty),
        (ps.flatMap fun p => Ty.collectNestedOuterRegions r p.2) =
        ((ps.map Prod.snd).flatMap fun τ => Ty.collectNestedOuterRegions r τ) := by
      intro ps; induction ps with
      | nil => rfl
      | cons p ps ih => simp [ih]
    rw [go_ps, go_ps]
    simp [List.map_map, Function.comp_def]
  have hni_eq : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy = nestedInner :=
    nestedInnerRegionsOf_eq fd_sym.regions fd_sym.params fd_sym.retTy
  have hne_of : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy ≠ [] :=
    hni_eq.symm ▸ hne
  have hws2_facts := wellShapedNested2Sig_facts hne_of hws2
  rw [hni_eq] at hws2_facts
  have houter_sub : ∀ ρ_in ∈ nestedInner, ∀ ρ' ∈ fd_sym.outerRegionsOfInner ρ_in,
      ρ' ∈ fd_sym.regions ∧ ρ' ∉ nestedInner := fun ρ_in hρ_in ρ' hρ' => by
    rw [houter_of_eq] at hρ'; exact hws2_facts.1 ρ_in hρ_in ρ' hρ'
  have hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_ext = m.ℓ_pl := fun m hm hne_m => by
    apply hL_agree m.ℓ_ext m.ℓ_pl
    dsimp only [initLoanExt]
    simp only [list_find?_filter_key_unique (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext
      hb.muts_ext_nodup hm, bne_iff_ne.mpr hne_m, ↓reduceIte]
  have hnd_ext : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup := hb.shrs_ext_nodup
  have hLS_ext : ∀ e ∈ paramShrs.flatten, e.ρ ≠ staticRegion →
      L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv) := by
    intro e he hne_e
    have hm_none : muts.find? (fun m => m.ρ != staticRegion && m.ℓ_ext == e.ℓ_ext) = none :=
      list_find?_filter_eq_none_of_find?_none _ _
        (List.find?_eq_none.mpr fun m hm hbeq => hb.ext_mut_shr_disj m hm e he (beq_iff_eq.mp hbeq))
    have hs_some : paramShrs.flatten.find? (fun x => x.ρ != staticRegion && x.ℓ_ext == e.ℓ_ext) = some e := by
      simp only [list_find?_filter_key_unique (fun x : InitShrLeaf => x.ρ != staticRegion)
        InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he, bne_iff_ne.mpr hne_e, ↓reduceIte]
    refine ⟨hL_agree e.ℓ_ext e.ℓ_pl ?_, hS_agree e.ℓ_ext (e.u_pl, e.hv) ?_⟩
    · dsimp only [initLoanExt]; rw [hm_none, hs_some]; rfl
    · dsimp only [initShrExt]; rw [hs_some]; rfl
  have hnd_nest : nestedInner.Nodup := hnodupReg.sublist List.filter_sublist
  have hsub_nest : ∀ ρ ∈ nestedInner, ρ ∈ fd_sym.regions := fun ρ h => (List.mem_filter.mp h).1
  have hA_nd : (A_sig.map RegionAbs.absId).Nodup := by
    rw [hA_sig_eq]
    exact buildNestedAbsList_absId_nodup _ _ _ _ _ _ _ _ _ hlenAbs hlenPipe hnodupAll hnodupReg hnd_nest
      (noPureShr := Bool.true)
  have hzip_A : ∀ {B₁ B₂ : RegionAbs}, B₁ ∈ A_sig → B₂ ∈ A_sig → B₁.absId = B₂.absId → B₁ = B₂ := by
    intro B₁ B₂ h1 h2 hid
    obtain ⟨i₁, hi₁, hbi₁⟩ := List.getElem_of_mem h1
    obtain ⟨i₂, hi₂, hbi₂⟩ := List.getElem_of_mem h2
    have hi₁' : i₁ < (A_sig.map RegionAbs.absId).length := by simpa using hi₁
    have hi₂' : i₂ < (A_sig.map RegionAbs.absId).length := by simpa using hi₂
    have hid' : (A_sig.map RegionAbs.absId)[i₁]'hi₁' = (A_sig.map RegionAbs.absId)[i₂]'hi₂' := by
      rw [List.getElem_map, List.getElem_map, hbi₁, hbi₂]; exact hid
    have heq_i : i₁ = i₂ := hA_nd.getElem_inj.mp hid'
    subst heq_i; rw [← hbi₁, ← hbi₂]
  have hregion_mem_build : ∀ {r : RegionVar}, r ∈ fd_sym.regions →
      mainRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
        A_ext links Bool.true r ∈ A_sig ∧
      (nestedInner.contains r = Bool.true →
        pipeRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
          A_ext_pipe links Bool.true r ∈ A_sig) := by
    intro r hr
    rw [hA_sig_eq]
    dsimp only [buildNestedAbsList, mainRegAbsP, pipeRegAbsP]
    by_cases hni : nestedInner.contains r = Bool.true
    · have hni_m : r ∈ fd.toSymbolicFunDecl.nestedInnerRegions := List.contains_iff_mem.mp hni
      refine ⟨List.mem_flatMap.mpr ⟨r, hr, by simp [hni_m, nestedInner, fd_sym]⟩,
        fun _ => List.mem_flatMap.mpr ⟨r, hr, by simp [hni_m, nestedInner, fd_sym]⟩⟩
    · have hnm : r ∉ fd.toSymbolicFunDecl.nestedInnerRegions := fun hm => hni (List.contains_iff_mem.mpr hm)
      refine ⟨?_, fun hc => absurd hc hni⟩
      have hlo : links r = [] := hlinks_outer_nil r hnm
      exact List.mem_flatMap.mpr ⟨r, hr, by simp [hnm, hlo, nestedInner, fd_sym]⟩
  have hA_edge_nil : ∀ P ∈ A_sig, ∀ cid, P.edgeOutTysFor cid = [] := by
    intro P hP cid
    rw [hA_sig_eq] at hP
    dsimp only [buildNestedAbsList] at hP
    obtain ⟨r', _, hPr⟩ := List.mem_flatMap.mp hP
    have hedge_nil : ∀ p ∈ P.edgeOutTys, p.2 = [] := by
      by_cases hni : nestedInner.contains r' = Bool.true
      · have hni' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.true := hni
        simp only [hni', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hPr
        rcases hPr with rfl | rfl
        · intro p hp; obtain rfl := List.mem_singleton.mp hp; rfl
        · intro p hp; cases hp
      · have hnf' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
          Bool.eq_false_iff.mpr hni
        simp only [hnf', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hPr
        rcases hPr with rfl
        intro p hp
        obtain ⟨_, _, hmap⟩ := List.mem_filterMap.mp hp
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hmap
        rfl
    dsimp only [RegionAbs.edgeOutTysFor]
    cases hf : P.edgeOutTys.find? (fun p => p.1 == cid) with
    | none => rfl
    | some p => exact hedge_nil p (List.mem_of_find?_eq_some hf)
  have hctx_edge_nil : ∀ P ∈ A_sig, ∀ cid, ctx₁.edgeChildTys P.absId cid = [] := fun P hP cid => by
    rw [(hdag P hP).2.2.1 cid, hA_edge_nil P hP cid]
  have hctx_childTys : ∀ B ∈ A_sig, ctx₁.childTys B.absId = [] := fun B hB => by
    dsimp only [NestedResCtx.childTys]
    exact List.flatMap_eq_nil_iff.mpr fun cid _ => hctx_edge_nil B hB cid
  have hctx_cons : ∀ P ∈ A_sig, ctx₁.consumers P.absId = P.consumers := fun P hP =>
    (hdag P hP).2.2.2
  have hb_ret_emp := retProjBundleNested_emp_p L S S_sym
  have hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
      (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
      (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)) := fun r w hw =>
    (hb.ext_mem r w).mp hw |>.elim .inl fun ⟨m, _, _, h⟩ => .inr ⟨m.ℓ_ext, m.τ, h⟩
  have hB_shape : ∀ B ∈ A_sig,
      (∃ id_b r_b, (id_b, r_b) ∈ absIds.zip fd_sym.regions ∧ B.absId = id_b ∧
        ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
          ∃ w ∈ ([] : List Val) ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
      (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false) := by
    intro B hB
    rw [hA_sig_eq] at hB
    dsimp only [buildNestedAbsList] at hB
    obtain ⟨r, hr, hBr⟩ := List.mem_flatMap.mp hB
    obtain ⟨k, hk, hr_k⟩ := List.getElem_of_mem hr
    have hk_a : k < absIds.length := by rw [hlenAbs]; exact hk
    have hz : (absIds[k]'hk_a, r) ∈ absIds.zip fd_sym.regions := by
      have hzm := List.getElem_mem (l := absIds.zip fd_sym.regions) (n := k)
        (by rw [List.length_zip, hlenAbs, Nat.min_self]; exact hk)
      rw [List.getElem_zip, hr_k] at hzm; exact hzm
    have hget_id : (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0 = absIds[k]'hk_a := by
      rw [← hr_k, lookupRegionAbsId?_zip_getElem_p hlenAbs hnodupReg k hk_a hk]; rfl
    by_cases hni : nestedInner.contains r = Bool.true
    · have hni' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.true := hni
      simp only [hni', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hBr
      rcases hBr with rfl | rfl
      · right; intro ℓ
        dsimp only [RegionAbs.containsTopBorrowShrRes]
        rw [List.any_eq_false]
        intro w hw
        obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw
        cases l <;> simp [InternalLink.pipeVals] at hlw; cases hlw; simp [Val.containsTopBorrowShrRes]
      · refine .inl ⟨absIds[k]'hk_a, r, hz, hget_id, fun ℓ hc => ?_⟩
        dsimp only [RegionAbs.containsTopBorrowShrRes] at hc
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact ⟨w, hw1, hcw⟩
        · exfalso
          obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw2
          cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;>
            simp [Val.containsTopBorrowShrRes] at hcw
    · have hnm : r ∉ nestedInner := fun hm => hni (List.contains_iff_mem.mpr hm)
      have hnf' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.false :=
        Bool.eq_false_iff.mpr hni
      simp only [hnf', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBr
      subst hBr
      refine .inl ⟨absIds[k]'hk_a, r, hz, hget_id, fun ℓ hc => ?_⟩
      dsimp only [RegionAbs.containsTopBorrowShrRes] at hc
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
      have hlo : links r = [] := hlinks_outer_nil r hnm
      rw [hlo, List.flatMap_nil, List.append_nil] at hw
      exact ⟨w, hw, hcw⟩
  have hmain_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions → ∃ A ∈ A_sig, A.absId = id_r := by
    intro id_r r hz
    obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
    have hk_a : k < absIds.length := by simp [List.length_zip] at hk; omega
    have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
    rw [List.getElem_zip] at hzk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
    have hget : (lookupRegionAbsId? (absIds.zip fd_sym.regions) (fd_sym.regions[k]'hk_r)).getD 0 =
        absIds[k]'hk_a := by
      rw [lookupRegionAbsId?_zip_getElem_p hlenAbs hnodupReg k hk_a hk_r]; rfl
    exact ⟨_, (hregion_mem_build (List.getElem_mem hk_r)).1, hget⟩
  obtain ⟨hnd_abs, hnd_pipe, hdisj_ap⟩ := List.nodup_append.mp hnodupAll
  obtain ⟨_, _, hfa_in⟩ := finalSym_absFrac_values_gen hb_ret_emp hnd_ext
    hext_shr_mem hlenAbs hnd_abs hnodupReg hnoStaticReg (by nofun) hA_nd hfrac_out_cov hB_shape hmain_mem
  have hnd_pairs_r : ((absIds.zip fd_sym.regions).map Prod.snd).Nodup := by
    rw [List.map_snd_zip (Nat.le_of_eq hlenAbs.symm)]; exact hnodupReg
  have hout_sum_main : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
      ∀ e ∈ paramShrs.flatten, e.ρ = r →
      optQpAdd (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool r id_r e.ℓ_ext)
        (fracsAbsOut id_r e.ℓ_ext) = some e.q.toShrFrac := by
    intro id_r r hz e hei hr_e
    have hne_e : e.ρ ≠ staticRegion :=
      hr_e.symm ▸ ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hz).2
    dsimp only [regionPoolInFrac]
    have hnot_ret : e.ℓ_ext ∉ ((([] : List RetShrLeaf).filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret) := by
      nofun
    have hmem_ext : e.ℓ_ext ∈ ((paramShrs.flatten.filter fun x => x.ρ == r).map InitShrLeaf.ℓ_ext) :=
      List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hei, beq_iff_eq.mpr hr_e⟩, rfl⟩
    simp only [hnot_ret, ↓reduceIte, hmem_ext]
    have hft := hshr_out_sum e.ℓ_ext e.q.toShrFrac (shrExtFullFold_apply_uniq_ns hnd_ext e hei hne_e)
    rw [hfa_in id_r r hz e hei hr_e] at hft
    exact hft
  iintro ⟨Habs, Hpool⟩
  ihave Hpools := shrTokBag_split_regions_ns (shrs_ret := []) hls_pool_nd hls_pool_cov .nil hnd_ext
    (by nofun) hnd_pairs_r (fun p hp => ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hp).2)
    (fun ⟨id_r, r⟩ _ ℓ => regionPoolInFrac_le_pool_emp_p paramShrs.flatten fracsAbsReq f_pool r id_r ℓ) $$ Hpool
  have hflat_eq : buildNestedAbsList fd.toSymbolicFunDecl.regions fd.toSymbolicFunDecl.nestedInnerRegions
      absIds pipeIds fd.toSymbolicFunDecl.outerRegionsOfInner (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      (fun _ => []) (fun _ _ => []) Bool.true =
      fd_sym.regions.flatMap (fun r => if nestedInner.contains r then
        [pipeRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
          A_ext_pipe links Bool.true r,
         mainRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
          A_ext links Bool.true r]
      else [mainRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
          A_ext links Bool.true r]) := by
    dsimp only [buildNestedAbsList]
    change (List.map _ _).flatten = (List.map _ _).flatten
    congr 1; apply List.map_congr_left; intro r _
    by_cases h : nestedInner.contains r = Bool.true
    · have hm : r ∈ fd.toSymbolicFunDecl.nestedInnerRegions := List.contains_iff_mem.mp h
      simp [hm, mainRegAbsP, pipeRegAbsP, nestedInner, fd_sym]
    · have hnm : r ∉ fd.toSymbolicFunDecl.nestedInnerRegions := fun hm => h (List.contains_iff_mem.mpr hm)
      simp [hnm, mainRegAbsP, nestedInner, fd_sym]
  irevert Habs; rw [hA_sig_eq, hflat_eq]; unfold OwnAbsListNested
  rw [BI.BigSepL.bigSepL_flatMap]
  have hmap_snd : (absIds.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
    List.map_snd_zip (Nat.le_of_eq hlenAbs.symm)
  have hmap_abs := BI.BigSepL.bigSepL_map (PROP := IProp GF) (l := absIds.zip fd_sym.regions) (f := Prod.snd)
    (Φ := fun _ r => [∗list] A ∈ (if nestedInner.contains r then
      [pipeRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
        A_ext_pipe links Bool.true r,
       mainRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
        A_ext links Bool.true r]
    else [mainRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
        A_ext links Bool.true r]),
      OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId))
  rw [hmap_snd] at hmap_abs
  rw [hmap_abs]
  iintro Habs
  let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
    match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
    | some m => ctx₁.resBor m.ℓ_ext v shr
    | none => iprop(emp)
  let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun _ _ _ _ => iprop(emp)
  let remAbs : RegionVar → List DataVal → IProp GF := fun r hvs =>
    let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
    let id_m := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
    iprop(remLinksRes (GF := GF) γt L S_sym r (links r) hvs ∗ ctx₁.remAbs id_p id_m [] ∗
      extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [])
  let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
    retOuterChildEdge ctx₁ edges fd_sym.regions nestedInner absIds pipeIds
  let remAbsShr : RegionVar → IProp GF := fun r =>
    let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
    let id_m := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
    iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p))
  let outerChildEdgeShr : RegionVar → RegionVar → IProp GF :=
    retOuterChildEdgeShr ctx₁ edges fd_sym.regions nestedInner absIds pipeIds
  have hresBor_out : ∀ r (m : InitMutLeaf), m ∈ muts → m.ρ = r →
      isNestedMutSlot m.τ = Bool.true →
      ∀ v shr, ctx₁.resBor m.ℓ_ext v shr ⊢ resBor m.ℓ_pl v shr := by
    intro _ m hm _ hn v shr
    dsimp only [resBor]
    have hm_f : m ∈ muts.filter fun m => isNestedMutSlot m.τ := List.mem_filter.mpr ⟨hm, hn⟩
    have hnd_f : ((muts.filter fun m => isNestedMutSlot m.τ).map InitMutLeaf.ℓ_pl).Nodup :=
      (List.Sublist.map InitMutLeaf.ℓ_pl List.filter_sublist).nodup hmut_pl_nodup
    rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd_f hm_f]
  have hresBor_in : ∀ r (m : InitMutLeaf), m ∈ muts → isNestedMutSlot m.τ = Bool.true →
      m.τ.containsRegion r = Bool.true →
      ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr := by
    intro _ m hm hn _ v shr
    dsimp only [resBor]
    have hm_f : m ∈ muts.filter fun m => isNestedMutSlot m.τ := List.mem_filter.mpr ⟨hm, hn⟩
    have hnd_f : ((muts.filter fun m => isNestedMutSlot m.τ).map InitMutLeaf.ℓ_pl).Nodup :=
      (List.Sublist.map InitMutLeaf.ℓ_pl List.filter_sublist).nodup hmut_pl_nodup
    rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd_f hm_f]
  have hA_ext_noLoan : ∀ r w, w ∈ (A_ext r).1 → activeLoanMutTys w = [] := fun r w hw => by
    rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [activeLoanMutTys]
  have hprojs_ext_only : ∀ r p, p ∈ (A_ext r).2 → ∃ σ τ, p = .projBorrows σ τ [r] := fun r p hp => by
    rw [hb.ext_projs_eq] at hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; exact ⟨b.σ_ext, b.τ, rfl⟩
  have hshr_perm_out_fn : ∀ r, (shrTokAt r i.shrArgs).Perm
      (((paramShrs.flatten.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) := by
    intro r; have h1 := shrTokAt_perm r hb.shrArgs_perm
    rw [shrTokAt_append_ns] at h1
    simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
  have hnd_map : ∀ {α β : Type} {l : List α} {f : α → β}, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
    intro α β l f hnd hinj
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hl fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy)⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
      exact ha ((hinj b (.tail _ hb) a (.head _) hfb) ▸ hb)
  have hpass1 : ∀ (ps : List (AbsId × RegionVar)),
      (∀ p ∈ ps, p ∈ absIds.zip fd_sym.regions) →
      ([∗list] p ∈ ps,
        ([∗list] A ∈ (if nestedInner.contains p.2 then
          [pipeRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
            A_ext_pipe links Bool.true p.2,
           mainRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
            A_ext links Bool.true p.2]
        else
          [mainRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
            A_ext links Bool.true p.2]),
          OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁
            (fracsAbsReq A.absId) (fracsAbsOut A.absId) A (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
            (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId))) ∗
      ([∗list] p ∈ ps, shrTokBag (GF := GF) γt L S
        (regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
        (regionPoolInLs [] paramShrs.flatten p.2)) ⊢
      [∗list] p ∈ ps,
        let r := p.2
        if nestedInner.contains r then
          let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
          iprop(OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁
              (fracsAbsReq id_p) (fracsAbsOut id_p)
              (pipeRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
                A_ext_pipe links Bool.true r)
              (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
              (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ∗
            (∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
              mainInterpP γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs r
                (normalizeBackIn (fd_sym.mainInDataTysPanicAt r) b_m)))
        else
          iprop(∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
            outerInterpP γt E resBor resLoan outerChildEdge outerChildEdgeShr
              fd_sym i.arg_llbcs i.shrArgs r (normalizeBackIn [] b_m)) := by
    intro ps hps
    induction ps with
    | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons hd tl ih =>
      rcases hd with ⟨id_m, r⟩
      have hmem_hd := hps (id_m, r) (.head _)
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hmem_hd
      have hk_a : k < absIds.length := by simp [List.length_zip] at hk; omega
      have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
      rw [List.getElem_zip] at hzk
      have hr_mem : r ∈ fd_sym.regions := (Prod.mk.inj hzk).2 ▸ List.getElem_mem hk_r
      have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr_mem
      have hid_eq : (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m := by
        rw [← (Prod.mk.inj hzk).2, lookupRegionAbsId?_zip_getElem_p hlenAbs hnodupReg k hk_a hk_r]
        exact (Prod.mk.inj hzk).1
      iintro ⟨⟨Hhd_abs, Htl_abs⟩, ⟨Hhd_pool, Htl_pool⟩⟩
      ihave Htl := ih (fun q hq => hps q (.tail _ hq)) $$ [Htl_abs Htl_pool]
      · isplitl [Htl_abs]; · iexact Htl_abs
        · iexact Htl_pool
      isplitl [Hhd_abs Hhd_pool]
      · by_cases hni : nestedInner.contains r = Bool.true
        · have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hni
          simp only [hni, ↓reduceIte]
          icases Hhd_abs with ⟨Hpipe_abs, Hmain_abs⟩
          icases Hmain_abs with ⟨Hmain_abs, _⟩
          isplitl [Hpipe_abs]; · iexact Hpipe_abs
          irevert Hmain_abs; dsimp only [mainRegAbsP]; rw [hid_eq]; simp only [hni, ↓reduceIte]; iintro Hmain_abs
          icases ownAbsEntryNested_extract_qreq_dom_static $$ Hmain_abs with ⟨Hmain_abs, %hqreq_dom⟩
          have hreq_le_r : ∀ ℓ, optQpLe (fracsAbsReq id_m ℓ)
              ((regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool r id_m).add
                (retShrFold (([] : List RetShrLeaf).filter (·.ρ == r))) ℓ) := by
            intro ℓ
            cases hq : fracsAbsReq id_m ℓ with
            | none => exact optQpLe_none _
            | some _ =>
              exfalso
              have hcon := hqreq_dom ℓ (by rw [hq]; rfl)
              dsimp only [RegionAbs.containsLoanShr] at hcon
              obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
              rcases List.mem_append.mp hw with hw_e | hw_l
              · rcases (hb.ext_mem r w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hcw
              · obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw_l
                cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;> cases hcw
          have hcol_r_par : ∀ p ∈ fd_sym.params, ∀ ρ_in,
              p.2.collectNestedOuterRegions ρ_in ⊆
                outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in := fun p hp ρ_in _ h => by
            simp only [outerRegionsOfInner, List.mem_eraseDups, List.mem_append]
            exact .inl (List.mem_flatMap.mpr ⟨p, hp, h⟩)
          have hmut_ext_r : ∀ m ∈ muts.filter (·.ρ == r), m.τ.hasBorrows = Bool.false := by
            intro m hm
            have hm' := List.mem_filter.mp hm
            have hm_in : (m.ℓ_pl, m.τ) ∈ (fd_sym.params.zip i.arg_llbcs).flatMap
                fun q => llbcLoansAt r q.1.2 q.2 := by
              rw [hb.mut_llbc r]; exact List.mem_map.mpr ⟨m, hm, rfl⟩
            obtain ⟨q, hq_z, hq_ll⟩ := List.mem_flatMap.mp hm_in
            have hq1 := (List.of_mem_zip hq_z).1
            exact mut_noBor_of_nestedInner_p hne hr_ni (hparamShape q.1 hq1) (hregs_p_ns q.1 hq1)
              houter_sub (hcol_r_par q.1 hq1) hq_ll ((beq_iff_eq.mp hm'.2) ▸ hb.mut_nested_props m hm'.1)
          have hparam_split_mut :
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q =>
                llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) =
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) := by
            have hws_p : ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r) = []) ∨
                ((fd_sym.params.map Prod.snd).all (fun τ => !τ.mayEmitDirectMutProj r) = Bool.true) := by
              rcases wellShapedNested2Sig_param_directMut hne_of hws2 (hni_eq ▸ hr_ni) with h1 | h2'
              · exact .inl (List.isEmpty_iff.mp h1)
              · exact .inr (List.all_eq_true.mpr fun τ hτ => by simp [h2' τ hτ])
            by_cases hfn : (fd_sym.params.zip i.arg_llbcs).all (fun q => (llbcMutProjSlotsAt r q.1.2 q.2).isEmpty) = Bool.true
            · have hf0 : ∀ q ∈ fd_sym.params.zip i.arg_llbcs, llbcMutProjSlotsAt r q.1.2 q.2 = [] := fun q hq =>
                List.isEmpty_iff.mp (List.all_eq_true.mp hfn q hq)
              rw [List.flatMap_eq_nil_iff.mpr hf0, List.nil_append]
              change (List.map _ _).flatten = (List.map _ _).flatten
              congr 1; apply List.map_congr_left; intro q hq; rw [hf0 q hq, List.nil_append]
            · have hgn : ∀ q ∈ fd_sym.params.zip i.arg_llbcs, llbcNestedParamMutSlotsAt r q.1.2 q.2 = [] := by
                rcases hws_p with hp_nil | hp_nomay
                · intro q hq
                  have ht0 : q.1.2.nestedMutInnerDataTysAt r = [] :=
                    (List.flatMap_eq_nil_iff.mp hp_nil) q.1.2 (List.mem_map.mpr ⟨q.1, (List.of_mem_zip hq).1, rfl⟩)
                  exact llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil_p ht0
                · exfalso; apply hfn
                  refine List.all_eq_true.mpr fun q hq => List.isEmpty_iff.mpr ?_
                  have hnm := List.all_eq_true.mp hp_nomay q.1.2 (List.mem_map.mpr ⟨q.1, (List.of_mem_zip hq).1, rfl⟩)
                  simp only [Bool.not_eq_true'] at hnm
                  exact llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false hnm
              rw [List.flatMap_eq_nil_iff.mpr hgn, List.append_nil]
              change (List.map _ _).flatten = (List.map _ _).flatten
              congr 1; apply List.map_congr_left; intro q hq; rw [hgn q hq, List.append_nil]
          have hlinks_c := hlinks_clean r hr_ni
          obtain ⟨ls_mut, ls_sym, hls_eq, hmut_l, hsym_l⟩ := sortedMutThenSymProj_split hlinks_c.1
          have hlinksValid_r : ∀ l ∈ links r, (l.dataTy r).isSome = Bool.true := hlinksValid r hr_ni
          have hlinkTys_r := hlinkTys r hr_ni
          have hpmut_out_r : ∀ hvs, hvs.length =
              (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2)).length →
              absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 hvs ⊢
                concreteProjMut γt r
                  (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2)) hvs := by
            intro hvs hlen; rw [← hparam_split_mut] at hlen ⊢; exact hpmut_ext r S_sym hsym_ctx hvs hlen
          have hex_in_main : ∀ p ∈ edgesExtraIns edges id_m,
              p.1 = (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0 := by
            intro p hp
            obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hp
            have ⟨he_m, hcm⟩ := List.mem_filter.mp he_f
            obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he_m).2
            rw [FunDecl.finalSymState_abs] at hC_m
            have heq_C := hzip_A hC_m (hregion_mem_build hr_mem).1 (by
              dsimp only [mainRegAbsP]; rw [hC_id, beq_iff_eq.mp hcm, hid_eq])
            subst heq_C
            dsimp only [mainRegAbsP] at hC_w
            simp only [hni, ↓reduceIte] at hC_w
            exact List.mem_singleton.mp hC_w
          let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
          have hfilt_pipe_main : (edges.filter fun e => e.prodId == id_p) = (edges.filter fun e => e.consId == id_m) := by
            apply List.filter_congr; intro e he
            cases hp_e : (e.prodId == id_p) <;> cases hc_e : (e.consId == id_m)
            · rfl
            · exfalso
              have hpr := hex_in_main (e.prodId, e.pred)
                (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hc_e⟩, rfl⟩)
              dsimp only at hpr; dsimp only [id_p] at hp_e; rw [hpr] at hp_e; simp at hp_e
            · exfalso
              obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he).2
              rw [FunDecl.finalSymState_abs, hA_sig_eq] at hC_m
              obtain ⟨r', _, hC_r'⟩ := List.mem_flatMap.mp hC_m
              obtain ⟨id_p0, hid_p0_m, hid_p0_eq⟩ := lookupRegionAbsId?_mem_p hlenPipe hnd_nest hr_ni
              have hid_p_val : id_p = id_p0 := by dsimp only [id_p]; rw [hid_p0_eq]; rfl
              by_cases hni' : nestedInner.contains r' = Bool.true
              · have hni'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.true := hni'
                have hr'_ni : r' ∈ fd.toSymbolicFunDecl.nestedInnerRegions := List.contains_iff_mem.mp hni'
                simp only [hni'', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hC_r'
                rcases hC_r' with rfl | rfl
                · dsimp only at hC_w
                  obtain ⟨ρ', hρ', hρ'_eq⟩ := List.mem_filterMap.mp hC_w
                  obtain ⟨id_o, hid_o_m, hid_o_eq⟩ := lookupRegionAbsId?_mem_p hlenAbs hnodupReg
                    (houter_sub r' hr'_ni ρ' hρ').1
                  rw [hρ'_eq] at hid_o_eq
                  exact hdisj_ap id_o hid_o_m id_p0 hid_p0_m
                    (by rw [← Option.some.inj hid_o_eq, beq_iff_eq.mp hp_e, hid_p_val])
                · dsimp only at hC_w
                  have h_w := List.mem_singleton.mp hC_w
                  have hprod : e.prodId = id_p := beq_iff_eq.mp hp_e
                  have heq_r' : r = r' := lookupRegionAbsId?_inj_p hlenPipe hnd_pipe hnd_nest hr_ni
                    hr'_ni (by dsimp only [id_p] at hprod; rw [← hprod, h_w])
                  have hC_id' : (lookupRegionAbsId? (absIds.zip fd.toSymbolicFunDecl.regions) r').getD 0 = id_m := by
                    rw [← heq_r']; exact hid_eq
                  dsimp only at hC_id; rw [hC_id'] at hC_id; rw [← hC_id] at hc_e; simp at hc_e
              · have hnf'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
                  Bool.eq_false_iff.mpr hni'
                simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
            · rfl
          have hex_out_pipe_to_main :
              extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] ⊢
                extraOutsEval ctx₁ id_m (edgesExtraIns edges id_m) [] := by
            dsimp only [edgesExtraOuts, edgesExtraIns]
            rw [extraOutsEval_eq_of_map_snd_p ctx₁ ctx₁ id_p id_m
              (ys := (edges.filter fun e => e.consId == id_m).map fun e => (e.prodId, e.pred))
              (by rw [hfilt_pipe_main]; simp [List.map_map])]
          have hex_shr_pipe_to_main :
              extraShrEval (edgesExtraShrOuts edges id_p) ⊢
                extraShrEval (edgesExtraShrIns edges id_m) := by
            dsimp only [edgesExtraShrOuts, edgesExtraShrIns]
            rw [extraShrEval_eq_of_map_snd_p
              (ys := (edges.filter fun e => e.consId == id_m).map fun e => (e.prodId, e.shrPred))
              (by rw [hfilt_pipe_main]; simp [List.map_map])]
          have hex_out_main : edgesExtraOuts edges id_m = [] := by
            cases hm : edgesExtraOuts edges id_m with
            | nil => rfl
            | cons p _ =>
              exfalso
              have hp_mem : p ∈ edgesExtraOuts edges id_m := by rw [hm]; exact .head _
              obtain ⟨e, he_f, _⟩ := List.mem_map.mp hp_mem
              have ⟨he_m, hpm_e⟩ := List.mem_filter.mp he_f
              obtain ⟨C, hC_m, _, hC_w⟩ := (hedges_wf e he_m).2
              rw [FunDecl.finalSymState_abs, hA_sig_eq] at hC_m
              obtain ⟨r', _, hC_r'⟩ := List.mem_flatMap.mp hC_m
              obtain ⟨id_m0, hid_m0_m, hid_m0_eq⟩ := lookupRegionAbsId?_mem_p hlenAbs hnodupReg hr_mem
              have hid_m0' : id_m = id_m0 := by rw [← hid_eq, hid_m0_eq]; rfl
              by_cases hni' : nestedInner.contains r' = Bool.true
              · have hni'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.true := hni'
                have hr'_ni : r' ∈ fd.toSymbolicFunDecl.nestedInnerRegions := List.contains_iff_mem.mp hni'
                simp only [hni'', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hC_r'
                rcases hC_r' with rfl | rfl
                · dsimp only at hC_w
                  obtain ⟨ρ', hρ', hρ'_eq⟩ := List.mem_filterMap.mp hC_w
                  have heq_ρ := lookupRegionAbsId?_inj_p hlenAbs hnd_abs hnodupReg
                    (houter_sub r' hr'_ni ρ' hρ').1 hr_mem (by
                      rw [hρ'_eq]; change e.prodId = (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
                      rw [hid_eq, beq_iff_eq.mp hpm_e])
                  exact (houter_sub r' hr'_ni r (heq_ρ ▸ hρ')).2 hr_ni
                · dsimp only at hC_w
                  obtain ⟨id_p0, hid_p0_m, hid_p0_eq⟩ :=
                    lookupRegionAbsId?_mem_p hlenPipe hnd_nest hr'_ni
                  have heq_ip : id_m = id_p0 := by
                    rw [← beq_iff_eq.mp hpm_e, List.mem_singleton.mp hC_w, hid_p0_eq]; rfl
                  exact hdisj_ap id_m0 hid_m0_m id_p0 hid_p0_m (hid_m0'.symm.trans heq_ip)
              · have hnf'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
                  Bool.eq_false_iff.mpr hni'
                simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
          have hmut_ext_llbc_r : (fd_sym.params.zip i.arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
              ((muts.filter (·.ρ == r)).filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ) := by
            rw [hb.mut_llbc r, List.filter_filter]; simp [Bool.and_self]
          have hmut_ext_out_r : (A_ext r).1.flatMap activeBorrowMutTys =
              ((muts.filter (·.ρ == r)).filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
            rw [hb.mut_ext r, List.filter_filter]; simp [Bool.and_self]
          have hid_m_ct : ctx₁.childTys id_m = [] := by
            have hct := hctx_childTys _ (hregion_mem_build hr_mem).1
            dsimp only [mainRegAbsP] at hct
            rwa [hid_eq] at hct
          have hid_p_edge_nil : ctx₁.edgeChildTys id_p id_m = [] := by
            have hed := hctx_edge_nil _ ((hregion_mem_build hr_mem).2 hni) id_m
            dsimp only [pipeRegAbsP] at hed
            exact hed
          have hdisj_A_shr_r : ∀ w ∈ ([] : List Val) ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals,
              ∀ e ∈ paramShrs.flatten, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false := by
            intro w hw _ _ _
            rcases List.mem_append.mp hw with hw1 | hw2
            · rcases (hb.ext_mem r w).mp hw1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
            · obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw2
              cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;> rfl
          have hcls_cov_r : ∀ w ∈ ([] : List Val) ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals,
              ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs [] paramShrs.flatten r := by
            intro w hw _ hc
            rcases List.mem_append.mp hw with hw1 | hw2
            · rcases (hb.ext_mem r w).mp hw1 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hc
            · obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw2
              cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;> cases hc
          ihave Hmain_res := main_entry_to_ConcreteAbsInterpMainNestedG_ret
            (E := E) (ρ₁ := ρ₁) (remAbs := remAbs) (remAbsShr := remAbsShr)
            (A_out_ret_vals := []) (A_out_ret_projs := [])
            (mainEdgeOutTys := [])
            (muts_ret := []) (shrs_ret := []) (symBs_ret := []) (nestedSymBs_ret := [])
            (shrRets := []) (loansIn := []) (projMutIn := []) (projShrIn := [])
            (muts := muts.filter (·.ρ == r))
            (remTysLen := (fd_sym.remSlotTysPanicFor r).length)
            hne_r hls_eq hmut_l hsym_l hlinksValid_r (by rw [hlinkTys_r])
            hid_m_ct hid_p_edge_nil (fun _ => by dsimp only [remAbs]; rw [hid_eq])
            (by dsimp only [remAbsShr]; rw [hid_eq])
            hex_in_main hex_out_pipe_to_main hex_shr_pipe_to_main hex_out_main
            (by nofun) (hA_ext_noLoan r)
            rfl rfl (by nofun)
            hmut_ext_llbc_r hmut_ext_out_r
            (fun m hm hne_m => hL_mut m (List.mem_filter.mp hm).1 hne_m)
            hmut_ext_r (by nofun) (hprojs_ext_only r)
            (fun hvs hlen => by
              rw [List.eq_nil_of_length_eq_zero hlen]
              dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial)
            (by dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial)
            hpmut_out_r (hpshr_ext r S_sym hsym_ctx)
            .nil (hshr_perm_out_fn r)
            hreq_le_r (hout_sum_main id_m r hmem_hd) (by nofun) .nil hLS_ext hnd_ext (by nofun)
            rfl (by rw [← hparam_split_mut]; exact hb.projBorrows_len r)
            hdisj_A_shr_r hcls_cov_r (noPureShr := Bool.true) (fun hnp _ => by cases hnp) $$ [Hmain_abs Hhd_pool]
          · isplitl [Hmain_abs]; · dsimp only [List.nil_append]; iexact Hmain_abs
            · iexact Hhd_pool
          icases Hmain_res with ⟨%b_m, %hb_m, Hmain_c⟩
          iexists b_m; isplitl []; · ipureintro; exact hb_m
          have hrem_dvs_r : ∀ hvs, remAbs r hvs ⊢
              remAbs r hvs ∗ ⌜List.Forall₂ DataValHasTy hvs (fd_sym.remSlotTysPanicFor r)⌝ := by
            intro hvs
            dsimp only [remAbs]
            iintro ⟨Hrl, Hp, Hex⟩
            icases (remLinksRes_extract_dataValHasTy_p (r := r) (links := links r) (hvs := hvs)
              hlinksValid_r) $$ Hrl with ⟨Hrl', %hfa⟩
            rw [hlinkTys_r] at hfa
            isplitl [Hrl' Hp Hex]
            · isplitl [Hrl']; · iexact Hrl'
              isplitl [Hp]; · iexact Hp
              · iexact Hex
            · ipureintro; exact hfa
          have hperm_id : (fun mainIns => b_m (permMainIns 0 0 ls_mut.length mainIns)) = b_m := by
            funext mainIns
            dsimp only [permMainIns]
            simp [List.take_append_drop]
          have hkp_r : llbcBorrowsOutListAtNested r fd_sym.params i.arg_llbcs =
              (fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2 :=
            llbcBorrowsOutListAtNested_eq_flatMap r (by simpa [fd_sym] using hlen_llbcs)
          dsimp only [mainInterpP]
          rw [hkp_r, show (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.false by simp [hhasMut]]
          irevert Hmain_c
          simp only [List.length_nil, hperm_id, shrTokAt, List.filter_nil, List.map_nil, Bool.not_true, Bool.false_and]
          iintro Hmain_c
          iapply (concreteAbsInterpMainNestedG_normalizeBackIn_rem_p hrem_dvs_r)
          iexact Hmain_c
        · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          have hr_not_ni : r ∉ nestedInner := fun hm => hni (List.contains_iff_mem.mpr hm)
          have hcol_nil := collectNestedOuter_nil_of_not_inner hr_mem hr_not_ni
          have hpar_nmp_r : ∀ q ∈ fd_sym.params.zip i.arg_llbcs,
              llbcNestedParamMutSlotsAt r q.1.2 q.2 = [] := fun q hq =>
            llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_p r
              (hcol_nil.1 q.1 (List.of_mem_zip hq).1)
          have hpar_nas_r : ∀ q ∈ fd_sym.params.zip i.arg_llbcs,
              llbcNestedAdtShrSlotsAt r q.1.2 q.2 = [] := fun q hq =>
            llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_p r
              (hcol_nil.1 q.1 (List.of_mem_zip hq).1)
          have hpmut_out_r : ∀ hvs, hvs.length =
                ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
              absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 hvs ⊢
                concreteProjMut γt r ((fd_sym.params.zip i.arg_llbcs).flatMap
                  fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs := by
            intro hvs hlen
            have hfeq : ((fd_sym.params.zip i.arg_llbcs).flatMap fun q =>
                  llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) =
                (fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2 := by
              change (List.map _ _).flatten = (List.map _ _).flatten
              congr 1; apply List.map_congr_left; intro q hq; rw [hpar_nmp_r q hq, List.append_nil]
            have h := hpmut_ext r S_sym hsym_ctx hvs (by rw [hfeq]; exact hlen)
            rwa [hfeq] at h
          have hpshr_out_r : absProjShrOutputs (GF := GF) γt S_sym (A_ext r).2 ⊢
              rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
                concreteProjShr γt r ((fd_sym.params.zip i.arg_llbcs).flatMap
                  fun q => adtShrSlotsAt r q.1.2 q.2) := by
            have hfeq : ((fd_sym.params.zip i.arg_llbcs).flatMap fun q =>
                  adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) =
                (fd_sym.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 := by
              change (List.map _ _).flatten = (List.map _ _).flatten
              congr 1; apply List.map_congr_left; intro q hq; rw [hpar_nas_r q hq, List.append_nil]
            have h := hpshr_ext r S_sym hsym_ctx
            rwa [hfeq] at h
          have hlo_r : links r = [] := hlinks_outer_nil r hr_not_ni
          icases Hhd_abs with ⟨Hhd_abs, _⟩
          irevert Hhd_abs
          dsimp only [mainRegAbsP]
          rw [hlo_r, hid_eq, hnf]
          simp only [List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
          iintro Hhd_abs
          icases ownAbsEntryNested_extract_qreq_dom_static $$ Hhd_abs with ⟨Hhd_abs, %hqreq_dom⟩
          have hreq_le_r : ∀ ℓ, optQpLe (fracsAbsReq id_m ℓ)
              ((regionPoolInFrac [] paramShrs.flatten fracsAbsReq f_pool r id_m).add
                (retShrFold (([] : List RetShrLeaf).filter (·.ρ == r))) ℓ) := by
            intro ℓ
            cases hq : fracsAbsReq id_m ℓ with
            | none => exact optQpLe_none _
            | some _ =>
              exfalso
              have hcon := hqreq_dom ℓ (by rw [hq]; rfl)
              dsimp only [RegionAbs.containsLoanShr] at hcon
              obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
              rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hcw
          have hex_in_outer : edgesExtraIns edges id_m = [] := by
            cases hm : edgesExtraIns edges id_m with
            | nil => rfl
            | cons p _ =>
              exfalso
              have hp_mem : p ∈ edgesExtraIns edges id_m := by rw [hm]; exact .head _
              obtain ⟨e, he_f, _⟩ := List.mem_map.mp hp_mem
              have ⟨he_m, hcm⟩ := List.mem_filter.mp he_f
              obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he_m).2
              rw [FunDecl.finalSymState_abs] at hC_m
              have heq_C := hzip_A hC_m (hregion_mem_build hr_mem).1 (by
                dsimp only [mainRegAbsP]; rw [hC_id, beq_iff_eq.mp hcm, hid_eq])
              subst heq_C
              dsimp only [mainRegAbsP] at hC_w
              simp [hr_not_ni] at hC_w
          let waiting := nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)
          have hnd_w : (waiting.map fun ρ_in =>
              (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0).Nodup :=
            hnd_map (hnd_nest.sublist List.filter_sublist) fun _ ha _ hb =>
              lookupRegionAbsId?_inj_p hlenPipe hnd_pipe hnd_nest (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
          have hcons_perm : (ctx₁.consumers id_m).Perm
              (waiting.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
            have hcm := hctx_cons _ (hregion_mem_build hr_mem).1
            dsimp only [mainRegAbsP, RegionAbs.consumers] at hcm
            rw [hid_eq, hnf] at hcm; simp only [Bool.false_eq_true, ↓reduceIte] at hcm; rw [hcm]
            have hgo : ∀ l : List RegionVar, (∀ ρ ∈ l, ρ ∈ nestedInner) →
                ((l.filterMap fun r_in =>
                  (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe =>
                    (id_pipe, ([] : List DataTy))).map Prod.fst) =
                l.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0 := by
              intro l hl; induction l with
              | nil => rfl
              | cons ρ_in rest ih =>
                obtain ⟨id_p, _, hlp⟩ := lookupRegionAbsId?_mem_p hlenPipe hnd_nest (hl ρ_in (.head _))
                rw [List.filterMap_cons, List.map_cons, hlp]
                simp only [Option.map_some, List.map_cons, Option.getD_some]
                exact congrArg _ (ih fun ρ hρ => hl ρ (.tail _ hρ))
            have hf_eq : nestedInner.filter (fun r_in => (fd_sym.outerRegionsOfInner r_in).contains r) = waiting := by
              dsimp only [waiting]; rw [houter_of_eq]
            rw [hf_eq, hgo waiting fun ρ hρ => (List.mem_filter.mp hρ).1]
          have hsub_w_core : ∀ e ∈ edges, (e.prodId == id_m) = Bool.true →
              e.consId ∈ waiting.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
            intro e he_m hpm_e
            obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he_m).2
            rw [FunDecl.finalSymState_abs, hA_sig_eq] at hC_m
            obtain ⟨r', _, hC_r'⟩ := List.mem_flatMap.mp hC_m
            by_cases hni' : nestedInner.contains r' = Bool.true
            · have hni'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.true := hni'
              have hr'_ni : r' ∈ nestedInner := List.contains_iff_mem.mp hni'
              simp only [hni'', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hC_r'
              rcases hC_r' with rfl | rfl
              · dsimp only at hC_w
                obtain ⟨ρ', hρ', hρ'_eq⟩ := List.mem_filterMap.mp hC_w
                have hρ'_eq_r : ρ' = r := lookupRegionAbsId?_inj_p hlenAbs hnd_abs hnodupReg
                  (houter_sub r' hr'_ni ρ' hρ').1 hr_mem (by
                    rw [hρ'_eq]; change e.prodId = (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
                    rw [hid_eq, beq_iff_eq.mp hpm_e])
                subst hρ'_eq_r
                exact List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hr'_ni, List.contains_iff_mem.mpr (houter_of_eq ▸ hρ')⟩, hC_id⟩
              · dsimp only at hC_w
                obtain ⟨id_p0, hid_p0_m, hid_p0_eq⟩ := lookupRegionAbsId?_mem_p hlenPipe hnd_nest hr'_ni
                obtain ⟨id_m0, hid_m0_m, hid_m0_eq⟩ := lookupRegionAbsId?_mem_p hlenAbs hnodupReg hr_mem
                have hid_m0' : id_m = id_m0 := by rw [← hid_eq, hid_m0_eq]; rfl
                have heq_ip : id_m = id_p0 := by rw [← beq_iff_eq.mp hpm_e, List.mem_singleton.mp hC_w, hid_p0_eq]; rfl
                exfalso; exact hdisj_ap id_m0 hid_m0_m id_p0 hid_p0_m (hid_m0'.symm.trans heq_ip)
            · simp only [show fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false from Bool.eq_false_iff.mpr hni',
                Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
              rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
          have hchild_pack :
              absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
                extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
                [∗list] ρ_in ∈ waiting, outerChildEdge r ρ_in [] := by
            have hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [] := fun cid _ => by
              have hed := hctx_edge_nil _ (hregion_mem_build hr_mem).1 cid
              dsimp only [mainRegAbsP] at hed; rwa [hid_eq] at hed
            exact retOuterChildEdge_pack hid_eq hcons_perm hcons_nil hnd_w
              (fun _ hp => by obtain ⟨e, hf, rfl⟩ := List.mem_map.mp hp; exact hsub_w_core e (List.mem_filter.mp hf).1 (List.mem_filter.mp hf).2)
              [] rfl
          have hchild_shr_pack :
              absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
                extraShrEval (edgesExtraShrOuts edges id_m) ⊢
                [∗list] ρ_in ∈ waiting, outerChildEdgeShr r ρ_in :=
            retOuterChildEdgeShr_pack hid_eq hcons_perm hnd_w
              (fun _ hp => by obtain ⟨e, hf, rfl⟩ := List.mem_map.mp hp; exact hsub_w_core e (List.mem_filter.mp hf).1 (List.mem_filter.mp hf).2)
          have hext_pb_len : ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
              ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length := by
            have hpl := hb.projBorrows_len r
            have hfeq : ((fd_sym.params.zip i.arg_llbcs).flatMap fun q =>
                  llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) =
                (fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2 := by
              change (List.map _ _).flatten = (List.map _ _).flatten
              congr 1; apply List.map_congr_left; intro q hq; rw [hpar_nmp_r q hq, List.append_nil]
            rw [hfeq] at hpl; exact hpl
          have hid_m_ct : ctx₁.childTys id_m = [] := by
            have hct := hctx_childTys _ (hregion_mem_build hr_mem).1
            dsimp only [mainRegAbsP] at hct
            rwa [hid_eq] at hct
          ihave Houter_res := outer_entry_to_ConcreteAbsInterpOuterNestedG
            (resBor := resBor) (resLoan := resLoan)
            (outerChildEdge := outerChildEdge) (outerChildEdgeShr := outerChildEdgeShr)
            (waitingInners := waiting)
            (A_out_ret_vals := []) (A_out_ret_projs := [])
            (outerEdgeOutTys := (nestedInner.filter (fun r_in =>
              (fd_sym.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
                (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, []))
            (muts_ret := []) (shrs_ret := []) (symBs_ret := []) (nestedSymBs_ret := [])
            (shrRets := []) (loansIn := []) (projMutIn := []) (projShrIn := [])
            hne_r hid_m_ct hex_in_outer hchild_pack hchild_shr_pack
            (hresBor_out r) (by nofun) (by nofun) (hA_ext_noLoan r)
            rfl rfl (hb.mut_llbc r) (hb.mut_ext r) hL_mut
            (by nofun) (hprojs_ext_only r)
            (fun hvs hlen => by
              rw [List.eq_nil_of_length_eq_zero hlen]
              dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial)
            (by dsimp only [absProjShrInputs]; iintro _; ipureintro; trivial)
            hpmut_out_r hpshr_out_r
            .nil (hshr_perm_out_fn r)
            hreq_le_r (hout_sum_main id_m r hmem_hd) (by nofun) .nil hLS_ext hnd_ext (by nofun)
            rfl hext_pb_len
            (fun w hw _ _ _ => by
              rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
            (fun w hw _ hc => by
              rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hc)
            Bool.true $$ [Hhd_abs Hhd_pool]
          · isplitl [Hhd_abs]; · dsimp only [List.nil_append]; iexact Hhd_abs
            · iexact Hhd_pool
          icases Houter_res with ⟨%b_m, %hb_m, Houter_c⟩
          iexists b_m; isplitl []; · ipureintro; exact hb_m
          have hkp_r : llbcBorrowsOutListAtNested r fd_sym.params i.arg_llbcs =
              (fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2 :=
            llbcBorrowsOutListAtNested_eq_flatMap r (by simpa [fd_sym] using hlen_llbcs)
          dsimp only [outerInterpP]
          rw [hkp_r, hni_eq, show (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.false by simp [hhasMut]]
          irevert Houter_c
          simp only [shrTokAt, List.filter_nil, List.map_nil, Bool.not_true, Bool.false_and]
          iintro Houter_c
          iapply concreteAbsInterpOuterNestedG_normalizeBackIn_empty_p
          iexact Houter_c
      · iexact Htl
  ihave Hpass1_res := hpass1 (absIds.zip fd_sym.regions) (fun _ h => h) $$ [Habs Hpools]
  · isplitl [Habs]; · iexact Habs
    · iexact Hpools
  have hpass2 : ∀ (ps : List (AbsId × RegionVar)),
      (∀ p ∈ ps, p ∈ absIds.zip fd_sym.regions) →
      iprop([∗list] p ∈ ps,
        let r := p.2
        if nestedInner.contains r then
          let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
          iprop(OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁
              (fracsAbsReq id_p) (fracsAbsOut id_p)
              (pipeRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
                A_ext_pipe links Bool.true r)
              (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
              (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ∗
            (∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
              mainInterpP γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs r
                (normalizeBackIn (fd_sym.mainInDataTysPanicAt r) b_m)))
        else
          iprop(∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
            outerInterpP γt E resBor resLoan outerChildEdge outerChildEdgeShr
              fd_sym i.arg_llbcs i.shrArgs r (normalizeBackIn [] b_m))) ⊢
      ∃ (backs_ps : List (BackClosure Eff)),
        ⌜backs_ps.length = (ps.flatMap fun p => if nestedInner.contains p.2 then [0, 1] else [0]).length ∧
          lookupBacksITree ρ₁ (ps.flatMap fun p =>
            if nestedInner.contains p.2 then [(lookupRegionAbsId? (pipeIds.zip nestedInner) p.2).getD 0, p.1]
            else [p.1]) = some backs_ps⌝ ∗
        ([∗list] entry ∈ pairRegionsWithNestedBacks (ps.map Prod.snd) nestedInner
            (((ps.flatMap fun p =>
              if nestedInner.contains p.2 then [fd_sym.pipeInDataTysPanicAt p.2, fd_sym.mainInDataTysPanicAt p.2]
              else [[]]).zip
                (adaptWrapNestedPanic fd_sym ps backs_ps)).map
              fun (inTys, b) => normalizeBackIn inTys b),
          let r := entry.1
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                iprop(pipeInterpP γt E resBor resLoan remAbs outerChildEdge
                    remAbsShr outerChildEdgeShr fd_sym i.arg_llbcs r b_pipe ∗
                  mainInterpP γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs r b_main)
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                outerInterpP γt E resBor resLoan outerChildEdge outerChildEdgeShr
                  fd_sym i.arg_llbcs i.shrArgs r b_main
            | _ => iprop(False)) := by
    intro ps hps
    induction ps with
    | nil =>
      iintro _; iexists []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      · dsimp only [List.map, pairRegionsWithNestedBacks]
        iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons hd tl ih =>
      rcases hd with ⟨id_m, r⟩
      have hmem_hd := hps (id_m, r) (.head _)
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hmem_hd
      have hk_a : k < absIds.length := by simp [List.length_zip] at hk; omega
      have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
      rw [List.getElem_zip] at hzk
      have hr_mem : r ∈ fd_sym.regions := (Prod.mk.inj hzk).2 ▸ List.getElem_mem hk_r
      have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr_mem
      have hid_eq : (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m := by
        rw [← (Prod.mk.inj hzk).2, lookupRegionAbsId?_zip_getElem_p hlenAbs hnodupReg k hk_a hk_r]
        exact (Prod.mk.inj hzk).1
      iintro ⟨Hhd_1, Htl_1⟩
      icases ih (fun q hq => hps q (.tail _ hq)) $$ Htl_1 with ⟨%bs_tl, %⟨hbs_len, hlook_tl⟩, Htl_res⟩
      by_cases hni : nestedInner.contains r = Bool.true
      · have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hni
        irevert Hhd_1; dsimp only; simp only [hni, ↓reduceIte]; iintro Hhd_1
        icases Hhd_1 with ⟨Hpipe_abs, Hmain_ex⟩
        icases Hmain_ex with ⟨%b_m, %hb_m, Hmain_c⟩
        let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
        let outerParents := ((outerOf r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
          (fun ρ' => (ρ', 0))
        have hlinks_c := hlinks_clean r hr_ni
        obtain ⟨ls_mut, ls_sym, hls_eq, hmut_l, hsym_l⟩ := sortedMutThenSymProj_split hlinks_c.1
        have hpipe_ext_eq : A_ext_pipe r =
            (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
              fun m => .pendingProjLoans m.ℓ_ext m.τ [r] := by
          rw [hA_ext_pipe_eq r hr_ni, hb.pipe_ext_eq r, hb.pipe_out_eq r, List.filter_append]
          have hf1 : ((muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
              fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r]).filter AbsProj.isPendingProjLoans =
              (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
                fun m => .pendingProjLoans m.ℓ_ext m.τ [r] :=
            List.filter_eq_self.mpr fun p hp => by
              obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; rfl
          have hf2 : ((muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
              fun m => AbsProj.pendingProjBorrows m.ℓ_out m.τ [r]).filter AbsProj.isPendingProjLoans = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by
              obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp; simp [AbsProj.isPendingProjLoans]
          rw [hf1, hf2, List.append_nil]
        have hpending_eq : llbcNestedPendingLoansListAt r fd_sym.params i.arg_llbcs =
            (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (m.ℓ_pl, m.τ) := by
          have hnot_in_r : ∀ ρ' ∈ outerRegionsOfInner fd_sym.params fd_sym.retTy r, ρ' ≠ r := fun ρ' hρ' heq => by
            rw [show outerRegionsOfInner fd_sym.params fd_sym.retTy = outerOf from houter_of_eq] at hρ'
            exact (hws2_facts.1 r hr_ni ρ' hρ').2 (heq ▸ hr_ni)
          exact llbcNestedPendingLoansListAt_eq_of_outer_subsingleton
            (by simpa [fd_sym] using hlen_llbcs) hb.mut_llbc hb.mut_nested_props
            hnot_in_r (houter_subsingleton r hr_ni)
        have hpending_tys : (llbcNestedPendingLoansListAt r fd_sym.params i.arg_llbcs).filterMap
            (fun p => giveBackDataTy? [r] p.2) = fd_sym.pipeInDataTysPanicAt r :=
          llbcNestedPendingLoansListAt_tys_eq r htm_args (by simpa [fd_sym] using hlen_llbcs)
        have hpipe_mem := (hregion_mem_build hr_mem).2 hni
        have hpipe_out_empty : fracsAbsOut id_p = FracMap.empty := by
          funext ℓ
          have hco := hfrac_out_cov _ hpipe_mem ℓ
          have hf : (pipeRegAbsP nestedInner fd_sym.regions absIds pipeIds fd_sym.outerRegionsOfInner
              A_ext_pipe links Bool.true r).containsTopBorrowShrRes ℓ = Bool.false := by
            dsimp only [pipeRegAbsP, RegionAbs.containsTopBorrowShrRes]
            rw [List.any_eq_false]
            intro w hw
            obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw
            cases l <;> simp [InternalLink.pipeVals] at hlw; cases hlw; simp [Val.containsTopBorrowShrRes]
          rw [hf] at hco
          cases hq : fracsAbsOut id_p ℓ
          · rfl
          · exfalso; rw [hq] at hco; cases hco
        icases ownAbsEntryNested_extract_qreq_dom_static $$ Hpipe_abs with ⟨Hpipe_abs, %hqreq_pipe_dom⟩
        have hpipe_req_empty : fracsAbsReq id_p = FracMap.empty := by
          funext ℓ
          cases hq : fracsAbsReq id_p ℓ with
          | none => rfl
          | some _ =>
            exfalso
            have hco := hqreq_pipe_dom ℓ (by rw [hq]; rfl)
            dsimp only [pipeRegAbsP, RegionAbs.containsLoanShr] at hco
            obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hco
            obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw
            cases l <;> simp [InternalLink.pipeVals] at hlw; cases hlw; cases hcw
        have hnd_o : (outerOf r).Nodup := by
          dsimp only [outerOf, outerRegionsOfInnerTys, outerRegionsOfInner]; exact list_nodup_eraseDups_p _
        have hnd_op : (outerParents.map fun p =>
            (lookupRegionAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Nodup := by
          dsimp only [outerParents]
          rw [List.map_map]
          refine hnd_map (hnd_o.sublist List.filter_sublist) fun a ha b hb heq => ?_
          exact lookupRegionAbsId?_inj_p hlenAbs hnd_abs hnodupReg
            (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
            (List.contains_iff_mem.mp (List.mem_filter.mp hb).2) heq
        let outerWaits := (fd_sym.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds.zip fd_sym.regions))
        have hwaits_perm : outerWaits.Perm (outerParents.map fun p =>
            (lookupRegionAbsId? (absIds.zip fd_sym.regions) p.1).getD 0) := by
          apply list_nodup_perm_iff_p
          · dsimp only [outerWaits]
            have hnd_f : (fd_sym.outerRegionsOfInner r).Nodup := by rw [houter_of_eq]; exact hnd_o
            have hnd_fm : ∀ {α β : Type _} (f : α → Option β) (l : List α), l.Nodup →
                (∀ a b y, a ∈ l → b ∈ l → f a = some y → f b = some y → a = b) →
                (l.filterMap f).Nodup := by
              intro α β f l hnd hinj
              induction l with
              | nil => exact .nil
              | cons a l ih =>
                cases hfa : f a with
                | none =>
                  simp only [List.filterMap_cons, hfa]
                  exact ih (List.nodup_cons.mp hnd).2 fun x y z hx hy => hinj x y z (.tail _ hx) (.tail _ hy)
                | some y =>
                  simp only [List.filterMap_cons, hfa, List.nodup_cons]
                  refine ⟨fun hy => ?_,
                    ih (List.nodup_cons.mp hnd).2 fun x y z hx hy => hinj x y z (.tail _ hx) (.tail _ hy)⟩
                  obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hy
                  exact (List.nodup_cons.mp hnd).1 (hinj a b y (.head _) (.tail _ hb) hfa hfb ▸ hb)
            refine hnd_fm _ _ hnd_f fun a b id_y _ _ hfa hfb => ?_
            have ha_mem := lookupRegionAbsId?_eq_some_mem_zip_p hfa
            have hb_mem := lookupRegionAbsId?_eq_some_mem_zip_p hfb
            obtain ⟨ka, hka, hzka⟩ := List.getElem_of_mem ha_mem
            obtain ⟨kb, hkb, hzkb⟩ := List.getElem_of_mem hb_mem
            have hka_a : ka < absIds.length := by simp [List.length_zip] at hka; omega
            have hkb_a : kb < absIds.length := by simp [List.length_zip] at hkb; omega
            have hka_r : ka < fd_sym.regions.length := by simp [List.length_zip] at hka; omega
            have hkb_r : kb < fd_sym.regions.length := by simp [List.length_zip] at hkb; omega
            rw [List.getElem_zip] at hzka hzkb
            have hk_eq : ka = kb := (hnd_abs.getElem_inj).mp ((Prod.mk.inj hzka).1.trans (Prod.mk.inj hzkb).1.symm)
            subst hk_eq
            exact (Prod.mk.inj hzka).2.symm.trans (Prod.mk.inj hzkb).2
          · exact hnd_op
          · intro cid
            dsimp only [outerWaits, outerParents]
            simp only [List.mem_filterMap, List.mem_map, List.mem_filter, Prod.exists]
            constructor
            · rintro ⟨ρ', hρ', hget⟩
              have hρ'_reg := (houter_sub r hr_ni ρ' hρ').1
              obtain ⟨id_o, _, hlo⟩ := lookupRegionAbsId?_mem_p hlenAbs hnodupReg hρ'_reg
              rw [hlo] at hget; obtain rfl := Option.some.inj hget
              exact ⟨ρ', 0,
                ⟨ρ', ⟨houter_of_eq ▸ hρ', List.contains_iff_mem.mpr hρ'_reg⟩, rfl⟩, by rw [hlo]; rfl⟩
            · rintro ⟨ρ₁', _, ⟨ρ₂', ⟨hρ', hρ'_reg⟩, heq_p⟩, hget⟩
              obtain ⟨rfl, _⟩ := Prod.mk.inj heq_p
              have hρ'_m : ρ₂' ∈ fd_sym.outerRegionsOfInner r := houter_of_eq ▸ hρ'
              obtain ⟨id_o, _, hlo⟩ := lookupRegionAbsId?_mem_p hlenAbs hnodupReg (List.contains_iff_mem.mp hρ'_reg)
              rw [hlo] at hget; exact ⟨ρ₂', hρ'_m, by rw [hlo, ← hget]; rfl⟩
        have hcov_in : ∀ e ∈ edges, e.consId = id_p →
            e.prodId ∈ outerParents.map fun p => (lookupRegionAbsId? (absIds.zip fd_sym.regions) p.1).getD 0 := by
          intro e he hce
          obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he).2
          rw [FunDecl.finalSymState_abs] at hC_m
          have heq_C := hzip_A hC_m hpipe_mem (by dsimp only [pipeRegAbsP]; rw [hC_id, hce])
          subst heq_C
          dsimp only [pipeRegAbsP] at hC_w
          exact hwaits_perm.subset hC_w
        have hchild_extract_ :
            concreteChildEdgesIn outerChildEdge r outerParents [] ⊢
              ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
                extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] :=
          retOuterChildEdge_extract (ctx₁ := ctx₁) (edges := edges) (regions := fd_sym.regions)
            (nestedInner := nestedInner) (absIds := absIds) (pipeIds := pipeIds)
            rfl hnd_op hwaits_perm.symm hcov_in [] (by
              dsimp only [outerParents]
              clear hnd_op hwaits_perm hcov_in
              induction ((outerOf r).filter fun ρ' => fd_sym.regions.contains ρ') with
              | nil => rfl
              | cons _ _ ih_o => simp [ih_o])
        have hchild_extract :
            ([∗list] p ∈ outerParents, outerChildEdge p.1 r []) ⊢
              ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
                extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] := by
          have hce_eq : concreteChildEdgesIn outerChildEdge r outerParents [] =
              iprop([∗list] p ∈ outerParents, outerChildEdge p.1 r []) := by
            dsimp only [outerParents]
            clear hnd_op hwaits_perm hcov_in hchild_extract_
            induction ((outerOf r).filter fun ρ' => fd_sym.regions.contains ρ') with
            | nil => simp [concreteChildEdgesIn]
            | cons ρ' rs ih_o => simp [concreteChildEdgesIn, ih_o]
          rw [← hce_eq]; exact hchild_extract_
        have hchild_shr_extract :
            ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ⊢
              ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗
                extraShrEval (edgesExtraShrIns edges id_p) :=
          retOuterChildEdgeShr_extract (ctx₁ := ctx₁) (edges := edges) (regions := fd_sym.regions)
            (nestedInner := nestedInner) (absIds := absIds) (pipeIds := pipeIds)
            rfl hnd_op hwaits_perm.symm hcov_in
        irevert Hpipe_abs; dsimp only [pipeRegAbsP]
        rw [hpipe_req_empty, hpipe_out_empty]
        iintro Hpipe_abs
        have hpipe_ct_nil : ctx₁.childTys id_p = [] := by
          have hct := hctx_childTys _ hpipe_mem
          dsimp only [pipeRegAbsP] at hct
          exact hct
        ihave Hpipe_res := pipe_entry_to_ConcreteAbsInterpPipeG
          (resBor := resBor) (resLoan := resLoan)
          (remAbs := fun r hvs =>
            let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
            iprop(remLinksRes (GF := GF) γt L S_sym r (links r) hvs ∗
              absChildOutOutputs ctx₁ id_p (ctx₁.consumers id_p) [] ∗
              extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []))
          (outerChildEdge := outerChildEdge)
          (remAbsShr := fun r =>
            let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
            iprop(absChildOutShrOutputs ctx₁ id_p (ctx₁.consumers id_p) ∗
              extraShrEval (edgesExtraShrOuts edges id_p)))
          (outerChildEdgeShr := outerChildEdgeShr)
          (pipeEdgeOutTys := [((lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0, [])])
          (outerParents := outerParents)
          (pipeInTys := fd_sym.pipeInDataTysPanicAt r)
          (remTysLen := (fd_sym.remSlotTysPanicFor r).length)
          hne_r hls_eq hmut_l hsym_l (hlinksValid r hr_ni) (congrArg List.length (hlinkTys r hr_ni))
          hpipe_ext_eq hpending_eq hpending_tys (hresBor_in r)
          (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
          (fun _ => rfl) rfl
          (fun cid hcid => by
            obtain ⟨ρ', hρ', hget⟩ := List.mem_filterMap.mp hcid
            have hρ'_reg := (houter_sub r hr_ni ρ' hρ').1
            have hid_eq' : (lookupRegionAbsId? (absIds.zip fd_sym.regions) ρ').getD 0 = cid := by
              rw [hget]; rfl
            have hed := hctx_edge_nil _ (hregion_mem_build hρ'_reg).1 id_p
            dsimp only [mainRegAbsP] at hed
            rwa [hid_eq'] at hed)
          hpipe_ct_nil hchild_extract hchild_shr_extract Bool.true $$ Hpipe_abs
        icases Hpipe_res with ⟨%b_p, %hb_p, Hpipe_c⟩
        have hpipe_cons_eq : ctx₁.consumers id_p = [id_m] := by
          have hcm := hctx_cons _ hpipe_mem
          dsimp only [pipeRegAbsP, RegionAbs.consumers] at hcm
          simpa [hid_eq] using hcm
        have hpipe_rem_eqv : ∀ hvs,
            iprop(remLinksRes (GF := GF) γt L S_sym r (links r) hvs ∗
              absChildOutOutputs ctx₁ id_p (ctx₁.consumers id_p) [] ∗
              extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []) ⊣⊢ remAbs r hvs := by
          intro hvs
          dsimp only [remAbs]
          rw [hid_eq, hpipe_cons_eq]
          have hnil_e : ctx₁.edgeChildTys id_p id_m = [] := by
            have hed := hctx_edge_nil _ hpipe_mem id_m
            dsimp only [pipeRegAbsP] at hed
            exact hed
          have ha : absChildOutOutputs (GF := GF) ctx₁ id_p [id_m] [] ⊣⊢ ctx₁.remAbs id_p id_m [] := by
            dsimp only [absChildOutOutputs]
            rw [hnil_e]
            exact BI.sep_emp
          exact BI.sep_congr_right (BI.sep_congr_left ha)
        have hpipe_remShr_eqv :
            iprop(absChildOutShrOutputs ctx₁ id_p (ctx₁.consumers id_p) ∗
              extraShrEval (edgesExtraShrOuts edges id_p)) ⊣⊢ remAbsShr r := by
          dsimp only [remAbsShr]
          rw [hid_eq, hpipe_cons_eq]
          have ha : absChildOutShrOutputs (GF := GF) ctx₁ id_p [id_m] ⊣⊢ ctx₁.remAbsShr id_p id_m := by
            dsimp only [absChildOutShrOutputs]
            exact BI.sep_emp
          exact BI.sep_congr_left ha
        ihave Hpipe_c' := concreteAbsInterpPipeG_congr_remAbs_p hpipe_rem_eqv hpipe_remShr_eqv $$ Hpipe_c
        have hpipe_norm_eq :
            normalizeBackIn (fd_sym.pipeInDataTysPanicAt r) b_p =
            normalizeBackIn (fd_sym.pipeInDataTysPanicAt r)
              (fun pipeIns => b_p (pipeIns.take (fd_sym.pipeInPendLenAt r))) :=
          (normalizeBackIn_take_len_p (fd_sym.pipeInDataTysPanicAt r) b_p).symm
        iexists b_p :: b_m :: bs_tl
        isplitl []
        · ipureintro
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons, List.flatMap_cons, hni, ↓reduceIte,
              List.cons_append, List.nil_append]
            rw [hbs_len]
          · simp only [List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append]
            rw [lookupBacksITree_eq_some_iff_p] at hlook_tl ⊢
            exact .cons hb_p (.cons hb_m hlook_tl)
        · dsimp only [adaptWrapNestedPanic]
          rw [show fd_sym.nestedInnerRegions.contains r = Bool.true from hni]
          simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append,
            List.nil_append, List.zip_cons_cons, pairRegionsWithNestedBacks]
          iapply BI.BigSepL.bigSepL_cons.mpr
          dsimp only
          simp only [↓reduceIte]
          isplitl [Hpipe_c' Hmain_c]
          · isplitl [Hpipe_c']
            · dsimp only [pipeInterpP]
              rw [← hpipe_norm_eq, show (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.false by simp [hhasMut]]
              irevert Hpipe_c'; simp only [Bool.not_true, Bool.false_and]; iintro Hpipe_c'
              iexact Hpipe_c'
            · iexact Hmain_c
          · iexact Htl_res
      · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        irevert Hhd_1; dsimp only; simp only [hnf, Bool.false_eq_true, ↓reduceIte]; iintro Hhd_1
        icases Hhd_1 with ⟨%b_m, %hb_m, Houter_c⟩
        iexists b_m :: bs_tl
        isplitl []
        · ipureintro
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append]
            rw [hbs_len]
          · simp only [List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append]
            rw [lookupBacksITree_eq_some_iff_p] at hlook_tl ⊢
            exact .cons hb_m hlook_tl
        · dsimp only [adaptWrapNestedPanic]
          rw [show fd_sym.nestedInnerRegions.contains r = Bool.false from hnf]
          simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.zip_cons_cons, pairRegionsWithNestedBacks]
          iapply BI.BigSepL.bigSepL_cons.mpr
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitl [Houter_c]; · iexact Houter_c
          · iexact Htl_res
  ihave Hpass2_res := hpass2 (absIds.zip fd_sym.regions) (fun _ h => h) $$ Hpass1_res
  icases Hpass2_res with ⟨%backs, %⟨hbacks_wrap_len, hlook⟩, Hbacks_res⟩
  have hzip_fm : ∀ {α β γ : Type} (xs : List α) (ys : List β) (hxy : xs.length = ys.length) (g : β → List γ),
      ys.flatMap g = (xs.zip ys).flatMap fun p => g p.2 := by
    intro α β γ xs ys hxy g
    induction xs generalizing ys with
    | nil => cases ys with | nil => rfl | cons _ _ => simp at hxy
    | cons x xs ih =>
      cases ys with
      | nil => simp at hxy
      | cons y ys => simp [List.zip_cons_cons, List.flatMap_cons, ih ys (Nat.succ.inj hxy)]
  have hids_eq : (A_sig.map RegionAbs.absId) = (absIds.zip fd_sym.regions).flatMap fun p =>
      if nestedInner.contains p.2 then [(lookupRegionAbsId? (pipeIds.zip nestedInner) p.2).getD 0, p.1]
      else [p.1] := by
    rw [hA_sig_eq]; dsimp only [buildNestedAbsList]
    rw [List.map_flatMap]
    rw [hzip_fm absIds fd.toSymbolicFunDecl.regions hlenAbs]
    change (List.map _ _).flatten = (List.map _ _).flatten
    congr 1; apply List.map_congr_left
    intro ⟨id_m, r⟩ hz
    obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
    have hk_r : k < fd_sym.regions.length := by
      simp only [List.length_zip, hlenAbs, Nat.min_self] at hk; exact hk
    have hk_a : k < absIds.length := by rw [hlenAbs]; exact hk_r
    rw [List.getElem_zip] at hzk
    have hid_eq : (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m := by
      rw [← (Prod.mk.inj hzk).2, lookupRegionAbsId?_zip_getElem_p hlenAbs hnodupReg k hk_a hk_r]
      exact (Prod.mk.inj hzk).1
    by_cases hni : nestedInner.contains r = Bool.true
    · have hni' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.true := hni
      rw [show fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.true from hni']
      simp only [↓reduceIte, List.map_cons, List.map_nil]
      exact congrArg (fun x => [_, x]) hid_eq
    · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      rw [show fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.false from hnf]
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
      exact congrArg (fun x => [x]) hid_eq
  have hlook' : lookupBacksITree ρ₁ (A_sig.map RegionAbs.absId) = some backs := by
    rw [hids_eq]; exact hlook
  have hfa_backs := (lookupBacksITree_eq_some_iff_p).mp hlook'
  have hlen_ids : (A_sig.map RegionAbs.absId).length = fd_sym.regions.length + nestedInner.length := by
    rw [hA_sig_eq, List.length_map]; dsimp only [buildNestedAbsList]
    have hlen_go : ∀ (rs : List RegionVar) (f : RegionVar → List RegionAbs),
        (∀ r, (f r).length = if nestedInner.contains r then 2 else 1) →
        (rs.flatMap f).length = rs.length + (rs.filter fun ρ => nestedInner.contains ρ).length := by
      intro rs f hf
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        rw [List.flatMap_cons, List.length_append, hf r, ih, List.filter_cons, List.length_cons]
        by_cases hni : nestedInner.contains r = Bool.true
        · rw [hni]; simp only [↓reduceIte, List.length_cons]; omega
        · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
          rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rw [hlen_go fd_sym.regions _ (fun r => by
      by_cases hni : nestedInner.contains r = Bool.true
      · have hni' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.true := hni
        rw [show fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.true from hni']
        simp only [↓reduceIte, List.length_cons, List.length_nil]
      · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        rw [show fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.false from hnf]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil])]
    congr 1
    have hf_perm : (fd_sym.regions.filter fun ρ => nestedInner.contains ρ).Perm nestedInner := by
      apply list_nodup_perm_iff_p (hnodupReg.sublist List.filter_sublist) hnd_nest
      intro ρ
      simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]
      exact hsub_nest ρ
    exact hf_perm.length_eq
  have hbacks_len : backs.length = fd_sym.regions.length + nestedInner.length :=
    hfa_backs.length_eq.symm.trans hlen_ids
  have hinTys_eq : fd_sym.nestedBackInDataTysPanicList = ((absIds.zip fd_sym.regions).flatMap fun p =>
      if nestedInner.contains p.2 then [fd_sym.pipeInDataTysPanicAt p.2, fd_sym.mainInDataTysPanicAt p.2]
      else [[]]) := by
    dsimp only [FunDecl.nestedBackInDataTysPanicList]
    rw [hzip_fm absIds fd_sym.regions hlenAbs]
    change (List.map _ _).flatten = (List.map _ _).flatten
    congr 1; apply List.map_congr_left
    intro ⟨_, r⟩ hz
    have hr : r ∈ fd_sym.regions := (List.of_mem_zip hz).2
    have his_eq : isNestedInnerRegion fd_sym.params fd_sym.retTy r = nestedInner.contains r := by
      cases hc : isNestedInnerRegion fd_sym.params fd_sym.retTy r with
      | true => exact (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hr, hc⟩)).symm
      | false =>
        symm
        cases hb_c : nestedInner.contains r with
        | false => rfl
        | true =>
          exfalso
          rw [(List.mem_filter.mp (List.contains_iff_mem.mp hb_c)).2] at hc
          cases hc
    rw [his_eq]
  have hwrap_eq : adaptWrapNestedPanic fd_sym (absIds.zip fd_sym.regions) backs =
      adaptFinalBacksNestedPanic fd_sym Ω₁_p (A_sig.map RegionAbs.absId) backs := by
    have hne_f : fd_sym.nestedInnerRegions.isEmpty = Bool.false :=
      List.isEmpty_eq_false_iff.mpr hne
    dsimp only [adaptFinalBacksNestedPanic]
    rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hid_map := adaptWrapNestedPanic_eq_adaptFinalBacksNestedPanicAux fd_sym Ω₁_p
      (fun r => (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0)
      (absIds.zip fd_sym.regions) backs (fun p hp => (List.of_mem_zip hp).2) hbacks_wrap_len
    rwa [hmap_snd, ← hids_eq] at hid_map
  have hadapt_len : (adaptFinalBacksNestedPanic fd_sym Ω₁_p
      (A_sig.map RegionAbs.absId) backs).length = backs.length := by
    rw [← hwrap_eq]
    exact adaptWrapNestedPanic_length fd_sym (absIds.zip fd_sym.regions) backs hbacks_wrap_len
  have hnorm_eq : normalizeFinalBacksNestedPanic fd_sym
        (adaptFinalBacksNestedPanic fd_sym Ω₁_p (A_sig.map RegionAbs.absId) backs) =
      (((absIds.zip fd_sym.regions).flatMap fun p =>
        if nestedInner.contains p.2 then [fd_sym.pipeInDataTysPanicAt p.2, fd_sym.mainInDataTysPanicAt p.2]
        else [[]]).zip
          (adaptWrapNestedPanic fd_sym (absIds.zip fd_sym.regions) backs)).map
        fun (inTys, b) => normalizeBackIn inTys b := by
    dsimp only [normalizeFinalBacksNestedPanic]
    have hlen_in : fd_sym.nestedBackInDataTysPanicList.length = fd_sym.regions.length + nestedInner.length := by
      rw [hinTys_eq]
      have go : ∀ ps : List (AbsId × RegionVar), (ps.flatMap fun p =>
          if nestedInner.contains p.2 then [fd_sym.pipeInDataTysPanicAt p.2, fd_sym.mainInDataTysPanicAt p.2]
          else [[]]).length =
          ps.length + (ps.filter fun p => nestedInner.contains p.2).length := by
        intro ps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.length_cons]
          by_cases hni : nestedInner.contains p.2 = Bool.true
          · rw [hni]; simp only [↓reduceIte, List.length_cons, List.length_nil]; omega
          · have hnf : nestedInner.contains p.2 = Bool.false := Bool.eq_false_iff.mpr hni
            rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; omega
      rw [go, List.length_zip, hlenAbs, Nat.min_self]
      have hfl_len : ((absIds.zip fd_sym.regions).filter fun p => nestedInner.contains p.2).length =
          (fd_sym.regions.filter fun r => nestedInner.contains r).length := by
        conv => rhs; rw [← hmap_snd, List.filter_map, List.length_map]
        rfl
      rw [hfl_len]
      have hf_perm : (fd_sym.regions.filter fun ρ => nestedInner.contains ρ).Perm nestedInner := by
        apply list_nodup_perm_iff_p (hnodupReg.sublist List.filter_sublist) hnd_nest
        intro ρ; simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]; exact hsub_nest ρ
      rw [hf_perm.length_eq]
    have hlen_eq_b : (adaptFinalBacksNestedPanic fd_sym Ω₁_p
        (A_sig.map RegionAbs.absId) backs).length = fd_sym.nestedBackInDataTysPanicList.length :=
      hadapt_len.trans (hbacks_len.trans hlen_in.symm)
    rw [show (if (adaptFinalBacksNestedPanic fd_sym Ω₁_p
          (A_sig.map RegionAbs.absId) backs).length = fd_sym.nestedBackInDataTysPanicList.length then
        (fd_sym.nestedBackInDataTysPanicList.zip (adaptFinalBacksNestedPanic fd_sym Ω₁_p
          (A_sig.map RegionAbs.absId) backs)).map
          (fun x => normalizeBackIn x.1 x.2)
        else adaptFinalBacksNestedPanic fd_sym Ω₁_p
          (A_sig.map RegionAbs.absId) backs) =
        (fd_sym.nestedBackInDataTysPanicList.zip (adaptFinalBacksNestedPanic fd_sym Ω₁_p
          (A_sig.map RegionAbs.absId) backs)).map
          (fun x => normalizeBackIn x.1 x.2) from by
      rw [hlen_eq_b]; simp only [↓reduceIte], hinTys_eq, hwrap_eq]
  rw [← hflat_eq, ← hA_sig_eq, hni_eq]
  iexists backs
  isplitl []
  · ipureintro
    refine ⟨by rw [hhasMut]; simp only [↓reduceIte]; exact hbacks_len, hlook', hadapt_len⟩
  · rw [hhasMut]; simp only [↓reduceIte]
    have hpair_eq : pairRegionsWithNestedBacks ((absIds.zip fd_sym.regions).map Prod.snd) nestedInner
        (normalizeFinalBacksNestedPanic fd_sym (adaptFinalBacksNestedPanic fd_sym Ω₁_p
          (A_sig.map RegionAbs.absId) backs)) =
        pairRegionsWithNestedBacks fd_sym.regions nestedInner
          (normalizeFinalBacksNestedPanic fd_sym (adaptFinalBacksNestedPanic fd_sym Ω₁_p
            (A_sig.map RegionAbs.absId) backs)) := by
      rw [hmap_snd]
    irevert Hbacks_res
    rw [← hnorm_eq, hpair_eq]
    dsimp only [fd_sym, nestedInner, Ω₁_p, remAbs, resBor, resLoan, outerChildEdge, remAbsShr, outerChildEdgeShr]
    iintro Hbacks_res
    iexact Hbacks_res

theorem finalSymPanic_mkNested_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {CtxInv : NestedResCtx GF → State → Prop}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    (hctx_univ : ∀ ctx Ω, CtxInv ctx Ω → UniversalNestedCtxWF ctx)
    {prog : Prog} {fd : SafeFunDecl} {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hlen_llbcs : fd.toSymbolicFunDecl.params.length = i.arg_llbcs.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      fd.toSymbolicFunDecl.params (i.arg_llbcs.zip i.arg_hvs))
    (hnodupVars : (fd.toSymbolicFunDecl.retVar ::
      (fd.toSymbolicFunDecl.params.map Prod.fst ++ fd.toSymbolicFunDecl.locals.map Prod.fst)).Nodup)
    (hnodupReg : fd.toSymbolicFunDecl.regions.Nodup) (hwf_reg : fd.toSymbolicFunDecl.regionsStaticWF = Bool.true)
    (hws2 : wellShapedNested2Sig fd.toSymbolicFunDecl.regions (fd.toSymbolicFunDecl.params.map Prod.snd)
      fd.toSymbolicFunDecl.retTy = Bool.true) (hout : fd.toSymbolicFunDecl.outlives = [])
    {absIds pipeIds_i : List AbsId} {staticId_i : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj} {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {Ω₀ Ω' Ω₁_p : State}
    (hlenAbs : absIds.length = fd.toSymbolicFunDecl.regions.length)
    (hlenPipe_i : pipeIds_i.length = fd.toSymbolicFunDecl.nestedInnerRegions.length)
    (hA_in : A_in = buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds_i fd.toSymbolicFunDecl.outerRegionsOfInner
      (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => [])
      (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee) ++
      mkStaticOutAbs staticId_i (A_out_params staticRegion).1)
    (hΩ₀ : Ω₀ = fd.toSymbolicFunDecl.initSymState paramVals A_in)
    {pipeIds : List AbsId} {A_ext_pipe : RegionVar → List AbsProj}
    {links : RegionVar → List InternalLink} {A_sig : List RegionAbs}
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hlenPipe : pipeIds.length = fd.toSymbolicFunDecl.nestedInnerRegions.length) (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hpipe₀ : ∀ p ∈ pipeIds.zip fd.toSymbolicFunDecl.nestedInnerRegions,
      ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧ A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
    (hlinksValid : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions, ∀ l ∈ links ρ, (l.dataTy ρ).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      (links ρ).filterMap (InternalLink.dataTy ρ) = fd.toSymbolicFunDecl.remSlotTysPanicFor ρ)
    (hA_sig_eq : A_sig = buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds fd.toSymbolicFunDecl.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      (fun _ => []) (fun _ _ => [])
      (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee))
    (hΩ₁_p : Ω₁_p = fd.toSymbolicFunDecl.finalSymState (.bot fd.toSymbolicFunDecl.retTy) A_sig)
    {k_p : ContITree Eff (FnOutcome Eff)}
    (hsrel : StateRelITree Ω' Ω₁_p
      (finalContNestedPanicITree fd.toSymbolicFunDecl ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p) k_p)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)} {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested fd.toSymbolicFunDecl.params A_ext P_ext paramVals
      A_out_params P_out_params i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs)
    (hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r ((fd.toSymbolicFunDecl.params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2))
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    {ctx : NestedResCtx GF} {ρ' : SemEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hrwf : NestedReorgBaseWF Ω' ρ') (hctx : CtxInv ctx Ω')
    (hlinks_outer_nil : ∀ r, r ∉ fd.toSymbolicFunDecl.nestedInnerRegions → links r = [])
    (houter_subsingleton : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions, (fd.toSymbolicFunDecl.outerRegionsOfInner r).length ≤ 1)
    (hlinks_clean : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions, sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ) :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt γt E (entryBMap fd.toSymbolicFunDecl paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        ctx Ω' ρ' (initExtSymCtx symBs) -∗
      LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (k_p ρ') i.Ψ_itree -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
          (PL.Iris.Expr.val (PL.Iris.RtVal.eff PL.Iris.Effect.panic)))
        st E (funSpecPostNested γt E i) := by
  subst hΩ₁_p
  let fd_sym := fd.toSymbolicFunDecl
  have hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false :=
    FunDecl.regionsStaticWF_not_contains_static hwf_reg
  have hparamShapeAll : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
    regionsStaticWF_params_staticShapeOk_all hwf_reg
  have hretShape : fd_sym.retTy.staticShapeOk = Bool.true :=
    FunDecl.regionsStaticWF_ret_staticShapeOk hwf_reg
  have hnd_nest : fd_sym.nestedInnerRegions.Nodup := hnodupReg.sublist List.filter_sublist
  have hsub_nest : ∀ ρ ∈ fd_sym.nestedInnerRegions, ρ ∈ fd_sym.regions := fun ρ h => (List.mem_filter.mp h).1
  let A_in_main := buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds_i
      fd.toSymbolicFunDecl.outerRegionsOfInner (fun _ => [])
      (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => [])
      (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee)
  have hpipeIds_eq : pipeIds = pipeIds_i :=
    pipeIds_eq_of_hpipe0 hlenAbs hlenPipe_i hlenPipe hnodupReg hnd_nest hsub_nest hnodupAll
      (fun p hp => by
        obtain ⟨A, hAm_full, hAid, hAreg, hAp⟩ := hpipe₀ p hp
        rw [hΩ₀, FunDecl.initSymState_abs, hA_in] at hAm_full
        have hAm : A ∈ A_in_main := by
          rcases List.mem_append.mp hAm_full with h1 | h2
          · exact h1
          · exfalso
            have hsr := (mem_mkStaticOutAbs_absId h2).2.1
            rw [hAreg] at hsr
            exact ne_staticRegion_of_mem_regions hnoStaticReg
              (hsub_nest p.2 (List.of_mem_zip hp).2) (List.singleton_inj.mp hsr)
        dsimp only [A_in_main, buildNestedAbsList] at hAm ⊢
        obtain ⟨ρ, hρ, hAρ⟩ := List.mem_flatMap.mp hAm
        by_cases hc : ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions
        · have hct : fd.toSymbolicFunDecl.nestedInnerRegions.contains ρ = Bool.true :=
            List.contains_iff_mem.mpr hc
          simp only [hct, ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hAρ
          refine ⟨{ A with noPureShr := Bool.false }, List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩, hAid, hAreg, hAp⟩
          rw [hct]; simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false]
          rcases hAρ with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
        · have hcf : fd.toSymbolicFunDecl.nestedInnerRegions.contains ρ = Bool.false :=
            Bool.eq_false_iff.mpr fun hm => hc (List.contains_iff_mem.mp hm)
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hAρ
          refine ⟨{ A with noPureShr := Bool.false }, List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩, hAid, hAreg, hAp⟩
          rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, hAρ])
  subst hpipeIds_eq
  obtain ⟨_, _, hdisj_ap⟩ := List.nodup_append.mp hnodupAll
  have hA_ext_pipe_eq : ∀ r ∈ fd_sym.nestedInnerRegions,
      A_ext_pipe r = (P_ext r ++ P_out_params r).filter AbsProj.isPendingProjLoans := by
    intro r hr_ni
    obtain ⟨k_p, hk_p, hr_kp⟩ := List.getElem_of_mem hr_ni
    have hk_p' : k_p < pipeIds.length := hlenPipe.symm ▸ hk_p
    have hzm_p := List.getElem_mem (l := pipeIds.zip fd_sym.nestedInnerRegions) (n := k_p)
      (by simp [List.length_zip]; omega)
    rw [List.getElem_zip, hr_kp] at hzm_p
    obtain ⟨A_p0, hA_p0_full, hA_p0_id, hA_p0_reg, hA_p0_projs⟩ := hpipe₀ _ hzm_p
    rw [hΩ₀, FunDecl.initSymState_abs, hA_in] at hA_p0_full
    have hA_p0_m : A_p0 ∈ A_in_main := by
      rcases List.mem_append.mp hA_p0_full with h1 | h2
      · exact h1
      · exfalso
        have hsr := (mem_mkStaticOutAbs_absId h2).2.1
        rw [hA_p0_reg] at hsr
        exact ne_staticRegion_of_mem_regions hnoStaticReg (hsub_nest r hr_ni) (List.singleton_inj.mp hsr)
    dsimp only [A_in_main, buildNestedAbsList] at hA_p0_m
    obtain ⟨r', hr', hA_r'⟩ := List.mem_flatMap.mp hA_p0_m
    by_cases hni' : fd_sym.nestedInnerRegions.contains r' = Bool.true
    · have hni'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.true := hni'
      simp only [hni'', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hA_r'
      rcases hA_r' with rfl | rfl
      · have heq_rr' : r' = r := by dsimp only at hA_p0_reg; exact List.singleton_inj.mp hA_p0_reg
        dsimp only at hA_p0_projs
        rw [← hA_p0_projs, heq_rr']
      · exfalso
        obtain ⟨id_m', hid_m', hlm'⟩ := lookupRegionAbsId?_mem_p hlenAbs hnodupReg hr'
        dsimp only at hA_p0_id
        rw [hlm', Option.getD_some] at hA_p0_id
        exact hdisj_ap id_m' hid_m' pipeIds[k_p] (List.getElem_mem hk_p') hA_p0_id
    · have hnf'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
        Bool.eq_false_iff.mpr hni'
      simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hA_r'
      exfalso
      rw [hA_r'] at hA_p0_id
      obtain ⟨id_m', hid_m', hlm'⟩ := lookupRegionAbsId?_mem_p hlenAbs hnodupReg hr'
      dsimp only at hA_p0_id
      rw [hlm', Option.getD_some] at hA_p0_id
      exact hdisj_ap id_m' hid_m' pipeIds[k_p] (List.getElem_mem hk_p') hA_p0_id
  have hmap_ids_eq : ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = A_sig.map RegionAbs.absId := by
    rw [hΩ₀, FunDecl.initSymState_abs, hA_in,
      filter_not_isStatic_append_mkStaticOutAbs _ _ (filter_not_isStatic_buildNestedAbsList hnoStaticReg),
      hA_sig_eq]
    exact buildNestedAbsList_map_absId_eq
  iintro Hframe Hwp_p
  iapply LLBC.Iris.LUpd_lwp
  imod (hstateRel hsub hsrel hrwf hctx) $$ Hframe Hwp_p with
    ⟨%ρ₁, %ctx₁, %⟨hrwf₁, hctx₁⟩, Hframe₁, Hwp₁⟩
  icases (finalSymPanic_env_extract hnodupVars hb.symBs_ext_nodup hrwf₁) $$ Hframe₁ with
    ⟨%L, %S, %S_sym, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %edges,
      %⟨hsym_ctx, hls_pool_nd, hls_pool_cov, _hreq_le, hshr_out_sum_all,
        hL_agree, hS_agree, hedges_wf, hfrac_out_cov, hdag, _hprojs_shr⟩,
      Hpool, Habs⟩
  icases (mkNestedPanic_regions_extract hlen_llbcs htm_args hne hlenAbs hlenPipe hnodupAll
    hlinksValid hlinkTys hA_sig_eq hnodupReg hwf_reg hws2 hb hA_ext_pipe_eq hmut_pl_nodup
    hpmut_ext hpshr_ext hsym_ctx hls_pool_nd hls_pool_cov
    (fun ℓ q hq => (hshr_out_sum_all ℓ q hq).2.2) hL_agree hS_agree hedges_wf hfrac_out_cov hdag
    hlinks_outer_nil houter_subsingleton hlinks_clean) $$ [Habs Hpool] with
    ⟨%backs, %⟨hlen_b, hlook_b, hlen_adapt⟩, Hconcs⟩
  · isplitl [Habs]; · iexact Habs
    · iexact Hpool
  iapply LLBC.Iris.LUpd_intro
  iapply LLBC.Iris.lwp_callWrap_panic
  iintro !>
  have hhasMut : fd_sym.hasNonStaticMutSignature = Bool.true :=
    hasNonStaticMutSignature_true_of_nestedInner_ne_nil fd_sym hne hparamShapeAll hretShape
  have hlook_b_orig : lookupBacksITree ρ₁ ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = some backs := by
    rwa [hmap_ids_eq]
  have hwp_eq := wpWithFail_finalContNestedPanicITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
    E i.Φ_fail fd.toSymbolicFunDecl ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId)
    (fd.toSymbolicFunDecl.finalSymState (.bot fd.toSymbolicFunDecl.retTy) A_sig) ρ₁
    (backs := backs) (by rw [hhasMut]; exact hlook_b_orig) i.Ψ_itree
  irevert Hwp₁
  dsimp only [LeanDev.ITree.Iris.wpMWithFail]
  rw [hwp_eq]
  iintro HΨ
  unfold funSpecPostNested; dsimp only []; rw [hi_fd]
  have hni_eq : nestedInnerRegionsOf fd.toSymbolicFunDecl.regions
      (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy =
      fd.toSymbolicFunDecl.nestedInnerRegions :=
    nestedInnerRegionsOf_eq _ _ _
  have hne_empty : (nestedInnerRegionsOf fd.toSymbolicFunDecl.regions
      (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy).isEmpty = Bool.false := by
    rw [hni_eq]; exact List.isEmpty_eq_false_iff.mpr hne
  have hisN2 : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.true :=
    isStage1bNested2Sig_of_ws2_outlives_empty _ hne_empty hws2 hout
  have hflat_f : fd.toSymbolicFunDecl.isStage1aFlatSig = Bool.false :=
    FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hisN2
  rw [hflat_f, hisN2]; simp only [Bool.false_eq_true, ↓reduceIte]
  let backs_adapt := adaptFinalBacksNestedPanic fd_sym
    (fd.toSymbolicFunDecl.finalSymState (.bot fd.toSymbolicFunDecl.retTy) A_sig)
    ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) backs
  have hbacks_adapt_eq : backs_adapt =
      adaptFinalBacksNestedPanic fd_sym
        (fd.toSymbolicFunDecl.finalSymState (.bot fd.toSymbolicFunDecl.retTy) A_sig)
        (A_sig.map RegionAbs.absId) backs := by
    dsimp only [backs_adapt]; rw [hmap_ids_eq]
  have hnorm_len : (normalizeFinalBacksNestedPanic fd_sym backs_adapt).length = backs.length := by
    dsimp only [normalizeFinalBacksNestedPanic]
    split
    next h =>
      rw [List.length_map, List.length_zip, ← h, Nat.min_self]
      rw [hbacks_adapt_eq]; exact hlen_adapt
    next => rw [hbacks_adapt_eq]; exact hlen_adapt
  let resBor' : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
    match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
    | some m => ctx₁.resBor m.ℓ_ext v shr
    | none => iprop(emp)
  let resLoan' : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun _ _ _ _ => iprop(emp)
  iexists (normalizeFinalBacksNestedPanic fd_sym backs_adapt), resBor', resLoan', _, _, _, _
  isplitl []
  · ipureintro
    refine ⟨?_, fun _ _ _ _ _ => .rfl, ?_, fun _ _ _ _ => by iintro _; isplitl [] <;> (ipureintro; trivial)⟩
    · rw [hnorm_len, hlen_b]
    · intro ℓ v shr
      dsimp only [resBor']
      cases (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ) with
      | none => iintro _; isplitl [] <;> (ipureintro; trivial)
      | some m => exact (hctx_univ ctx₁ _ hctx₁).hresBor_dup m.ℓ_ext v shr
  isplitl [HΨ]
  · rw [hhasMut]; simp only [↓reduceIte]; iexact HΨ
  · irevert Hconcs
    dsimp only [fd_sym, pipeInterpP, mainInterpP, outerInterpP]
    rw [show fd.toSymbolicFunDecl.hasNonStaticMutSignature = Bool.true from hhasMut, ← hbacks_adapt_eq]
    simp only [↓reduceIte]
    iintro Hconcs
    iexact Hconcs

end Stage1bPanicExit

end LeanDev.LLBCSharp.IrisWP
