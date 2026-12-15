import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedGuards

/-!
# Stage 1b Nested-Return Outer-Region Companion (`FnSoundNestedRetOuter`)

Companion module to `FnSoundNestedTop` proving `outer_entry_to_ConcreteAbsInterpOuterNestedG_ret`,
which generalizes `outer_entry_to_ConcreteAbsInterpOuterNestedG` to arbitrary `childOf` projections
and non-zero `childTysLen` for outer (non-inner) regions when `fd.retTy` bears mutable borrows.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section Stage1bNestedRetOuter

/-- Lift `ConcreteAbsInterpOuterNestedG` from `childTysLen = 0` (`waitingInners := [r]`, packing
    `remOuterP`) to arbitrary `childTysLen` and `childOf` by appending `childOf ins` to `v_back ins`. -/
private theorem concreteAbsInterpOuterNestedG_append_childOf
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {remOuterP remOuterShrP : IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {childTysLen : Nat} {childOf : List DataVal → List DataVal}
    {v_back : BackClosure Eff} {pureShr : Bool}
    (hchild_len : ∀ ins, ins.length = loansIn.length + projMutIn.length →
      (childOf ins).length = childTysLen)
    (hchild_pack : ∀ cvs : List DataVal, cvs.length = childTysLen →
      remOuterP ⊢ [∗list] ρ_in ∈ waitingInners, outerChildEdge r ρ_in cvs)
    (hchild_shr_pack : remOuterShrP ⊢ [∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in) :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor resLoan
        (fun _ _ _ => remOuterP) (fun _ _ => remOuterShrP) r [r]
        loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut
        shrIn shrOut 0 v_back pureShr ⊢
      ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor resLoan
        outerChildEdge outerChildEdgeShr r waitingInners
        loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut
        shrIn shrOut childTysLen
        (fun ins => LeanDev.ITree.ITree.bind (v_back ins) fun outs => .ret (outs ++ childOf ins))
        pureShr := by
  iintro H
  dsimp only [ConcreteAbsInterpOuterNestedG] at *
  isplit
  · iintro %hpure Hraw_in Hpshr_in
    ihave H1 := BI.and_elim_l $$ H
    imod H1 $$ %hpure Hraw_in Hpshr_in with ⟨Hraw_out, Hpshr_out, Hdummy_shr⟩
    icases Hdummy_shr with ⟨Hrem_shr, _⟩
    imodintro
    iframe Hraw_out Hpshr_out
    iapply hchild_shr_pack
    iexact Hrem_shr
  · iintro %loanHVs %nestedIns %Φ_fail %Ψ %hlen_in Hwp_bind Hloans_in Hpmut_in Hraw_in Hpshr_in
    irevert Hwp_bind
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iintro Hwp
    ihave H2 := BI.and_elim_r $$ H
    imod H2 $$ %loanHVs %nestedIns %Φ_fail
      %(fun outs => LeanDev.ITree.Iris.wpMWithFail E Φ_fail (.ret (outs ++ childOf loanHVs)) Ψ)
      %hlen_in Hwp Hloans_in Hpmut_in Hraw_in Hpshr_in with
      ⟨%outs, %hlen_outs, Hwp_ret, Hbm, Hpout, Hres_c, Hdummy, Hdummy_shr, Hraw_out, Hpshr_out⟩
    have houts_eq : outs.length = borrowsOut.length + projMutOut.length := by omega
    have htake0 : outs.take (borrowsOut.length + projMutOut.length) = outs :=
      List.take_of_length_le (Nat.le_of_eq houts_eq)
    have htake : (outs ++ childOf loanHVs).take (borrowsOut.length + projMutOut.length) = outs := by
      rw [List.take_append_of_le_length (Nat.le_of_eq houts_eq.symm), htake0]
    have hdrop : (outs ++ childOf loanHVs).drop (borrowsOut.length + projMutOut.length) = childOf loanHVs := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq houts_eq.symm),
        List.drop_of_length_le (Nat.le_of_eq houts_eq), List.nil_append]
    have hc_len : (childOf loanHVs).length = childTysLen := hchild_len loanHVs hlen_in
    irevert Hwp_ret
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_ret]
    iintro HΨ_fupd
    imod HΨ_fupd with HΨ
    icases Hdummy with ⟨Hrem, _⟩
    icases Hdummy_shr with ⟨Hrem_shr, _⟩
    ihave Hedges : ([∗list] ρ_in ∈ waitingInners, outerChildEdge r ρ_in (childOf loanHVs)) $$ [Hrem]
    · iapply (hchild_pack (childOf loanHVs) hc_len)
      iexact Hrem
    ihave Hedges_shr : ([∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in) $$ [Hrem_shr]
    · iapply hchild_shr_pack
      iexact Hrem_shr
    irevert Hbm Hpout
    rw [htake0]
    iintro Hbm Hpout
    imodintro
    iexists (outs ++ childOf loanHVs)
    isplitl []
    · ipureintro; rw [List.length_append, houts_eq, hc_len]
    rw [htake, hdrop]
    iframe HΨ Hbm Hpout Hres_c Hedges Hedges_shr Hraw_out Hpshr_out

/-- Generalized `outer_entry_to_ConcreteAbsInterpOuterNestedG` producing backward closure
    `fun ins => ITree.bind (v_back ins) fun outs => .ret (outs ++ childOf ins)` and
    packing `outerChildEdge r ρ_in (childOf ins)` for `waitingInners` at arbitrary `childTysLen`. -/
theorem outer_entry_to_ConcreteAbsInterpOuterNestedG_ret {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {id_m : AbsId} {waitingInners : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {outerEdgeOutTys : List (AbsId × List DataTy)}
    {edges : List (HandoffEdge GF)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {muts : List InitMutLeaf} {paramShrs_flat : List InitShrLeaf} {symBs : List InitSymBLeaf}
    {shrRets shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} {fracsAbsReq : AbsId → FracMap}
    {q_req f_out f_pool : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {childTysLen : Nat} {childOf : List DataVal → List DataVal}
    (hne_r : r ≠ staticRegion)
    (hchild_len : ∀ ins, ins.length = loansIn.length + projMutIn.length →
      (childOf ins).length = childTysLen)
    (houter_child_nil : ctx₁.childTys id_m = [])
    (hex_in_outer : edgesExtraIns edges id_m = [])
    (hchild_pack : ∀ cvs : List DataVal, cvs.length = childTysLen →
      absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
        extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
        [∗list] ρ_in ∈ waitingInners, outerChildEdge r ρ_in cvs)
    (hchild_shr_pack :
      absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
        extraShrEval (edgesExtraShrOuts edges id_m) ⊢
        [∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in)
    (hresBor_out : ∀ m ∈ muts, m.ρ = r → isNestedMutSlot m.τ = Bool.true →
      ∀ v shr, ctx₁.resBor m.ℓ_ext v shr ⊢ resBor m.ℓ_pl v shr)
    (hresLoan_out : ∀ m ∈ muts_ret, m.ρ = r → isNestedMutSlot m.τ = Bool.true →
      ∀ v shr hv, ctx₁.resLoan m.ℓ_ret v shr hv ⊢ resLoan (L m.ℓ_ret) v shr hv)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_ext = m.ℓ_pl)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hpmut_in : ∀ hvs : List DataVal, hvs.length = projMutIn.length →
      concreteProjMut (GF := GF) γt r projMutIn hvs ⊢ absProjMutInputs γt S_sym A_out_ret_projs hvs)
    (hpshr_in : rawShrTokBag (GF := GF) γt (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r projShrIn ⊢ absProjShrInputs γt S_sym A_out_ret_projs)
    (hpmut_out : ∀ hvs : List DataVal, hvs.length = projMutOut.length →
      absProjMutOutputs (GF := GF) γt S_sym A_ext_projs hvs ⊢ concreteProjMut γt r projMutOut hvs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗ concreteProjShr γt r projShrOut)
    (hshr_perm_in : (shrTokAt r shrRets).Perm
      ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)))
    (hshr_perm_out : (shrTokAt r shrArgs).Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
        shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)))
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r))) ℓ))
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hLS_ext : ∀ e ∈ paramShrs_flat, e.ρ ≠ staticRegion → L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hdisj_A_shr : ∀ w ∈ A_out_ret_vals ++ A_ext_vals,
      ∀ e ∈ paramShrs_flat, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false)
    (hcls_cov : ∀ w ∈ A_out_ret_vals ++ A_ext_vals,
      ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r)
    (noPureShr : Bool := Bool.false) :
    let outer_r : RegionAbs :=
      { absId := id_m, regions := [r],
        vals := A_out_ret_vals ++ A_ext_vals,
        projs := A_out_ret_projs ++ A_ext_projs,
        waitsOn := [], edgeOutTys := outerEdgeOutTys, noPureShr := noPureShr }
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out outer_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
          loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut
          (shrTokAt r shrRets) (shrTokAt r shrArgs) childTysLen
          (fun ins => LeanDev.ITree.ITree.bind (v_back ins) fun outs => .ret (outs ++ childOf ins))
          (!noPureShr && LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro outer_r
  iintro H
  ihave Hbase := (outer_entry_to_ConcreteAbsInterpOuterNestedG
    (γt := γt) (E := E) (L := L) (S := S) (S_sym := S_sym) (ρ₁ := ρ₁) (ctx₁ := ctx₁)
    (resBor := resBor) (resLoan := resLoan)
    (outerChildEdge := fun _ _ _ => iprop(absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
      extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) []))
    (outerChildEdgeShr := fun _ _ => iprop(absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
      extraShrEval (edgesExtraShrOuts edges id_m)))
    (r := r) (id_m := id_m) (waitingInners := [r]) (outerEdgeOutTys := outerEdgeOutTys)
    hne_r houter_child_nil hex_in_outer
    (by
      iintro Hrem
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hrem]
      · iexact Hrem
      · iapply BI.BigSepL.bigSepL_nil.mpr
        ipureintro; trivial)
    (by
      iintro Hrem
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hrem]
      · iexact Hrem
      · iapply BI.BigSepL.bigSepL_nil.mpr
        ipureintro; trivial)
    hresBor_out hresLoan_out hA_out_noBor hA_ext_noLoan
    hloans_mut hA_mut_out hbor_mut hA_mut_ext hL_mut
    hprojs_ret_only hprojs_ext_only hpmut_in hpshr_in hpmut_out hpshr_out
    hshr_perm_in hshr_perm_out hreq_le hout_sum
    hLS_ret hnd_ret hLS_ext hnd_ext hdisj_ri
    hret_proj_len hext_proj_len hdisj_A_shr hcls_cov noPureShr) $$ H
  icases Hbase with ⟨%v_back, %hv_back, Hconc⟩
  iexists v_back
  isplitl []
  · ipureintro; exact hv_back
  iapply (concreteAbsInterpOuterNestedG_append_childOf hchild_len hchild_pack hchild_shr_pack)
  iexact Hconc

end Stage1bNestedRetOuter

end LeanDev.LLBCSharp.IrisWP
