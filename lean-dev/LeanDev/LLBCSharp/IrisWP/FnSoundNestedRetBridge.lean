import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetOuter
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetMain

/-!
# Stage 1b Nested-Return Bridge (`FnSoundNestedRetBridge`)

Wave 3A R4 bridge definitions and lemmas connecting `FnSoundNestedRetOuter`,
`FnSoundNestedRetPipe`, and `FnSoundNestedRetMain`:
1. `permMainNestedIn_eq_permMainIns`: aligns `SemanticsITree.permMainNestedIn` with
   `FnSoundNestedRetMain.permMainIns` when `nDirect = loansIn.length`,
   `nProjMut + nNestedMut = projMutIn.length`, and `nLinksMut = ls_mut.length`.
2. `outerChildValsFor_length`: shows `(outerChildValsFor fd r ins).length = (fd.outerChildDataTysAt r).length`
   under `wellShapedNested2Sig` and `(fd.retTy.directMutDataTysAt r).length ≤ ins.length`.
3. `retResLoanPullback` with `retResLoanPullback_out`, `retResLoanPullback_in`, and
   `retResLoanPullback_indep`.
4. `retOuterChildEdge` ignoring `_cvs`, discharging both `hchild_pack` (for `FnSoundNestedRetOuter`,
   compatible with multi-waiter duplication) and `hchild_extract` (for `FnSoundNestedRetPipe`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `permMainNestedIn` vs `permMainIns` -/

section PermMainBridge

private theorem list_take_add_br {α : Type _} :
    ∀ (m n : Nat) (l : List α), l.take (m + n) = l.take m ++ (l.drop m).take n
  | 0, _, l => by simp
  | m + 1, n, [] => by simp
  | m + 1, n, x :: xs => by
    simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_take_add_br m n xs)

theorem permMainNestedIn_eq_permMainIns_of_lens
    (fd : FunDecl) (Ω₁ : State) (id_main : AbsId) (r : RegionVar)
    {nL nP nLM : Nat}
    (hnDirect : (fd.retTy.directMutDataTysAt r).length = nL)
    (hnProj : (fd.retTy.projMutDataTysAt r).length +
        (fd.retTy.nestedMutInnerDataTysAt r).length = nP)
    (hnLinks : ((Ω₁.findAbs? id_main).map (fun A => A.loansMutData.length)).getD
        (fd.retTy.directMutDataTysAt r).length - (fd.retTy.directMutDataTysAt r).length = nLM) :
    permMainNestedIn fd Ω₁ id_main r = permMainIns nL nP nLM := by
  funext ins
  dsimp only [permMainNestedIn, permMainIns]
  rw [hnLinks, hnDirect]
  have hproj_take :
      (ins.drop nL).take (fd.retTy.projMutDataTysAt r).length ++
        ((ins.drop nL).drop (fd.retTy.projMutDataTysAt r).length).take
          (fd.retTy.nestedMutInnerDataTysAt r).length =
        (ins.drop nL).take nP := by
    rw [← hnProj, list_take_add_br]
  have hdrop_eq :
      ((ins.drop nL).drop (fd.retTy.projMutDataTysAt r).length).drop
          (fd.retTy.nestedMutInnerDataTysAt r).length =
        ins.drop (nL + nP) := by
    rw [List.drop_drop, List.drop_drop]
    congr 1
    omega
  rw [hdrop_eq]
  simp only [List.append_assoc]
  congr 1
  congr 1
  have happ := congrArg (· ++ (ins.drop (nL + nP)).drop nLM) hproj_take
  simpa [List.append_assoc] using happ

theorem llbcNestedRetMutProjSlotsAt_length {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      TyMatchesLLBC τ v hv →
      (llbcNestedRetMutProjSlotsAt r τ v).length = (τ.nestedMutInnerDataTysAt r).length
  | _, _, _, .plain hnb _ => by
    have h1 : ∀ {τ₀ : Ty} {v₀ : LLBC.Val}, τ₀.hasBorrows = Bool.false →
        llbcNestedRetMutProjSlotsAt r τ₀ v₀ = [] := by
      intro τ₀ v₀ ht
      induction τ₀ generalizing v₀ with
      | pair τa τb iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        cases v₀ with
        | pair va vb =>
          simp [llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt, iha ht.1, ihb ht.2]
        | _ => rfl
      | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => cases v₀ <;> rfl
    have h2 : ∀ {τ₀ : Ty}, τ₀.hasBorrows = Bool.false → τ₀.nestedMutInnerDataTysAt r = [] := by
      intro τ₀ ht
      induction τ₀ with
      | pair τa τb iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.nestedMutInnerDataTysAt, iha ht.1, ihb ht.2]
      | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => rfl
    rw [h1 hnb, h2 hnb]
    rfl
  | _, _, _, .pair h₀ h₁ => by
    simp [llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt, Ty.nestedMutInnerDataTysAt,
      llbcNestedRetMutProjSlotsAt_length h₀, llbcNestedRetMutProjSlotsAt_length h₁]
  | .refMut ρ' τ_in, .borrowMut _ _, _, .mut _ _
  | .refMut ρ' τ_in, .borrowMut _ _, _, .mutProj _ _ _ => by
    dsimp only [llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt, Ty.nestedMutInnerDataTysAt]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte]
      cases giveBackDataTy? [r] τ_in <;> rfl
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rfl
  | _, _, _, .shr _ | _, _, _, .shrProj _ _ _ | _, _, _, .left _ _
  | _, _, _, .right _ _ | _, _, _, .adt _ _ _ _ => rfl

theorem projMutIn_length_of_tyMatchesLLBC {r : RegionVar} {τ : Ty} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC τ v hv) :
    (llbcMutProjSlotsAt r τ v ++ llbcNestedRetMutProjSlotsAt r τ v).length =
      (τ.projMutDataTysAt r).length + (τ.nestedMutInnerDataTysAt r).length := by
  have hmut : (llbcMutProjSlotsAt r τ v).length = (τ.projMutDataTysAt r).length := by
    have hlen := congrArg List.length (llbcMutProjSlotsAt_map_giveBackDataTy (r := r) htm)
    simpa [List.length_map] using hlen
  rw [List.length_append, hmut, llbcNestedRetMutProjSlotsAt_length htm]

private theorem activeLoanMutTys_length_eq : ∀ (w : Val),
    (activeLoanMutTys w).length = (Val.activeLoansMutI w).length
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ | .loanMut _ _ => rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => activeLoanMutTys_length_eq v
  | .pair v₀ v₁ => by
    simp [activeLoanMutTys, Val.activeLoansMutI, activeLoanMutTys_length_eq v₀,
      activeLoanMutTys_length_eq v₁]

private theorem flatMap_activeLoansMutData_length_eq_activeLoanMutTys (vs : List Val) :
    (vs.flatMap Val.activeLoansMutData).length = (vs.flatMap activeLoanMutTys).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [List.flatMap_cons, Val.activeLoansMutData_length, activeLoanMutTys_length_eq, ih]

theorem mainRegAbs_loansMutData_length
    {A_main : RegionAbs} {A_out_ret_vals A_ext_vals : List Val}
    {links_r ls_mut ls_sym : List InternalLink} {nL : Nat}
    (hvals : A_main.vals = A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals)
    (hA_mut_len : (A_out_ret_vals.flatMap activeLoanMutTys).length = nL)
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hlinks_eq : links_r = ls_mut ++ ls_sym)
    (hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false)
    (hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) :
    A_main.loansMutData.length = nL + ls_mut.length := by
  dsimp only [RegionAbs.loansMutData]
  rw [hvals, List.flatMap_append, List.flatMap_append,
    List.length_append, List.length_append]
  have h1 : (A_out_ret_vals.flatMap Val.activeLoansMutData).length = nL := by
    rw [flatMap_activeLoansMutData_length_eq_activeLoanMutTys, hA_mut_len]
  have h2 : (A_ext_vals.flatMap Val.activeLoansMutData).length = 0 := by
    rw [flatMap_activeLoansMutData_length_eq_activeLoanMutTys,
      List.flatMap_eq_nil_iff.mpr hA_ext_noLoan, List.length_nil]
  have h3 : ((links_r.flatMap InternalLink.mainVals).flatMap Val.activeLoansMutData).length =
      ls_mut.length := by
    rw [hlinks_eq, List.flatMap_append]
    have hsym_nil : ls_sym.flatMap InternalLink.mainVals = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; rfl
    rw [hsym_nil, List.append_nil]
    clear h1 h2 hvals hA_mut_len hA_ext_noLoan hlinks_eq hsym_nil hsym_l
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [InternalLink.mainVals, Val.activeLoansMutData,
        ih (fun q hq => hmut_l q (.tail _ hq))]
  omega

theorem permMainNestedIn_eq_permMainIns
    (fd : FunDecl) (Ω₁ : State) (id_main : AbsId) (r : RegionVar)
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {main_r : RegionAbs} {A_out_ret_vals A_ext_vals : List Val}
    {links_r ls_mut ls_sym : List InternalLink}
    (htm : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hloans_len : loansIn.length = (llbcLoansAt r fd.retTy v_ret_llbc).length)
    (hproj_len : projMutIn.length =
      (llbcMutProjSlotsAt r fd.retTy v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r fd.retTy v_ret_llbc).length)
    (hfind : Ω₁.findAbs? id_main = some main_r)
    (hmain_vals : main_r.vals = A_out_ret_vals ++ A_ext_vals ++ links_r.flatMap InternalLink.mainVals)
    (hA_mut_len : (A_out_ret_vals.flatMap activeLoanMutTys).length = loansIn.length)
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hlinks_eq : links_r = ls_mut ++ ls_sym)
    (hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false)
    (hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) :
    permMainNestedIn fd Ω₁ id_main r =
      permMainIns loansIn.length projMutIn.length ls_mut.length := by
  have hnDirect : (fd.retTy.directMutDataTysAt r).length = loansIn.length := by
    have hlen := congrArg List.length (llbcLoansAt_map_eraseTyData (r := r) htm)
    simp only [List.length_map] at hlen
    exact hlen.symm.trans hloans_len.symm
  have hnProj : (fd.retTy.projMutDataTysAt r).length +
      (fd.retTy.nestedMutInnerDataTysAt r).length = projMutIn.length := by
    rw [hproj_len, projMutIn_length_of_tyMatchesLLBC htm]
  have hmain_loans := mainRegAbs_loansMutData_length hmain_vals hA_mut_len hA_ext_noLoan
    hlinks_eq hmut_l hsym_l
  have hnLinks : ((Ω₁.findAbs? id_main).map (fun A => A.loansMutData.length)).getD
      (fd.retTy.directMutDataTysAt r).length - (fd.retTy.directMutDataTysAt r).length =
      ls_mut.length := by
    rw [hfind, Option.map_some, Option.getD_some, hmain_loans, hnDirect]
    omega
  exact permMainNestedIn_eq_permMainIns_of_lens fd Ω₁ id_main r hnDirect hnProj hnLinks

end PermMainBridge

/-! ## Section 2: `outerChildValsFor_length` -/

section OuterChildLen

private theorem extractOuterChildFromDirectVals_length {ρ_out ρ_in : RegionVar} :
    ∀ (τ : Ty) (dvs : List DataVal),
      τ.nestedChildEraseOk ρ_in = Bool.true →
      (τ.directMutDataTysAt ρ_out).length ≤ dvs.length →
      (extractOuterChildFromDirectVals ρ_out ρ_in τ dvs).1.length =
        (Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in τ).length ∧
      (extractOuterChildFromDirectVals ρ_out ρ_in τ dvs).2.length =
        dvs.length - (τ.directMutDataTysAt ρ_out).length
  | .pair τ₀ τ₁, dvs, hce, hle => by
    simp only [Ty.nestedChildEraseOk, Bool.and_eq_true] at hce
    simp only [Ty.directMutDataTysAt, List.length_append] at hle ⊢
    have hle₀ : (τ₀.directMutDataTysAt ρ_out).length ≤ dvs.length := by omega
    have ih₀ := extractOuterChildFromDirectVals_length τ₀ dvs hce.1 hle₀
    have hle₁ : (τ₁.directMutDataTysAt ρ_out).length ≤
        (extractOuterChildFromDirectVals ρ_out ρ_in τ₀ dvs).2.length := by
      rw [ih₀.2]; omega
    have ih₁ := extractOuterChildFromDirectVals_length τ₁
      (extractOuterChildFromDirectVals ρ_out ρ_in τ₀ dvs).2 hce.2 hle₁
    dsimp only [extractOuterChildFromDirectVals, Ty.nestedMutInnerDataTysForOuter]
    rw [List.length_append, List.length_append, ih₀.1, ih₁.1, ih₁.2, ih₀.2]
    refine ⟨rfl, ?_⟩
    omega
  | .refMut ρ' τ_in, dvs, hce, hle => by
    dsimp only [Ty.directMutDataTysAt] at hle ⊢
    dsimp only [extractOuterChildFromDirectVals, Ty.nestedMutInnerDataTysForOuter,
      Ty.nestedChildEraseOk] at hce ⊢
    by_cases hρ : (ρ' == ρ_out) = Bool.true
    · simp only [hρ, ↓reduceIte, List.length_singleton] at hle ⊢
      cases dvs with
      | nil => simp only [List.length_nil] at hle; omega
      | cons dv rest =>
        simp only [List.length_cons]
        by_cases hc : (ρ' != ρ_in && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ_in) = Bool.true
        · have hc' : ((τ_in.hasBorrows && τ_in.flatMut) && τ_in.containsRegion ρ_in) = Bool.true := by
            simp only [Bool.and_eq_true] at hc ⊢
            exact ⟨⟨hc.1.1.2, hc.1.2⟩, hc.2⟩
          simp only [hc', ↓reduceIte, beq_iff_eq] at hce
          simp only [Bool.and_eq_true] at hc
          simp only [hc, hce, Option.toList_some, Nat.add_sub_cancel]
          exact ⟨rfl, rfl⟩
        · have hcf : (ρ' != ρ_in && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ_in) = Bool.false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_nil,
            Nat.add_sub_cancel, _root_.and_self]
    · have hρf : (ρ' == ρ_out) = Bool.false := Bool.eq_false_iff.mpr hρ
      simp [hρf]
  | .bool, dvs, _, _ | .int, dvs, _, _ | .unit, dvs, _, _ | .rawPtr _, dvs, _, _
  | .ref _ _, dvs, _, _ | .sum _ _, dvs, _, _ | .adt _, dvs, _, _
  | .unsafeCell _, dvs, _, _ => by
    simp [extractOuterChildFromDirectVals, Ty.nestedMutInnerDataTysForOuter, Ty.directMutDataTysAt]

theorem outerChildValsFor_length_of_nestedChildEraseOk (fd : FunDecl) (r : RegionVar)
    (ins : List DataVal)
    (hce : ∀ ρ_in ∈ fd.nestedInnerRegions, fd.retTy.nestedChildEraseOk ρ_in = Bool.true)
    (hlen : (fd.retTy.directMutDataTysAt r).length ≤ ins.length) :
    (outerChildValsFor fd r ins).length = (fd.outerChildDataTysAt r).length := by
  dsimp only [outerChildValsFor, FunDecl.outerChildDataTysAt]
  have go : ∀ xs : List RegionVar, (∀ ρ_in ∈ xs, ρ_in ∈ fd.nestedInnerRegions) →
      (xs.flatMap (fun ρ_in => (extractOuterChildFromDirectVals r ρ_in fd.retTy ins).1)).length =
        (xs.flatMap (fun ρ_in => Ty.nestedMutInnerDataTysForOuter r ρ_in fd.retTy)).length := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons ρ_in rest ih =>
      intro hmem
      simp only [List.flatMap_cons, List.length_append]
      rw [(extractOuterChildFromDirectVals_length fd.retTy ins
          (hce ρ_in (hmem ρ_in (.head _))) hlen).1,
        ih (fun q hq => hmem q (.tail _ hq))]
  refine go _ fun ρ_in hρ => ?_
  dsimp only [FunDecl.nestedInnerRegions]
  have hm := (List.mem_filter.mp hρ).1
  rwa [nestedInnerRegionsOf_eq] at hm

theorem outerChildValsFor_length (fd : FunDecl) (r : RegionVar) (ins : List DataVal)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hlen : (fd.retTy.directMutDataTysAt r).length ≤ ins.length) :
    (outerChildValsFor fd r ins).length = (fd.outerChildDataTysAt r).length := by
  by_cases hne : fd.nestedInnerRegions = []
  · have hni_empty : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy) = [] := by
      simpa [FunDecl.nestedInnerRegions, nestedInnerRegionsOf_eq] using hne
    simp [outerChildValsFor, FunDecl.outerChildDataTysAt, hni_empty]
  · have hce : ∀ ρ_in ∈ fd.nestedInnerRegions, fd.retTy.nestedChildEraseOk ρ_in = Bool.true := by
      have hne' : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] := by
        simpa [FunDecl.nestedInnerRegions, nestedInnerRegionsOf_eq] using hne
      have hnc : retNestedChildMatchesErase fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true :=
        wellShapedNested2Sig_retNestedChildMatchesErase hne' hws2
      dsimp only [retNestedChildMatchesErase] at hnc
      rw [List.all_eq_true] at hnc
      intro ρ_in hρ_in
      have hρ_in' : ρ_in ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
        simpa [FunDecl.nestedInnerRegions, nestedInnerRegionsOf_eq] using hρ_in
      have h1 := hnc ρ_in hρ_in'
      simp only [Bool.and_eq_true] at h1
      exact h1.1.1.2
    exact outerChildValsFor_length_of_nestedChildEraseOk fd r ins hce hlen

theorem outerChildValsFor_length_of_ins (fd : FunDecl) (r : RegionVar)
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {ins : List DataVal}
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (htm : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hloans_len : loansIn.length = (llbcLoansAt r fd.retTy v_ret_llbc).length)
    (hins : ins.length = loansIn.length + projMutIn.length) :
    (outerChildValsFor fd r ins).length = (fd.outerChildDataTysAt r).length := by
  have hle : (fd.retTy.directMutDataTysAt r).length ≤ ins.length := by
    have hlen := congrArg List.length (llbcLoansAt_map_eraseTyData (r := r) htm)
    simp only [List.length_map] at hlen
    rw [← hlen, ← hloans_len, hins]
    exact Nat.le_add_right _ _
  exact outerChildValsFor_length fd r ins hws2 hle

end OuterChildLen

/-! ## Section 3: `retResLoanPullback` and Bridges -/

section ResLoanPullback

def retResLoanPullback {GF : BundledGFunctors}
    (ctx₁ : NestedResCtx GF) (L : Loan → LLBC.Loan) (muts_ret : List RetMutLeaf)
    (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) (hv : DataVal) : IProp GF :=
  iprop(∃ m : RetMutLeaf, ⌜m ∈ muts_ret ∧ L m.ℓ_ret = ℓ_pl⌝ ∗ ctx₁.resLoan m.ℓ_ret v shr hv)

theorem retResLoanPullback_out {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    {m : RetMutLeaf} (hm : m ∈ muts_ret)
    (v : LLBC.Val) (shr : ShrList) (hv : DataVal) :
    ctx₁.resLoan m.ℓ_ret v shr hv ⊢
      retResLoanPullback ctx₁ L muts_ret (L m.ℓ_ret) v shr hv := by
  dsimp only [retResLoanPullback]
  iintro H
  iexists m
  isplitl []
  · ipureintro; exact ⟨hm, rfl⟩
  · iexact H

theorem retResLoanPullback_in_of_inj {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    {m : RetMutLeaf} (hm : m ∈ muts_ret)
    (hinj : ∀ m₁ ∈ muts_ret, ∀ m₂ ∈ muts_ret, L m₁.ℓ_ret = L m₂.ℓ_ret → m₁.ℓ_ret = m₂.ℓ_ret)
    (v : LLBC.Val) (shr : ShrList) (hv : DataVal) :
    retResLoanPullback ctx₁ L muts_ret (L m.ℓ_ret) v shr hv ⊢
      ctx₁.resLoan m.ℓ_ret v shr hv := by
  dsimp only [retResLoanPullback]
  iintro ⟨%m', %⟨hm', hL_eq⟩, Hres⟩
  have hℓ : m'.ℓ_ret = m.ℓ_ret := hinj m' hm' m hm hL_eq
  rw [hℓ]
  iexact Hres

private theorem nodup_map_inj_eq {α β : Type _} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b : α}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, hfab => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnot (hfab ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnot (hfab.symm ▸ List.mem_map_of_mem ha'))
    · exact nodup_map_inj_eq hnd' ha' hb' hfab

theorem retResLoanPullback_in {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    {m : RetMutLeaf} (hm : m ∈ muts_ret)
    (hnd_ret : (muts_ret.map (fun q => L q.ℓ_ret)).Nodup)
    (v : LLBC.Val) (shr : ShrList) (hv : DataVal) :
    retResLoanPullback ctx₁ L muts_ret (L m.ℓ_ret) v shr hv ⊢
      ctx₁.resLoan m.ℓ_ret v shr hv := by
  refine retResLoanPullback_in_of_inj hm (fun m₁ hm₁ m₂ hm₂ hL_eq => ?_) v shr hv
  exact congrArg RetMutLeaf.ℓ_ret (nodup_map_inj_eq hnd_ret hm₁ hm₂ hL_eq)

theorem retResLoanPullback_indep {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    (hindep : ∀ ℓ v shr hv₁ hv₂, ctx₁.resLoan ℓ v shr hv₁ ⊢ ctx₁.resLoan ℓ v shr hv₂) :
    ∀ ℓ v shr hv₁ hv₂,
      retResLoanPullback ctx₁ L muts_ret ℓ v shr hv₁ ⊢
        retResLoanPullback ctx₁ L muts_ret ℓ v shr hv₂ := by
  intro ℓ v shr hv₁ hv₂
  dsimp only [retResLoanPullback]
  iintro ⟨%m, %hm, Hres⟩
  iexists m
  isplitl []
  · ipureintro; exact hm
  · iapply (hindep m.ℓ_ret v shr hv₁ hv₂)
    iexact Hres

theorem retResLoanPullback_dup {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    (hdup : ∀ ℓ v shr hv, ctx₁.resLoan ℓ v shr hv ⊢ ctx₁.resLoan ℓ v shr hv ∗ ctx₁.resLoan ℓ v shr hv)
    (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) (hv : DataVal) :
    retResLoanPullback ctx₁ L muts_ret ℓ_pl v shr hv ⊢
      retResLoanPullback ctx₁ L muts_ret ℓ_pl v shr hv ∗
      retResLoanPullback ctx₁ L muts_ret ℓ_pl v shr hv := by
  dsimp only [retResLoanPullback]
  iintro ⟨%m, %hm, Hres⟩
  ihave ⟨Hres₁, Hres₂⟩ := (hdup m.ℓ_ret v shr hv) $$ Hres
  isplitl [Hres₁]
  · iexists m; isplitl []; · ipureintro; exact hm
    · iexact Hres₁
  · iexists m; isplitl []; · ipureintro; exact hm
    · iexact Hres₂

end ResLoanPullback

/-! ## Section 4: `retOuterChildEdge` Ignoring `cvs` and Pack/Extract Bridges -/

section OuterChildEdgeBridge

def retOuterChildEdge {GF : BundledGFunctors}
    (ctx₁ : NestedResCtx GF) (edges : List (HandoffEdge GF))
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (ρ_out ρ_in : RegionVar) (_cvs : List DataVal) : IProp GF :=
  let id_out := (lookupRegionAbsId? (absIds.zip regions) ρ_out).getD 0
  let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0
  iprop(ctx₁.remAbs id_out id_pipe [] ∗
    extraOutsEval ctx₁ id_out ((edgesExtraOuts edges id_out).filter fun p => p.1 == id_pipe) [])

def retOuterChildEdgeShr {GF : BundledGFunctors}
    (ctx₁ : NestedResCtx GF) (edges : List (HandoffEdge GF))
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (ρ_out ρ_in : RegionVar) : IProp GF :=
  let id_out := (lookupRegionAbsId? (absIds.zip regions) ρ_out).getD 0
  let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0
  iprop(ctx₁.remAbsShr id_out id_pipe ∗
    extraShrEval ((edgesExtraShrOuts edges id_out).filter fun p => p.1 == id_pipe))

private theorem edgeSliceAux_nil_br (edgeChildTys : AbsId → AbsId → List DataTy)
    (prodId consId : AbsId) :
    ∀ cs : List AbsId, edgeSliceAux edgeChildTys prodId consId cs [] = []
  | [] => rfl
  | c :: cs => by
    dsimp only [edgeSliceAux]
    split
    · simp
    · simpa using edgeSliceAux_nil_br edgeChildTys prodId consId cs

private theorem extraOutsEval_nil_eq_bigSepL_br {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (ctx : NestedResCtx GF) (prodId : AbsId)
    (xs : List (AbsId × (List DataVal → IProp GF))) :
    extraOutsEval (GF := GF) ctx prodId xs [] ⊣⊢ [∗list] p ∈ xs, p.2 [] := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    have hsl : edgeSliceOf ctx prodId x.1 [] = [] :=
      edgeSliceAux_nil_br ctx.edgeChildTys prodId x.1 (ctx.consumers prodId)
    dsimp only [extraOutsEval, List.foldr_cons, BI.BigSepL.bigSepL_cons]
    rw [hsl]
    exact BI.sep_congr .rfl ih

private theorem extraShrEval_eq_bigSepL_br {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (xs : List (AbsId × IProp GF)) :
    extraShrEval (GF := GF) xs ⊣⊢ [∗list] p ∈ xs, p.2 := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    dsimp only [extraShrEval, List.foldr_cons, BI.BigSepL.bigSepL_cons]
    exact BI.sep_congr .rfl ih

private theorem absChildOutOutputs_eq_bigSepL_of_nil_br {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {prodId : AbsId} :
    ∀ {cids : List AbsId},
      (∀ cid ∈ cids, ctx.edgeChildTys prodId cid = []) →
      absChildOutOutputs ctx prodId cids [] ⊢ [∗list] cid ∈ cids, ctx.remAbs prodId cid []
  | [], _ => by dsimp only [absChildOutOutputs]; exact BI.BigSepL.bigSepL_nil.mpr
  | cid :: cids, hnil => by
    have h0 := hnil cid (.head _)
    dsimp only [absChildOutOutputs]
    rw [h0, List.length_nil, List.take_zero, List.drop_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    refine BI.sep_mono .rfl (absChildOutOutputs_eq_bigSepL_of_nil_br fun q hq => hnil q (.tail _ hq)) |>.trans ?_
    exact (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => ctx.remAbs prodId cid [])).mpr

private theorem absChildOutShrOutputs_iff_bigSepL_br {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {prodId : AbsId} :
    ∀ {cids : List AbsId},
      absChildOutShrOutputs ctx prodId cids ⊣⊢ [∗list] cid ∈ cids, ctx.remAbsShr prodId cid
  | [] => by dsimp only [absChildOutShrOutputs]; exact BI.BigSepL.bigSepL_nil.symm
  | cid :: cids => by
    dsimp only [absChildOutShrOutputs]
    exact (BI.sep_congr .rfl absChildOutShrOutputs_iff_bigSepL_br).trans
      (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => ctx.remAbsShr prodId cid)).symm

private theorem list_perm_filter_split_br {α : Type _} (p : α → Bool) :
    ∀ (xs : List α), xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    by_cases hx : p x = Bool.true
    · simp only [List.filter_cons, hx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons x (list_perm_filter_split_br p xs)
    · have hxf : p x = Bool.false := Bool.eq_false_iff.mpr hx
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x (list_perm_filter_split_br p xs)).trans List.perm_middle.symm

private theorem extraShrEval_partition_by_key_br {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {α : Type _} [BEq α] [LawfulBEq α]
    (key : AbsId × IProp GF → α) :
    ∀ {ks : List α} {xs : List (AbsId × IProp GF)},
      ks.Nodup →
      (∀ x ∈ xs, key x ∈ ks) →
      extraShrEval (GF := GF) xs ⊣⊢
        [∗list] k ∈ ks, extraShrEval (xs.filter fun x => key x == k)
  | [], xs, _, hcov => by
    have hnil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x _ => exact absurd (hcov x (.head _)) (by simp)
    subst hnil; exact BI.BigSepL.bigSepL_nil.symm
  | k :: ks, xs, hnd, hcov => by
    obtain ⟨hk_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hperm := list_perm_filter_split_br (fun x => key x == k) xs
    have happ : extraShrEval (GF := GF) (xs.filter (fun x => key x == k) ++ xs.filter (fun x => !(key x == k))) ⊣⊢
        extraShrEval (xs.filter fun x => key x == k) ∗
          extraShrEval (xs.filter fun x => !(key x == k)) := by
      refine (extraShrEval_eq_bigSepL_br _).trans ?_
      refine (BI.BigSepL.bigSepL_append (Φ := fun (_ : Nat) (p : AbsId × IProp GF) => p.2)).trans ?_
      exact BI.sep_congr (extraShrEval_eq_bigSepL_br _).symm (extraShrEval_eq_bigSepL_br _).symm
    have hsp := (extraShrEval_perm hperm).trans happ
    have hcov_tl : ∀ x ∈ xs.filter (fun x => !(key x == k)), key x ∈ ks := by
      intro x hx
      obtain ⟨hxm, hne⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hcov x hxm) with heq | hmem
      · simp [heq] at hne
      · exact hmem
    have hfilt_eq : ∀ k' ∈ ks,
        (xs.filter (fun x => !(key x == k))).filter (fun x => key x == k') =
          xs.filter (fun x => key x == k') := fun k' hk' => by
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hkx : key x == k'
      · have hne' : (key x == k) = Bool.false := by
          have := beq_iff_eq.mp hkx
          exact beq_false_of_ne (fun he => hk_not (he ▸ this ▸ hk'))
        simp [hkx, hne']
      · simp [hkx]
    have hih := extraShrEval_partition_by_key_br key (ks := ks)
      (xs := xs.filter (fun x => !(key x == k))) hnd_tl hcov_tl
    refine hsp.trans ((BI.sep_congr_right hih).trans ?_)
    have hcongr_ks :
        ([∗list] k' ∈ ks, extraShrEval ((xs.filter fun x => !(key x == k)).filter fun x => key x == k')) ⊣⊢
        ([∗list] k' ∈ ks, extraShrEval (xs.filter fun x => key x == k')) := by
      refine ⟨BI.BigSepL.bigSepL_mono (PROP := IProp GF) ?_,
          BI.BigSepL.bigSepL_mono (PROP := IProp GF) ?_⟩
      · intro _ k' hk'; rw [hfilt_eq k' (List.mem_of_getElem? hk')]
      · intro _ k' hk'; rw [hfilt_eq k' (List.mem_of_getElem? hk')]
    exact (BI.sep_congr_right hcongr_ks).trans
      (BI.BigSepL.bigSepL_cons (Φ := fun _ k => extraShrEval (xs.filter fun x => key x == k))).symm

private theorem edges_flatMap_filter_perm_br {GF : BundledGFunctors}
    (id_p : AbsId) (es : List (HandoffEdge GF)) :
    ∀ (ids : List AbsId), ids.Nodup → (∀ e ∈ es, e.consId = id_p → e.prodId ∈ ids) →
      (ids.flatMap fun id_o => es.filter fun e => (e.prodId == id_o) && (e.consId == id_p)).Perm
        (es.filter fun e => e.consId == id_p)
  | [], _, hcov => by
    simp only [List.flatMap_nil]
    have hf : (es.filter fun e => e.consId == id_p) = [] :=
      List.filter_eq_nil_iff.mpr fun e he hc => absurd (hcov e he (beq_iff_eq.mp hc)) (by simp)
    rw [hf]
  | id_o :: ids, hnd, hcov => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.flatMap_cons]
    have hcov' : ∀ e ∈ es.filter (fun e => !(e.prodId == id_o)), e.consId = id_p → e.prodId ∈ ids := by
      intro e he hc
      have he' := List.mem_filter.mp he
      rcases List.mem_cons.mp (hcov e he'.1 hc) with rfl | hm
      · simp at he'
      · exact hm
    have ih := edges_flatMap_filter_perm_br id_p (es.filter fun e => !(e.prodId == id_o)) ids hnd' hcov'
    have hfilt_eq : (ids.flatMap fun id' => es.filter fun e => (e.prodId == id') && (e.consId == id_p)) =
        (ids.flatMap fun id' => (es.filter fun e => !(e.prodId == id_o)).filter
          fun e => (e.prodId == id') && (e.consId == id_p)) := by
      change (List.map _ ids).flatten = (List.map _ ids).flatten
      congr 1; apply List.map_congr_left
      intro id' hid'
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      have hne_id : id' ≠ id_o := fun heq => hnot (heq ▸ hid')
      cases hp : (e.prodId == id') <;> cases hc : (e.consId == id_p) <;> simp_all
    rw [hfilt_eq]
    have hstep := List.Perm.append (.refl (es.filter fun e => (e.prodId == id_o) && (e.consId == id_p))) ih
    refine hstep.trans ?_
    clear hfilt_eq ih hcov' hcov hnd' hnot hstep
    induction es with
    | nil => simp
    | cons e es ih_e =>
      cases hc : (e.consId == id_p) <;> cases hp : (e.prodId == id_o) <;>
        simp only [List.filter_cons, hc, hp, Bool.true_and, Bool.false_and,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · exact ih_e
      · exact ih_e
      · exact List.perm_middle.trans (.cons e ih_e)
      · simp only [List.cons_append]; exact .cons e ih_e

theorem concreteChildEdgesIn_of_ignore_cvs {GF : BundledGFunctors}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    (hign : ∀ ρ' r cvs', outerChildEdge ρ' r cvs' = outerChildEdge ρ' r [])
    {r : RegionVar} :
    ∀ (outerParents : List (RegionVar × Nat)) (cvs : List DataVal),
      cvs.length = (outerParents.map Prod.snd).sum →
      concreteChildEdgesIn outerChildEdge r outerParents cvs ⊢
        [∗list] p ∈ outerParents, outerChildEdge p.1 r []
  | [], cvs, hlen => by
    cases cvs with
    | nil => exact .rfl
    | cons _ _ => simp at hlen
  | (ρ', n) :: rest, cvs, hlen => by
    simp only [List.map_cons, List.sum_cons] at hlen
    have hn : n ≤ cvs.length := by omega
    dsimp only [concreteChildEdgesIn]
    simp only [hn, ↓reduceIte, hign ρ' r (cvs.take n)]
    have hdrop : (cvs.drop n).length = (rest.map Prod.snd).sum := by
      rw [List.length_drop, hlen]; omega
    exact BI.sep_mono .rfl (concreteChildEdgesIn_of_ignore_cvs hign rest (cvs.drop n) hdrop)

theorem retOuterChildEdge_pack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {r : RegionVar} {id_m : AbsId} {waitingInners : List RegionVar} {childTysLen : Nat}
    (hid_out : (lookupRegionAbsId? (absIds.zip regions) r).getD 0 = id_m)
    (hcons_perm : (ctx₁.consumers id_m).Perm
      (waitingInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0))
    (hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [])
    (hnd_w : (waitingInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0).Nodup)
    (hsub_w : ∀ p ∈ edgesExtraOuts edges id_m,
      p.1 ∈ waitingInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) :
    ∀ cvs : List DataVal, cvs.length = childTysLen →
      absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
        extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
        [∗list] ρ_in ∈ waitingInners,
          retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds r ρ_in cvs := by
  intro cvs _
  have hrem_w : absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ⊢
      [∗list] ρ_in ∈ waitingInners,
        ctx₁.remAbs id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) [] := by
    refine (absChildOutOutputs_eq_bigSepL_of_nil_br hcons_nil).trans ?_
    refine (BI.BigSepL.bigSepL_perm hcons_perm).1.trans ?_
    rw [BI.BigSepL.bigSepL_map]
  have hex_part : extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
      [∗list] ρ_in ∈ waitingInners,
        extraOutsEval ctx₁ id_m ((edgesExtraOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) [] := by
    refine ((extraOutsEval_partition_by_key ctx₁ id_m (hvs := []) Prod.fst hnd_w hsub_w).trans ?_).1
    rw [BI.BigSepL.bigSepL_map]; exact .rfl
  refine (BI.sep_mono hrem_w hex_part).trans ?_
  refine (BI.BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2.trans ?_
  refine BI.BigSepL.bigSepL_mono fun {_ _} _ => ?_
  dsimp only [retOuterChildEdge]; rw [hid_out]

theorem retOuterChildEdgeShr_pack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {r : RegionVar} {id_m : AbsId} {waitingInners : List RegionVar}
    (hid_out : (lookupRegionAbsId? (absIds.zip regions) r).getD 0 = id_m)
    (hcons_perm : (ctx₁.consumers id_m).Perm
      (waitingInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0))
    (hnd_w : (waitingInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0).Nodup)
    (hsub_w : ∀ p ∈ edgesExtraShrOuts edges id_m,
      p.1 ∈ waitingInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) :
    absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
      extraShrEval (edgesExtraShrOuts edges id_m) ⊢
      [∗list] ρ_in ∈ waitingInners,
        retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r ρ_in := by
  have hrem_w : absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ⊢
      [∗list] ρ_in ∈ waitingInners,
        ctx₁.remAbsShr id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
    refine absChildOutShrOutputs_iff_bigSepL_br.1.trans ?_
    refine (BI.BigSepL.bigSepL_perm hcons_perm).1.trans ?_
    rw [BI.BigSepL.bigSepL_map]
  have hex_part : extraShrEval (edgesExtraShrOuts edges id_m) ⊢
      [∗list] ρ_in ∈ waitingInners,
        extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
    refine ((extraShrEval_partition_by_key_br Prod.fst hnd_w hsub_w).trans ?_).1
    rw [BI.BigSepL.bigSepL_map]; exact .rfl
  refine (BI.sep_mono hrem_w hex_part).trans ?_
  refine (BI.BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2.trans ?_
  refine BI.BigSepL.bigSepL_mono fun {_ _} _ => ?_
  dsimp only [retOuterChildEdgeShr]; rw [hid_out]

theorem retOuterChildEdge_extract {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {r : RegionVar} {id_p : AbsId}
    {outerParents : List (RegionVar × Nat)} {outerWaits : List AbsId}
    (hid_p : (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0 = id_p)
    (hnd_op : (outerParents.map fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0).Nodup)
    (hwaits_perm : (outerParents.map fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0).Perm outerWaits)
    (hcov_in : ∀ e ∈ edges, e.consId = id_p →
      e.prodId ∈ outerParents.map fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) :
    ∀ cvs : List DataVal, cvs.length = (outerParents.map Prod.snd).sum →
      concreteChildEdgesIn (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
          r outerParents cvs ⊢
        ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
        extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] := by
  intro cvs hlen
  have hign : ∀ ρ' r' cvs',
      retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds ρ' r' cvs' =
        retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds ρ' r' [] := fun _ _ _ => rfl
  have hconc := concreteChildEdgesIn_of_ignore_cvs hign (r := r) outerParents cvs hlen
  have hsplit : ([∗list] p ∈ outerParents,
        retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds p.1 r []) ⊢
      ([∗list] p ∈ outerParents,
        ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p []) ∗
      ([∗list] p ∈ outerParents,
        extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)
          ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
            fun q => q.1 == id_p) []) := by
    iintro H
    have hmono : ([∗list] p ∈ outerParents,
        retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds p.1 r []) ⊢
        [∗list] p ∈ outerParents,
          ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p [] ∗
          extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)
            ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
              fun q => q.1 == id_p) [] := by
      refine BI.BigSepL.bigSepL_mono fun {_ _} _ => ?_
      dsimp only [retOuterChildEdge]; rw [hid_p]
    iapply BI.BigSepL.bigSepL_sep_eqv.1
    iapply hmono
    iexact H
  have hrem_ent : ([∗list] p ∈ outerParents,
        ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p []) ⊢
      [∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p [] := by
    have hmap : ([∗list] cid ∈ outerParents.map (fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0),
          ctx₁.remAbs cid id_p []) =
        [∗list] p ∈ outerParents, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p [] :=
      BI.BigSepL.bigSepL_map (f := fun (p : RegionVar × Nat) => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)
        (Φ := fun _ cid => ctx₁.remAbs cid id_p [])
    rw [← hmap]
    exact (BI.BigSepL.bigSepL_perm hwaits_perm).1
  have hex_flat : ∀ ps : List (RegionVar × Nat),
      ([∗list] p ∈ ps,
        extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)
          ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
            fun q => q.1 == id_p) []) ⊣⊢
      [∗list] e ∈ (ps.flatMap fun p =>
        edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) &&
          (e.consId == id_p)),
        e.pred [] := by
    intro ps
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      rw [List.flatMap_cons]
      refine BI.BigSepL.bigSepL_cons.trans ((BI.sep_congr ?_ ih).trans
        (BI.BigSepL.bigSepL_append (Φ := fun (_ : Nat) (e : HandoffEdge GF) => e.pred [])).symm)
      dsimp only [edgesExtraOuts]
      rw [List.filter_map]
      refine (extraOutsEval_nil_eq_bigSepL_br _ _ _).trans ?_
      rw [BI.BigSepL.bigSepL_map, List.filter_filter]
      dsimp only [Function.comp_def]
      have hfeq : (edges.filter fun e => ((e.consId == id_p) &&
          (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0))) =
          (edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) &&
            (e.consId == id_p)) := by
        apply List.filter_congr; intro e _; simp [Bool.and_comm]
      rw [hfeq]; exact .rfl
  have hperm_map : (outerParents.flatMap fun p =>
        edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) &&
          (e.consId == id_p)).Perm
      (edges.filter fun e => e.consId == id_p) := by
    have hpe := edges_flatMap_filter_perm_br id_p edges _ hnd_op hcov_in
    rw [List.flatMap_map] at hpe
    exact hpe
  have hex_ent : ([∗list] p ∈ outerParents,
        extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)
          ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
            fun q => q.1 == id_p) []) ⊢
      extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] := by
    have hmap_ex : ([∗list] p ∈ (edges.filter fun e => e.consId == id_p).map
          (fun (e : HandoffEdge GF) => (e.prodId, e.pred)), p.2 []) =
        [∗list] e ∈ edges.filter (fun e => e.consId == id_p), e.pred [] := by
      rw [BI.BigSepL.bigSepL_map]
    refine (hex_flat outerParents).1.trans ((BI.BigSepL.bigSepL_perm hperm_map).1.trans ?_)
    rw [← hmap_ex]; dsimp only [edgesExtraIns]; exact (extraOutsEval_nil_eq_bigSepL_br _ _ _).2
  exact hconc.trans (hsplit.trans (BI.sep_mono hrem_ent hex_ent))

theorem retOuterChildEdgeShr_extract {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {r : RegionVar} {id_p : AbsId}
    {outerParents : List (RegionVar × Nat)} {outerWaits : List AbsId}
    (hid_p : (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0 = id_p)
    (hnd_op : (outerParents.map fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0).Nodup)
    (hwaits_perm : (outerParents.map fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0).Perm outerWaits)
    (hcov_in : ∀ e ∈ edges, e.consId = id_p →
      e.prodId ∈ outerParents.map fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) :
    ([∗list] p ∈ outerParents,
        retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds p.1 r) ⊢
      ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗
      extraShrEval (edgesExtraShrIns edges id_p) := by
  have hsplit : ([∗list] p ∈ outerParents,
        retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds p.1 r) ⊢
      ([∗list] p ∈ outerParents,
        ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p) ∗
      ([∗list] p ∈ outerParents,
        extraShrEval ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
          fun q => q.1 == id_p)) := by
    iintro H
    have hmono : ([∗list] p ∈ outerParents,
        retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds p.1 r) ⊢
        [∗list] p ∈ outerParents,
          ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p ∗
          extraShrEval ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
            fun q => q.1 == id_p) := by
      refine BI.BigSepL.bigSepL_mono fun {_ _} _ => ?_
      dsimp only [retOuterChildEdgeShr]; rw [hid_p]
    iapply BI.BigSepL.bigSepL_sep_eqv.1
    iapply hmono
    iexact H
  have hrem_ent : ([∗list] p ∈ outerParents,
        ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p) ⊢
      [∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p := by
    have hmap : ([∗list] cid ∈ outerParents.map (fun p => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0),
          ctx₁.remAbsShr cid id_p) =
        [∗list] p ∈ outerParents, ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) id_p :=
      BI.BigSepL.bigSepL_map (f := fun (p : RegionVar × Nat) => (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)
        (Φ := fun _ cid => ctx₁.remAbsShr cid id_p)
    rw [← hmap]
    exact (BI.BigSepL.bigSepL_perm hwaits_perm).1
  have hex_flat : ∀ ps : List (RegionVar × Nat),
      ([∗list] p ∈ ps,
        extraShrEval ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
          fun q => q.1 == id_p)) ⊣⊢
      [∗list] e ∈ (ps.flatMap fun p =>
        edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) &&
          (e.consId == id_p)),
        e.shrPred := by
    intro ps
    induction ps with
    | nil => exact .rfl
    | cons p ps ih =>
      rw [List.flatMap_cons]
      refine BI.BigSepL.bigSepL_cons.trans ((BI.sep_congr ?_ ih).trans
        (BI.BigSepL.bigSepL_append (Φ := fun (_ : Nat) (e : HandoffEdge GF) => e.shrPred)).symm)
      dsimp only [edgesExtraShrOuts]
      rw [List.filter_map]
      refine (extraShrEval_eq_bigSepL_br _).trans ?_
      rw [BI.BigSepL.bigSepL_map, List.filter_filter]
      dsimp only [Function.comp_def]
      have hfeq : (edges.filter fun e => ((e.consId == id_p) &&
          (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0))) =
          (edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) &&
            (e.consId == id_p)) := by
        apply List.filter_congr; intro e _; simp [Bool.and_comm]
      rw [hfeq]; exact .rfl
  have hperm_map : (outerParents.flatMap fun p =>
        edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds.zip regions) p.1).getD 0) &&
          (e.consId == id_p)).Perm
      (edges.filter fun e => e.consId == id_p) := by
    have hpe := edges_flatMap_filter_perm_br id_p edges _ hnd_op hcov_in
    rw [List.flatMap_map] at hpe
    exact hpe
  have hex_ent : ([∗list] p ∈ outerParents,
        extraShrEval ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) p.1).getD 0)).filter
          fun q => q.1 == id_p)) ⊢
      extraShrEval (edgesExtraShrIns edges id_p) := by
    have hmap_ex : ([∗list] p ∈ (edges.filter fun e => e.consId == id_p).map
          (fun (e : HandoffEdge GF) => (e.prodId, e.shrPred)), p.2) =
        [∗list] e ∈ edges.filter (fun e => e.consId == id_p), e.shrPred := by
      rw [BI.BigSepL.bigSepL_map]
    refine (hex_flat outerParents).1.trans ((BI.BigSepL.bigSepL_perm hperm_map).1.trans ?_)
    rw [← hmap_ex]; dsimp only [edgesExtraShrIns]; exact (extraShrEval_eq_bigSepL_br _).2
  exact hsplit.trans (BI.sep_mono hrem_ent hex_ent)

end OuterChildEdgeBridge

end LeanDev.LLBCSharp.IrisWP
