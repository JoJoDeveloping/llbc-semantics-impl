import LeanDev.LLBCSharp.IrisWP.FnSoundDagInit
import LeanDev.LLBCSharp.IrisWP.FnSoundDagMain
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver

/-!
# Stage 2b General-DAG Exit Extraction & Top-Level Function Soundness (`FnSoundDagTop`)

Completes Stage 2b general-DAG verification:
1. Pure / ITree exit helpers (`wpWith_finalContDagITree`, `muts_pl_nodup_of_ownVal_dag`,
   `hasMutSignature = Bool.false` link/region emptiness).
2. `finalSymDag_env_ret_extract` for `FinalSymDag` using `retProjOutputDag_extract`.
3. `mkDag_regions_extract` & `finalSymDag_exit_to_funSpecPostNested`:
   packs `ConcreteAbsInterpDagPipeG` + `ConcreteAbsInterpDagMainG` over
   `pairRegionsWithDagBacks` into `funSpecPostNested` Branch 3 (for both
   `hasMutSignature = Bool.true` and `hasMutSignature = Bool.false`).
4. `fn_body_sound_sym_dag_gen` & `fn_body_sound_sym_dag`: combines
   `initSymDag_entry_sound` + `stmt_sound_nested` + `finalSymDag_exit_to_funSpecPostNested`
   over `BorrowChecksSemDag`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure & ITree Preliminaries for `FinalSymDag` -/

section DagTopPrelim

theorem finalContDagITree_eq {E : LeanDev.ITree.Effect} (fd : FunDecl)
    (allAbsIds : List AbsId) (Ω₁ : State) (ρ : SemEnv E) {dv_ret : DataVal}
    {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit
      else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = []) :
    finalContDagITree fd allAbsIds Ω₁ ρ =
      LeanDev.ITree.ITree.ret
        (dv_ret, normalizeFinalBacksDag fd (adaptFinalBacksDag fd Ω₁ allAbsIds backs)) := by
  dsimp only [finalContDagITree]
  have hnil : normalizeFinalBacksDag (E := E) fd (adaptFinalBacksDag fd Ω₁ allAbsIds []) = [] := by
    have ha : adaptFinalBacksDag (E := E) fd Ω₁ allAbsIds [] = [] := by
      have aux : ∀ rs ids, adaptFinalBacksDagAux (E := E) fd Ω₁ rs ids [] = [] := by
        intro rs ids
        cases rs with
        | nil => rfl
        | cons r _ =>
          dsimp only [adaptFinalBacksDagAux]
          split
          · cases ids with
            | nil => rfl
            | cons _ tl => cases tl <;> rfl
          · cases ids <;> rfl
      dsimp only [adaptFinalBacksDag]; split
      · rfl
      · exact aux fd.regions allAbsIds
    rw [ha]; dsimp only [normalizeFinalBacksDag]; split <;> simp
  cases hu : fd.retTy == .unit <;> simp only [hu, ↓reduceIte, Bool.false_eq_true] at hret ⊢
  · simp [hret]; cases hm : fd.hasMutSignature <;> simp_all
  · subst hret; simp; cases hm : fd.hasMutSignature <;> simp_all

theorem wpWith_finalContDagITree {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF E)
    (M : CoPset) (Φ_panic : IProp GF)
    (fd : FunDecl) (allAbsIds : List AbsId) (Ω₁ : State) (ρ : SemEnv E)
    {dv_ret : DataVal} {backs : List (BackClosure E)}
    (hret : if fd.retTy == .unit then dv_ret = .lit .unit
      else ρ.getVar (.prog fd.retVar) = some dv_ret)
    (hbacks : if fd.hasMutSignature then lookupBacksITree ρ allAbsIds = some backs else backs = [])
    (Φ : FnRetData E → IProp GF) :
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic (finalContDagITree fd allAbsIds Ω₁ ρ) Φ =
      iprop(|={M}=> Φ (dv_ret, normalizeFinalBacksDag fd (adaptFinalBacksDag fd Ω₁ allAbsIds backs))) := by
  rw [finalContDagITree_eq fd allAbsIds Ω₁ ρ hret hbacks, LeanDev.ITree.Iris.wpWith_ret]

private theorem ty_collectNestedOuterRegionsDag_eq_nil_of_noMut (ρ : RegionVar)
    (τ : Ty) (h : τ.hasMutBorrows = Bool.false) :
    τ.collectNestedOuterRegionsDag ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegionsDag, ih₀ h.1, ih₁ h.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegionsDag, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih | unsafeCell _ ih => exact ih h
  | refMut _ _ => simp [Ty.hasMutBorrows] at h

theorem nestedInnerRegionsDag_eq_nil_of_hasMutSignature_false (fd : FunDecl)
    (hm : fd.hasMutSignature = Bool.false) :
    fd.nestedInnerRegionsDag = [] := by
  obtain ⟨_, hp_no, hr_no⟩ := (FunDecl.hasMutSignature_eq_false_iff fd).mp hm
  rw [List.any_eq_false] at hp_no
  dsimp only [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf]
  rw [List.filter_eq_nil_iff]
  intro ρ _
  have houter : outerRegionsOfInnerDag ((fd.params.map Prod.snd).map fun τ => ("", τ)) fd.retTy ρ = [] := by
    dsimp only [outerRegionsOfInnerDag]
    have h1 : ((fd.params.map Prod.snd).map fun τ => ("", τ)).flatMap
        (fun x => x.2.collectNestedOuterRegionsDag ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      have hno : p.2.hasMutBorrows = Bool.false := Bool.eq_false_iff.mpr (hp_no p hp)
      exact ty_collectNestedOuterRegionsDag_eq_nil_of_noMut ρ p.2 hno
    rw [h1, ty_collectNestedOuterRegionsDag_eq_nil_of_noMut ρ fd.retTy hr_no]; rfl
  rw [show ((fd.params.map Prod.snd).map fun τ => ("", τ)) =
      fd.params.map ((fun τ => ("", τ)) ∘ Prod.snd) by rw [List.map_map]] at houter
  simp [isNestedInnerRegionDag, houter]

theorem links_eq_nil_of_valid_filterMap_nil {α : Type _} {f : InternalLink → Option α} :
    ∀ {ls : List InternalLink},
      (∀ l ∈ ls, (f l).isSome = Bool.true) → ls.filterMap f = [] → ls = []
  | [], _, _ => rfl
  | l :: ls, hv, hfm => by
    exfalso
    have h1 := hv l (.head _)
    cases hf : f l with
    | none => rw [hf] at h1; cases h1
    | some a => simp [hf] at hfm

private theorem initExternDag_vals_mem_allRegions_top {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDag Ω τ A P → ∀ {r w}, w ∈ (A r).1 → r ∈ τ.allRegions
  | _, _, _, .symbolic _, _, _, hw => by cases hw
  | _, _, _, .pair h₀ h₁ _ _, r, w, hw =>
    (List.mem_append.mp hw).elim
      (fun h => List.mem_append_left _ (initExternDag_vals_mem_allRegions_top h₀ h))
      (fun h => List.mem_append_right _ (initExternDag_vals_mem_allRegions_top h₁ h))
  | _, _, _, .shared (ρ := ρ') _ _, r, w, hw
  | _, _, _, .sharedOpaque (ρ := ρ') _ _ _ _ _, r, w, hw
  | _, _, _, .mut (ρ := ρ') _ _, r, w, hw => by
    dsimp only at hw; by_cases hr : r == ρ' <;> simp [hr] at hw
    rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
  | _, _, _, .sharedUnfold (ρ := ρ') _ _ _ hin _, r, w, hw => by
    rcases List.mem_append.mp hw with h0 | h1
    · by_cases hr : r == ρ' <;> simp [hr] at h0
      rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (initExternDag_vals_mem_allRegions_top hin h1)
  | _, _, _, .refMutNested (ρ' := ρ') _ _ _ _ _ _, r, w, hw => by
    dsimp only at hw; by_cases hr : r == ρ' <;> simp [hr] at hw
    rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
  | _, _, _, .symProj _ _ _ _ _, r, w, hw => by
    dsimp only at hw; split at hw <;> simp at hw

theorem muts_mem_regions_of_initParamsBundleDag {params : List (Var × Ty)}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    {regions : List RegionVar}
    (hext : InitExternDagList State.empty (params.map Prod.snd) A_ext P_ext)
    (hregs : ∀ p ∈ params, ∀ ρ ∈ p.2.allRegions, ρ ∈ regions)
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) :
    ∀ m ∈ muts, m.ρ ∈ regions := by
  have hex_list : ∀ {Ω : State} {τs : List Ty} {A : RegionVar → List Val × List AbsProj}
      {P : RegionVar → List AbsProj},
      InitExternDagList Ω τs A P → ∀ {r w}, w ∈ (A r).1 → ∃ τ ∈ τs, r ∈ τ.allRegions := by
    intro Ω τs A P h
    induction h with
    | nil => intro _ _ hw; cases hw
    | cons hh _ _ _ ih =>
      intro r w hw
      rcases List.mem_append.mp hw with h0 | h1
      · exact ⟨_, .head _, initExternDag_vals_mem_allRegions_top hh h0⟩
      · obtain ⟨τ, hτ, hr⟩ := ih h1; exact ⟨τ, .tail _ hτ, hr⟩
  intro m hm
  have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
  obtain ⟨τ, hτ, hr⟩ := hex_list hext hme
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  exact hregs p hp m.ρ hr

private def llbcLoansAllDag (R : List RegionVar) : Ty → LLBC.Val → List LLBC.Loan
  | .pair τ₀ τ₁, .pair v₀ v₁ => llbcLoansAllDag R τ₀ v₀ ++ llbcLoansAllDag R τ₁ v₁
  | .refMut ρ' _, .borrowMut ℓ _ => if R.contains ρ' then [ℓ] else []
  | _, _ => []

private theorem ownValCells_head_cell_dag' {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {a : PL.Addr} :
    ∀ {v : LLBC.Val}, v.isLLBC = Bool.true → v.hasOuterLoan = Bool.false →
      LLBC.Iris.ownValCells (GF := GF) γt a v ⊢ ∃ c, (a ↦cell c) ∗ iprop(True)
  | .lit l, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro Hc; iexists (PL.Cell.lit (PL.compileLit l))
    isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .bot τ, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%vs, %hlen, Hsl⟩
    cases vs with
    | nil => exfalso; have h := LLBC.Ty.sizeof_pos τ; simp at hlen; omega
    | cons c _ =>
      dsimp only [PL.Iris.pointsToSlice]; icases Hsl with ⟨Hc, _⟩
      iexists c; isplitl [Hc]; · iexact Hc
      · ipureintro; trivial
  | .pair v₀ _, his, hout => by
    simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at his
    simp only [LLBC.Val.hasOuterLoan, Bool.or_eq_false_iff] at hout
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Hv₀, _⟩; iapply (ownValCells_head_cell_dag' his.1 hout.1); iexact Hv₀
  | .left _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Hc, _⟩
    iexists PL.Cell.false; isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .right _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨Hc, _⟩
    iexists PL.Cell.true; isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .borrowMut _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨%a', _, Hc, _⟩
    iexists (.ptr a'); isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .borrowShr _, _, _ | .borrowRes _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨%a', _, Hc⟩
    iexists (.ptr a'); isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .rawPtr bi off, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; iintro Hc
    iexists (.ptr ⟨bi, off⟩); isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .unsafeCell τ _ vs, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨%hlen, Hsl, _⟩
    cases vs with
    | nil => exfalso; have h := LLBC.Ty.sizeof_pos τ; simp at hlen; omega
    | cons c _ =>
      dsimp only [PL.Iris.pointsToSlice]; icases Hsl with ⟨Hc, _⟩
      iexists c; isplitl [Hc]; · iexact Hc
      · ipureintro; trivial
  | .adt s _ _ vs, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; iintro ⟨%hlen, Hsl, _⟩
    cases vs with
    | nil => exfalso; have h := LLBC.AdtSpec.sizeof_pos s; simp at hlen; omega
    | cons c _ =>
      dsimp only [PL.Iris.pointsToSlice]; icases Hsl with ⟨Hc, _⟩
      iexists c; isplitl [Hc]; · iexact Hc
      · ipureintro; trivial
  | .loanMut _ _, _, hout | .loanShr _ _, _, hout => by simp [LLBC.Val.hasOuterLoan] at hout
  | .loc _ _, his, _ | .ptr _, his, _ => by simp [LLBC.Val.isLLBC] at his
  | .unsafeCellShr _ _ _, _, _ | .adtShr _ _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro H; iexfalso; iexact H

private theorem ownValCellsNoAddr_to_loans_dag' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      TyMatchesLLBCDag τ v hv →
      LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v ⊢
        [∗list] ℓ ∈ llbcLoansAllDag R τ v, ∃ a' c, (ℓ ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)
  | _, _, _, .pair h₀ h₁ => by
    dsimp only [llbcLoansAllDag, LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨H₀, H₁⟩
    iapply BI.BigSepL.bigSepL_append.mpr
    isplitl [H₀]
    · iapply ownValCellsNoAddr_to_loans_dag' h₀; iexact H₀
    · iapply ownValCellsNoAddr_to_loans_dag' h₁; iexact H₁
  | .refMut ρ' _, .borrowMut _ _, _, .«mut» _ hp => by
    dsimp only [llbcLoansAllDag]
    by_cases hR : R.contains ρ' = Bool.true
    · simp only [hR, ↓reduceIte]
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨%a', Htok, Hcells⟩
      iapply BI.BigSepL.bigSepL_singleton.mpr
      icases ownValCells_head_cell_dag' hp.to_ownPlainVal.isLLBC hp.to_ownPlainVal.hasOuterLoan_false
        $$ Hcells with ⟨%c, Hc, _⟩
      iexists a', c; iframe Htok Hc
    · have hRf : R.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | .refMut ρ' _, .borrowMut _ _, _, .mutProj _ _ hm_in => by
    dsimp only [llbcLoansAllDag]
    by_cases hR : R.contains ρ' = Bool.true
    · simp only [hR, ↓reduceIte]
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨%a', Htok, Hcells⟩
      iapply BI.BigSepL.bigSepL_singleton.mpr
      icases ownValCells_head_cell_dag' hm_in.isLLBC hm_in.hasOuterLoan_false
        $$ Hcells with ⟨%c, Hc, _⟩
      iexists a', c; iframe Htok Hc
    · have hRf : R.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | τ_p, v_p, _, .plain hnb _ => by
    have hnil : ∀ (τ' : Ty) (v' : LLBC.Val), τ'.hasBorrows = Bool.false → llbcLoansAllDag R τ' v' = [] := by
      intro τ'; induction τ' with
      | pair _ _ ih₀ ih₁ =>
        intro v' h
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
        cases v' <;> simp [llbcLoansAllDag, ih₀ _ h.1, ih₁ _ h.2]
      | refMut _ _ | ref _ _ => intro _ h; simp [Ty.hasBorrows] at h
      | _ => intro v' _; cases v' <;> rfl
    rw [hnil τ_p v_p hnb]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | .ref _ _, _, _, .shr _
  | .sum _ _, _, _, .left _ _ | .sum _ _, _, _, .right _ _ | .adt _, _, _, .adt _ _ _ _
  | .ref _ _, _, _, .shrProj _ _ _ => by
    dsimp only [llbcLoansAllDag]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr

private theorem ownValList_to_loans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List RegionVar} :
    ∀ {params : List (Var × Ty)} {arg_pls : List PL.PLVal}
      {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal},
      arg_pls.length = params.length →
      arg_llbcs.length = params.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) params (arg_llbcs.zip arg_hvs) →
      ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
        [∗list] ℓ ∈ (params.zip arg_llbcs).flatMap (fun q => llbcLoansAllDag R q.1.2 q.2),
          ∃ a' c, (ℓ ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)
  | [], [], [], _, _, _, _ => by
    simp only [List.zip_nil_left, List.flatMap_nil]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | p :: ps, pl :: pls, v :: vs, hvs, hlp, hll, htm => by
    cases hvs with
    | nil => cases htm
    | cons hv hvs' =>
      cases htm with
      | cons htm_hd htm_tl =>
        simp only [List.zip_cons_cons, List.flatMap_cons]
        iintro H
        icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
        icases Hhd with ⟨_, Hown⟩
        have Hc_ent : LLBC.Iris.ownVal (GF := GF) γt v pl ⊢
            [∗list] ℓ ∈ llbcLoansAllDag R p.2 v, ∃ a' c, (ℓ ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True) := by
          dsimp only [LLBC.Iris.ownVal]
          iintro ⟨_, Hc⟩
          iapply (ownValCellsNoAddr_to_loans_dag' (γt := γt) htm_hd); iexact Hc
        iapply BI.BigSepL.bigSepL_append.mpr
        isplitl [Hown]
        · iapply Hc_ent; iexact Hown
        · iapply (ownValList_to_loans_dag (Nat.succ.inj hlp) (Nat.succ.inj hll) htm_tl); iexact Htl
  | _ :: _, [], _, _, hlp, _, _ => by simp at hlp
  | _ :: _, _ :: _, [], _, _, hll, _ => by simp at hll
  | [], _ :: _, _, _, hlp, _, _ => by simp at hlp
  | [], [], _ :: _, _, _, hll, _ => by simp at hll

private theorem loanCellToks_dup_false_dag' {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ℓ : LLBC.Loan} :
    ∀ {ls : List LLBC.Loan}, ℓ ∈ ls →
      (∃ a' c, (ℓ ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)) ∗
        ([∗list] x ∈ ls, ∃ a' c, (x ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)) ⊢@{IProp GF} False
  | _ :: _, hm => by
    iintro ⟨⟨%a₁, %c₁, Htok₁, Hc₁, _⟩, Hls⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hls with ⟨Hhd, Htl⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · icases Hhd with ⟨%a₂, %c₂, Htok₂, Hc₂, _⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %ha
      subst ha
      icases PL.Iris.pointsToCell_valid_2 $$ [$Hc₁ $Hc₂] with ⟨%hv, _⟩
      exact absurd (_root_.Iris.DFrac.valid_own_op hv) (by decide)
    · iclear Hhd
      iapply (loanCellToks_dup_false_dag' hm')
      isplitl [Htok₁ Hc₁]
      · iexists a₁, c₁; iframe Htok₁ Hc₁
      · iexact Htl

private theorem loanCellToks_nodup_false_dag' {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    ∀ {ls : List LLBC.Loan}, ¬ ls.Nodup →
      ([∗list] x ∈ ls, ∃ a' c, (x ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)) ⊢@{IProp GF} False
  | [], hnd => absurd List.nodup_nil hnd
  | ℓ :: ls, hnd => by
    rw [List.nodup_cons, not_and] at hnd
    iintro Hls
    icases BI.BigSepL.bigSepL_cons.mp $$ Hls with ⟨Hhd, Htl⟩
    by_cases hm : ℓ ∈ ls
    · iapply (loanCellToks_dup_false_dag' hm); iframe Hhd Htl
    · iclear Hhd
      iapply (loanCellToks_nodup_false_dag' (hnd hm)); iexact Htl

private theorem flatMap_ite_perm_contains_dag' (ρ' : RegionVar) (ℓ_pl : LLBC.Loan) (τ_in : Ty) :
    ∀ (R : List RegionVar), R.Nodup →
      (R.flatMap fun r => (if ρ' == r then [(ℓ_pl, τ_in)] else []).map Prod.fst).Perm
        (if R.contains ρ' then [ℓ_pl] else [])
  | [], _ => .nil
  | r :: rs, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hrr : r = ρ'
    · subst hrr
      have h1 : (rs.flatMap fun r' => (if r == r' then [(ℓ_pl, τ_in)] else []).map Prod.fst) = [] := by
        clear hnd hnd'
        induction rs with
        | nil => rfl
        | cons r' rs' ih' =>
          have hne : (r == r') = Bool.false := beq_false_of_ne (fun he => hnot (he ▸ .head _))
          rw [List.flatMap_cons, hne]
          simpa using ih' (fun hm => hnot (.tail _ hm))
      have hself : (r == r) = Bool.true := by simp
      have hc : (r :: rs).contains r = Bool.true := by simp
      rw [List.flatMap_cons, hself, h1, hc]; simp only [List.map_cons, List.map_nil, ↓reduceIte]
      exact .refl _
    · have hne : (ρ' == r) = Bool.false := beq_false_of_ne (Ne.symm hrr)
      have hcont : (r :: rs).contains ρ' = rs.contains ρ' := by simp [Ne.symm hrr]
      rw [hcont, List.flatMap_cons, hne]
      exact flatMap_ite_perm_contains_dag' ρ' ℓ_pl τ_in rs hnd'

private theorem regions_flatMap_llbcLoansAt_empty_dag' {R : List RegionVar}
    {τx : Ty} {vx : LLBC.Val}
    (h1 : ∀ r, llbcLoansAt r τx vx = []) (h2 : llbcLoansAllDag R τx vx = []) :
    (R.flatMap fun r => (llbcLoansAt r τx vx).map Prod.fst).Perm (llbcLoansAllDag R τx vx) := by
  rw [h2]; clear h2
  induction R with
  | nil => exact .nil
  | cons r rs ih => simp [h1 r, ih]

private theorem regions_flatMap_llbcLoansAt_perm_dag' {R : List RegionVar} (hnd : R.Nodup) :
    ∀ {τ : Ty} {v : LLBC.Val},
      (R.flatMap fun r => (llbcLoansAt r τ v).map Prod.fst).Perm (llbcLoansAllDag R τ v)
  | .pair τ₀ τ₁, v => by
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcLoansAt, List.map_append, llbcLoansAllDag]
      have hsplit : (R.flatMap fun r => (llbcLoansAt r τ₀ v₀).map Prod.fst ++ (llbcLoansAt r τ₁ v₁).map Prod.fst).Perm
          ((R.flatMap fun r => (llbcLoansAt r τ₀ v₀).map Prod.fst) ++
           (R.flatMap fun r => (llbcLoansAt r τ₁ v₁).map Prod.fst)) := by
        clear hnd
        induction R with
        | nil => exact .nil
        | cons r rs ih =>
          simp only [List.flatMap_cons]
          have h4 : ∀ (a b c d : List LLBC.Loan),
              ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := fun a b c d => by
            simpa only [List.append_assoc] using
              List.Perm.append (.refl a) (List.perm_append_comm_assoc (l₁ := b) (l₂ := c) (l₃ := d))
          exact (List.Perm.append (.refl _) ih).trans (h4 _ _ _ _)
      exact hsplit.trans (.append (regions_flatMap_llbcLoansAt_perm_dag' hnd)
        (regions_flatMap_llbcLoansAt_perm_dag' hnd))
    | _ => exact regions_flatMap_llbcLoansAt_empty_dag' (fun _ => rfl) rfl
  | .refMut ρ' τ_in, v => by
    cases v with
    | borrowMut ℓ_pl _ => exact flatMap_ite_perm_contains_dag' ρ' ℓ_pl τ_in R hnd
    | _ => exact regions_flatMap_llbcLoansAt_empty_dag' (fun _ => rfl) rfl
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _
  | .sum _ _, _ | .unsafeCell _, _ | .adt _, _ =>
    regions_flatMap_llbcLoansAt_empty_dag' (fun _ => rfl) rfl

private theorem list_perm_filter_split_top {α : Type _} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter fun a => !(p a))
  | [] => .nil
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons x (list_perm_filter_split_top p xs)
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact (List.Perm.cons x (list_perm_filter_split_top p xs)).trans List.perm_middle.symm

theorem muts_pl_nodup_of_ownVal_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {R : List RegionVar} (hndR : R.Nodup)
    {params : List (Var × Ty)} {arg_pls : List PL.PLVal}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal} {muts : List InitMutLeaf}
    (hlen_pl : arg_pls.length = params.length)
    (hlen_llbc : arg_llbcs.length = params.length)
    (htm : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) params (arg_llbcs.zip arg_hvs))
    (hmut_llbc : ∀ r, (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
      (muts.filter fun m => m.ρ == r).map fun m => (m.ℓ_pl, m.τ))
    (hmut_regs : ∀ m ∈ muts, m.ρ ∈ R) :
    ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
      ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ∗
        ⌜(muts.map InitMutLeaf.ℓ_pl).Nodup⌝ := by
  have hnd_all : ([∗list] p ∈ arg_pls.zip arg_llbcs,
        ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
      ([∗list] p ∈ arg_pls.zip arg_llbcs,
        ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ∗
        ⌜((params.zip arg_llbcs).flatMap fun q => llbcLoansAllDag R q.1.2 q.2).Nodup⌝ := by
    by_cases hnd : ((params.zip arg_llbcs).flatMap fun q => llbcLoansAllDag R q.1.2 q.2).Nodup
    · iintro H; isplitl [H]; · iexact H
      · ipureintro; exact hnd
    · iintro H; iexfalso
      iapply (loanCellToks_nodup_false_dag' hnd)
      iapply (ownValList_to_loans_dag hlen_pl hlen_llbc htm); iexact H
  iintro H
  icases hnd_all $$ H with ⟨H', %hnd_loans⟩
  isplitl [H']; · iexact H'
  ipureintro
  have hsplit : ∀ (rs : List RegionVar) (ms : List InitMutLeaf), rs.Nodup →
      (∀ m ∈ ms, m.ρ ∈ rs) → ms.Perm (rs.flatMap fun r => ms.filter fun m => m.ρ == r) := by
    intro rs
    induction rs with
    | nil =>
      intro ms _ hcov
      cases ms with
      | nil => exact .nil
      | cons m _ => cases hcov m (.head _)
    | cons r rs ih =>
      intro ms hndr hcov
      obtain ⟨hnr, hndr'⟩ := List.nodup_cons.mp hndr
      have ih' := ih (ms.filter fun m => !(m.ρ == r)) hndr' (fun m hm => by
        obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hm
        rcases List.mem_cons.mp (hcov m hm1) with rfl | hm'
        · simp at hm2
        · exact hm')
      have hflt_eq : ∀ rs' : List RegionVar, (∀ r' ∈ rs', r' ≠ r) →
          (rs'.flatMap fun r' => (ms.filter fun m => !(m.ρ == r)).filter fun m => m.ρ == r') =
            rs'.flatMap fun r' => ms.filter fun m => m.ρ == r' := by
        intro rs' hrs'
        induction rs' with
        | nil => rfl
        | cons r' rt ihr =>
          simp only [List.flatMap_cons]
          congr 1
          · rw [List.filter_filter]
            refine List.filter_congr fun m _ => ?_
            have hne := hrs' r' (.head _)
            cases hc : (m.ρ == r') with
            | false => simp
            | true => simp [beq_iff_eq.mp hc, hne]
          · exact ihr fun q hq => hrs' q (.tail _ hq)
      rw [hflt_eq rs fun r' hr' heq => hnr (heq ▸ hr')] at ih'
      exact (list_perm_filter_split_top (fun m => m.ρ == r) ms).trans
        (List.Perm.append (.refl _) ih')
  have hp1 : (muts.map InitMutLeaf.ℓ_pl).Perm
      (R.flatMap fun r => (muts.filter fun m => m.ρ == r).map InitMutLeaf.ℓ_pl) := by
    have h1 := (hsplit R muts hndR hmut_regs).map InitMutLeaf.ℓ_pl
    simpa [List.map_flatMap] using h1
  have hp2 : (R.flatMap fun r => (muts.filter fun m => m.ρ == r).map InitMutLeaf.ℓ_pl) =
      R.flatMap (fun r => (params.zip arg_llbcs).flatMap fun q => (llbcLoansAt r q.1.2 q.2).map Prod.fst) := by
    have go : ∀ rs : List RegionVar,
        (rs.flatMap fun r => (muts.filter fun m => m.ρ == r).map InitMutLeaf.ℓ_pl) =
        rs.flatMap (fun r => (params.zip arg_llbcs).flatMap fun q => (llbcLoansAt r q.1.2 q.2).map Prod.fst) := by
      intro rs; induction rs with
      | nil => rfl
      | cons r rs' ihr =>
        simp only [List.flatMap_cons]
        have h1 := congrArg (List.map Prod.fst) (hmut_llbc r)
        simp only [List.map_flatMap, List.map_map, Function.comp_def] at h1 ⊢
        rw [← h1, ihr]
    exact go R
  have hp3 : (R.flatMap fun r => (params.zip arg_llbcs).flatMap fun q => (llbcLoansAt r q.1.2 q.2).map Prod.fst).Perm
      ((params.zip arg_llbcs).flatMap fun q => R.flatMap fun r => (llbcLoansAt r q.1.2 q.2).map Prod.fst) := by
    have hswap : ∀ {α : Type _} (f g : α → List LLBC.Loan) (qs : List α),
        (qs.flatMap fun q => f q ++ g q).Perm (qs.flatMap f ++ qs.flatMap g) := by
      intro α f g qs
      induction qs with
      | nil => exact .nil
      | cons q qs' ihq =>
        simp only [List.flatMap_cons]
        have h4 : ∀ (a b c d : List LLBC.Loan),
            ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := fun a b c d => by
          simpa only [List.append_assoc] using
            List.Perm.append (.refl a) (List.perm_append_comm_assoc (l₁ := b) (l₂ := c) (l₃ := d))
        exact (List.Perm.append (.refl _) ihq).trans (h4 _ _ _ _)
    have go : ∀ (rs : List RegionVar) (qs : List ((Var × Ty) × LLBC.Val)),
        (rs.flatMap fun r => qs.flatMap fun q => (llbcLoansAt r q.1.2 q.2).map Prod.fst).Perm
          (qs.flatMap fun q => rs.flatMap fun r => (llbcLoansAt r q.1.2 q.2).map Prod.fst) := by
      intro rs qs
      induction rs with
      | nil => simp
      | cons r rs' ih =>
        simp only [List.flatMap_cons]
        exact (List.Perm.append (.refl _) ih).trans (hswap _ _ qs).symm
    exact go R (params.zip arg_llbcs)
  have hp4 : ((params.zip arg_llbcs).flatMap fun q => R.flatMap fun r => (llbcLoansAt r q.1.2 q.2).map Prod.fst).Perm
      ((params.zip arg_llbcs).flatMap fun q => llbcLoansAllDag R q.1.2 q.2) := by
    clear hnd_loans hp1 hp2 hp3 hmut_llbc hmut_regs
    induction (params.zip arg_llbcs) with
    | nil => exact .nil
    | cons q qs ih =>
      simp only [List.flatMap_cons]
      exact (regions_flatMap_llbcLoansAt_perm_dag' hndR).append ih
  rw [hp2] at hp1
  exact (hp1.trans (hp3.trans hp4)).nodup_iff.mpr hnd_loans

end DagTopPrelim

/-! ## Section 2: `finalSymDag_env_ret_extract` & Fraction Accounting -/

section DagEnvRetExtract

private theorem ownStateNested_unregister_bot_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} {x : LLBCSharp.Var} {τ : Ty}
    (hget : Ω (.var x) = some (.bot τ))
    (hu : Ω.UniqueLoanShr) :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnVarEntry γt L S S_sym ρ.vars bMap FracMap.empty FracMap.empty x (.bot τ) ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.erase (.var x)) ρ := by
  let Ω' := Ω.erase (.var x)
  have hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := fun ℓ =>
    LLBCSharp.State.findSharedLoanVal?_eq_of_erase_no_loanShr (hu ℓ)
      (fun w hw => by rw [hget] at hw; cases hw; rfl)
  have hcls : ∀ ℓ, Ω'.containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := fun ℓ => by
    refine ⟨?_, ?_⟩
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.erase_apply] at hg; split at hg
        · cases hg
        · exact Or.inl ⟨id', u', hg, hc⟩
      · exact Or.inr hA
    · rintro (⟨id', u', hg, hc⟩ | hA)
      · by_cases heq : id' = .var x
        · subst heq; rw [hget] at hg; cases hg; cases hc
        · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
      · exact Or.inr hA
  have hcbr : ∀ ℓ, Ω.containsBorrowShrRes ℓ → Ω'.containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · by_cases heq : id' = .var x
      · subst heq; rw [hget] at hg; cases hg; cases hc
      · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
    · exact Or.inr hA
  have hcl : ∀ ℓ, Ω.containsLoan ℓ → Ω'.containsLoan ℓ := by
    rintro ℓ (⟨id', u', hg, hc⟩ | hA)
    · by_cases heq : id' = .var x
      · subst heq; rw [hget] at hg; cases hg; cases hc
      · exact Or.inl ⟨id', u', by rw [LLBCSharp.State.erase_apply]; simp [beq_false_of_ne heq, hg], hc⟩
    · exact Or.inr hA
  have hsb_perm : (stateValSymBs Ω').Perm (stateValSymBs Ω) := by
    dsimp only [Ω', LLBCSharp.State.erase, stateValSymBs]
    have h1 := stateEnvSymBs_delete hget
    rw [show valAllSymBs (.bot τ) = [] from rfl, List.nil_append] at h1
    exact List.Perm.append_right _ h1.symm
  unfold OwnStateNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget).1 $$ Henv with ⟨Hx_id, Henv_del⟩
  irevert Hx_id; dsimp only [OwnIdEntry]; unfold OwnVarEntry; iintro ⟨%bi, %v_llbc, %hv, %hp_x, Hbi, Hv⟩
  icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows (v := .bot τ) rfl)).trans
    BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfb⟩
  icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr (v := .bot τ) rfl)).trans
    BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfl⟩
  have hfe : foldEnvFrac Ω.env fracsEnv = foldEnvFrac Ω'.env fracsEnv := by
    rw [foldEnvFrac_delete fracsEnv hget, hfb, FracMap.empty_add]; rfl
  have hfle : foldEnvFrac Ω.env loanFracsEnv = foldEnvFrac Ω'.env loanFracsEnv := by
    rw [foldEnvFrac_delete loanFracsEnv hget, hfl, FracMap.empty_add]; rfl
  have hft : FracMap.add f_pool (FracMap.add (foldEnvFrac Ω'.env fracsEnv) (foldAbsFrac Ω'.abs fracsAbsOut)) =
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)) := by
    rw [← hfe]; rfl
  isplitl [Hbi Hv]
  · iexists bi, v_llbc, hv
    isplitl []; · ipureintro; exact hp_x
    isplitl [Hbi]; · iexact Hbi
    · have hv_eq : OwnValLoanFrac (GF := GF) γt L S ρ.vars (fracsEnv (.var x)) (loanFracsEnv (.var x))
            (.bot τ) v_llbc hv S_sym ⊢
          OwnValLoanFrac γt L S ρ.vars FracMap.empty FracMap.empty (.bot τ) v_llbc hv S_sym := by
        rw [hfb, hfl]
      iapply hv_eq $$ Hv
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_perm.nodup_iff.mpr hsb_nd,
      fun σ hm => hsb_some σ (hsb_perm.subset hm), hproj_some, hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hcls ℓ).mp hc),
      fun ℓ ⟨id', u', hg, hc⟩ => ?_,
      fun ℓ A hA hc => by rw [hft]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ⟨hcbr ℓ (hqt ℓ q hq).1, fun hc => (hqt ℓ q hq).2.1 ((hcls ℓ).mp hc),
        by rw [hft]; exact (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => by rw [hft] at hs; exact hS ℓ hs,
      fun ℓ v_shr hf => hval ℓ v_shr ((hfind ℓ).symm.trans hf),
      hagree.congr_state (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ),
      fun ℓ ℓ_pl hLe => ?_,
      hS_ext, hdag⟩, hedges⟩
    · rw [hft, ← hfle]
      rw [LLBCSharp.State.erase_apply] at hg; split at hg
      · cases hg
      · exact hshr_e ℓ ⟨id', u', hg, hc⟩
    · obtain ⟨hcl₀, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨hcl ℓ hcl₀, fun hc => hnshr ((hcls ℓ).mp hc), ?_, heqL⟩
      rintro (⟨id', u', hg, hc⟩ | hA)
      · rw [LLBCSharp.State.erase_apply] at hg; split at hg
        · cases hg
        · exact hnmut (Or.inl ⟨id', u', hg, hc⟩)
      · exact hnmut (Or.inr hA)
  dsimp only [Ω', LLBCSharp.State.erase]
  isplitl [Henv_del]; · iexact Henv_del
  isplitl [Habs]; · iexact Habs
  isplitl [Hpool]; · iexact Hpool
  · dsimp only [Ω', LLBCSharp.State.set, LLBCSharp.State.erase] at hsb_perm
    iapply (symRawShrBagOf_perm hsb_perm).mpr; iexact Hsb

private theorem unregister_bot_vars_bMap_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {vars : List (Var × Ty)} {blocks : List PL.BlockId}
    (hlen : blocks.length = vars.length)
    (hnd : (vars.map Prod.fst).Nodup)
    (hget : ∀ p ∈ vars, Ω (.var p.1) = some (.bot p.2))
    (hb : ∀ k (hv : k < vars.length) (hb_k : k < blocks.length), bMap (vars[k]'hv).1 = some (blocks[k]'hb_k))
    (hu : Ω.UniqueLoanShr) :
    OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ vs_llbc,
        ⌜blocks.length = vs_llbc.length ∧ ∀ v ∈ vs_llbc, v.hasOuterLoan = Bool.false⌝ ∗
        ([∗list] q ∈ blocks.zip vs_llbc, (q.1 ↦var[γt] q.2)) ∗
        OwnStateNested γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (vars.foldl (fun acc p => acc.erase (.var p.1)) Ω) ρ := by
  induction vars generalizing Ω blocks with
  | nil =>
    cases blocks <;> simp at hlen
    simp only [List.zip_nil_left, List.foldl_nil]
    iintro Hst; iexists []; isplitl []; · ipureintro; exact ⟨rfl, by nofun⟩
    isplitl []; · (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
    · iexact Hst
  | cons p vs ih =>
    cases blocks with | nil => simp at hlen | cons bi bs =>
    rcases p with ⟨x, τ⟩
    obtain ⟨hx_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hget_vs : ∀ q ∈ vs, (Ω.erase (.var x)) (.var q.1) = some (.bot q.2) := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.erase_apply]; simp [beq_false_of_ne hne, hget q (.tail _ hq)]
    have hu' : (Ω.erase (.var x)).UniqueLoanShr := fun ℓ => (hu ℓ).of_erase (.var x)
    iintro Hst
    icases ownStateNested_unregister_bot_dag (hget (x, τ) (.head _)) hu $$ Hst with ⟨Hvar, Hst'⟩
    unfold OwnVarEntry OwnValLoanFrac
    icases Hvar with ⟨%bi', %v_llbc, %_, ⟨%hb₀, %_⟩, Hbi, %τ_llbc, %hv_eq, %_, %_, %_⟩
    have hbi_eq : bi' = bi := by
      have h0 := hb 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      exact Option.some.inj (hb₀.symm.trans h0)
    subst hbi_eq hv_eq
    icases (ih (Nat.succ.inj hlen) hnd_vs hget_vs
      (fun k hv hb_k => hb (k + 1) (Nat.succ_lt_succ hv) (Nat.succ_lt_succ hb_k)) hu') $$ Hst'
      with ⟨%vs_tl, ⟨%hlen_tl, %hloan_tl⟩, Hbs, Hst_fin⟩
    simp only [List.foldl_cons]
    iexists (LLBC.Val.bot τ_llbc :: vs_tl)
    isplitl []
    · ipureintro; exact ⟨congrArg Nat.succ hlen_tl,
        fun v hv => (List.mem_cons.mp hv).elim (fun h => by subst h; rfl) (hloan_tl v)⟩
    isplitl [Hbi Hbs]
    · simp only [List.zip_cons_cons]; iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hbi Hbs
    · iexact Hst_fin

private theorem entryBMap_props_dag {fd_sym : FunDecl} {paramBlocks localBlocks' : List PL.BlockId}
    {retBlock : PL.BlockId}
    (hnd : (fd_sym.retVar :: (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    (hb_len : paramBlocks.length = fd_sym.params.length)
    (hl_len : localBlocks'.length = fd_sym.locals.length) :
    let bMap := entryBMap fd_sym paramBlocks localBlocks' retBlock
    let vars := fd_sym.params ++ fd_sym.locals
    let blocks := paramBlocks ++ localBlocks'
    bMap fd_sym.retVar = some retBlock ∧
    ∀ k (hv : k < vars.length) (hb_k : k < blocks.length),
      bMap (vars[k]'hv).1 = some (blocks[k]'hb_k) := by
  intro bMap vars blocks
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnd
  have hfst_zip : ∀ {xs : List Var} {bs : List PL.BlockId}, bs.length = xs.length →
      (xs.zip bs).map Prod.fst = xs := by
    intro xs bs hl; induction xs generalizing bs with
    | nil => simp
    | cons y ys ih =>
      cases bs with
      | nil => simp at hl
      | cons b bs => simp only [List.zip_cons_cons, List.map_cons]; exact congrArg (y :: ·) (ih (Nat.succ.inj hl))
  have hlvb_get : ∀ {xs : List Var} {bs : List PL.BlockId}, xs.Nodup → bs.length = xs.length →
      ∀ k (hx : k < xs.length) (hb_k : k < bs.length), PL.lookupVarBlock (xs.zip bs) (xs[k]'hx) = some (bs[k]'hb_k) := by
    intro xs bs hnd_x hl; induction xs generalizing bs with
    | nil => intro k hk; cases hk
    | cons x xs ih =>
      cases bs with | nil => simp at hl | cons b bs =>
      obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd_x
      intro k hx hb_k; cases k with
      | zero => simp [PL.lookupVarBlock]
      | succ k =>
        simp only [List.getElem_cons_succ, List.zip_cons_cons, PL.lookupVarBlock, PL.Iris.lookupVarBlock]
        have hne : (xs[k]'(Nat.lt_of_succ_lt_succ hx) == x) = Bool.false :=
          beq_false_of_ne fun h => hx_not (h ▸ List.getElem_mem _)
        rw [hne]; exact ih hnd_xs (Nat.succ.inj hl) k _ _
  refine ⟨by simp [bMap, entryBMap], fun k hv hb_k => ?_⟩
  have hmem_k : (vars[k]'hv).1 ∈ fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst := by
    rw [← List.map_append]; exact List.mem_map.mpr ⟨vars[k]'hv, List.getElem_mem _, rfl⟩
  have hne_ret : ((vars[k]'hv).1 == fd_sym.retVar) = Bool.false :=
    beq_false_of_ne fun h => hr_not (h ▸ hmem_k)
  have hbind_app : ∀ (bm : Var → Option PL.BlockId) (qs₁ qs₂ : List (Var × PL.BlockId)) (x : Var),
      bindBMap (bindBMap bm qs₁) qs₂ x = bindBMap bm (qs₁ ++ qs₂) x := by
    intro bm qs₁ qs₂ x; induction qs₁ generalizing bm with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have hbind_lvb : ∀ {qs : List (Var × PL.BlockId)}, (qs.map Prod.fst).Nodup →
      ∀ (x : Var), bindBMap (fun _ => none) qs x = PL.lookupVarBlock qs x := by
    intro qs; induction qs with
    | nil => intro _ _; rfl
    | cons q qs ih =>
      intro hnd_q x
      obtain ⟨hx_n, hnd_tl⟩ := List.nodup_cons.mp hnd_q
      dsimp only [bindBMap, PL.lookupVarBlock, PL.Iris.lookupVarBlock]
      by_cases hx : x == q.1
      · have hxeq := beq_iff_eq.mp hx; subst hxeq
        simp only [beq_self_eq_true, ↓reduceIte]
        clear ih
        have go_none : ∀ (bm : Var → Option PL.BlockId) (rs : List (Var × PL.BlockId)),
            q.1 ∉ rs.map Prod.fst → bindBMap bm rs q.1 = bm q.1 := fun bm rs hx' => by
          induction rs generalizing bm with
          | nil => rfl
          | cons r rs ih_r =>
            simp only [List.map_cons, List.mem_cons, not_or] at hx'
            dsimp only [bindBMap]
            rw [ih_r (fun x' => if x' == r.1 then some r.2 else bm x') hx'.2]
            simp [hx'.1]
        exact (go_none (fun x' => if x' == q.1 then some q.2 else none) qs hx_n).trans (by simp)
      · have hne : x ≠ q.1 := fun h => hx (h ▸ beq_self_eq_true _)
        simp only [hx, Bool.false_eq_true, ↓reduceIte]
        have h_upd : ∀ (rs : List (Var × PL.BlockId)) (bm₁ bm₂ : Var → Option PL.BlockId) (w : Var),
            bm₁ w = bm₂ w → bindBMap bm₁ rs w = bindBMap bm₂ rs w := by
          intro rs; induction rs with
          | nil => intro bm₁ bm₂ w he; exact he
          | cons r rs ih_r =>
            intro bm₁ bm₂ w he; dsimp only [bindBMap]; apply ih_r
            by_cases hwr : w == r.1 <;> simp [hwr, he]
        rw [h_upd qs _ (fun _ => none) x (by simp [hx]), ih hnd_tl x]
  dsimp only [bMap, entryBMap]; rw [hne_ret]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hbind_app, ← List.zip_append (by simp [hb_len])]
  have hlen_all : blocks.length = (vars.map Prod.fst).length := by simp [vars, blocks, hb_len, hl_len]
  have hnd_zip : (((fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst).zip blocks).map Prod.fst).Nodup := by
    rw [hfst_zip (by simp [blocks, hb_len, hl_len])]; exact hnd_pl
  rw [hbind_lvb hnd_zip, ← List.map_append]
  have hget_map : (vars[k]'hv).1 = (vars.map Prod.fst)[k]'(by simp [hv]) := (List.getElem_map _).symm
  rw [hget_map]
  exact hlvb_get (by rwa [List.map_append]) hlen_all k _ hb_k

private theorem finalSymDag_foldl_erase_props {fd_sym : FunDecl}
    {Ω₁ : State} {v_out : Val}
    (hnodupVars : (fd_sym.retVar :: (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    {A_sig : List RegionAbs} (hΩ₁ : Ω₁ = fd_sym.finalSymState v_out A_sig) :
    let vars := fd_sym.params ++ fd_sym.locals
    let Ω_rem := vars.foldl (fun acc p => acc.erase (.var p.1)) Ω₁
    (∀ p ∈ vars, Ω₁ (.var p.1) = some (.bot p.2)) ∧
    Ω_rem (.var fd_sym.retVar) = some v_out ∧
    Ω_rem.abs = Ω₁.abs ∧
    (∀ fracsEnv : Ident → FracMap, foldEnvFrac Ω_rem.env fracsEnv = fracsEnv (.var fd_sym.retVar)) := by
  intro vars Ω_rem
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnodupVars
  have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
      (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
        if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
    intro qs Ω id; induction qs generalizing Ω with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
      by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
      · simp [hmem]
      · simp only [hmem, or_false]
        by_cases heq : id = .var q.1
        · subst heq; simp [State.erase_apply]
        · simp [heq, State.erase_apply, beq_false_of_ne heq]
  have habs_eq : Ω_rem.abs = Ω₁.abs := by
    have go : ∀ (qs : List (Var × Ty)) (Ω : State),
        (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω).abs = Ω.abs := fun qs Ω => by
      induction qs generalizing Ω with | nil => rfl | cons _ _ ih => exact ih _
    exact go vars Ω₁
  have hret_get : Ω₁ (.var fd_sym.retVar) = some v_out := by
    rw [hΩ₁]; dsimp only [FunDecl.finalSymState, State.pushAbsList]
    exact State.set_self _ _ _
  have hret_rem : Ω_rem (.var fd_sym.retVar) = some v_out := by
    rw [herase_list]
    have hnot : Ident.var fd_sym.retVar ∉ vars.map fun p => Ident.var p.1 := fun hm => by
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      injection heq with heq'
      exact hr_not (heq' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
    simp [hnot, hret_get]
  have hdom_all : ∀ p ∈ vars, Ω₁ (.var p.1) = some (.bot p.2) := by
    intro p hp
    have hne : Ident.var p.1 ≠ Ident.var fd_sym.retVar := fun h => by
      injection h with h'
      exact hr_not (h' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
    rw [hΩ₁]; dsimp only [FunDecl.finalSymState, State.pushAbsList]
    change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set (.var fd_sym.retVar) v_out) (.var p.1) =
      some (.bot p.2)
    rw [State.set_ne _ v_out hne]
    rw [List.nodup_append] at hnd_pl
    rcases List.mem_append.mp hp with hp_p | hp_l
    · have hnot_l : ∀ q ∈ fd_sym.locals, Ident.var p.1 ≠ .var q.1 := fun q hq h =>
        hnd_pl.2.2 p.1 (List.mem_map.mpr ⟨p, hp_p, rfl⟩) q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) (by injection h)
      rw [State.bindBotVars_apply_of_not_mem _ _ hnot_l]
      exact State.bindBotVars_apply_mem _ _ hnd_pl.1 hp_p
    · exact State.bindBotVars_apply_mem _ _ hnd_pl.2.1 hp_l
  have hfold_env : ∀ fracsEnv : Ident → FracMap, foldEnvFrac Ω_rem.env fracsEnv = fracsEnv (.var fd_sym.retVar) := by
    intro fracsEnv
    have hsupp_eq : ∀ id, id ≠ .var fd_sym.retVar → Ω_rem id = none := fun id hne => by
      rw [herase_list]
      by_cases hm : id ∈ vars.map fun p => Ident.var p.1
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        rw [hΩ₁]; dsimp only [FunDecl.finalSymState, State.pushAbsList]
        change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set (.var fd_sym.retVar) v_out) id = none
        rw [State.set_ne _ v_out hne]
        cases id with
        | unnamed _ =>
          rw [State.bindBotVars_apply_of_not_mem _ _ (by nofun),
            State.bindBotVars_apply_of_not_mem _ _ (by nofun)]; rfl
        | var y =>
          have hy_not : y ∉ vars.map Prod.fst := fun hy => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
            exact hm (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hnot_l : ∀ q ∈ fd_sym.locals, Ident.var y ≠ .var q.1 := fun q hq h =>
            hy_not (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, (by injection h : y = q.1).symm⟩)
          have hnot_p : ∀ q ∈ fd_sym.params, Ident.var y ≠ .var q.1 := fun q hq h =>
            hy_not (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, (by injection h : y = q.1).symm⟩)
          rw [State.bindBotVars_apply_of_not_mem _ _ hnot_l,
            State.bindBotVars_apply_of_not_mem _ _ hnot_p]; rfl
    have hdel := foldEnvFrac_delete (env := Ω_rem.env) fracsEnv hret_rem
    have hnil_env : ∀ ℓ, foldEnvFrac (Ω_rem.erase (.var fd_sym.retVar)).env fracsEnv ℓ = none := by
      intro ℓ
      refine foldEnvFrac_eq_none_of_forall fun id v h => ?_
      change (Ω_rem.erase (.var fd_sym.retVar)) id = some v at h
      rw [State.erase_apply] at h
      split at h
      · cases h
      · next hne =>
        have : Ω_rem id = none := hsupp_eq id (fun heq => hne (by simp [heq]))
        rw [this] at h; cases h
    funext ℓ
    rw [hdel]
    change optQpAdd (fracsEnv (.var fd_sym.retVar) ℓ)
      (foldEnvFrac (Ω_rem.erase (.var fd_sym.retVar)).env fracsEnv ℓ) = fracsEnv (.var fd_sym.retVar) ℓ
    rw [hnil_env ℓ]
    cases fracsEnv (.var fd_sym.retVar) ℓ <;> rfl
  exact ⟨hdom_all, hret_rem, habs_eq, hfold_env⟩

private theorem ownAbsListNested_extract_fout_dom_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInsOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInsOf : AbsId → List (AbsId × IProp GF)}
    (abs : List RegionAbs) :
    OwnAbsListNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ∗
      ⌜∀ A ∈ abs, ∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ⌝ := by
  unfold OwnAbsListNested
  induction abs with
  | nil =>
    iintro H; isplitl [H]; · iexact H
    · ipureintro; nofun
  | cons A as_tl ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Ha, Htl⟩
    have hA_dom : OwnAbsEntryNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOutsOf A.absId) (extraInsOf A.absId) (extraShrOutsOf A.absId) (extraShrInsOf A.absId) ⊢
        OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
          (extraOutsOf A.absId) (extraInsOf A.absId) (extraShrOutsOf A.absId) (extraShrInsOf A.absId) ∗
        ⌜∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ⌝ := by
      refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
      unfold OwnAbsEntryNested InterpAbsNested
      iintro ⟨_, %_, %_, %_, %_, %_, %_, _, _, _, _, _, %hf, _⟩; ipureintro; exact hf
    icases hA_dom $$ Ha with ⟨Ha, %hf₀⟩
    icases ih $$ Htl with ⟨Htl, %hf_tl⟩
    isplitl [Ha Htl]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Ha Htl
    · ipureintro; intro B hB; exact (List.mem_cons.mp hB).elim (fun h => h ▸ hf₀) (hf_tl B)

theorem finalSymDag_absFrac_values
    {A_out_ret_main : RegionVar → List Val × List AbsProj} {A_out_ret_pipe : RegionVar → List AbsProj}
    {A_ext : RegionVar → List Val × List AbsProj}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {retTy : Ty}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {f_bor_ret f_loan_ret : FracMap} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List FnRetSymBLeafDag}
    (hb_ret : RetProjBundleDag L S S_sym retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      f_bor_ret f_loan_ret shrRets muts_ret shrs_ret symBs_ret)
    {paramShrs : List (List InitShrLeaf)} (hshrs_ext_nd : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
      (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
      (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)))
    {absIds : List AbsId} {regions : List RegionVar} {fracsAbsOut : AbsId → FracMap}
    (hlen : absIds.length = regions.length) (hnd_abs : absIds.Nodup) (hnd_reg : regions.Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    {A_sig : List RegionAbs} (hA_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hfout_dom : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hB_shape : ∀ B ∈ A_sig,
      (∃ id_b r_b, (id_b, r_b) ∈ absIds.zip regions ∧ B.absId = id_b ∧
        ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
          ∃ w ∈ (A_out_ret_main r_b).1 ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
      (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false))
    (hmain_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip regions → ∃ A ∈ A_sig, A.absId = id_r) :
    (∀ e_r ∈ shrs_ret, foldAbsFrac A_sig fracsAbsOut e_r.ℓ_ret = none) ∧
    (∀ e_i ∈ paramShrs.flatten, retShrFold shrs_ret e_i.ℓ_ext = none) ∧
    (∀ id_r r, (id_r, r) ∈ absIds.zip regions → ∀ e_i ∈ paramShrs.flatten, e_i.ρ = r →
      foldAbsFrac A_sig fracsAbsOut e_i.ℓ_ext = fracsAbsOut id_r e_i.ℓ_ext) := by
  have hnone_of : ∀ {As : List RegionAbs} {ℓ : Loan},
      (∀ B ∈ As, fracsAbsOut B.absId ℓ = none) → foldAbsFrac As fracsAbsOut ℓ = none := by
    intro As ℓ hall; induction As with
    | nil => rfl
    | cons B Bs ih =>
      simp [foldAbsFrac_cons, FracMap.add_apply, hall B (.head _),
        ih (fun C hC => hall C (.tail _ hC)), optQpAdd]
  have hzip_inj_r : ∀ {xs : List AbsId} {ys : List RegionVar},
      xs.length = ys.length → xs.Nodup → ys.Nodup →
      ∀ {id₁ id₂ : AbsId} {r : RegionVar}, (id₁, r) ∈ xs.zip ys → (id₂, r) ∈ xs.zip ys → id₁ = id₂ := by
    intro xs ys; induction ys generalizing xs with
    | nil => intro _ _ _ _ _ _ h₁; simp at h₁
    | cons r₀ rs ih =>
      intro hl hnd_x hnd_y id₁ id₂ r h₁ h₂
      cases xs with | nil => simp at hl | cons a₀ as_tl =>
      obtain ⟨hr_not, hnd_rs⟩ := List.nodup_cons.mp hnd_y
      obtain ⟨_, hnd_as⟩ := List.nodup_cons.mp hnd_x
      rcases List.mem_cons.mp h₁ with h₁_eq | h₁_tl <;> rcases List.mem_cons.mp h₂ with h₂_eq | h₂_tl
      · cases h₁_eq; cases h₂_eq; rfl
      · cases h₁_eq; exact absurd (List.of_mem_zip h₂_tl).2 hr_not
      · cases h₂_eq; exact absurd (List.of_mem_zip h₁_tl).2 hr_not
      · exact ih (Nat.succ.inj hl) hnd_as hnd_rs h₁_tl h₂_tl
  have hfold_unique : ∀ {As : List RegionAbs} {A : RegionAbs} {ℓ : Loan},
      (As.map RegionAbs.absId).Nodup → A ∈ As →
      (∀ B ∈ As, B.absId ≠ A.absId → fracsAbsOut B.absId ℓ = none) →
      foldAbsFrac As fracsAbsOut ℓ = fracsAbsOut A.absId ℓ := by
    intro As A ℓ hnd_as hA hall; induction As with
    | nil => cases hA
    | cons B Bs ih =>
      obtain ⟨hB_not, hnd_bs⟩ := List.nodup_cons.mp hnd_as
      simp only [foldAbsFrac_cons, FracMap.add_apply]
      rcases List.mem_cons.mp hA with rfl | htl
      · rw [hnone_of fun C hC => hall C (.tail _ hC) fun heq => hB_not (heq ▸ List.mem_map_of_mem hC)]
        cases fracsAbsOut A.absId ℓ <;> rfl
      · have hne : B.absId ≠ A.absId := fun heq => hB_not (heq ▸ List.mem_map_of_mem htl)
        rw [hall B (.head _) hne, ih hnd_bs htl (fun C hC => hall C (.tail _ hC))]
        cases fracsAbsOut A.absId ℓ <;> rfl
  have hno_ret_cbr : ∀ r_b w ℓ, w ∈ (A_out_ret_main r_b).1 → w.containsTopBorrowShrRes ℓ = Bool.false := by
    intro r_b w ℓ hw
    rcases (hb_ret.out_mem r_b w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simp [Val.containsTopBorrowShrRes]
  refine ⟨fun e_r her => hnone_of fun B hB => ?_, fun e_i hei => ?_, fun id_r r hz e_i hei hr_eq => ?_⟩
  · have hdom := hfout_dom B hB e_r.ℓ_ret
    have hnb : B.containsTopBorrowShrRes e_r.ℓ_ret = Bool.false := by
      rcases hB_shape B hB with ⟨id_b, r_b, _, _, hB_cbr⟩ | hno
      · refine Bool.eq_false_iff.mpr fun hc => ?_
        obtain ⟨w, hw, hwc⟩ := hB_cbr e_r.ℓ_ret hc
        rcases List.mem_append.mp hw with hwo | hwe
        · rw [hno_ret_cbr r_b w e_r.ℓ_ret hwo] at hwc; cases hwc
        · rcases hext_shr_mem r_b w hwe with ⟨ei, hei, _, rfl⟩ | ⟨_, _, rfl⟩
          · simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at hwc
            exact hdisj_ri e_r her ei hei hwc.symm
          · simp [Val.containsTopBorrowShrRes] at hwc
      · exact hno e_r.ℓ_ret
    rw [hnb] at hdom; cases h : fracsAbsOut B.absId e_r.ℓ_ret <;> simp_all
  · rw [retShrFold_apply hb_ret.shrs_nodup]
    have hnf : shrs_ret.find? (fun e => e.ℓ_ret == e_i.ℓ_ext) = none :=
      List.find?_eq_none.mpr fun er her hc => hdisj_ri er her e_i hei (beq_iff_eq.mp hc)
    simp [hnf]
  · obtain ⟨A_r, hAr_mem, hAr_id⟩ := hmain_mem id_r r hz
    rw [← hAr_id]
    refine hfold_unique hA_nd hAr_mem fun B hB_m hB_ne => ?_
    have hdom := hfout_dom B hB_m e_i.ℓ_ext
    have hnb : B.containsTopBorrowShrRes e_i.ℓ_ext = Bool.false := by
      rcases hB_shape B hB_m with ⟨id_b, r_b, hzb, hB_id, hB_cbr⟩ | hno
      · refine Bool.eq_false_iff.mpr fun hc => ?_
        obtain ⟨w, hw, hwc⟩ := hB_cbr e_i.ℓ_ext hc
        rcases List.mem_append.mp hw with hwo | hwe
        · rw [hno_ret_cbr r_b w e_i.ℓ_ext hwo] at hwc; cases hwc
        · rcases hext_shr_mem r_b w hwe with ⟨e', he', hr', rfl⟩ | ⟨_, _, rfl⟩
          · simp only [Val.containsTopBorrowShrRes, beq_iff_eq] at hwc
            have h1 := list_find?_unique_key InitShrLeaf.ℓ_ext hshrs_ext_nd he'
            rw [hwc, list_find?_unique_key InitShrLeaf.ℓ_ext hshrs_ext_nd hei] at h1
            have hrb : r_b = r := hr'.symm.trans ((Option.some.inj h1) ▸ hr_eq)
            subst hrb
            have hid_eq : id_b = id_r := hzip_inj_r hlen hnd_abs hnd_reg hzb hz
            exact hB_ne (hB_id.trans (hid_eq.trans hAr_id.symm))
          · simp [Val.containsTopBorrowShrRes] at hwc
      · exact hno e_i.ℓ_ext
    rw [hnb] at hdom; cases h : fracsAbsOut B.absId e_i.ℓ_ext <;> simp_all

theorem finalSymDag_env_ret_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd : SafeFunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj}
    {Ω₀ Ω' : State} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {A_sig : List RegionAbs}
    (hnodupVars : (fd.toSymbolicFunDecl.retVar ::
      (fd.toSymbolicFunDecl.params.map Prod.fst ++ fd.toSymbolicFunDecl.locals.map Prod.fst)).Nodup)
    (_hfinal : FinalSymDag fd.toSymbolicFunDecl absIds A_ext Ω₀ Ω'
      (fd.toSymbolicFunDecl.finalSymState v_out A_sig))
    (hret_out : ProjOutputDag Ω' fd.toSymbolicFunDecl.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {symBs : List InitSymBLeafDag}
    (hsymBs_ext_nd : ((symBs.filter InitSymBLeafDag.isOwned).map InitSymBLeafDag.σ_ext).Nodup)
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.decl.params.length)
    (hl_loc_len : localBlocks'.length = fd.decl.locals.length)
    {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (hrwf₁ : NestedReorgBaseWF (fd.toSymbolicFunDecl.finalSymState v_out A_sig) ρ₁) :
    let fd_sym := fd.toSymbolicFunDecl
    let Ω₁_st := fd_sym.finalSymState v_out A_sig
    OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E
      (entryBMap fd_sym paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx₁ Ω₁_st ρ₁
      (initExtSymCtxDag symBs) ⊢
      LLBC.Iris.LUpd γt E iprop(
        ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
            (fracsAbsReq fracsAbsOut : AbsId → FracMap) (f_pool : FracMap) (ls_pool : List Loan)
            (edges : List (HandoffEdge GF))
            (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts_ret : List RetMutLeaf) (shrs_ret : List RetShrLeaf)
            (symBs_ret : List FnRetSymBLeafDag),
          ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
            (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) ∧
            RetProjBundleDag L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
              (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret ∧
            ls_pool.Nodup ∧
            (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
              optQpLe (fracsAbsReq A.absId ℓ)
                (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)))) ∧
            (∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
              Ω₁_st.containsBorrowShrRes ℓ ∧ ¬ Ω₁_st.containsLoanShr ℓ ∧
                optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q) ∧
            (∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl) ∧
            (∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us) ∧
            HandoffEdgesWF Ω₁_st edges ∧
            (∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
            (if fd_sym.retTy == .unit then hv_ret = .lit .unit
              else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret) ∧
            (∀ r hvs,
              (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
                llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = []) →
              hvs.length =
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
              (concreteProjMut (GF := GF) γt r
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
                absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)) ∧
            (∀ r,
              (rawShrTokBag (GF := GF) γt
                  (shrTokAt r (symBs_ret.flatMap FnRetSymBLeafDag.shrRets)) ∗
                concreteProjShr γt r
                  (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++
                    llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
                absProjShrInputs γt S_sym (A_out_ret_main r).2)) ∧
            (∀ P ∈ A_sig,
              (ctx₁.consumers P.absId).Nodup ∧
              (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
              (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
              ctx₁.consumers P.absId = P.consumers) ∧
            (∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
              ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))⌝ ∗
          PL.Iris.ownBlocks bvs ∗ (retBlock ↦var[γt] v_ret_llbc) ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool ls_pool ∗
          OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
            (edgesExtraOuts edges) (edgesExtraIns edges)
            (edgesExtraShrOuts edges) (edgesExtraShrIns edges)) := by
  intro fd_sym Ω₁_st
  have hb_len_s : paramBlocks.length = fd_sym.params.length := by
    simpa [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl] using hb_len
  have hl_loc_s : localBlocks'.length = fd_sym.locals.length := by
    simpa [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl] using hl_loc_len
  have hlen_pl_blk : (paramBlocks ++ localBlocks').length = (fd_sym.params ++ fd_sym.locals).length := by
    simp [hb_len_s, hl_loc_s]
  have hnd_pl : ((fd_sym.params ++ fd_sym.locals).map Prod.fst).Nodup := by
    rw [List.map_append]; exact (List.nodup_cons.mp hnodupVars).2
  obtain ⟨hb_ret_blk, hb_vars⟩ := entryBMap_props_dag hnodupVars hb_len_s hl_loc_s
  obtain ⟨hget_vars, hret_rem, habs_rem, hfe_rem⟩ :=
    finalSymDag_foldl_erase_props hnodupVars rfl
  have hret_isBot : v_out.isBot = Bool.false := by
    have go : ∀ {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj}
        {P : RegionVar → List AbsProj}, ProjOutputDag Ω τ v A P → v.isBot = Bool.false := by
      intro Ω τ v A P h; induction h with
      | symbolic _ _ => rfl
      | shared _ _ _ _ _ => rfl
      | sharedUnfold _ _ _ _ _ _ => rfl
      | «mut» _ _ _ => rfl
      | symProj _ _ _ _ _ => rfl
      | refMutNested _ _ _ _ _ _ => rfl
      | pair _ _ _ _ => rfl
    exact go hret_out
  unfold OwnStateNestedBaseFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin, Hst₁⟩
  have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real := fun b hb_m hb_own =>
    (hpin b.σ_ext b.real (initExtSymCtxDag_apply_of_mem hsymBs_ext_nd hb_m hb_own)).2.2.2
  have hextr_val : OwnStateNested (GF := GF) (Eff := Eff) γt E L S S_sym uMap
      (entryBMap fd_sym paramBlocks localBlocks' retBlock) ctx₁ fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool (shrExtFullFold paramShrs.flatten) ls_pool
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ⊢
    OwnStateNested γt E L S S_sym uMap
      (entryBMap fd_sym paramBlocks localBlocks' retBlock) ctx₁ fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool (shrExtFullFold paramShrs.flatten) ls_pool
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) Ω₁_st ρ₁ ∗
    ⌜∀ ℓ v_shr, Ω₁_st.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ₁.vars v_shr u_pl hv_s S_sym⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    unfold OwnStateNested
    iintro ⟨%_, ⟨⟨_, _, _, _, _, _, _, _, _, _, _, %hv, _, _, _, _⟩, %_⟩, _, _, _, _⟩
    ipureintro; intro ℓ v_shr hf; obtain ⟨u_pl, hv_s, hS, _, hvm⟩ := hv ℓ v_shr hf; exact ⟨u_pl, hv_s, hS, hvm⟩
  icases hextr_val $$ Hst₁ with ⟨Hst₁, %hval₁⟩
  icases unregister_bot_vars_bMap_dag hlen_pl_blk hnd_pl hget_vars hb_vars hrwf₁.uniqueLoanShr $$ Hst₁
    with ⟨%vs_llbc, ⟨%hlen_vs, %hloan_vs⟩, Hbvars, Hst_rem⟩
  unfold OwnStateNested
  icases Hst_rem with ⟨%edges, ⟨⟨_, _, _, %hprojs_shr, %hls_nd, %hcov_pool, %hf_pool_pos, _, %hshr_a, %hqt, _, _, _, %hL_ext, %hS_ext_map, %hdag_rem⟩,
      %hedges⟩, Henv_rem, Habs_rem, Hpool, Hsb_rem⟩
  imod (LLBCSharp.IrisWP.llbcThread_unregister_blocks (paramBlocks ++ localBlocks') vs_llbc hlen_vs hloan_vs) $$
    Hbvars with ⟨%bvs, %hbvs_fst, Hbvs, _⟩
  icases (BI.BigSepM.bigSepM_delete (M := StateF) hret_rem).1 $$ Henv_rem with ⟨Hret_id, _⟩
  dsimp only [OwnIdEntry]; unfold OwnVarEntry
  icases Hret_id with ⟨%bi_r, %v_ret_llbc, %hv_ret, ⟨%hbi_r, %hρ_ret_fn⟩, Hret_pt, Hv_ret⟩
  have hbi_eq : bi_r = retBlock := Option.some.inj (hbi_r.symm.trans hb_ret_blk)
  subst hbi_eq
  have hshr_val : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ₁.vars v u_pl hv_s S_sym := by
    intro r ℓ v hm
    obtain ⟨A_r, hA_mem, hw_mem⟩ := hA_ret_mem r ℓ v hm
    obtain ⟨j, hj, hw_eq⟩ := List.getElem_of_mem hw_mem
    have hA_mem' : A_r ∈ Ω₁_st.abs := by rw [FunDecl.finalSymState_abs]; exact hA_mem
    have hlook : Ω₁_st.lookup (.abs A_r.absId j) = some (.loanShr ℓ v) := by
      have hfa : Ω₁_st.findAbs? A_r.absId = some A_r :=
        list_find?_unique_key RegionAbs.absId hrwf₁.wf.allUniqueAbs hA_mem'
      unfold State.lookup; rw [hfa]; exact List.getElem?_eq_some_iff.mpr ⟨hj, hw_eq⟩
    exact hval₁ ℓ _ (State.findSharedLoanVal?_of_lookup_loanShr (hrwf₁.uniqueLoanShr ℓ) hlook
      (hrwf₁.wf.allUniqueAbs.uniqueAbsIn _))
  have hpool_pos_ret : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 → optFracIsPos (f_pool ℓ) := by
    intro r ℓ v hm
    obtain ⟨A_r, hA_mem, hw_mem⟩ := hA_ret_mem r ℓ v hm
    exact hf_pool_pos ℓ (.inr ⟨A_r, by rw [habs_rem, FunDecl.finalSymState_abs]; exact hA_mem,
      List.any_eq_true.mpr ⟨.loanShr ℓ v, hw_mem, by simp [Val.containsLoanShr]⟩⟩)
  ihave Hsb_ret := symRawShrBagOf_split_var hret_rem $$ Hsb_rem
  icases retProjOutputDag_extract hret_out hshr_val hls_nd hcov_pool hpool_pos_ret $$ [Hv_ret Hsb_ret Hpool]
    with ⟨%shrRets, %muts_ret, %shrs_ret, %symBs_ret, %f_pool',
      ⟨%hb_ret, %hf_eq', %hf_cov', %_⟩, Hraw_ret, Hpool', ⟨%hret_mut, %hret_shr⟩⟩
  · iframe Hv_ret Hsb_ret Hpool
  have hb_ret' : RetProjBundleDag L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret := by
    rw [← hb_ret.f_bor_eq, ← hb_ret.f_loan_empty]; exact hb_ret
  have hedges' : HandoffEdgesWF Ω₁_st edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    rw [habs_rem] at hP hC
    exact ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩
  rw [habs_rem, FunDecl.finalSymState_abs] at hshr_a
  irevert Habs_rem; rw [habs_rem, FunDecl.finalSymState_abs]; iintro Habs_rem
  icases ownAbsListNested_extract_fout_dom_dag A_sig $$ Habs_rem with ⟨Habs_rem, %hfout_dom⟩
  have hft_eq : ∀ ℓ,
      FracMap.add f_pool (FracMap.add
        (foldEnvFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).env) fracsEnv)
        (foldAbsFrac (((fd_sym.params ++ fd_sym.locals).foldl (fun acc p => acc.erase (.var p.1)) Ω₁_st).abs) fracsAbsOut)) ℓ =
      optQpAdd (f_pool' ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) := fun ℓ => by
    have hsum : FracMap.add f_pool (FracMap.add (retShrEnvFold shrs_ret) (foldAbsFrac A_sig fracsAbsOut)) =
        FracMap.add f_pool' (FracMap.add (retShrFold shrs_ret) (foldAbsFrac A_sig fracsAbsOut)) := by
      rw [hf_eq', FracMap.add_comm (retShrPoolFold shrs_ret) f_pool', FracMap.add_assoc,
        ← FracMap.add_assoc (retShrPoolFold shrs_ret),
        FracMap.add_comm (retShrPoolFold shrs_ret) (retShrEnvFold shrs_ret),
        retShrEnvFold_add_retShrPoolFold shrs_ret]
    rw [hfe_rem fracsEnv, hb_ret.f_bor_eq, habs_rem, FunDecl.finalSymState_abs]
    exact congrArg (fun m => m ℓ) hsum
  have hret_cond : if fd_sym.retTy == .unit then hv_ret = .lit .unit
      else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret := by
    by_cases hu : fd_sym.retTy == .unit
    · have htm := hb_ret.ty_match; rw [beq_iff_eq.mp hu] at htm
      cases htm with | plain _ hp => cases hp; simp [hu]
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]; exact hρ_ret_fn hret_isBot
  have hqt_orig : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      Ω₁_st.containsBorrowShrRes ℓ ∧ ¬ Ω₁_st.containsLoanShr ℓ := fun ℓ q hq => by
    obtain ⟨h1, h2, _⟩ := hqt ℓ q hq
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨id', u', hg, hc⟩ | hA
      · have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
            (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
              if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
          intro qs Ω id; induction qs generalizing Ω with
          | nil => simp
          | cons q qs ih =>
            simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
            by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
            · simp [hmem]
            · simp only [hmem, _root_.or_false]
              by_cases heq : id = .var q.1
              · subst heq; simp [State.erase_apply]
              · simp [heq, State.erase_apply, beq_false_of_ne heq]
        rw [herase_list] at hg; split at hg
        · cases hg
        · exact .inl ⟨id', u', hg, hc⟩
      · rw [habs_rem] at hA; exact .inr hA
    · intro hc; apply h2
      rcases hc with ⟨id', u', hg, hcu⟩ | hA
      · have herase_list : ∀ (qs : List (Var × Ty)) (Ω : State) (id : Ident),
            (qs.foldl (fun acc p => acc.erase (.var p.1)) Ω) id =
              if id ∈ (qs.map fun p => Ident.var p.1) then none else Ω id := by
          intro qs Ω id; induction qs generalizing Ω with
          | nil => simp
          | cons q qs ih =>
            simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]
            by_cases hmem : id ∈ qs.map fun p => Ident.var p.1
            · simp [hmem]
            · simp only [hmem, _root_.or_false]
              by_cases heq : id = .var q.1
              · subst heq; simp [State.erase_apply]
              · simp [heq, State.erase_apply, beq_false_of_ne heq]
        by_cases hm : id' ∈ (fd_sym.params ++ fd_sym.locals).map fun p => Ident.var p.1
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          rw [hget_vars p hp] at hg; cases hg; cases hcu
        · exact .inl ⟨id', u', by rw [herase_list]; simp only [hm, ↓reduceIte]; exact hg, hcu⟩
      · rw [← habs_rem] at hA; exact .inr hA
  iapply LLBC.Iris.LUpd_intro
  iexists bvs, v_ret_llbc, hv_ret, L, S, S_sym, fracsAbsReq, fracsAbsOut, f_pool', ls_pool, edges,
    shrRets, muts_ret, shrs_ret, symBs_ret
  isplitl []
  · ipureintro
    refine ⟨hbvs_fst, hS_ext, hb_ret', hls_nd, hf_cov', ?_, ?_,
      fun ℓ ℓ_pl hLe => (hL_ext ℓ ℓ_pl hLe).2.2.2,
      fun ℓ us hSe => (hS_ext_map ℓ us hSe).2,
      hedges',
      hfout_dom, hret_cond, hret_mut, hret_shr,
      (by rw [habs_rem, FunDecl.finalSymState_abs] at hdag_rem; exact hdag_rem),
      fun A hA => hprojs_shr A (by rw [habs_rem, FunDecl.finalSymState_abs]; exact hA)⟩
    · intro ℓ A hA hc
      have hle := hshr_a ℓ A (by simpa [habs_rem, FunDecl.finalSymState_abs] using hA) hc
      have hft := hft_eq ℓ
      dsimp only [FracMap.add, Ω₁_st] at hft hle
      rw [habs_rem, FunDecl.finalSymState_abs] at hft
      rw [← hft]; exact hle
    · intro ℓ q hq
      obtain ⟨_, _, h3⟩ := hqt ℓ q hq
      have hft := hft_eq ℓ
      dsimp only [FracMap.add, Ω₁_st] at hft h3
      rw [hft] at h3
      exact ⟨(hqt_orig ℓ q hq).1, (hqt_orig ℓ q hq).2, h3⟩
  iframe Hbvs Hret_pt Hraw_ret Hpool' Habs_rem

end DagEnvRetExtract


/-! ## Section 3: Stage 2b Region Extraction (`mkDag_regions_extract`) & Exit Assembly -/

section DagRegionsHelpers

private theorem projOutputDag_val_no_loanShr {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P →
      (∀ ℓ', v.containsLoanShr ℓ' = Bool.false) ∧
      (∀ r ℓ v_in, .loanShr ℓ v_in ∈ (A r).1 → ∀ ℓ', v_in.containsLoanShr ℓ' = Bool.false)
  | _, _, _, _, .symbolic _ _ => ⟨fun _ => rfl, fun _ _ _ hm => by cases hm⟩
  | _, _, _, _, .pair h₀ h₁ _ =>
    let ih₀ := projOutputDag_val_no_loanShr h₀
    let ih₁ := projOutputDag_val_no_loanShr h₁
    ⟨fun ℓ' => by simp [Val.containsLoanShr, ih₀.1 ℓ', ih₁.1 ℓ'],
     fun r ℓ v_in hm ℓ' => (List.mem_append.mp hm).elim (ih₀.2 r ℓ v_in · ℓ') (ih₁.2 r ℓ v_in · ℓ')⟩
  | _, _, _, _, .shared (ρ := ρ) (σ := σ) (τ := τ) _ _ _ _ _ =>
    ⟨fun _ => rfl, fun r ℓ v_in hm ℓ' => by
      dsimp only at hm
      by_cases hr : r == ρ <;> simp [hr] at hm
      rcases hm with ⟨_, rfl⟩
      dsimp only [Val.mkSym]; split <;> rfl⟩
  | _, _, _, _, .sharedUnfold (ρ := ρ) _ _ _ hinner _ =>
    let ih := projOutputDag_val_no_loanShr hinner
    ⟨fun _ => rfl, fun r ℓ v_in hm ℓ' => by
      dsimp only at hm
      rcases List.mem_append.mp hm with hm0 | hm1
      · by_cases hr : r == ρ <;> simp [hr] at hm0
        rcases hm0 with ⟨_, rfl⟩
        exact ih.1 ℓ'
      · exact ih.2 r ℓ v_in hm1 ℓ'⟩
  | _, _, _, _, .«mut» (ρ := ρ) _ _ _ =>
    ⟨fun _ => rfl, fun r ℓ v_in hm => by
      dsimp only at hm; by_cases hr : r == ρ <;> simp [hr] at hm⟩
  | _, _, _, _, .refMutNested (ρ' := ρ') _ _ _ _ _ _ =>
    ⟨fun _ => rfl, fun r ℓ v_in hm => by
      dsimp only at hm; by_cases hr : r == ρ' <;> simp [hr] at hm⟩
  | _, _, _, _, .symProj _ _ _ _ _ =>
    ⟨fun _ => rfl, fun r ℓ v_in hm => by
      dsimp only at hm; split at hm <;> simp at hm⟩

private theorem projOutputDag_mem_loanShr_noInner {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDag Ω τ v A P) :
    ∀ r ℓ v_in, .loanShr ℓ v_in ∈ (A r).1 → ∀ ℓ', v_in.containsLoanShr ℓ' = Bool.false :=
  (projOutputDag_val_no_loanShr h).2

theorem llbcDagAdtShrSlotsAt_eq_nil_of_not_inner
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty} {r : RegionVar}
    (hr_reg : r ∈ regions) (hr_nni : r ∉ nestedInnerRegionsDagOf regions paramTys retTy) :
    (∀ τ ∈ paramTys, ∀ v, llbcDagAdtShrSlotsAt r τ v = []) ∧
    (∀ v, llbcDagAdtShrSlotsAt r retTy v = []) := by
  have go_ty : ∀ (τ : Ty), (∀ ρ_in ∈ τ.collectNestedOuterRegionsDag r, False) →
      ∀ v, llbcDagAdtShrSlotsAt r τ v = [] := by
    intro τ hno v
    induction τ generalizing v with
    | pair τ₀ τ₁ ih₀ ih₁ =>
      cases v with
      | pair v₀ v₁ =>
        simp only [llbcDagAdtShrSlotsAt, List.append_eq_nil_iff]
        exact ⟨ih₀ (fun ρ hρ => hno ρ (by simp [Ty.collectNestedOuterRegionsDag, hρ])) v₀,
          ih₁ (fun ρ hρ => hno ρ (by simp [Ty.collectNestedOuterRegionsDag, hρ])) v₁⟩
      | _ => rfl
    | refMut ρ' τ_in =>
      cases v with
      | borrowMut _ _ =>
        dsimp only [llbcDagAdtShrSlotsAt]
        by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
        · exfalso
          simp only [Bool.and_eq_true] at hc
          exact hno ρ' (by simp [Ty.collectNestedOuterRegionsDag, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2])
        · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.false :=
            Bool.eq_false_iff.mpr hc
          simp [hcf]
      | _ => rfl
    | _ => cases v <;> rfl
  have hno_outer : outerRegionsOfInnerDagTys paramTys retTy r = [] := by
    cases hne : outerRegionsOfInnerDagTys paramTys retTy r with
    | nil => rfl
    | cons x xs =>
      exfalso; apply hr_nni
      dsimp only [nestedInnerRegionsDagOf]
      refine List.mem_filter.mpr ⟨hr_reg, ?_⟩
      dsimp only [isNestedInnerRegionDag, outerRegionsOfInnerDagTys] at hne ⊢
      simp [hne]
  refine ⟨fun τ hτ v => go_ty τ (fun ρ' hρ' => ?_) v, fun v => go_ty retTy (fun ρ' hρ' => ?_) v⟩
  · have hm : ρ' ∈ outerRegionsOfInnerDagTys paramTys retTy r := by
      dsimp only [outerRegionsOfInnerDagTys, outerRegionsOfInnerDag]
      rw [List.mem_eraseDups, List.mem_append]; left
      rw [List.mem_flatMap]
      exact ⟨("", τ), List.mem_map.mpr ⟨τ, hτ, rfl⟩, hρ'⟩
    rw [hno_outer] at hm; cases hm
  · have hm : ρ' ∈ outerRegionsOfInnerDagTys paramTys retTy r := by
      dsimp only [outerRegionsOfInnerDagTys, outerRegionsOfInnerDag]
      rw [List.mem_eraseDups, List.mem_append]; right; exact hρ'
    rw [hno_outer] at hm; cases hm

private theorem initExternDag_canUnfoldShared_noMut {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDag Ω τ A P → τ.canUnfoldShared = Bool.true →
      (∀ r, (A r).1.flatMap activeBorrowMutTys = []) ∧ (∀ r, P r = [])
  | .pair τ₀ τ₁, _, _, .pair h₀ h₁ _ _, hu => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    have ih₀ := initExternDag_canUnfoldShared_noMut h₀ hu.1
    have ih₁ := initExternDag_canUnfoldShared_noMut h₁ hu.2
    exact ⟨fun r => by simp [List.flatMap_append, ih₀.1 r, ih₁.1 r], fun r => by simp [ih₀.2 r, ih₁.2 r]⟩
  | .ref _ τ₀, _, _, .shared _ _, _ =>
    ⟨fun r => by dsimp only; split <;> rfl, fun _ => rfl⟩
  | .ref _ τ₀, _, _, .sharedOpaque _ _ _ _ _, _ =>
    ⟨fun r => by dsimp only; split <;> rfl, fun _ => rfl⟩
  | .ref _ τ₀, _, _, .sharedUnfold _ _ _ hin _, hu => by
    have ih := initExternDag_canUnfoldShared_noMut hin hu
    refine ⟨fun r => ?_, ih.2⟩
    dsimp only; rw [List.flatMap_append, ih.1 r, List.append_nil]
    split <;> rfl
  | _, _, _, .symbolic _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .refMut _ _, _, _, .«mut» _ _, hu => by simp [Ty.canUnfoldShared] at hu
  | .refMut _ _, _, _, .refMutNested _ _ _ _ _ _, hu => by simp [Ty.canUnfoldShared] at hu
  | τ, _, _, .symProj hbor _ _ hhead _, hu => by
    exfalso
    cases τ with
    | pair _ _ => simp [Ty.isSymProjHeadDag] at hhead
    | ref _ _ => simp [Ty.isSymProjHeadDag] at hhead
    | bool | int | unit => simp [Ty.hasBorrows] at hbor
    | rawPtr _ | refMut _ _ | sum _ _ | unsafeCell _ | adt _ => simp [Ty.canUnfoldShared] at hu

private theorem llbcLoansAt_eq_nil_of_hasBorrows_false_top (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → llbcLoansAt r τ v = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [llbcLoansAt, llbcLoansAt_eq_nil_of_hasBorrows_false_top r h.1,
      llbcLoansAt_eq_nil_of_hasBorrows_false_top r h.2]
  | .pair _ _, .lit _, _ | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _
  | .pair _ _, .bot _, _ | .pair _ _, .loanMut _ _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .loanShr _ _, _ | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowRes _, _
  | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _ | .pair _ _, .rawPtr _ _, _
  | .pair _ _, .unsafeCell _ _ _, _ | .pair _ _, .unsafeCellShr _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .adtShr _ _ _, _ => rfl
  | .refMut _ _, _, h | .ref _ _, _, h => by simp [Ty.hasBorrows] at h
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .sum _ _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ => rfl

private theorem llbcDagPendingLoansAt_eq_nil_of_hasBorrows_false_top (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → llbcDagPendingLoansAt r τ v = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [llbcDagPendingLoansAt, llbcDagPendingLoansAt_eq_nil_of_hasBorrows_false_top r h.1,
      llbcDagPendingLoansAt_eq_nil_of_hasBorrows_false_top r h.2]
  | .pair _ _, .lit _, _ | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _
  | .pair _ _, .bot _, _ | .pair _ _, .loanMut _ _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .loanShr _ _, _ | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowRes _, _
  | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _ | .pair _ _, .rawPtr _ _, _
  | .pair _ _, .unsafeCell _ _ _, _ | .pair _ _, .unsafeCellShr _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .adtShr _ _ _, _ => rfl
  | .refMut _ _, _, h | .ref _ _, _, h => by simp [Ty.hasBorrows] at h
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .sum _ _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ => rfl

private theorem tyMatchesLLBCDag_canUnfoldShared_noMut {τ : Ty} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBCDag τ v hv) (hu : τ.canUnfoldShared = Bool.true) :
    (∀ r, llbcLoansAt r τ v = []) ∧ (∀ r, llbcDagPendingLoansAt r τ v = []) := by
  induction htm with
  | pair h₀ h₁ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    have p0 := ih₀ hu.1; have p1 := ih₁ hu.2
    exact ⟨fun r => by simp [llbcLoansAt, p0.1 r, p1.1 r],
      fun r => by simp [llbcDagPendingLoansAt, p0.2 r, p1.2 r]⟩
  | plain hnb _ =>
    exact ⟨fun r => llbcLoansAt_eq_nil_of_hasBorrows_false_top r hnb,
      fun r => llbcDagPendingLoansAt_eq_nil_of_hasBorrows_false_top r hnb⟩
  | shr _ | left _ _ | right _ _ | adt _ _ _ _ | shrProj _ _ _ =>
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | «mut» _ _ | mutProj _ _ _ => simp [Ty.canUnfoldShared] at hu

private theorem initExternDag_hasBorrows_false_noMut {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      InitExternDag Ω τ A P → τ.hasBorrows = Bool.false →
      (∀ r, (A r).1.flatMap activeBorrowMutTys = []) ∧ (∀ r, P r = [])
  | _, _, _, .symbolic _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _, _, _, .pair h₀ h₁ _ _, hnb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    have p0 := initExternDag_hasBorrows_false_noMut h₀ hnb.1
    have p1 := initExternDag_hasBorrows_false_noMut h₁ hnb.2
    exact ⟨fun r => by simp [List.flatMap_append, p0.1 r, p1.1 r], fun r => by simp [p0.2 r, p1.2 r]⟩
  | _, _, _, .shared _ _, hnb | _, _, _, .sharedOpaque _ _ _ _ _, hnb
  | _, _, _, .sharedUnfold _ _ _ _ _, hnb | _, _, _, .«mut» _ _, hnb
  | _, _, _, .refMutNested _ _ _ _ _ _, hnb => by simp [Ty.hasBorrows] at hnb
  | _, _, _, .symProj hbor _ _ _ _, hnb => by simp [hbor] at hnb

private theorem activeBorrowMutTys_containsLoan_top {ℓ : Loan} {τ : Ty} :
    ∀ {w : Val}, (ℓ, τ) ∈ activeBorrowMutTys w → w.containsLoan ℓ = Bool.true
  | .pair w₀ w₁, h => by
    simp only [activeBorrowMutTys, List.mem_append] at h
    rcases h with h0 | h1
    · simp [Val.containsLoan, activeBorrowMutTys_containsLoan_top h0]
    · simp [Val.containsLoan, activeBorrowMutTys_containsLoan_top h1]
  | .borrowMut ℓ' _, h => by
    simp only [activeBorrowMutTys, List.mem_singleton] at h
    cases h; simp [Val.containsLoan]
  | .left v _, h | .right _ v, h | .loanShr _ v, h => by
    simp only [activeBorrowMutTys] at h
    simp [Val.containsLoan, activeBorrowMutTys_containsLoan_top h]
  | .lit _, h | .bot _, h | .rawPtr _ _, h | .sym _ _, h | .symB _ _, h
  | .loanMut _ _, h
  | .borrowShr _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp [activeBorrowMutTys] at h

private theorem initExternDag_pairs_tree {Ω : State} :
    ∀ {τ : Ty} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
      {v : LLBC.Val} {hv : DataVal},
      InitExternDag Ω τ A P → TyMatchesLLBCDag τ v hv →
      ∃ pairs : List (RegionVar × Loan × LLBC.Loan × Ty),
        (pairs.map fun q => q.2.1).Nodup ∧
        (∀ r', (A r').1.flatMap activeBorrowMutTys = (pairs.filter (·.1 == r')).map fun q => (q.2.1, q.2.2.2)) ∧
        (∀ r', llbcLoansAt r' τ v = (pairs.filter (·.1 == r')).map fun q => (q.2.2.1, q.2.2.2)) ∧
        (∀ r, P r = (pairs.filter fun q => isNestedMutSlot q.2.2.2 && q.2.2.2.containsRegion r).map
          fun q => .pendingProjLoans q.2.1 q.2.2.2 [r]) ∧
        (∀ r, llbcDagPendingLoansAt r τ v =
          (pairs.filter fun q => isNestedMutSlot q.2.2.2 && q.2.2.2.containsRegion r).map
            fun q => (q.2.2.1, q.2.2.2))
  | _, _, _, _, _, .symbolic hnoBor, _ =>
    ⟨[], .nil, fun _ => rfl, fun r' => llbcLoansAt_eq_nil_of_hasBorrows_false_top r' hnoBor,
      fun _ => rfl, fun r => llbcDagPendingLoansAt_eq_nil_of_hasBorrows_false_top r hnoBor⟩
  | _, _, _, _, _, .pair h₀ h₁ hdisjL hdisjS, .plain hnb _ =>
    let hu := initExternDag_hasBorrows_false_noMut (.pair h₀ h₁ hdisjL hdisjS) hnb
    ⟨[], .nil, hu.1, fun r' => llbcLoansAt_eq_nil_of_hasBorrows_false_top r' hnb, hu.2,
      fun r => llbcDagPendingLoansAt_eq_nil_of_hasBorrows_false_top r hnb⟩
  | _, _, _, _, _, .pair (A₀ := A₀) (A₁ := A₁) h₀ h₁ hdisjL _, .pair hm₀ hm₁ => by
      obtain ⟨ps₀, hnd₀, ha₀, hl₀, hp₀, hpl₀⟩ := initExternDag_pairs_tree h₀ hm₀
      obtain ⟨ps₁, hnd₁, ha₁, hl₁, hp₁, hpl₁⟩ := initExternDag_pairs_tree h₁ hm₁
      refine ⟨ps₀ ++ ps₁, ?_, fun r' => ?_, fun r' => ?_, fun r => ?_, fun r => ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd₀, hnd₁, fun ℓ hm0 _ hm1 heq => ?_⟩
        subst heq
        obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hm0
        obtain ⟨q1, hq1, heq1⟩ := List.mem_map.mp hm1
        have hc0 : AbsMapDag.containsLoan A₀ q0.2.1 := by
          have hm_bm : (q0.2.1, q0.2.2.2) ∈ (A₀ q0.1).1.flatMap activeBorrowMutTys := by
            rw [ha₀ q0.1]; exact List.mem_map.mpr ⟨q0, List.mem_filter.mpr ⟨hq0, by simp⟩, rfl⟩
          obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hm_bm
          exact ⟨q0.1, .inl ⟨w, hw, activeBorrowMutTys_containsLoan_top hwm⟩⟩
        have hc1 : AbsMapDag.containsLoan A₁ q0.2.1 := by
          have hm_bm : (q0.2.1, q1.2.2.2) ∈ (A₁ q1.1).1.flatMap activeBorrowMutTys := by
            rw [ha₁ q1.1]; exact List.mem_map.mpr ⟨q1, List.mem_filter.mpr ⟨hq1, by simp⟩, by simp [heq1]⟩
          obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hm_bm
          exact ⟨q1.1, .inl ⟨w, hw, activeBorrowMutTys_containsLoan_top hwm⟩⟩
        exact (hdisjL q0.2.1 (.inl hc0)).1 hc1
      · simp [List.flatMap_append, List.filter_append, ha₀ r', ha₁ r']
      · simp [llbcLoansAt, List.filter_append, hl₀ r', hl₁ r']
      · simp [List.filter_append, hp₀ r, hp₁ r]
      · simp [llbcDagPendingLoansAt, List.filter_append, hpl₀ r, hpl₁ r]
  | _, _, _, _, _, .shared _ _, .plain hnb _ | _, _, _, _, _, .sharedOpaque _ _ _ _ _, .plain hnb _ => by
    simp [Ty.hasBorrows] at hnb
  | _, _, _, _, _, .shared _ _, .shr _ | _, _, _, _, _, .sharedOpaque _ _ _ _ _, .shr _
  | _, _, _, _, _, .shared _ _, .shrProj _ _ _ | _, _, _, _, _, .sharedOpaque _ _ _ _ _, .shrProj _ _ _ =>
    ⟨[], .nil, fun r' => by dsimp only; split <;> rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | _, _, _, _, _, .sharedUnfold _ hunf _ hin _, .plain hnb _ => by
    simp [Ty.hasBorrows] at hnb
  | _, _, _, _, _, .sharedUnfold _ hunf _ hin _, .shr _
  | _, _, _, _, _, .sharedUnfold _ hunf _ hin _, .shrProj _ _ _ =>
    let hu := initExternDag_canUnfoldShared_noMut hin hunf
    ⟨[], .nil, fun r' => by dsimp only; rw [List.flatMap_append, hu.1 r', List.append_nil]; split <;> rfl,
      fun _ => rfl, fun r => hu.2 r, fun _ => rfl⟩
  | _, _, _, _, _, .«mut» (ρ := ρ) (τ := τ_s) (ℓ := ℓ_ext) hnoBor _, htm => by
    cases htm with
    | plain hnb _ => simp [Ty.hasBorrows] at hnb
    | «mut» =>
      rename_i ℓ_pl _ _ _
      have hn : isNestedMutSlot τ_s = Bool.false := by simp [isNestedMutSlot, hnoBor]
      refine ⟨[(ρ, ℓ_ext, ℓ_pl, τ_s)], List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
        fun r' => ?_, fun r' => ?_, fun r => ?_, fun r => ?_⟩
      · by_cases hr : r' = ρ
        · simp [hr, activeBorrowMutTys, Val.ty]
        · simp [hr, Ne.symm]
      · by_cases hr : ρ = r' <;> simp [hr, llbcLoansAt, Ne.symm]
      · simp [hn]
      · simp [llbcDagPendingLoansAt, hnoBor, hn]
    | mutProj =>
      rename_i ℓ_pl _ _ _ _
      have hn : isNestedMutSlot τ_s = Bool.false := by simp [isNestedMutSlot, hnoBor]
      refine ⟨[(ρ, ℓ_ext, ℓ_pl, τ_s)], List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
        fun r' => ?_, fun r' => ?_, fun r => ?_, fun r => ?_⟩
      · by_cases hr : r' = ρ
        · simp [hr, activeBorrowMutTys, Val.ty]
        · simp [hr, Ne.symm]
      · by_cases hr : ρ = r' <;> simp [hr, llbcLoansAt, Ne.symm]
      · simp [hn]
      · simp [llbcDagPendingLoansAt, hnoBor, hn]
  | _, _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) (ℓ_ext := ℓ_ext) hbor hshape hnoSelf _ _ _, htm => by
    cases htm with
    | plain hnb _ => simp [Ty.hasBorrows] at hnb
    | «mut» =>
      rename_i ℓ_pl _ _ _
      have hn : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, hbor, hshape]
      refine ⟨[(ρ', ℓ_ext, ℓ_pl, τ_in)], List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
        fun r' => ?_, fun r' => ?_, fun r => ?_, fun r => ?_⟩
      · by_cases hr : r' = ρ'
        · simp [hr, activeBorrowMutTys, Val.ty]
        · simp [hr, Ne.symm]
      · by_cases hr : ρ' = r' <;> simp [hr, llbcLoansAt, Ne.symm]
      · by_cases hc : τ_in.containsRegion r = Bool.true
        · simp [hn, hc]
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hc
          simp [hn, hcf]
      · dsimp only [llbcDagPendingLoansAt]
        by_cases hc : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = Bool.true :=
            bne_iff_ne.mpr fun he => by subst he; rw [hnoSelf] at hc; cases hc
          simp [hn, hc, hbor, hshape, hne]
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hc
          simp [hn, hcf]
    | mutProj =>
      rename_i ℓ_pl _ _ _ _
      have hn : isNestedMutSlot τ_in = Bool.true := by simp [isNestedMutSlot, hbor, hshape]
      refine ⟨[(ρ', ℓ_ext, ℓ_pl, τ_in)], List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
        fun r' => ?_, fun r' => ?_, fun r => ?_, fun r => ?_⟩
      · by_cases hr : r' = ρ'
        · simp [hr, activeBorrowMutTys, Val.ty]
        · simp [hr, Ne.symm]
      · by_cases hr : ρ' = r' <;> simp [hr, llbcLoansAt, Ne.symm]
      · by_cases hc : τ_in.containsRegion r = Bool.true
        · simp [hn, hc]
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hc
          simp [hn, hcf]
      · dsimp only [llbcDagPendingLoansAt]
        by_cases hc : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = Bool.true :=
            bne_iff_ne.mpr fun he => by subst he; rw [hnoSelf] at hc; cases hc
          simp [hn, hc, hbor, hshape, hne]
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hc
          simp [hn, hcf]
  | _, _, _, _, _, .symProj (τ := τ_s) _ _ _ hhead _, htm =>
    have hm1 : ∀ r', llbcLoansAt r' τ_s _ = [] := by
      cases τ_s with
      | pair _ _ | ref _ _ | refMut _ _ => simp [Ty.isSymProjHeadDag] at hhead
      | _ => intro _; cases htm <;> rfl
    have hm2 : ∀ r, llbcDagPendingLoansAt r τ_s _ = [] := by
      cases τ_s with
      | pair _ _ | ref _ _ | refMut _ _ => simp [Ty.isSymProjHeadDag] at hhead
      | _ => intro _; cases htm <;> rfl
    ⟨[], .nil, fun r' => by dsimp only; split <;> rfl, hm1, fun _ => rfl, hm2⟩

private theorem initExternDagList_pairs_tree {Ω : State} :
    ∀ {params : List (Var × Ty)} {A_ext : RegionVar → List Val × List AbsProj}
      {P_ext : RegionVar → List AbsProj} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal},
      InitExternDagList Ω (params.map Prod.snd) A_ext P_ext →
      arg_llbcs.length = params.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) params (arg_llbcs.zip arg_hvs) →
      ∃ pairs : List (RegionVar × Loan × LLBC.Loan × Ty),
        (pairs.map fun q => q.2.1).Nodup ∧
        (∀ r', (A_ext r').1.flatMap activeBorrowMutTys = (pairs.filter (·.1 == r')).map fun q => (q.2.1, q.2.2.2)) ∧
        (∀ r', (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r' q.1.2 q.2) =
          (pairs.filter (·.1 == r')).map fun q => (q.2.2.1, q.2.2.2)) ∧
        (∀ r, P_ext r = (pairs.filter fun q => isNestedMutSlot q.2.2.2 && q.2.2.2.containsRegion r).map
          fun q => .pendingProjLoans q.2.1 q.2.2.2 [r]) ∧
        (∀ r, llbcDagPendingLoansListAt r params arg_llbcs =
          (pairs.filter fun q => isNestedMutSlot q.2.2.2 && q.2.2.2.containsRegion r).map
            fun q => (q.2.2.1, q.2.2.2)) := by
  intro params
  induction params with
  | nil =>
    intro A_ext P_ext arg_llbcs arg_hvs he hl _
    cases arg_llbcs with
    | cons _ _ => simp at hl
    | nil =>
      cases he with
      | nil => exact ⟨[], .nil, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | cons p ps ih =>
    intro A_ext P_ext arg_llbcs arg_hvs he hl htm
    cases arg_llbcs with
    | nil => simp at hl
    | cons v vs =>
      cases arg_hvs with
      | nil => cases htm
      | cons hv hvs =>
        cases htm with
        | cons htm_hd htm_tl =>
          cases he with
          | cons =>
            rename_i A_head A_tail _ _ hdisjL _ hh ht
            obtain ⟨ps₀, hnd₀, ha₀, hl₀, hp₀, hpl₀⟩ := initExternDag_pairs_tree hh htm_hd
            obtain ⟨ps₁, hnd₁, ha₁, hl₁, hp₁, hpl₁⟩ := ih ht (Nat.succ.inj hl) htm_tl
            refine ⟨ps₀ ++ ps₁, ?_, fun r' => ?_, fun r' => ?_, fun r => ?_, fun r => ?_⟩
            · rw [List.map_append, List.nodup_append]
              refine ⟨hnd₀, hnd₁, fun ℓ hm0 _ hm1 heq => ?_⟩
              subst heq
              obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hm0
              obtain ⟨q1, hq1, heq1⟩ := List.mem_map.mp hm1
              have hc0 : AbsMapDag.containsLoan A_head q0.2.1 := by
                have hm_bm : (q0.2.1, q0.2.2.2) ∈ (A_head q0.1).1.flatMap activeBorrowMutTys := by
                  rw [ha₀ q0.1]; exact List.mem_map.mpr ⟨q0, List.mem_filter.mpr ⟨hq0, by simp⟩, rfl⟩
                obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hm_bm
                exact ⟨q0.1, .inl ⟨w, hw, activeBorrowMutTys_containsLoan hwm⟩⟩
              have hc1 : AbsMapDag.containsLoan A_tail q0.2.1 := by
                have hm_bm : (q0.2.1, q1.2.2.2) ∈ (A_tail q1.1).1.flatMap activeBorrowMutTys := by
                  rw [ha₁ q1.1]; exact List.mem_map.mpr ⟨q1, List.mem_filter.mpr ⟨hq1, by simp⟩, by simp [heq1]⟩
                obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hm_bm
                exact ⟨q1.1, .inl ⟨w, hw, activeBorrowMutTys_containsLoan hwm⟩⟩
              exact (hdisjL q0.2.1 (.inl hc0)).1 hc1
            · simp [List.flatMap_append, List.filter_append, ha₀ r', ha₁ r']
            · simp [List.zip_cons_cons, List.flatMap_cons, List.filter_append, hl₀ r', hl₁ r']
            · simp [List.filter_append, hp₀ r, hp₁ r]
            · simp [llbcDagPendingLoansListAt, List.filter_append, hpl₀ r, hpl₁ r]

theorem llbcDagPendingLoansListAt_eq_of_initParamsBundleDag
    {params : List (Var × Ty)}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    (hext : InitExternDagList State.empty (params.map Prod.snd) A_ext P_ext)
    (hll : arg_llbcs.length = params.length)
    (htm : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) params (arg_llbcs.zip arg_hvs))
    (hb : InitParamsBundleDag params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs) (r : RegionVar) :
    llbcDagPendingLoansListAt r params arg_llbcs =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (m.ℓ_pl, m.τ) := by
  obtain ⟨pairs, hnd_p, ha, hl, hp, hpl⟩ := initExternDagList_pairs_tree hext hll htm
  have hagree : ∀ q ∈ pairs, ∀ m ∈ muts, q.2.1 = m.ℓ_ext → q.2.2.1 = m.ℓ_pl := by
    intro q hq m hm heq_ext
    have hmem_A : (m.ℓ_ext, q.2.2.2) ∈ (A_ext q.1).1.flatMap activeBorrowMutTys := by
      rw [ha q.1]
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp⟩, by simp [heq_ext]⟩
    have hmem_m : m ∈ muts.filter (·.ρ == q.1) := by
      rw [hb.mut_ext q.1] at hmem_A
      obtain ⟨m', hm', hm'_eq⟩ := List.mem_map.mp hmem_A
      obtain ⟨hℓ_eq, _⟩ := Prod.mk.inj hm'_eq
      have hnd_e := hb.muts_ext_nodup
      have hm_eq : m' = m := by
        have hf1 := list_find?_unique_key InitMutLeaf.ℓ_ext hnd_e hm
        have hf2 := list_find?_unique_key InitMutLeaf.ℓ_ext hnd_e (List.mem_filter.mp hm').1
        rw [hℓ_eq] at hf2
        rw [hf1] at hf2; exact Option.some.inj hf2.symm
      exact hm_eq ▸ hm'
    have hρ_eq : m.ρ = q.1 := beq_iff_eq.mp (List.mem_filter.mp hmem_m).2
    have h1 := (ha q.1).symm.trans (hb.mut_ext q.1)
    have h2 := (hl q.1).symm.trans (hb.mut_llbc q.1)
    have hq_f : q ∈ pairs.filter (·.1 == q.1) := List.mem_filter.mpr ⟨hq, by simp⟩
    have go_zip : ∀ (qs : List (RegionVar × Loan × LLBC.Loan × Ty)) (ms : List InitMutLeaf),
        qs.map (fun x => (x.2.1, x.2.2.2)) = ms.map (fun m => (m.ℓ_ext, m.τ)) →
        qs.map (fun x => (x.2.2.1, x.2.2.2)) = ms.map (fun m => (m.ℓ_pl, m.τ)) →
        (qs.map fun x => x.2.1).Nodup →
        ∀ x ∈ qs, ∀ y ∈ ms, x.2.1 = y.ℓ_ext → x.2.2.1 = y.ℓ_pl := by
      intro qs; induction qs with
      | nil => intro ms _ _ _ x hx; cases hx
      | cons hd' tl ih =>
        intro ms hme hmp hnd x hx y hy heq
        cases ms with
        | nil => simp at hme
        | cons mh mt =>
          simp only [List.map_cons, List.cons.injEq] at hme hmp
          obtain ⟨hnd_hd, hnd_tl⟩ := List.nodup_cons.mp hnd
          have he_hd : hd'.2.1 = mh.ℓ_ext := congrArg Prod.fst hme.1
          have hp_hd : hd'.2.2.1 = mh.ℓ_pl := congrArg Prod.fst hmp.1
          rcases List.mem_cons.mp hx with h_x_eq | hx' <;> rcases List.mem_cons.mp hy with h_y_eq | hy'
          · rw [h_x_eq, h_y_eq]; exact hp_hd
          · exfalso
            have hm_e : mh.ℓ_ext ∈ mt.map InitMutLeaf.ℓ_ext := by
              rw [h_x_eq] at heq
              exact List.mem_map.mpr ⟨y, hy', heq.symm.trans he_hd⟩
            have hme2 := congrArg (List.map Prod.fst) hme.2
            simp only [List.map_map, Function.comp_def] at hme2
            have h1' : hd'.2.1 ∈ tl.map fun z => z.2.1 := by rw [he_hd, hme2]; exact hm_e
            exact hnd_hd h1'
          · exfalso
            rw [h_y_eq] at heq
            have h1' : hd'.2.1 ∈ tl.map fun z => z.2.1 := by
              rw [he_hd, ← heq]; exact List.mem_map.mpr ⟨x, hx', rfl⟩
            exact hnd_hd h1'
          · exact ih mt hme.2 hmp.2 hnd_tl x hx' y hy' heq
    exact go_zip (pairs.filter (·.1 == q.1)) (muts.filter (·.ρ == q.1)) h1 h2
      ((List.Sublist.map _ List.filter_sublist).nodup hnd_p) q hq_f m hmem_m heq_ext
  have hP_eq := (hp r).symm.trans (hb.pipe_ext_eq r)
  have hP_ext_eq : ((pairs.filter fun q => isNestedMutSlot q.2.2.2 && q.2.2.2.containsRegion r).map
        fun q => (q.2.1, q.2.2.2)) =
      ((muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (m.ℓ_ext, m.τ)) := by
    have h1 := congrArg (List.map (fun p => match p with | .pendingProjLoans ℓ τ _ => (ℓ, τ) | _ => (0, .unit))) hP_eq
    simpa [List.map_map, Function.comp_def] using h1
  rw [hpl r]
  have go_fin : ∀ (qs : List (RegionVar × Loan × LLBC.Loan × Ty)) (ms : List InitMutLeaf),
      (∀ q ∈ qs, q ∈ pairs) → (∀ m ∈ ms, m ∈ muts) →
      qs.map (fun q => (q.2.1, q.2.2.2)) = ms.map (fun m => (m.ℓ_ext, m.τ)) →
      qs.map (fun q => (q.2.2.1, q.2.2.2)) = ms.map (fun m => (m.ℓ_pl, m.τ)) := by
    intro qs; induction qs with
    | nil => intro ms _ _ hm; cases ms <;> simp at hm ⊢
    | cons q qs ih =>
      intro ms hqs hms hm
      cases ms with
      | nil => simp at hm
      | cons m ms =>
        simp only [List.map_cons, List.cons.injEq] at hm ⊢
        obtain ⟨hq1, hq2⟩ := Prod.mk.inj hm.1
        exact ⟨Prod.ext (hagree q (hqs q (.head _)) m (hms m (.head _)) hq1) hq2,
          ih ms (fun x hx => hqs x (.tail _ hx)) (fun y hy => hms y (.tail _ hy)) hm.2⟩
  exact go_fin _ _ (fun _ h => (List.mem_filter.mp h).1) (fun _ h => (List.mem_filter.mp h).1) hP_ext_eq

theorem pipeIds_eq_of_hpipe0_dag {fd : FunDecl} {absIds pipeIds_i pipeIds : List AbsId}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {A_in : List RegionAbs} {paramVals : List Val} {Ω₀ : State}
    {A_ext_pipe : RegionVar → List AbsProj}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe_i : pipeIds_i.length = fd.nestedInnerRegionsDag.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnodupReg : fd.regions.Nodup)
    (hnd_nest : fd.nestedInnerRegionsDag.Nodup)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hA_in : A_in = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds_i
      fd.outerRegionsOfInnerDag fd.outlives (fun _ => [])
      (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) (!fd.isPureShrCallee))
    (hΩ₀ : Ω₀ = fd.initSymState paramVals A_in)
    (hpipe₀ : ∀ p ∈ pipeIds.zip fd.nestedInnerRegionsDag,
      ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2) :
    pipeIds = pipeIds_i ∧
    ∀ r ∈ fd.nestedInnerRegionsDag,
      A_ext_pipe r = (P_ext r ++ P_out_params r).filter AbsProj.isPendingProjLoans := by
  obtain ⟨hnd_abs, _, hdisj_ap⟩ := List.nodup_append.mp hnodupAll
  have hsub_nest : ∀ ρ ∈ fd.nestedInnerRegionsDag, ρ ∈ fd.regions := fd.nestedInnerRegionsDag_sub
  have hid_eq : ∀ k (hk_p : k < fd.nestedInnerRegionsDag.length),
      pipeIds[k]'(hlenPipe.symm ▸ hk_p) = pipeIds_i[k]'(hlenPipe_i.symm ▸ hk_p) := by
    intro k hk_p
    have hk1 : k < pipeIds.length := hlenPipe.symm ▸ hk_p
    have hk2 : k < pipeIds_i.length := hlenPipe_i.symm ▸ hk_p
    have hzm := List.getElem_mem (l := pipeIds.zip fd.nestedInnerRegionsDag) (n := k)
      (by rw [List.length_zip]; omega)
    rw [List.getElem_zip] at hzm
    obtain ⟨A, hA_m, hA_id, hA_reg, _⟩ := hpipe₀ _ hzm
    rw [hΩ₀, FunDecl.initSymState_abs, hA_in] at hA_m
    rcases buildDagAbsList_mem_cases hA_m with ⟨ρ, hρ_reg, hρ_ni, rfl⟩ | ⟨ρ, hρ_reg, rfl⟩
    · have hρ_eq : ρ = fd.nestedInnerRegionsDag[k]'hk_p :=
        List.singleton_inj.mp hA_reg
      obtain ⟨j, hj, hρ_j⟩ := List.getElem_of_mem hρ_ni
      have hjk : j = k := nodup_getElem_inj hnd_nest hj hk_p (hρ_j.trans hρ_eq)
      subst hjk
      dsimp only at hA_id
      rw [← hA_id, ← hρ_j, lookupDagAbsId?_getElem hlenPipe_i hnd_nest hk_p]; rfl
    · exfalso
      obtain ⟨id_m, hid_m, hlm⟩ := lookupDagAbsId?_mem hlenAbs hnodupReg hρ_reg
      dsimp only at hA_id
      rw [hlm, Option.getD_some] at hA_id
      exact hdisj_ap id_m hid_m pipeIds[k] (List.getElem_mem hk1) hA_id
  have hp_eq : pipeIds = pipeIds_i := by
    refine List.ext_getElem (hlenPipe.trans hlenPipe_i.symm) fun k h1 h2 => ?_
    exact hid_eq k (hlenPipe ▸ h1)
  refine ⟨hp_eq, fun r hr => ?_⟩
  obtain ⟨k, hk, hr_k⟩ := List.getElem_of_mem hr
  have hk1 : k < pipeIds.length := hlenPipe.symm ▸ hk
  have hzm := List.getElem_mem (l := pipeIds.zip fd.nestedInnerRegionsDag) (n := k)
    (by rw [List.length_zip]; omega)
  rw [List.getElem_zip, hr_k] at hzm
  obtain ⟨A, hA_m, hA_id, hA_reg, hA_projs⟩ := hpipe₀ _ hzm
  rw [hΩ₀, FunDecl.initSymState_abs, hA_in] at hA_m
  rcases buildDagAbsList_mem_cases hA_m with ⟨ρ, _, _, rfl⟩ | ⟨ρ, hρ_reg, rfl⟩
  · have hρ_eq : ρ = r := List.singleton_inj.mp hA_reg
    dsimp only at hA_projs
    rw [← hA_projs, hρ_eq]
  · exfalso
    obtain ⟨id_m, hid_m, hlm⟩ := lookupDagAbsId?_mem hlenAbs hnodupReg hρ_reg
    dsimp only at hA_id
    rw [hlm, Option.getD_some] at hA_id
    exact hdisj_ap id_m hid_m pipeIds[k] (List.getElem_mem hk1) hA_id
where
  nodup_getElem_inj {α : Type _} {xs : List α} (hnd : xs.Nodup) {i j : Nat}
      (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i]'hi = xs[j]'hj) : i = j := by
    induction xs generalizing i j with
    | nil => cases hi
    | cons x xs ih =>
      obtain ⟨hx_not, hnd_tl⟩ := List.nodup_cons.mp hnd
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          exfalso; apply hx_not
          rw [show x = xs[j]'(Nat.lt_of_succ_lt_succ hj) from heq]
          exact List.getElem_mem _
      | succ i =>
        cases j with
        | zero =>
          exfalso; apply hx_not
          rw [show x = xs[i]'(Nat.lt_of_succ_lt_succ hi) from heq.symm]
          exact List.getElem_mem _
        | succ j =>
          exact congrArg Nat.succ (ih hnd_tl (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

def pipeRegAbsDag (fd : FunDecl) (absIds pipeIds : List AbsId)
    (A_out_ret_pipe A_ext_pipe : RegionVar → List AbsProj)
    (pipeLinks : RegionVar → List InternalLink) (nps : Bool) (r : RegionVar) : RegionAbs :=
  { absId := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0
    regions := [r]
    vals := (pipeLinks r).flatMap InternalLink.pipeVals
    projs := A_out_ret_pipe r ++ A_ext_pipe r ++ (pipeLinks r).flatMap (InternalLink.pipeProjs r)
    waitsOn := ((fd.outerRegionsOfInnerDag r).filter (fun ρ' => fd.regions.contains ρ')).filterMap
      (lookupDagAbsId? (absIds.zip fd.regions))
    edgeOutTys := [((lookupDagAbsId? (absIds.zip fd.regions) r).getD 0, [])]
    noPureShr := nps }

def mainRegAbsDag (fd : FunDecl) (absIds pipeIds : List AbsId)
    (A_out_ret_main A_ext : RegionVar → List Val × List AbsProj)
    (pipeLinks : RegionVar → List InternalLink)
    (outlLinks : RegionVar × RegionVar → List InternalLink) (nps : Bool) (r : RegionVar) : RegionAbs :=
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
    fd.outerRegionsOfInnerDag fd.outlives
  let outlInRegs := outlChildren r
  let outlOutRegs := fd.regions.filter (fun rl => (outlChildren rl).contains r)
  let mainWaitsOutl := outlInRegs.filterMap (lookupDagAbsId? (absIds.zip fd.regions))
  let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
      (fd.outerRegionsOfInnerDag r_in).contains r)).filterMap
    fun r_in => (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map fun id_p => (id_p, [])
  let outlEdgesOut := outlOutRegs.filterMap
    fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map fun id_l => (id_l, [])
  { absId := (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
    regions := [r]
    vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++
      (pipeLinks r).flatMap InternalLink.mainVals ++
      outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).flatMap InternalLink.mainVals) ++
      outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).flatMap InternalLink.pipeVals)
    projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++
      (pipeLinks r).flatMap (InternalLink.mainProjs r) ++
      outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)) ++
      outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))
    waitsOn := if fd.nestedInnerRegionsDag.contains r then
        (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0 :: mainWaitsOutl
      else mainWaitsOutl
    edgeOutTys := nestEdgesOut ++ outlEdgesOut
    noPureShr := nps }

theorem buildDagAbsList_eq_flatMap_dag (fd : FunDecl) (absIds pipeIds : List AbsId)
    (A_out_ret_main A_ext : RegionVar → List Val × List AbsProj)
    (A_out_ret_pipe A_ext_pipe : RegionVar → List AbsProj)
    (pipeLinks : RegionVar → List InternalLink)
    (outlLinks : RegionVar × RegionVar → List InternalLink) (nps : Bool) :
    (let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
      fd.outerRegionsOfInnerDag fd.outlives
    buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      fd.outerRegionsOfInnerDag fd.outlives
      (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
        (pipeLinks ρ).flatMap InternalLink.mainVals ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
          (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
        (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
        (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
        (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
          (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) nps) =
    fd.regions.flatMap (fun r =>
      if fd.nestedInnerRegionsDag.contains r then
        [pipeRegAbsDag fd absIds pipeIds A_out_ret_pipe A_ext_pipe pipeLinks nps r,
         mainRegAbsDag fd absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks nps r]
      else
        [mainRegAbsDag fd absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks nps r]) := by
  dsimp only [buildDagAbsList]
  change (List.map _ _).flatten = (List.map _ _).flatten
  congr 1; apply List.map_congr_left; intro r _
  by_cases h : fd.nestedInnerRegionsDag.contains r = Bool.true
  · simp only [pipeRegAbsDag, mainRegAbsDag, h, ↓reduceIte]
  · have hnf : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr h
    simp only [mainRegAbsDag, hnf, Bool.false_eq_true, ↓reduceIte]

end DagRegionsHelpers

/-! ## Section 3a: Per-region `shrTokBag` split, `pipe`, and `main` region extraction -/

section DagRegionsSplitExtract

private theorem shrExtFullFold_isSome_of_mem {es : List InitShrLeaf} {e : InitShrLeaf}
    (he : e ∈ es) : (shrExtFullFold es e.ℓ_ext).isSome = Bool.true := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    simp only [shrExtFullFold, FracMap.add_apply, FracMap.single]
    rcases List.mem_cons.mp he with rfl | htl
    · simp; cases shrExtFullFold xs e.ℓ_ext <;> rfl
    · obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ih htl)
      rw [hq]
      by_cases h : e.ℓ_ext = x.ℓ_ext <;> simp [h, optQpAdd]

private theorem retShrFold_filter_eq_of_mem_nodup {shrs : List RetShrLeaf} {r : RegionVar}
    {e : RetShrLeaf} (hnd : (shrs.map RetShrLeaf.ℓ_ret).Nodup) (he : e ∈ shrs) (hr : e.ρ = r) :
    retShrFold (shrs.filter fun x => x.ρ == r) e.ℓ_ret = retShrFold shrs e.ℓ_ret := by
  have hnd_f : ((shrs.filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret).Nodup :=
    (List.Sublist.map _ List.filter_sublist).nodup hnd
  rw [retShrFold_apply hnd_f, retShrFold_apply hnd,
    list_find?_unique_key RetShrLeaf.ℓ_ret hnd_f (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hr⟩),
    list_find?_unique_key RetShrLeaf.ℓ_ret hnd he]

theorem dag_shr_pool_split {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {fd_sym : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj}
    {paramShrs : List (List InitShrLeaf)}
    {S_sym : SymCtx}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List FnRetSymBLeafDag}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    {A_sig : List RegionAbs} {Ω₁_st : State}
    (hls_nd : ls_pool.Nodup) (hf_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hb_ret : RetProjBundleDag L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret)
    (hnd_ext : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup)
    (hlen_abs : absIds.length = fd_sym.regions.length)
    (hnd_abs : absIds.Nodup) (hnd_reg : fd_sym.regions.Nodup)
    (hA_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hA_main_mem : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions →
      ∃ A ∈ A_sig, A.absId = id_r ∧
        ∀ ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 → .loanShr ℓ v ∈ A.vals)
    (hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals)
    (hfout_dom : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hB_shape : ∀ B ∈ A_sig,
      (∃ id_b r_b, (id_b, r_b) ∈ absIds.zip fd_sym.regions ∧ B.absId = id_b ∧
        ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
          ∃ w ∈ (A_out_ret_main r_b).1 ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
      (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false))
    (hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
      (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
      (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)))
    (hreq : ∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))))
    (hqt : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      Ω₁_st.containsBorrowShrRes ℓ ∧ ¬ Ω₁_st.containsLoanShr ℓ ∧
        optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q)
    (habs_eq : Ω₁_st.abs = A_sig) :
    shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      [∗list] p ∈ absIds.zip fd_sym.regions,
        shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
          (regionPoolInLs shrs_ret paramShrs.flatten p.2) := by
  have hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup := hb_ret.shrs_nodup
  have hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext := by
    intro e_r her e_i hei heq
    have hmem_out : Val.loanShr e_r.ℓ_ret e_r.v_in ∈ (A_out_ret_main e_r.ρ).1 :=
      (hb_ret.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩)
    obtain ⟨A, hA_m, hA_v⟩ := hA_ret_mem e_r.ρ e_r.ℓ_ret e_r.v_in hmem_out
    have hc_loan : Ω₁_st.containsLoanShr e_r.ℓ_ret := by
      refine .inr ⟨A, habs_eq ▸ hA_m, ?_⟩
      exact List.any_eq_true.mpr ⟨_, hA_v, by simp [Val.containsLoanShr]⟩
    have his := shrExtFullFold_isSome_of_mem hei
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp his
    exact (hqt e_i.ℓ_ext q hq).2.1 (heq ▸ hc_loan)
  have hf_vals := finalSymDag_absFrac_values hb_ret hnd_ext hext_shr_mem hlen_abs hnd_abs hnd_reg
    hdisj_ri hA_nd hfout_dom hB_shape (fun id_r r hz => by
      obtain ⟨A, hAm, hAid, _⟩ := hA_main_mem id_r r hz
      exact ⟨A, hAm, hAid⟩)
  have hle : ∀ p ∈ absIds.zip fd_sym.regions, ∀ ℓ,
      optQpLe (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1 ℓ) (f_pool ℓ) := by
    intro ⟨id_r, r⟩ hz ℓ
    dsimp only [regionPoolInFrac]
    by_cases h1 : ℓ ∈ (shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret
    · simp only [h1, ↓reduceIte]
      obtain ⟨e_r, her_f, her_eq⟩ := List.mem_map.mp h1
      obtain ⟨her_m, her_ρ⟩ := List.mem_filter.mp her_f
      subst her_eq
      obtain ⟨A, hA_m, hA_id, hA_mem⟩ := hA_main_mem id_r r hz
      have hmem_out : Val.loanShr e_r.ℓ_ret e_r.v_in ∈ (A_out_ret_main r).1 :=
        (hb_ret.out_mem r _).mpr (.inl ⟨e_r, her_m, beq_iff_eq.mp her_ρ, rfl⟩)
      have hcA : A.containsLoanShr e_r.ℓ_ret = Bool.true :=
        List.any_eq_true.mpr ⟨_, hA_mem e_r.ℓ_ret e_r.v_in hmem_out, by simp [Val.containsLoanShr]⟩
      have hreq_ℓ := hreq e_r.ℓ_ret A hA_m hcA
      rw [hA_id, hf_vals.1 e_r her_m, optQpAdd_none_right] at hreq_ℓ
      rw [retShrFold_filter_eq_of_mem_nodup hnd_ret her_m (beq_iff_eq.mp her_ρ)]
      exact optQpLe_optQpSub hreq_ℓ
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ℓ ∈ (paramShrs.flatten.filter fun e => e.ρ == r).map InitShrLeaf.ℓ_ext
      · simp only [h2, ↓reduceIte]; exact optQpLe_refl _
      · simp only [h2, ↓reduceIte]; exact optQpLe_none _
  refine shrTokBag_split_regions_ns hls_nd hf_cov hnd_ret hnd_ext hdisj_ri ?_ hle
  rw [List.map_snd_zip (by omega)]; exact hnd_reg

private noncomputable def initResBorPullbackDag {GF : BundledGFunctors} (ctx₁ : NestedResCtx GF)
    (muts : List InitMutLeaf) (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) : IProp GF :=
  match muts.find? (fun m => m.ℓ_pl == ℓ_pl) with
  | some m => ctx₁.resBor m.ℓ_ext v shr
  | none => iprop(False)

theorem initResBorPullbackDag_dup {GF : BundledGFunctors} {ctx₁ : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx₁)
    (muts : List InitMutLeaf) (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) :
    initResBorPullbackDag ctx₁ muts ℓ_pl v shr ⊢
      initResBorPullbackDag ctx₁ muts ℓ_pl v shr ∗ initResBorPullbackDag ctx₁ muts ℓ_pl v shr := by
  dsimp only [initResBorPullbackDag]
  cases muts.find? (fun m => m.ℓ_pl == ℓ_pl) with
  | some m => exact hctx.hresBor_dup m.ℓ_ext v shr
  | none => iintro H; icases H with ⟨⟩

theorem initResBorPullbackDag_in {GF : BundledGFunctors} (ctx₁ : NestedResCtx GF)
    {muts : List InitMutLeaf} (hnd : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    {m : InitMutLeaf} (hm : m ∈ muts) (v : LLBC.Val) (shr : ShrList) :
    initResBorPullbackDag ctx₁ muts m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr := by
  dsimp only [initResBorPullbackDag]
  rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd hm]

theorem initResBorPullbackDag_out {GF : BundledGFunctors} (ctx₁ : NestedResCtx GF)
    {muts : List InitMutLeaf} (hnd : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    {m : InitMutLeaf} (hm : m ∈ muts) (v : LLBC.Val) (shr : ShrList) :
    ctx₁.resBor m.ℓ_ext v shr ⊢ initResBorPullbackDag ctx₁ muts m.ℓ_pl v shr := by
  dsimp only [initResBorPullbackDag]
  rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd hm]

noncomputable def dagRemAbs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (ctx₁ : NestedResCtx GF)
    (edges : List (HandoffEdge GF)) (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId)
    (pipeLinks : RegionVar → List InternalLink) (r : RegionVar) (hvs : List DataVal) : IProp GF :=
  let id_p := (lookupDagAbsId? (pipeIds.zip nestedInner) r).getD 0
  let id_m := (lookupDagAbsId? (absIds.zip regions) r).getD 0
  iprop(remLinksResDag γt L S_sym r (pipeLinks r) hvs ∗
    ctx₁.remAbs id_p id_m [] ∗
    extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [])

noncomputable def dagRemAbsShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (ctx₁ : NestedResCtx GF) (edges : List (HandoffEdge GF))
    (regions nestedInner : List RegionVar) (absIds pipeIds : List AbsId) (r : RegionVar) : IProp GF :=
  let id_p := (lookupDagAbsId? (pipeIds.zip nestedInner) r).getD 0
  let id_m := (lookupDagAbsId? (absIds.zip regions) r).getD 0
  iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p))

theorem concreteAbsInterpDagPipeG_mono_remAbs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : ITree.Effect} [ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs remAbs' : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr remAbsShr' : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {pendingLoansIn : List (LLBC.Loan × Ty)}
    {outerParents : List (RegionVar × Nat)} {pendingBorrowsOut : List (LLBC.Loan × Ty)}
    {remTysLen : Nat} {v_back : BackClosure Eff} {pureShr : Bool}
    (hrem : ∀ hvs, remAbs r hvs ⊣⊢ remAbs' r hvs)
    (hremShr : remAbsShr r ⊣⊢ remAbsShr' r) :
    ConcreteAbsInterpDagPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back pureShr ⊢
      ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs' outerChildEdge
        remAbsShr' outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back pureShr := by
  dsimp only [ConcreteAbsInterpDagPipeG]
  iintro H
  isplit
  · iintro %hp Hpin_shr Hchild_shr
    ihave Hl := BI.and_elim_l $$ H
    imod Hl $$ %hp Hpin_shr Hchild_shr with ⟨Hpout_shr, Hrem_shr⟩
    imodintro
    isplitl [Hpout_shr]; · iexact Hpout_shr
    · iapply hremShr.1; iexact Hrem_shr
  · iintro %pipeIns %Φ_panic %Ψ %hlen Hwp Hpend Hchild Hchild_shr
    ihave Hr := BI.and_elim_r $$ H
    imod Hr $$ %pipeIns %Φ_panic %Ψ %hlen Hwp Hpend Hchild Hchild_shr with
      ⟨%pipeOuts, %hlen_o, HΨ, Hpout, Hrem, Hrem_shr⟩
    imodintro
    iexists pipeOuts
    isplitl []; · ipureintro; exact hlen_o
    isplitl [HΨ]; · iexact HΨ
    isplitl [Hpout]; · iexact Hpout
    isplitl [Hrem]; · iapply (hrem _).1; iexact Hrem
    · iapply hremShr.1; iexact Hrem_shr

theorem dag_pipe_extract_one {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : ITree.Effect} [ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx₁)
    {edges : List (HandoffEdge GF)} {fd_sym : FunDecl} {absIds pipeIds : List AbsId}
    {A_out_ret_pipe A_ext_pipe : RegionVar → List AbsProj}
    {pipeLinks : RegionVar → List InternalLink}
    {muts_ret : List RetMutLeaf} {muts : List InitMutLeaf}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val}
    {r : RegionVar} {id_p id_m : AbsId} {outerParents : List (RegionVar × Nat)}
    (hid_p : (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0 = id_p)
    (hid_m : (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m)
    (hcons_p : ctx₁.consumers id_p = [id_m])
    (hnd_pl : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hnd_ret_pl : (muts_ret.map fun m => L m.ℓ_ret).Nodup)
    (hlinksOrder : InternalLink.mutBeforeSymProjDag (pipeLinks r) = Bool.true)
    (hlinksValid : ∀ l ∈ pipeLinks r, (InternalLink.dataTy r l).isSome = Bool.true)
    (hpipe_ret : A_out_ret_pipe r =
      (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
        fun m => AbsProj.pendingProjBorrows m.ℓ_ret m.τ [r])
    (hpend_out : llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc =
      (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (L m.ℓ_ret, m.τ))
    (hpipe_ext : A_ext_pipe r =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
        fun m => AbsProj.pendingProjLoans m.ℓ_ext m.τ [r])
    (hpending_eq : llbcDagPendingLoansListAt r fd_sym.params arg_llbcs =
      (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (m.ℓ_pl, m.τ))
    (hpending_tys : (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs).filterMap
      (fun p => giveBackDataTyDag? [r] p.2) =
        (fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r))
    (hnRem : (fd_sym.remSlotTysFor r).length = ((pipeLinks r).filterMap (InternalLink.dataTy r)).length)
    (hnChild_eq : (outerParents.map Prod.snd).sum =
      ((llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc).filterMap (fun p => giveBackDataTyDag? [r] p.2)).length)
    (hL_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ℓ_pl = L m.ℓ_ext)
    (hnd_op : (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Nodup)
    (hwaits_perm : (outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0).Perm
      (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
        (lookupDagAbsId? (absIds.zip fd_sym.regions))))
    (hcov_in : ∀ e ∈ edges, e.consId = id_p →
      e.prodId ∈ outerParents.map fun p => (lookupDagAbsId? (absIds.zip fd_sym.regions) p.1).getD 0)
    (hchild_nil : ∀ cid ∈ (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
      (lookupDagAbsId? (absIds.zip fd_sym.regions))), ctx₁.edgeChildTys cid id_p = [])
    (hpipe_child_nil : ctx₁.childTys id_p = []) :
    let pipe_r := pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe A_ext_pipe pipeLinks Bool.false r
    OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ FracMap.empty FracMap.empty pipe_r
        (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
        (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ⊢
      ∃ v_back, ⌜ρ₁.getBack id_p = some v_back⌝ ∗
        ConcreteAbsInterpDagPipeG γt E
          (initResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L muts_ret)
          (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
          (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          r (llbcDagPendingLoansListAt r fd_sym.params arg_llbcs) outerParents
          (llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc) (fd_sym.remSlotTysFor r).length
          (normalizeBackIn (fd_sym.pipeInDataTysDagAt r) fun ins => do
            let outs ← v_back (List.take (fd_sym.pipeInPendLenDagAt r) ins)
            return List.drop (fd_sym.remSlotTysFor r).length outs ++
              List.take (fd_sym.remSlotTysFor r).length outs)
          (ITree.Iris.pureShrM GF Eff) := by
  intro pipe_r
  obtain ⟨ls_mut, ls_sym, hlinks_eq, hmut_l', hsym_l'⟩ := mutBeforeSymProjDag_split hlinksOrder
  have hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true) := by
    intro l hl
    rcases hmut_l' l hl with ⟨ℓ, τ, rfl, h1 | ⟨h1, h2, _⟩⟩
    · exact ⟨ℓ, τ, rfl, .inl h1⟩
    · exact ⟨ℓ, τ, rfl, .inr ⟨h1, h2⟩⟩
  have hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ := fun l hl => by
    obtain ⟨σ, τ, rfl, _⟩ := hsym_l' l hl; exact ⟨σ, τ, rfl⟩
  have hresBor_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr, initResBorPullbackDag ctx₁ muts m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr :=
    fun _ hm _ _ v shr => initResBorPullbackDag_in ctx₁ hnd_pl hm v shr
  have hresLoan_in : ∀ m ∈ muts_ret, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr hv₁ hv₂, retResLoanPullback ctx₁ L muts_ret (L m.ℓ_ret) v shr hv₁ ⊢
        ctx₁.resLoan m.ℓ_ret v shr hv₂ :=
    fun m hm _ _ v shr hv₁ hv₂ =>
      (retResLoanPullback_in hm hnd_ret_pl v shr hv₁).trans (hctx.hresLoan_indep m.ℓ_ret v shr hv₁ hv₂)
  let remAbsRaw : RegionVar → List DataVal → IProp GF := fun r' hvs =>
    iprop(remLinksResDag γt L S_sym r' (pipeLinks r') hvs ∗
      absChildOutOutputs ctx₁ id_p (ctx₁.consumers id_p) [] ∗
      extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [])
  let remAbsShrRaw : RegionVar → IProp GF := fun _ =>
    iprop(absChildOutShrOutputs ctx₁ id_p (ctx₁.consumers id_p) ∗
      extraShrEval (edgesExtraShrOuts edges id_p))
  have hrem_eqv : ∀ hvs, remAbsRaw r hvs ⊣⊢
      dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks r hvs := by
    intro hvs
    have he_nil : ctx₁.edgeChildTys id_p id_m = [] := by
      have hc := hpipe_child_nil
      dsimp only [NestedResCtx.childTys] at hc
      rw [hcons_p] at hc
      simpa using hc
    dsimp only [remAbsRaw, dagRemAbs]
    rw [hid_p, hid_m, hcons_p]
    have ha : absChildOutOutputs (GF := GF) ctx₁ id_p [id_m] [] ⊣⊢ ctx₁.remAbs id_p id_m [] := by
      dsimp only [absChildOutOutputs]
      rw [he_nil]
      exact BI.sep_emp
    exact BI.sep_congr_right (BI.sep_congr_left ha)
  have hremShr_eqv : remAbsShrRaw r ⊣⊢
      dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds r := by
    dsimp only [remAbsShrRaw, dagRemAbsShr]
    rw [hid_p, hid_m, hcons_p]
    have ha : absChildOutShrOutputs (GF := GF) ctx₁ id_p [id_m] ⊣⊢ ctx₁.remAbsShr id_p id_m := by
      dsimp only [absChildOutShrOutputs]
      exact BI.sep_emp
    exact BI.sep_congr_left ha
  have hchild_ex : ∀ cvs : List DataVal, cvs.length = (outerParents.map Prod.snd).sum →
      concreteChildEdgesIn (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
        r outerParents cvs ⊢
        ([∗list] cid ∈ (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
          (lookupDagAbsId? (absIds.zip fd_sym.regions))), ctx₁.remAbs cid id_p []) ∗
          extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] :=
    fun cvs hcvs => retOuterChildEdge_extract hid_p hnd_op hwaits_perm hcov_in cvs hcvs
  have hchild_shr_ex :
      ([∗list] p ∈ outerParents,
        retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds p.1 r) ⊢
        ([∗list] cid ∈ (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
          (lookupDagAbsId? (absIds.zip fd_sym.regions))), ctx₁.remAbsShr cid id_p) ∗
          extraShrEval (edgesExtraShrIns edges id_p) :=
    retOuterChildEdgeShr_extract hid_p hnd_op hwaits_perm hcov_in
  have hpipe_thm := pipe_entry_to_ConcreteAbsInterpDagPipeG (GF := GF) (Eff := Eff) (γt := γt) (E := E)
    (L := L) (S := S) (S_sym := S_sym) (ρ₁ := ρ₁) (ctx₁ := ctx₁)
    (resBor := initResBorPullbackDag ctx₁ muts) (resLoan := retResLoanPullback ctx₁ L muts_ret)
    (remAbs := remAbsRaw)
    (outerChildEdge := retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
    (remAbsShr := remAbsShrRaw)
    (outerChildEdgeShr := retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
    (r := r) (id_p := id_p) (links_r := pipeLinks r) (ls_mut := ls_mut) (ls_sym := ls_sym)
    (A_ret_pipe_r := A_out_ret_pipe r) (A_ext_pipe_r := A_ext_pipe r)
    (outerWaits := ((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).filterMap
      (lookupDagAbsId? (absIds.zip fd_sym.regions)))
    (pipeEdgeOutTys := [((lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0, [])])
    (edges := edges) (muts_ret := muts_ret) (muts := muts)
    (pendingLoansIn := llbcDagPendingLoansListAt r fd_sym.params arg_llbcs)
    (pendingBorrowsOut := llbcDagPendingBorrowsAt r fd_sym.retTy v_ret_llbc)
    (outerParents := outerParents)
    (pipeInTys := (fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r))
    (remTysLen := (fd_sym.remSlotTysFor r).length)
    (nPendIn := fd_sym.pipeInPendLenDagAt r) (nRem := (fd_sym.remSlotTysFor r).length)
    hlinks_eq hmut_l hsym_l hlinksValid hnRem.symm hpipe_ret hpend_out hpipe_ext hpending_eq
    hpending_tys (congrArg List.length hpending_tys.symm) rfl hnChild_eq hL_eq hresBor_eq hresLoan_in
    (fun _ => rfl) rfl hchild_nil hpipe_child_nil hchild_ex hchild_shr_ex
  dsimp only [pipe_r, pipeRegAbsDag]
  rw [hid_p]
  refine hpipe_thm.trans ?_
  iintro ⟨%v_back, %hv_back, Hpipe⟩
  iexists v_back
  isplitl []; · ipureintro; exact hv_back
  have hnorm_eq :
      normalizeBackIn (fd_sym.pipeInDataTysDagAt r) (fun ins => do
        let outs ← v_back (List.take (fd_sym.pipeInPendLenDagAt r) ins)
        return List.drop (fd_sym.remSlotTysFor r).length outs ++
          List.take (fd_sym.remSlotTysFor r).length outs) =
      normalizeBackIn ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r))
        (fun ins => do
          let outs ← v_back (List.take (fd_sym.pipeInPendLenDagAt r) ins)
          return List.drop (fd_sym.remSlotTysFor r).length outs ++
            List.take (fd_sym.remSlotTysFor r).length outs) :=
    normalizeBackIn_append_take
      ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r))
      (((fd_sym.outerRegionsOfInnerDag r).filter (fun ρ' => fd_sym.regions.contains ρ')).flatMap
        (fun ρ' => fd_sym.dagOuterEdgeDataTysAt ρ' r))
      (fun ins' => do
        let outs ← v_back ins'
        return List.drop (fd_sym.remSlotTysFor r).length outs ++
          List.take (fd_sym.remSlotTysFor r).length outs)
  rw [hnorm_eq]
  iapply (concreteAbsInterpDagPipeG_mono_remAbs hrem_eqv hremShr_eqv)
  iexact Hpipe

theorem llbcBorrowsOutListAtNested_eq_flatMap_dag (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val},
      ps.length = vs.length →
      llbcBorrowsOutListAtNested r ps vs =
        (ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2
  | [], [], _ => rfl
  | (_, τ) :: ps, v :: vs, hlen => by
    have h1 : ∀ (τ' : Ty) (v' : LLBC.Val),
        llbcBorrowsOutAtNested r τ' v' = llbcLoansAt r τ' v' := by
      intro τ' v'
      induction τ' generalizing v' with
      | pair τ₀ τ₁ ih₀ ih₁ =>
        cases v' with
        | pair v₀ v₁ => simp only [llbcBorrowsOutAtNested, llbcLoansAt, ih₀, ih₁]
        | _ => simp [llbcBorrowsOutAtNested, llbcLoansAt]
      | refMut ρ' τ_in =>
        cases v' with
        | borrowMut ℓ' v_in => simp only [llbcBorrowsOutAtNested, llbcLoansAt]
        | _ => simp [llbcBorrowsOutAtNested, llbcLoansAt]
      | _ => cases v' <;> simp [llbcBorrowsOutAtNested, llbcLoansAt]
    simp only [llbcBorrowsOutListAtNested, List.zip_cons_cons, List.flatMap_cons,
      h1, llbcBorrowsOutListAtNested_eq_flatMap_dag r (Nat.succ.inj hlen)]

theorem outlLink_length_eq_remEdgeSlotTysFor {fd : FunDecl}
    {outlLinks : RegionVar × RegionVar → List InternalLink} {r_short r_long : RegionVar}
    (hvalid : ∀ l ∈ outlLinks (r_short, r_long), (InternalLink.dataTy r_short l).isSome = Bool.true)
    (htys : (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) =
      fd.remEdgeSlotTysFor r_short r_long) :
    (outlLinks (r_short, r_long)).length = (fd.remEdgeSlotTysFor r_short r_long).length := by
  rw [← htys]
  clear htys
  have hlen : ∀ (ls : List InternalLink),
      (∀ l ∈ ls, (InternalLink.dataTy r_short l).isSome = Bool.true) →
      ls.length = (ls.filterMap (InternalLink.dataTy r_short)).length := by
    intro ls hval
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨dt, hdt⟩ := Option.isSome_iff_exists.mp (hval l (.head _))
      simp [hdt, ih (fun x hx => hval x (.tail _ hx))]
  exact hlen _ hvalid

private theorem ownAbsEntryNested_extract_qreq_dom_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : ITree.Effect} [ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ∗
      ⌜∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ := by
  dsimp only [OwnAbsEntryNested]
  iintro ⟨Hta, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hgb, hdom, hno, hex⟩, Hraw, Hps, Hpm, Hres, Hinter⟩
  isplitl [Hta Hraw Hps Hpm Hres Hinter]
  · iframe Hta
    iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
    isplitl []; · ipureintro; exact ⟨hgb, hdom, hno, hex⟩
    iframe Hraw Hps Hpm Hres Hinter
  · ipureintro; exact hdom

private theorem edgeOutTysFor_eq_nil_of_all_empty {A : RegionAbs}
    (hall : ∀ p ∈ A.edgeOutTys, p.2 = []) (cid : AbsId) : A.edgeOutTysFor cid = [] := by
  dsimp only [RegionAbs.edgeOutTysFor]
  cases hf : A.edgeOutTys.find? (fun p => p.1 == cid) with
  | none => rfl
  | some p => exact hall p (List.mem_of_find?_eq_some hf)

private theorem pipeVals_borrowsMutData_len_dag :
    ∀ {ls_mut ls_sym : List InternalLink},
      (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
        (τ.hasBorrows = Bool.false ∨ τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)) →
      (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ) →
      (((ls_mut ++ ls_sym).flatMap InternalLink.pipeVals).flatMap activeBorrowMutTys).length = ls_mut.length := by
  intro ls_mut ls_sym hm hs
  have h1 : ((ls_mut.flatMap InternalLink.pipeVals).flatMap activeBorrowMutTys).length = ls_mut.length := by
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hm l (.head _)
      simp [InternalLink.pipeVals, activeBorrowMutTys, Val.ty, ih (fun x hx => hm x (.tail _ hx))]
  have h2 : ls_sym.flatMap InternalLink.pipeVals = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro l hl
    obtain ⟨σ, τ, rfl⟩ := hs l hl
    rfl
  simp [List.flatMap_append, h2, h1]

theorem filterMap_lookupDagAbsId?_eq_map {ids : List AbsId} {regs : List RegionVar}
    (hlen : ids.length = regs.length) (hnd : regs.Nodup) :
    ∀ {rs : List RegionVar}, (∀ r ∈ rs, r ∈ regs) →
      rs.filterMap (lookupDagAbsId? (ids.zip regs)) =
        rs.map (fun r => (lookupRegionAbsId? (ids.zip regs) r).getD 0)
  | [], _ => rfl
  | r :: rs, hsub => by
    obtain ⟨id_r, _, hl⟩ := lookupDagAbsId?_mem hlen hnd (hsub r (.head _))
    have h1 : lookupDagAbsId? (ids.zip regs) r = some id_r := hl
    have h2 : lookupRegionAbsId? (ids.zip regs) r = some id_r := hl
    simp [List.map_cons, h1, h2,
      filterMap_lookupDagAbsId?_eq_map hlen hnd (fun x hx => hsub x (.tail _ hx))]

private theorem lookupDagAbsId?_mem_zip_top {xs : List (AbsId × RegionVar)} {r : RegionVar} {id : AbsId}
    (h : lookupDagAbsId? xs r = some id) : (id, r) ∈ xs := by
  induction xs with
  | nil => simp [lookupDagAbsId?] at h
  | cons p ps ih =>
    rcases p with ⟨id', r'⟩
    dsimp only [lookupDagAbsId?, List.findSome?_cons] at h
    by_cases heq : r' == r
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      rw [beq_iff_eq.mp heq, h]; exact List.Mem.head ps
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem (id', r') (ih h)

private theorem activeBorrowMutTys_len_dag :
    ∀ (w : Val), (activeBorrowMutTys w).length = w.activeBorrowsMutData.length
  | .pair w₀ w₁ => by
    simp [activeBorrowMutTys, Val.activeBorrowsMutData, activeBorrowMutTys_len_dag w₀,
      activeBorrowMutTys_len_dag w₁]
  | .left w _ | .right w _ | .loanShr _ w => by
    simp [activeBorrowMutTys, Val.activeBorrowsMutData, activeBorrowMutTys_len_dag w]
  | .borrowMut _ _ => rfl
  | .lit _ | .bot _ | .rawPtr _ _ _ | .sym _ _ | .symB _ _
  | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl

private theorem mainVals_no_loanShr_dag {ℓ : Loan} (ls : List InternalLink) :
    ∀ w ∈ ls.flatMap InternalLink.mainVals, w.containsLoanShr ℓ = Bool.false := fun w hw => by
  obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
  cases l <;> simp [InternalLink.mainVals] at hvl; cases hvl; rfl

private theorem pipeVals_no_loanShr_dag {ℓ : Loan} (ls : List InternalLink) :
    ∀ w ∈ ls.flatMap InternalLink.pipeVals, w.containsLoanShr ℓ = Bool.false := fun w hw => by
  obtain ⟨l, _, hvl⟩ := List.mem_flatMap.mp hw
  cases l <;> simp [InternalLink.pipeVals] at hvl; cases hvl; rfl

private theorem flatMap_congr_left_dag {α β : Type _} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [h a (.head _), ih fun x hx => h x (.tail _ hx)]

private theorem params_directMut_len_dag (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      ps.length = vs.length → hvs.length = ps.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
      ((ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2).length =
        ((ps.map Prod.snd).flatMap fun τ => τ.directMutDataTysAt r).length
  | [], [], [], _, _, _ => rfl
  | _ :: _, v :: _, hv :: _, hl, hh, .cons htm₀ htm_tl => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons, List.length_append]
    have h0 := congrArg List.length (htm₀.llbcLoansAt_map_eraseTyData (r := r))
    simp only [List.length_map] at h0
    rw [h0, params_directMut_len_dag r (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl]
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hh, _ | [], [], _ :: _, _, hh, _ => by simp at hh

theorem params_projMut_len_dag (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      ps.length = vs.length → hvs.length = ps.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
      ((ps.map Prod.snd).flatMap fun τ => τ.projMutDataTysAt r).length =
        ((ps.zip vs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length ∧
      ((ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length =
        ((ps.zip vs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2).length
  | [], [], [], _, _, _ => ⟨rfl, rfl⟩
  | _ :: _, v :: _, hv :: _, hl, hh, .cons htm₀ htm_tl => by
    have ⟨ih1, ih2⟩ := params_projMut_len_dag r (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl
    have h1 := congrArg List.length (llbcMutProjSlotsAt_map_giveBackDataTy_dag (r := r) htm₀)
    have h2 := congrArg List.length (TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r) htm₀)
    simp only [List.length_map] at h1 h2
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons, List.length_append]
    exact ⟨by rw [h1, ih1], by rw [h2, ih2]⟩
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hh, _ | [], [], _ :: _, _, hh, _ => by simp at hh

private theorem params_projMut_sum_len_dag (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val} {hvs : List DataVal},
      ps.length = vs.length → hvs.length = ps.length →
      List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) ps (vs.zip hvs) →
      ((ps.map Prod.snd).flatMap fun τ => τ.projMutDataTysAt r).length +
        ((ps.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length =
        ((ps.zip vs).flatMap fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length
  | [], [], [], _, _, _ => rfl
  | _ :: _, v :: _, hv :: _, hl, hh, .cons htm₀ htm_tl => by
    have ih := params_projMut_sum_len_dag r (Nat.succ.inj hl) (Nat.succ.inj hh) htm_tl
    have h1 := congrArg List.length (llbcMutProjSlotsAt_map_giveBackDataTy_dag (r := r) htm₀)
    have h2 := congrArg List.length (TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r) htm₀)
    simp only [List.length_map] at h1 h2
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons, List.length_append]
    omega
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hh, _ | [], [], _ :: _, _, hh, _ => by simp at hh

theorem dag_main_extract_one {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : ITree.Effect} [ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx₁)
    {edges : List (HandoffEdge GF)} {fd_sym : FunDecl} {absIds pipeIds : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeafDag}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List FnRetSymBLeafDag}
    {pipeLinks : RegionVar → List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {A_sig : List RegionAbs} {v_out : Val} {Ω' : State}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap}
    (hwsDag : wellShapedDagSig fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy fd_sym.outlives = Bool.true)
    (hret' : ProjOutputDag Ω' fd_sym.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hlen_abs : absIds.length = fd_sym.regions.length)
    (hlen_pipe : pipeIds.length = fd_sym.nestedInnerRegionsDag.length)
    (hnodupReg : fd_sym.regions.Nodup) (hnd_nest : fd_sym.nestedInnerRegionsDag.Nodup)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hlen_arg : fd_sym.params.length = arg_llbcs.length)
    (hlen_hvs : arg_hvs.length = fd_sym.params.length)
    (htm_ret : TyMatchesLLBCDag fd_sym.retTy v_ret_llbc hv_ret)
    (htm_args : List.Forall₂ (fun p q => TyMatchesLLBCDag p.2 q.1 q.2) fd_sym.params (arg_llbcs.zip arg_hvs))
    (hb_ret : RetProjBundleDag L S S_sym fd_sym.retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret)
    (hb_p : InitParamsBundleDag fd_sym.params A_ext P_ext paramVals A_out_params P_out_params
      arg_llbcs arg_hvs shrArgs muts paramShrs syms symBs)
    (hnd_pl : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hL_ext : ∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl)
    (hS_ext : ∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us)
    (hmap_m_ext : ∀ m ∈ muts, initLoanExt muts paramShrs.flatten m.ℓ_ext = some m.ℓ_pl)
    (hmap_s_ext : ∀ e ∈ paramShrs.flatten,
      initLoanExt muts paramShrs.flatten e.ℓ_ext = some e.ℓ_pl ∧
      initShrExt paramShrs.flatten e.ℓ_ext = some (e.u_pl, e.hv))
    (hA_sig : A_sig =
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      buildDagAbsList fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds
        fd_sym.outerRegionsOfInnerDag fd_sym.outlives
        (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_out_ret_pipe ρ ++ P_ext ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
          (pipeLinks ρ).flatMap InternalLink.mainVals ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
          (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
          (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
          (fd_sym.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
            (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) Bool.false)
    (habs_nd : (A_sig.map RegionAbs.absId).Nodup)
    (hlinksValid : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, ∀ l ∈ pipeLinks ρ, (InternalLink.dataTy ρ l).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag,
      (pipeLinks ρ).filterMap (InternalLink.dataTy ρ) = fd_sym.remSlotTysFor ρ)
    (houter_links : ∀ ρ, ρ ∉ fd_sym.nestedInnerRegionsDag → pipeLinks ρ = [])
    (hlinksOrder : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, InternalLink.mutBeforeSymProjDag (pipeLinks ρ) = Bool.true)
    (houtlLinksValid : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        ∀ l ∈ outlLinks (r_short, r_long), (InternalLink.dataTy r_short l).isSome = Bool.true)
    (houtlLinkTys : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) = fd_sym.remEdgeSlotTysFor r_short r_long)
    (houtlLinksOrder : ∀ r_long ∈ fd_sym.regions,
      ∀ r_short ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        InternalLink.mutBeforeSymProjDag (outlLinks (r_short, r_long)) = Bool.true)
    (houtlOutLinksOrder : ∀ r_short ∈ fd_sym.regions,
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      InternalLink.mutBeforeSymProjDag
        ((fd_sym.regions.filter (fun rl => (outlChildren rl).contains r_short)).flatMap
          fun rl => outlLinks (r_short, rl)) = Bool.true)
    (houtlInLinksOrder : ∀ r_long ∈ fd_sym.regions,
      let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives
      InternalLink.mutBeforeSymProjDag
        ((outlChildren r_long).flatMap fun rs => outlLinks (rs, r_long)) = Bool.true)
    (hws_outl_sub : ∀ r_long ∈ fd_sym.regions,
      ∀ rs ∈ outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long,
        rs ∈ fd_sym.regions)
    (hnd_outl_in : ∀ r_long ∈ fd_sym.regions,
      (outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag fd_sym.outerRegionsOfInnerDag fd_sym.outlives r_long).Nodup)
    (hedges : HandoffEdgesWF (fd_sym.finalSymState v_out A_sig) edges)
    (hchildTys : ∀ P ∈ A_sig,
      (ctx₁.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx₁.consumers P.absId = P.consumers)
    (hprojs_shr : ∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hS_sym_cov : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    (hret_pmut : ∀ r hvs,
      (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
        llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = []) →
      hvs.length =
        (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
      concreteProjMut (GF := GF) γt r
        (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
          llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
        absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)
    (hret_pshr : ∀ r,
      rawShrTokBag (GF := GF) γt
          (shrTokAt r (symBs_ret.flatMap FnRetSymBLeafDag.shrRets)) ∗
        concreteProjShr γt r
          (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++
            llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
        absProjShrInputs γt S_sym (A_out_ret_main r).2)
    (hpmut_ext : ∀ r S_sym', (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length =
        ((fd_sym.params.zip arg_llbcs).flatMap fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length →
      absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
        concreteProjMut γt r
          ((fd_sym.params.zip arg_llbcs).flatMap fun q =>
            llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r S_sym', (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) ∗
          concreteProjShr γt r
            ((fd_sym.params.zip arg_llbcs).flatMap fun q =>
              adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2))
    (hqt : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      (fd_sym.finalSymState v_out A_sig).containsBorrowShrRes ℓ ∧
      ¬ (fd_sym.finalSymState v_out A_sig).containsLoanShr ℓ ∧
      optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hrf_in : ∀ e ∈ paramShrs.flatten, retShrFold shrs_ret e.ℓ_ext = none)
    (hfa_in : ∀ id_r r, (id_r, r) ∈ absIds.zip fd_sym.regions → ∀ e ∈ paramShrs.flatten, e.ρ = r →
      foldAbsFrac A_sig fracsAbsOut e.ℓ_ext = fracsAbsOut id_r e.ℓ_ext)
    {r : RegionVar} (hr : r ∈ fd_sym.regions) :
    let Ω₁ := fd_sym.finalSymState v_out A_sig
    let isInner := fd_sym.nestedInnerRegionsDag.contains r
    let id_p := (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0
    let id_m := (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0
    let main_r := mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks Bool.false r
    let outlChildren := outlivesChildrenFor fd_sym.regions fd_sym.nestedInnerRegionsDag
      fd_sym.outerRegionsOfInnerDag fd_sym.outlives
    let nestInners := fd_sym.nestedInnerRegionsDag.filter (fun ρ_in => (fd_sym.outerRegionsOfInnerDag ρ_in).contains r)
    let outlInRegs := outlChildren r
    let outlOutRegs := fd_sym.regions.filter (fun rl => (outlChildren rl).contains r)
    OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq id_m) (fracsAbsOut id_m) main_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs.flatten r) ⊢
      ∃ v_back, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpDagMainG γt E
          (initResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L muts_ret)
          (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
          (retOuterChildEdge ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (dagOutlEdge γt L S_sym ctx₁ edges fd_sym.regions absIds outlLinks)
          (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (retOuterChildEdgeShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
          (dagOutlEdgeShr ctx₁ edges fd_sym.regions absIds)
          r isInner
          (llbcLoansAt r fd_sym.retTy v_ret_llbc)
          (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
          (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
          (if isInner then (fd_sym.remSlotTysFor r).length else 0)
          (outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
          (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
          (if isInner then
            (fd_sym.params.zip arg_llbcs).flatMap (fun q =>
              llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2)
          else (fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
          (if isInner then
            (fd_sym.params.zip arg_llbcs).flatMap (fun q =>
              adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
          else (fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
          (nestInners.map fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length))
          (outlOutRegs.map fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
          (shrTokAt r shrRets) (shrTokAt r shrArgs)
          (normalizeBackIn (fd_sym.mainInDataTysDagAt r) fun ins => do
            let outs ← v_back (permMainDagIn fd_sym Ω₁ (if isInner = Bool.true then some id_p else none) id_m r ins)
            return permMainDagOut fd_sym Ω₁ id_m r ins outs)
          (ITree.Iris.pureShrM GF Eff) := by
  intro Ω₁ isInner id_p id_m main_r outlChildren nestInners outlInRegs outlOutRegs
  have hbuild_eq := buildDagAbsList_eq_flatMap_dag fd_sym absIds pipeIds
    A_out_ret_main A_ext A_out_ret_pipe P_ext pipeLinks outlLinks Bool.false
  have hmain_mem : main_r ∈ A_sig := by
    rw [hA_sig, hbuild_eq]
    refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
    by_cases h : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
    · simp only [h, ↓reduceIte]; exact .tail _ (.head _)
    · have hnf : fd_sym.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact .head _
  have hfind_m : Ω₁.findAbs? id_m = some main_r := by
    dsimp only [Ω₁, FunDecl.finalSymState, State.findAbs?, State.pushAbsList, State.set, State.empty]
    rw [State.abs_bindBotVars, State.abs_bindBotVars]
    change List.find? (fun A => A.absId == main_r.absId) A_sig = some main_r
    exact list_find?_unique_key RegionAbs.absId habs_nd hmain_mem
  have ⟨ls_mut_p, ls_sym_p, hpipe_eq, hpipe_mut_l, hpipe_sym_l'⟩ :
      ∃ ls_mut_p ls_sym_p, pipeLinks r = ls_mut_p ++ ls_sym_p ∧
        (∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
          (τ.hasBorrows = Bool.false ∨ τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)) ∧
        (∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ ∧ τ.hasShrBorrows = Bool.false) := by
    by_cases h : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
    · have hr_in : r ∈ fd_sym.nestedInnerRegionsDag := List.contains_iff_mem.mp h
      obtain ⟨lm, ls, heq, hml, hsl⟩ := mutBeforeSymProjDag_split (hlinksOrder r hr_in)
      refine ⟨lm, ls, heq, ?_, hsl⟩
      intro l hl; rcases hml l hl with ⟨ℓ, τ, rfl, h1 | ⟨h1, h2, _⟩⟩
      · exact ⟨ℓ, τ, rfl, .inl h1⟩
      · exact ⟨ℓ, τ, rfl, .inr ⟨h1, h2⟩⟩
    · have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm => h (List.contains_iff_mem.mpr hm)
      refine ⟨[], [], houter_links r hni, ?_, ?_⟩
      · intro _ hc; cases hc
      · intro _ hc; cases hc
  have hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ := fun l hl => by
    obtain ⟨σ, τ, rfl, _⟩ := hpipe_sym_l' l hl; exact ⟨σ, τ, rfl⟩
  have hid_m_reg : (lookupDagAbsId? (absIds.zip fd_sym.regions) r).getD 0 = id_m := rfl
  have hid_p_reg : (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) r).getD 0 = id_p := rfl
  have hsub_nest : ∀ ρ ∈ fd_sym.nestedInnerRegionsDag, ρ ∈ fd_sym.regions := fd_sym.nestedInnerRegionsDag_sub
  have hmain_of : ∀ ρ (hρ : ρ ∈ fd_sym.regions),
      mainRegAbsDag fd_sym absIds pipeIds A_out_ret_main A_ext pipeLinks outlLinks Bool.false ρ ∈ A_sig := by
    intro ρ hρ
    rw [hA_sig, hbuild_eq]
    refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
    by_cases h : fd_sym.nestedInnerRegionsDag.contains ρ = Bool.true
    · simp only [h, ↓reduceIte]; exact .tail _ (.head _)
    · have hnf : fd_sym.nestedInnerRegionsDag.contains ρ = Bool.false := Bool.eq_false_iff.mpr h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact .head _
  have hpipe_of : ∀ ρ (hρ : ρ ∈ fd_sym.nestedInnerRegionsDag),
      pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks Bool.false ρ ∈ A_sig := by
    intro ρ hρ
    rw [hA_sig, hbuild_eq]
    refine List.mem_flatMap.mpr ⟨ρ, hsub_nest ρ hρ, ?_⟩
    simp only [List.contains_iff_mem.mpr hρ, ↓reduceIte]
    exact .head _
  have hmain_r_eq : main_r =
      { absId := id_m, regions := [r]
        vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++
          (pipeLinks r).flatMap InternalLink.mainVals ++
          outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).flatMap InternalLink.mainVals) ++
          outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).flatMap InternalLink.pipeVals)
        projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++
          (pipeLinks r).flatMap (InternalLink.mainProjs r) ++
          outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)) ++
          outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))
        waitsOn := main_r.waitsOn, edgeOutTys := main_r.edgeOutTys, noPureShr := Bool.false } := rfl
  have hwaits_eq_r : main_r.waitsOn = (if isInner = Bool.true then [id_p] else []) ++
      outlInRegs.map (fun rs => (lookupRegionAbsId? (absIds.zip fd_sym.regions) rs).getD 0) := by
    have hmap := filterMap_lookupDagAbsId?_eq_map hlen_abs hnodupReg (hws_outl_sub r hr)
    dsimp only [main_r, mainRegAbsDag]
    by_cases h : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
    · simp only [isInner, h, ↓reduceIte, hmap]; rfl
    · have hnf : fd_sym.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr h
      simp only [isInner, hnf, Bool.false_eq_true, ↓reduceIte, hmap]; rfl
  have hcons_eq_r : main_r.consumers =
      nestInners.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in).getD 0) ++
        outlOutRegs.map (fun rl => (lookupRegionAbsId? (absIds.zip fd_sym.regions) rl).getD 0) := by
    dsimp only [RegionAbs.consumers, main_r, mainRegAbsDag]
    rw [List.map_append]
    have hnest_map : (nestInners.filterMap fun ρ_in =>
        (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in).map
          fun id_p => (id_p, ([] : List DataTy))).map Prod.fst =
        nestInners.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in).getD 0) := by
      have hsub_ni : ∀ ρ_in ∈ nestInners, ρ_in ∈ fd_sym.nestedInnerRegionsDag :=
        fun ρ_in hm => (List.mem_filter.mp hm).1
      have hgo : ∀ (xs : List RegionVar), (∀ ρ_in ∈ xs, ρ_in ∈ fd_sym.nestedInnerRegionsDag) →
          (xs.filterMap fun ρ_in =>
            (lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in).map
              fun id_p => (id_p, ([] : List DataTy))).map Prod.fst =
          xs.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in).getD 0) := by
        intro xs hsub
        induction xs with
        | nil => rfl
        | cons ρ_in rest ih =>
          obtain ⟨id_p', _, hl⟩ := lookupDagAbsId?_mem hlen_pipe hnd_nest (hsub ρ_in (.head _))
          have h1 : lookupDagAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in = some id_p' := hl
          have h2 : lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) ρ_in = some id_p' := hl
          simp [List.map_cons, h1, h2, ih (fun x hx => hsub x (.tail _ hx))]
      exact hgo nestInners hsub_ni
    have houtl_map : (outlOutRegs.filterMap fun rl =>
        (lookupDagAbsId? (absIds.zip fd_sym.regions) rl).map fun id_l => (id_l, ([] : List DataTy))).map Prod.fst =
        outlOutRegs.map (fun rl => (lookupRegionAbsId? (absIds.zip fd_sym.regions) rl).getD 0) := by
      have hsub_ol : ∀ rl ∈ outlOutRegs, rl ∈ fd_sym.regions :=
        fun rl hm => (List.mem_filter.mp hm).1
      have hgo : ∀ (xs : List RegionVar), (∀ rl ∈ xs, rl ∈ fd_sym.regions) →
          (xs.filterMap fun rl =>
            (lookupDagAbsId? (absIds.zip fd_sym.regions) rl).map fun id_l => (id_l, ([] : List DataTy))).map Prod.fst =
          xs.map (fun rl => (lookupRegionAbsId? (absIds.zip fd_sym.regions) rl).getD 0) := by
        intro xs hsub
        induction xs with
        | nil => rfl
        | cons rl rest ih =>
          obtain ⟨id_l', _, hl⟩ := lookupDagAbsId?_mem hlen_abs hnodupReg (hsub rl (.head _))
          have h1 : lookupDagAbsId? (absIds.zip fd_sym.regions) rl = some id_l' := hl
          have h2 : lookupRegionAbsId? (absIds.zip fd_sym.regions) rl = some id_l' := hl
          simp [List.map_cons, h1, h2, ih (fun x hx => hsub x (.tail _ hx))]
      exact hgo outlOutRegs hsub_ol
    rw [hnest_map, houtl_map]
  have hnd_all_ids : (absIds.zip fd_sym.regions |>.map Prod.fst).Nodup := by
    obtain ⟨h1, _, _⟩ := List.nodup_append.mp hnodupAll
    rw [List.map_fst_zip (by omega)]; exact h1
  have hnd_pipe_ids : (pipeIds.zip fd_sym.nestedInnerRegionsDag |>.map Prod.fst).Nodup := by
    obtain ⟨_, h2, _⟩ := List.nodup_append.mp hnodupAll
    rw [List.map_fst_zip (by omega)]; exact h2
  have hinj_abs : ∀ {x y : RegionVar}, x ∈ fd_sym.regions → y ∈ fd_sym.regions →
      (lookupRegionAbsId? (absIds.zip fd_sym.regions) x).getD 0 =
        (lookupRegionAbsId? (absIds.zip fd_sym.regions) y).getD 0 → x = y := by
    intro x y hx hy heq
    obtain ⟨idx, _, hlx⟩ := lookupDagAbsId?_mem hlen_abs hnodupReg hx
    obtain ⟨idy, _, hly⟩ := lookupDagAbsId?_mem hlen_abs hnodupReg hy
    have heq' : idx = idy := by
      have h1 : lookupRegionAbsId? (absIds.zip fd_sym.regions) x = some idx := hlx
      have h2 : lookupRegionAbsId? (absIds.zip fd_sym.regions) y = some idy := hly
      rw [h1, h2] at heq; exact heq
    subst heq'
    have hz1 := lookupDagAbsId?_mem_zip_top hlx
    have hz2 := lookupDagAbsId?_mem_zip_top hly
    have hf1 := list_find?_unique_key Prod.fst hnd_all_ids hz1
    have hf2 := list_find?_unique_key Prod.fst hnd_all_ids hz2
    rw [hf1] at hf2
    exact congrArg Prod.snd (Option.some.inj hf2)
  have hinj_pipe : ∀ {x y : RegionVar}, x ∈ fd_sym.nestedInnerRegionsDag → y ∈ fd_sym.nestedInnerRegionsDag →
      (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) x).getD 0 =
        (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) y).getD 0 → x = y := by
    intro x y hx hy heq
    obtain ⟨idx, _, hlx⟩ := lookupDagAbsId?_mem hlen_pipe hnd_nest hx
    obtain ⟨idy, _, hly⟩ := lookupDagAbsId?_mem hlen_pipe hnd_nest hy
    have heq' : idx = idy := by
      have h1 : lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) x = some idx := hlx
      have h2 : lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) y = some idy := hly
      rw [h1, h2] at heq; exact heq
    subst heq'
    have hz1 := lookupDagAbsId?_mem_zip_top hlx
    have hz2 := lookupDagAbsId?_mem_zip_top hly
    have hf1 := list_find?_unique_key Prod.fst hnd_pipe_ids hz1
    have hf2 := list_find?_unique_key Prod.fst hnd_pipe_ids hz2
    rw [hf1] at hf2
    exact congrArg Prod.snd (Option.some.inj hf2)
  have hdisj_pipe_abs : ∀ {x : RegionVar} {y : RegionVar},
      x ∈ fd_sym.nestedInnerRegionsDag → y ∈ fd_sym.regions →
      (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) x).getD 0 ≠
        (lookupRegionAbsId? (absIds.zip fd_sym.regions) y).getD 0 := by
    intro x y hx hy heq
    obtain ⟨idx, _, hlx⟩ := lookupDagAbsId?_mem hlen_pipe hnd_nest hx
    obtain ⟨idy, _, hly⟩ := lookupDagAbsId?_mem hlen_abs hnodupReg hy
    have heq' : idx = idy := by
      have h1 : lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegionsDag) x = some idx := hlx
      have h2 : lookupRegionAbsId? (absIds.zip fd_sym.regions) y = some idy := hly
      rw [h1, h2] at heq; exact heq
    subst heq'
    have hmx := (List.of_mem_zip (lookupDagAbsId?_mem_zip_top hlx)).1
    have hmy := (List.of_mem_zip (lookupDagAbsId?_mem_zip_top hly)).1
    exact (List.nodup_append.mp hnodupAll).2.2 idx hmy idx hmx rfl
  have hchild_m := hchildTys main_r hmain_mem
  have hnd_outl_out : outlOutRegs.Nodup :=
    (List.filter_sublist).nodup hnodupReg
  have hnd_nest_in : nestInners.Nodup :=
    (List.filter_sublist).nodup hnd_nest
  iintro ⟨Habs, Hpool⟩
  icases ownAbsEntryNested_extract_qreq_dom_dag $$ Habs with ⟨Habs, %hqreq_dom⟩
  have hB : DagMainExitHyps GF Eff γt L S S_sym ctx₁ Ω₁
      (initResBorPullbackDag ctx₁ muts) (retResLoanPullback ctx₁ L muts_ret)
      (dagRemAbs γt L S_sym ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds pipeLinks)
      (dagRemAbsShr ctx₁ edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds)
      edges fd_sym.regions fd_sym.nestedInnerRegionsDag absIds pipeIds outlLinks r isInner fd_sym
      id_p id_m (pipeLinks r) ls_mut_p ls_sym_p outlInRegs outlOutRegs
      (A_out_ret_main r).1 (A_out_ret_main r).2 (A_ext r).1 (A_ext r).2
      main_r.waitsOn main_r.edgeOutTys main_r muts_ret muts shrs_ret paramShrs.flatten
      fracsAbsReq f_pool (fracsAbsReq id_m) (fracsAbsOut id_m)
      (llbcLoansAt r fd_sym.retTy v_ret_llbc)
      (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
      (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcDagAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
      (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
      (if isInner then
        (fd_sym.params.zip arg_llbcs).flatMap (fun q =>
          llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2)
      else (fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
      (if isInner then
        (fd_sym.params.zip arg_llbcs).flatMap (fun q =>
          adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2)
      else (fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
      (if isInner then (fd_sym.remSlotTysFor r).length else 0)
      (outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
      (nestInners.map fun ρ_in => (ρ_in, (fd_sym.dagOuterEdgeDataTysAt r ρ_in).length))
      (outlOutRegs.map fun rl => (rl, (fd_sym.remEdgeSlotTysFor r rl).length))
      nestInners
      (shrTokAt r shrRets) (shrTokAt r (symBs_ret.flatMap FnRetSymBLeafDag.shrRets))
      (shrTokAt r shrArgs) (shrTokAt r (symBs.flatMap InitSymBLeafDag.shrArgs)) :=
    { hmain_r := hmain_r_eq
      hpipe_links_eq := hpipe_eq
      hpipe_mut_l := hpipe_mut_l
      hpipe_sym_l := hpipe_sym_l
      hpipe_valid := fun l hl => by
        by_cases h : fd_sym.nestedInnerRegionsDag.contains r = Bool.true
        · exact hlinksValid r (List.contains_iff_mem.mp h) l hl
        · have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm => h (List.contains_iff_mem.mpr hm)
          rw [houter_links r hni] at hl; cases hl
      hpipe_tys_eq := by
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]
          exact hlinkTys r (List.contains_iff_mem.mp h)
        · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr h
          have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm =>
            h (by dsimp only [isInner]; exact List.contains_iff_mem.mpr hm)
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, houter_links r hni]; rfl
      hpipe_rem_len := rfl
      hpipe_not_inner := fun h => houter_links r (fun hm => by
        dsimp only [isInner] at h; rw [List.contains_iff_mem.mpr hm] at h; cases h)
      houtl_in_edges := rfl
      houtl_in_flat_ord := houtlInLinksOrder r hr
      houtl_in_ord := houtlLinksOrder r hr
      houtl_in_valid := houtlLinksValid r hr
      houtl_in_tys := by
        dsimp only [FunDecl.outlInDataTysAt]
        exact flatMap_congr_left_dag (fun rs hrs => houtlLinkTys r hr rs hrs)
      houtl_out_targets := by
        apply List.map_congr_left
        intro rl hrl
        have hrl' := List.mem_filter.mp hrl
        exact congrArg (rl, ·) (outlLink_length_eq_remEdgeSlotTysFor
          (houtlLinksValid rl hrl'.1 r (List.contains_iff_mem.mp hrl'.2))
          (houtlLinkTys rl hrl'.1 r (List.contains_iff_mem.mp hrl'.2))).symm
      houtl_out_flat_ord := houtlOutLinksOrder r hr
      houtl_out_ord := fun rl hrl =>
        houtlLinksOrder rl (List.mem_filter.mp hrl).1 r (List.contains_iff_mem.mp (List.mem_filter.mp hrl).2)
      houtl_out_valid := fun rl hrl =>
        houtlLinksValid rl (List.mem_filter.mp hrl).1 r (List.contains_iff_mem.mp (List.mem_filter.mp hrl).2)
      hnest_targets := rfl
      hnest_inners_eq := rfl
      hinner_eq := rfl
      hwait_nil := fun w hw => by
        rw [hwaits_eq_r] at hw
        rcases List.mem_append.mp hw with h1 | h2
        · by_cases hi : isInner = Bool.true
          · simp only [hi, ↓reduceIte, List.mem_singleton] at h1
            subst h1
            have hr_in : r ∈ fd_sym.nestedInnerRegionsDag := by
              dsimp only [isInner] at hi; exact List.contains_iff_mem.mp hi
            have hp_m := hpipe_of r hr_in
            have hce := (hchildTys _ hp_m).2.2.1 id_m
            dsimp only [pipeRegAbsDag] at hce
            rw [hid_p_reg] at hce; rw [hce]
            exact edgeOutTysFor_eq_nil_of_all_empty (fun p hp => by simp at hp; exact congrArg Prod.snd hp) id_m
          · simp [hi] at h1
        · obtain ⟨rs, hrs, rfl⟩ := List.mem_map.mp h2
          have hrs_mem : rs ∈ fd_sym.regions := hws_outl_sub r hr rs hrs
          have hm_rs := hmain_of rs hrs_mem
          have hce := (hchildTys _ hm_rs).2.2.1 id_m
          dsimp only [mainRegAbsDag] at hce
          change ctx₁.edgeChildTys ((lookupDagAbsId? (absIds.zip fd_sym.regions) rs).getD 0) id_m = []
          rw [hce]
          refine edgeOutTysFor_eq_nil_of_all_empty (fun p hp => ?_) id_m
          rcases List.mem_append.mp hp with hp1 | hp2
          · obtain ⟨_, _, hp1⟩ := List.mem_filterMap.mp hp1
            obtain ⟨_, hp1⟩ := Option.map_eq_some_iff.mp hp1; exact (congrArg Prod.snd hp1.2).symm
          · obtain ⟨_, _, hp2⟩ := List.mem_filterMap.mp hp2
            obtain ⟨_, hp2⟩ := Option.map_eq_some_iff.mp hp2; exact (congrArg Prod.snd hp2.2).symm
      hmain_child_nil := by
        dsimp only [NestedResCtx.childTys]
        rw [List.flatMap_eq_nil_iff]
        intro cid _
        have hce := hchild_m.2.2.1 cid
        dsimp only [main_r, mainRegAbsDag] at hce
        rw [hce]
        refine edgeOutTysFor_eq_nil_of_all_empty (fun p hp => ?_) cid
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨_, _, hp1⟩ := List.mem_filterMap.mp hp1
          obtain ⟨_, hp1⟩ := Option.map_eq_some_iff.mp hp1; exact (congrArg Prod.snd hp1.2).symm
        · obtain ⟨_, _, hp2⟩ := List.mem_filterMap.mp hp2
          obtain ⟨_, hp2⟩ := Option.map_eq_some_iff.mp hp2; exact (congrArg Prod.snd hp2.2).symm
      hA_out_noBor := fun w hw => by
        rcases (hb_ret.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
        · exact List.eq_nil_of_length_eq_zero
            ((activeBorrowMutTys_len_dag e.v_in).trans (by rw [hb_ret.v_in_noBorrowMut e he]; rfl))
        · simp [activeBorrowMutTys]
      hA_ext_noLoan := fun w hw => by
        rcases (hb_p.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [activeLoanMutTys]
      hloans_mut := hb_ret.mut_llbc r
      hA_mut_out := hb_ret.mut_out r
      hbor_mut := (llbcBorrowsOutListAtNested_eq_flatMap_dag r hlen_arg).trans (hb_p.mut_llbc r)
      hA_mut_ext := hb_p.mut_ext r
      hL_mut := fun m hm => (hL_ext m.ℓ_ext m.ℓ_pl (hmap_m_ext m hm)).symm
      hresBor_out := fun _ hm v shr => initResBorPullbackDag_out ctx₁ hnd_pl hm v shr
      hresLoan_out := fun m hm v shr hv₁ hv₂ =>
        (hctx.hresLoan_indep m.ℓ_ret v shr hv₁ hv₂).trans (retResLoanPullback_out hm v shr hv₂)
      hprojs_ret_only := fun p hp => by
        obtain ⟨b, _, _, _, rfl⟩ := (hb_ret.out_projs_mem r p).mp hp; exact ⟨b.σ, b.τ, rfl⟩
      hprojs_ext_only := fun p hp => by
        rw [hb_p.ext_projs_eq] at hp
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; exact ⟨b.σ_ext, b.τ, rfl⟩
      hret_proj_len := hb_ret.projLoans_len r
      hext_proj_len := by
        have h1 := hb_p.projBorrows_len r
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]; exact h1
        · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr h
          have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm =>
            h (by dsimp only [isInner]; exact List.contains_iff_mem.mpr hm)
          have hnil := llbcDagParamMutSlotsAt_eq_nil_of_not_inner hr hni
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rw [h1]; congr 1; apply flatMap_congr_left_dag
          intro q hq; rw [hnil.1 q.1.2 (List.mem_map_of_mem (f := Prod.snd) (List.of_mem_zip hq).1), List.append_nil]
      hloans_tys := htm_ret.llbcLoansAt_map_eraseTyData
      hpmut_tys := by
        rw [List.map_append, llbcMutProjSlotsAt_map_giveBackDataTy_dag htm_ret]
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]; congr 1
          exact TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy htm_ret
        · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr h
          have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm =>
            h (by dsimp only [isInner]; exact List.contains_iff_mem.mpr hm)
          have hnil := llbcDagParamMutSlotsAt_eq_nil_of_not_inner hr hni
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, hnil.2 v_ret_llbc]; rfl
      hnD_out := by
        rw [llbcBorrowsOutListAtNested_eq_flatMap_dag r hlen_arg]
        exact params_directMut_len_dag r hlen_arg hlen_hvs htm_args
      hnP_out := by
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]
          exact params_projMut_sum_len_dag r hlen_arg hlen_hvs htm_args
        · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr h
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact (params_projMut_len_dag r hlen_arg hlen_hvs htm_args).1
      hpmut_in := fun pmut hlen => by
        by_cases h : isInner = Bool.true
        · have hr_in : r ∈ fd_sym.nestedInnerRegionsDag := by
            dsimp only [isInner] at h; exact List.contains_iff_mem.mp h
          have hne : ¬ (nestedInnerRegionsDagOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy = [] ∧
              fd_sym.outlives = []) := fun ⟨he, _⟩ => by
            change r ∈ nestedInnerRegionsDagOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy at hr_in
            rw [he] at hr_in; cases hr_in
          have hno := (wellShapedDagSig_unfold_ne hne hwsDag).2.2.2.2.2.1 r hr_in
          rcases hno.2.2.2.2 with hemp | hmay
          · have hemp' : fd_sym.retTy.nestedMutInnerDataTysAtDag r = [] := List.isEmpty_iff.mp hemp
            have hmap := TyMatchesLLBCDag.llbcDagParamMutSlotsAt_map_giveBackDataTy (r := r) htm_ret
            rw [hemp'] at hmap
            exact hret_pmut r pmut (.inr (List.map_eq_nil_iff.mp hmap)) hlen
          · exact hret_pmut r pmut (.inl (llbcMutProjSlotsAt_eq_nil_of_mayEmit_false htm_ret hmay)) hlen
        · have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm =>
            h (by dsimp only [isInner]; exact List.contains_iff_mem.mpr hm)
          have hnil := (llbcDagParamMutSlotsAt_eq_nil_of_not_inner hr hni).2 v_ret_llbc
          exact hret_pmut r pmut (.inr hnil) hlen
      hpmut_out := fun pout hlen => by
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte] at hlen ⊢
          exact hpmut_ext r S_sym hS_sym_cov pout hlen
        · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr h
          have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm =>
            h (by dsimp only [isInner]; exact List.contains_iff_mem.mpr hm)
          have hnil := (llbcDagParamMutSlotsAt_eq_nil_of_not_inner hr hni).1
          have heq_l : (fd_sym.params.zip arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) =
              (fd_sym.params.zip arg_llbcs).flatMap
                (fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2) := by
            apply flatMap_congr_left_dag; intro q hq
            rw [hnil q.1.2 (List.mem_map_of_mem (f := Prod.snd) (List.of_mem_zip hq).1), List.append_nil]
          simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
          rw [heq_l] at hlen ⊢
          exact hpmut_ext r S_sym hS_sym_cov pout hlen
      hrem_def := fun _ _ => rfl
      hremShr_def := fun _ => rfl
      hfind_m := hfind_m
      hfind_p := fun hi => by
        have hr_in : r ∈ fd_sym.nestedInnerRegionsDag := by
          dsimp only [isInner] at hi; exact List.contains_iff_mem.mp hi
        have hp_m := hpipe_of r hr_in
        dsimp only [Ω₁, FunDecl.finalSymState, State.findAbs?, State.pushAbsList, State.set, State.empty]
        rw [State.abs_bindBotVars, State.abs_bindBotVars]
        change ((List.find? (fun A => A.absId ==
          (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks Bool.false r).absId) A_sig).map
            (fun A => A.borrowsMutData.length)).getD 0 = ls_mut_p.length
        rw [list_find?_unique_key RegionAbs.absId habs_nd hp_m]
        dsimp only [Option.map, Option.getD, RegionAbs.borrowsMutData, pipeRegAbsDag]
        rw [hpipe_eq]
        have hlen_m := pipeVals_borrowsMutData_len_dag hpipe_mut_l hpipe_sym_l
        simpa [activeBorrowMutTys_len_dag] using hlen_m
      hid_m := rfl
      hwaits_eq := hwaits_eq_r
      hnd_waits := by
        have map_inj_on : ∀ {α β : Type _} {f : α → β} {xs : List α},
            xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup := by
          intro α β f xs hnd hinj
          induction xs with
          | nil => exact .nil
          | cons x xs ih =>
            obtain ⟨hx, htl⟩ := List.nodup_cons.mp hnd
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih htl fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)⟩
            obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
            exact hx ((hinj x (.head _) y (.tail _ hy) heq.symm) ▸ hy)
        rw [hwaits_eq_r]
        by_cases hi : isInner = Bool.true
        · simp only [hi, ↓reduceIte, List.cons_append, List.nil_append]
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ?_⟩
          · obtain ⟨rs, hrs, heq⟩ := List.mem_map.mp hm
            exact hdisj_pipe_abs (List.contains_iff_mem.mp hi) (hws_outl_sub r hr rs hrs) heq.symm
          · exact map_inj_on (hnd_outl_in r hr) fun x hx y hy heq => hinj_abs (hws_outl_sub r hr x hx)
              (hws_outl_sub r hr y hy) heq
        · simp only [hi, Bool.false_eq_true, ↓reduceIte, List.nil_append]
          exact map_inj_on (hnd_outl_in r hr) fun x hx y hy heq => hinj_abs (hws_outl_sub r hr x hx)
            (hws_outl_sub r hr y hy) heq
      hcov_edges := fun e he hcons => by
        obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
        dsimp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty] at hP hC
        rw [State.abs_bindBotVars, State.abs_bindBotVars] at hP hC
        have hC_eq : C = main_r := by
          have hf1 := list_find?_unique_key RegionAbs.absId habs_nd hmain_mem
          have hf2 := list_find?_unique_key RegionAbs.absId habs_nd hC
          rw [show main_r.absId = id_m from rfl] at hf1
          rw [hCid, hcons, hf1] at hf2; exact Option.some.inj hf2.symm
        subst hC_eq; exact hCw
      hpipe_cons := fun hi e he hprod => by
        have hr_in : r ∈ fd_sym.nestedInnerRegionsDag := by
          dsimp only [isInner] at hi; exact List.contains_iff_mem.mp hi
        have hp_m := hpipe_of r hr_in
        have hcp := (hchildTys _ hp_m).2.2.2
        have hp_cons : (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks Bool.false r).consumers = [id_m] := by
          simp [RegionAbs.consumers, pipeRegAbsDag, id_m]
        obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
        dsimp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty] at hP hC
        rw [State.abs_bindBotVars, State.abs_bindBotVars] at hP hC
        have hP_eq : P = pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks Bool.false r := by
          have hf1 := list_find?_unique_key RegionAbs.absId habs_nd hp_m
          have hf2 := list_find?_unique_key RegionAbs.absId habs_nd hP
          rw [hPid, hprod] at hf2; dsimp only [pipeRegAbsDag] at hf1
          rw [hid_p_reg] at hf1; rw [hf1] at hf2; exact Option.some.inj hf2.symm
        subst hP_eq
        rw [← hPid] at hCw
        have hmem_c : C.absId ∈ (pipeRegAbsDag fd_sym absIds pipeIds A_out_ret_pipe P_ext pipeLinks Bool.false r).consumers := by
          rw [← hcp]; exact (hchildTys _ hp_m).2.1 C.absId |>.mpr ⟨C, hC, rfl, hCw⟩
        rw [hp_cons, List.mem_singleton] at hmem_c
        exact hCid.symm.trans hmem_c
      hcons_perm := by
        rw [show main_r.absId = id_m from rfl] at hchild_m
        rw [hchild_m.2.2.2, hcons_eq_r]
      hcons_nil := fun cid hc => by
        rw [show main_r.absId = id_m from rfl] at hchild_m
        rw [hchild_m.2.2.1 cid]
        refine edgeOutTysFor_eq_nil_of_all_empty (fun p hp => ?_) cid
        dsimp only [main_r, mainRegAbsDag] at hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨_, _, hp1⟩ := List.mem_filterMap.mp hp1
          obtain ⟨_, hp1⟩ := Option.map_eq_some_iff.mp hp1; exact (congrArg Prod.snd hp1.2).symm
        · obtain ⟨_, _, hp2⟩ := List.mem_filterMap.mp hp2
          obtain ⟨_, hp2⟩ := Option.map_eq_some_iff.mp hp2; exact (congrArg Prod.snd hp2.2).symm
      hnd_cons := by
        have map_inj_on : ∀ {α β : Type _} {f : α → β} {xs : List α},
            xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup := by
          intro α β f xs hnd hinj
          induction xs with
          | nil => exact .nil
          | cons x xs ih =>
            obtain ⟨hx, htl⟩ := List.nodup_cons.mp hnd
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih htl fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb)⟩
            obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
            exact hx ((hinj x (.head _) y (.tail _ hy) heq.symm) ▸ hy)
        rw [List.nodup_append]
        refine ⟨?_, ?_, fun x hx y hy heq => ?_⟩
        · exact map_inj_on hnd_nest_in fun x hx y hy heq => hinj_pipe (List.mem_filter.mp hx).1
            (List.mem_filter.mp hy).1 heq
        · exact map_inj_on hnd_outl_out fun x hx y hy heq => hinj_abs (List.mem_filter.mp hx).1
            (List.mem_filter.mp hy).1 heq
        · subst heq
          obtain ⟨ρ_in, hρ_in, heq1⟩ := List.mem_map.mp hx
          obtain ⟨rl, hrl, heq2⟩ := List.mem_map.mp hy
          exact hdisj_pipe_abs (List.mem_filter.mp hρ_in).1 (List.mem_filter.mp hrl).1 (heq1.trans heq2.symm)
      hcov_out := fun p hp => by
        have hmem_c : p.1 ∈ ctx₁.consumers id_m := by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
          obtain ⟨he_m, he_p⟩ := List.mem_filter.mp he
          obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he_m
          dsimp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty] at hP hC
          rw [State.abs_bindBotVars, State.abs_bindBotVars] at hP hC
          have hP_eq : P = main_r := by
            have hf1 := list_find?_unique_key RegionAbs.absId habs_nd hmain_mem
            have hf2 := list_find?_unique_key RegionAbs.absId habs_nd hP
            rw [show main_r.absId = id_m from rfl] at hf1
            rw [hPid, beq_iff_eq.mp he_p, hf1] at hf2; exact Option.some.inj hf2.symm
          subst hP_eq
          rw [← hPid] at hCw
          exact (hchildTys main_r hmain_mem).2.1 _ |>.mpr ⟨C, hC, hCid, hCw⟩
        rw [show main_r.absId = id_m from rfl] at hchild_m
        rw [hchild_m.2.2.2, hcons_eq_r] at hmem_c
        exact List.mem_append.mp hmem_c
      hcov_shr := fun p hp => by
        have hmem_c : p.1 ∈ ctx₁.consumers id_m := by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
          obtain ⟨he_m, he_p⟩ := List.mem_filter.mp he
          obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he_m
          dsimp only [FunDecl.finalSymState, State.pushAbsList, State.set, State.empty] at hP hC
          rw [State.abs_bindBotVars, State.abs_bindBotVars] at hP hC
          have hP_eq : P = main_r := by
            have hf1 := list_find?_unique_key RegionAbs.absId habs_nd hmain_mem
            have hf2 := list_find?_unique_key RegionAbs.absId habs_nd hP
            rw [show main_r.absId = id_m from rfl] at hf1
            rw [hPid, beq_iff_eq.mp he_p, hf1] at hf2; exact Option.some.inj hf2.symm
          subst hP_eq
          rw [← hPid] at hCw
          exact (hchildTys main_r hmain_mem).2.1 _ |>.mpr ⟨C, hC, hCid, hCw⟩
        rw [show main_r.absId = id_m from rfl] at hchild_m
        rw [hchild_m.2.2.2, hcons_eq_r] at hmem_c
        exact List.mem_append.mp hmem_c
      hcls_cov := fun w hw ℓ hcls => by
        dsimp only [main_r, mainRegAbsDag] at hw
        have hno_mainVals : ∀ v ∈ (pipeLinks r).flatMap InternalLink.mainVals, v.containsLoanShr ℓ = Bool.false :=
          mainVals_no_loanShr_dag (pipeLinks r)
        have hno_outlIn : ∀ v ∈ outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).flatMap InternalLink.mainVals),
            v.containsLoanShr ℓ = Bool.false := fun v hv => by
          obtain ⟨rs, _, hv2⟩ := List.mem_flatMap.mp hv
          exact mainVals_no_loanShr_dag (outlLinks (rs, r)) v hv2
        have hno_outlOut : ∀ v ∈ outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).flatMap InternalLink.pipeVals),
            v.containsLoanShr ℓ = Bool.false := fun v hv => by
          obtain ⟨rl, _, hv2⟩ := List.mem_flatMap.mp hv
          exact pipeVals_no_loanShr_dag (outlLinks (r, rl)) v hv2
        rcases List.mem_append.mp hw with hw1 | hw4
        · rcases List.mem_append.mp hw1 with hw2 | hw3
          · rcases List.mem_append.mp hw2 with hw_ret | hw_ext
            · rcases List.mem_append.mp hw_ret with hwo | hwe
              · rcases (hb_ret.out_mem r w).mp hwo with ⟨e, he, hre, rfl⟩ | ⟨m, _, _, rfl⟩
                · have hno : e.v_in.containsLoanShr ℓ = Bool.false :=
                    (projOutputDag_val_no_loanShr hret').2 r e.ℓ_ret e.v_in
                      (by rw [hb_ret.out_mem r _]; exact .inl ⟨e, he, hre, rfl⟩) ℓ
                  have heq : ℓ = e.ℓ_ret := by simpa [Val.containsLoanShr, hno] using hcls
                  subst heq
                  exact List.mem_append_left _ (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hre⟩, rfl⟩)
                · cases hcls
              · rcases (hb_p.ext_mem r w).mp hwe with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hcls
            · rw [hno_mainVals w hw_ext] at hcls; cases hcls
          · rw [hno_outlIn w hw3] at hcls; cases hcls
        · rw [hno_outlOut w hw4] at hcls; cases hcls
      hdisj_A_shr := fun w hw e hei hre => by
        dsimp only [main_r, mainRegAbsDag] at hw
        rcases List.mem_append.mp hw with hw1 | hw4
        · rcases List.mem_append.mp hw1 with hw2 | hw3
          · rcases List.mem_append.mp hw2 with hw_ret | hw_ext
            · rcases List.mem_append.mp hw_ret with hwo | hwe
              · rcases (hb_ret.out_mem r w).mp hwo with ⟨er, her, hrer, rfl⟩ | ⟨_, _, _, rfl⟩
                · have hno := (projOutputDag_val_no_loanShr hret').2 r er.ℓ_ret er.v_in
                    (by rw [hb_ret.out_mem r _]; exact .inl ⟨er, her, hrer, rfl⟩)
                  simp [Val.containsLoanShr, hno]
                  exact fun h => hdisj_ri er her e hei h.symm
                · rfl
              · rcases (hb_p.ext_mem r w).mp hwe with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
            · exact mainVals_no_loanShr_dag (pipeLinks r) w hw_ext
          · obtain ⟨rs, _, hv2⟩ := List.mem_flatMap.mp hw3
            exact mainVals_no_loanShr_dag (outlLinks (rs, r)) w hv2
        · obtain ⟨rl, _, hv2⟩ := List.mem_flatMap.mp hw4
          exact pipeVals_no_loanShr_dag (outlLinks (r, rl)) w hv2
      hLS_ret := hb_ret.shr_LS
      hLS_ext := fun e hei => ⟨hL_ext e.ℓ_ext e.ℓ_pl (hmap_s_ext e hei).1,
        hS_ext e.ℓ_ext (e.u_pl, e.hv) (hmap_s_ext e hei).2⟩
      hnd_ret := hb_ret.shrs_nodup
      hnd_ext := hb_p.shrs_ext_nodup
      hdisj_ri := hdisj_ri
      hreq_le := fun ℓ => by
        cases hq : fracsAbsReq id_m ℓ with
        | none => exact optQpLe_none _
        | some qr =>
          have hcls : main_r.containsLoanShr ℓ = Bool.true := hqreq_dom ℓ (by rw [hq]; rfl)
          obtain ⟨w, hw_mem, hw_cls⟩ := List.any_eq_true.mp hcls
          have hℓ_ret : ℓ ∈ ((shrs_ret.filter fun e => e.ρ == r).map RetShrLeaf.ℓ_ret) := by
            have hmain_vals : ∀ v ∈ main_r.vals, v.containsLoanShr ℓ = Bool.true →
                ∃ er ∈ shrs_ret, er.ρ = r ∧ ℓ = er.ℓ_ret := by
              intro v hv hc
              dsimp only [main_r, mainRegAbsDag] at hv
              rcases List.mem_append.mp hv with hv1 | hv4
              · rcases List.mem_append.mp hv1 with hv2 | hv3
                · rcases List.mem_append.mp hv2 with hv_ret | hv_ext
                  · rcases List.mem_append.mp hv_ret with hvo | hve
                    · rcases (hb_ret.out_mem r v).mp hvo with ⟨er, her, hrer, rfl⟩ | ⟨_, _, _, rfl⟩
                      · have hno := (projOutputDag_val_no_loanShr hret').2 r er.ℓ_ret er.v_in
                          (by rw [hb_ret.out_mem r _]; exact .inl ⟨er, her, hrer, rfl⟩)
                        exact ⟨er, her, hrer, by simpa [Val.containsLoanShr, hno] using hc⟩
                      · cases hc
                    · rcases (hb_p.ext_mem r v).mp hve with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hc
                  · rw [mainVals_no_loanShr_dag (pipeLinks r) v hv_ext] at hc; cases hc
                · obtain ⟨rs, _, hv2⟩ := List.mem_flatMap.mp hv3
                  rw [mainVals_no_loanShr_dag (outlLinks (rs, r)) v hv2] at hc; cases hc
              · obtain ⟨rl, _, hv2⟩ := List.mem_flatMap.mp hv4
                rw [pipeVals_no_loanShr_dag (outlLinks (r, rl)) v hv2] at hc; cases hc
            obtain ⟨er, her, hrer, rfl⟩ := hmain_vals w hw_mem hw_cls
            exact List.mem_map.mpr ⟨er, List.mem_filter.mpr ⟨her, beq_iff_eq.mpr hrer⟩, rfl⟩
          dsimp only [FracMap.add, regionPoolInFrac]
          simp only [hℓ_ret, ↓reduceIte, ← hq]
          change optQpLe (fracsAbsReq id_m ℓ)
            (optQpAdd (optQpSub (fracsAbsReq id_m ℓ) (retShrFold (shrs_ret.filter fun x => x.ρ == r) ℓ))
              (retShrFold (shrs_ret.filter fun x => x.ρ == r) ℓ))
          rw [optQpLe_iff_nfrac, optToNFrac_add, optToNFrac_sub]
          intro p
          change ((optToNFrac (fracsAbsReq id_m ℓ)).fn p).val ≤
            (Qnn.sub ((optToNFrac (fracsAbsReq id_m ℓ)).fn p)
                ((optToNFrac (retShrFold (shrs_ret.filter fun x => x.ρ == r) ℓ)).fn p) +
              (optToNFrac (retShrFold (shrs_ret.filter fun x => x.ρ == r) ℓ)).fn p).val
          by_cases hlt : ((optToNFrac (retShrFold (shrs_ret.filter fun x => x.ρ == r) ℓ)).fn p).val <
              ((optToNFrac (fracsAbsReq id_m ℓ)).fn p).val
          · simp [Qnn.sub, hlt]; grind
          · simp [Qnn.sub, hlt]; grind
      hout_sum := fun e hei hre => by
        dsimp only [regionPoolInFrac]
        have hnot_ret : e.ℓ_ext ∉ ((shrs_ret.filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret) := by
          intro hm
          obtain ⟨er, her_f, her_eq⟩ := List.mem_map.mp hm
          exact hdisj_ri er (List.mem_filter.mp her_f).1 e hei her_eq
        have hmem_ext : e.ℓ_ext ∈ ((paramShrs.flatten.filter fun x => x.ρ == r).map InitShrLeaf.ℓ_ext) :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hei, beq_iff_eq.mpr hre⟩, rfl⟩
        simp only [hnot_ret, ↓reduceIte, hmem_ext]
        have h_ext_q : shrExtFullFold paramShrs.flatten e.ℓ_ext = some e.q.toShrFrac := by
          rw [shrExtFullFold_apply_ns hb_p.shrs_ext_nodup,
            list_find?_unique_key InitShrLeaf.ℓ_ext hb_p.shrs_ext_nodup hei]; rfl
        have hft := (hqt e.ℓ_ext e.q.toShrFrac h_ext_q).2.2
        have hz_r : (id_m, r) ∈ absIds.zip fd_sym.regions := by
          obtain ⟨id', _, hl⟩ := lookupDagAbsId?_mem hlen_abs hnodupReg hr
          have hid : id_m = id' := by simp [id_m, hl]
          rw [hid]; exact lookupDagAbsId?_mem_zip_top hl
        rw [hrf_in e hei, hfa_in id_m r hz_r e hei hre] at hft
        simpa [optQpAdd] using hft
      hshr_perm_in := by
        have h1 := shrTokAt_perm r hb_ret.shrRets_perm
        rw [shrTokAt_append_ns] at h1
        simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
      hshr_perm_out := by
        have h1 := shrTokAt_perm r hb_p.shrArgs_perm
        rw [shrTokAt_append_ns] at h1
        simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
      hpshr_in := hret_pshr r
      hpshr_out := by
        by_cases h : isInner = Bool.true
        · simp only [h, ↓reduceIte]; exact hpshr_ext r S_sym hS_sym_cov
        · have hnf : isInner = Bool.false := Bool.eq_false_iff.mpr h
          have hni : r ∉ fd_sym.nestedInnerRegionsDag := fun hm =>
            h (by dsimp only [isInner]; exact List.contains_iff_mem.mpr hm)
          have hnil := (llbcDagAdtShrSlotsAt_eq_nil_of_not_inner hr hni).1
          have heq_l : (fd_sym.params.zip arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2) =
              (fd_sym.params.zip arg_llbcs).flatMap
                (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) := by
            apply flatMap_congr_left_dag; intro q hq
            rw [hnil q.1.2 (List.mem_map_of_mem (f := Prod.snd) (List.of_mem_zip hq).1), List.append_nil]
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          rw [heq_l]
          exact hpshr_ext r S_sym hS_sym_cov
      hlinks_shr_in := fun _ => by
        isplitl []
        · iapply (absProjShrInputs_symProjLinks_intro (r := r) (ls := ls_sym_p) fun σ τ hsym => ?_)
          have hp_mem : .projLoans σ τ [r] ∈ main_r.projs := by
            dsimp only [main_r, mainRegAbsDag]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
            refine List.mem_flatMap.mpr ⟨.symProj σ τ, ?_, by simp [InternalLink.mainProjs]⟩
            rw [hpipe_eq]; exact List.mem_append_right _ hsym
          obtain ⟨sr, hsr, hok⟩ := hprojs_shr main_r hmain_mem (.projLoans σ τ [r]) hp_mem rfl
          have hnoshr : τ.hasShrBorrows = Bool.false := by
            obtain ⟨σ', τ', hsp, hns⟩ := hpipe_sym_l' _ hsym
            cases hsp; exact hns
          exact ⟨sr, hsr, hnoshr, hok hnoshr⟩
        · clear hfind_m
          have h_each : ∀ (qs : List RegionVar), (∀ rs ∈ qs, rs ∈ outlInRegs) →
              ⊢ absProjShrInputs (GF := GF) γt S_sym
                (qs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)) := by
            intro qs hqs
            induction qs with
            | nil => simp [absProjShrInputs]; ipureintro; trivial
            | cons rs rss ih =>
              simp only [List.flatMap_cons]
              iapply (absProjShrInputs_append _ _).mpr
              isplitl []
              · have hrs := hqs rs (.head _)
                iapply (absProjShrInputs_symProjLinks_intro (r := rs) (ls := outlLinks (rs, r)) fun σ τ hsym => ?_)
                have hp_mem : .projLoans σ τ [rs] ∈ main_r.projs := by
                  dsimp only [main_r, mainRegAbsDag]
                  refine List.mem_append_left _ (List.mem_append_right _ ?_)
                  exact List.mem_flatMap.mpr ⟨rs, hrs, List.mem_flatMap.mpr ⟨.symProj σ τ, hsym, by simp [InternalLink.mainProjs]⟩⟩
                obtain ⟨sr, hsr, hok⟩ := hprojs_shr main_r hmain_mem (.projLoans σ τ [rs]) hp_mem rfl
                obtain ⟨lm', ls', heq', hml', hsl'⟩ := mutBeforeSymProjDag_split (houtlLinksOrder r hr rs hrs)
                rw [heq'] at hsym
                have hnoshr : τ.hasShrBorrows = Bool.false := by
                  rcases List.mem_append.mp hsym with h1 | h2
                  · obtain ⟨_, _, hbad, _⟩ := hml' _ h1; cases hbad
                  · obtain ⟨σ', τ', hsp, hns⟩ := hsl' _ h2; cases hsp; exact hns
                exact ⟨sr, hsr, hnoshr, hok hnoshr⟩
              · exact ih fun x hx => hqs x (.tail _ hx)
          exact h_each outlInRegs fun _ h => h }
  iapply main_entry_to_ConcreteAbsInterpDagMainG hB
  iframe Habs Hpool

end DagRegionsSplitExtract

