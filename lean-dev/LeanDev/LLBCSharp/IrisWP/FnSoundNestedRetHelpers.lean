import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedMultiWait
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetBridge
import LeanDev.LLBCSharp.IrisWP.OwnStateNestedShrSpine
import LeanDev.LLBCSharp.StateWF.PanicWF

/-!
# Stage 1b Nested-Return Integration Helpers (`FnSoundNestedRetHelpers`)

Small standalone helper lemmas used by `FnSoundNestedMain`:
1. `llbcNestedRetMutProjSlotsAt_map_giveBackDataTy` &
   `concreteAbsInterpMainNestedG_normalizeBackIn_ret`: normalize `main_r` inputs onto
   `τ_ret.mutBorrowDataTysAt r ++ τ_ret.nestedMutInnerDataTysAt r ++ remTys`.
2. `toDataTupleD_fromDataTupleD_append_take` & `normalizeBackIn_append_take`: bridge
   `FnSoundNestedRetPipe`'s `pipeInTys` normalization onto `fd.pipeInDataTysAt r`.
3. `retResLoanPullbackSpine` + `concreteAbsInterpOuterNestedG_add_shrSpineOK`: enrich
   `retResLoanPullback` with `ShrSpineOK m.τ v = true` extracted from `absMutLoanInputsNested`.
4. `concreteAbsInterpPipeG_lift_pureShr_noShr`: upgrade `ConcreteAbsInterpPipeG` from
   `pureShrM GF Eff` (with `retResLoanPullback`) to `targetPure` (with `retResLoanPullbackSpine`)
   when either `pureShrM GF Eff = true` or `pendingBorrowsOut` has `hasShrBorrows = false`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Nested Return `main_r` Input Normalization -/

section MainNormRet

theorem llbcNestedRetMutProjSlotsAt_map_giveBackDataTy {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      TyMatchesLLBC τ v hv →
      (llbcNestedRetMutProjSlotsAt r τ v).map (fun p => giveBackDataTy [r] p.1) =
        τ.nestedMutInnerDataTysAt r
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
    rw [h1 hnb, h2 hnb, List.map_nil]
  | _, _, _, .pair h₀ h₁ => by
    simp [llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt, Ty.nestedMutInnerDataTysAt,
      List.map_append, llbcNestedRetMutProjSlotsAt_map_giveBackDataTy h₀,
      llbcNestedRetMutProjSlotsAt_map_giveBackDataTy h₁]
  | .refMut ρ' τ_in, .borrowMut _ _, _, .mut _ _
  | .refMut ρ' τ_in, .borrowMut _ _, _, .mutProj _ _ _ => by
    dsimp only [llbcNestedRetMutProjSlotsAt, llbcNestedParamMutSlotsAt, Ty.nestedMutInnerDataTysAt]
    by_cases hc : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
    · simp only [hc, ↓reduceIte]
      cases hgb : giveBackDataTy? [r] τ_in with
      | none => rfl
      | some dty => simp [giveBackDataTy, hgb]
    · have hcf : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  | _, _, _, .shr _ | _, _, _, .shrProj _ _ _ | _, _, _, .left _ _
  | _, _, _, .right _ _ | _, _, _, .adt _ _ _ _ => rfl

private theorem absMutLoanInputs_extract_dataValHasTy_rh {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      absMutLoanInputs (GF := GF) γt L slots hvs ⊢
        absMutLoanInputs γt L slots hvs ∗ ⌜List.Forall₂ DataValHasTy hvs (slots.map fun p => eraseTyData p.2)⌝
  | [], [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], _ :: _ | _ :: _, [] => BI.false_elim
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [absMutLoanInputs, List.map_cons]
    iintro ⟨⟨%v_in, Hpt, %hp⟩, Htl⟩
    icases absMutLoanInputs_extract_dataValHasTy_rh (slots := rest) (hvs := hvs) $$ Htl with ⟨Htl', %hfa⟩
    isplitl [Hpt Htl']
    · isplitl [Hpt]
      · iexists v_in; isplitl [Hpt]; · iexact Hpt
        · ipureintro; exact hp
      · iexact Htl'
    · ipureintro; exact .cons hp.valHasType hfa

theorem concreteAbsInterpMainNestedG_normalizeBackIn_ret
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {τ_ret : Ty} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (htm_ret : TyMatchesLLBC τ_ret v_ret_llbc hv_ret)
    {loansIn : List (LLBC.Loan × Ty)}
    (hloans_eq : loansIn = llbcLoansAt r τ_ret v_ret_llbc)
    {projMutIn projShrIn : List (Ty × LLBC.Val)}
    (hproj_eq : projMutIn =
      llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc)
    {remTys : List DataTy}
    (hrem_dvs : ∀ hvs, remAbs r hvs ⊢
      remAbs r hvs ∗ ⌜List.Forall₂ DataValHasTy hvs remTys⌝)
    {inTys : List DataTy}
    (hinTys_eq : inTys = τ_ret.mutBorrowDataTysAt r ++ τ_ret.nestedMutInnerDataTysAt r ++ remTys)
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpMainNestedG (GF := GF) γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTys.length
        borrowsOut projMutOut projShrOut shrIn shrOut v_back pureShr ⊢
      ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTys.length
        borrowsOut projMutOut projShrOut shrIn shrOut (normalizeBackIn inTys v_back) pureShr := by
  subst hloans_eq hproj_eq
  dsimp only [ConcreteAbsInterpMainNestedG]
  iintro H
  isplit
  · iintro %hp Hshr Hps Hrem_shr
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hp
    ihave Hl2 := Hl1 $$ Hshr
    ihave Hl3 := Hl2 $$ Hps
    iapply Hl3; iexact Hrem_shr
  · iintro %mainIns %Φ_panic %Ψ %hlen Hwp Hmut Hpmut Hrem Hrem_shr Hraw Hps
    icases absMutLoanInputs_extract_dataValHasTy_rh $$ Hmut with ⟨Hmut', %hfa_loans⟩
    rw [llbcLoansAt_map_eraseTyData htm_ret] at hfa_loans
    icases concreteProjMut_extract_dataValHasTy γt r
        (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc)
        ((mainIns.take ((llbcLoansAt r τ_ret v_ret_llbc).length +
          (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc).length)).drop
          (llbcLoansAt r τ_ret v_ret_llbc).length) $$ Hpmut with ⟨Hpmut', %hfa_proj⟩
    have hpmut_tys :
        (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc).map
          (fun p => giveBackDataTy [r] p.1) =
        τ_ret.projMutDataTysAt r ++ τ_ret.nestedMutInnerDataTysAt r := by
      rw [List.map_append, llbcMutProjSlotsAt_map_giveBackDataTy htm_ret,
        llbcNestedRetMutProjSlotsAt_map_giveBackDataTy htm_ret]
    rw [hpmut_tys] at hfa_proj
    icases (hrem_dvs (mainIns.drop ((llbcLoansAt r τ_ret v_ret_llbc).length +
        (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc).length))) $$ Hrem
      with ⟨Hrem', %hfa_rem⟩
    have hfa_all : List.Forall₂ DataValHasTy mainIns inTys := by
      have hsplit : mainIns =
          mainIns.take (llbcLoansAt r τ_ret v_ret_llbc).length ++
          ((mainIns.take ((llbcLoansAt r τ_ret v_ret_llbc).length +
              (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc).length)).drop
            (llbcLoansAt r τ_ret v_ret_llbc).length ++
           mainIns.drop ((llbcLoansAt r τ_ret v_ret_llbc).length +
            (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc).length)) := by
        rw [← List.append_assoc, List.drop_take, Nat.add_sub_cancel_left]
        have hdrop_eq : mainIns.drop ((llbcLoansAt r τ_ret v_ret_llbc).length +
              (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc).length) =
            (mainIns.drop (llbcLoansAt r τ_ret v_ret_llbc).length).drop
              (llbcMutProjSlotsAt r τ_ret v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r τ_ret v_ret_llbc).length := by
          rw [List.drop_drop, Nat.add_comm]
        rw [List.append_assoc, hdrop_eq, List.take_append_drop, List.take_append_drop]
      rw [hsplit, hinTys_eq, Ty.mutBorrowDataTysAt]
      simpa [List.append_assoc, List.length_append] using
        hfa_loans.append (hfa_proj.append hfa_rem)
    rw [normalizeBackIn_of_forall2 v_back hfa_all]
    ihave Hr := BI.and_elim_r $$ H
    ihave Hr1 := Hr $$ []
    · ipureintro; exact hlen
    ihave Hr2 := Hr1 $$ Hwp
    ihave Hr3 := Hr2 $$ Hmut'
    ihave Hr4 := Hr3 $$ Hpmut'
    ihave Hr5 := Hr4 $$ Hrem'
    ihave Hr5s := Hr5 $$ Hrem_shr
    ihave Hr6 := Hr5s $$ Hraw
    iapply Hr6; iexact Hps

end MainNormRet

/-! ## Section 2: `pipe_r` Prefix Normalization Bridge -/

section PipeNormBridge

theorem toDataTupleD_fromDataTupleD_append_take :
    ∀ (inTys₀ inTys₁ : List DataTy) (dvs : List DataVal),
      (toDataTupleD (inTys₀ ++ inTys₁) (fromDataTupleD (inTys₀ ++ inTys₁) dvs)).take inTys₀.length =
        toDataTupleD inTys₀ (fromDataTupleD inTys₀ dvs)
  | [], _, _ => rfl
  | [τ], [], dvs => by simp [fromDataTupleD, toDataTupleD]
  | [τ], τ₁ :: ts, dvs => by
    simp [fromDataTupleD, toDataTupleD]
  | τ :: τ₁ :: rest, bs, dvs => by
    have ih := toDataTupleD_fromDataTupleD_append_take (τ₁ :: rest) bs dvs.tail
    simp only [List.cons_append, fromDataTupleD, toDataTupleD, List.length_cons, List.take_succ_cons]
    exact congrArg (toDataValD τ (fromDataValD τ (dvs.headD (defaultValOfDataTy τ))) :: ·) ih

private theorem toDataTupleD_length_rh :
    ∀ (τs : List DataTy) (x : EraseTupleD τs), (toDataTupleD τs x).length = τs.length
  | [], _ => rfl
  | [τ], _ => rfl
  | _ :: τ₁ :: ts, x => by
    simp only [toDataTupleD, List.length_cons, toDataTupleD_length_rh (τ₁ :: ts) x.2]

theorem normalizeBackIn_append_take {E : LeanDev.ITree.Effect}
    (inTys₀ inTys₁ : List DataTy) (b : BackClosure E) :
    normalizeBackIn (inTys₀ ++ inTys₁) (fun ins => b (ins.take inTys₀.length)) =
      normalizeBackIn inTys₀ (fun ins => b (ins.take inTys₀.length)) := by
  funext ins
  dsimp only [normalizeBackIn]
  rw [toDataTupleD_fromDataTupleD_append_take,
    List.take_of_length_le (Nat.le_of_eq (toDataTupleD_length_rh inTys₀ _))]

end PipeNormBridge

/-! ## Section 3: `retResLoanPullbackSpine` and `outer` Spine Extraction -/

section OuterSpine

def retResLoanPullbackSpine {GF : BundledGFunctors}
    (ctx₁ : NestedResCtx GF) (L : Loan → LLBC.Loan) (muts_ret : List RetMutLeaf)
    (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) (hv : DataVal) : IProp GF :=
  iprop(∃ m : RetMutLeaf,
    ⌜m ∈ muts_ret ∧ L m.ℓ_ret = ℓ_pl ∧
      (isNestedMutSlot m.τ = Bool.true → ShrSpineOK m.τ v = Bool.true)⌝ ∗
    ctx₁.resLoan m.ℓ_ret v shr hv)

theorem retResLoanPullbackSpine_to_pullback {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) (hv : DataVal) :
    retResLoanPullbackSpine ctx₁ L muts_ret ℓ_pl v shr hv ⊢
      retResLoanPullback ctx₁ L muts_ret ℓ_pl v shr hv := by
  dsimp only [retResLoanPullbackSpine, retResLoanPullback]
  iintro ⟨%m, %⟨hm, hL, _⟩, Hres⟩
  iexists m; isplitl []; · ipureintro; exact ⟨hm, hL⟩
  · iexact Hres

theorem retResLoanPullbackSpine_indep {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    (hindep : ∀ ℓ v shr hv₁ hv₂, ctx₁.resLoan ℓ v shr hv₁ ⊢ ctx₁.resLoan ℓ v shr hv₂) :
    ∀ ℓ v shr hv₁ hv₂,
      retResLoanPullbackSpine ctx₁ L muts_ret ℓ v shr hv₁ ⊢
        retResLoanPullbackSpine ctx₁ L muts_ret ℓ v shr hv₂ := by
  intro ℓ v shr hv₁ hv₂
  dsimp only [retResLoanPullbackSpine]
  iintro ⟨%m, %hm, Hres⟩
  iexists m; isplitl []; · ipureintro; exact hm
  · iapply (hindep m.ℓ_ret v shr hv₁ hv₂); iexact Hres

theorem retResLoanPullbackSpine_dup {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    (hdup : ∀ ℓ v shr hv, ctx₁.resLoan ℓ v shr hv ⊢ ctx₁.resLoan ℓ v shr hv ∗ ctx₁.resLoan ℓ v shr hv)
    (ℓ_pl : LLBC.Loan) (v : LLBC.Val) (shr : ShrList) (hv : DataVal) :
    retResLoanPullbackSpine ctx₁ L muts_ret ℓ_pl v shr hv ⊢
      retResLoanPullbackSpine ctx₁ L muts_ret ℓ_pl v shr hv ∗
      retResLoanPullbackSpine ctx₁ L muts_ret ℓ_pl v shr hv := by
  dsimp only [retResLoanPullbackSpine]
  iintro ⟨%m, %hm, Hres⟩
  ihave ⟨Hres₁, Hres₂⟩ := (hdup m.ℓ_ret v shr hv) $$ Hres
  isplitl [Hres₁]
  · iexists m; isplitl []; · ipureintro; exact hm
    · iexact Hres₁
  · iexists m; isplitl []; · ipureintro; exact hm
    · iexact Hres₂

theorem hasShrBorrows_false_llbcLoansAt {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {ℓ : LLBC.Loan} {τ_m : Ty},
      τ.hasShrBorrows = Bool.false →
      (ℓ, τ_m) ∈ llbcLoansAt r τ v →
      τ_m.hasShrBorrows = Bool.false := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v ℓ τ_m hno hm
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at hno
      simp only [llbcLoansAt, List.mem_append] at hm
      rcases hm with h0 | h1
      · exact ih₀ hno.1 h0
      · exact ih₁ hno.2 h1
    | _ => simp [llbcLoansAt] at hm
  | refMut ρ' τ_in =>
    intro v ℓ τ_m hno hm
    cases v with
    | borrowMut ℓ' _ =>
      simp only [Ty.hasShrBorrows] at hno
      dsimp only [llbcLoansAt] at hm
      split at hm
      · cases List.mem_singleton.mp hm; exact hno
      · cases hm
    | _ => simp [llbcLoansAt] at hm
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v ℓ τ_m _ hm
    cases v <;> simp [llbcLoansAt] at hm

private def NestedInsSpineOK : List (LLBC.Loan × Ty) → List (LLBC.Val × ShrList) → Prop
  | [], [] => True
  | (_, τ) :: rest, nestedIns =>
      if isNestedMutSlot τ then
        match nestedIns with
        | (v_gb, _) :: resRest =>
            (τ.hasShrBorrows = Bool.false → ShrSpineOK τ v_gb = Bool.true) ∧
              NestedInsSpineOK rest resRest
        | [] => False
      else NestedInsSpineOK rest nestedIns
  | _, _ => False

private theorem absMutLoanInputsNested_extract_spineOK {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        absMutLoanInputsNested γt L slots hvs nestedIns ∗ ⌜NestedInsSpineOK slots nestedIns⌝
  | [], [], [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; trivial
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ => BI.false_elim
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns => by
    dsimp only [absMutLoanInputsNested, NestedInsSpineOK]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => exact BI.false_elim
      | cons p resRest =>
        dsimp only
        iintro ⟨⟨Hpt, Hbag, %⟨hsym, hsh⟩⟩, Htl⟩
        icases absMutLoanInputsNested_extract_spineOK (slots := rest) (hvs := hvs)
          (nestedIns := resRest) $$ Htl with ⟨Htl', %hok⟩
        isplitl [Hpt Hbag Htl']
        · isplitl [Hpt Hbag]
          · iframe Hpt Hbag; ipureintro; exact ⟨hsym, hsh⟩
          · iexact Htl'
        · ipureintro
          exact ⟨fun hns => ShrSpineOK_of_SymTyMatchesOwn hsym hns, hok⟩
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%v_in, Hpt, %hp⟩, Htl⟩
      icases absMutLoanInputsNested_extract_spineOK (slots := rest) (hvs := hvs)
        (nestedIns := nestedIns) $$ Htl with ⟨Htl', %hok⟩
      isplitl [Hpt Htl']
      · isplitl [Hpt]
        · iexists v_in; isplitl [Hpt]; · iexact Hpt
          · ipureintro; exact hp
        · iexact Htl'
      · ipureintro; exact hok

private theorem nodup_map_inj_eq_rh {α β : Type _} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b : α}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hnd, a, b, ha, hb, hfab => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnot (hfab ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnot (hfab.symm ▸ List.mem_map_of_mem ha'))
    · exact nodup_map_inj_eq_rh hnd' ha' hb' hfab

private theorem absNestedLoanResiduals_upgrade_spine {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan}
    {muts_ret : List RetMutLeaf} {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    (hnd_ret : (muts_ret.map (fun m => L m.ℓ_ret)).Nodup) :
    ∀ {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      NestedInsSpineOK slots nestedIns →
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → p.2.hasShrBorrows = Bool.false) →
      (∀ p ∈ slots, ∃ m ∈ muts_ret, L m.ℓ_ret = p.1 ∧ m.τ = p.2) →
      absNestedLoanResiduals (mkConcreteResCtx resBor (retResLoanPullback ctx₁ L muts_ret))
          slots hvs nestedIns ⊢
        absNestedLoanResiduals (mkConcreteResCtx resBor (retResLoanPullbackSpine ctx₁ L muts_ret))
          slots hvs nestedIns
  | [], [], [], _, _, _ => .rfl
  | [], [], _ :: _, _, _, _ | [], _ :: _, _, _, _, _ | _ :: _, [], _, _, _, _ => BI.false_elim
  | (ℓ_pl, τ) :: rest, hv :: hvs, nestedIns, hok, hno, hmem => by
    dsimp only [NestedInsSpineOK] at hok
    dsimp only [absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte] at hok ⊢
      cases nestedIns with
      | nil => exact absurd hok id
      | cons p resRest =>
        dsimp only [mkConcreteResCtx]
        obtain ⟨m, hm_mem, hL_m, hτ_m⟩ := hmem (ℓ_pl, τ) (.head _)
        have hsp : ShrSpineOK τ p.1 = Bool.true := hok.1 (hno (ℓ_pl, τ) (.head _) hn)
        have hhd : retResLoanPullback ctx₁ L muts_ret ℓ_pl p.1 p.2 hv ⊢
            retResLoanPullbackSpine ctx₁ L muts_ret ℓ_pl p.1 p.2 hv := by
          dsimp only [retResLoanPullback, retResLoanPullbackSpine]
          iintro ⟨%m', %⟨hm'_mem, hL_m'⟩, Hres⟩
          have heq : m' = m := nodup_map_inj_eq_rh hnd_ret hm'_mem hm_mem (hL_m'.trans hL_m.symm)
          subst heq
          iexists m'
          isplitl []
          · ipureintro; exact ⟨hm'_mem, hL_m', fun _ => hτ_m.symm ▸ hsp⟩
          · iexact Hres
        exact BI.sep_mono hhd (absNestedLoanResiduals_upgrade_spine hnd_ret hok.2
          (fun q hq => hno q (.tail _ hq)) (fun q hq => hmem q (.tail _ hq)))
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      exact absNestedLoanResiduals_upgrade_spine hnd_ret hok
        (fun q hq => hno q (.tail _ hq)) (fun q hq => hmem q (.tail _ hq))

theorem concreteAbsInterpOuterNestedG_add_shrSpineOK
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {ctx₁ : NestedResCtx GF} {L : Loan → LLBC.Loan} {muts_ret : List RetMutLeaf}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {childTysLen : Nat} {v_back : BackClosure Eff} {pureShr : Bool}
    (hnd_ret : (muts_ret.map (fun m => L m.ℓ_ret)).Nodup)
    (hnoShr : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.true → p.2.hasShrBorrows = Bool.false)
    (hloans_mem : ∀ p ∈ loansIn, ∃ m ∈ muts_ret, L m.ℓ_ret = p.1 ∧ m.τ = p.2) :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor (retResLoanPullback ctx₁ L muts_ret)
        outerChildEdge outerChildEdgeShr r waitingInners loansIn projMutIn projShrIn borrowsOut
        projMutOut projShrOut shrIn shrOut childTysLen v_back pureShr ⊢
      ConcreteAbsInterpOuterNestedG γt E resBor (retResLoanPullbackSpine ctx₁ L muts_ret)
        outerChildEdge outerChildEdgeShr r waitingInners loansIn projMutIn projShrIn borrowsOut
        projMutOut projShrOut shrIn shrOut childTysLen v_back pureShr := by
  dsimp only [ConcreteAbsInterpOuterNestedG]
  iintro H
  isplit
  · iintro %hp Hshr Hps
    ihave Hl := BI.and_elim_l $$ H
    iapply Hl $$ %hp Hshr Hps
  · iintro %loanHVs %nestedIns %Φ_panic %Ψ %hlen Hwp Hmut Hpmut Hraw Hps
    icases absMutLoanInputsNested_extract_spineOK $$ Hmut with ⟨Hmut', %hok⟩
    ihave Hr := BI.and_elim_r $$ H
    imod Hr $$ %loanHVs %nestedIns %Φ_panic %Ψ %hlen Hwp Hmut' Hpmut Hraw Hps with
      ⟨%retAllHVs, %hlen_out, HΨ, Hbm, Hpout, Hres, Hedges, Hedges_shr, Hshr_out, Hps_out⟩
    imodintro
    iexists retAllHVs
    isplitl []; · ipureintro; exact hlen_out
    iframe HΨ Hbm Hpout Hedges Hedges_shr Hshr_out Hps_out
    iapply (absNestedLoanResiduals_upgrade_spine hnd_ret hok hnoShr hloans_mem)
    iexact Hres

end OuterSpine

/-! ## Section 4: `pipe_r` `pureShr` Upgrade via `ShrSpineOK` -/

section PipePureShr

private theorem concretePendingProjOutputs_congr_resLoan_rh
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resLoan resLoan' : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    (hmono : ∀ ℓ v shr hv, resLoan' ℓ v shr hv ⊢ resLoan ℓ v shr hv)
    {r : RegionVar} :
    ∀ {childHVs : List DataVal} {ps : List (LLBC.Loan × Ty)} {retHVs : List DataVal},
      concretePendingProjOutputs (GF := GF) γt E resLoan r childHVs ps retHVs ⊢
        concretePendingProjOutputs γt E resLoan' r childHVs ps retHVs
  | [], [], [] => .rfl
  | childHVs, (ℓ_pl, τ) :: rest, retHVs => by
    cases hgb : giveBackDataTy? [r] τ with
    | none =>
      have hdef : ∀ (rl : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF),
          concretePendingProjOutputs (GF := GF) γt E rl r childHVs ((ℓ_pl, τ) :: rest) retHVs =
          iprop(pendingProjBorrowShrAtom γt E (mkConcreteResCtx (fun _ _ _ => iprop(emp)) rl) ℓ_pl τ [r] ∗
            concretePendingProjOutputs γt E rl r childHVs rest retHVs) := fun rl => by
        cases childHVs <;> cases retHVs <;> simp [concretePendingProjOutputs, hgb]
      rw [hdef resLoan, hdef resLoan']
      dsimp only [pendingProjBorrowShrAtom, mkConcreteResCtx]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · iintro %v %shr %hv Hres'
        iapply Hhd
        iapply (hmono ℓ_pl v shr hv)
        iexact Hres'
      · iapply (concretePendingProjOutputs_congr_resLoan_rh hmono)
        iexact Htl
    | some _ =>
      cases childHVs with
      | nil =>
        have hnil : concretePendingProjOutputs (GF := GF) γt E resLoan r [] ((ℓ_pl, τ) :: rest) retHVs = iprop(False) := by
          cases retHVs <;> simp [concretePendingProjOutputs, hgb]
        rw [hnil]; exact BI.false_elim
      | cons hv_in childHVs' =>
        cases retHVs with
        | nil =>
          simp [concretePendingProjOutputs, hgb]
        | cons hv_ret retHVs' =>
          simp only [concretePendingProjOutputs, hgb]
          dsimp only [pendingProjBorrowAtom, mkConcreteResCtx]
          iintro ⟨Hhd, Htl⟩
          isplitl [Hhd]
          · iintro %v %shr Hres'
            iapply Hhd
            iapply (hmono ℓ_pl v shr hv_in)
            iexact Hres'
          · iapply (concretePendingProjOutputs_congr_resLoan_rh hmono)
            iexact Htl
  | [], [], _ :: _ | _ :: _, [], _ => BI.false_elim

private theorem concretePendingProjShrOutputs_congr_resLoan_rh
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resLoan resLoan' : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    (hmono : ∀ ℓ v shr hv, resLoan' ℓ v shr hv ⊢ resLoan ℓ v shr hv)
    {r : RegionVar} :
    ∀ {ps : List (LLBC.Loan × Ty)},
      concretePendingProjShrOutputs (GF := GF) γt E resLoan r ps ⊢
        concretePendingProjShrOutputs γt E resLoan' r ps
  | [] => .rfl
  | (ℓ_pl, τ) :: rest => by
    dsimp only [concretePendingProjShrOutputs, pendingProjBorrowShrAtom, mkConcreteResCtx]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iintro %v %shr %hv Hres'
      iapply Hhd
      iapply (hmono ℓ_pl v shr hv)
      iexact Hres'
    · iapply (concretePendingProjShrOutputs_congr_resLoan_rh hmono)
      iexact Htl

private theorem concretePendingProjShrOutputs_of_noShr_spine
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} :
    ∀ {ps : List (LLBC.Loan × Ty)},
      (∀ p ∈ ps, p.2.hasShrBorrows = Bool.false) →
      (∀ p ∈ ps, ∀ v shr hv, resLoan p.1 v shr hv ⊢ ⌜ShrSpineOK p.2 v = Bool.true⌝) →
      (iprop(emp) : IProp GF) ⊢ concretePendingProjShrOutputs γt E resLoan r ps
  | [], _, _ => by dsimp only [concretePendingProjShrOutputs]; exact .rfl
  | (ℓ_pl, τ) :: rest, hns, hsp => by
    dsimp only [concretePendingProjShrOutputs, pendingProjBorrowShrAtom, mkConcreteResCtx]
    iintro _
    isplitl []
    · iintro %v %shr %hv Hres
      ihave %Hok := hsp (ℓ_pl, τ) (.head _) v shr hv $$ Hres
      imodintro
      iapply (ProjResShr_of_noShr_spine γt [r] shr (hns (ℓ_pl, τ) (.head _)) Hok)
    · iapply (concretePendingProjShrOutputs_of_noShr_spine
        (fun q hq => hns q (.tail _ hq)) (fun q hq => hsp q (.tail _ hq)))
      ipureintro; trivial

theorem concreteAbsInterpPipeG_lift_pureShr_noShr
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan resLoan' : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {pendingLoansIn : List (LLBC.Loan × Ty)}
    {outerParents : List (RegionVar × Nat)}
    {pendingBorrowsOut : List (LLBC.Loan × Ty)}
    {remTysLen : Nat} {b_pipe : BackClosure Eff} {targetPure : Bool}
    (hmono : ∀ ℓ v shr hv, resLoan' ℓ v shr hv ⊢ resLoan ℓ v shr hv)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ConcreteAbsInterpPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe
        (LeanDev.ITree.Iris.pureShrM GF Eff) ⊢
      ConcreteAbsInterpPipeG γt E resBor resLoan' remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe
        targetPure := by
  dsimp only [ConcreteAbsInterpPipeG]
  iintro H
  isplit
  · iintro _ Hpin_shr Hchild_shr
    ihave Hl := BI.and_elim_l $$ H
    imod Hl $$ %hpure Hpin_shr Hchild_shr with ⟨Hpout_shr, Hrem_shr⟩
    imodintro
    isplitl [Hpout_shr]
    · iapply (concretePendingProjShrOutputs_congr_resLoan_rh hmono)
      iexact Hpout_shr
    · iexact Hrem_shr
  · iintro %pipeIns %Φ_panic %Ψ %hlen Hwp Hpend Hchild Hchild_shr
    ihave Hr := BI.and_elim_r $$ H
    imod Hr $$ %pipeIns %Φ_panic %Ψ %hlen Hwp Hpend Hchild Hchild_shr with
      ⟨%pipeOuts, %hlen_po, HΨ, Hpout, Hrem, Hrem_shr⟩
    imodintro
    iexists pipeOuts
    isplitl []; · ipureintro; exact hlen_po
    iframe HΨ Hrem Hrem_shr
    iapply (concretePendingProjOutputs_congr_resLoan_rh hmono)
    iexact Hpout

end PipePureShr

/-! ## Section 5: `.bot`-Return-State Environment Extraction & Panic-Exit Structural Helpers -/

section PanicExitHelpers

private theorem ownEnv_bot_foldEnvFrac_empty_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {vars_ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} :
    ∀ (vars : List (Var × Ty)) (Ω : State),
      (vars.map Prod.fst).Nodup →
      (∀ p ∈ vars, Ω (.var p.1) = some (.bot p.2)) →
      (∀ id, id ∉ (vars.map fun p => Ident.var p.1) → Ω id = none) →
      ([∗map] id ↦ v ∈ Ω.env,
        OwnIdEntry (GF := GF) γt L S S_sym vars_ρ uMap bMap fracsEnv loanFracsEnv id v) ⊢
        ⌜∀ ℓ, foldEnvFrac Ω.env fracsEnv ℓ = none⌝
  | [], Ω, _, _, hnone => by
    iintro _
    ipureintro
    intro ℓ
    refine foldEnvFrac_eq_none_of_forall fun id _ h => ?_
    change Ω id = some _ at h
    rw [hnone id (by nofun)] at h; cases h
  | (x, τ) :: vs, Ω, hnd, hget, hnone => by
    obtain ⟨hx_not, hnd_vs⟩ := List.nodup_cons.mp hnd
    have hx_get : Ω (.var x) = some (.bot τ) := hget (x, τ) (.head _)
    have hget_vs : ∀ q ∈ vs, (Ω.erase (.var x)) (.var q.1) = some (.bot q.2) := fun q hq => by
      have hne : Ident.var q.1 ≠ Ident.var x := fun h =>
        hx_not ((by injection h : q.1 = x) ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rw [State.erase_apply]; simp [beq_false_of_ne hne, hget q (.tail _ hq)]
    have hnone_vs : ∀ id, id ∉ (vs.map fun p => Ident.var p.1) → (Ω.erase (.var x)) id = none := by
      intro id hid
      rw [State.erase_apply]
      by_cases heq : id = .var x
      · subst heq; simp
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        exact hnone id fun hm => (List.mem_cons.mp hm).elim heq hid
    iintro Henv
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hx_get).1 $$ Henv with ⟨Hx, Hdel⟩
    have hrec := ownEnv_bot_foldEnvFrac_empty_p (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
      (vars_ρ := vars_ρ) (uMap := uMap) (bMap := bMap) (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv)
      vs (Ω.erase (.var x)) hnd_vs hget_vs hnone_vs
    dsimp only [State.erase] at hrec
    icases hrec $$ Hdel with %hrest
    irevert Hx; dsimp only [OwnIdEntry]; unfold OwnVarEntry
    iintro ⟨%_, %_, %_, %_, _, Hv⟩
    icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_empty_of_hasNoBorrows (v := .bot τ) rfl)).trans
      BI.persistent_and_sep_mp) $$ Hv with ⟨_, %hfb⟩
    ipureintro
    intro ℓ
    have hdel_eq := congrArg (fun m => m ℓ) (foldEnvFrac_delete (env := Ω.env) fracsEnv hx_get)
    rw [hdel_eq]
    dsimp only [FracMap.add]
    rw [hfb, hrest ℓ]; rfl

private theorem ownAbsListNested_extract_fout_dom_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInsOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInsOf : AbsId → List (AbsId × IProp GF)}
    (abs : List RegionAbs) :
    OwnAbsListNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInsOf extraShrOutsOf extraShrInsOf ∗
      ⌜∀ A ∈ abs, ∀ ℓ, (fracsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ⌝ := by
  unfold OwnAbsListNested
  induction abs with
  | nil =>
    iintro H; isplitl [H]; · iexact H
    · ipureintro; nofun
  | cons A as_tl ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Ha, Htl⟩
    icases ownAbsEntryNested_extract_fout_dom_static $$ Ha with ⟨Ha, %hf₀⟩
    icases ih $$ Htl with ⟨Htl, %hf_tl⟩
    isplitl [Ha Htl]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Ha Htl
    · ipureintro; intro B hB; exact (List.mem_cons.mp hB).elim (fun h => h ▸ hf₀) (hf_tl B)

theorem finalSymPanic_env_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {fd_sym : FunDecl} {A_sig : List RegionAbs}
    (hnodupVars : (fd_sym.retVar ::
      (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {symBs : List InitSymBLeaf}
    (hsymBs_ext_nd : ((symBs.filter InitSymBLeaf.isOwned).map InitSymBLeaf.σ_ext).Nodup)
    {bMap : Var → Option PL.BlockId}
    {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (_hrwf₁ : NestedReorgBaseWF (fd_sym.finalSymState (.bot fd_sym.retTy) A_sig) ρ₁) :
    let Ω₁_p := fd_sym.finalSymState (.bot fd_sym.retTy) A_sig
    OwnStateNestedBaseFrameAt (GF := GF) (Eff := Eff) γt E bMap
      (shrExtFullFold paramShrs.flatten)
      (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) ctx₁ Ω₁_p ρ₁
      (initExtSymCtx symBs) ⊢
      ∃ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
        (fracsAbsReq fracsAbsOut : AbsId → FracMap) (f_pool : FracMap) (ls_pool : List Loan)
        (edges : List (HandoffEdge GF)),
        ⌜(∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) ∧
          ls_pool.Nodup ∧
          (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, ∀ A ∈ A_sig, A.containsLoanShr ℓ = Bool.true →
            optQpLe (fracsAbsReq A.absId ℓ)
              (optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))) ∧
          (∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
            Ω₁_p.containsBorrowShrRes ℓ ∧ ¬ Ω₁_p.containsLoanShr ℓ ∧
              optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ) = some q) ∧
          (∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl) ∧
          (∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us) ∧
          HandoffEdgesWF Ω₁_p edges ∧
          (∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ) ∧
          (∀ P ∈ A_sig,
            (ctx₁.consumers P.absId).Nodup ∧
            (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
            (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
            ctx₁.consumers P.absId = P.consumers) ∧
          (∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
            ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))⌝ ∗
        shrTokBag γt L S f_pool ls_pool ∗
        OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) := by
  intro Ω₁_p
  let vars_all : List (Var × Ty) := (fd_sym.retVar, fd_sym.retTy) :: (fd_sym.params ++ fd_sym.locals)
  have hnd_all : (vars_all.map Prod.fst).Nodup := by
    dsimp only [vars_all]; rw [List.map_cons, List.map_append]; exact hnodupVars
  obtain ⟨hr_not, hnd_pl⟩ := List.nodup_cons.mp hnodupVars
  have hget_all : ∀ p ∈ vars_all, Ω₁_p (.var p.1) = some (.bot p.2) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htl
    · dsimp only [Ω₁_p, FunDecl.finalSymState, State.pushAbsList]
      exact State.set_self _ _ _
    · have hne : Ident.var p.1 ≠ Ident.var fd_sym.retVar := fun h => by
        injection h with h'
        exact hr_not (h' ▸ (by rw [← List.map_append]; exact List.mem_map.mpr ⟨p, htl, rfl⟩))
      dsimp only [Ω₁_p, FunDecl.finalSymState, State.pushAbsList]
      change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set
        (.var fd_sym.retVar) (.bot fd_sym.retTy)) (.var p.1) = some (.bot p.2)
      rw [State.set_ne _ _ hne]
      rw [List.nodup_append] at hnd_pl
      rcases List.mem_append.mp htl with hp_p | hp_l
      · have hnot_l : ∀ q ∈ fd_sym.locals, Ident.var p.1 ≠ .var q.1 := fun q hq h =>
          hnd_pl.2.2 p.1 (List.mem_map.mpr ⟨p, hp_p, rfl⟩) q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) (by injection h)
        rw [State.bindBotVars_apply_of_not_mem _ _ hnot_l]
        exact State.bindBotVars_apply_mem _ _ hnd_pl.1 hp_p
      · exact State.bindBotVars_apply_mem _ _ hnd_pl.2.1 hp_l
  have hnone_other : ∀ id, id ∉ (vars_all.map fun p => Ident.var p.1) → Ω₁_p id = none := by
    intro id hm
    dsimp only [Ω₁_p, FunDecl.finalSymState, State.pushAbsList]
    have hne_ret : id ≠ .var fd_sym.retVar := fun heq => hm (heq ▸ List.mem_cons_self)
    change (((State.empty.bindBotVars fd_sym.params).bindBotVars fd_sym.locals).set
      (.var fd_sym.retVar) (.bot fd_sym.retTy)) id = none
    rw [State.set_ne _ _ hne_ret]
    cases id with
    | unnamed _ =>
      rw [State.bindBotVars_apply_of_not_mem _ _ (by nofun),
        State.bindBotVars_apply_of_not_mem _ _ (by nofun)]; rfl
    | var y =>
      have hy_not : y ∉ (fd_sym.params ++ fd_sym.locals).map Prod.fst := fun hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact hm (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      have hnot_l : ∀ q ∈ fd_sym.locals, Ident.var y ≠ .var q.1 := fun q hq h =>
        hy_not (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, (by injection h : y = q.1).symm⟩)
      have hnot_p : ∀ q ∈ fd_sym.params, Ident.var y ≠ .var q.1 := fun q hq h =>
        hy_not (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, (by injection h : y = q.1).symm⟩)
      rw [State.bindBotVars_apply_of_not_mem _ _ hnot_l,
        State.bindBotVars_apply_of_not_mem _ _ hnot_p]; rfl
  unfold OwnStateNestedBaseFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin, Hst₁⟩
  have hS_ext : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real := fun b hb_m hb_own =>
    (hpin b.σ_ext b.real (initExtSymCtx_apply_of_mem hsymBs_ext_nd hb_m hb_own)).2.2.2
  unfold OwnStateNested
  icases Hst₁ with ⟨%edges, ⟨⟨_, _, _, %hprojs_shr, %hls_nd, %hcov_pool, _, _, %hshr_a, %hqt,
      _, _, _, %hL_ext, %hS_ext_map, %hdag_rem⟩, %hedges⟩, Henv, Habs_rem, Hpool, _⟩
  icases (ownEnv_bot_foldEnvFrac_empty_p vars_all Ω₁_p hnd_all hget_all hnone_other) $$ Henv with %hfe_empty
  have habs_eq : Ω₁_p.abs = A_sig := FunDecl.finalSymState_abs _ _ _
  irevert Habs_rem; rw [habs_eq]; iintro Habs_rem
  icases ownAbsListNested_extract_fout_dom_p A_sig $$ Habs_rem with ⟨Habs_rem, %hfout_dom⟩
  have hft_eq : ∀ ℓ,
      FracMap.add f_pool (FracMap.add (foldEnvFrac Ω₁_p.env fracsEnv)
        (foldAbsFrac Ω₁_p.abs fracsAbsOut)) ℓ =
      optQpAdd (f_pool ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ) := fun ℓ => by
    rw [habs_eq]; dsimp only [FracMap.add]; rw [hfe_empty ℓ]
    cases foldAbsFrac A_sig fracsAbsOut ℓ <;> rfl
  iexists L, S, S_sym, fracsAbsReq, fracsAbsOut, f_pool, ls_pool, edges
  isplitl []
  · ipureintro
    refine ⟨hS_ext, hls_nd, hcov_pool, ?_, ?_,
      fun ℓ ℓ_pl hLe => (hL_ext ℓ ℓ_pl hLe).2.2.2,
      fun ℓ us hSe => (hS_ext_map ℓ us hSe).2,
      hedges, hfout_dom,
      (by rw [habs_eq] at hdag_rem; exact hdag_rem),
      fun A hA => hprojs_shr A (by rw [habs_eq]; exact hA)⟩
    · intro ℓ A hA hc; rw [← hft_eq ℓ]; exact hshr_a ℓ A (by rw [habs_eq]; exact hA) hc
    · intro ℓ q hq; obtain ⟨h1, h2, h3⟩ := hqt ℓ q hq; rw [hft_eq ℓ] at h3; exact ⟨h1, h2, h3⟩
  iframe Hpool Habs_rem

mutual
private theorem llbc_exists_containsRegion_p :
    ∀ (t : LLBC.Ty), t.hasBorrows = Bool.true → ∃ ρ, t.containsRegion ρ = Bool.true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .pair t₀ t₁, h | .sum t₀ t₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ρ, hρ⟩ := llbc_exists_containsRegion_p t₀ h₀; exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := llbc_exists_containsRegion_p t₁ h₁; exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
  | .ref ρ _, _ | .refMut ρ _, _ => ⟨ρ, by simp [LLBC.Ty.containsRegion]⟩
  | .unsafeCell t, h => llbc_exists_containsRegion_p t h
  | .adt ⟨_, args, _, _, _, regions, _⟩, h => by
    simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, Bool.or_eq_true] at h
    rcases h with hr | ha
    · cases regions with
      | nil => simp at hr
      | cons ρ _ => exact ⟨ρ, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion]⟩
    · obtain ⟨ρ, hρ⟩ := llbcList_exists_containsRegion_p args ha
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, hρ]⟩

private theorem llbcList_exists_containsRegion_p :
    ∀ (ts : LLBC.TyList), ts.hasBorrows = Bool.true → ∃ ρ, ts.containsRegion ρ = Bool.true
  | .nil, h => by simp [LLBC.TyList.hasBorrows] at h
  | .cons t ts, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with ht | hts
    · obtain ⟨ρ, hρ⟩ := llbc_exists_containsRegion_p t ht; exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := llbcList_exists_containsRegion_p ts hts; exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hρ]⟩
end

mutual
private theorem llbc_mem_allRegions_p :
    ∀ (t : LLBC.Ty) {ρ : RegionVar}, t.containsRegion ρ = Bool.true → ρ ∈ t.allRegions
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h => by simp [LLBC.Ty.containsRegion] at h
  | .pair t₀ t₁, _, h | .sum t₀ t₁, _, h => by
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true] at h
    exact h.elim (fun h₀ => List.mem_append_left _ (llbc_mem_allRegions_p t₀ h₀))
      (fun h₁ => List.mem_append_right _ (llbc_mem_allRegions_p t₁ h₁))
  | .ref _ t, _, h | .refMut _ t, _, h => by
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (fun hr => hr ▸ List.mem_cons_self) (fun ht => List.mem_cons_of_mem _ (llbc_mem_allRegions_p t ht))
  | .unsafeCell t, _, h => llbc_mem_allRegions_p t h
  | .adt ⟨_, args, _, _, _, _, _⟩, _, h => by
    simp only [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, Bool.or_eq_true, List.contains_iff_mem] at h
    exact h.elim (List.mem_append_left _) (fun ha => List.mem_append_right _ (llbcList_mem_allRegions_p args ha))

private theorem llbcList_mem_allRegions_p :
    ∀ (ts : LLBC.TyList) {ρ : RegionVar}, ts.containsRegion ρ = Bool.true → ρ ∈ ts.allRegions
  | .nil, _, h => by simp [LLBC.TyList.containsRegion] at h
  | .cons t ts, _, h => by
    simp only [LLBC.TyList.containsRegion, Bool.or_eq_true] at h
    exact h.elim (fun ht => List.mem_append_left _ (llbc_mem_allRegions_p t ht))
      (fun hts => List.mem_append_right _ (llbcList_mem_allRegions_p ts hts))
end

theorem exists_containsRegion_p :
    ∀ (τ : Ty), τ.hasBorrows = Bool.true → ∃ ρ, τ.containsRegion ρ = Bool.true ∧ ρ ∈ τ.allRegions
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ρ, hc, hm⟩ := exists_containsRegion_p τ₀ h₀; exact ⟨ρ, by simp [Ty.containsRegion, hc], List.mem_append_left _ hm⟩
    · obtain ⟨ρ, hc, hm⟩ := exists_containsRegion_p τ₁ h₁; exact ⟨ρ, by simp [Ty.containsRegion, hc], List.mem_append_right _ hm⟩
  | .ref ρ _, _ | .refMut ρ _, _ => ⟨ρ, by simp [Ty.containsRegion], List.mem_cons_self⟩
  | .unsafeCell τ, h => exists_containsRegion_p τ h
  | .adt s, h => by
    obtain ⟨ρ, hc⟩ := llbc_exists_containsRegion_p (.adt s) h
    exact ⟨ρ, hc, llbc_mem_allRegions_p (.adt s) hc⟩

theorem eraseDups_eq_nil_p {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups = [] → xs = [] := by
  cases xs with
  | nil => intro _; rfl
  | cons x xs =>
    intro h; have hmem : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hmem; cases hmem

private theorem hasNestedMut_false_of_hasBorrows_false_p :
    ∀ (τ : Ty), τ.hasBorrows = Bool.false → τ.hasNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasNestedMut, hasNestedMut_false_of_hasBorrows_false_p τ₀ h.1, hasNestedMut_false_of_hasBorrows_false_p τ₁ h.2]
  | .unsafeCell τ₀, h => hasNestedMut_false_of_hasBorrows_false_p τ₀ h
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h

private theorem hasNestedMut_eq_false_of_flat_regions_p (regions : List RegionVar) :
    ∀ (τ : Ty),
      τ.staticShapeOk = Bool.true →
      (∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) →
      τ.hasSelfNestedMut = Bool.false →
      (∀ ρ ∈ regions, τ.collectNestedOuterRegions ρ = []) →
      τ.hasNestedMut = Bool.false
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _ | .rawPtr _, _, _, _, _ | .adt _, _, _, _, _ => rfl
  | .pair τ₀ τ₁, hshape, hregs, hself, hcol => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    have hregs₀ : ∀ ρ ∈ τ₀.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₀).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.pair τ₀ τ₁)).mpr ⟨List.mem_append_left _ ha, hne⟩)
    have hregs₁ : ∀ ρ ∈ τ₁.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₁).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.pair τ₀ τ₁)).mpr ⟨List.mem_append_right _ ha, hne⟩)
    have hcol' : ∀ ρ ∈ regions, τ₀.collectNestedOuterRegions ρ = [] ∧ τ₁.collectNestedOuterRegions ρ = [] :=
      fun ρ hρ => List.append_eq_nil_iff.mp (eraseDups_eq_nil_p _ (hcol ρ hρ))
    simp [Ty.hasNestedMut,
      hasNestedMut_eq_false_of_flat_regions_p regions τ₀ hshape.1 hregs₀ hself.1 (fun ρ hρ => (hcol' ρ hρ).1),
      hasNestedMut_eq_false_of_flat_regions_p regions τ₁ hshape.2 hregs₁ hself.2 (fun ρ hρ => (hcol' ρ hρ).2)]
  | .sum τ₀ τ₁, hshape, hregs, hself, hcol => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    have hregs₀ : ∀ ρ ∈ τ₀.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₀).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.sum τ₀ τ₁)).mpr ⟨List.mem_append_left _ ha, hne⟩)
    have hregs₁ : ∀ ρ ∈ τ₁.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₁).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.sum τ₀ τ₁)).mpr ⟨List.mem_append_right _ ha, hne⟩)
    have hcol' : ∀ ρ ∈ regions, τ₀.collectNestedOuterRegions ρ = [] ∧ τ₁.collectNestedOuterRegions ρ = [] :=
      fun ρ hρ => List.append_eq_nil_iff.mp (eraseDups_eq_nil_p _ (hcol ρ hρ))
    simp [Ty.hasNestedMut,
      hasNestedMut_eq_false_of_flat_regions_p regions τ₀ hshape.1.2 hregs₀ hself.1 (fun ρ hρ => (hcol' ρ hρ).1),
      hasNestedMut_eq_false_of_flat_regions_p regions τ₁ hshape.2 hregs₁ hself.2 (fun ρ hρ => (hcol' ρ hρ).2)]
  | .ref ρ' τ, hshape, hregs, hself, hcol => by
    dsimp only [Ty.staticShapeOk, Ty.hasNestedMut] at hshape ⊢
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exact hasNestedMut_false_of_hasBorrows_false_p τ hshape.1
    · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hshape
      exact hasNestedMut_eq_false_of_flat_regions_p regions τ hshape.2
        (fun ρ h =>
          let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ).mp h
          hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.ref ρ' τ)).mpr ⟨List.mem_cons_of_mem _ ha, hne⟩))
        hself hcol
  | .unsafeCell τ, hshape, hregs, hself, hcol => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    exact hasNestedMut_eq_false_of_flat_regions_p regions τ hshape.2 hregs hself hcol
  | .refMut ρ' τ_in, hshape, hregs, hself, hcol => by
    dsimp only [Ty.staticShapeOk] at hshape
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      simp [Ty.hasNestedMut, hshape.1, hasNestedMut_false_of_hasBorrows_false_p τ_in hshape.1]
    · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true'] at hshape
      simp only [Ty.hasSelfNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
      have hflat_sub : (τ_in.hasBorrows && τ_in.flatMut) = Bool.false := by
        by_cases hb : τ_in.hasBorrows = Bool.true
        · by_cases hf : τ_in.flatMut = Bool.true
          · exfalso
            obtain ⟨ρ, hρ_in, hρ_all⟩ := exists_containsRegion_p τ_in hb
            have hρ_ne_st : ρ ≠ staticRegion := fun heq => by rw [heq, hshape.1] at hρ_in; cases hρ_in
            have hρ_reg : ρ ∈ regions := hregs ρ
              ((Ty.mem_nonStaticRegions_iff ρ (.refMut ρ' τ_in)).mpr ⟨List.mem_cons_of_mem _ hρ_all, hρ_ne_st⟩)
            have hne : ρ' ≠ ρ := by
              intro heq; subst heq
              rcases hself.1 with hbf | hcf
              · simp [hb] at hbf
              · simp [hρ_in] at hcf
            have hc := hcol ρ hρ_reg; dsimp only [Ty.collectNestedOuterRegions] at hc
            have hcond : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) = Bool.true := by
              simp [hne, hb, hf, hρ_in]
            rw [hcond] at hc; simp only [↓reduceIte] at hc
            have hmem : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions ρ).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
            rw [hc] at hmem; cases hmem
          · simp [Bool.eq_false_iff.mpr hf]
        · simp [Bool.eq_false_iff.mpr hb]
      have hcol_in : ∀ ρ ∈ regions, τ_in.collectNestedOuterRegions ρ = [] := by
        intro ρ hρ; have hc := hcol ρ hρ; dsimp only [Ty.collectNestedOuterRegions] at hc
        by_cases hcond : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) = Bool.true
        · rw [hcond] at hc; simp only [↓reduceIte] at hc
          have hmem : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions ρ).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
          rw [hc] at hmem; cases hmem
        · rw [Bool.eq_false_iff.mpr hcond] at hc; simpa using hc
      have hnest_in := hasNestedMut_eq_false_of_flat_regions_p regions τ_in hshape.2
        (fun ρ h =>
          let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ_in).mp h
          hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.refMut ρ' τ_in)).mpr ⟨List.mem_cons_of_mem _ ha, hne⟩))
        hself.2 hcol_in
      simp [Ty.hasNestedMut, hflat_sub, hnest_in]

theorem isStage1aFlatSig_of_initSym_mk {fd : FunDecl}
    {absIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj}
    {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hnested : fd.nestedInnerRegions = [])
    (hwf : fd.regionsStaticWF = Bool.true) :
    fd.isStage1aFlatSig = Bool.true := by
  cases hinit with
  | mkNested hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hnested hne
  | mk _ _ _ _ _ _ _ _ _ _ hself hout _ _ _ =>
    have hregs_p := FunDecl.regionsStaticWF_params_nonStaticRegions hwf
    have hregs_r := FunDecl.regionsStaticWF_ret_nonStaticRegions hwf
    have hshape_p := FunDecl.regionsStaticWF_params_staticShapeOk hwf
    have hshape_r := FunDecl.regionsStaticWF_ret_staticShapeOk hwf
    have houter_nil : ∀ ρ ∈ fd.regions, outerRegionsOfInner fd.params fd.retTy ρ = [] := by
      intro ρ hρ
      have hfilt : fd.regions.filter (fun r => isNestedInnerRegion fd.params fd.retTy r) = [] := hnested
      cases h : isNestedInnerRegion fd.params fd.retTy ρ with
      | false => dsimp only [isNestedInnerRegion] at h; exact List.isEmpty_iff.mp (by simpa using h)
      | true =>
        have hmem : ρ ∈ fd.regions.filter (fun r => isNestedInnerRegion fd.params fd.retTy r) := List.mem_filter.mpr ⟨hρ, h⟩
        rw [hfilt] at hmem; cases hmem
    have hcol_split : ∀ ρ ∈ fd.regions,
        (∀ p ∈ fd.params, p.2.collectNestedOuterRegions ρ = []) ∧ fd.retTy.collectNestedOuterRegions ρ = [] := by
      intro ρ hρ; have ho := eraseDups_eq_nil_p _ (houter_nil ρ hρ)
      dsimp only [outerRegionsOfInner] at ho; rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at ho
      exact ⟨fun p hp => ho.1 p hp, ho.2⟩
    simp only [hasSelfNestedMut, Bool.or_eq_false_iff, List.any_eq_false] at hself
    have hr := hasNestedMut_eq_false_of_flat_regions_p fd.regions fd.retTy hshape_r hregs_r hself.2
      (fun ρ hρ => (hcol_split ρ hρ).2)
    have hp : ∀ τ ∈ fd.params.map Prod.snd, τ.hasNestedMut = Bool.false := by
      intro τ hτ; obtain ⟨p, hp_m, rfl⟩ := List.mem_map.mp hτ
      exact hasNestedMut_eq_false_of_flat_regions_p fd.regions p.2 (hshape_p p hp_m) (hregs_p p hp_m)
        (Bool.eq_false_iff.mpr (hself.1 p hp_m)) (fun ρ hρ => (hcol_split ρ hρ).1 p hp_m)
    exact isStage1aFlatSig_of_hasNestedMut_false_outlives_empty fd hp hr hout

theorem concreteAbsInterpOuterNestedG_to_concreteProjG_panic
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {r : RegionVar}
    {borrowsOut : List (LLBC.Loan × Ty)}
    (hnoBor : ∀ p ∈ borrowsOut, p.2.hasBorrows = Bool.false)
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E
        (fun _ _ _ => iprop(emp)) (fun _ _ _ _ => iprop(emp))
        (fun _ _ _ => iprop(emp)) (fun _ _ => iprop(emp))
        r [] [] [] [] borrowsOut projMutOut projShrOut [] shrOut 0 v_back pureShr ⊢
      ConcreteAbsInterpProjG γt E r [] [] [] borrowsOut projMutOut projShrOut [] shrOut v_back pureShr := by
  dsimp only [ConcreteAbsInterpOuterNestedG, ConcreteAbsInterpProjG]
  iintro H
  isplit
  · iintro %hp ⟨Hshr, Hps⟩
    icases BI.and_elim_l $$ H with Hl
    imod Hl $$ %hp Hshr Hps with ⟨Hshr_o, Hps_o, _⟩
    imodintro; iframe Hshr_o Hps_o
  · iintro %loanHVs %Φ_fail %Ψ %hlen Hwp ⟨_Hmut, Hpmut, Hshr, Hps⟩
    have hl_nil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen; subst hl_nil
    icases BI.and_elim_r $$ H with Hr
    let emptyN : List (LLBC.Val × ShrList) := []
    imod Hr $$ %([] : List DataVal) %emptyN %Φ_fail %Ψ %rfl Hwp [] Hpmut Hshr Hps with
      ⟨%retAllHVs, %hlen_out, HΨ, Hbm, Hpout, _, _, _, Hshr_o, Hps_o⟩
    · dsimp only [emptyN, List.length_nil, List.take_zero, absMutLoanInputsNested]; ipureintro; trivial
    · imodintro
      have hlen_out' : retAllHVs.length = borrowsOut.length + projMutOut.length := by simpa using hlen_out
      have htake_sum : retAllHVs.take (borrowsOut.length + projMutOut.length) = retAllHVs :=
        List.take_of_length_le (Nat.le_of_eq hlen_out')
      irevert Hbm Hpout; rw [htake_sum]; iintro Hbm Hpout
      have hbm_eq : concreteAbsMutOutputsNested (GF := GF) γt (fun _ _ _ => iprop(emp)) borrowsOut
          (retAllHVs.take borrowsOut.length) =
          concreteAbsMutOutputs γt borrowsOut (retAllHVs.take borrowsOut.length) := by
        clear htake_sum hlen_out' hlen_out
        generalize retAllHVs.take borrowsOut.length = hvs
        induction borrowsOut generalizing hvs with
        | nil => cases hvs <;> rfl
        | cons p ps ih =>
          rcases p with ⟨ℓ, τ⟩
          have hnb : isNestedMutSlot τ = Bool.false := by simp [isNestedMutSlot, hnoBor (ℓ, τ) (.head _)]
          cases hvs with
          | nil => rfl
          | cons hv hvs =>
            simp only [concreteAbsMutOutputsNested, concreteAbsMutOutputs, hnb, Bool.false_eq_true, ↓reduceIte]
            exact congrArg _ (ih (fun q hq => hnoBor q (.tail _ hq)) hvs)
      irevert Hbm; rw [hbm_eq]; iintro Hbm
      iexists retAllHVs; isplitl []; · ipureintro; exact hlen_out'
      iframe HΨ Hbm Hpout Hshr_o Hps_o

private theorem concreteAbsMutOutputs_eq_absMutBorrowOutputs_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      concreteAbsMutOutputs (GF := GF) γt slots hvs = absMutBorrowOutputs γt id slots hvs
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | (_, _) :: rest, _ :: hvs => by
    dsimp only [concreteAbsMutOutputs, absMutBorrowOutputs]
    exact congrArg _ (concreteAbsMutOutputs_eq_absMutBorrowOutputs_p (slots := rest) (hvs := hvs))

theorem concreteAbsInterpProjG_to_concreteAbsInterpG_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {r : RegionVar}
    {borrowsOut : List (LLBC.Loan × Ty)} {shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpProjG (GF := GF) γt E r [] [] [] borrowsOut [] [] [] shrOut v_back pureShr ⊢
      ConcreteAbsInterpG γt E [] borrowsOut [] shrOut v_back pureShr := by
  dsimp only [ConcreteAbsInterpProjG, ConcreteAbsInterpG]
  iintro H; isplit
  · iintro %hp Hshr
    icases BI.and_elim_l $$ H with Hl
    have HshrE : ⊢@{IProp GF} concreteProjShr (GF := GF) γt r [] := by
      dsimp only [concreteProjShr]; ipureintro; trivial
    ihave HshrE := HshrE
    imod Hl $$ %hp [Hshr HshrE] with ⟨Hshr', _⟩
    · iframe Hshr HshrE
    · imodintro; iexact Hshr'
  · iintro %loanHVs %Φ_fail %Ψ %hlen Hwp Hmut Hshr
    icases BI.and_elim_r $$ H with Hr
    have hl_nil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen; subst hl_nil
    have Hpm : ⊢@{IProp GF} concreteProjMut (GF := GF) γt r [] [] := by
      dsimp only [concreteProjMut]; ipureintro; trivial
    have Hps : ⊢@{IProp GF} concreteProjShr (GF := GF) γt r [] := by
      dsimp only [concreteProjShr]; ipureintro; trivial
    ihave Hpm := Hpm; ihave Hps := Hps
    imod Hr $$ %([] : List DataVal) %Φ_fail %Ψ %rfl Hwp [Hmut Hpm Hshr Hps]
      with ⟨%retHVs, %hrlen, HΨ, Hbm, _, Hshr', _⟩
    · isplitl [Hmut]; · simp only [List.length_nil, List.take_zero]; iexact Hmut
      isplitl [Hpm]; · simp only [List.length_nil, List.drop_zero]; iexact Hpm
      iframe Hshr Hps
    imodintro; iexists retHVs
    have htake_r : retHVs.take borrowsOut.length = retHVs := List.take_of_length_le (by simp at hrlen; omega)
    isplitl []; · ipureintro; simpa using hrlen
    iframe HΨ Hshr'
    irevert Hbm; rw [htake_r, concreteAbsMutOutputs_eq_absMutBorrowOutputs_p]; iintro Hbm; iexact Hbm

theorem concreteAbsInterpProjG_normalizeBackIn_empty_p
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {r : RegionVar}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)} {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpProjG (GF := GF) γt E r [] [] [] borrowsOut projMutOut projShrOut [] shrOut v_back pureShr ⊢
      ConcreteAbsInterpProjG γt E r [] [] [] borrowsOut projMutOut projShrOut [] shrOut
        (normalizeBackIn [] v_back) pureShr := by
  dsimp only [ConcreteAbsInterpProjG]; iintro H; isplit
  · icases BI.and_elim_l $$ H with Hl; iexact Hl
  · iintro %loanHVs %Φ_fail %Ψ %hlen Hwp Hrest
    have hl_nil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen; subst hl_nil
    icases BI.and_elim_r $$ H with Hr
    have hnorm_nil : normalizeBackIn ([] : List DataTy) v_back [] = v_back [] := rfl
    rw [hnorm_nil]
    ihave Hr1 := Hr $$ %([] : List DataVal) %Φ_fail %Ψ %rfl Hwp Hrest; iexact Hr1

theorem bigSepL_zip_extract_backs_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {ρ : SemEnv Eff} {P : RegionVar → BackClosure Eff → IProp GF} :
    ∀ {absIds : List AbsId} {rs : List RegionVar},
      absIds.length = rs.length →
      ([∗list] p ∈ absIds.zip rs, ∃ v_back, ⌜ρ.getBack p.1 = some v_back⌝ ∗ P p.2 v_back) ⊢
      ∃ bs : List (BackClosure Eff),
        ⌜bs.length = rs.length ∧ lookupBacksITree ρ absIds = some bs⌝ ∗
        [∗list] q ∈ rs.zip bs, P q.1 q.2
  | [], [], _ => by
    iintro _; iexists []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    · dsimp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | _ :: _, _ :: _, hlen => by
    simp only [List.zip_cons_cons]; iintro Hlist
    icases BI.BigSepL.bigSepL_cons.mp $$ Hlist with ⟨⟨%b, %hb, Hhd⟩, Htl⟩
    icases bigSepL_zip_extract_backs_p (Nat.succ.inj hlen) $$ Htl with ⟨%bs, %⟨hblen, hlook⟩, Hrest⟩
    iexists (b :: bs)
    isplitl []
    · ipureintro; refine ⟨by simp [hblen], ?_⟩; dsimp only [lookupBacksITree]; rw [hb, hlook]
    · simp only [List.zip_cons_cons]; iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd Hrest

theorem list_nodup_perm_iff_p {α : Type _} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y _ => exfalso; exact (hmem y).mpr (.head _) |> fun h => by cases h
  | cons x xs ih =>
    obtain ⟨hx_not, hx_tl⟩ := List.nodup_cons.mp hx
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((hmem x).mp (.head _))
    have happ_hy := List.nodup_append.mp hy
    have hx_l2 := List.nodup_cons.mp happ_hy.2.1
    have hy' : (l₁ ++ l₂).Nodup :=
      List.nodup_append.mpr ⟨happ_hy.1, hx_l2.2, fun a ha b hb => happ_hy.2.2 a ha b (.tail _ hb)⟩
    have hmem' : ∀ a, a ∈ xs ↔ a ∈ l₁ ++ l₂ := fun a => by
      have hne : a = x → a ∉ xs := fun h => h ▸ hx_not
      have hne_r : a = x → a ∉ l₁ ++ l₂ := fun h => by
        subst h; intro hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact happ_hy.2.2 a h1 a (.head _) rfl
        · exact hx_l2.1 h2
      constructor
      · intro ha; have hax : a ≠ x := fun heq => hne heq ha
        rcases List.mem_append.mp ((hmem a).mp (.tail _ ha)) with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact absurd rfl hax
          · exact List.mem_append_right _ h2'
      · intro ha; have hax : a ≠ x := fun heq => hne_r heq ha
        have hm_all : a ∈ l₁ ++ x :: l₂ :=
          (List.mem_append.mp ha).elim (List.mem_append_left _) (fun h2 => List.mem_append_right _ (.tail _ h2))
        rcases List.mem_cons.mp ((hmem a).mpr hm_all) with rfl | hxs
        · exact absurd rfl hax
        · exact hxs
    exact (ih hx_tl hy' hmem').cons x |>.trans List.perm_middle.symm

theorem list_nodup_eraseDups_p {α : Type _} [DecidableEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  suffices ∀ (ys bs : List α), bs.Nodup → (List.eraseDupsBy.loop (· == ·) ys bs).Nodup from this xs [] .nil
  intro ys; induction ys with
  | nil => intro bs hb; exact (List.Perm.nodup_iff (List.reverse_perm bs)).mpr (by simpa [List.eraseDupsBy.loop] using hb)
  | cons a ys ih =>
    intro bs hb; dsimp only [List.eraseDupsBy.loop]
    by_cases hmem : bs.any (a == ·) = Bool.true
    · simp [hmem, ih bs hb]
    · simp only [Bool.eq_false_iff.mpr hmem]
      exact ih (a :: bs) (List.nodup_cons.mpr ⟨fun ha => hmem (List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩), hb⟩)

theorem lookupRegionAbsId?_zip_getElem_p {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (hnd : rs.Nodup) (k : Nat)
    (hk₁ : k < ids.length) (hk₂ : k < rs.length) :
    lookupRegionAbsId? (ids.zip rs) (rs[k]'hk₂) = some (ids[k]'hk₁) := by
  induction ids generalizing rs k with
  | nil => simp at hk₁
  | cons id ids ih =>
    cases rs with
    | nil => simp at hk₂
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hr_not, hnd_tl⟩ := List.nodup_cons.mp hnd
      cases k with
      | zero => simp [lookupRegionAbsId?]
      | succ k' =>
        have hk₁' : k' < ids.length := Nat.lt_of_succ_lt_succ hk₁
        have hk₂' : k' < rs.length := Nat.lt_of_succ_lt_succ hk₂
        have hne : (r == rs[k']'hk₂') = Bool.false := beq_false_of_ne fun heq => hr_not (heq.symm ▸ List.getElem_mem hk₂')
        simp only [List.zip_cons_cons, lookupRegionAbsId?, List.getElem_cons_succ, List.findSome?, hne]
        exact ih hlen hnd_tl k' hk₁' hk₂'

theorem lookupRegionAbsId?_inj_p {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (hnd_ids : ids.Nodup) (hnd_rs : rs.Nodup)
    {r₁ r₂ : RegionVar} (hr₁ : r₁ ∈ rs) (hr₂ : r₂ ∈ rs)
    (heq : (lookupRegionAbsId? (ids.zip rs) r₁).getD 0 = (lookupRegionAbsId? (ids.zip rs) r₂).getD 0) : r₁ = r₂ := by
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hr₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hr₂
  rw [lookupRegionAbsId?_zip_getElem_p hlen hnd_rs k₁ (hlen.symm ▸ hk₁) hk₁,
    lookupRegionAbsId?_zip_getElem_p hlen hnd_rs k₂ (hlen.symm ▸ hk₂) hk₂] at heq
  dsimp only [Option.getD] at heq
  obtain rfl : k₁ = k₂ := hnd_ids.getElem_inj.mp heq; rfl

theorem lookupRegionAbsId?_mem_p {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (hnd_rs : rs.Nodup) {r : RegionVar} (hr : r ∈ rs) :
    ∃ id ∈ ids, lookupRegionAbsId? (ids.zip rs) r = some id := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  exact ⟨ids[k]'(hlen.symm ▸ hk), List.getElem_mem _, lookupRegionAbsId?_zip_getElem_p hlen hnd_rs k _ hk⟩

theorem lookupRegionAbsId?_eq_some_mem_zip_p :
    ∀ {xs : List (AbsId × RegionVar)} {r : RegionVar} {id : AbsId},
      lookupRegionAbsId? xs r = some id → (id, r) ∈ xs
  | [], _, _, h => by simp [lookupRegionAbsId?] at h
  | (_, r') :: _, r, _, h => by
    dsimp only [lookupRegionAbsId?] at h
    by_cases heq : (r' == r) = Bool.true
    · simp only [List.findSome?, heq, ↓reduceIte] at h
      obtain rfl := Option.some.inj h; obtain rfl := beq_iff_eq.mp heq; exact .head _
    · simp only [List.findSome?, Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at h
      exact .tail _ (lookupRegionAbsId?_eq_some_mem_zip_p h)

private theorem edgeSliceAux_nil_p (edgeChildTys : AbsId → AbsId → List DataTy)
    (prodId consId : AbsId) : ∀ cs, edgeSliceAux edgeChildTys prodId consId cs [] = []
  | [] => rfl
  | _ :: cs => by
    dsimp only [edgeSliceAux]; split
    · simp
    · simpa using edgeSliceAux_nil_p edgeChildTys prodId consId cs

theorem extraOutsEval_eq_of_map_snd_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (ctx₁ ctx₂ : NestedResCtx GF) (id₁ id₂ : AbsId) :
    ∀ {xs ys : List (AbsId × (List DataVal → IProp GF))},
      xs.map Prod.snd = ys.map Prod.snd →
      extraOutsEval (GF := GF) ctx₁ id₁ xs [] = extraOutsEval ctx₂ id₂ ys []
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := extraOutsEval_eq_of_map_snd_p ctx₁ ctx₂ id₁ id₂ (xs := xs) (ys := ys) h.2
    change iprop(x.2 (edgeSliceOf ctx₁ id₁ x.1 []) ∗ extraOutsEval ctx₁ id₁ xs []) =
      iprop(y.2 (edgeSliceOf ctx₂ id₂ y.1 []) ∗ extraOutsEval ctx₂ id₂ ys [])
    simp only [edgeSliceOf, edgeSliceAux_nil_p]; rw [h.1, ih]

theorem extraShrEval_eq_of_map_snd_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    ∀ {xs ys : List (AbsId × IProp GF)},
      xs.map Prod.snd = ys.map Prod.snd → extraShrEval (GF := GF) xs = extraShrEval ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := extraShrEval_eq_of_map_snd_p (xs := xs) (ys := ys) h.2
    change iprop(x.2 ∗ extraShrEval xs) = iprop(y.2 ∗ extraShrEval ys); rw [h.1, ih]

theorem lookupBacksITree_eq_some_iff_p {E : LeanDev.ITree.Effect} {ρ : SemEnv E} :
    ∀ {ids : List AbsId} {bs : List (BackClosure E)},
      lookupBacksITree ρ ids = some bs ↔ List.Forall₂ (fun id b => ρ.getBack id = some b) ids bs
  | [], bs => by
    cases bs with
    | nil => simp [lookupBacksITree]
    | cons _ _ => simp only [lookupBacksITree, Option.some.injEq, List.nil_eq, reduceCtorEq, false_iff]; intro h; cases h
  | id :: ids, bs => by
    dsimp only [lookupBacksITree]
    cases hb : ρ.getBack id with
    | none =>
      simp only [reduceCtorEq, false_iff]; intro hfa; cases hfa with | cons h0 _ => rw [hb] at h0; cases h0
    | some b₀ =>
      cases hrec : lookupBacksITree ρ ids with
      | none =>
        simp only [reduceCtorEq, false_iff]; intro hfa; cases hfa with | cons _ htl =>
          have hc := (lookupBacksITree_eq_some_iff_p (ids := ids)).mpr htl; rw [hrec] at hc; cases hc
      | some _ =>
        simp only [Option.some.injEq]; constructor
        · intro heq; subst heq; exact .cons hb ((lookupBacksITree_eq_some_iff_p (ids := ids)).mp hrec)
        · intro hfa; cases hfa with | cons h0 htl =>
            rw [hb] at h0; obtain rfl := Option.some.inj h0
            have h1 := (lookupBacksITree_eq_some_iff_p (ids := ids)).mpr htl
            rw [hrec] at h1; exact congrArg (b₀ :: ·) (Option.some.inj h1)

theorem remLinksRes_extract_dataValHasTy_p {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {links : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ links, (l.dataTy r).isSome = Bool.true) →
      remLinksRes (GF := GF) γt L S_sym r links hvs ⊢
        remLinksRes γt L S_sym r links hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (links.filterMap (InternalLink.dataTy r))⌝
  | [], [], _ => by
    iintro H; isplitl [H]
    · iexact H
    · ipureintro; exact .nil
  | [], _ :: _, _ => by dsimp only [remLinksRes]; iintro H; iexfalso; iexact H
  | l :: _, [], hvld => by
    obtain ⟨_, hdty⟩ := Option.isSome_iff_exists.mp (hvld l (.head _))
    dsimp only [remLinksRes]; rw [hdty]; iintro H; iexfalso; iexact H
  | l :: ls, hv :: hvs, hvld => by
    have hv_tl : ∀ x ∈ ls, (x.dataTy r).isSome = Bool.true := fun x hx => hvld x (.tail _ hx)
    obtain ⟨dt, hdty⟩ := Option.isSome_iff_exists.mp (hvld l (.head _))
    dsimp only [remLinksRes]; rw [hdty]; dsimp only; simp only [List.filterMap_cons, hdty]
    cases l with
    | mutLoan ℓ τ =>
      dsimp only [InternalLink.dataTy] at hdty; cases hdty
      iintro ⟨Hh, Ht⟩; irevert Hh; dsimp only [remLinkAtom]; iintro Hh
      icases Hh with ⟨%v_gb, Htok, %Hp⟩
      icases (remLinksRes_extract_dataValHasTy_p (links := ls) (hvs := hvs) hv_tl) $$ Ht with ⟨Ht', %hfa⟩
      isplitl [Htok Ht']
      · isplitl [Htok]
        · iexists v_gb; isplitl [Htok]
          · iexact Htok
          · ipureintro; exact Hp
        · iexact Ht'
      · ipureintro; exact .cons Hp.valHasType hfa
    | symProj σ τ =>
      have hg : giveBackDataTy? [r] τ = some dt := by simpa [InternalLink.dataTy] using hdty
      iintro ⟨Hh, Ht⟩; irevert Hh; dsimp only [remLinkAtom]; iintro ⟨Hpm, Hps⟩
      irevert Hpm; dsimp only [projMutAtom]
      cases hS : S_sym σ with
      | none => dsimp only; iintro Hpm; iexfalso; iexact Hpm
      | some r_s =>
        dsimp only; iintro Hpm
        have Hpm' : concreteProjMut (hlc := hlc) (GF := GF) γt r [(τ, r_s.lv)] [hv] ⊢
            concreteProjMut (hlc := hlc) (GF := GF) γt r [(τ, r_s.lv)] [hv] ∗
              ⌜List.Forall₂ DataValHasTy [hv] [dt]⌝ := by
          simpa [giveBackDataTy, hg] using concreteProjMut_extract_dataValHasTy (hlc := hlc) (GF := GF) γt r [(τ, r_s.lv)] [hv]
        have Hpm'' : ProjResMut (GF := GF) γt [r] τ r_s.lv hv ⊢
            ProjResMut (GF := GF) γt [r] τ r_s.lv hv ∗ ⌜List.Forall₂ DataValHasTy [hv] [dt]⌝ := by
          iintro H
          ihave H12 := Hpm' $$ [H]
          · dsimp only [concreteProjMut]; isplitl [H]
            · iexact H
            · ipureintro; trivial
          · icases H12 with ⟨H1, %hfa1⟩; irevert H1; dsimp only [concreteProjMut]; iintro ⟨H1', _⟩
            isplitl [H1']
            · iexact H1'
            · ipureintro; exact hfa1
        icases Hpm'' $$ Hpm with ⟨Hpm'', %hfa1⟩
        icases (remLinksRes_extract_dataValHasTy_p (links := ls) (hvs := hvs) hv_tl) $$ Ht with ⟨Ht', %hfa⟩
        isplitl [Hpm'' Hps Ht']
        · isplitl [Hpm'' Hps]
          · iframe Hpm'' Hps
          · iexact Ht'
        · ipureintro; exact .cons (List.forall₂_cons.mp hfa1).1 hfa

theorem mut_noBor_of_nestedInner_p
    {fd_sym : FunDecl} (_hne : fd_sym.nestedInnerRegions ≠ [])
    {τ : Ty} {v : LLBC.Val} {r : RegionVar}
    (hr : r ∈ fd_sym.nestedInnerRegions)
    (hshape : τ.staticShapeOk = Bool.true)
    (hregs : ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ fd_sym.regions)
    (houter_sub : ∀ ρ_in ∈ fd_sym.nestedInnerRegions,
      ∀ ρ' ∈ outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in,
        ρ' ∈ fd_sym.regions ∧ ρ' ∉ fd_sym.nestedInnerRegions)
    (hcol_sub : ∀ ρ_in, τ.collectNestedOuterRegions ρ_in ⊆
      outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in)
    {ℓ : LLBC.Loan} {τ_in : Ty}
    (hmem : (ℓ, τ_in) ∈ llbcLoansAt r τ v)
    (hprops : τ_in.hasBorrows = Bool.false ∨
      (τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true ∧
        τ_in.noRefInRef = Bool.true ∧ τ_in.containsRegion r = Bool.false)) :
    τ_in.hasBorrows = Bool.false := by
  rcases hprops with hnb | ⟨hb, hfl, _, hnc⟩
  · exact hnb
  · exfalso
    obtain ⟨ρ_in, hcr, hm_in⟩ := exists_containsRegion_p τ_in hb
    have hne_r : r ≠ ρ_in := fun heq => by subst heq; simp [hcr] at hnc
    have hcol : r ∈ τ.collectNestedOuterRegions ρ_in :=
      collectNestedOuter_mem_of_llbcLoansAt hne_r hmem
        (by simp [isNestedMutSlot, hb, Ty.flatMut_imp_nestedMutShapeOk hfl]) hcr hfl
    have hou : r ∈ outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in := hcol_sub ρ_in hcol
    have hne_ρ_st : ρ_in ≠ staticRegion := refMut_inner_region_ne_static_of_staticShapeOk hshape hmem hcr
    have hm_reg : ρ_in ∈ fd_sym.regions := by
      have hm_τ : ρ_in ∈ τ.allRegions := by
        clear hb hfl hnc hcol hne_r hcr hou _hne hr houter_sub hcol_sub hregs hshape hne_ρ_st
        induction τ generalizing v with
        | pair τ₀ τ₁ ih₀ ih₁ =>
          cases v with
          | pair v₀ v₁ =>
            simp only [llbcLoansAt, List.mem_append, Ty.allRegions] at hmem ⊢
            exact hmem.elim (fun h => .inl (ih₀ h)) (fun h => .inr (ih₁ h))
          | _ => simp [llbcLoansAt] at hmem
        | refMut _ _ =>
          cases v with
          | borrowMut _ _ =>
            simp only [llbcLoansAt] at hmem; split at hmem
            · simp only [List.mem_singleton] at hmem; obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
              exact List.mem_cons_of_mem _ hm_in
            · cases hmem
          | _ => simp [llbcLoansAt] at hmem
        | _ => cases v <;> simp [llbcLoansAt] at hmem
      exact mem_regions_of_allRegions_ne_static hregs hm_τ hne_ρ_st
    have hρ_in_nest : ρ_in ∈ fd_sym.nestedInnerRegions := by
      dsimp only [FunDecl.nestedInnerRegions, isNestedInnerRegion]
      refine List.mem_filter.mpr ⟨hm_reg, ?_⟩
      simp only [Bool.not_eq_true']
      exact List.isEmpty_eq_false_iff.mpr fun hnil => by rw [hnil] at hou; cases hou
    exact (houter_sub ρ_in hρ_in_nest r hou).2 hr

theorem llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil_p {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.nestedMutInnerDataTysAt r = [] → llbcNestedParamMutSlotsAt r τ v = []
  | τ, v, ht => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at ht
      cases v with
      | pair v₀ v₁ =>
        simp [llbcNestedParamMutSlotsAt,
          llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil_p (r := r) (τ := τ₀) (v := v₀) ht.1,
          llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil_p (r := r) (τ := τ₁) (v := v₁) ht.2]
      | _ => rfl
    | refMut ρ' τ_in =>
      dsimp only [Ty.nestedMutInnerDataTysAt] at ht
      cases v with
      | borrowMut _ _ =>
        dsimp only [llbcNestedParamMutSlotsAt]
        by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
        · simp only [hcond, ↓reduceIte] at ht ⊢
          cases hg : giveBackDataTy? [r] τ_in with
          | none => rfl
          | some _ => simp [hg] at ht
        · simp [Bool.eq_false_iff.mpr hcond]
      | _ => rfl
    | _ => cases v <;> rfl

theorem llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_p (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.collectNestedOuterRegions r = [] → llbcNestedParamMutSlotsAt r τ v = []
  | .pair _ _, v, h => by
    cases v with
    | pair _ _ =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_p _ h)
      simp [llbcNestedParamMutSlotsAt,
        llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_p r happ.1,
        llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_p r happ.2]
    | _ => simp [llbcNestedParamMutSlotsAt]
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut _ _ =>
      dsimp only [Ty.collectNestedOuterRegions, llbcNestedParamMutSlotsAt] at h ⊢
      by_cases hcond : ((ρ' != r) && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · rw [hcond] at h; simp only [↓reduceIte] at h; cases eraseDups_eq_nil_p _ h
      · simp [Bool.eq_false_iff.mpr hcond]
    | _ => simp [llbcNestedParamMutSlotsAt]
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .unsafeCell _, v, _ | .adt _, v, _ | .ref _ _, v, _ | .sum _ _, v, _ => by
    cases v <;> simp [llbcNestedParamMutSlotsAt]

theorem llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_p (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.collectNestedOuterRegions r = [] → llbcNestedAdtShrSlotsAt r τ v = []
  | .pair _ _, v, h => by
    cases v with
    | pair _ _ =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_p _ h)
      simp [llbcNestedAdtShrSlotsAt,
        llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_p r happ.1,
        llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_p r happ.2]
    | _ => simp [llbcNestedAdtShrSlotsAt]
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut _ _ =>
      dsimp only [Ty.collectNestedOuterRegions, llbcNestedAdtShrSlotsAt] at h ⊢
      by_cases hcond : ((ρ' != r) && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · rw [hcond] at h; simp only [↓reduceIte] at h; cases eraseDups_eq_nil_p _ h
      · simp [Bool.eq_false_iff.mpr hcond]
    | _ => simp [llbcNestedAdtShrSlotsAt]
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .unsafeCell _, v, _ | .adt _, v, _ | .ref _ _, v, _ | .sum _ _, v, _ => by
    cases v <;> simp [llbcNestedAdtShrSlotsAt]

theorem toDataTupleD_length_p :
    ∀ (tys : List DataTy) (x : EraseTupleD tys), (toDataTupleD tys x).length = tys.length
  | [], _ => rfl
  | [_], _ => by simp [toDataTupleD]
  | _ :: τ₁ :: τs, x => by simp [toDataTupleD, toDataTupleD_length_p (τ₁ :: τs) x.2]

theorem normalizeBackIn_take_len_p {E : LeanDev.ITree.Effect}
    (inTys : List DataTy) (b : BackClosure E) :
    normalizeBackIn inTys (fun ins => b (ins.take inTys.length)) = normalizeBackIn inTys b := by
  funext ins; dsimp only [normalizeBackIn]
  rw [List.take_of_length_le (Nat.le_of_eq (toDataTupleD_length_p inTys _))]

theorem concreteAbsInterpMainNestedG_normalizeBackIn_rem_p
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {remAbs : RegionVar → List DataVal → IProp GF} {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {remTys : List DataTy}
    (hrem_dvs : ∀ hvs, remAbs r hvs ⊢ remAbs r hvs ∗ ⌜List.Forall₂ DataValHasTy hvs remTys⌝)
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)} {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpMainNestedG (GF := GF) γt E remAbs remAbsShr r [] [] [] remTys.length
        borrowsOut projMutOut projShrOut shrIn shrOut v_back pureShr ⊢
      ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r [] [] [] remTys.length
        borrowsOut projMutOut projShrOut shrIn shrOut (normalizeBackIn remTys v_back) pureShr :=
  concreteAbsInterpMainNestedG_normalizeBackIn_ret
    (τ_ret := .unit) (v_ret_llbc := .lit .unit) (hv_ret := .lit .unit)
    (.plain rfl .unit) rfl rfl hrem_dvs rfl

theorem concreteAbsInterpOuterNestedG_normalizeBackIn_empty_p
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar} {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)} {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
        [] [] [] borrowsOut projMutOut projShrOut shrIn shrOut 0 v_back pureShr ⊢
      ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
        [] [] [] borrowsOut projMutOut projShrOut shrIn shrOut 0 (normalizeBackIn [] v_back) pureShr := by
  dsimp only [ConcreteAbsInterpOuterNestedG]; iintro H; isplit
  · icases BI.and_elim_l $$ H with Hl; iexact Hl
  · icases BI.and_elim_r $$ H with Hr
    iintro %loanHVs %nestedIns %Φ_fail %Ψ %hlen Hwp Hmut Hpmut Hraw Hps
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen; subst hnil
    dsimp only [normalizeBackIn, fromDataTupleD, toDataTupleD]
    let emp_lvs : List DataVal := []
    iapply Hr $$ %emp_lvs %nestedIns %Φ_fail %Ψ %rfl Hwp Hmut Hpmut Hraw Hps

theorem concreteAbsInterpPipeG_congr_remAbs_p
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs remAbs' : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr remAbsShr' : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {pendingLoansIn : List (LLBC.Loan × Ty)}
    {outerParents : List (RegionVar × Nat)} {pendingBorrowsOut : List (LLBC.Loan × Ty)}
    {remTysLen : Nat} {b_pipe : BackClosure Eff} {pureShr : Bool}
    (hrem : ∀ hvs, remAbs r hvs ⊣⊢ remAbs' r hvs) (hremShr : remAbsShr r ⊣⊢ remAbsShr' r) :
    ConcreteAbsInterpPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe pureShr ⊢
      ConcreteAbsInterpPipeG γt E resBor resLoan remAbs' outerChildEdge
        remAbsShr' outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe pureShr := by
  dsimp only [ConcreteAbsInterpPipeG]; iintro H; isplit
  · iintro %hp Hpin_shr Hchild_shr
    icases BI.and_elim_l $$ H with Hl
    imod Hl $$ %hp Hpin_shr Hchild_shr with ⟨Hpout_shr, Hrem_shr⟩
    imodintro; isplitl [Hpout_shr]; · iexact Hpout_shr
    · iapply (hremShr).1; iexact Hrem_shr
  · iintro %pipeIns %Φ_fail %Ψ %hlen Hwp Hpend Hchild Hchild_shr
    icases BI.and_elim_r $$ H with Hr
    imod Hr $$ %pipeIns %Φ_fail %Ψ %hlen Hwp Hpend Hchild Hchild_shr with
      ⟨%pipeOuts, %hlen_o, HΨ, Hpout, Hrem, Hrem_shr⟩
    imodintro; iexists pipeOuts
    isplitl []; · ipureintro; exact hlen_o
    isplitl [HΨ]; · iexact HΨ
    isplitl [Hpout]; · iexact Hpout
    isplitl [Hrem]; · iapply (hrem _).1; iexact Hrem
    · iapply (hremShr).1; iexact Hrem_shr

end PanicExitHelpers

end LeanDev.LLBCSharp.IrisWP
