import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetBridge
import LeanDev.LLBCSharp.IrisWP.OwnStateNestedShrSpine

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

end LeanDev.LLBCSharp.IrisWP
