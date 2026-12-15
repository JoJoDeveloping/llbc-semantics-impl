import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedMultiWait
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetPipe
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetHelpers
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedPanic

/-!
# Stage 1b `FinalSym.mkNested` Exit & Top-Level Nested Function Soundness (`FnSoundNestedMain`)

Companion module to `FnSoundNestedTop` containing:
1. Pure normalization & `pureShr` lift lemmas for `ConcreteAbsInterpMainNestedG` and
   `ConcreteAbsInterpOuterNestedG`.
2. `mkNested_regions_extract`: Stage 1b per-region extraction over `buildNestedAbsList` /
   `pairRegionsWithNestedBacks`, wiring `pipe_entry_to_ConcreteAbsInterpPipeG`,
   `main_entry_to_ConcreteAbsInterpMainNestedG`, and `outer_entry_to_ConcreteAbsInterpOuterNestedG`.
3. `finalSym_mkNested_exit_to_funSpecPostNested(_extract)` for `FinalSym.mkNested`.
4. `outerBorrowMutLoans_nodup_of_ownVal`, `*_congr_mspecs`, `funSpecPreNested_eq_funSpecPre`,
   `BorrowChecksSemNested`, `fn_body_sound_sym_flat_in_nested_gen`, and
   `fn_body_sound_sym_nested_gen`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp
open Iris BI

section Stage1bMainExit

private theorem list_nodup_perm_iff {α : Type _} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y ys => exfalso; exact (hmem y).mpr (.head _) |> fun h => by cases h
  | cons x xs ih =>
    obtain ⟨hx_not, hx_tl⟩ := List.nodup_cons.mp hx
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((hmem x).mp (.head _))
    have happ_hy := List.nodup_append.mp hy
    have hx_l2 := List.nodup_cons.mp happ_hy.2.1
    have hy' : (l₁ ++ l₂).Nodup :=
      List.nodup_append.mpr ⟨happ_hy.1, hx_l2.2, fun a ha b hb => happ_hy.2.2 a ha b (.tail _ hb)⟩
    have hmem' : ∀ a, a ∈ xs ↔ a ∈ l₁ ++ l₂ := by
      intro a
      constructor
      · intro ha
        have hne : a ≠ x := fun heq => hx_not (heq ▸ ha)
        have hm := (hmem a).mp (.tail _ ha)
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h1 | rfl | h2
        · exact .inl h1
        · exact absurd rfl hne
        · exact .inr h2
      · intro ha
        have hm12 : a ∈ l₁ ++ x :: l₂ := by
          simp only [List.mem_append, List.mem_cons] at ha ⊢
          rcases ha with h1 | h2
          · exact .inl h1
          · exact .inr (.inr h2)
        have hne : a ≠ x := fun heq => by
          subst heq
          rcases List.mem_append.mp ha with h1 | h2
          · exact happ_hy.2.2 _ h1 _ (.head _) rfl
          · exact hx_l2.1 h2
        rcases List.mem_cons.mp ((hmem a).mpr hm12) with rfl | htl
        · exact absurd rfl hne
        · exact htl
    exact (List.Perm.cons x (ih hx_tl hy' hmem')).trans List.perm_middle.symm

private theorem eraseDups_eq_nil_main {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.eraseDups = [] → xs = []
  | [], _ => rfl
  | x :: xs, h => by simp [List.eraseDups_cons] at h

private theorem list_nodup_eraseDups_main {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  dsimp only [List.eraseDups]
  suffices hgen : ∀ (ys bs : List α), bs.Nodup → (List.eraseDupsBy.loop (· == ·) ys bs).Nodup from
    hgen xs [] .nil
  intro ys
  induction ys with
  | nil =>
    intro bs hb
    exact (List.Perm.nodup_iff (List.reverse_perm bs)).mpr (by simpa [List.eraseDupsBy.loop] using hb)
  | cons a ys ih =>
    intro bs hb
    dsimp only [List.eraseDupsBy.loop]
    by_cases hmem : bs.any (a == ·) = Bool.true
    · simp [hmem, ih bs hb]
    · have hf : bs.any (a == ·) = Bool.false := Bool.eq_false_iff.mpr hmem
      simp only [hf]
      exact ih (a :: bs) (List.nodup_cons.mpr ⟨fun ha => hmem (List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩), hb⟩)

private theorem lookupRegionAbsId?_zip_getElem_main {ids : List AbsId} {rs : List RegionVar}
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
        have hne : (r == rs[k']'hk₂') = Bool.false :=
          beq_false_of_ne fun heq => hr_not (heq.symm ▸ List.getElem_mem hk₂')
        simp only [List.zip_cons_cons, lookupRegionAbsId?, List.getElem_cons_succ, List.findSome?, hne]
        exact ih hlen hnd_tl k' hk₁' hk₂'

mutual
private theorem llbcTy_hasBorrows_exists_region :
    ∀ {τ : LLBC.Ty}, τ.hasBorrows = Bool.true →
      ∃ ρ, τ.containsRegion ρ = Bool.true ∧ ρ ∈ τ.allRegions
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨ρ, hc, hm⟩ := llbcTy_hasBorrows_exists_region h0
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hc], by simp [LLBC.Ty.allRegions, hm]⟩
    · obtain ⟨ρ, hc, hm⟩ := llbcTy_hasBorrows_exists_region h1
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hc], by simp [LLBC.Ty.allRegions, hm]⟩
  | .ref ρ _, _ | .refMut ρ _, _ =>
    ⟨ρ, by simp [LLBC.Ty.containsRegion], by simp [LLBC.Ty.allRegions]⟩
  | .unsafeCell τ', h => by
    simp only [LLBC.Ty.hasBorrows] at h
    obtain ⟨ρ, hc, hm⟩ := llbcTy_hasBorrows_exists_region h
    exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hc], by simp [LLBC.Ty.allRegions, hm]⟩
  | .adt (.mk nm args m sz fl rs hsz), h => by
    simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with hne | hargs
    · cases rs with
      | nil => simp at hne
      | cons r _ =>
        exact ⟨r, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion],
          by simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions]⟩
    · obtain ⟨ρ, hc, hm⟩ := llbcTyList_hasBorrows_exists_region hargs
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion, hc],
        by simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, hm]⟩

private theorem llbcTyList_hasBorrows_exists_region :
    ∀ {ts : LLBC.TyList}, ts.hasBorrows = Bool.true →
      ∃ ρ, ts.containsRegion ρ = Bool.true ∧ ρ ∈ ts.allRegions
  | .nil, h => by simp [LLBC.TyList.hasBorrows] at h
  | .cons t ts', h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with ht | hts'
    · obtain ⟨ρ, hc, hm⟩ := llbcTy_hasBorrows_exists_region ht
      exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hc], by simp [LLBC.TyList.allRegions, hm]⟩
    · obtain ⟨ρ, hc, hm⟩ := llbcTyList_hasBorrows_exists_region hts'
      exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hc], by simp [LLBC.TyList.allRegions, hm]⟩
end

private theorem ty_hasBorrows_exists_region :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.true →
      ∃ ρ, τ.containsRegion ρ = Bool.true ∧ ρ ∈ τ.allRegions := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ => simp [Ty.hasBorrows] at h
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · obtain ⟨ρ, hc, hm⟩ := ih₀ h0
      exact ⟨ρ, by simp [Ty.containsRegion, hc], by simp [Ty.allRegions, hm]⟩
    · obtain ⟨ρ, hc, hm⟩ := ih₁ h1
      exact ⟨ρ, by simp [Ty.containsRegion, hc], by simp [Ty.allRegions, hm]⟩
  | ref ρ _ | refMut ρ _ =>
    exact ⟨ρ, by simp [Ty.containsRegion], by simp [Ty.allRegions]⟩
  | unsafeCell τ' ih =>
    simp only [Ty.hasBorrows] at h
    obtain ⟨ρ, hc, hm⟩ := ih h
    exact ⟨ρ, by simp [Ty.containsRegion, hc], by simp [Ty.allRegions, hm]⟩
  | adt s =>
    simp only [Ty.hasBorrows] at h
    exact llbcTy_hasBorrows_exists_region (τ := .adt s) h

private theorem mut_noBor_of_nestedInner_ns
    {fd_sym : FunDecl} (_hne : fd_sym.nestedInnerRegions ≠ [])
    (_hws2 : wellShapedNested2Sig fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy = Bool.true)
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
    obtain ⟨ρ_in, hcr, hm_in⟩ := ty_hasBorrows_exists_region hb
    have hne_r : r ≠ ρ_in := fun heq => by subst heq; simp [hcr] at hnc
    have hcol : r ∈ τ.collectNestedOuterRegions ρ_in :=
      collectNestedOuter_mem_of_llbcLoansAt hne_r hmem
        (by simp [isNestedMutSlot, hb, Ty.flatMut_imp_nestedMutShapeOk hfl]) hcr hfl
    have hou : r ∈ outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in := hcol_sub ρ_in hcol
    have hne_ρ_st : ρ_in ≠ staticRegion :=
      refMut_inner_region_ne_static_of_staticShapeOk hshape hmem hcr
    have hm_reg : ρ_in ∈ fd_sym.regions := by
      have hm_τ : ρ_in ∈ τ.allRegions := by
        clear hb hfl hnc hcol hne_r hcr hou _hws2 _hne hr houter_sub hcol_sub hregs hshape hne_ρ_st
        induction τ generalizing v with
        | pair τ₀ τ₁ ih₀ ih₁ =>
          cases v with
          | pair v₀ v₁ =>
            simp only [llbcLoansAt, List.mem_append, Ty.allRegions] at hmem ⊢
            exact hmem.elim (fun h => .inl (ih₀ h)) (fun h => .inr (ih₁ h))
          | _ => simp [llbcLoansAt] at hmem
        | refMut ρ' τ' =>
          cases v with
          | borrowMut _ _ =>
            simp only [llbcLoansAt] at hmem
            split at hmem
            · simp only [List.mem_singleton] at hmem
              obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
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

private theorem llbcLoansAt_map_eraseTyData_direct_main {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    {hv : DataVal} (htm : TyMatchesLLBC τ v_llbc hv) :
    (llbcLoansAt r τ v_llbc).map (fun p => eraseTyData p.2) = τ.directMutDataTysAt r := by
  induction htm with
  | plain hnb _ =>
    rw [llbcLoansAt_eq_nil_of_hasBorrows_false hnb]
    have hd : ∀ t : Ty, t.hasBorrows = Bool.false → t.directMutDataTysAt r = [] := by
      intro t ht
      induction t with
      | pair t₀ t₁ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.directMutDataTysAt, ih₀ ht.1, ih₁ ht.2]
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => rfl
    rw [hd _ hnb]; rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [llbcLoansAt, List.map_append, Ty.directMutDataTysAt, ih₀, ih₁]
  | @«mut» ρ _ _ _ _ _ _ =>
    dsimp only [llbcLoansAt, Ty.directMutDataTysAt]
    by_cases h : ρ == r <;> simp [h]
  | @mutProj ρ _ _ _ _ _ _ _ =>
    dsimp only [llbcLoansAt, Ty.directMutDataTysAt]
    by_cases h : ρ == r <;> simp [h]
  | shr _ | shrProj _ _ _ | left _ _ | right _ _ | adt _ _ _ _ => rfl

private theorem absMutLoanInputs_extract_dataValHasTy_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      absMutLoanInputs (GF := GF) γt L slots hvs ⊢
        absMutLoanInputs γt L slots hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (slots.map (fun p => eraseTyData p.2))⌝
  | [], [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], _ :: _ | _ :: _, [] => by
    dsimp only [absMutLoanInputs]; iintro H; iexfalso; iexact H
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [absMutLoanInputs, List.map_cons]
    iintro ⟨Hhead, Htail⟩
    icases Hhead with ⟨%v_gb, Htok, %Hplain⟩
    icases (absMutLoanInputs_extract_dataValHasTy_main (slots := rest) (hvs := hvs)) $$ Htail with
      ⟨Htail', %hfa_tail⟩
    have hdv : DataValHasTy hv (eraseTyData τ) := Hplain.valHasType
    isplitl [Htok Htail']
    · isplitl [Htok]
      · iexists v_gb; isplitl [Htok]; · iexact Htok
        ipureintro; exact Hplain
      · iexact Htail'
    · ipureintro; exact .cons hdv hfa_tail

private theorem absMutLoanInputsNested_extract_dataValHasTy_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        absMutLoanInputsNested γt L slots hvs nestedIns ∗
          ⌜List.Forall₂ DataValHasTy hvs (slots.map (fun p => eraseTyData p.2))⌝
  | [], [], [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ => by
    dsimp only [absMutLoanInputsNested]; iintro H; iexfalso; iexact H
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns => by
    dsimp only [absMutLoanInputsNested, List.map_cons]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nestedIns with
      | nil => iintro H; iexfalso; iexact H
      | cons nh ntl =>
        iintro ⟨Hhead, Htail⟩
        icases Hhead with ⟨Htok, Hshr_n, %hres⟩
        icases (absMutLoanInputsNested_extract_dataValHasTy_main (slots := rest) (hvs := hvs)
          (nestedIns := ntl)) $$ Htail with ⟨Htail', %hfa_tail⟩
        have hdv : DataValHasTy hv (eraseTyData τ) := hres.1.valHasType
        isplitl [Htok Hshr_n Htail']
        · isplitl [Htok Hshr_n]
          · isplitl [Htok]; · iexact Htok
            isplitl [Hshr_n]; · iexact Hshr_n
            ipureintro; exact hres
          · iexact Htail'
        · ipureintro; exact .cons hdv hfa_tail
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, Htail⟩
      icases Hhead with ⟨%v_gb, Htok, %Hplain⟩
      icases (absMutLoanInputsNested_extract_dataValHasTy_main (slots := rest) (hvs := hvs)
        (nestedIns := nestedIns)) $$ Htail with ⟨Htail', %hfa_tail⟩
      isplitl [Htok Htail']
      · isplitl [Htok]
        · iexists v_gb; isplitl [Htok]; · iexact Htok
          ipureintro; exact Hplain
        · iexact Htail'
      · ipureintro; exact .cons Hplain.valHasType hfa_tail

private theorem concreteAbsInterpMainNestedG_normalizeBackIn_ns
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
    (hproj_eq : projMutIn = llbcMutProjSlotsAt r τ_ret v_ret_llbc)
    {remTys : List DataTy}
    (hrem_dvs : ∀ hvs, remAbs r hvs ⊢
      remAbs r hvs ∗ ⌜List.Forall₂ DataValHasTy hvs remTys⌝)
    {inTys : List DataTy}
    (hinTys_eq : inTys = τ_ret.mutBorrowDataTysAt r ++ remTys)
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
  · iintro %mainIns %Φ_panic %Ψ %hlen Hwp Hmut Hpmut Hrem Hrem_shr Hps
    icases absMutLoanInputs_extract_dataValHasTy_main $$ Hmut with ⟨Hmut', %hfa_loans⟩
    rw [llbcLoansAt_map_eraseTyData_direct_main htm_ret] at hfa_loans
    icases concreteProjMut_extract_dataValHasTy γt r (llbcMutProjSlotsAt r τ_ret v_ret_llbc)
        ((mainIns.take ((llbcLoansAt r τ_ret v_ret_llbc).length +
          (llbcMutProjSlotsAt r τ_ret v_ret_llbc).length)).drop (llbcLoansAt r τ_ret v_ret_llbc).length)
        $$ Hpmut with ⟨Hpmut', %hfa_proj⟩
    rw [llbcMutProjSlotsAt_map_giveBackDataTy htm_ret] at hfa_proj
    icases (hrem_dvs (mainIns.drop ((llbcLoansAt r τ_ret v_ret_llbc).length +
        (llbcMutProjSlotsAt r τ_ret v_ret_llbc).length))) $$ Hrem with ⟨Hrem', %hfa_rem⟩
    have hfa_all : List.Forall₂ DataValHasTy mainIns inTys := by
      have hsplit : mainIns =
          mainIns.take (llbcLoansAt r τ_ret v_ret_llbc).length ++
          ((mainIns.take ((llbcLoansAt r τ_ret v_ret_llbc).length +
              (llbcMutProjSlotsAt r τ_ret v_ret_llbc).length)).drop
            (llbcLoansAt r τ_ret v_ret_llbc).length ++
           mainIns.drop ((llbcLoansAt r τ_ret v_ret_llbc).length +
            (llbcMutProjSlotsAt r τ_ret v_ret_llbc).length)) := by
        rw [← List.append_assoc, List.drop_take, Nat.add_sub_cancel_left]
        have hdrop_eq : mainIns.drop ((llbcLoansAt r τ_ret v_ret_llbc).length +
              (llbcMutProjSlotsAt r τ_ret v_ret_llbc).length) =
            (mainIns.drop (llbcLoansAt r τ_ret v_ret_llbc).length).drop
              (llbcMutProjSlotsAt r τ_ret v_ret_llbc).length := by
          rw [List.drop_drop, Nat.add_comm]
        rw [List.append_assoc, hdrop_eq, List.take_append_drop, List.take_append_drop]
      rw [hsplit, hinTys_eq, Ty.mutBorrowDataTysAt, List.append_assoc]
      exact hfa_loans.append (hfa_proj.append hfa_rem)
    rw [normalizeBackIn_of_forall2 v_back hfa_all]
    ihave Hr := BI.and_elim_r $$ H
    ihave Hr1 := Hr $$ []
    · ipureintro; exact hlen
    ihave Hr2 := Hr1 $$ Hwp
    ihave Hr3 := Hr2 $$ Hmut'
    ihave Hr4 := Hr3 $$ Hpmut'
    ihave Hr5 := Hr4 $$ Hrem'
    ihave Hr6 := Hr5 $$ Hrem_shr
    iapply Hr6; iexact Hps

private theorem concreteAbsInterpOuterNestedG_normalizeBackIn_ns
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar}
    {τ_ret : Ty} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (htm_ret : TyMatchesLLBC τ_ret v_ret_llbc hv_ret)
    {loansIn : List (LLBC.Loan × Ty)}
    (hloans_eq : loansIn = llbcLoansAt r τ_ret v_ret_llbc)
    {projMutIn projShrIn : List (Ty × LLBC.Val)}
    (hproj_eq : projMutIn = llbcMutProjSlotsAt r τ_ret v_ret_llbc)
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {childTysLen : Nat} {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
        loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut shrIn shrOut childTysLen
        v_back pureShr ⊢
      ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
        loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut shrIn shrOut childTysLen
        (normalizeBackIn (τ_ret.mutBorrowDataTysAt r) v_back) pureShr := by
  subst hloans_eq hproj_eq
  dsimp only [ConcreteAbsInterpOuterNestedG]
  iintro H
  isplit
  · iintro %hp Hshr Hps
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hp
    ihave Hl2 := Hl1 $$ Hshr
    iapply Hl2; iexact Hps
  · iintro %loanHVs %nestedIns %Φ_panic %Ψ %hlen Hwp Hmut Hpmut Hraw Hps
    icases absMutLoanInputsNested_extract_dataValHasTy_main $$ Hmut with ⟨Hmut', %hfa_loans⟩
    rw [llbcLoansAt_map_eraseTyData_direct_main htm_ret] at hfa_loans
    icases concreteProjMut_extract_dataValHasTy γt r (llbcMutProjSlotsAt r τ_ret v_ret_llbc)
        (loanHVs.drop (llbcLoansAt r τ_ret v_ret_llbc).length) $$ Hpmut with ⟨Hpmut', %hfa_proj⟩
    rw [llbcMutProjSlotsAt_map_giveBackDataTy htm_ret] at hfa_proj
    have hfa_all : List.Forall₂ DataValHasTy loanHVs (τ_ret.mutBorrowDataTysAt r) := by
      rw [← List.take_append_drop (llbcLoansAt r τ_ret v_ret_llbc).length loanHVs, Ty.mutBorrowDataTysAt]
      exact hfa_loans.append hfa_proj
    rw [normalizeBackIn_of_forall2 v_back hfa_all]
    ihave Hr := BI.and_elim_r $$ H
    ihave Hr1 := Hr $$ []
    · ipureintro; exact hlen
    ihave Hr2 := Hr1 $$ Hwp
    ihave Hr3 := Hr2 $$ Hmut'
    ihave Hr4 := Hr3 $$ Hpmut'
    ihave Hr5 := Hr4 $$ Hraw
    iapply Hr5; iexact Hps

private theorem concreteAbsInterpPipeG_congr_remAbs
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
    (hrem : ∀ hvs, remAbs r hvs ⊣⊢ remAbs' r hvs)
    (hremShr : remAbsShr r ⊣⊢ remAbsShr' r) :
    ConcreteAbsInterpPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe pureShr ⊢
      ConcreteAbsInterpPipeG γt E resBor resLoan remAbs' outerChildEdge
        remAbsShr' outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe pureShr := by
  dsimp only [ConcreteAbsInterpPipeG]
  iintro H
  isplit
  · iintro %hp Hpin_shr Hchild_shr
    ihave Hl := BI.and_elim_l $$ H
    imod Hl $$ %hp Hpin_shr Hchild_shr with ⟨Hpout_shr, Hrem_shr⟩
    imodintro
    isplitl [Hpout_shr]; · iexact Hpout_shr
    · iapply (hremShr).1; iexact Hrem_shr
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
    · iapply (hremShr).1; iexact Hrem_shr

private theorem concreteAbsInterpMainNestedG_pureShr_lift_ns
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {r : RegionVar} {fd : FunDecl} {arg_llbcs : List LLBC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remTysLen : Nat} {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut : List (Ty × LLBC.Val)} {shrIn : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {targetPure : Bool} :
    ConcreteAbsInterpMainNestedG (GF := GF) γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTysLen
        borrowsOut projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) v_back (LeanDev.ITree.Iris.pureShrM GF Eff) ⊢
      ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r loansIn projMutIn projShrIn remTysLen
        borrowsOut projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) v_back targetPure := by
  iintro H
  dsimp only [ConcreteAbsInterpMainNestedG]
  isplit
  · iintro _ Hshr Hps Hrem_shr
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure
    ihave Hl2 := Hl1 $$ Hshr
    ihave Hl3 := Hl2 $$ Hps
    iapply Hl3; iexact Hrem_shr
  · icases BI.and_elim_r $$ H with Hr; iexact Hr

private theorem concreteAbsInterpOuterNestedG_pureShr_lift_ns
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar}
    {fd : FunDecl} {arg_llbcs : List LLBC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)}
    {projMutOut : List (Ty × LLBC.Val)} {shrIn : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {childTysLen : Nat} {v_back : BackClosure Eff} {targetPure : Bool} :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
        loansIn projMutIn projShrIn borrowsOut projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) childTysLen v_back (LeanDev.ITree.Iris.pureShrM GF Eff) ⊢
      ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
        loansIn projMutIn projShrIn borrowsOut projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) childTysLen v_back targetPure := by
  iintro H
  dsimp only [ConcreteAbsInterpOuterNestedG]
  isplit
  · iintro _ Hshr Hps
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hpure
    ihave Hl2 := Hl1 $$ Hshr
    iapply Hl2; iexact Hps
  · icases BI.and_elim_r $$ H with Hr; iexact Hr

private theorem concretePendingProjOutputs_congr_resLoan_ns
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
      · iapply (concretePendingProjOutputs_congr_resLoan_ns hmono)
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
          · iapply (concretePendingProjOutputs_congr_resLoan_ns hmono)
            iexact Htl
  | [], [], _ :: _ | _ :: _, [], _ => BI.false_elim

private theorem concreteAbsInterpPipeG_false_congr_resLoan_ns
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
    {remTysLen : Nat} {b_pipe : BackClosure Eff}
    (hmono : ∀ ℓ v shr hv, resLoan' ℓ v shr hv ⊢ resLoan ℓ v shr hv) :
    ConcreteAbsInterpPipeG (GF := GF) γt E resBor resLoan remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe
        Bool.false ⊢
      ConcreteAbsInterpPipeG γt E resBor resLoan' remAbs outerChildEdge
        remAbsShr outerChildEdgeShr r pendingLoansIn outerParents pendingBorrowsOut remTysLen b_pipe
        Bool.false := by
  dsimp only [ConcreteAbsInterpPipeG]
  iintro H
  isplit
  · iintro %hf _ _; cases hf
  · iintro %pipeIns %Φ_panic %Ψ %hlen Hwp Hpend Hchild Hchild_shr
    ihave Hr := BI.and_elim_r $$ H
    imod Hr $$ %pipeIns %Φ_panic %Ψ %hlen Hwp Hpend Hchild Hchild_shr with
      ⟨%pipeOuts, %hlen_po, HΨ, Hpout, Hrem, Hrem_shr⟩
    imodintro
    iexists pipeOuts
    isplitl []; · ipureintro; exact hlen_po
    iframe HΨ Hrem Hrem_shr
    iapply (concretePendingProjOutputs_congr_resLoan_ns hmono)
    iexact Hpout

private theorem edgeSliceAux_nil (edgeChildTys : AbsId → AbsId → List DataTy)
    (prodId consId : AbsId) : ∀ cs, edgeSliceAux edgeChildTys prodId consId cs [] = []
  | [] => rfl
  | _ :: cs => by
    dsimp only [edgeSliceAux]
    split
    · simp
    · simpa using edgeSliceAux_nil edgeChildTys prodId consId cs

private theorem extraOutsEval_eq_of_map_snd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (ctx₁ ctx₂ : NestedResCtx GF) (id₁ id₂ : AbsId) :
    ∀ {xs ys : List (AbsId × (List DataVal → IProp GF))},
      xs.map Prod.snd = ys.map Prod.snd →
      extraOutsEval (GF := GF) ctx₁ id₁ xs [] = extraOutsEval ctx₂ id₂ ys []
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := extraOutsEval_eq_of_map_snd ctx₁ ctx₂ id₁ id₂ (xs := xs) (ys := ys) h.2
    change iprop(x.2 (edgeSliceOf ctx₁ id₁ x.1 []) ∗ extraOutsEval ctx₁ id₁ xs []) =
      iprop(y.2 (edgeSliceOf ctx₂ id₂ y.1 []) ∗ extraOutsEval ctx₂ id₂ ys [])
    simp only [edgeSliceOf, edgeSliceAux_nil]
    rw [h.1, ih]

private theorem extraShrEval_eq_of_map_snd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    ∀ {xs ys : List (AbsId × IProp GF)},
      xs.map Prod.snd = ys.map Prod.snd →
      extraShrEval (GF := GF) xs = extraShrEval ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := extraShrEval_eq_of_map_snd (xs := xs) (ys := ys) h.2
    change iprop(x.2 ∗ extraShrEval xs) = iprop(y.2 ∗ extraShrEval ys)
    rw [h.1, ih]

private theorem lookupBacksITree_eq_some_iff {E : LeanDev.ITree.Effect} {ρ : SemEnv E} :
    ∀ {ids : List AbsId} {bs : List (BackClosure E)},
      lookupBacksITree ρ ids = some bs ↔
        List.Forall₂ (fun id b => ρ.getBack id = some b) ids bs
  | [], bs => by
    cases bs with
    | nil => simp [lookupBacksITree]
    | cons _ _ =>
      simp only [lookupBacksITree, Option.some.injEq, List.nil_eq, reduceCtorEq, false_iff]
      intro h; cases h
  | id :: ids, bs => by
    dsimp only [lookupBacksITree]
    cases hb : ρ.getBack id with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hfa; cases hfa with | cons h0 _ => rw [hb] at h0; cases h0
    | some b₀ =>
      cases hrec : lookupBacksITree ρ ids with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro hfa
        cases hfa with
        | cons _ htl =>
          have hc := (lookupBacksITree_eq_some_iff (ids := ids)).mpr htl
          rw [hrec] at hc; cases hc
      | some bs_tl =>
        simp only [Option.some.injEq]
        constructor
        · intro heq; subst heq
          exact .cons hb ((lookupBacksITree_eq_some_iff (ids := ids)).mp hrec)
        · intro hfa
          cases hfa with
          | cons h0 htl =>
            rw [hb] at h0; obtain rfl := Option.some.inj h0
            have h1 := (lookupBacksITree_eq_some_iff (ids := ids)).mpr htl
            rw [hrec] at h1; exact congrArg (b₀ :: ·) (Option.some.inj h1)

private theorem llbcShrLeavesNested_mem_allRegions :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal} {p : RegionVar × LLBC.Loan × Ty × DataVal},
      p ∈ llbcShrLeavesNested τ v hv → p.1 ∈ τ.allRegions
  | .pair τ₀ τ₁, v, hv, p, hp => by
    cases v with
    | pair v₀ v₁ =>
      cases hv with
      | pair hv₀ hv₁ =>
        simp only [llbcShrLeavesNested, List.mem_append, Ty.allRegions] at hp ⊢
        exact hp.elim (fun h => .inl (llbcShrLeavesNested_mem_allRegions h))
          (fun h => .inr (llbcShrLeavesNested_mem_allRegions h))
      | _ => simp [llbcShrLeavesNested] at hp
    | _ => simp [llbcShrLeavesNested] at hp
  | .sum τ₀ τ₁, v, hv, p, hp => by
    cases v with
    | left v₀ _ =>
      cases hv with
      | inl hv₀ =>
        simp only [llbcShrLeavesNested] at hp
        exact List.mem_append_left _ (llbcShrLeavesNested_mem_allRegions hp)
      | _ => simp [llbcShrLeavesNested] at hp
    | right v₁ _ =>
      cases hv with
      | inr hv₁ =>
        simp only [llbcShrLeavesNested] at hp
        exact List.mem_append_right _ (llbcShrLeavesNested_mem_allRegions hp)
      | _ => simp [llbcShrLeavesNested] at hp
    | _ => simp [llbcShrLeavesNested] at hp
  | .ref ρ _, v, _, p, hp => by
    cases v with
    | borrowShr _ => simp only [llbcShrLeavesNested, List.mem_singleton] at hp; subst hp; simp [Ty.allRegions]
    | _ => simp [llbcShrLeavesNested] at hp
  | .refMut ρ τ_in, v, hv, p, hp => by
    cases v with
    | borrowMut _ v_in =>
      dsimp only [llbcShrLeavesNested] at hp
      by_cases hcond : (τ_in.hasBorrows && τ_in.flatMut) = Bool.true
      · simp only [hcond, ↓reduceIte] at hp
        have hmem : p.1 ∈ τ_in.allRegions := by
          have go : ∀ (t : Ty) (v : LLBC.Val) (d : DataVal), p ∈ llbcShrLeaves t v d → p.1 ∈ t.allRegions := by
            intro t
            induction t with
            | pair t₀ t₁ ih₀ ih₁ =>
              intro v d hp'
              cases v with
              | pair va vb =>
                cases d with
                | pair ha hb =>
                  simp only [llbcShrLeaves, List.mem_append, Ty.allRegions] at hp' ⊢
                  exact hp'.elim (fun h => .inl (ih₀ va ha h)) (fun h => .inr (ih₁ vb hb h))
                | _ => simp [llbcShrLeaves] at hp'
              | _ => simp [llbcShrLeaves] at hp'
            | sum t₀ t₁ ih₀ ih₁ =>
              intro v d hp'
              cases v with
              | left va _ =>
                cases d with
                | inl ha => exact List.mem_append_left _ (ih₀ va ha (by simpa [llbcShrLeaves] using hp'))
                | _ => simp [llbcShrLeaves] at hp'
              | right vb _ =>
                cases d with
                | inr hb => exact List.mem_append_right _ (ih₁ vb hb (by simpa [llbcShrLeaves] using hp'))
                | _ => simp [llbcShrLeaves] at hp'
              | _ => simp [llbcShrLeaves] at hp'
            | ref ρ' _ =>
              intro v d hp'
              cases v <;> simp [llbcShrLeaves] at hp'
              obtain ⟨rfl, _⟩ := Prod.mk.inj hp'; simp [Ty.allRegions]
            | refMut _ _ ih =>
              intro v d hp'
              cases v with
              | borrowMut _ v_in =>
                dsimp only [llbcShrLeaves] at hp'
                split at hp'
                · exact List.mem_cons_of_mem _ (ih v_in d hp')
                · cases hp'
              | _ => cases hp'
            | _ => intro v d hp'; cases v <;> simp [llbcShrLeaves] at hp'
          exact go τ_in v_in hv hp
        exact List.mem_cons_of_mem _ hmem
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
    | _ => simp [llbcShrLeavesNested] at hp
  | .bool, _, _, _, hp | .int, _, _, _, hp | .unit, _, _, _, hp | .rawPtr _, _, _, _, hp
  | .unsafeCell _, _, _, _, hp | .adt _, _, _, _, hp => by
    cases ‹LLBC.Val› <;> cases ‹DataVal› <;> simp [llbcShrLeavesNested] at hp

private theorem llbcShrLeaves_mem_allRegions_ext :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {p : RegionVar × LLBC.Loan × Ty × DataVal},
      p ∈ llbcShrLeaves τ v_llbc hv →
      p.1 ∈ τ.allRegions ∧ ∀ r', r' ∈ p.2.2.1.allRegions → r' ∈ τ.allRegions
  | .pair τ₀ τ₁, v_llbc, hv, p, hp => by
    cases v_llbc <;> cases hv <;> simp only [llbcShrLeaves, List.mem_append, List.not_mem_nil] at hp
    · exact hp.elim
        (fun h => let h0 := llbcShrLeaves_mem_allRegions_ext h
          ⟨List.mem_append_left _ h0.1, fun r' hr' => List.mem_append_left _ (h0.2 r' hr')⟩)
        (fun h => let h1 := llbcShrLeaves_mem_allRegions_ext h
          ⟨List.mem_append_right _ h1.1, fun r' hr' => List.mem_append_right _ (h1.2 r' hr')⟩)
  | .sum τ₀ τ₁, v_llbc, hv, p, hp => by
    cases v_llbc <;> cases hv <;> simp only [llbcShrLeaves, List.not_mem_nil] at hp
    · let h0 := llbcShrLeaves_mem_allRegions_ext hp
      exact ⟨List.mem_append_left _ h0.1, fun r' hr' => List.mem_append_left _ (h0.2 r' hr')⟩
    · let h1 := llbcShrLeaves_mem_allRegions_ext hp
      exact ⟨List.mem_append_right _ h1.1, fun r' hr' => List.mem_append_right _ (h1.2 r' hr')⟩
  | .ref ρ₀ τ₀, v_llbc, hv, p, hp => by
    cases v_llbc <;> simp only [llbcShrLeaves, List.mem_singleton, List.not_mem_nil] at hp
    subst hp; exact ⟨by simp [Ty.allRegions], fun r' hr' => by simp [Ty.allRegions, hr']⟩
  | .refMut ρ₀ τ₀, v_llbc, hv, p, hp => by
    cases v_llbc <;> simp only [llbcShrLeaves] at hp
    all_goals first
      | cases hp
      | (split at hp
         · let hi := llbcShrLeaves_mem_allRegions_ext hp
           exact ⟨List.mem_cons_of_mem _ hi.1, fun r' hr' => List.mem_cons_of_mem _ (hi.2 r' hr')⟩
         · cases hp)
  | .bool, v_llbc, hv, _, hp | .int, v_llbc, hv, _, hp | .unit, v_llbc, hv, _, hp
  | .rawPtr _, v_llbc, hv, _, hp | .unsafeCell _, v_llbc, hv, _, hp | .adt _, v_llbc, hv, _, hp => by
    cases v_llbc <;> cases hv <;> simp [llbcShrLeaves] at hp

private theorem llbcShrLeavesNested_mem_allRegions_ext :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {p : RegionVar × LLBC.Loan × Ty × DataVal},
      p ∈ llbcShrLeavesNested τ v_llbc hv →
      p.1 ∈ τ.allRegions ∧ ∀ r', r' ∈ p.2.2.1.allRegions → r' ∈ τ.allRegions
  | .pair τ₀ τ₁, v_llbc, hv, p, hp => by
    cases v_llbc <;> cases hv <;> simp only [llbcShrLeavesNested, List.mem_append, List.not_mem_nil] at hp
    · exact hp.elim
        (fun h => let h0 := llbcShrLeavesNested_mem_allRegions_ext h
          ⟨List.mem_append_left _ h0.1, fun r' hr' => List.mem_append_left _ (h0.2 r' hr')⟩)
        (fun h => let h1 := llbcShrLeavesNested_mem_allRegions_ext h
          ⟨List.mem_append_right _ h1.1, fun r' hr' => List.mem_append_right _ (h1.2 r' hr')⟩)
  | .sum τ₀ τ₁, v_llbc, hv, p, hp => by
    cases v_llbc <;> cases hv <;> simp only [llbcShrLeavesNested, List.not_mem_nil] at hp
    · let h0 := llbcShrLeavesNested_mem_allRegions_ext hp
      exact ⟨List.mem_append_left _ h0.1, fun r' hr' => List.mem_append_left _ (h0.2 r' hr')⟩
    · let h1 := llbcShrLeavesNested_mem_allRegions_ext hp
      exact ⟨List.mem_append_right _ h1.1, fun r' hr' => List.mem_append_right _ (h1.2 r' hr')⟩
  | .ref ρ₀ τ₀, v_llbc, hv, p, hp => by
    cases v_llbc <;> simp only [llbcShrLeavesNested, List.mem_singleton, List.not_mem_nil] at hp
    subst hp; exact ⟨by simp [Ty.allRegions], fun r' hr' => by simp [Ty.allRegions, hr']⟩
  | .refMut ρ₀ τ₀, v_llbc, hv, p, hp => by
    cases v_llbc <;> simp only [llbcShrLeavesNested] at hp
    all_goals first
      | cases hp
      | (split at hp
         · let hi := llbcShrLeaves_mem_allRegions_ext hp
           exact ⟨List.mem_cons_of_mem _ hi.1, fun r' hr' => List.mem_cons_of_mem _ (hi.2 r' hr')⟩
         · cases hp)
  | .bool, v_llbc, hv, _, hp | .int, v_llbc, hv, _, hp | .unit, v_llbc, hv, _, hp
  | .rawPtr _, v_llbc, hv, _, hp | .unsafeCell _, v_llbc, hv, _, hp | .adt _, v_llbc, hv, _, hp => by
    cases v_llbc <;> cases hv <;> simp [llbcShrLeavesNested] at hp

private theorem shrTokMatch_llbcShrLeavesNested_mem_allRegions {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hsm : ShrTokMatch shrArgs (llbcShrLeavesNested τ v_llbc hv)) :
    ∀ x ∈ shrArgs, x.1 ∈ τ.allRegions := by
  suffices hgen : ∀ (n : Nat) (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
      (leaves : List (RegionVar × LLBC.Loan × Ty × DataVal)),
      xs.length ≤ n →
      ShrTokMatch xs leaves →
      (∀ l ∈ leaves, l.1 ∈ τ.allRegions ∧ ∀ r', r' ∈ l.2.2.1.allRegions → r' ∈ τ.allRegions) →
      ∀ x ∈ xs, x.1 ∈ τ.allRegions from
    hgen shrArgs.length shrArgs (llbcShrLeavesNested τ v_llbc hv) (Nat.le_refl _) hsm
      (fun _ hl => llbcShrLeavesNested_mem_allRegions_ext hl)
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  intro xs leaves hlen hsm hys y hy
  cases leaves with
  | nil => rw [ShrTokMatch.nil_iff] at hsm; subst hsm; cases hy
  | cons l leaves' =>
    rcases l with ⟨r_l, ℓ_leaf, τ', hv'⟩
    cases xs with
    | nil => cases hy
    | cons x rest =>
      rcases x with ⟨r_x, ℓ_pl, q, u_pl⟩
      rw [ShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨rfl, _, _, _, htail⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hys _ (.head _)).1
      · have htl := fun l' hl' => hys l' (.tail _ hl')
        cases hhr : τ'.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte] at htail
          exact ih_n rest.length (by simp at hlen; omega) rest leaves' (Nat.le_refl _) htail htl y hy'
        · simp only [hhr, ↓reduceIte] at htail
          cases hsp : splitCallShrFor τ' u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨xs_sub, xs_after⟩
            rw [hsp] at htail; dsimp only at htail
            have happ := splitShrListFor_eq_some_append _ hsp
            have hmem : y ∈ xs_sub ∨ y ∈ xs_after := by
              rw [← List.mem_append, happ.1]; exact hy'
            rcases hmem with hy_sub | hy_after
            · have hsub_hys : ∀ l' ∈ llbcShrLeaves τ' u_pl hv',
                  l'.1 ∈ τ.allRegions ∧ ∀ r', r' ∈ l'.2.2.1.allRegions → r' ∈ τ.allRegions := by
                intro l' hl'
                have hsub' := llbcShrLeaves_mem_allRegions_ext hl'
                have hpar := (hys _ (.head _)).2
                exact ⟨hpar _ hsub'.1, fun r' hr' => hpar _ (hsub'.2 r' hr')⟩
              have hlt : xs_sub.length < n := by
                have hle : xs_sub.length ≤ rest.length := by rw [← happ.1]; simp
                simp at hlen; omega
              exact ih_n xs_sub.length hlt xs_sub (llbcShrLeaves τ' u_pl hv') (Nat.le_refl _)
                htail.1 hsub_hys y hy_sub
            · exact ih_n xs_after.length (by simp at hlen; have := happ.2; omega)
                xs_after leaves' (Nat.le_refl _) htail.2 htl y hy_after

private theorem llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_main (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.collectNestedOuterRegions r = [] → llbcNestedParamMutSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_main h)
      simp [llbcNestedParamMutSlotsAt,
        llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_main r happ.1,
        llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_main r happ.2]
    | _ => simp [llbcNestedParamMutSlotsAt]
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut _ v_in =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      dsimp only [llbcNestedParamMutSlotsAt]
      by_cases hcond : ((ρ' != r) && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · rw [hcond] at h; simp only [↓reduceIte] at h; cases eraseDups_eq_nil_main h
      · simp [Bool.eq_false_iff.mpr hcond]
    | _ => simp [llbcNestedParamMutSlotsAt]
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .unsafeCell _, v, _ | .adt _, v, _ | .ref _ _, v, _ | .sum _ _, v, _ => by
    cases v <;> simp [llbcNestedParamMutSlotsAt]

private theorem llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_main (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.collectNestedOuterRegions r = [] → llbcNestedAdtShrSlotsAt r τ v = []
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      have happ := List.append_eq_nil_iff.mp (eraseDups_eq_nil_main h)
      simp [llbcNestedAdtShrSlotsAt,
        llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_main r happ.1,
        llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_main r happ.2]
    | _ => simp [llbcNestedAdtShrSlotsAt]
  | .refMut ρ' τ_in, v, h => by
    cases v with
    | borrowMut _ v_in =>
      dsimp only [Ty.collectNestedOuterRegions] at h
      dsimp only [llbcNestedAdtShrSlotsAt]
      by_cases hcond : ((ρ' != r) && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
      · rw [hcond] at h; simp only [↓reduceIte] at h; cases eraseDups_eq_nil_main h
      · simp [Bool.eq_false_iff.mpr hcond]
    | _ => simp [llbcNestedAdtShrSlotsAt]
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .unsafeCell _, v, _ | .adt _, v, _ | .ref _ _, v, _ | .sum _ _, v, _ => by
    cases v <;> simp [llbcNestedAdtShrSlotsAt]

private theorem lookupRegionAbsId?_inj {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (hnd_ids : ids.Nodup) (hnd_rs : rs.Nodup)
    {r₁ r₂ : RegionVar} (hr₁ : r₁ ∈ rs) (hr₂ : r₂ ∈ rs)
    (heq : (lookupRegionAbsId? (ids.zip rs) r₁).getD 0 =
      (lookupRegionAbsId? (ids.zip rs) r₂).getD 0) : r₁ = r₂ := by
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hr₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hr₂
  have hk₁' : k₁ < ids.length := hlen.symm ▸ hk₁
  have hk₂' : k₂ < ids.length := hlen.symm ▸ hk₂
  rw [lookupRegionAbsId?_zip_getElem_main hlen hnd_rs k₁ hk₁' hk₁,
    lookupRegionAbsId?_zip_getElem_main hlen hnd_rs k₂ hk₂' hk₂] at heq
  dsimp only [Option.getD] at heq
  have hk_eq : k₁ = k₂ := hnd_ids.getElem_inj.mp heq
  subst hk_eq; rfl

private theorem lookupRegionAbsId?_mem {ids : List AbsId} {rs : List RegionVar}
    (hlen : ids.length = rs.length) (hnd_rs : rs.Nodup) {r : RegionVar} (hr : r ∈ rs) :
    ∃ id ∈ ids, lookupRegionAbsId? (ids.zip rs) r = some id := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hk' : k < ids.length := hlen.symm ▸ hk
  exact ⟨ids[k]'hk', List.getElem_mem hk', lookupRegionAbsId?_zip_getElem_main hlen hnd_rs k hk' hk⟩

private theorem buildNestedAbsList_nodup {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId} {outerOf : RegionVar → List RegionVar}
    {pv : RegionVar → List Val} {pp : RegionVar → List AbsProj}
    {mv : RegionVar → List Val} {mp : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlen_abs : absIds.length = regions.length) (hlen_pipe : pipeIds.length = nestedInner.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup) (hnd_reg : regions.Nodup)
    (hnd_nest : nestedInner.Nodup) (_hsub_nest : ∀ ρ ∈ nestedInner, ρ ∈ regions) :
    ((buildNestedAbsList regions nestedInner absIds pipeIds outerOf pv pp mv mp
        pipeChildTys outerEdgeTys noPureShr).map
      RegionAbs.absId).Nodup := by
  obtain ⟨hnd_abs, hnd_pipe, hdisj_ap⟩ := List.nodup_append.mp hnodupAll
  dsimp only [buildNestedAbsList]
  have go : ∀ rs : List RegionVar, rs.Nodup → (∀ r ∈ rs, r ∈ regions) →
      ((rs.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        if nestedInner.contains ρ = Bool.true then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          [{ absId := id_pipe,
             regions := [ρ], vals := pv ρ, projs := pp ρ,
             waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)),
             edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
           { absId := id_main,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr }]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
          [{ absId := id_main,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr }]).map RegionAbs.absId).Nodup ∧
      ∀ id ∈ (rs.flatMap fun ρ =>
        let id_main := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0
        if nestedInner.contains ρ = Bool.true then
          let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0
          [{ absId := id_pipe,
             regions := [ρ], vals := pv ρ, projs := pp ρ,
             waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)),
             edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
           { absId := id_main,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr }]
        else
          let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
          [{ absId := id_main,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr }]).map RegionAbs.absId,
        ∃ r ∈ rs, id = (lookupRegionAbsId? (absIds.zip regions) r).getD 0 ∨
          (r ∈ nestedInner ∧ id = (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0) := by
    intro rs hnd_rs hsub_rs
    induction rs with
    | nil => exact ⟨.nil, fun _ h => by cases h⟩
    | cons r rs ih =>
      obtain ⟨hr_not, hnd_rs'⟩ := List.nodup_cons.mp hnd_rs
      obtain ⟨ih_nd, ih_mem⟩ := ih hnd_rs' fun x hx => hsub_rs x (.tail _ hx)
      have hr_reg := hsub_rs r (.head _)
      by_cases hni : nestedInner.contains r = Bool.true
      · have hr_ni : r ∈ nestedInner := List.contains_iff_mem.mp hni
        simp only [List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons]
        obtain ⟨id_m, hid_m, hlm⟩ := lookupRegionAbsId?_mem hlen_abs hnd_reg hr_reg
        obtain ⟨id_p, hid_p, hlp⟩ := lookupRegionAbsId?_mem hlen_pipe hnd_nest hr_ni
        have hpm_ne : (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0 ≠
            (lookupRegionAbsId? (absIds.zip regions) r).getD 0 := by
          rw [hlp, hlm]; dsimp only [Option.getD]
          intro h; rw [h] at hid_p; exact hdisj_ap id_m hid_m id_m hid_p rfl
        refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, ih_nd⟩⟩, ?_⟩
        · rcases List.mem_cons.mp h with heq | hm
          · exact hpm_ne heq
          · obtain ⟨r', hr', hc⟩ := ih_mem _ hm
            rcases hc with heq | ⟨hr'_ni, heq⟩
            · obtain ⟨id_m', hid_m', hlm'⟩ := lookupRegionAbsId?_mem hlen_abs hnd_reg (hsub_rs r' (.tail _ hr'))
              rw [hlp, hlm'] at heq; dsimp only [Option.getD] at heq
              rw [heq] at hid_p; exact hdisj_ap id_m' hid_m' id_m' hid_p rfl
            · exact hr_not ((lookupRegionAbsId?_inj hlen_pipe hnd_pipe hnd_nest hr_ni hr'_ni heq) ▸ hr')
        · obtain ⟨r', hr', hc⟩ := ih_mem _ hm
          rcases hc with heq | ⟨hr'_ni, heq⟩
          · exact hr_not ((lookupRegionAbsId?_inj hlen_abs hnd_abs hnd_reg hr_reg (hsub_rs r' (.tail _ hr')) heq) ▸ hr')
          · obtain ⟨id_p', hid_p', hlp'⟩ := lookupRegionAbsId?_mem hlen_pipe hnd_nest hr'_ni
            rw [hlm, hlp'] at heq; dsimp only [Option.getD] at heq
            exact hdisj_ap id_m hid_m id_p' hid_p' heq
        · intro id hid
          rcases List.mem_cons.mp hid with rfl | hid'
          · exact ⟨r, .head _, .inr ⟨hr_ni, rfl⟩⟩
          · rcases List.mem_cons.mp hid' with rfl | hid''
            · exact ⟨r, .head _, .inl rfl⟩
            · obtain ⟨r', hr', hc⟩ := ih_mem id hid''
              exact ⟨r', .tail _ hr', hc⟩
      · simp only [List.flatMap_cons, hni, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.map_cons]
        obtain ⟨id_m, hid_m, hlm⟩ := lookupRegionAbsId?_mem hlen_abs hnd_reg hr_reg
        refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, ih_nd⟩, ?_⟩
        · obtain ⟨r', hr', hc⟩ := ih_mem _ hm
          rcases hc with heq | ⟨hr'_ni, heq⟩
          · exact hr_not ((lookupRegionAbsId?_inj hlen_abs hnd_abs hnd_reg hr_reg (hsub_rs r' (.tail _ hr')) heq) ▸ hr')
          · obtain ⟨id_p', hid_p', hlp'⟩ := lookupRegionAbsId?_mem hlen_pipe hnd_nest hr'_ni
            rw [hlm, hlp'] at heq; dsimp only [Option.getD] at heq
            exact hdisj_ap id_m hid_m id_p' hid_p' heq
        · intro id hid
          rcases List.mem_cons.mp hid with rfl | hid'
          · exact ⟨r, .head _, .inl rfl⟩
          · obtain ⟨r', hr', hc⟩ := ih_mem id hid'
            exact ⟨r', .tail _ hr', hc⟩
  exact (go regions hnd_reg fun _ h => h).1

private theorem remLinksRes_extract_dataValHasTy_main {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {links : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ links, (l.dataTy r).isSome = Bool.true) →
      remLinksRes (GF := GF) γt L S_sym r links hvs ⊢
        remLinksRes γt L S_sym r links hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (links.filterMap (InternalLink.dataTy r))⌝
  | [], [], _ => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], _ :: _, _ => by
    dsimp only [remLinksRes]; iintro H; iexfalso; iexact H
  | l :: ls, [], hvld => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvld l (.head _))
    dsimp only [remLinksRes]; rw [hdty]; iintro H; iexfalso; iexact H
  | l :: ls, hv :: hvs, hvld => by
    have hv0 := hvld l (.head _)
    have hv_tl : ∀ x ∈ ls, (x.dataTy r).isSome = Bool.true := fun x hx => hvld x (.tail _ hx)
    obtain ⟨dt, hdty⟩ := Option.isSome_iff_exists.mp hv0
    dsimp only [remLinksRes]; rw [hdty]; dsimp only
    simp only [List.filterMap_cons, hdty]
    cases l with
    | mutLoan ℓ τ =>
      dsimp only [InternalLink.dataTy] at hdty; cases hdty
      iintro ⟨Hh, Ht⟩
      irevert Hh; dsimp only [remLinkAtom]; iintro Hh
      icases Hh with ⟨%v_gb, Htok, %Hp⟩
      icases (remLinksRes_extract_dataValHasTy_main (links := ls) (hvs := hvs) hv_tl) $$ Ht with ⟨Ht', %hfa⟩
      isplitl [Htok Ht']
      · isplitl [Htok]
        · iexists v_gb; isplitl [Htok]; · iexact Htok
          ipureintro; exact Hp
        · iexact Ht'
      · ipureintro; exact .cons Hp.valHasType hfa
    | symProj σ τ =>
      have hg : giveBackDataTy? [r] τ = some dt := by
        simpa [InternalLink.dataTy] using hdty
      iintro ⟨Hh, Ht⟩
      irevert Hh; dsimp only [remLinkAtom]; iintro ⟨Hpm, Hps⟩
      irevert Hpm; dsimp only [projMutAtom]
      cases hS : S_sym σ with
      | none =>
        dsimp only; iintro Hpm; iexfalso; iexact Hpm
      | some r_s =>
        dsimp only; iintro Hpm
        have Hpm' : concreteProjMut (hlc := hlc) (GF := GF) γt r [(τ, r_s.lv)] [hv] ⊢
            concreteProjMut (hlc := hlc) (GF := GF) γt r [(τ, r_s.lv)] [hv] ∗
              ⌜List.Forall₂ DataValHasTy [hv] [dt]⌝ := by
          have h := concreteProjMut_extract_dataValHasTy (hlc := hlc) (GF := GF) γt r [(τ, r_s.lv)] [hv]
          simpa [giveBackDataTy, hg] using h
        have Hpm'' : ProjResMut (GF := GF) γt [r] τ r_s.lv hv ⊢
            ProjResMut (GF := GF) γt [r] τ r_s.lv hv ∗ ⌜List.Forall₂ DataValHasTy [hv] [dt]⌝ := by
          iintro H
          ihave H12 := Hpm' $$ [H]
          · dsimp only [concreteProjMut]
            isplitl [H]
            · iexact H
            · ipureintro; trivial
          · icases H12 with ⟨H1, %hfa1⟩
            irevert H1; dsimp only [concreteProjMut]; iintro ⟨H1', _⟩
            isplitl [H1']; · iexact H1'
            · ipureintro; exact hfa1
        icases Hpm'' $$ Hpm with ⟨Hpm'', %hfa1⟩
        have hdv : DataValHasTy hv dt := (List.forall₂_cons.mp hfa1).1
        icases (remLinksRes_extract_dataValHasTy_main (links := ls) (hvs := hvs) hv_tl) $$ Ht with ⟨Ht', %hfa⟩
        isplitl [Hpm'' Hps Ht']
        · isplitl [Hpm'' Hps]
          · isplitl [Hpm'']
            · iexact Hpm''
            · iexact Hps
          · iexact Ht'
        · ipureintro; exact .cons hdv hfa

private theorem lookupRegionAbsId?_eq_some_mem_zip :
    ∀ {xs : List (AbsId × RegionVar)} {r : RegionVar} {id : AbsId},
      lookupRegionAbsId? xs r = some id → (id, r) ∈ xs
  | [], _, _, h => by simp [lookupRegionAbsId?] at h
  | (id', r') :: xs, r, id, h => by
    dsimp only [lookupRegionAbsId?] at h
    by_cases heq : (r' == r) = Bool.true
    · simp only [List.findSome?, heq, ↓reduceIte] at h
      obtain rfl := Option.some.inj h
      obtain rfl := beq_iff_eq.mp heq
      exact .head _
    · have hne : (r' == r) = Bool.false := Bool.eq_false_iff.mpr heq
      simp only [List.findSome?, hne, Bool.false_eq_true, ↓reduceIte] at h
      exact .tail _ (lookupRegionAbsId?_eq_some_mem_zip h)

private theorem extraOutsEval_eq_bigSepL {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (ctx : NestedResCtx GF) (prodId : AbsId)
    (xs : List (AbsId × (List DataVal → IProp GF))) (vs : List DataVal) :
    extraOutsEval (GF := GF) ctx prodId xs vs ⊣⊢ [∗list] p ∈ xs, p.2 (edgeSliceOf ctx prodId p.1 vs) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    dsimp only [extraOutsEval, List.foldr_cons, BI.BigSepL.bigSepL_cons]
    exact BI.sep_congr .rfl ih

private theorem edges_flatMap_filter_perm {GF : BundledGFunctors}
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
    have ih := edges_flatMap_filter_perm id_p (es.filter fun e => !(e.prodId == id_o)) ids hnd' hcov'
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

private theorem projOutputNested_loanShr_mem_allRegions :
    ∀ {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj}
      {P : RegionVar → List AbsProj} {r : RegionVar} {ℓ : Loan} {w : Val},
      ProjOutputNested Ω τ v A P →
      .loanShr ℓ w ∈ (A r).1 → r ∈ τ.allRegions
  | _, _, _, _, _, r, _, _, .base h, hm => projOutput_mem_allRegions_ns h hm
  | _, _, _, _, _, r, _, _, .pair h₀ h₁ _, hm => by
    simp only [List.mem_append, Ty.allRegions] at hm ⊢
    exact hm.elim (fun h => .inl (projOutputNested_loanShr_mem_allRegions h₀ h))
      (fun h => .inr (projOutputNested_loanShr_mem_allRegions h₁ h))
  | _, _, _, _, _, r, _, _, .refMutNested _ _ _ _ _ _, hm => by
    dsimp only at hm
    split at hm <;> simp at hm

private theorem projOutputNested_val_mem_allRegions :
    ∀ {Ω : State} {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj}
      {P : RegionVar → List AbsProj} {r : RegionVar} {w : Val},
      ProjOutputNested Ω τ v A P →
      w ∈ (A r).1 → r ∈ τ.allRegions
  | _, _, _, _, _, r, _, .base h, hm => projOutput_mem_allRegions_ns h hm
  | _, _, _, _, _, r, _, .pair h₀ h₁ _, hm => by
    simp only [List.mem_append, Ty.allRegions] at hm ⊢
    exact hm.elim (fun h => .inl (projOutputNested_val_mem_allRegions h₀ h))
      (fun h => .inr (projOutputNested_val_mem_allRegions h₁ h))
  | _, _, _, _, _, r, _, .refMutNested _ _ _ _ _ _, hm => by
    dsimp only at hm
    split at hm
    · rename_i h; rw [beq_iff_eq.mp h]; exact .head _
    · cases hm

private theorem projOutput_mem_loanShr_noInner_ns {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A →
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ r ℓ w, .loanShr ℓ w ∈ (A r).1 → ∀ ℓ', w.containsLoanShr ℓ' = Bool.false)
  | _, _, _, .symbolic _ _ => ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩
  | _, _, _, .pair h₀ h₁ _ =>
    let ih₀ := projOutput_mem_loanShr_noInner_ns h₀
    let ih₁ := projOutput_mem_loanShr_noInner_ns h₁
    ⟨fun ℓ => by simp [Val.containsLoanShr, ih₀.1 ℓ, ih₁.1 ℓ],
     fun r ℓ w hw ℓ' => by
       rcases List.mem_append.mp hw with hw₀ | hw₁
       · exact ih₀.2 r ℓ w hw₀ ℓ'
       · exact ih₁.2 r ℓ w hw₁ ℓ'⟩
  | _, _, _, .shared _ _ _ _ _ => ⟨fun _ => rfl, fun r ℓ w hw ℓ' => by
      dsimp only at hw; simp only [List.mem_ite_nil_right] at hw
      rcases hw with ⟨_, hw⟩; rcases List.mem_cons.mp hw with h | h
      · cases h; exact Val.mkSym_containsLoanShr _ _ _
      · cases h⟩
  | _, _, _, .sharedUnfold _ _ _ hinner _ =>
    let ih := projOutput_mem_loanShr_noInner_ns hinner
    ⟨fun _ => rfl, fun r ℓ w hw ℓ' => by
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · split at hw₀
        · simp only [List.mem_singleton] at hw₀; cases hw₀; exact ih.1 ℓ'
        · cases hw₀
      · exact ih.2 r ℓ w hw₁ ℓ'⟩
  | _, _, _, .mut _ _ _ => ⟨fun _ => rfl, fun r ℓ w hw _ => by
      dsimp only at hw; simp only [List.mem_ite_nil_right] at hw
      rcases hw with ⟨_, hw⟩; rcases List.mem_cons.mp hw with h | h <;> cases h⟩
  | _, _, _, .symProj _ _ _ _ _ => ⟨fun _ => rfl, fun r ℓ w hw _ => by
      dsimp only at hw; split at hw <;> cases hw⟩

private theorem projOutputNested_mem_loanShr_noInner_ns {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputNested Ω τ v A P →
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ r ℓ w, .loanShr ℓ w ∈ (A r).1 → ∀ ℓ', w.containsLoanShr ℓ' = Bool.false)
  | _, _, _, _, .base h => projOutput_mem_loanShr_noInner_ns h
  | _, _, _, _, .pair h₀ h₁ _ =>
    let ih₀ := projOutputNested_mem_loanShr_noInner_ns h₀
    let ih₁ := projOutputNested_mem_loanShr_noInner_ns h₁
    ⟨fun ℓ => by simp [Val.containsLoanShr, ih₀.1 ℓ, ih₁.1 ℓ],
     fun r ℓ w hw ℓ' => by
       rcases List.mem_append.mp hw with hw₀ | hw₁
       · exact ih₀.2 r ℓ w hw₀ ℓ'
       · exact ih₁.2 r ℓ w hw₁ ℓ'⟩
  | _, _, _, _, .refMutNested _ _ _ _ _ _ => ⟨fun _ => rfl, fun r ℓ w hw _ => by
      dsimp only at hw; split at hw
      · simp only [List.mem_singleton] at hw; cases hw
      · cases hw⟩

private theorem projOutput_val_activeLoansMutData_nil {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A → v.activeLoansMutData = []
  | _, _, _, .symbolic _ _ | _, _, _, .shared _ _ _ _ _
  | _, _, _, .sharedUnfold _ _ _ _ _ | _, _, _, .mut _ _ _
  | _, _, _, .symProj _ _ _ _ _ => rfl
  | _, _, _, .pair h₀ h₁ _ => by
    simp [Val.activeLoansMutData, projOutput_val_activeLoansMutData_nil h₀,
      projOutput_val_activeLoansMutData_nil h₁]

private theorem llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.nestedMutInnerDataTysAt r = [] → llbcNestedParamMutSlotsAt r τ v = []
  | τ, v, ht => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Ty.nestedMutInnerDataTysAt, List.append_eq_nil_iff] at ht
      cases v with
      | pair v₀ v₁ =>
        simp [llbcNestedParamMutSlotsAt,
          llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil (r := r) (τ := τ₀) (v := v₀) ht.1,
          llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil (r := r) (τ := τ₁) (v := v₁) ht.2]
      | _ => rfl
    | refMut ρ' τ_in =>
      dsimp only [Ty.nestedMutInnerDataTysAt] at ht
      cases v with
      | borrowMut _ v_in =>
        dsimp only [llbcNestedParamMutSlotsAt]
        by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r) = Bool.true
        · simp only [hcond, ↓reduceIte] at ht ⊢
          cases hg : giveBackDataTy? [r] τ_in with
          | none => rfl
          | some dt => simp [hg] at ht
        · simp [Bool.eq_false_iff.mpr hcond]
      | _ => rfl
    | _ => cases v <;> rfl

private abbrev pipeRegAbsM (nestedInner : List RegionVar) (regions : List RegionVar)
    (absIds pipeIds : List AbsId) (outerOf : RegionVar → List RegionVar)
    (A_out_ret_pipe A_ext_pipe : RegionVar → List AbsProj)
    (links : RegionVar → List InternalLink) (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  { absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0,
    regions := [r],
    vals := (links r).flatMap InternalLink.pipeVals,
    projs := A_out_ret_pipe r ++ A_ext_pipe r ++ (links r).flatMap (InternalLink.pipeProjs r),
    waitsOn := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions)),
    edgeOutTys := [((lookupRegionAbsId? (absIds.zip regions) r).getD 0, [])],
    noPureShr := noPureShr }

private abbrev mainRegAbsM (nestedInner : List RegionVar) (regions : List RegionVar)
    (absIds pipeIds : List AbsId) (outerOf : RegionVar → List RegionVar)
    (A_out_ret_main A_ext : RegionVar → List Val × List AbsProj)
    (links : RegionVar → List InternalLink) (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  { absId := (lookupRegionAbsId? (absIds.zip regions) r).getD 0,
    regions := [r],
    vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals,
    projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++ (links r).flatMap (InternalLink.mainProjs r),
    waitsOn := if nestedInner.contains r then [(lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0] else [],
    edgeOutTys := if nestedInner.contains r then [] else
      (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
        (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, []),
    noPureShr := noPureShr }

private abbrev pipeInterpM {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val) (v_ret_llbc : LLBC.Val)
    (r : RegionVar) (b_pipe : BackClosure Eff) : IProp GF :=
  let outerParents := ((fd_sym.outerRegionsOfInner r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
    (fun ρ' => (ρ', (fd_sym.outerChildDataTysAt ρ').length))
  ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr r
    (llbcNestedPendingLoansListAt r fd_sym.params arg_llbcs)
    outerParents (llbcNestedPendingBorrowsAt r fd_sym.retTy v_ret_llbc)
    (fd_sym.remSlotTysFor r).length b_pipe (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)

private abbrev mainInterpM {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (v_ret_llbc : LLBC.Val) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r
    (llbcLoansAt r fd_sym.retTy v_ret_llbc)
    (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
    (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcNestedAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
    (fd_sym.remSlotTysFor r).length
    (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
    (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
      ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2))
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
      llbcNestedAdtShrSlotsAt r q.1.2 q.2)
    (shrTokAt r shrRets) (shrTokAt r shrArgs) b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)

private abbrev outerInterpM {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (v_ret_llbc : LLBC.Val) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  let waitingInners := fd_sym.nestedInnerRegions.filter fun ρ_in =>
    (fd_sym.outerRegionsOfInner ρ_in).contains r
  ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr r waitingInners
    (llbcLoansAt r fd_sym.retTy v_ret_llbc)
    (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
    (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
    (llbcBorrowsOutListAtNested r fd_sym.params arg_llbcs)
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
    (shrTokAt r shrRets) (shrTokAt r shrArgs)
    (fd_sym.outerChildDataTysAt r).length b_main (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature)

private def adaptWrapNested {E : LeanDev.ITree.Effect} (fd : FunDecl) (Ω₁ : State) :
    List (AbsId × RegionVar) → List (BackClosure E) → List (BackClosure E)
  | [], _ => []
  | (id_m, r) :: ps, bs =>
    if fd.nestedInnerRegions.contains r then
      match bs with
      | b_pipe :: b_main :: bs_tl =>
        let nRem := (fd.remSlotTysFor r).length
        let b_pipe' : BackClosure E := fun pipeIns =>
          LeanDev.ITree.ITree.bind (b_pipe (pipeIns.take (fd.pipeInPendLenAt r))) fun outs =>
            .ret (outs.drop nRem ++ outs.take nRem)
        let b_main' : BackClosure E := fun mainIns =>
          b_main (permMainNestedIn fd Ω₁ id_m r mainIns)
        b_pipe' :: b_main' :: adaptWrapNested fd Ω₁ ps bs_tl
      | _ => bs
    else
      match bs with
      | b_outer :: bs_tl =>
        let b_outer' : BackClosure E := fun inVals =>
          LeanDev.ITree.ITree.bind (b_outer inVals) fun outVals =>
            .ret (outVals ++ outerChildValsFor fd r inVals)
        b_outer' :: adaptWrapNested fd Ω₁ ps bs_tl
      | _ => bs

private theorem adaptWrapNested_length {E : LeanDev.ITree.Effect} (fd : FunDecl) (Ω₁ : State) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      bs.length = (ps.flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [0, 1] else [0]).length →
      (adaptWrapNested fd Ω₁ ps bs).length = bs.length
  | [], bs, h => by simp at h; subst h; rfl
  | (id_m, r) :: ps, bs, h => by
    dsimp only [adaptWrapNested]
    by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
    · have hni_m : r ∈ fd.nestedInnerRegions := List.contains_iff_mem.mp hni
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
      · simp only [List.length_nil] at h; omega
      · simp only [List.length_cons, List.length_nil] at h; omega
      · simp only [List.length_cons] at h ⊢
        rw [adaptWrapNested_length fd Ω₁ ps bs_tl (by omega)]
    · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      have hni_nm : r ∉ fd.nestedInnerRegions := fun hm => hni (List.contains_iff_mem.mpr hm)
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      cases bs with
      | nil => simp only [List.length_nil] at h; omega
      | cons b_o bs_tl =>
        simp only [List.length_cons] at h ⊢
        rw [adaptWrapNested_length fd Ω₁ ps bs_tl (by omega)]

private theorem adaptWrapNested_eq_adaptFinalBacksNestedAux {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (Ω₁ : State) (id_p : RegionVar → AbsId) :
    ∀ (ps : List (AbsId × RegionVar)) (bs : List (BackClosure E)),
      (∀ p ∈ ps, p.2 ∈ fd.regions) →
      bs.length = (ps.flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [0, 1] else [0]).length →
      adaptWrapNested fd Ω₁ ps bs =
        adaptFinalBacksNestedAux fd Ω₁ (ps.map Prod.snd)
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
    dsimp only [adaptWrapNested]
    by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
    · have hni_m : r ∈ fd.nestedInnerRegions := List.contains_iff_mem.mp hni
      have his_t : isNestedInnerRegion fd.params fd.retTy r = Bool.true := his.trans hni
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hni, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
      · simp only [List.length_nil] at h; omega
      · simp only [List.length_cons, List.length_nil] at h; omega
      · simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
          adaptFinalBacksNestedAux, his_t]
        congr 2
        exact adaptWrapNested_eq_adaptFinalBacksNestedAux fd Ω₁ id_p ps bs_tl
          (fun p hp => hsub p (.tail _ hp)) (by simp only [List.length_cons] at h; omega)
    · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
      have hni_nm : r ∉ fd.nestedInnerRegions := fun hm => hni (List.contains_iff_mem.mpr hm)
      have his_f : isNestedInnerRegion fd.params fd.retTy r = Bool.false := his.trans hnf
      rw [List.flatMap_cons, List.length_append] at h
      simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      cases bs with
      | nil => simp only [List.length_nil] at h; omega
      | cons b_o bs_tl =>
        cases ps with
        | nil =>
          simp only [List.flatMap_nil, List.length_nil, List.length_cons] at h
          have hbs_nil : bs_tl = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hbs_nil
          simp [adaptWrapNested, adaptFinalBacksNestedAux, his_f, hni_nm]
        | cons p₁ ps' =>
          have hids_tl : (if fd.nestedInnerRegions.contains p₁.2 then [id_p p₁.2, p₁.1] else [p₁.1]) ++
              (ps'.flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [id_p p.2, p.1] else [p.1]) =
              (if fd.nestedInnerRegions.contains p₁.2 then id_p p₁.2 else p₁.1) ::
              ((if fd.nestedInnerRegions.contains p₁.2 then [p₁.1] else []) ++
                (ps'.flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [id_p p.2, p.1] else [p.1])) := by
            cases hni₁ : fd.nestedInnerRegions.contains p₁.2 <;> simp
          cases bs_tl with
          | nil =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_nil] at h
            cases hni₁ : fd.nestedInnerRegions.contains p₁.2
            · simp only [hni₁, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h; omega
            · simp only [hni₁, ↓reduceIte, List.length_cons, List.length_nil] at h; omega
          | cons b₁ bs₁ =>
            simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append]
            rw [hids_tl]
            dsimp only [adaptFinalBacksNestedAux]
            rw [his_f]; simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1
            rw [← hids_tl]
            have hlen_sub : (b₁ :: bs₁).length =
                ((p₁ :: ps').flatMap fun p => if fd.nestedInnerRegions.contains p.2 then [0, 1] else [0]).length := by
              simp only [List.length_cons] at h ⊢; omega
            exact adaptWrapNested_eq_adaptFinalBacksNestedAux fd Ω₁ id_p (p₁ :: ps') (b₁ :: bs₁)
              (fun p hp => hsub p (.tail _ hp)) hlen_sub

theorem mkNested_regions_extract {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fd : SafeFunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hlen_llbcs : fd.toSymbolicFunDecl.params.length = i.arg_llbcs.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      fd.toSymbolicFunDecl.params (i.arg_llbcs.zip i.arg_hvs))
    {absIds pipeIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj}
    {P_ext : RegionVar → List AbsProj}
    {paramVals : List Val}
    {A_ext_pipe : RegionVar → List AbsProj}
    {v_out : Val} {Ω' : State} {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {links : RegionVar → List InternalLink} {A_sig : List RegionAbs}
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hlenAbs : absIds.length = fd.toSymbolicFunDecl.regions.length)
    (hlenPipe : pipeIds.length = fd.toSymbolicFunDecl.nestedInnerRegions.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hlinksValid : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions, ∀ l ∈ links ρ,
      (l.dataTy ρ).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      (links ρ).filterMap (InternalLink.dataTy ρ) = fd.toSymbolicFunDecl.remSlotTysFor ρ)
    (hA_sig_eq : A_sig = buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds
      fd.toSymbolicFunDecl.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      (fun _ => []) (fun _ _ => []) (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee))
    (hnodupReg : fd.toSymbolicFunDecl.regions.Nodup)
    (hwf_reg : fd.toSymbolicFunDecl.regionsStaticWF = Bool.true)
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
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    {edges : List (HandoffEdge GF)} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (hsym_ctx : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    (hret' : ProjOutputNested Ω' fd.toSymbolicFunDecl.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hret_b : RetProjBundleNested L S S_sym fd.toSymbolicFunDecl.retTy A_out_ret_main A_out_ret_pipe
      v_ret_llbc hv_ret (retShrEnvFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret)
    (hls_pool_nd : ls_pool.Nodup)
    (hls_pool_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hreq_le : ∀ ℓ A, A ∈ A_sig → A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))))
    (hshr_out_sum : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
        optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hL_agree : ∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl)
    (hS_agree : ∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us)
    (hedges_wf : HandoffEdgesWF (fd.toSymbolicFunDecl.finalSymState v_out A_sig) edges)
    (hfrac_out_cov : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsTopBorrowShrRes ℓ)
    (hret_pmut : ∀ r hvs,
      (llbcMutProjSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc = [] ∨
        llbcNestedRetMutProjSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc = []) →
      hvs.length = (llbcMutProjSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc ++
        llbcNestedRetMutProjSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc).length →
      concreteProjMut (GF := GF) γt r
        (llbcMutProjSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc ++
          llbcNestedRetMutProjSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc) hvs ⊢
        absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)
    (hret_pshr : ∀ r,
      rawShrTokBag (GF := GF) γt (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r (adtShrSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc ++
          llbcNestedAdtShrSlotsAt r fd.toSymbolicFunDecl.retTy v_ret_llbc) ⊢
        absProjShrInputs γt S_sym (A_out_ret_main r).2)
    (hdag : ∀ P ∈ A_sig,
      (ctx₁.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx₁.consumers P.absId ↔ ∃ C ∈ A_sig, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx₁.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx₁.consumers P.absId = P.consumers)
    (_hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hlinks_outer_nil : ∀ r, r ∉ fd.toSymbolicFunDecl.nestedInnerRegions → links r = [])
    (houter_subsingleton : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      (fd.toSymbolicFunDecl.outerRegionsOfInner r).length ≤ 1)
    (hlinks_clean : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ)
    (_hlinksOrder : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      InternalLink.mutBeforeSymProj (links ρ) = Bool.true)
    (_hprojs_shr : ∀ A ∈ A_sig, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hresLoan_indep₁ : ∀ ℓ v shr hv₁ hv₂, ctx₁.resLoan ℓ v shr hv₁ ⊢ ctx₁.resLoan ℓ v shr hv₂)
    (hnd_mut_ret : (muts_ret.map (fun m => L m.ℓ_ret)).Nodup) :
    let fd_sym := fd.toSymbolicFunDecl
    let nestedInner := fd_sym.nestedInnerRegions
    let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
      match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
      | some m => ctx₁.resBor m.ℓ_ext v shr
      | none => iprop(emp)
    let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
      match fd_sym.retTy.hasShrBorrows with
      | Bool.false => retResLoanPullbackSpine ctx₁ L muts_ret
      | Bool.true => retResLoanPullback ctx₁ L muts_ret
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
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ∃ (backs : List (BackClosure Eff)),
        ⌜backs.length = (if fd_sym.hasNonStaticMutSignature then fd_sym.regions.length + nestedInner.length else 0) ∧
          lookupBacksITree ρ₁ (A_sig.map RegionAbs.absId) = some backs ∧
          (adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig) (A_sig.map RegionAbs.absId) backs).length =
            backs.length⌝ ∗
        ([∗list] entry ∈ pairRegionsWithNestedBacks fd_sym.regions nestedInner
            (if fd_sym.hasNonStaticMutSignature then
              normalizeFinalBacksNested fd_sym
                (adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig) (A_sig.map RegionAbs.absId) backs)
             else
              fd_sym.regions.flatMap fun r =>
                if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge
                    remAbsShr outerChildEdgeShr fd_sym i.arg_llbcs v_ret_llbc r b_pipe ∗
                  mainInterpM γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main)
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                outerInterpM γt E resBor resLoan outerChildEdge outerChildEdgeShr
                  fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main
            | _ => iprop(False)) := by
    let absIds_i := absIds
    let hlenAbs_i := hlenAbs
    let hnodupAll_i := hnodupAll
    let fd_sym := fd.toSymbolicFunDecl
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
    have hregs_r_ns : ∀ ρ ∈ fd_sym.retTy.nonStaticRegions, ρ ∈ fd_sym.regions :=
      FunDecl.regionsStaticWF_ret_nonStaticRegions hwf_reg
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
    have hws' : ((nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy).isEmpty = Bool.false) :=
      List.isEmpty_eq_false_iff.mpr hne_of
    have hparam_noDual : ∀ r ∈ nestedInner,
        (fd_sym.params.map Prod.snd).all (Ty.nestedParamInnerClean r) = Bool.true := fun r hr =>
      List.all_eq_true.mpr (wellShapedNested2Sig_nestedParamInnerClean hne_of hws2 (hni_eq ▸ hr))
    have hsum_clean : (fd_sym.params.map Prod.snd).all Ty.noNestedMutInSum = Bool.true :=
      List.all_eq_true.mpr (wellShapedNested2Sig_params_noNestedMutInSum hne_of hws2)
    have hL_mut : ∀ m ∈ muts, m.ρ ≠ staticRegion → L m.ℓ_ext = m.ℓ_pl := fun m hm hne_m => by
      apply hL_agree m.ℓ_ext m.ℓ_pl
      dsimp only [initLoanExt]
      simp only [list_find?_filter_key_unique (fun x : InitMutLeaf => x.ρ != staticRegion) InitMutLeaf.ℓ_ext
        hb.muts_ext_nodup hm, bne_iff_ne.mpr hne_m, ↓reduceIte]
    have hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup := hret_b.shrs_nodup
    have hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv) := by
      intro e he; have hs := hret_b.shr_LS e he; exact ⟨hs.1, hs.2⟩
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
      exact buildNestedAbsList_nodup hlenAbs_i hlenPipe hnodupAll_i hnodupReg hnd_nest hsub_nest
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
        mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
          A_out_ret_main A_ext links Bool.true r ∈ A_sig ∧
        (nestedInner.contains r = Bool.true →
          pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_pipe A_ext_pipe links Bool.true r ∈ A_sig) := by
      intro r hr
      rw [hA_sig_eq]
      dsimp only [buildNestedAbsList, mainRegAbsM, pipeRegAbsM, absIds_i]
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
    have hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
        (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
        (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)) := fun r w hw =>
      (hb.ext_mem r w).mp hw |>.elim .inl fun ⟨m, _, _, h⟩ => .inr ⟨m.ℓ_ext, m.τ, h⟩
    have hB_shape : ∀ B ∈ A_sig,
        (∃ id_b r_b, (id_b, r_b) ∈ absIds_i.zip fd_sym.regions ∧ B.absId = id_b ∧
          ∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.true →
            ∃ w ∈ (A_out_ret_main r_b).1 ++ (A_ext r_b).1, w.containsTopBorrowShrRes ℓ = Bool.true) ∨
        (∀ ℓ, B.containsTopBorrowShrRes ℓ = Bool.false) := by
      intro B hB
      rw [hA_sig_eq] at hB
      dsimp only [buildNestedAbsList] at hB
      obtain ⟨r, hr, hBr⟩ := List.mem_flatMap.mp hB
      obtain ⟨k, hk, hr_k⟩ := List.getElem_of_mem hr
      have hk_a : k < absIds_i.length := by rw [hlenAbs_i]; exact hk
      have hz : (absIds_i[k]'hk_a, r) ∈ absIds_i.zip fd_sym.regions := by
        have hzm := List.getElem_mem (l := absIds_i.zip fd_sym.regions) (n := k)
          (by rw [List.length_zip, hlenAbs_i, Nat.min_self]; exact hk)
        rw [List.getElem_zip, hr_k] at hzm; exact hzm
      have hget_id : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0 = absIds_i[k]'hk_a := by
        rw [← hr_k, lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk]; rfl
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
        · refine .inl ⟨absIds_i[k]'hk_a, r, hz, hget_id, fun ℓ hc => ?_⟩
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
        refine .inl ⟨absIds_i[k]'hk_a, r, hz, hget_id, fun ℓ hc => ?_⟩
        dsimp only [RegionAbs.containsTopBorrowShrRes] at hc
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        have hlo : links r = [] := hlinks_outer_nil r hnm
        rw [hlo, List.flatMap_nil, List.append_nil] at hw
        exact ⟨w, hw, hcw⟩
    have hmain_mem : ∀ id_r r, (id_r, r) ∈ absIds_i.zip fd_sym.regions → ∃ A ∈ A_sig, A.absId = id_r := by
      intro id_r r hz
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
      have hk_a : k < absIds_i.length := by simp [List.length_zip] at hk; omega
      have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
      rw [List.getElem_zip] at hzk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
      have hget : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) (fd_sym.regions[k]'hk_r)).getD 0 =
          absIds_i[k]'hk_a := by
        rw [lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk_r]; rfl
      exact ⟨_, (hregion_mem_build (List.getElem_mem hk_r)).1, hget⟩
    obtain ⟨hnd_abs_i, hnd_pipe_i, hdisj_ap_i⟩ := List.nodup_append.mp hnodupAll_i
    obtain ⟨hfa_ret, hrf_in, hfa_in⟩ := finalSym_absFrac_values_gen hret_b hnd_ext
      hext_shr_mem hlenAbs_i hnd_abs_i hnodupReg hnoStaticReg hdisj_ri hA_nd hfrac_out_cov hB_shape hmain_mem
    have hnd_pairs_r : ((absIds_i.zip fd_sym.regions).map Prod.snd).Nodup := by
      rw [List.map_snd_zip (Nat.le_of_eq hlenAbs_i.symm)]; exact hnodupReg
    have hreq_le_main : ∀ id_r r, (id_r, r) ∈ absIds_i.zip fd_sym.regions →
        (∀ ℓ, (fracsAbsReq id_r ℓ).isSome = Bool.true →
          (mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_main A_ext links Bool.true r).containsLoanShr ℓ = Bool.true) →
        ∀ ℓ, optQpLe (fracsAbsReq id_r ℓ)
          ((regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool r id_r).add
            (retShrFold (shrs_ret.filter fun x => x.ρ == r)) ℓ) := by
      intro id_r r hz hdom ℓ
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
      have hk_a : k < absIds_i.length := by simp [List.length_zip] at hk; omega
      have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
      rw [List.getElem_zip] at hzk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
      have hr := List.getElem_mem hk_r
      have hget : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) (fd_sym.regions[k]'hk_r)).getD 0 =
          absIds_i[k]'hk_a := by
        rw [lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk_r]; rfl
      cases hq : fracsAbsReq (absIds_i[k]'hk_a) ℓ with
      | none => exact optQpLe_none _
      | some _ =>
        have hcon := hdom ℓ (by rw [hq]; rfl)
        dsimp only [RegionAbs.containsLoanShr] at hcon
        obtain ⟨w, hw_m, hw_c⟩ := List.any_eq_true.mp hcon
        have hℓ_ret : ℓ ∈ ((shrs_ret.filter fun x => x.ρ == fd_sym.regions[k]'hk_r).map RetShrLeaf.ℓ_ret) := by
          rcases List.mem_append.mp hw_m with hw_ae | hw_l
          · rcases List.mem_append.mp hw_ae with hw_o | hw_e
            · rcases (hret_b.out_mem (fd_sym.regions[k]'hk_r) w).mp hw_o with ⟨er, her, hr_er, rfl⟩ | ⟨_, _, _, rfl⟩
              · have hno := (projOutputNested_mem_loanShr_noInner_ns hret').2 (fd_sym.regions[k]'hk_r) er.ℓ_ret er.v_in hw_o ℓ
                have heq : ℓ = er.ℓ_ret := by
                  simpa [Val.containsLoanShr, hno] using hw_c
                subst heq
                exact List.mem_map.mpr ⟨er, List.mem_filter.mpr ⟨her, beq_iff_eq.mpr hr_er⟩, rfl⟩
              · cases hw_c
            · rcases (hb.ext_mem (fd_sym.regions[k]'hk_r) w).mp hw_e with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hw_c
          · exfalso
            obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw_l
            cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;> cases hw_c
        obtain ⟨er, her_f, her_eq⟩ := List.mem_map.mp hℓ_ret
        have her := (List.mem_filter.mp her_f).1
        subst her_eq
        have hle := hreq_le er.ℓ_ret _ (hregion_mem_build hr).1 hcon
        dsimp only [mainRegAbsM] at hle
        rw [hget] at hle
        have hnd_ret_r : ((shrs_ret.filter fun x => x.ρ == fd_sym.regions[k]'hk_r).map RetShrLeaf.ℓ_ret).Nodup :=
          (List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hnd_ret
        have hfold_eq : retShrFold (shrs_ret.filter fun x => x.ρ == fd_sym.regions[k]'hk_r) er.ℓ_ret =
            retShrFold shrs_ret er.ℓ_ret := by
          rw [retShrFold_apply hnd_ret_r, list_find?_unique_key RetShrLeaf.ℓ_ret hnd_ret_r her_f,
            retShrFold_apply hnd_ret, list_find?_unique_key RetShrLeaf.ℓ_ret hnd_ret her]
        rw [hfa_ret er her, optQpAdd_none_right] at hle
        dsimp only [FracMap.add, regionPoolInFrac]
        simp only [hℓ_ret, ↓reduceIte, ← hq, hfold_eq]
        change optQpLe (fracsAbsReq (absIds_i[k]'hk_a) er.ℓ_ret)
          (optQpAdd (optQpSub (fracsAbsReq (absIds_i[k]'hk_a) er.ℓ_ret) (retShrFold shrs_ret er.ℓ_ret))
            (retShrFold shrs_ret er.ℓ_ret))
        rw [optQpLe_iff_nfrac, optToNFrac_add, optToNFrac_sub]
        intro p
        change ((optToNFrac (fracsAbsReq (absIds_i[k]'hk_a) er.ℓ_ret)).fn p).val ≤
          (Qnn.sub ((optToNFrac (fracsAbsReq (absIds_i[k]'hk_a) er.ℓ_ret)).fn p)
              ((optToNFrac (retShrFold shrs_ret er.ℓ_ret)).fn p) +
            (optToNFrac (retShrFold shrs_ret er.ℓ_ret)).fn p).val
        by_cases hlt : ((optToNFrac (retShrFold shrs_ret er.ℓ_ret)).fn p).val <
            ((optToNFrac (fracsAbsReq (absIds_i[k]'hk_a) er.ℓ_ret)).fn p).val
        · simp [Qnn.sub, hlt]; grind
        · simp [Qnn.sub, hlt]; grind
    have hout_sum_main : ∀ id_r r, (id_r, r) ∈ absIds_i.zip fd_sym.regions →
        ∀ e ∈ paramShrs.flatten, e.ρ = r →
        optQpAdd (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool r id_r e.ℓ_ext)
          (fracsAbsOut id_r e.ℓ_ext) = some e.q.toShrFrac := by
      intro id_r r hz e hei hr_e
      have hne_e : e.ρ ≠ staticRegion :=
        hr_e.symm ▸ ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hz).2
      dsimp only [regionPoolInFrac]
      have hnot_ret : e.ℓ_ext ∉ ((shrs_ret.filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret) := by
        intro hm; rcases List.mem_map.mp hm with ⟨er, her_f, her_eq⟩
        exact hdisj_ri er (List.mem_filter.mp her_f).1 e hei hne_e her_eq
      have hmem_ext : e.ℓ_ext ∈ ((paramShrs.flatten.filter fun x => x.ρ == r).map InitShrLeaf.ℓ_ext) :=
        List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hei, beq_iff_eq.mpr hr_e⟩, rfl⟩
      simp only [hnot_ret, ↓reduceIte, hmem_ext]
      have hft := hshr_out_sum e.ℓ_ext e.q.toShrFrac (shrExtFullFold_apply_uniq_ns hnd_ext e hei hne_e)
      rw [hrf_in e hei hne_e, hfa_in id_r r hz e hei hr_e] at hft
      simpa [optQpAdd] using hft
    have hle_split : ∀ p ∈ absIds_i.zip fd_sym.regions, ∀ ℓ,
        optQpLe (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1 ℓ) (f_pool ℓ) := by
      intro ⟨id_r, r⟩ hz ℓ
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
      have hk_a : k < absIds_i.length := by simp [List.length_zip] at hk; omega
      have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
      rw [List.getElem_zip] at hzk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzk
      have hr := List.getElem_mem hk_r
      have hget : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) (fd_sym.regions[k]'hk_r)).getD 0 =
          absIds_i[k]'hk_a := by
        rw [lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk_r]; rfl
      dsimp only [regionPoolInFrac]
      by_cases hm_ret : ℓ ∈ ((shrs_ret.filter fun e => e.ρ == fd_sym.regions[k]'hk_r).map RetShrLeaf.ℓ_ret)
      · simp only [hm_ret, ↓reduceIte]
        rcases List.mem_map.mp hm_ret with ⟨e, he_f, he_ℓ⟩
        rcases List.mem_filter.mp he_f with ⟨he_ret, hr_e⟩
        subst he_ℓ
        have hcls : (mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_main A_ext links Bool.true (fd_sym.regions[k]'hk_r)).containsLoanShr e.ℓ_ret = Bool.true := by
          dsimp only [RegionAbs.containsLoanShr]
          exact List.any_eq_true.mpr
            ⟨.loanShr e.ℓ_ret e.v_in,
              List.mem_append_left _ (List.mem_append_left _
                ((hret_b.out_mem (fd_sym.regions[k]'hk_r) _).mpr (.inl ⟨e, he_ret, beq_iff_eq.mp hr_e, rfl⟩))),
              by simp [Val.containsLoanShr]⟩
        have hle := hreq_le e.ℓ_ret _ (hregion_mem_build hr).1 hcls
        dsimp only [mainRegAbsM] at hle; rw [hget] at hle
        have hnd_ret_r : ((shrs_ret.filter fun x => x.ρ == fd_sym.regions[k]'hk_r).map RetShrLeaf.ℓ_ret).Nodup :=
          (List.Sublist.map RetShrLeaf.ℓ_ret List.filter_sublist).nodup hnd_ret
        have hfold_eq : retShrFold (shrs_ret.filter fun x => x.ρ == fd_sym.regions[k]'hk_r) e.ℓ_ret =
            retShrFold shrs_ret e.ℓ_ret := by
          rw [retShrFold_apply hnd_ret_r, list_find?_unique_key RetShrLeaf.ℓ_ret hnd_ret_r he_f,
            retShrFold_apply hnd_ret, list_find?_unique_key RetShrLeaf.ℓ_ret hnd_ret he_ret]
        rw [hfa_ret e he_ret, optQpAdd_none_right] at hle
        rw [hfold_eq]; exact optQpLe_optQpSub hle
      · simp only [hm_ret, ↓reduceIte]
        by_cases hm_ext : ℓ ∈ ((paramShrs.flatten.filter fun e => e.ρ == fd_sym.regions[k]'hk_r).map InitShrLeaf.ℓ_ext)
        · simp only [hm_ext, ↓reduceIte]; exact optQpLe_refl _
        · simp only [hm_ext, ↓reduceIte]; exact optQpLe_none _
    iintro ⟨Habs, Hpool⟩
    ihave Hpools := shrTokBag_split_regions_ns hls_pool_nd hls_pool_cov hnd_ret hnd_ext
      hdisj_ri hnd_pairs_r (fun p hp => ne_staticRegion_of_mem_regions hnoStaticReg (List.of_mem_zip hp).2)
      hle_split $$ Hpool
    have hflat_eq : buildNestedAbsList fd.toSymbolicFunDecl.regions fd.toSymbolicFunDecl.nestedInnerRegions
        absIds pipeIds fd.toSymbolicFunDecl.outerRegionsOfInner (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) Bool.true =
        fd_sym.regions.flatMap (fun r => if nestedInner.contains r then
          [pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_pipe A_ext_pipe links Bool.true r,
           mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_main A_ext links Bool.true r]
        else [mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_main A_ext links Bool.true r]) := by
      dsimp only [buildNestedAbsList]
      change (List.map _ _).flatten = (List.map _ _).flatten
      congr 1; apply List.map_congr_left; intro r _
      by_cases h : nestedInner.contains r = Bool.true
      · have hm : r ∈ fd.toSymbolicFunDecl.nestedInnerRegions := List.contains_iff_mem.mp h
        simp [hm, mainRegAbsM, pipeRegAbsM, absIds_i, nestedInner, fd_sym]
      · have hnm : r ∉ fd.toSymbolicFunDecl.nestedInnerRegions := fun hm => h (List.contains_iff_mem.mpr hm)
        simp [hnm, mainRegAbsM, absIds_i, nestedInner, fd_sym]
    irevert Habs; rw [hA_sig_eq, hflat_eq]; unfold OwnAbsListNested
    rw [BI.BigSepL.bigSepL_flatMap]
    have hmap_snd : (absIds_i.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
      List.map_snd_zip (Nat.le_of_eq hlenAbs_i.symm)
    have hmap_abs := BI.BigSepL.bigSepL_map (PROP := IProp GF) (l := absIds_i.zip fd_sym.regions) (f := Prod.snd)
      (Φ := fun _ r => [∗list] A ∈ (if nestedInner.contains r then
        [pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
          A_out_ret_pipe A_ext_pipe links Bool.true r,
         mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
          A_out_ret_main A_ext links Bool.true r]
      else [mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
          A_out_ret_main A_ext links Bool.true r]),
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
    let resLoanBase : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
      retResLoanPullback ctx₁ L muts_ret
    let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
      match fd_sym.retTy.hasShrBorrows with
      | Bool.false => retResLoanPullbackSpine ctx₁ L muts_ret
      | Bool.true => retResLoanPullback ctx₁ L muts_ret
    let remAbs : RegionVar → List DataVal → IProp GF := fun r hvs =>
      let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
      let id_m := (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0
      iprop(remLinksRes (GF := GF) γt L S_sym r (links r) hvs ∗ ctx₁.remAbs id_p id_m [] ∗
        extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [])
    let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
      retOuterChildEdge ctx₁ edges fd_sym.regions nestedInner absIds_i pipeIds
    let remAbsShr : RegionVar → IProp GF := fun r =>
      let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
      let id_m := (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0
      iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p))
    let outerChildEdgeShr : RegionVar → RegionVar → IProp GF :=
      retOuterChildEdgeShr ctx₁ edges fd_sym.regions nestedInner absIds_i pipeIds
    have hresBor_out : ∀ r (m : InitMutLeaf), m ∈ muts → m.ρ = r →
        isNestedMutSlot m.τ = Bool.true →
        ∀ v shr, ctx₁.resBor m.ℓ_ext v shr ⊢ resBor m.ℓ_pl v shr := by
      intro r m hm _ hn v shr
      dsimp only [resBor]
      have hm_f : m ∈ muts.filter fun m => isNestedMutSlot m.τ := List.mem_filter.mpr ⟨hm, hn⟩
      have hnd_f : ((muts.filter fun m => isNestedMutSlot m.τ).map InitMutLeaf.ℓ_pl).Nodup :=
        (List.Sublist.map InitMutLeaf.ℓ_pl List.filter_sublist).nodup hmut_pl_nodup
      rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd_f hm_f]
    have hresBor_in : ∀ r (m : InitMutLeaf), m ∈ muts → isNestedMutSlot m.τ = Bool.true →
        m.τ.containsRegion r = Bool.true →
        ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr := by
      intro r m hm hn _ v shr
      dsimp only [resBor]
      have hm_f : m ∈ muts.filter fun m => isNestedMutSlot m.τ := List.mem_filter.mpr ⟨hm, hn⟩
      have hnd_f : ((muts.filter fun m => isNestedMutSlot m.τ).map InitMutLeaf.ℓ_pl).Nodup :=
        (List.Sublist.map InitMutLeaf.ℓ_pl List.filter_sublist).nodup hmut_pl_nodup
      rw [list_find?_unique_key InitMutLeaf.ℓ_pl hnd_f hm_f]
    have hresLoan_out : ∀ r (m : RetMutLeaf), m ∈ muts_ret → m.ρ = r →
        isNestedMutSlot m.τ = Bool.true →
        ∀ v shr hv, ctx₁.resLoan m.ℓ_ret v shr hv ⊢ resLoanBase (L m.ℓ_ret) v shr hv := by
      intro _ m hm _ _ v shr hv
      exact retResLoanPullback_out hm v shr hv
    have hA_out_noBor : ∀ r w, w ∈ (A_out_ret_main r).1 → activeBorrowMutTys w = [] := fun r w hw => by
      rcases (hret_b.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hbm_len : ∀ u : Val, (activeBorrowMutTys u).length = u.activeBorrowsMutData.length := fun u => by
          induction u <;> simp [activeBorrowMutTys, Val.activeBorrowsMutData, *]
        dsimp only [activeBorrowMutTys]
        exact List.eq_nil_of_length_eq_zero ((hbm_len e.v_in).trans (by rw [hret_b.v_in_noBorrowMut e he]; rfl))
      · simp [activeBorrowMutTys]
    have hA_ext_noLoan : ∀ r w, w ∈ (A_ext r).1 → activeLoanMutTys w = [] := fun r w hw => by
      rcases (hb.ext_mem r w).mp hw with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [activeLoanMutTys]
    have hprojs_ret_only : ∀ r p, p ∈ (A_out_ret_main r).2 → ∃ σ τ, p = .projLoans σ τ [r] := fun r p hp => by
      obtain ⟨b, _, _, _, rfl⟩ := (hret_b.out_projs_mem r p).mp hp; exact ⟨b.σ, b.τ, rfl⟩
    have hprojs_ext_only : ∀ r p, p ∈ (A_ext r).2 → ∃ σ τ, p = .projBorrows σ τ [r] := fun r p hp => by
      rw [hb.ext_projs_eq] at hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; exact ⟨b.σ_ext, b.τ, rfl⟩
    have hdisj_base_shr : ∀ r, r ≠ staticRegion → ∀ w, w ∈ (A_out_ret_main r).1 ++ (A_ext r).1 →
        ∀ e ∈ paramShrs.flatten, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false := fun r hne_r w hw e hei hr_e => by
      rcases List.mem_append.mp hw with hw_out | hw_ext
      · rcases (hret_b.out_mem r w).mp hw_out with ⟨er, her, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hno := (projOutputNested_mem_loanShr_noInner_ns hret').2 r er.ℓ_ret er.v_in hw_out e.ℓ_ext
          simp [Val.containsLoanShr, hno]
          exact fun heq => hdisj_ri er her e hei (hr_e.symm ▸ hne_r) heq.symm
        · simp [Val.containsLoanShr]
      · rcases (hb.ext_mem r w).mp hw_ext with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr]
    have hcls_base_cov : ∀ r w, w ∈ (A_out_ret_main r).1 ++ (A_ext r).1 →
        ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs.flatten r := by
      intro r w hw ℓ hc
      rcases List.mem_append.mp hw with hw_out | hw_ext
      · rcases (hret_b.out_mem r w).mp hw_out with ⟨er, her, hr_e, rfl⟩ | ⟨_, _, _, rfl⟩
        · have hno := (projOutputNested_mem_loanShr_noInner_ns hret').2 r er.ℓ_ret er.v_in hw_out ℓ
          have heq : ℓ = er.ℓ_ret := by simpa [Val.containsLoanShr, hno] using hc
          subst heq
          exact List.mem_append_left _ (List.mem_map.mpr ⟨er, List.mem_filter.mpr ⟨her, beq_iff_eq.mpr hr_e⟩, rfl⟩)
        · cases hc
      · rcases (hb.ext_mem r w).mp hw_ext with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hc
    have hshr_perm_in_fn : ∀ r, (shrTokAt r shrRets).Perm
        (((shrs_ret.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
          shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) := by
      intro r; have h1 := shrTokAt_perm r hret_b.shrRets_perm
      rw [shrTokAt_append_ns] at h1
      simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
    have hshr_perm_out_fn : ∀ r, (shrTokAt r i.shrArgs).Perm
        (((paramShrs.flatten.filter fun e => e.ρ == r).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++
          shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) := by
      intro r; have h1 := shrTokAt_perm r hb.shrArgs_perm
      rw [shrTokAt_append_ns] at h1
      simpa [shrTokAt, List.filter_map, List.map_map, Function.comp_def] using h1
    have hreq_dom_from_own : ∀ {q_req f_out : FracMap} {A : RegionAbs}
        {eo ei : List (AbsId × (List DataVal → IProp GF))} {eso esi : List (AbsId × IProp GF)},
        OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out A eo ei eso esi ⊢
          OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ q_req f_out A eo ei eso esi ∗
          ⌜∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ :=
      ownAbsEntryNested_extract_qreq_dom_static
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
        (∀ p ∈ ps, p ∈ absIds_i.zip fd_sym.regions) →
        ([∗list] p ∈ ps,
          ([∗list] A ∈ (if nestedInner.contains p.2 then
            [pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
              A_out_ret_pipe A_ext_pipe links Bool.true p.2,
             mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
              A_out_ret_main A_ext links Bool.true p.2]
          else
            [mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
              A_out_ret_main A_ext links Bool.true p.2]),
            OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁
              (fracsAbsReq A.absId) (fracsAbsOut A.absId) A (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
              (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId))) ∗
        ([∗list] p ∈ ps, shrTokBag (GF := GF) γt L S
          (regionPoolInFrac shrs_ret paramShrs.flatten fracsAbsReq f_pool p.2 p.1)
          (regionPoolInLs shrs_ret paramShrs.flatten p.2)) ⊢
        [∗list] p ∈ ps,
          let r := p.2
          if nestedInner.contains r then
            let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
            iprop(OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁
                (fracsAbsReq id_p) (fracsAbsOut id_p)
                (pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
                  A_out_ret_pipe A_ext_pipe links Bool.true r)
                (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
                (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ∗
              (∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
                mainInterpM γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                  (normalizeBackIn (fd_sym.mainInDataTysAt r)
                    (fun mainIns => b_m (permMainNestedIn fd_sym (fd_sym.finalSymState v_out A_sig) p.1 r mainIns)))))
          else
            iprop(∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
              outerInterpM γt E resBor resLoan outerChildEdge outerChildEdgeShr
                fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                (normalizeBackIn (fd_sym.retTy.mutBorrowDataTysAt r)
                  (fun inVals => LeanDev.ITree.ITree.bind (b_m inVals) fun outVals =>
                    .ret (outVals ++ outerChildValsFor fd_sym r inVals)))) := by
      intro ps hps
      induction ps with
      | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons hd tl ih =>
        rcases hd with ⟨id_m, r⟩
        have hmem_hd := hps (id_m, r) (.head _)
        obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hmem_hd
        have hk_a : k < absIds_i.length := by simp [List.length_zip] at hk; omega
        have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
        rw [List.getElem_zip] at hzk
        have hr_mem : r ∈ fd_sym.regions := (Prod.mk.inj hzk).2 ▸ List.getElem_mem hk_r
        have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr_mem
        have hid_eq : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0 = id_m := by
          rw [← (Prod.mk.inj hzk).2, lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk_r]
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
            irevert Hmain_abs; dsimp only [mainRegAbsM]; rw [hid_eq]; simp only [hni, ↓reduceIte]; iintro Hmain_abs
            icases hreq_dom_from_own $$ Hmain_abs with ⟨Hmain_abs, %hqreq_dom⟩
            have hcol_r_ret : ∀ ρ_in, fd_sym.retTy.collectNestedOuterRegions ρ_in ⊆
                outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in := fun ρ_in ρ_o h => by
              simp only [outerRegionsOfInner, List.mem_eraseDups, List.mem_append]; exact .inr h
            have hmut_ret_r : ∀ m ∈ muts_ret.filter (·.ρ == r), m.τ.hasBorrows = Bool.false := by
              intro m hm
              have hm' := List.mem_filter.mp hm
              have hm_in : (L m.ℓ_ret, m.τ) ∈ llbcLoansAt r fd_sym.retTy v_ret_llbc := by
                rw [hret_b.mut_llbc r]; exact List.mem_map.mpr ⟨m, hm, rfl⟩
              exact mut_noBor_of_nestedInner_ns hne hws2 hr_ni hretShape hregs_r_ns houter_sub hcol_r_ret hm_in
                ((beq_iff_eq.mp hm'.2) ▸ hret_b.mut_nested_props m hm'.1)
            have hcol_r_par : ∀ p ∈ fd_sym.params, ∀ ρ_in,
                p.2.collectNestedOuterRegions ρ_in ⊆
                  outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in := fun p hp ρ_in ρ_o h => by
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
              exact mut_noBor_of_nestedInner_ns hne hws2 hr_ni (hparamShape q.1 hq1) (hregs_p_ns q.1 hq1)
                houter_sub (hcol_r_par q.1 hq1) hq_ll ((beq_iff_eq.mp hm'.2) ▸ hb.mut_nested_props m hm'.1)
            have hret_mut_clean : llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] ∨
                llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] := by
              rcases wellShapedNested2Sig_ret_directMut hne_of hws2 (hni_eq ▸ hr_ni) with h1 | h2'
              · exact .inr (llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil (List.isEmpty_iff.mp h1))
              · exact .inl (llbcMutProjSlotsAt_eq_nil_of_mayEmitDirectMutProj_false h2')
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
                    exact llbcNestedParamMutSlotsAt_eq_nil_of_nestedMutInner_nil ht0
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
            have hpmut_in_r : ∀ hvs, hvs.length =
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
                concreteProjMut (GF := GF) γt r
                  (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                    llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
                  absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs :=
              fun hvs hlen => hret_pmut r hvs hret_mut_clean hlen
            have hpmut_out_r : ∀ hvs, hvs.length =
                (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2)).length →
                absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 hvs ⊢
                  concreteProjMut γt r
                    (((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2)) hvs := by
              intro hvs hlen; rw [← hparam_split_mut] at hlen ⊢; exact hpmut_ext r S_sym hsym_ctx hvs hlen
            have hreq_le_r := hreq_le_main id_m r hmem_hd (by simpa [mainRegAbsM, hid_eq, hni, hr_ni] using hqreq_dom)
            have hout_sum_r := hout_sum_main id_m r hmem_hd
            have hdisj_A_shr_r : ∀ w ∈ (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals,
                ∀ e ∈ paramShrs.flatten, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false := by
              intro w hw e hei hr_e
              rcases List.mem_append.mp hw with hw1 | hw2
              · exact hdisj_base_shr r hne_r w hw1 e hei hr_e
              · obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw2
                cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;> simp [Val.containsLoanShr]
            have hcls_cov_r : ∀ w ∈ (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals,
                ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs.flatten r := by
              intro w hw ℓ hc
              rcases List.mem_append.mp hw with hw1 | hw2
              · exact hcls_base_cov r w hw1 ℓ hc
              · exfalso; obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw2
                cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;> cases hc
            have hex_in_main : ∀ p ∈ edgesExtraIns edges id_m,
                p.1 = (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0 := by
              intro p hp
              obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hp
              have ⟨he_m, hcm⟩ := List.mem_filter.mp he_f
              obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he_m).2
              rw [FunDecl.finalSymState_abs] at hC_m
              have heq_C := hzip_A hC_m (hregion_mem_build hr_mem).1 (by
                dsimp only [mainRegAbsM]; rw [hC_id, beq_iff_eq.mp hcm, hid_eq])
              subst heq_C
              dsimp only [mainRegAbsM] at hC_w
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
                obtain ⟨id_p0, hid_p0_m, hid_p0_eq⟩ := lookupRegionAbsId?_mem hlenPipe hnd_nest hr_ni
                have hid_p_val : id_p = id_p0 := by dsimp only [id_p]; rw [hid_p0_eq]; rfl
                by_cases hni' : nestedInner.contains r' = Bool.true
                · have hni'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.true := hni'
                  have hr'_ni : r' ∈ fd.toSymbolicFunDecl.nestedInnerRegions := List.contains_iff_mem.mp hni'
                  simp only [hni'', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hC_r'
                  rcases hC_r' with rfl | rfl
                  · dsimp only at hC_w
                    obtain ⟨ρ', hρ', hρ'_eq⟩ := List.mem_filterMap.mp hC_w
                    obtain ⟨id_o, hid_o_m, hid_o_eq⟩ := lookupRegionAbsId?_mem hlenAbs_i hnodupReg
                      (houter_sub r' hr'_ni ρ' hρ').1
                    rw [hρ'_eq] at hid_o_eq
                    exact hdisj_ap_i id_o hid_o_m id_p0 hid_p0_m
                      (by rw [← Option.some.inj hid_o_eq, beq_iff_eq.mp hp_e, hid_p_val])
                  · dsimp only at hC_w
                    obtain h_w := List.mem_singleton.mp hC_w
                    have hprod : e.prodId = id_p := beq_iff_eq.mp hp_e
                    have heq_r' : r = r' := lookupRegionAbsId?_inj hlenPipe hnd_pipe_i hnd_nest hr_ni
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
              rw [extraOutsEval_eq_of_map_snd ctx₁ ctx₁ id_p id_m
                (ys := (edges.filter fun e => e.consId == id_m).map fun e => (e.prodId, e.pred))
                (by rw [hfilt_pipe_main]; simp [List.map_map])]
            have hex_shr_pipe_to_main :
                extraShrEval (edgesExtraShrOuts edges id_p) ⊢
                  extraShrEval (edgesExtraShrIns edges id_m) := by
              dsimp only [edgesExtraShrOuts, edgesExtraShrIns]
              rw [extraShrEval_eq_of_map_snd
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
                obtain ⟨id_m0, hid_m0_m, hid_m0_eq⟩ := lookupRegionAbsId?_mem hlenAbs_i hnodupReg hr_mem
                have hid_m0' : id_m = id_m0 := by rw [← hid_eq, hid_m0_eq]; rfl
                by_cases hni' : nestedInner.contains r' = Bool.true
                · have hni'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.true := hni'
                  have hr'_ni : r' ∈ fd.toSymbolicFunDecl.nestedInnerRegions := List.contains_iff_mem.mp hni'
                  simp only [hni'', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hC_r'
                  rcases hC_r' with rfl | rfl
                  · dsimp only at hC_w
                    obtain ⟨ρ', hρ', hρ'_eq⟩ := List.mem_filterMap.mp hC_w
                    have heq_ρ := lookupRegionAbsId?_inj hlenAbs_i hnd_abs_i hnodupReg
                      (houter_sub r' hr'_ni ρ' hρ').1 hr_mem (by
                        rw [hρ'_eq]; change e.prodId = (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0
                        rw [hid_eq, beq_iff_eq.mp hpm_e])
                    exact (houter_sub r' hr'_ni r (heq_ρ ▸ hρ')).2 hr_ni
                  · dsimp only at hC_w
                    obtain ⟨id_p0, hid_p0_m, hid_p0_eq⟩ :=
                      lookupRegionAbsId?_mem hlenPipe hnd_nest hr'_ni
                    have heq_ip : id_m = id_p0 := by
                      rw [← beq_iff_eq.mp hpm_e, List.mem_singleton.mp hC_w, hid_p0_eq]; rfl
                    exact hdisj_ap_i id_m0 hid_m0_m id_p0 hid_p0_m (hid_m0'.symm.trans heq_ip)
                · have hnf'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
                    Bool.eq_false_iff.mpr hni'
                  simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                  rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
            have hmut_ret_llbc_r : llbcLoansAt r fd_sym.retTy v_ret_llbc =
                ((muts_ret.filter (·.ρ == r)).filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ) := by
              rw [hret_b.mut_llbc r, List.filter_filter]; simp [Bool.and_self]
            have hmut_ret_out_r : (A_out_ret_main r).1.flatMap activeLoanMutTys =
                ((muts_ret.filter (·.ρ == r)).filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ) := by
              rw [hret_b.mut_out r, List.filter_filter]; simp [Bool.and_self]
            have hmut_ext_llbc_r : (fd_sym.params.zip i.arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
                ((muts.filter (·.ρ == r)).filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ) := by
              rw [hb.mut_llbc r, List.filter_filter]; simp [Bool.and_self]
            have hmut_ext_out_r : (A_ext r).1.flatMap activeBorrowMutTys =
                ((muts.filter (·.ρ == r)).filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ) := by
              rw [hb.mut_ext r, List.filter_filter]; simp [Bool.and_self]
            have hid_m_ct : ctx₁.childTys id_m = [] := by
              have hct := hctx_childTys _ (hregion_mem_build hr_mem).1
              dsimp only [mainRegAbsM] at hct
              rwa [hid_eq] at hct
            have hid_p_edge_nil : ctx₁.edgeChildTys id_p id_m = [] := by
              have hed := hctx_edge_nil _ ((hregion_mem_build hr_mem).2 hni) id_m
              dsimp only [pipeRegAbsM] at hed
              exact hed
            ihave Hmain_res := main_entry_to_ConcreteAbsInterpMainNestedG_ret
              (E := E) (ρ₁ := ρ₁) (remAbs := remAbs) (remAbsShr := remAbsShr)
              (mainEdgeOutTys := [])
              (muts_ret := muts_ret.filter (·.ρ == r)) (muts := muts.filter (·.ρ == r))
              hne_r hls_eq hmut_l hsym_l hlinksValid_r (by rw [hlinkTys_r])
              hid_m_ct hid_p_edge_nil (fun _ => by dsimp only [remAbs]; rw [hid_eq])
              (by dsimp only [remAbsShr]; rw [hid_eq])
              hex_in_main hex_out_pipe_to_main hex_shr_pipe_to_main hex_out_main
              (hA_out_noBor r) (hA_ext_noLoan r)
              hmut_ret_llbc_r hmut_ret_out_r (fun m hm _ => hmut_ret_r m hm)
              hmut_ext_llbc_r hmut_ext_out_r
              (fun m hm hne_m => hL_mut m (List.mem_filter.mp hm).1 hne_m)
              hmut_ext_r (hprojs_ret_only r) (hprojs_ext_only r)
              hpmut_in_r (hret_pshr r) hpmut_out_r (hpshr_ext r S_sym hsym_ctx)
              (hshr_perm_in_fn r) (hshr_perm_out_fn r)
              hreq_le_r hout_sum_r hLS_ret hnd_ret hLS_ext hnd_ext hdisj_ri
              (hret_b.projLoans_len r) (by rw [← hparam_split_mut]; exact hb.projBorrows_len r)
              hdisj_A_shr_r hcls_cov_r (noPureShr := Bool.true) (fun hnp _ => by cases hnp) $$ [Hmain_abs Hhd_pool]
            · isplitl [Hmain_abs]; · iexact Hmain_abs
              · iexact Hhd_pool
            icases Hmain_res with ⟨%b_m, %hb_m, Hmain_c⟩
            iexists b_m; isplitl []; · ipureintro; exact hb_m
            have hrem_dvs_r : ∀ hvs, remAbs r hvs ⊢
                remAbs r hvs ∗ ⌜List.Forall₂ DataValHasTy hvs (fd_sym.remSlotTysFor r)⌝ := by
              intro hvs
              dsimp only [remAbs]
              iintro ⟨Hrl, Hp, Hex⟩
              icases (remLinksRes_extract_dataValHasTy_main (r := r) (links := links r) (hvs := hvs)
                hlinksValid_r) $$ Hrl with ⟨Hrl', %hfa⟩
              rw [hlinkTys_r] at hfa
              isplitl [Hrl' Hp Hex]
              · isplitl [Hrl']; · iexact Hrl'
                isplitl [Hp]; · iexact Hp
                · iexact Hex
              · ipureintro; exact hfa
            have hfind_main : (fd_sym.finalSymState v_out A_sig).findAbs? id_m =
                some (mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
                  A_out_ret_main A_ext links Bool.true r) := by
              dsimp only [State.findAbs?]
              rw [FunDecl.finalSymState_abs, ← hid_eq]
              exact list_find?_unique_key RegionAbs.absId hA_nd (hregion_mem_build hr_mem).1
            have hperm_eq_r : permMainNestedIn fd_sym (fd_sym.finalSymState v_out A_sig) id_m r =
                permMainIns (llbcLoansAt r fd_sym.retTy v_ret_llbc).length
                  (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                    llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length
                  ls_mut.length :=
              permMainNestedIn_eq_permMainIns fd_sym (fd_sym.finalSymState v_out A_sig) id_m r
                hret_b.ty_match (by rw [hret_b.mut_llbc r]) (by rw [← hret_b.projLoans_len r])
                hfind_main rfl
                (by rw [hret_b.mut_out r, hret_b.mut_llbc r, List.length_map, List.length_map])
                (hA_ext_noLoan r) hls_eq hmut_l hsym_l
            have hkp_r : llbcBorrowsOutListAtNested r fd_sym.params i.arg_llbcs =
                (fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2 :=
              llbcBorrowsOutListAtNested_eq_flatMap r (by simpa [fd_sym] using hlen_llbcs)
            dsimp only [mainInterpM]
            rw [hkp_r, show (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.false by simp [hhasMut]]
            irevert Hmain_c
            rw [← hperm_eq_r]
            simp only [Bool.not_true, Bool.false_and]
            iintro Hmain_c
            iapply (concreteAbsInterpMainNestedG_normalizeBackIn_ret hret_b.ty_match rfl rfl hrem_dvs_r rfl)
            iexact Hmain_c
          · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]
            have hr_not_ni : r ∉ nestedInner := fun hm => hni (List.contains_iff_mem.mpr hm)
            have hcol_nil := collectNestedOuter_nil_of_not_inner hr_mem hr_not_ni
            have hret_nmp_r : llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] :=
              llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_main r hcol_nil.2
            have hret_nas_r : llbcNestedAdtShrSlotsAt r fd_sym.retTy v_ret_llbc = [] :=
              llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_main r hcol_nil.2
            have hpar_nmp_r : ∀ q ∈ fd_sym.params.zip i.arg_llbcs,
                llbcNestedParamMutSlotsAt r q.1.2 q.2 = [] := fun q hq =>
              llbcNestedParamMutSlotsAt_eq_nil_of_collectNestedOuter_nil_main r
                (hcol_nil.1 q.1 (List.of_mem_zip hq).1)
            have hpar_nas_r : ∀ q ∈ fd_sym.params.zip i.arg_llbcs,
                llbcNestedAdtShrSlotsAt r q.1.2 q.2 = [] := fun q hq =>
              llbcNestedAdtShrSlotsAt_eq_nil_of_collectNestedOuter_nil_main r
                (hcol_nil.1 q.1 (List.of_mem_zip hq).1)
            have hpmut_in_r : ∀ hvs, hvs.length = (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
                concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc) hvs ⊢
                  absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs := by
              intro hvs hlen
              have h1 := hret_pmut r hvs (.inr hret_nmp_r)
                (by dsimp only [fd_sym] at hlen ⊢; rw [hret_nmp_r, List.append_nil]; exact hlen)
              dsimp only [fd_sym] at h1 ⊢
              rwa [hret_nmp_r, List.append_nil] at h1
            have hpshr_in_r : rawShrTokBag (GF := GF) γt
                  (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
                concreteProjShr γt r (adtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
                absProjShrInputs γt S_sym (A_out_ret_main r).2 := by
              have h1 := hret_pshr r
              dsimp only [fd_sym] at h1 ⊢
              rwa [hret_nas_r, List.append_nil] at h1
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
            dsimp only [mainRegAbsM]
            rw [hlo_r, hid_eq, hnf]
            simp only [List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
            iintro Hhd_abs
            icases hreq_dom_from_own $$ Hhd_abs with ⟨Hhd_abs, %hqreq_dom⟩
            have hreq_le_r := hreq_le_main id_m r hmem_hd (by
              simpa [mainRegAbsM, hlo_r, hid_eq, hnf, hr_not_ni] using hqreq_dom)
            have hout_sum_r := hout_sum_main id_m r hmem_hd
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
                  dsimp only [mainRegAbsM]; rw [hC_id, beq_iff_eq.mp hcm, hid_eq])
                subst heq_C
                dsimp only [mainRegAbsM] at hC_w
                simp [hr_not_ni] at hC_w
            let waiting := nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)
            have hnd_w : (waiting.map fun ρ_in =>
                (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0).Nodup := by
              refine hnd_map (hnd_nest.sublist List.filter_sublist) fun a ha b hb heq => ?_
              exact lookupRegionAbsId?_inj hlenPipe hnd_pipe_i hnd_nest
                (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 heq
            have hcons_perm : (ctx₁.consumers id_m).Perm
                (waiting.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
              have hcm := hctx_cons _ (hregion_mem_build hr_mem).1
              dsimp only [mainRegAbsM, RegionAbs.consumers] at hcm
              rw [hid_eq, hnf] at hcm
              simp only [Bool.false_eq_true, ↓reduceIte] at hcm
              rw [hcm]
              have hgo : ∀ l : List RegionVar, (∀ ρ ∈ l, ρ ∈ nestedInner) →
                  ((l.filterMap fun r_in =>
                    (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe =>
                      (id_pipe, ([] : List DataTy))).map Prod.fst) =
                  l.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0 := by
                intro l hl
                induction l with
                | nil => rfl
                | cons ρ_in rest ih =>
                  obtain ⟨id_p, _, hlp⟩ := lookupRegionAbsId?_mem hlenPipe hnd_nest (hl ρ_in (.head _))
                  rw [List.filterMap_cons, List.map_cons, hlp]
                  simp only [Option.map_some, List.map_cons, Option.getD_some]
                  congr 1
                  exact ih fun ρ hρ => hl ρ (.tail _ hρ)
              have hf_eq : nestedInner.filter (fun r_in => (fd_sym.outerRegionsOfInner r_in).contains r) = waiting := by
                dsimp only [waiting]; rw [houter_of_eq]
              rw [hf_eq, hgo waiting fun ρ hρ => (List.mem_filter.mp hρ).1]
            have hchild_pack : ∀ cvs : List DataVal, cvs.length = (fd_sym.outerChildDataTysAt r).length →
                absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
                  extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
                  [∗list] ρ_in ∈ waiting, outerChildEdge r ρ_in cvs := by
              have hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [] := fun cid _ => by
                have hed := hctx_edge_nil _ (hregion_mem_build hr_mem).1 cid
                dsimp only [mainRegAbsM] at hed
                rwa [hid_eq] at hed
              have hsub_w : ∀ p ∈ edgesExtraOuts edges id_m,
                  p.1 ∈ waiting.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
                intro p hp
                obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hp
                have ⟨he_m, hpm_e⟩ := List.mem_filter.mp he_f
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
                    have hρ'_mem : ρ' ∈ fd_sym.regions := (houter_sub r' hr'_ni ρ' hρ').1
                    have hρ'_eq_r : ρ' = r := lookupRegionAbsId?_inj hlenAbs_i hnd_abs_i hnodupReg hρ'_mem hr_mem (by
                      rw [hρ'_eq]; change e.prodId = (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0
                      rw [hid_eq, beq_iff_eq.mp hpm_e])
                    subst hρ'_eq_r
                    refine List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hr'_ni, ?_⟩, ?_⟩
                    · exact List.contains_iff_mem.mpr (houter_of_eq ▸ hρ')
                    · dsimp only at hC_id; exact hC_id
                  · dsimp only at hC_w
                    obtain ⟨id_p0, hid_p0_m, hid_p0_eq⟩ := lookupRegionAbsId?_mem hlenPipe hnd_nest hr'_ni
                    obtain ⟨id_m0, hid_m0_m, hid_m0_eq⟩ := lookupRegionAbsId?_mem hlenAbs_i hnodupReg hr_mem
                    have hid_m0' : id_m = id_m0 := by rw [← hid_eq, hid_m0_eq]; rfl
                    have heq_ip : id_m = id_p0 := by
                      rw [← beq_iff_eq.mp hpm_e, List.mem_singleton.mp hC_w, hid_p0_eq]; rfl
                    exfalso; exact hdisj_ap_i id_m0 hid_m0_m id_p0 hid_p0_m (hid_m0'.symm.trans heq_ip)
                · have hnf'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
                    Bool.eq_false_iff.mpr hni'
                  simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                  rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
              exact retOuterChildEdge_pack hid_eq hcons_perm hcons_nil hnd_w hsub_w
            have hchild_shr_pack :
                absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
                  extraShrEval (edgesExtraShrOuts edges id_m) ⊢
                  [∗list] ρ_in ∈ waiting, outerChildEdgeShr r ρ_in := by
              have hsub_w_shr : ∀ p ∈ edgesExtraShrOuts edges id_m,
                  p.1 ∈ waiting.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
                intro p hp
                obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hp
                have ⟨he_m, hpm_e⟩ := List.mem_filter.mp he_f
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
                    have hρ'_mem : ρ' ∈ fd_sym.regions := (houter_sub r' hr'_ni ρ' hρ').1
                    have hρ'_eq_r : ρ' = r := lookupRegionAbsId?_inj hlenAbs_i hnd_abs_i hnodupReg hρ'_mem hr_mem (by
                      rw [hρ'_eq]; change e.prodId = (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0
                      rw [hid_eq, beq_iff_eq.mp hpm_e])
                    subst hρ'_eq_r
                    refine List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hr'_ni, ?_⟩, ?_⟩
                    · exact List.contains_iff_mem.mpr (houter_of_eq ▸ hρ')
                    · dsimp only at hC_id; exact hC_id
                  · dsimp only at hC_w
                    obtain ⟨id_p0, hid_p0_m, hid_p0_eq⟩ := lookupRegionAbsId?_mem hlenPipe hnd_nest hr'_ni
                    obtain ⟨id_m0, hid_m0_m, hid_m0_eq⟩ := lookupRegionAbsId?_mem hlenAbs_i hnodupReg hr_mem
                    have hid_m0' : id_m = id_m0 := by rw [← hid_eq, hid_m0_eq]; rfl
                    have heq_ip : id_m = id_p0 := by
                      rw [← beq_iff_eq.mp hpm_e, List.mem_singleton.mp hC_w, hid_p0_eq]; rfl
                    exfalso; exact hdisj_ap_i id_m0 hid_m0_m id_p0 hid_p0_m (hid_m0'.symm.trans heq_ip)
                · have hnf'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
                    Bool.eq_false_iff.mpr hni'
                  simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                  rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
              exact retOuterChildEdgeShr_pack hid_eq hcons_perm hnd_w hsub_w_shr
            have hret_pl_len : ((A_out_ret_main r).2.filterMap AbsProj.projLoansSlotData?).length =
                (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length := by
              have hpl := hret_b.projLoans_len r; rw [hret_nmp_r, List.append_nil] at hpl; exact hpl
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
              dsimp only [mainRegAbsM] at hct
              rwa [hid_eq] at hct
            have hchild_len_r : ∀ ins : List DataVal,
                ins.length = (llbcLoansAt r fd_sym.retTy v_ret_llbc).length +
                  (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc).length →
                (outerChildValsFor fd_sym r ins).length = (fd_sym.outerChildDataTysAt r).length :=
              fun ins hins => outerChildValsFor_length_of_ins fd_sym r hws2 hret_b.ty_match
                (by rw [hret_b.mut_llbc r]) hins
            ihave Houter_res := outer_entry_to_ConcreteAbsInterpOuterNestedG_ret
              (resLoan := resLoanBase) (outerChildEdge := outerChildEdge)
              (outerChildEdgeShr := outerChildEdgeShr)
              (outerEdgeOutTys := (nestedInner.filter (fun r_in =>
                (fd_sym.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
                  (lookupRegionAbsId? (pipeIds.zip nestedInner) r_in).map fun id_pipe => (id_pipe, []))
              (childTysLen := (fd_sym.outerChildDataTysAt r).length)
              (childOf := outerChildValsFor fd_sym r)
              hne_r hchild_len_r hid_m_ct hex_in_outer hchild_pack hchild_shr_pack
              (hresBor_out r) (hresLoan_out r) (hA_out_noBor r) (hA_ext_noLoan r)
              (hret_b.mut_llbc r) (hret_b.mut_out r) (hb.mut_llbc r) (hb.mut_ext r) hL_mut
              (hprojs_ret_only r) (hprojs_ext_only r)
              hpmut_in_r hpshr_in_r hpmut_out_r hpshr_out_r
              (hshr_perm_in_fn r) (hshr_perm_out_fn r)
              hreq_le_r hout_sum_r hLS_ret hnd_ret hLS_ext hnd_ext hdisj_ri
              hret_pl_len hext_pb_len (hdisj_base_shr r hne_r) (hcls_base_cov r) Bool.true $$ [Hhd_abs Hhd_pool]
            · isplitl [Hhd_abs]; · iexact Hhd_abs
              · iexact Hhd_pool
            icases Houter_res with ⟨%b_m, %hb_m, Houter_c⟩
            iexists b_m; isplitl []; · ipureintro; exact hb_m
            have hkp_r : llbcBorrowsOutListAtNested r fd_sym.params i.arg_llbcs =
                (fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2 :=
              llbcBorrowsOutListAtNested_eq_flatMap r (by simpa [fd_sym] using hlen_llbcs)
            cases hret_b_sh : fd_sym.retTy.hasShrBorrows with
            | false =>
              have hnoShr_r : ∀ p ∈ llbcLoansAt r fd_sym.retTy v_ret_llbc,
                  isNestedMutSlot p.2 = Bool.true → p.2.hasShrBorrows = Bool.false :=
                fun p hp _ => hasShrBorrows_false_llbcLoansAt hret_b_sh hp
              have hloans_mem_r : ∀ p ∈ llbcLoansAt r fd_sym.retTy v_ret_llbc,
                  ∃ m ∈ muts_ret, L m.ℓ_ret = p.1 ∧ m.τ = p.2 := by
                intro p hp
                rw [hret_b.mut_llbc r] at hp
                obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
                exact ⟨m, (List.mem_filter.mp hm).1, rfl, rfl⟩
              dsimp only [outerInterpM, resLoan]
              rw [hkp_r, houter_of_eq, hret_b_sh,
                show (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.false by simp [hhasMut]]
              irevert Houter_c
              simp only [Bool.not_true, Bool.false_and]
              iintro Houter_c
              iapply (concreteAbsInterpOuterNestedG_normalizeBackIn_ns hret_b.ty_match rfl rfl)
              iapply (concreteAbsInterpOuterNestedG_add_shrSpineOK hnd_mut_ret hnoShr_r hloans_mem_r)
              iexact Houter_c
            | true =>
              dsimp only [outerInterpM, resLoan]
              rw [hkp_r, houter_of_eq, hret_b_sh,
                show (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.false by simp [hhasMut]]
              irevert Houter_c
              simp only [Bool.not_true, Bool.false_and]
              iintro Houter_c
              iapply (concreteAbsInterpOuterNestedG_normalizeBackIn_ns hret_b.ty_match rfl rfl)
              iexact Houter_c
        · iexact Htl
    ihave Hpass1_res := hpass1 (absIds_i.zip fd_sym.regions) (fun _ h => h) $$ [Habs Hpools]
    · isplitl [Habs]; · iexact Habs
      · iexact Hpools
    have hpass2 : ∀ (ps : List (AbsId × RegionVar)),
        (∀ p ∈ ps, p ∈ absIds_i.zip fd_sym.regions) →
        iprop([∗list] p ∈ ps,
          let r := p.2
          if nestedInner.contains r then
            let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
            iprop(OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁
                (fracsAbsReq id_p) (fracsAbsOut id_p)
                (pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
                  A_out_ret_pipe A_ext_pipe links Bool.true r)
                (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
                (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ∗
              (∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
                mainInterpM γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                  (normalizeBackIn (fd_sym.mainInDataTysAt r)
                    (fun mainIns => b_m (permMainNestedIn fd_sym (fd_sym.finalSymState v_out A_sig) p.1 r mainIns)))))
          else
            iprop(∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
              outerInterpM γt E resBor resLoan outerChildEdge outerChildEdgeShr
                fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                (normalizeBackIn (fd_sym.retTy.mutBorrowDataTysAt r)
                  (fun inVals => LeanDev.ITree.ITree.bind (b_m inVals) fun outVals =>
                    .ret (outVals ++ outerChildValsFor fd_sym r inVals))))) ⊢
        ∃ (backs_ps : List (BackClosure Eff)),
          ⌜backs_ps.length = (ps.flatMap fun p => if nestedInner.contains p.2 then [0, 1] else [0]).length ∧
            lookupBacksITree ρ₁ (ps.flatMap fun p =>
              if nestedInner.contains p.2 then [(lookupRegionAbsId? (pipeIds.zip nestedInner) p.2).getD 0, p.1]
              else [p.1]) = some backs_ps⌝ ∗
          ([∗list] entry ∈ pairRegionsWithNestedBacks (ps.map Prod.snd) nestedInner
              (((ps.flatMap fun p =>
                if nestedInner.contains p.2 then [fd_sym.pipeInDataTysAt p.2, fd_sym.mainInDataTysAt p.2]
                else [fd_sym.retTy.mutBorrowDataTysAt p.2]).zip
                  (adaptWrapNested fd_sym (fd_sym.finalSymState v_out A_sig) ps backs_ps)).map
                fun (inTys, b) => normalizeBackIn inTys b),
            let r := entry.1
            if entry.2.1 then
              match entry.2.2 with
              | [b_pipe, b_main] =>
                  iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge
                      remAbsShr outerChildEdgeShr fd_sym i.arg_llbcs v_ret_llbc r b_pipe ∗
                    mainInterpM γt E remAbs remAbsShr fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main)
              | _ => iprop(False)
            else
              match entry.2.2 with
              | [b_main] =>
                  outerInterpM γt E resBor resLoan outerChildEdge outerChildEdgeShr
                    fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main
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
        have hk_a : k < absIds_i.length := by simp [List.length_zip] at hk; omega
        have hk_r : k < fd_sym.regions.length := by simp [List.length_zip] at hk; omega
        rw [List.getElem_zip] at hzk
        have hr_mem : r ∈ fd_sym.regions := (Prod.mk.inj hzk).2 ▸ List.getElem_mem hk_r
        have hne_r : r ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStaticReg hr_mem
        have hid_eq : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0 = id_m := by
          rw [← (Prod.mk.inj hzk).2, lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk_r]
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
            (fun ρ' => (ρ', (fd_sym.outerChildDataTysAt ρ').length))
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
              (by simpa [fd_sym] using hlen_llbcs) (hb.mut_llbc) (hb.mut_nested_props)
              hnot_in_r (houter_subsingleton r hr_ni)
          have hpending_tys : (llbcNestedPendingLoansListAt r fd_sym.params i.arg_llbcs).filterMap
              (fun p => giveBackDataTy? [r] p.2) =
              (fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r) :=
            llbcNestedPendingLoansListAt_tys_eq r htm_args (by simpa [fd_sym] using hlen_llbcs)
          have hpipe_mem := (hregion_mem_build hr_mem).2 hni
          have hpipe_out_empty : fracsAbsOut id_p = FracMap.empty := by
            funext ℓ
            have hco := hfrac_out_cov _ hpipe_mem ℓ
            have hf : (pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
                A_out_ret_pipe A_ext_pipe links Bool.true r).containsTopBorrowShrRes ℓ = Bool.false := by
              dsimp only [pipeRegAbsM, RegionAbs.containsTopBorrowShrRes]
              rw [List.any_eq_false]
              intro w hw
              obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw
              cases l <;> simp [InternalLink.pipeVals] at hlw; cases hlw; simp [Val.containsTopBorrowShrRes]
            rw [hf] at hco
            cases hq : fracsAbsOut id_p ℓ
            · rfl
            · exfalso; rw [hq] at hco; cases hco
          icases hreq_dom_from_own $$ Hpipe_abs with ⟨Hpipe_abs, %hqreq_pipe_dom⟩
          have hpipe_req_empty : fracsAbsReq id_p = FracMap.empty := by
            funext ℓ
            cases hq : fracsAbsReq id_p ℓ with
            | none => rfl
            | some _ =>
              exfalso
              have hco := hqreq_pipe_dom ℓ (by rw [hq]; rfl)
              dsimp only [pipeRegAbsM, RegionAbs.containsLoanShr] at hco
              obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hco
              obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw
              cases l <;> simp [InternalLink.pipeVals] at hlw; cases hlw; cases hcw
          have hnd_o : (outerOf r).Nodup := by
            dsimp only [outerOf, outerRegionsOfInnerTys, outerRegionsOfInner]; exact list_nodup_eraseDups_main _
          have hnd_op : (outerParents.map fun p =>
              (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0).Nodup := by
            dsimp only [outerParents]
            rw [List.map_map]
            refine hnd_map (hnd_o.sublist List.filter_sublist) fun a ha b hb heq => ?_
            exact lookupRegionAbsId?_inj hlenAbs_i hnd_abs_i hnodupReg
              (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)
              (List.contains_iff_mem.mp (List.mem_filter.mp hb).2) heq
          let outerWaits := (fd_sym.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds_i.zip fd_sym.regions))
          have hwaits_perm : outerWaits.Perm (outerParents.map fun p =>
              (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0) := by
            apply list_nodup_perm_iff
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
              have ha_mem := lookupRegionAbsId?_eq_some_mem_zip hfa
              have hb_mem := lookupRegionAbsId?_eq_some_mem_zip hfb
              obtain ⟨ka, hka, hzka⟩ := List.getElem_of_mem ha_mem
              obtain ⟨kb, hkb, hzkb⟩ := List.getElem_of_mem hb_mem
              have hka_a : ka < absIds_i.length := by simp [List.length_zip] at hka; omega
              have hkb_a : kb < absIds_i.length := by simp [List.length_zip] at hkb; omega
              have hka_r : ka < fd_sym.regions.length := by simp [List.length_zip] at hka; omega
              have hkb_r : kb < fd_sym.regions.length := by simp [List.length_zip] at hkb; omega
              rw [List.getElem_zip] at hzka hzkb
              have hk_eq : ka = kb := (hnd_abs_i.getElem_inj).mp ((Prod.mk.inj hzka).1.trans (Prod.mk.inj hzkb).1.symm)
              subst hk_eq
              exact (Prod.mk.inj hzka).2.symm.trans (Prod.mk.inj hzkb).2
            · exact hnd_op
            · intro cid
              dsimp only [outerWaits, outerParents]
              simp only [List.mem_filterMap, List.mem_map, List.mem_filter, Prod.exists]
              constructor
              · rintro ⟨ρ', hρ', hget⟩
                have hρ'_reg := (houter_sub r hr_ni ρ' hρ').1
                obtain ⟨id_o, _, hlo⟩ := lookupRegionAbsId?_mem hlenAbs_i hnodupReg hρ'_reg
                rw [hlo] at hget; obtain rfl := Option.some.inj hget
                exact ⟨ρ', (fd_sym.outerChildDataTysAt ρ').length,
                  ⟨ρ', ⟨houter_of_eq ▸ hρ', List.contains_iff_mem.mpr hρ'_reg⟩, rfl⟩, by rw [hlo]; rfl⟩
              · rintro ⟨ρ₁', _, ⟨ρ₂', ⟨hρ', hρ'_reg⟩, heq_p⟩, hget⟩
                obtain ⟨rfl, _⟩ := Prod.mk.inj heq_p
                have hρ'_m : ρ₂' ∈ fd_sym.outerRegionsOfInner r := houter_of_eq ▸ hρ'
                obtain ⟨id_o, _, hlo⟩ := lookupRegionAbsId?_mem hlenAbs_i hnodupReg (List.contains_iff_mem.mp hρ'_reg)
                rw [hlo] at hget; exact ⟨ρ₂', hρ'_m, by rw [hlo, ← hget]; rfl⟩
          have hcov_in : ∀ e ∈ edges, e.consId = id_p →
              e.prodId ∈ outerParents.map fun p => (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0 := by
            intro e he hce
            obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he).2
            rw [FunDecl.finalSymState_abs] at hC_m
            have heq_C := hzip_A hC_m hpipe_mem (by dsimp only [pipeRegAbsM]; rw [hC_id, hce])
            subst heq_C
            dsimp only [pipeRegAbsM] at hC_w
            exact hwaits_perm.subset hC_w
          have hchild_extract : ∀ cvs : List DataVal, cvs.length = (outerParents.map Prod.snd).sum →
              concreteChildEdgesIn outerChildEdge r outerParents cvs ⊢
                ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
                  extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] :=
            retOuterChildEdge_extract (ctx₁ := ctx₁) (edges := edges) (regions := fd_sym.regions)
              (nestedInner := nestedInner) (absIds := absIds_i) (pipeIds := pipeIds)
              rfl hnd_op hwaits_perm.symm hcov_in
          have hchild_shr_extract :
              ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ⊢
                ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗
                  extraShrEval (edgesExtraShrIns edges id_p) :=
            retOuterChildEdgeShr_extract (ctx₁ := ctx₁) (edges := edges) (regions := fd_sym.regions)
              (nestedInner := nestedInner) (absIds := absIds_i) (pipeIds := pipeIds)
              rfl hnd_op hwaits_perm.symm hcov_in
          have hnChild_eq : (outerParents.map Prod.snd).sum =
              ((llbcNestedPendingBorrowsAt r fd_sym.retTy v_ret_llbc).filterMap
                fun p => giveBackDataTy? [r] p.2).length := by
            have hsum_eq : (outerParents.map Prod.snd).sum =
                (((outerOf r).filter fun ρ' => fd_sym.regions.contains ρ').flatMap
                  fd_sym.outerChildDataTysAt).length := by
              dsimp only [outerParents]
              clear hpipe_mem hpipe_out_empty hchild_extract hchild_shr_extract hwaits_perm hcov_in
              induction ((outerOf r).filter fun ρ' => fd_sym.regions.contains ρ') with
              | nil => rfl
              | cons ρ' rs ih_o =>
                simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih_o]
            have hws_child : ((outerOf r).filter fun ρ' => fd_sym.regions.contains ρ').flatMap
                fd_sym.outerChildDataTysAt = fd_sym.retTy.nestedMutInnerDataTysAt r := by
              have hbeq := wellShapedNested2Sig_outerChildDataTys_eq hne_of hws2 (hni_eq ▸ hr_ni)
              dsimp only [FunDecl.outerChildDataTysAt, outerOf, fd_sym]
              exact hbeq
            have hret_tys : (llbcNestedPendingBorrowsAt r fd_sym.retTy v_ret_llbc).filterMap
                (fun p => giveBackDataTy? [r] p.2) = fd_sym.retTy.nestedMutInnerDataTysAt r :=
              llbcNestedPendingLoansAt_tys_eq r hret_b.ty_match
            rw [hsum_eq, hws_child, hret_tys]
          irevert Hpipe_abs; dsimp only [pipeRegAbsM]
          rw [hpipe_req_empty, hpipe_out_empty]
          iintro Hpipe_abs
          have hpipe_ct_nil : ctx₁.childTys id_p = [] := by
            have hct := hctx_childTys _ hpipe_mem
            dsimp only [pipeRegAbsM] at hct
            exact hct
          ihave Hpipe_res := pipe_entry_to_ConcreteAbsInterpPipeG_ret
            (resBor := resBor) (resLoan := resLoanBase)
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
            (pipeEdgeOutTys := [((lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0, [])])
            (nPendIn := fd_sym.pipeInPendLenAt r) (nRem := (fd_sym.remSlotTysFor r).length)
            hne_r hls_eq hmut_l hsym_l (hlinksValid r hr_ni) (congrArg List.length (hlinkTys r hr_ni))
            (hret_b.pipe_projs_eq r) (hret_b.pipe_llbc_eq r) hpipe_ext_eq
            hpending_eq hpending_tys (by rw [hpending_tys]) rfl hnChild_eq
            (hresBor_in r)
            (fun m hm_ret _ _ v shr hv => retResLoanPullback_in hm_ret hnd_mut_ret v shr hv)
            hresLoan_indep₁ (fun _ => rfl) rfl
            (fun cid hcid => by
              obtain ⟨ρ', hρ', hget⟩ := List.mem_filterMap.mp hcid
              have hρ'_reg := (houter_sub r hr_ni ρ' (houter_of_eq ▸ hρ')).1
              have hid_eq' : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) ρ').getD 0 = cid := by
                rw [hget]; rfl
              have hed := hctx_edge_nil _ (hregion_mem_build hρ'_reg).1 id_p
              dsimp only [mainRegAbsM] at hed
              rwa [hid_eq'] at hed)
            hpipe_ct_nil hchild_extract hchild_shr_extract Bool.true $$ Hpipe_abs
          icases Hpipe_res with ⟨%b_p, %hb_p, Hpipe_c⟩
          have hpipe_cons_eq : ctx₁.consumers id_p = [id_m] := by
            have hcm := hctx_cons _ hpipe_mem
            dsimp only [pipeRegAbsM, RegionAbs.consumers] at hcm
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
              dsimp only [pipeRegAbsM] at hed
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
          irevert Hpipe_c
          rw [show fd_sym.pipeInPendLenAt r =
            ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r)).length from rfl]
          have hpipe_wrap_eq :
              normalizeBackIn ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r))
                (fun ins =>
                  LeanDev.ITree.ITree.bind
                    (b_p (ins.take ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r)).length))
                    fun outs =>
                      .ret (outs.drop (fd_sym.remSlotTysFor r).length ++
                        outs.take (fd_sym.remSlotTysFor r).length)) =
              normalizeBackIn
                ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r) ++
                  fd_sym.retTy.nestedMutInnerDataTysAt r)
                (fun ins =>
                  LeanDev.ITree.ITree.bind
                    (b_p (ins.take ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r)).length))
                    fun outs =>
                      .ret (outs.drop (fd_sym.remSlotTysFor r).length ++
                        outs.take (fd_sym.remSlotTysFor r).length)) :=
            (normalizeBackIn_append_take
              ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r))
              (fd_sym.retTy.nestedMutInnerDataTysAt r)
              (fun pendIns =>
                LeanDev.ITree.ITree.bind (b_p pendIns) fun outs =>
                  .ret (outs.drop (fd_sym.remSlotTysFor r).length ++
                    outs.take (fd_sym.remSlotTysFor r).length))).symm
          rw [hpipe_wrap_eq]
          iintro Hpipe_c
          ihave Hpipe_c0 := (concreteAbsInterpPipeG_congr_remAbs hpipe_rem_eqv hpipe_remShr_eqv) $$ Hpipe_c
          irevert Hpipe_c0
          simp only [Bool.not_true, Bool.false_and]
          iintro Hpipe_c0
          ihave Hpipe_c' := (concreteAbsInterpPipeG_false_congr_resLoan_ns (resLoan' := resLoan)
            (fun ℓ v shr hv => by
              cases hret_b_sh : fd_sym.retTy.hasShrBorrows
              · dsimp only [resLoan]; rw [hret_b_sh]
                exact retResLoanPullbackSpine_to_pullback ℓ v shr hv
              · dsimp only [resLoan]; rw [hret_b_sh])) $$ Hpipe_c0
          iexists (b_p :: b_m :: bs_tl)
          isplitl []
          · ipureintro
            refine ⟨?_, ?_⟩
            · simp only [List.length_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append]
              rw [hbs_len]
            · rw [List.flatMap_cons, hni]
              simp only [↓reduceIte, List.cons_append, List.nil_append]
              rw [lookupBacksITree_eq_some_iff] at hlook_tl ⊢
              exact .cons hb_p (.cons hb_m hlook_tl)
          · dsimp only [adaptWrapNested]
            rw [show fd_sym.nestedInnerRegions.contains r = Bool.true from hni]
            simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append,
              List.nil_append, List.zip_cons_cons, pairRegionsWithNestedBacks]
            iapply BI.BigSepL.bigSepL_cons.mpr
            dsimp only
            simp only [↓reduceIte]
            isplitl [Hpipe_c' Hmain_c]
            · isplitl [Hpipe_c']
              · dsimp only [pipeInterpM]
                rw [houter_of_eq, show (!fd_sym.emitBack && !fd_sym.hasNonStaticMutSignature) = Bool.false by simp [hhasMut]]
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
              rw [lookupBacksITree_eq_some_iff] at hlook_tl ⊢
              exact .cons hb_m hlook_tl
          · dsimp only [adaptWrapNested]
            rw [show fd_sym.nestedInnerRegions.contains r = Bool.false from hnf]
            simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.zip_cons_cons, pairRegionsWithNestedBacks]
            iapply BI.BigSepL.bigSepL_cons.mpr
            dsimp only
            simp only [Bool.false_eq_true, ↓reduceIte]
            isplitl [Houter_c]; · iexact Houter_c
            · iexact Htl_res
    ihave Hpass2_res := hpass2 (absIds_i.zip fd_sym.regions) (fun _ h => h) $$ Hpass1_res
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
    have hids_eq : (A_sig.map RegionAbs.absId) = (absIds_i.zip fd_sym.regions).flatMap fun p =>
        if nestedInner.contains p.2 then [(lookupRegionAbsId? (pipeIds.zip nestedInner) p.2).getD 0, p.1]
        else [p.1] := by
      rw [hA_sig_eq]; dsimp only [buildNestedAbsList]
      rw [List.map_flatMap]
      rw [hzip_fm absIds_i fd.toSymbolicFunDecl.regions hlenAbs_i]
      change (List.map _ _).flatten = (List.map _ _).flatten
      congr 1; apply List.map_congr_left
      intro ⟨id_m, r⟩ hz
      obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hz
      have hk_r : k < fd_sym.regions.length := by
        simp only [List.length_zip, absIds_i, hlenAbs, Nat.min_self] at hk; exact hk
      have hk_a : k < absIds_i.length := by rw [hlenAbs_i]; exact hk_r
      rw [List.getElem_zip] at hzk
      have hid_eq : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0 = id_m := by
        rw [← (Prod.mk.inj hzk).2, lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk_r]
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
    have hfa_backs := (lookupBacksITree_eq_some_iff).mp hlook'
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
        apply list_nodup_perm_iff (hnodupReg.sublist List.filter_sublist) hnd_nest
        intro ρ
        simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]
        exact hsub_nest ρ
      exact hf_perm.length_eq
    have hbacks_len : backs.length = fd_sym.regions.length + nestedInner.length :=
      hfa_backs.length_eq.symm.trans hlen_ids
    have hinTys_eq : fd_sym.nestedBackInDataTysList = ((absIds_i.zip fd_sym.regions).flatMap fun p =>
        if nestedInner.contains p.2 then [fd_sym.pipeInDataTysAt p.2, fd_sym.mainInDataTysAt p.2]
        else [fd_sym.retTy.mutBorrowDataTysAt p.2]) := by
      dsimp only [FunDecl.nestedBackInDataTysList]
      rw [hzip_fm absIds_i fd_sym.regions hlenAbs_i]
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
    have hwrap_eq : adaptWrapNested fd_sym (fd_sym.finalSymState v_out A_sig)
        (absIds_i.zip fd_sym.regions) backs =
        adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig)
          (A_sig.map RegionAbs.absId) backs := by
      have hne_f : fd_sym.nestedInnerRegions.isEmpty = Bool.false :=
        List.isEmpty_eq_false_iff.mpr hne
      dsimp only [adaptFinalBacksNested]
      rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hid_map := adaptWrapNested_eq_adaptFinalBacksNestedAux fd_sym
        (fd_sym.finalSymState v_out A_sig)
        (fun r => (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0)
        (absIds_i.zip fd_sym.regions) backs (fun p hp => (List.of_mem_zip hp).2) hbacks_wrap_len
      rwa [hmap_snd, ← hids_eq] at hid_map
    have hadapt_len : (adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig)
        (A_sig.map RegionAbs.absId) backs).length = backs.length := by
      rw [← hwrap_eq]
      exact adaptWrapNested_length fd_sym (fd_sym.finalSymState v_out A_sig)
        (absIds_i.zip fd_sym.regions) backs hbacks_wrap_len
    have hnorm_eq : normalizeFinalBacksNested fd_sym
          (adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig)
            (A_sig.map RegionAbs.absId) backs) =
        (((absIds_i.zip fd_sym.regions).flatMap fun p =>
          if nestedInner.contains p.2 then [fd_sym.pipeInDataTysAt p.2, fd_sym.mainInDataTysAt p.2]
          else [fd_sym.retTy.mutBorrowDataTysAt p.2]).zip
            (adaptWrapNested fd_sym (fd_sym.finalSymState v_out A_sig)
              (absIds_i.zip fd_sym.regions) backs)).map
          fun (inTys, b) => normalizeBackIn inTys b := by
      dsimp only [normalizeFinalBacksNested]
      have hlen_in : fd_sym.nestedBackInDataTysList.length = fd_sym.regions.length + nestedInner.length := by
        rw [hinTys_eq]
        have go : ∀ ps : List (AbsId × RegionVar), (ps.flatMap fun p =>
            if nestedInner.contains p.2 then [fd_sym.pipeInDataTysAt p.2, fd_sym.mainInDataTysAt p.2]
            else [fd_sym.retTy.mutBorrowDataTysAt p.2]).length =
            ps.length + (ps.filter fun p => nestedInner.contains p.2).length := by
          intro ps; induction ps with
          | nil => rfl
          | cons p ps ih =>
            rw [List.flatMap_cons, List.length_append, ih, List.filter_cons, List.length_cons]
            by_cases hni : nestedInner.contains p.2 = Bool.true
            · rw [hni]; simp only [↓reduceIte, List.length_cons, List.length_nil]; omega
            · have hnf : nestedInner.contains p.2 = Bool.false := Bool.eq_false_iff.mpr hni
              rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; omega
        rw [go, List.length_zip, hlenAbs_i, Nat.min_self]
        have hfl_len : ((absIds_i.zip fd_sym.regions).filter fun p => nestedInner.contains p.2).length =
            (fd_sym.regions.filter fun r => nestedInner.contains r).length := by
          conv => rhs; rw [← hmap_snd, List.filter_map, List.length_map]
          rfl
        rw [hfl_len]
        have hf_perm : (fd_sym.regions.filter fun ρ => nestedInner.contains ρ).Perm nestedInner := by
          apply list_nodup_perm_iff (hnodupReg.sublist List.filter_sublist) hnd_nest
          intro ρ; simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]; exact hsub_nest ρ
        rw [hf_perm.length_eq]
      have hlen_eq_b : (adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig)
          (A_sig.map RegionAbs.absId) backs).length = fd_sym.nestedBackInDataTysList.length :=
        hadapt_len.trans (hbacks_len.trans hlen_in.symm)
      rw [show (if (adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig)
            (A_sig.map RegionAbs.absId) backs).length = fd_sym.nestedBackInDataTysList.length then
          (fd_sym.nestedBackInDataTysList.zip (adaptFinalBacksNested fd_sym
            (fd_sym.finalSymState v_out A_sig) (A_sig.map RegionAbs.absId) backs)).map
            (fun x => normalizeBackIn x.1 x.2)
          else adaptFinalBacksNested fd_sym (fd_sym.finalSymState v_out A_sig)
            (A_sig.map RegionAbs.absId) backs) =
          (fd_sym.nestedBackInDataTysList.zip (adaptFinalBacksNested fd_sym
            (fd_sym.finalSymState v_out A_sig) (A_sig.map RegionAbs.absId) backs)).map
            (fun x => normalizeBackIn x.1 x.2) from by
        rw [hlen_eq_b]; simp only [↓reduceIte], hinTys_eq, hwrap_eq]
    rw [← hflat_eq, ← hA_sig_eq]
    iexists backs
    isplitl []
    · ipureintro
      refine ⟨by rw [hhasMut]; simp only [↓reduceIte]; exact hbacks_len, hlook', hadapt_len⟩
    · rw [hhasMut]; simp only [↓reduceIte]
      have hpair_eq : pairRegionsWithNestedBacks ((absIds_i.zip fd_sym.regions).map Prod.snd) nestedInner
          (normalizeFinalBacksNested fd_sym (adaptFinalBacksNested fd_sym
            (fd_sym.finalSymState v_out A_sig) (A_sig.map RegionAbs.absId) backs)) =
          pairRegionsWithNestedBacks fd_sym.regions nestedInner
            (normalizeFinalBacksNested fd_sym (adaptFinalBacksNested fd_sym
              (fd_sym.finalSymState v_out A_sig) (A_sig.map RegionAbs.absId) backs)) := by
        rw [hmap_snd]
      irevert Hbacks_res
      rw [← hnorm_eq, hpair_eq]
      dsimp only [absIds_i, fd_sym, nestedInner, outerOf, remAbs, resBor, resLoan, outerChildEdge]
      iintro Hbacks_res
      iexact Hbacks_res

private theorem toDataTupleD_length :
    ∀ (tys : List DataTy) (x : EraseTupleD tys), (toDataTupleD tys x).length = tys.length
  | [], _ => rfl
  | [τ], x => by simp [toDataTupleD]
  | _ :: τ₁ :: τs, x => by
    simp [toDataTupleD, toDataTupleD_length (τ₁ :: τs) x.2]

private theorem extractOuterChildFromDirectVals_eq_nil_of_nestedMutInner_nil
    {ρ_out ρ_in : RegionVar} :
    ∀ (τ : Ty) (dvs : List DataVal),
      τ.nestedChildEraseOk ρ_in = Bool.true →
      τ.nestedMutInnerDataTysForOuter ρ_out ρ_in = [] →
      (extractOuterChildFromDirectVals ρ_out ρ_in τ dvs).1 = []
  | .pair τ₀ τ₁, dvs, hce, ht => by
    simp only [Ty.nestedChildEraseOk, Bool.and_eq_true] at hce
    simp only [Ty.nestedMutInnerDataTysForOuter, List.append_eq_nil_iff] at ht
    simp only [extractOuterChildFromDirectVals, List.append_eq_nil_iff]
    exact ⟨extractOuterChildFromDirectVals_eq_nil_of_nestedMutInner_nil τ₀ dvs hce.1 ht.1,
      extractOuterChildFromDirectVals_eq_nil_of_nestedMutInner_nil τ₁ _ hce.2 ht.2⟩
  | .refMut ρ' τ_in, dvs, hce, ht => by
    dsimp only [Ty.nestedChildEraseOk] at hce
    dsimp only [Ty.nestedMutInnerDataTysForOuter] at ht
    dsimp only [extractOuterChildFromDirectVals]
    by_cases hρ : (ρ' == ρ_out) = Bool.true
    · simp only [hρ, ↓reduceIte]
      cases dvs with
      | nil => rfl
      | cons dv rest =>
        by_cases hc : (ρ' != ρ_in && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ_in) = Bool.true
        · simp only [hρ, hc, ↓reduceIte] at ht
          have hc' : ((τ_in.hasBorrows && τ_in.flatMut) && τ_in.containsRegion ρ_in) = Bool.true := by
            simp only [Bool.and_eq_true] at hc ⊢
            exact ⟨⟨hc.1.1.2, hc.1.2⟩, hc.2⟩
          simp only [hc', ↓reduceIte, beq_iff_eq] at hce
          rw [hce] at ht; simp at ht
        · have hcf : (ρ' != ρ_in && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ_in) = Bool.false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    · have hρf : (ρ' == ρ_out) = Bool.false := Bool.eq_false_iff.mpr hρ
      simp only [hρf, Bool.false_eq_true, ↓reduceIte]
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .ref _ _, _, _, _ | .sum _ _, _, _, _ | .adt _, _, _, _ | .unsafeCell _, _, _, _ => rfl

private theorem outerChildValsFor_eq_nil (fd : FunDecl) (r : RegionVar)
    (hce : ∀ ρ_in ∈ fd.nestedInnerRegions, fd.retTy.nestedChildEraseOk ρ_in = Bool.true)
    (hnil : fd.outerChildDataTysAt r = []) (inVals : List DataVal) :
    outerChildValsFor fd r inVals = [] := by
  dsimp only [FunDecl.outerChildDataTysAt] at hnil
  dsimp only [outerChildValsFor]
  rw [List.flatMap_eq_nil_iff] at hnil ⊢
  intro ρ_in hρ_in
  have hρ_mem : ρ_in ∈ fd.nestedInnerRegions := by
    dsimp only [FunDecl.nestedInnerRegions]
    have hm := (List.mem_filter.mp hρ_in).1
    rwa [nestedInnerRegionsOf_eq] at hm
  exact extractOuterChildFromDirectVals_eq_nil_of_nestedMutInner_nil fd.retTy inVals
    (hce ρ_in hρ_mem) (hnil ρ_in hρ_in)

private theorem projOutput_loansMutData_length {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) (r : RegionVar) :
    ((A r).1.flatMap Val.activeLoansMutData).length = (τ.directMutDataTysAt r).length := by
  induction h with
  | @symbolic τ _ hnb _ =>
    have hd : ∀ (τ' : Ty), τ'.hasBorrows = Bool.false → τ'.directMutDataTysAt r = [] := by
      intro τ' ht; induction τ' with
      | pair τ₀ τ₁ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.directMutDataTysAt, ih₀ ht.1, ih₁ ht.2]
      | refMut _ _ => simp [Ty.hasBorrows] at ht
      | _ => rfl
    simp [hd τ hnb]
  | pair _ _ _ ih₀ ih₁ =>
    simp [List.flatMap_append, List.length_append, Ty.directMutDataTysAt, ih₀, ih₁]
  | @shared ρ τ_s σ _ _ _ _ _ =>
    dsimp only
    by_cases hρ : (r == ρ) = Bool.true
    · cases hbor : τ_s.hasBorrows <;>
        simp [hρ, Val.mkSym, hbor, Val.activeLoansMutData, Ty.directMutDataTysAt]
    · have hρf : (r == ρ) = Bool.false := Bool.eq_false_iff.mpr hρ
      simp [hρf, Ty.directMutDataTysAt]
  | @sharedUnfold ρ τ_s _ v_in A_in _ hunf _ hinner _ ih =>
    have hv_nil : v_in.activeLoansMutData = [] := projOutput_val_activeLoansMutData_nil hinner
    have hd_nil : τ_s.directMutDataTysAt r = [] :=
      Ty.directMutDataTysAt_eq_nil_of_hasMutBorrows_false r (Ty.canUnfoldShared_hasMutBorrows_false hunf)
    dsimp only
    rw [List.flatMap_append, List.length_append, ih, hd_nil, List.length_nil, Nat.add_zero]
    split <;> simp [Val.activeLoansMutData, hv_nil, Ty.directMutDataTysAt]
  | @«mut» ρ τ_i _ ℓ _ _ _ =>
    by_cases hρ : ρ == r
    · have hρ' : (r == ρ) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hρ).symm
      simp [hρ, hρ', Val.activeLoansMutData, Ty.directMutDataTysAt]
    · have hρf : (ρ == r) = Bool.false := Bool.eq_false_iff.mpr hρ
      have hρf' : (r == ρ) = Bool.false := Bool.eq_false_iff.mpr fun h => hρ (beq_iff_eq.mpr (beq_iff_eq.mp h).symm)
      simp [hρf, hρf', Ty.directMutDataTysAt]
  | @symProj τ _ _ _ _ hhead _ =>
    have hd : ∀ (τ' : Ty), τ'.isSymProjHead = Bool.true → τ'.directMutDataTysAt r = [] := by
      intro τ' ht; cases τ' <;> simp [Ty.isSymProjHead, Ty.directMutDataTysAt] at ht ⊢
    dsimp only
    by_cases hc : τ.containsRegion r = Bool.true <;> simp [hc, hd τ hhead]

private theorem projOutputNested_loansMutData_length {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A P) (r : RegionVar) :
    ((A r).1.flatMap Val.activeLoansMutData).length = (τ.directMutDataTysAt r).length := by
  induction h with
  | base hb => exact projOutput_loansMutData_length hb r
  | pair _ _ _ ih₀ ih₁ =>
    simp [List.flatMap_append, List.length_append, Ty.directMutDataTysAt, ih₀, ih₁]
  | @refMutNested ρ' τ_in ℓ _ _ _ _ _ _ _ =>
    by_cases hρ : ρ' == r
    · have hρ' : (r == ρ') = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hρ).symm
      simp [hρ, hρ', Val.activeLoansMutData, Ty.directMutDataTysAt]
    · have hρf : (ρ' == r) = Bool.false := Bool.eq_false_iff.mpr hρ
      have hρf' : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr fun h => hρ (beq_iff_eq.mpr (beq_iff_eq.mp h).symm)
      simp [hρf, hρf', Ty.directMutDataTysAt]

private theorem projOutput_projs_nil_implies_projMutDataTysAt_nil {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) {r : RegionVar} (hnil : (A r).2 = []) :
    τ.projMutDataTysAt r = [] := by
  induction h with
  | @symbolic τ _ hnb _ =>
    have hp : ∀ (τ' : Ty), τ'.hasBorrows = Bool.false → τ'.projMutDataTysAt r = [] := by
      intro τ' ht; induction τ' with
      | pair τ₀ τ₁ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.projMutDataTysAt, ih₀ ht.1, ih₁ ht.2]
      | sum τ₀ τ₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        dsimp only [Ty.projMutDataTysAt, giveBackDataTy?]
        rw [giveBackDataTy?_eq_none_of_hasBorrows_false [r] ht.1,
          giveBackDataTy?_eq_none_of_hasBorrows_false [r] ht.2]; rfl
      | adt s =>
        simp only [Ty.projMutDataTysAt]
        rw [giveBackDataTy?_eq_none_of_hasBorrows_false [r] (by simpa [Ty.hasBorrows] using ht)]; rfl
      | _ => rfl
    exact hp τ hnb
  | pair _ _ _ ih₀ ih₁ =>
    simp only [List.append_eq_nil_iff] at hnil
    simp [Ty.projMutDataTysAt, ih₀ hnil.1, ih₁ hnil.2]
  | shared _ _ _ _ _ => rfl
  | sharedUnfold _ _ _ _ _ => rfl
  | «mut» _ _ _ => rfl
  | @symProj τ _ _ _ _ hhead _ =>
    dsimp only at hnil
    by_cases hc : τ.containsRegion r = Bool.true
    · simp [hc] at hnil
    · have hcf : τ.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hc
      exact Ty.projMutDataTysAt_eq_nil_of_containsRegion_false hcf

private theorem projOutputNested_projs_nil_implies_projMutDataTysAt_nil {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A P) {r : RegionVar} (hnil : (A r).2 = []) :
    τ.projMutDataTysAt r = [] := by
  induction h with
  | base hb => exact projOutput_projs_nil_implies_projMutDataTysAt_nil hb hnil
  | pair _ _ _ ih₀ ih₁ =>
    simp only [List.append_eq_nil_iff] at hnil
    simp [Ty.projMutDataTysAt, ih₀ hnil.1, ih₁ hnil.2]
  | refMutNested _ _ _ _ _ _ => rfl

end Stage1bMainExit

/-! ## Section 4: `outerBorrowMutLoans_nodup_of_ownVal`, `*_congr_mspecs`, & Top-Level Soundness -/

section Stage1bTopLevel

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

private theorem symTyMatchesOwn_hasOuterLoan_false {τ : Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) : v.hasOuterLoan = Bool.false := by
  induction h with
  | bool | int | unit | rawPtr | unsafeCell | adt | ref | refMut => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | left _ _ ih | right _ _ ih => simp [LLBC.Val.hasOuterLoan, ih]

private theorem ownValCells_head_cell {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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
      dsimp only [PL.Iris.pointsToSlice]
      icases Hsl with ⟨Hc, _⟩
      iexists c; isplitl [Hc]; · iexact Hc
      · ipureintro; trivial
  | .pair v₀ _, his, hout => by
    simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at his
    simp only [LLBC.Val.hasOuterLoan, Bool.or_eq_false_iff] at hout
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Hv₀, _⟩
    iapply (ownValCells_head_cell his.1 hout.1)
    iexact Hv₀
  | .left _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Hc, _⟩
    iexists PL.Cell.false; isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .right _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨Hc, _⟩
    iexists PL.Cell.true; isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .borrowMut _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%a', _, Hc, _⟩
    iexists (.ptr a'); isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .borrowShr _, _, _ | .borrowRes _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%a', _, Hc⟩
    iexists (.ptr a'); isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .rawPtr bi off, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro Hc
    iexists (.ptr ⟨bi, off⟩); isplitl [Hc]; · iexact Hc
    · ipureintro; trivial
  | .unsafeCell τ _ vs, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%hlen, Hsl, _⟩
    cases vs with
    | nil => exfalso; have h := LLBC.Ty.sizeof_pos τ; simp at hlen; omega
    | cons c _ =>
      dsimp only [PL.Iris.pointsToSlice]
      icases Hsl with ⟨Hc, _⟩
      iexists c; isplitl [Hc]; · iexact Hc
      · ipureintro; trivial
  | .adt s _ _ vs, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]
    iintro ⟨%hlen, Hsl, _⟩
    cases vs with
    | nil => exfalso; have h := LLBC.AdtSpec.sizeof_pos s; simp at hlen; omega
    | cons c _ =>
      dsimp only [PL.Iris.pointsToSlice]
      icases Hsl with ⟨Hc, _⟩
      iexists c; isplitl [Hc]; · iexact Hc
      · ipureintro; trivial
  | .loanMut _ _, _, hout | .loanShr _ _, _, hout => by
    simp [LLBC.Val.hasOuterLoan] at hout
  | .loc _ _, his, _ | .ptr _, his, _ => by
    simp [LLBC.Val.isLLBC] at his
  | .unsafeCellShr _ _ _, _, _ | .adtShr _ _ _, _, _ => by
    dsimp only [LLBC.Iris.ownValCells]; exact BI.false_elim

private def llbcLoansAll (R : List RegionVar) : Ty → LLBC.Val → List LLBC.Loan
  | .pair τ₀ τ₁, .pair v₀ v₁ => llbcLoansAll R τ₀ v₀ ++ llbcLoansAll R τ₁ v₁
  | .refMut ρ' _, .borrowMut ℓ_pl _ => if R.contains ρ' then [ℓ_pl] else []
  | _, _ => []

private theorem ownValCellsNoAddr_to_loans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      TyMatchesLLBC τ v hv →
      LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v ⊢
        [∗list] ℓ ∈ llbcLoansAll R τ v, ∃ a' c, (ℓ ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)
  | _, _, _, .pair h₀ h₁ => by
    dsimp only [llbcLoansAll, LLBC.Iris.ownValCellsNoAddr]
    iintro ⟨H₀, H₁⟩
    iapply BI.BigSepL.bigSepL_append.mpr
    isplitl [H₀]
    · iapply ownValCellsNoAddr_to_loans h₀; iexact H₀
    · iapply ownValCellsNoAddr_to_loans h₁; iexact H₁
  | .refMut ρ' _, .borrowMut _ v_in, _, .«mut» _ hp => by
    dsimp only [llbcLoansAll]
    by_cases hR : R.contains ρ' = Bool.true
    · simp only [hR, ↓reduceIte]
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨%a', Htok, Hcells⟩
      iapply BI.BigSepL.bigSepL_singleton.mpr
      icases ownValCells_head_cell hp.to_ownPlainVal.isLLBC hp.to_ownPlainVal.hasOuterLoan_false
        $$ Hcells with ⟨%c, Hc, _⟩
      iexists a', c
      isplitl [Htok]; · iexact Htok
      · isplitl [Hc]; · iexact Hc
        · ipureintro; trivial
    · have hRf : R.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | .refMut ρ' _, .borrowMut _ v_in, _, .mutProj _ _ hs => by
    dsimp only [llbcLoansAll]
    by_cases hR : R.contains ρ' = Bool.true
    · simp only [hR, ↓reduceIte]
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨%a', Htok, Hcells⟩
      iapply BI.BigSepL.bigSepL_singleton.mpr
      icases ownValCells_head_cell hs.isLLBC (symTyMatchesOwn_hasOuterLoan_false hs)
        $$ Hcells with ⟨%c, Hc, _⟩
      iexists a', c
      isplitl [Htok]; · iexact Htok
      · isplitl [Hc]; · iexact Hc
        · ipureintro; trivial
    · have hRf : R.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | τ_p, v_p, _, .plain hnb hp => by
    clear hp
    have hnil : llbcLoansAll R τ_p v_p = [] := by
      induction τ_p generalizing v_p with
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        cases v_p <;> simp [llbcLoansAll, ih₀ _ hnb.1, ih₁ _ hnb.2]
      | refMut _ _ | ref _ _ => simp [Ty.hasBorrows] at hnb
      | _ => rfl
    rw [hnil]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | .ref _ _, _, _, .shr _
  | .sum _ _, _, _, .left _ _ | .sum _ _, _, _, .right _ _ | .adt _, _, _, .adt _ _ _ _
  | .ref _ _, _, _, .shrProj _ _ _ => by
    dsimp only [llbcLoansAll]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr

private theorem loanCellToks_dup_false {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ℓ : LLBC.Loan} :
    ∀ {ls : List LLBC.Loan}, ℓ ∈ ls →
      (∃ a' c, (ℓ ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)) ∗
        ([∗list] x ∈ ls, ∃ a' c, (x ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)) ⊢@{IProp GF} False
  | x :: xs, hm => by
    iintro ⟨⟨%a₁, %c₁, Htok₁, Hc₁, _⟩, Hls⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hls with ⟨Hhd, Htl⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · icases Hhd with ⟨%a₂, %c₂, Htok₂, Hc₂, _⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Htok₁ Htok₂ with %ha
      subst ha
      icases PL.Iris.pointsToCell_valid_2 $$ [$Hc₁ $Hc₂] with ⟨%hv, _⟩
      exact absurd (_root_.Iris.DFrac.valid_own_op hv) (by decide)
    · iclear Hhd
      iapply (loanCellToks_dup_false hm')
      isplitl [Htok₁ Hc₁]
      · iexists a₁, c₁; isplitl [Htok₁]; · iexact Htok₁
        · isplitl [Hc₁]; · iexact Hc₁
          · ipureintro; trivial
      · iexact Htl

private theorem loanCellToks_nodup_false {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    ∀ {ls : List LLBC.Loan}, ¬ ls.Nodup →
      ([∗list] x ∈ ls, ∃ a' c, (x ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)) ⊢@{IProp GF} False
  | [], hnd => absurd List.nodup_nil hnd
  | ℓ :: ls, hnd => by
    rw [List.nodup_cons, not_and] at hnd
    iintro Hls
    icases BI.BigSepL.bigSepL_cons.mp $$ Hls with ⟨Hhd, Htl⟩
    by_cases hm : ℓ ∈ ls
    · iapply (loanCellToks_dup_false hm)
      isplitl [Hhd]; · iexact Hhd
      · iexact Htl
    · iapply (loanCellToks_nodup_false (hnd hm))
      iexact Htl

private theorem flatMap_ite_eq_nil (ρ' : RegionVar) (ℓ_pl : LLBC.Loan) (τ_x : Ty) :
    ∀ rs : List RegionVar, ρ' ∉ rs →
      (rs.flatMap fun r' => (if ρ' == r' then [(ℓ_pl, τ_x)] else []).map Prod.fst) = []
  | [], _ => rfl
  | r' :: rs', hr => by
    simp only [List.mem_cons, not_or] at hr
    have hne : (ρ' == r') = Bool.false := beq_false_of_ne hr.1
    simp only [List.flatMap_cons, hne, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append,
      flatMap_ite_eq_nil ρ' ℓ_pl τ_x rs' hr.2]

private theorem regions_flatMap_llbcLoansAt_nil {R : List RegionVar} {τ : Ty} {v : LLBC.Val}
    (h1 : ∀ r, llbcLoansAt r τ v = []) (h2 : llbcLoansAll R τ v = []) :
    (R.flatMap fun r => (llbcLoansAt r τ v).map Prod.fst).Perm (llbcLoansAll R τ v) := by
  have hnil : (R.flatMap fun r => (llbcLoansAt r τ v).map Prod.fst) = [] := by
    clear h2
    induction R with
    | nil => rfl
    | cons r rs ih => simp only [List.flatMap_cons, h1 r, List.map_nil, List.nil_append, ih]
  rw [hnil, h2]

private theorem regions_flatMap_llbcLoansAt_perm {R : List RegionVar} (hnd : R.Nodup) :
    ∀ {τ : Ty} {v : LLBC.Val},
      (R.flatMap fun r => (llbcLoansAt r τ v).map Prod.fst).Perm (llbcLoansAll R τ v)
  | .pair τ₀ τ₁, v => by
    cases v with
    | pair v₀ v₁ =>
      simp only [llbcLoansAt, List.map_append, llbcLoansAll]
      have hsplit : (R.flatMap fun r => (llbcLoansAt r τ₀ v₀).map Prod.fst ++ (llbcLoansAt r τ₁ v₁).map Prod.fst).Perm
          ((R.flatMap fun r => (llbcLoansAt r τ₀ v₀).map Prod.fst) ++
           (R.flatMap fun r => (llbcLoansAt r τ₁ v₁).map Prod.fst)) := by
        clear hnd
        induction R with
        | nil => exact .nil
        | cons r rs ih =>
          simp only [List.flatMap_cons, List.append_assoc]
          apply List.Perm.append_left
          refine List.Perm.trans (List.Perm.append_left _ ih) ?_
          rw [← List.append_assoc]
          refine List.Perm.trans (List.Perm.append_right _ List.perm_append_comm) ?_
          rw [List.append_assoc]
      have h0 := regions_flatMap_llbcLoansAt_perm hnd (τ := τ₀) (v := v₀)
      have h1 := regions_flatMap_llbcLoansAt_perm hnd (τ := τ₁) (v := v₁)
      exact hsplit.trans (h0.append h1)
    | lit _ | left _ _ | right _ _ | bot _ | loanMut _ _ | borrowMut _ _
    | loanShr _ _ | borrowShr _ | borrowRes _ | loc _ _ | ptr _ | rawPtr _ _
    | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ =>
      exact regions_flatMap_llbcLoansAt_nil (fun _ => rfl) rfl
  | .refMut ρ' τ_x, v => by
    cases v with
    | borrowMut ℓ_pl _ =>
      dsimp only [llbcLoansAt, llbcLoansAll]
      induction R with
      | nil => simp
      | cons r rs ih =>
        obtain ⟨hr_not, hrs⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons, List.contains_cons]
        by_cases hrr : ρ' == r
        · have heq : ρ' = r := beq_iff_eq.mp hrr
          subst heq
          have hnot : rs.contains ρ' = Bool.false :=
            Bool.eq_false_iff.mpr fun hc => hr_not (List.contains_iff_mem.mp hc)
          have hnil := flatMap_ite_eq_nil ρ' ℓ_pl τ_x rs hr_not
          simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hnil, List.append_nil,
            hnot, Bool.or_false]
          exact .refl _
        · have hrrf : (ρ' == r) = Bool.false := Bool.eq_false_iff.mpr hrr
          simp only [hrrf, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append, Bool.false_or]
          exact ih hrs
    | lit _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _
    | loanShr _ _ | borrowShr _ | borrowRes _ | loc _ _ | ptr _ | rawPtr _ _
    | unsafeCell _ _ _ | unsafeCellShr _ _ _ | adt _ _ _ _ | adtShr _ _ _ =>
      exact regions_flatMap_llbcLoansAt_nil (fun _ => rfl) rfl
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _
  | .ref _ _, _ | .unsafeCell _, _ | .sum _ _, _ =>
    regions_flatMap_llbcLoansAt_nil (fun _ => rfl) rfl

private theorem list_perm_filter_not_filter {α : Type _} (p : α → Bool) :
    ∀ (l : List α), (l.filter p ++ l.filter (fun x => !p x)).Perm l
  | [] => .nil
  | x :: xs => by
    simp only [List.filter_cons]
    by_cases hp : p x = Bool.true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact (list_perm_filter_not_filter p xs).cons x
    · have hpf : p x = Bool.false := Bool.eq_false_iff.mpr hp
      rw [hpf]; simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact List.perm_middle.trans ((list_perm_filter_not_filter p xs).cons x)

private theorem filter_not_beq_filter {α β : Type _} [BEq β] [LawfulBEq β] (f : α → β)
    {r r' : β} (hne : r ≠ r') :
    ∀ xs : List α, (xs.filter (fun x => !(f x == r))).filter (fun x => f x == r') =
      xs.filter (fun x => f x == r')
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    by_cases h1 : f x == r
    · have h2 : (f x == r') = Bool.false := beq_false_of_ne (fun h => hne ((beq_iff_eq.mp h1) ▸ h))
      simp [h1, h2, filter_not_beq_filter f hne xs]
    · have h1f : (f x == r) = Bool.false := Bool.eq_false_iff.mpr h1
      by_cases h2 : f x == r'
      · simp [h1f, h2, filter_not_beq_filter f hne xs]
      · have h2f : (f x == r') = Bool.false := Bool.eq_false_iff.mpr h2
        simp [h1f, h2f, filter_not_beq_filter f hne xs]

private theorem list_flatMap_filter_perm {α β : Type _} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ {xs : List α} {rs : List β}, rs.Nodup → (∀ x ∈ xs, f x ∈ rs) →
      (rs.flatMap fun r => xs.filter fun x => f x == r).Perm xs
  | xs, [], _, hsub => by
    cases xs with
    | nil => exact .nil
    | cons x _ => exact False.elim (nomatch hsub x (.head _))
  | xs, r :: rs, hnd, hsub => by
    obtain ⟨hr_not, hrs⟩ := List.nodup_cons.mp hnd
    have hpart := list_perm_filter_not_filter (p := fun x => f x == r) xs
    have hsub' : ∀ x ∈ xs.filter (fun x => !(f x == r)), f x ∈ rs := fun x hx => by
      obtain ⟨hx_m, hx_n⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hsub x hx_m) with h_eq | h_in
      · simp [h_eq] at hx_n
      · exact h_in
    have hrec := list_flatMap_filter_perm f hrs hsub'
    have hfl_eq : (rs.flatMap fun r' => (xs.filter fun x => !(f x == r)).filter fun x => f x == r') =
        rs.flatMap fun r' => xs.filter fun x => f x == r' := by
      have go : ∀ rs' : List β, (∀ r' ∈ rs', (xs.filter fun x => !(f x == r)).filter (fun x => f x == r') =
          xs.filter fun x => f x == r') →
          (rs'.flatMap fun r' => (xs.filter fun x => !(f x == r)).filter fun x => f x == r') =
            rs'.flatMap fun r' => xs.filter fun x => f x == r' := by
        intro rs' hfg
        induction rs' with
        | nil => rfl
        | cons r' rs'' ihr =>
          simp only [List.flatMap_cons]
          rw [hfg r' (.head _), ihr (fun a ha => hfg a (.tail _ ha))]
      exact go rs (fun r' hr' => filter_not_beq_filter f (fun (h : r = r') => hr_not (h ▸ hr')) xs)
    rw [hfl_eq] at hrec
    exact (List.Perm.append_left _ hrec).trans hpart

private theorem list_flatMap_append_perm {α β : Type _} (g₁ g₂ : α → List β) :
    ∀ ys : List α,
      (ys.flatMap fun b => g₁ b ++ g₂ b).Perm (ys.flatMap g₁ ++ ys.flatMap g₂)
  | [] => .nil
  | y :: ys => by
    simp only [List.flatMap_cons, List.append_assoc]
    apply List.Perm.append_left
    refine List.Perm.trans (List.Perm.append_left _ (list_flatMap_append_perm g₁ g₂ ys)) ?_
    rw [← List.append_assoc]
    refine List.Perm.trans (List.Perm.append_right _ List.perm_append_comm) ?_
    rw [List.append_assoc]

private theorem list_flatMap_swap_perm {α β γ : Type _} (f : α → β → List γ) :
    ∀ (xs : List α) (ys : List β),
      (xs.flatMap fun a => ys.flatMap fun b => f a b).Perm
        (ys.flatMap fun b => xs.flatMap fun a => f a b)
  | [], ys => by
    simp only [List.flatMap_nil]
    induction ys with
    | nil => exact .nil
    | cons _ _ ih => simp [List.flatMap_cons, ih]
  | x :: xs, ys => by
    simp only [List.flatMap_cons]
    have ih := list_flatMap_swap_perm f xs ys
    have htail := list_flatMap_append_perm (fun b => f x b) (fun b => xs.flatMap fun a => f a b) ys
    exact (List.Perm.append_left _ ih).trans htail.symm

private theorem ownValList_to_loans {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {R : List RegionVar} :
    ∀ {params : List (Var × Ty)} {arg_pls : List PL.PLVal}
      {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal},
      arg_pls.length = params.length → arg_llbcs.length = params.length →
      List.Forall₂ (fun p q => TyMatchesLLBC p.2 q.1 q.2) params (arg_llbcs.zip arg_hvs) →
      ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
        [∗list] ℓ ∈ ((params.zip arg_llbcs).flatMap fun q => llbcLoansAll R q.1.2 q.2),
          ∃ a' c, (ℓ ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)
  | [], arg_pls, arg_llbcs, _, hlen_pl, hlen_llbc, _ => by
    cases arg_pls <;> cases arg_llbcs <;> simp at hlen_pl hlen_llbc
    simp only [List.zip_nil_left, List.flatMap_nil]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | p :: ps, arg_pls, arg_llbcs, arg_hvs, hlen_pl, hlen_llbc, htm => by
    cases arg_pls with
    | nil => simp at hlen_pl
    | cons pl pls =>
      cases arg_llbcs with
      | nil => simp at hlen_llbc
      | cons v_l vs_l =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_pl hlen_llbc
        cases arg_hvs with
        | nil => cases htm
        | cons hv hvs =>
          simp only [List.zip_cons_cons] at htm
          cases htm with
          | cons htm_hd htm_tl =>
            simp only [List.zip_cons_cons, List.flatMap_cons]
            iintro H
            icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨⟨_, Hhd⟩, Htl⟩
            iapply BI.BigSepL.bigSepL_append.mpr
            isplitl [Hhd]
            · irevert Hhd; dsimp only [LLBC.Iris.ownVal]; iintro ⟨_, Hcells⟩
              iapply ownValCellsNoAddr_to_loans htm_hd; iexact Hcells
            · iapply ownValList_to_loans hlen_pl hlen_llbc htm_tl; iexact Htl

theorem llbcLoansAll_nodup_of_ownVal {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {R : List RegionVar}
    {params : List (Var × Ty)} {arg_pls : List PL.PLVal}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    (hlen_pl : arg_pls.length = params.length)
    (hlen_llbc : arg_llbcs.length = params.length)
    (htm : List.Forall₂ (fun p q => TyMatchesLLBC p.2 q.1 q.2) params (arg_llbcs.zip arg_hvs)) :
    ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
      ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ∗
        ⌜((params.zip arg_llbcs).flatMap fun q => llbcLoansAll R q.1.2 q.2).Nodup⌝ := by
  by_cases hnd : ((params.zip arg_llbcs).flatMap fun q => llbcLoansAll R q.1.2 q.2).Nodup
  · iintro H; isplitl [H]; · iexact H
    · ipureintro; exact hnd
  · iintro H
    iexfalso
    iapply (loanCellToks_nodup_false hnd)
    iapply ownValList_to_loans hlen_pl hlen_llbc htm
    iexact H

theorem muts_ℓ_pl_nodup_of_llbcLoansAll_nodup {R : List RegionVar} (hndR : R.Nodup)
    {params : List (Var × Ty)} {arg_llbcs : List LLBC.Val} {muts : List InitMutLeaf}
    (hnd_all : ((params.zip arg_llbcs).flatMap fun q => llbcLoansAll R q.1.2 q.2).Nodup)
    (hmut_llbc : ∀ r, (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
      (muts.filter fun m => m.ρ == r).map fun m => (m.ℓ_pl, m.τ))
    (hmut_regs : ∀ m ∈ muts, m.ρ ∈ R) :
    (muts.map InitMutLeaf.ℓ_pl).Nodup := by
  have hp1 : (muts.map InitMutLeaf.ℓ_pl).Perm
      (R.flatMap fun r => (muts.filter fun m => m.ρ == r).map InitMutLeaf.ℓ_pl) :=
    ((list_flatMap_filter_perm InitMutLeaf.ρ hndR hmut_regs).map InitMutLeaf.ℓ_pl).symm.trans
      (by simp [List.map_flatMap])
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
      ((params.zip arg_llbcs).flatMap fun q => R.flatMap fun r => (llbcLoansAt r q.1.2 q.2).map Prod.fst) :=
    list_flatMap_swap_perm (fun r q => (llbcLoansAt r q.1.2 q.2).map Prod.fst) R (params.zip arg_llbcs)
  have hp4 : ((params.zip arg_llbcs).flatMap fun q => R.flatMap fun r => (llbcLoansAt r q.1.2 q.2).map Prod.fst).Perm
      ((params.zip arg_llbcs).flatMap fun q => llbcLoansAll R q.1.2 q.2) := by
    clear hnd_all hmut_llbc hmut_regs hp1 hp2 hp3
    induction (params.zip arg_llbcs) with
    | nil => exact .nil
    | cons q qs ih =>
      simp only [List.flatMap_cons]
      exact (regions_flatMap_llbcLoansAt_perm hndR).append ih
  rw [hp2] at hp1
  exact (hp1.trans (hp3.trans hp4)).nodup_iff.mpr hnd_all

theorem outerBorrowMutLoans_nodup_of_ownVal {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List RegionVar} (hndR : R.Nodup)
    {params : List (Var × Ty)} {arg_pls : List PL.PLVal}
    {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal} {muts : List InitMutLeaf}
    (hlen_pl : arg_pls.length = params.length)
    (hlen_llbc : arg_llbcs.length = params.length)
    (htm : List.Forall₂ (fun p q => TyMatchesLLBC p.2 q.1 q.2) params (arg_llbcs.zip arg_hvs))
    (hmut_llbc : ∀ r, (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
      (muts.filter fun m => m.ρ == r).map fun m => (m.ℓ_pl, m.τ))
    (hmut_regs : ∀ m ∈ muts, m.ρ ∈ R) :
    ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
      ([∗list] p ∈ arg_pls.zip arg_llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ∗
        ⌜(muts.map InitMutLeaf.ℓ_pl).Nodup⌝ := by
  iintro H
  icases llbcLoansAll_nodup_of_ownVal (R := R) hlen_pl hlen_llbc htm $$ H with ⟨H', %hnd_all⟩
  isplitl [H']; · iexact H'
  · ipureintro; exact muts_ℓ_pl_nodup_of_llbcLoansAll_nodup hndR hnd_all hmut_llbc hmut_regs

theorem muts_ret_nodup_of_ownVal {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List RegionVar} (hndR : R.Nodup)
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {retTy : Ty}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {Ω' : State} {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {f_bor f_loan : FracMap} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf}
    {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {vs_ret : PL.PLVal}
    (hret' : ProjOutputNested Ω' retTy v_out A_out_ret_main A_out_ret_pipe)
    (hregs_r : ∀ ρ ∈ retTy.allRegions, ρ ∈ R)
    (hret_b : RetProjBundleNested L S S_sym retTy A_out_ret_main A_out_ret_pipe
      v_ret_llbc hv_ret f_bor f_loan shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret) :
    ⌜v_ret_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret ⊢
      LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret ∗
        ⌜(muts_ret.map fun m => L m.ℓ_ret).Nodup⌝ := by
  have htm_list : List.Forall₂ (fun p q => TyMatchesLLBC p.2 q.1 q.2)
      [("ret", retTy)] ([v_ret_llbc].zip [hv_ret]) := .cons hret_b.ty_match .nil
  have Hlist_pat : ⌜v_ret_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret ⊢
      [∗list] p ∈ [vs_ret].zip [v_ret_llbc],
        ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1 := by
    iintro ⟨His, Hown⟩
    rw [List.zip_cons_cons, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [His Hown]
    · isplitl [His]; · iexact His
      · iexact Hown
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  iintro H
  ihave Hlist := Hlist_pat $$ H
  icases (llbcLoansAll_nodup_of_ownVal (R := R) (params := [("ret", retTy)])
    (arg_pls := [vs_ret]) (arg_llbcs := [v_ret_llbc]) (arg_hvs := [hv_ret])
    rfl rfl htm_list) $$ Hlist with ⟨Hlist', %hnd_all⟩
  irevert Hlist'; rw [List.zip_cons_cons, List.zip_nil_left]; iintro Hlist'
  icases BI.BigSepL.bigSepL_cons.mp $$ Hlist' with ⟨⟨_, Hown'⟩, _⟩
  isplitl [Hown']; · iexact Hown'
  · ipureintro
    have hnd_all' : (llbcLoansAll R retTy v_ret_llbc).Nodup := by simpa using hnd_all
    have hmut_regs : ∀ m ∈ muts_ret, m.ρ ∈ R := fun m hm =>
      hregs_r m.ρ (projOutputNested_val_mem_allRegions hret'
        ((hret_b.out_mem m.ρ (.loanMut m.ℓ_ret m.τ)).mpr (.inr ⟨m, hm, rfl, rfl⟩)))
    have hp1 : (muts_ret.map fun m => L m.ℓ_ret).Perm
        (R.flatMap fun r => (muts_ret.filter fun m => m.ρ == r).map fun m => L m.ℓ_ret) :=
      ((list_flatMap_filter_perm RetMutLeaf.ρ hndR hmut_regs).map fun m => L m.ℓ_ret).symm.trans
        (by simp [List.map_flatMap])
    have hp2 : (R.flatMap fun r => (muts_ret.filter fun m => m.ρ == r).map fun m => L m.ℓ_ret) =
        R.flatMap fun r => (llbcLoansAt r retTy v_ret_llbc).map Prod.fst := by
      clear hp1 hnd_all hnd_all' hndR hregs_r hmut_regs
      induction R with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.flatMap_cons]
        have h1 := congrArg (List.map Prod.fst) (hret_b.mut_llbc r)
        simp only [List.map_map, Function.comp_def] at h1 ⊢
        rw [← h1, ih]
    have hp3 : (R.flatMap fun r => (llbcLoansAt r retTy v_ret_llbc).map Prod.fst).Perm
        (llbcLoansAll R retTy v_ret_llbc) :=
      regions_flatMap_llbcLoansAt_perm hndR
    exact (hp1.trans (hp2 ▸ hp3)).nodup_iff.mpr hnd_all'

theorem finalSym_mkNested_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {CtxInv : NestedResCtx GF → State → Prop}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    (hctx_univ : ∀ ctx Ω, CtxInv ctx Ω → UniversalNestedCtxWF ctx)
    {prog : Prog} {fd : SafeFunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl)
    (hlen_llbcs : fd.toSymbolicFunDecl.params.length = i.arg_llbcs.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      fd.toSymbolicFunDecl.params (i.arg_llbcs.zip i.arg_hvs))
    (hnodupVars : (fd.toSymbolicFunDecl.retVar ::
      (fd.toSymbolicFunDecl.params.map Prod.fst ++ fd.toSymbolicFunDecl.locals.map Prod.fst)).Nodup)
    (hnodupReg : fd.toSymbolicFunDecl.regions.Nodup)
    (hwf_reg : fd.toSymbolicFunDecl.regionsStaticWF = Bool.true)
    (hws2 : wellShapedNested2Sig fd.toSymbolicFunDecl.regions (fd.toSymbolicFunDecl.params.map Prod.snd)
      fd.toSymbolicFunDecl.retTy = Bool.true)
    (hout : fd.toSymbolicFunDecl.outlives = [])
    {absIds pipeIds_i : List AbsId} {staticId_i : AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {Ω₀ Ω' Ω₁ : State}
    (hlenAbs : absIds.length = fd.toSymbolicFunDecl.regions.length)
    (hlenPipe_i : pipeIds_i.length = fd.toSymbolicFunDecl.nestedInnerRegions.length)
    (hnodupAll_i : (absIds ++ pipeIds_i).Nodup)
    (hA_in : A_in = buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds_i
      fd.toSymbolicFunDecl.outerRegionsOfInner (fun _ => [])
      (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
      (fun _ => []) (fun _ _ => [])
      (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee) ++
      mkStaticOutAbs staticId_i (A_out_params staticRegion).1)
    (hΩ₀ : Ω₀ = fd.toSymbolicFunDecl.initSymState paramVals A_in)
    {pipeIds : List AbsId} {staticId : AbsId} {A_ext_pipe : RegionVar → List AbsProj}
    {v_out : Val} {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {links : RegionVar → List InternalLink} {A_sig : List RegionAbs}
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hself : hasSelfNestedMut fd.toSymbolicFunDecl.params fd.toSymbolicFunDecl.retTy = Bool.false)
    (hlenPipe : pipeIds.length = fd.toSymbolicFunDecl.nestedInnerRegions.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hpipe₀ : ∀ p ∈ pipeIds.zip fd.toSymbolicFunDecl.nestedInnerRegions,
      ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
    (hret₀ : ProjOutputNested Ω₀ fd.toSymbolicFunDecl.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hret' : ProjOutputNested Ω' fd.toSymbolicFunDecl.retTy v_out A_out_ret_main A_out_ret_pipe)
    (hlinksValid : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions, ∀ l ∈ links ρ,
      (l.dataTy ρ).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      (links ρ).filterMap (InternalLink.dataTy ρ) = fd.toSymbolicFunDecl.remSlotTysFor ρ)
    (hlinksOrder : ∀ ρ ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      InternalLink.mutBeforeSymProj (links ρ) = Bool.true)
    (hA_sig_eq : A_sig = buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds
      fd.toSymbolicFunDecl.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
      (fun _ => []) (fun _ _ => [])
      (fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee) ++
      mkStaticOutAbs staticId (A_out_ret_main staticRegion).1)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds)
    (hΩ₁ : Ω₁ = fd.toSymbolicFunDecl.finalSymState v_out A_sig)
    {k_ret : ContITree Eff (FnOutcome Eff)}
    (hsrel : StateRelITree Ω' Ω₁
      (finalContNestedITree fd.toSymbolicFunDecl ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁) k_ret)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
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
    (hb_len : paramBlocks.length = fd.decl.params.length)
    (hl_loc_len : localBlocks'.length = fd.decl.locals.length)
    {ctx : NestedResCtx GF} {ρ' : SemEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (hrwf : NestedReorgBaseWF Ω' ρ') (hctx : CtxInv ctx Ω')
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hlinks_outer_nil : ∀ r, r ∉ fd.toSymbolicFunDecl.nestedInnerRegions → links r = [])
    (houter_subsingleton : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      (fd.toSymbolicFunDecl.outerRegionsOfInner r).length ≤ 1)
    (hlinks_clean : ∀ r ∈ fd.toSymbolicFunDecl.nestedInnerRegions,
      sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ) :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt γt E (entryBMap fd.toSymbolicFunDecl paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        ctx Ω' ρ' (initExtSymCtx symBs) -∗
      LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (k_ret ρ') i.Ψ_itree -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
          (PL.Iris.Expr.val (PL.Iris.RtVal.eff PL.Iris.Effect.ret)))
        st E (funSpecPostNested γt E i) := by
  subst hΩ₁
  let fd_sym := fd.toSymbolicFunDecl
  have hnoStaticReg : fd_sym.regions.contains staticRegion = Bool.false :=
    FunDecl.regionsStaticWF_not_contains_static hwf_reg
  have hparamShapeAll : (fd_sym.params.map Prod.snd).all Ty.staticShapeOk = Bool.true :=
    regionsStaticWF_params_staticShapeOk_all hwf_reg
  have hretShape : fd_sym.retTy.staticShapeOk = Bool.true :=
    FunDecl.regionsStaticWF_ret_staticShapeOk hwf_reg
  have hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' (fd_sym.finalSymState v_out A_sig) :=
    FinalSym.mkNested hne hself hlenPipe hnodupAll hpipe₀ hret₀ hret' hlinksValid hlinkTys
      hlinks_outer_nil hlinksOrder hA_sig_eq hstaticDisj hnoStaticReg hretShape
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
  let A_sig_main := buildNestedAbsList fd.toSymbolicFunDecl.regions
      fd.toSymbolicFunDecl.nestedInnerRegions absIds pipeIds
      fd.toSymbolicFunDecl.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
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
  obtain ⟨hnd_abs, _, hdisj_ap⟩ := List.nodup_append.mp hnodupAll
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
        obtain ⟨id_m', hid_m', hlm'⟩ := lookupRegionAbsId?_mem hlenAbs hnodupReg hr'
        dsimp only at hA_p0_id
        rw [hlm', Option.getD_some] at hA_p0_id
        exact hdisj_ap id_m' hid_m' pipeIds[k_p] (List.getElem_mem hk_p') hA_p0_id
    · have hnf'' : fd.toSymbolicFunDecl.nestedInnerRegions.contains r' = Bool.false :=
        Bool.eq_false_iff.mpr hni'
      simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hA_r'
      exfalso
      rw [hA_r'] at hA_p0_id
      obtain ⟨id_m', hid_m', hlm'⟩ := lookupRegionAbsId?_mem hlenAbs hnodupReg hr'
      dsimp only at hA_p0_id
      rw [hlm', Option.getD_some] at hA_p0_id
      exact hdisj_ap id_m' hid_m' pipeIds[k_p] (List.getElem_mem hk_p') hA_p0_id
  have hA_ret_mem : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ A ∈ A_sig, .loanShr ℓ v ∈ A.vals := by
    intro r ℓ v hm
    by_cases hst : r = staticRegion
    · subst hst
      exact ⟨{ absId := staticId, regions := [staticRegion], vals := (A_out_ret_main staticRegion).1, projs := [] },
        hA_sig_eq ▸ List.mem_append_right _ (mem_mkStaticOutAbs_of_mem_vals hm), hm⟩
    · have hr_reg : r ∈ fd_sym.regions :=
        mem_regions_of_allRegions_ne_static
          (FunDecl.regionsStaticWF_ret_nonStaticRegions hwf_reg)
          (projOutputNested_loanShr_mem_allRegions hret' hm) hst
      rw [hA_sig_eq]
      by_cases hni : fd_sym.nestedInnerRegions.contains r = Bool.true
      · refine ⟨{
            absId := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
            regions := [r]
            vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals
            projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++ (links r).flatMap (InternalLink.mainProjs r)
            waitsOn := [(lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegions) r).getD 0]
            edgeOutTys := []
            noPureShr := (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) },
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr_reg, ?_⟩), ?_⟩
        · rw [show fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.true from hni]
          simp only [↓reduceIte]
          exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
        · simp [hm]
      · refine ⟨{
            absId := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
            regions := [r]
            vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals
            projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++ (links r).flatMap (InternalLink.mainProjs r)
            edgeOutTys := (fd_sym.nestedInnerRegions.filter (fun r_in =>
              (fd_sym.outerRegionsOfInner r_in).contains r)).filterMap fun r_in =>
                (lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegions) r_in).map fun id_pipe => (id_pipe, [])
            noPureShr := (fd_sym.hasNonStaticMutSignature || !fd_sym.isPureShrCallee) },
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr_reg, ?_⟩), ?_⟩
        · rw [show fd.toSymbolicFunDecl.nestedInnerRegions.contains r = Bool.false from Bool.eq_false_iff.mpr hni]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.mem_singleton.mpr rfl
        · simp [hm]
  have hmap_ids_eq : ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = A_sig_main.map RegionAbs.absId := by
    rw [hΩ₀, FunDecl.initSymState_abs, hA_in,
      filter_not_isStatic_append_mkStaticOutAbs _ _ (filter_not_isStatic_buildNestedAbsList hnoStaticReg)]
    exact buildNestedAbsList_map_absId_eq
  have hstatic_not_main : staticId ∉ A_sig_main.map RegionAbs.absId := by
    intro hm
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact hstaticDisj (hBid ▸ buildNestedAbsList_absId_mem
      (pipeChildTys := fun _ => []) (outerEdgeTys := fun _ _ => [])
      (noPureShr := fd.toSymbolicFunDecl.hasNonStaticMutSignature || !fd.toSymbolicFunDecl.isPureShrCallee)
      hlenAbs hlenPipe hnodupAll hnodupReg hnd_nest hB)
  have hwaits_disj_sig : ∀ C ∈ A_sig_main, staticId ∉ C.waitsOn := by
    intro C hC hmem_w
    dsimp only [A_sig_main, buildNestedAbsList] at hC
    obtain ⟨r', _, hmem'⟩ := List.mem_flatMap.mp hC
    split at hmem'
    · rename_i hni'
      rcases List.mem_cons.mp hmem' with rfl | hmem2
      · obtain ⟨_, _, hlk⟩ := List.mem_filterMap.mp hmem_w
        exact hstaticDisj (List.mem_append_left _ (List.of_mem_zip (lookupRegionAbsId?_eq_some_mem_zip hlk)).1)
      · rcases List.mem_cons.mp hmem2 with rfl | hnil
        · obtain ⟨id_p', hm_p', hl_p'⟩ := lookupRegionAbsId?_mem hlenPipe hnd_nest (List.contains_iff_mem.mp hni')
          rw [hl_p', Option.getD_some] at hmem_w
          exact hstaticDisj (List.mem_append_right _ ((List.mem_singleton.mp hmem_w) ▸ hm_p'))
        · cases hnil
    · rcases List.mem_cons.mp hmem' with rfl | hnil
      · cases hmem_w
      · cases hnil
  iintro Hframe Hwp_ret
  imod (hstateRel hsub hsrel hrwf hctx) $$ Hframe Hwp_ret with
    ⟨%ρ₁, %ctx₁, %⟨hrwf₁, hctx₁⟩, Hframe₁, Hwp₁⟩
  imod (finalSym_nested_env_ret_extract_safe (_paramVals := paramVals) hnodupVars hfinal hret' hA_ret_mem
    hb.symBs_ext_nodup hb_len hl_loc_len hrwf₁) $$ Hframe₁ with
    ⟨%bvs, %v_ret_llbc, %hv_ret, %L, %S, %S_sym, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool,
      %edges, %shrRets, %muts_ret, %shrs_ret, %symBs_ret, %nestedSymBs_ret,
      %⟨hbvs_fst, hsym_ctx, hret_b, hls_pool_nd, hls_pool_cov, hreq_le, hshr_out_sum,
        hL_agree, hS_agree, hedges_wf, hfrac_out_cov, hret_cond, hret_pmut, hret_pshr, hdag, hprojs_shr⟩,
      Hbvs, Hret_pt, Hraw_ret, Hpool, Habs⟩
  have hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_i.ρ ≠ staticRegion → e_r.ℓ_ret ≠ e_i.ℓ_ext := by
    intro e_r her e_i hei hne_i heq
    have hncls := (hshr_out_sum e_i.ℓ_ext e_i.q.toShrFrac
      (shrExtFullFold_apply_uniq_ns hb.shrs_ext_nodup e_i hei hne_i)).2.1
    obtain ⟨A_r, hA_m, hw_m⟩ := hA_ret_mem e_r.ρ e_r.ℓ_ret e_r.v_in
      ((hret_b.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩))
    have hcls : (fd_sym.finalSymState v_out A_sig).containsLoanShr e_r.ℓ_ret :=
      .inr ⟨A_r, by rw [FunDecl.finalSymState_abs]; exact hA_m, by
        dsimp only [RegionAbs.containsLoanShr]
        exact List.any_eq_true.mpr ⟨_, hw_m, by simp [Val.containsLoanShr]⟩⟩
    exact hncls (heq ▸ hcls)
  have hfold_main : foldAbsFrac A_sig fracsAbsOut = foldAbsFrac A_sig_main fracsAbsOut := by
    rw [hA_sig_eq]
    refine foldAbsFrac_append_mkStaticOutAbs fun B hB ℓ => ?_
    have hdom := hfrac_out_cov B (hA_sig_eq ▸ List.mem_append_right _ hB) ℓ
    rw [containsTopBorrowShrRes_false_of_staticWF
      (mkStaticOutAbs_staticWF (hret'.staticRegion_spec hretShape).2.2 B hB).2] at hdom
    cases h : fracsAbsOut B.absId ℓ <;> simp_all
  have hreq_le_main : ∀ ℓ A, A ∈ A_sig_main → A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig_main fracsAbsOut ℓ))) := by
    intro ℓ A hA hc
    rw [← hfold_main]
    exact hreq_le ℓ A (hA_sig_eq ▸ List.mem_append_left _ hA) hc
  have hshr_out_sum_main : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig_main fracsAbsOut ℓ)) = some q := by
    intro ℓ q hq
    rw [← hfold_main]
    exact (hshr_out_sum ℓ q hq).2.2
  have hedges_wf_main : HandoffEdgesWF (fd.toSymbolicFunDecl.finalSymState v_out A_sig_main) edges :=
    handoffEdgesWF_drop_mkStaticOutAbs hwaits_disj_sig (hA_sig_eq ▸ hedges_wf)
  have hdag_main := consumers_wf_drop_mkStaticOutAbs (hA_sig_eq ▸ hdag)
  have hA_own_eq : OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
      (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) =
    OwnAbsListNested γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut
      (A_sig_main ++ mkStaticOutAbs staticId (A_out_ret_main staticRegion).1)
      (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) :=
    hA_sig_eq ▸ rfl
  irevert Habs; rw [hA_own_eq]; iintro Habs
  ihave Habs_main := ownAbsListNested_drop_mkStaticOutAbs A_sig_main staticId (A_out_ret_main staticRegion).1 $$ Habs
  have hret_sz_eq : fd_sym.retTy.sizeof = fd.decl.retTy.sizeof := by
    dsimp only [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl]
    have h1 := sizeof_toLLBCTy (toSymbolicTy fd.decl.retTy)
    rw [toLLBCTy_toSymbolicTy_eq_ns fd.decl.retTy] at h1
    exact h1.symm
  iapply (LLBC.Iris.lwp_callWrap_llbc_ret bvs hbvs_fst hret_b.ty_match.hasOuterLoan_false
    (hret_b.ty_match.sizeof_eq.trans hret_sz_eq)) $$ Hbvs Hret_pt
  iintro !> %vs_ret %hlen_vs_ret Hown_ret
  icases (muts_ret_nodup_of_ownVal (nodup_static_cons_regions hnodupReg hnoStaticReg)
    hret' (regionsStaticWF_ret_allRegions hwf_reg) hret_b) $$ [Hown_ret] with
    ⟨Hown_ret, %hnd_mut_ret⟩
  · isplitl []; · ipureintro; exact hret_b.ty_match.isLLBC
    · iexact Hown_ret
  icases (mkNested_regions_extract hlen_llbcs htm_args hne hlenAbs hlenPipe hnodupAll
    hlinksValid hlinkTys (A_sig := A_sig_main) rfl hnodupReg hwf_reg hws2 hb hA_ext_pipe_eq hmut_pl_nodup
    hpmut_ext hpshr_ext hsym_ctx hret' hret_b hls_pool_nd hls_pool_cov hreq_le_main hshr_out_sum_main hdisj_ri hL_agree
    hS_agree hedges_wf_main
    (fun A hA => hfrac_out_cov A (hA_sig_eq ▸ List.mem_append_left _ hA))
    hret_pmut hret_pshr hdag_main hpure
    hlinks_outer_nil houter_subsingleton hlinks_clean hlinksOrder
    (fun A hA => hprojs_shr A (hA_sig_eq ▸ List.mem_append_left _ hA))
    (hctx_univ ctx₁ _ hctx₁).hresLoan_indep hnd_mut_ret) $$
    [Habs_main Hpool] with ⟨%backs, %⟨hlen_b, hlook_b, hlen_adapt⟩, Hconcs⟩
  · isplitl [Habs_main]; · iexact Habs_main
    · iexact Hpool
  have hhasMut : fd_sym.hasNonStaticMutSignature = Bool.true :=
    hasNonStaticMutSignature_true_of_nestedInner_ne_nil fd_sym hne hparamShapeAll hretShape
  have hlook_b_orig : lookupBacksITree ρ₁ ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) = some backs := by
    rwa [hmap_ids_eq]
  have hwp_eq := wpWithFail_finalContNestedITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
    E i.Φ_fail fd.toSymbolicFunDecl ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId)
    (fd.toSymbolicFunDecl.finalSymState v_out A_sig) ρ₁ hret_cond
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
  let backs_adapt := adaptFinalBacksNested fd_sym (fd.toSymbolicFunDecl.finalSymState v_out A_sig)
    ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) backs
  have hbacks_adapt_eq : backs_adapt =
      adaptFinalBacksNested fd_sym (fd.toSymbolicFunDecl.finalSymState v_out A_sig_main)
        (A_sig_main.map RegionAbs.absId) backs := by
    dsimp only [backs_adapt]
    rw [hmap_ids_eq, hA_sig_eq]
    exact adaptFinalBacksNested_append_mkStaticOutAbs fd_sym v_out A_sig_main staticId
      (A_out_ret_main staticRegion).1 (A_sig_main.map RegionAbs.absId) hstatic_not_main backs
  have hnorm_len : (normalizeFinalBacksNested fd_sym backs_adapt).length = backs.length := by
    dsimp only [normalizeFinalBacksNested]
    split
    next h =>
      rw [List.length_map, List.length_zip, ← h, Nat.min_self]
      rw [hbacks_adapt_eq]; exact hlen_adapt
    next => rw [hbacks_adapt_eq]; exact hlen_adapt
  let resBor' : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
    match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
    | some m => ctx₁.resBor m.ℓ_ext v shr
    | none => iprop(emp)
  let resLoan' : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
    match fd_sym.retTy.hasShrBorrows with
    | Bool.false => retResLoanPullbackSpine ctx₁ L muts_ret
    | Bool.true => retResLoanPullback ctx₁ L muts_ret
  iexists v_ret_llbc, hv_ret, (normalizeFinalBacksNested fd_sym backs_adapt), shrRets, resBor', resLoan', _, _, _, _
  isplitl []
  · ipureintro
    refine ⟨hlen_vs_ret.trans hret_sz_eq.symm, hret_b.ty_match.isLLBC, hret_b.ty_match.hasOuterLoan_false,
      hret_b.ty_match.sizeof_eq, hret_b.ty_match, ?_, hret_b.shr_match, ?_, ?_, ?_⟩
    · rw [hnorm_len, hlen_b, hhasMut, hni_eq]
    · cases hret_b_sh : fd_sym.retTy.hasShrBorrows
      · dsimp only [resLoan']; rw [hret_b_sh]
        exact retResLoanPullbackSpine_indep (hctx_univ ctx₁ _ hctx₁).hresLoan_indep
      · dsimp only [resLoan']; rw [hret_b_sh]
        exact retResLoanPullback_indep (hctx_univ ctx₁ _ hctx₁).hresLoan_indep
    · intro ℓ v shr
      dsimp only [resBor']
      cases (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ) with
      | none => iintro _; isplitl [] <;> (ipureintro; trivial)
      | some m => exact (hctx_univ ctx₁ _ hctx₁).hresBor_dup m.ℓ_ext v shr
    · cases hret_b_sh : fd_sym.retTy.hasShrBorrows
      · dsimp only [resLoan']; rw [hret_b_sh]
        exact retResLoanPullbackSpine_dup (hctx_univ ctx₁ _ hctx₁).hresLoan_dup
      · dsimp only [resLoan']; rw [hret_b_sh]
        exact retResLoanPullback_dup (hctx_univ ctx₁ _ hctx₁).hresLoan_dup
  isplitl [Hown_ret]; · iexact Hown_ret
  isplitl [Hraw_ret]; · iexact Hraw_ret
  isplitl [HΨ]
  · rw [hhasMut]; simp only [↓reduceIte]; iexact HΨ
  · irevert Hconcs
    dsimp only [fd_sym, pipeInterpM, mainInterpM, outerInterpM]
    rw [show fd.toSymbolicFunDecl.hasNonStaticMutSignature = Bool.true from hhasMut, hni_eq, ← hbacks_adapt_eq]
    simp only [↓reduceIte, FunDecl.outerRegionsOfInner, outerRegionsOfInner, outerRegionsOfInnerTys, List.flatMap_map]
    iintro Hconcs
    iexact Hconcs

theorem concreteAbsInterpPipeG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₁ =
      @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₂)
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (r : RegionVar)
    (mutPendingLoans : List (LLBC.Loan × Ty))
    (outerWaiters : List (RegionVar × Nat))
    (mutPendingBorrows : List (LLBC.Loan × Ty))
    (remCount : Nat) (b_pipe : BackClosure Eff) (emitBack : Bool) :
    @ConcreteAbsInterpPipeG hlc GF _ Eff inst₁ γt E resBor resLoan remAbs outerChildEdge
      remAbsShr outerChildEdgeShr r mutPendingLoans outerWaiters mutPendingBorrows remCount b_pipe emitBack =
    @ConcreteAbsInterpPipeG hlc GF _ Eff inst₂ γt E resBor resLoan remAbs outerChildEdge
      remAbsShr outerChildEdgeShr r mutPendingLoans outerWaiters mutPendingBorrows remCount b_pipe emitBack := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  subst hm; rfl

theorem concreteAbsInterpMainNestedG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₁ =
      @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₂)
    (γt : LLBC.ThreadId) (E : CoPset)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (r : RegionVar)
    (mutLoans : List (LLBC.Loan × Ty))
    (projMutIn projShrIn : List (Ty × LLBC.Val))
    (remCount : Nat)
    (mutBorrowsOut : List (LLBC.Loan × Ty))
    (projMutOut projShrOut : List (Ty × LLBC.Val))
    (shrRets shrArgs : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (b_main : BackClosure Eff) (emitBack : Bool) :
    @ConcreteAbsInterpMainNestedG hlc GF _ Eff inst₁ γt E remAbs remAbsShr
      r mutLoans projMutIn projShrIn remCount mutBorrowsOut projMutOut projShrOut shrRets shrArgs b_main emitBack =
    @ConcreteAbsInterpMainNestedG hlc GF _ Eff inst₂ γt E remAbs remAbsShr
      r mutLoans projMutIn projShrIn remCount mutBorrowsOut projMutOut projShrOut shrRets shrArgs b_main emitBack := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  subst hm; rfl

theorem concreteAbsInterpOuterNestedG_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₁ =
      @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₂)
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
    (r : RegionVar) (waitingInners : List RegionVar)
    (mutLoans : List (LLBC.Loan × Ty))
    (projMutIn projShrIn : List (Ty × LLBC.Val))
    (mutBorrowsOut : List (LLBC.Loan × Ty))
    (projMutOut projShrOut : List (Ty × LLBC.Val))
    (shrRets shrArgs : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (childOutCount : Nat) (b_main : BackClosure Eff) (emitBack : Bool) :
    @ConcreteAbsInterpOuterNestedG hlc GF _ Eff inst₁ γt E resBor resLoan outerChildEdge outerChildEdgeShr
      r waitingInners mutLoans projMutIn projShrIn mutBorrowsOut projMutOut projShrOut shrRets shrArgs
      childOutCount b_main emitBack =
    @ConcreteAbsInterpOuterNestedG hlc GF _ Eff inst₂ γt E resBor resLoan outerChildEdge outerChildEdgeShr
      r waitingInners mutLoans projMutIn projShrIn mutBorrowsOut projMutOut projShrOut shrRets shrArgs
      childOutCount b_main emitBack := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  subst hm; rfl

theorem funSpecPreNested_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₁ =
      @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₂)
    (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    @funSpecPreNested hlc GF _ Eff inst₁ γt E prog fnEnv i =
    @funSpecPreNested hlc GF _ Eff inst₂ γt E prog fnEnv i := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  subst hm; rfl

theorem funSpecPreBodyNested_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₁ =
      @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₂)
    (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    @funSpecPreBodyNested hlc γt E GF _ Eff inst₁ prog fnEnv i =
    @funSpecPreBodyNested hlc γt E GF _ Eff inst₂ prog fnEnv i := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  subst hm; rfl

theorem funSpecPostNested_congr_mspecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₁ =
      @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₂)
    (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog}
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog) (w : PL.Iris.RtVal) :
    @funSpecPostNested hlc GF _ Eff inst₁ γt E prog i w =
    @funSpecPostNested hlc GF _ Eff inst₂ γt E prog i w := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  subst hm; rfl

theorem progFnSpecsNested_congr_mspecs {hlc : HasLC} {st : Iris.Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₁ =
      @LeanDev.ITree.Iris.HasMagicSpecs.mspecs hlc GF _ Eff inst₂)
    (γt : LLBC.ThreadId) (E : CoPset) {prog : Prog} (fnEnv : FnEnv Eff) :
    @ProgFnSpecsNested hlc GF _ Eff inst₁ γt st E prog fnEnv =
    @ProgFnSpecsNested hlc GF _ Eff inst₂ γt st E prog fnEnv := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  subst hm; rfl

theorem funSpecPreNested_eq_funSpecPre {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog)
    (hflat : i.fd.isStage1aFlatSig = Bool.true) :
    funSpecPreNested γt E fnEnv i =
      funSpecPre γt E fnEnv ⟨i.fnName, i.fd, i.hfd, i.arg_pls, i.arg_llbcs, i.arg_hvs,
        i.shrArgs, i.hlen_pls, i.Φ_fail, i.Ψ_itree⟩ := by
  dsimp only [funSpecPreNested, funSpecPre, funSpecPreBodyNested, funSpecPreBody]
  simp [hflat]

private theorem llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns :
    ∀ {τ : Ty}, τ.hasShrBorrows = Bool.false →
      ∀ (v : LLBC.Val) (hv : DataVal), llbcShrLeaves τ v hv = []
  | .pair τ₀ τ₁, h, v, hv => by
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [llbcShrLeaves,
      llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns h.1,
      llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns h.2]
  | .sum τ₀ τ₁, h, v, hv => by
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [llbcShrLeaves,
      llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns h.1,
      llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns h.2]
  | .ref _ _, h, _, _ => by simp [Ty.hasShrBorrows] at h
  | .refMut _ _, h, v, hv => by
    simp only [Ty.hasShrBorrows] at h
    cases v <;> cases hv <;> simp [llbcShrLeaves, Ty.hasRef_eq_false_of_hasShrBorrows_false h]
  | .bool, _, v, hv | .int, _, v, hv | .unit, _, v, hv | .rawPtr _, _, v, hv
  | .unsafeCell _, _, v, hv | .adt _, _, v, hv => by
    cases v <;> cases hv <;> rfl

private theorem llbcShrLeavesNested_eq_nil_of_hasShrBorrows_false :
    ∀ {τ : Ty}, τ.hasShrBorrows = Bool.false →
      ∀ (v : LLBC.Val) (hv : DataVal), llbcShrLeavesNested τ v hv = []
  | .pair τ₀ τ₁, h, v, hv => by
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [llbcShrLeavesNested,
      llbcShrLeavesNested_eq_nil_of_hasShrBorrows_false h.1,
      llbcShrLeavesNested_eq_nil_of_hasShrBorrows_false h.2]
  | .sum τ₀ τ₁, h, v, hv => by
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [llbcShrLeavesNested,
      llbcShrLeavesNested_eq_nil_of_hasShrBorrows_false h.1,
      llbcShrLeavesNested_eq_nil_of_hasShrBorrows_false h.2]
  | .ref _ _, h, _, _ => by simp [Ty.hasShrBorrows] at h
  | .refMut _ τ_in, h, v, hv => by
    simp only [Ty.hasShrBorrows] at h
    cases v with
    | borrowMut _ v_in =>
      dsimp only [llbcShrLeavesNested]
      by_cases hc : (τ_in.hasBorrows && τ_in.flatMut) = Bool.true
      · simp only [hc, ↓reduceIte]
        exact llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns h v_in hv
      · simp [hc]
    | _ => rfl
  | .bool, _, v, hv | .int, _, v, hv | .unit, _, v, hv | .rawPtr _, _, v, hv
  | .unsafeCell _, _, v, hv | .adt _, _, v, hv => by
    cases v <;> cases hv <;> rfl

private theorem shrArgs_nil_of_shrTokMatch_hasShrBorrows_false
    {params : List (Var × Ty)} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hno : params.any (fun p => p.2.hasShrBorrows) = Bool.false)
    (hsm : ShrTokMatch shrArgs
      ((params.zip (arg_llbcs.zip arg_hvs)).flatMap fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2)) :
    shrArgs = [] := by
  have hnil : ((params.zip (arg_llbcs.zip arg_hvs)).flatMap
      fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro q hq
    have hq1 : q.1 ∈ params := (List.of_mem_zip hq).1
    have hf : q.1.2.hasShrBorrows = Bool.false := by
      have ha := List.any_eq_false.mp hno q.1 hq1
      exact Bool.eq_false_iff.mpr ha
    exact llbcShrLeavesNested_eq_nil_of_hasShrBorrows_false hf q.2.1 q.2.2
  rw [hnil] at hsm
  exact ShrTokMatch.nil_iff.mp hsm

private theorem funSpecPreBodyNested_extract_shrArgs_nil_flat {hlc : HasLC} {γt : LLBC.ThreadId}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fnEnv : FnEnv Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (_hne_empty : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.true)
    (hno : i.fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false) :
    funSpecPreBodyNested γt E fnEnv i ⊢ funSpecPreBodyNested γt E fnEnv i ∗ ⌜i.shrArgs = []⌝ := by
  dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem, %⟨hfn, hll, hlh, hws, htm, hsm⟩, Hown, Hshr, Hwp⟩
  have hnil_args : i.shrArgs = [] := by
    have hnil_flat : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      have hf : q.1.2.hasShrBorrows = Bool.false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hno q.1 (List.of_mem_zip hq).1)
      exact llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns hf q.2.1 q.2.2
    have hnil_nest : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      have hf : q.1.2.hasShrBorrows = Bool.false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hno q.1 (List.of_mem_zip hq).1)
      exact llbcShrLeavesNested_eq_nil_of_hasShrBorrows_false hf q.2.1 q.2.2
    have hnil_dag : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeavesDag q.1.2 q.2.1 q.2.2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      have hf : q.1.2.hasShrBorrows = Bool.false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hno q.1 (List.of_mem_zip hq).1)
      rw [llbcShrLeavesDag_eq_llbcShrLeaves]
      exact llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns hf q.2.1 q.2.2
    have hnil : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap fun q =>
        (if i.fd.isStage1aFlatSig then llbcShrLeaves
          else if i.fd.isStage1bNested2Sig then llbcShrLeavesNested
          else llbcShrLeavesDag) q.1.2 q.2.1 q.2.2) = [] := by
      by_cases h1 : i.fd.isStage1aFlatSig = Bool.true
      · simpa [h1] using hnil_flat
      · by_cases h2 : i.fd.isStage1bNested2Sig = Bool.true
        · simpa [h1, h2] using hnil_nest
        · simpa [h1, h2] using hnil_dag
    rw [hnil] at hsm
    cases h_shr : i.shrArgs with
    | nil => rfl
    | cons _ _ => rw [h_shr, ShrTokMatch.nil_iff] at hsm; cases hsm
  isplitl [Hown Hshr Hwp]
  · iexists f_sem
    isplitl []; · ipureintro; exact ⟨hfn, hll, hlh, hws, htm, hsm⟩
    isplitl [Hown]; · iexact Hown
    isplitl [Hshr]; · iexact Hshr
    · iexact Hwp
  · ipureintro; exact hnil_args

private theorem funSpecPreBodyNested_extract_nested {hlc : HasLC} {γt : LLBC.ThreadId}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fnEnv : FnEnv Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hflat_f : i.fd.isStage1aFlatSig = Bool.false)
    (hisN2 : i.fd.isStage1bNested2Sig = Bool.true) :
    funSpecPreBodyNested γt E fnEnv i ⊢
      funSpecPreBodyNested γt E fnEnv i ∗
        ⌜i.arg_llbcs.length = i.fd.params.length ∧
          List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
          (i.fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false → i.shrArgs = []) ∧
          ((i.fd.params.zip i.arg_llbcs).flatMap
            fun q => llbcLoansAll (staticRegion :: i.fd.regions) q.1.2 q.2).Nodup⌝ := by
  dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem, %⟨hfn, hll, hlh, hws, htm_raw, hsm_raw⟩, Hown, Hshr, Hwp⟩
  have htm : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      i.fd.params (i.arg_llbcs.zip i.arg_hvs) := by
    simpa [hflat_f, hisN2] using htm_raw
  have hshr_nil : i.fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false → i.shrArgs = [] := by
    intro hno
    have hsm : ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2) := by
      simpa [hflat_f, hisN2] using hsm_raw
    exact shrArgs_nil_of_shrTokMatch_hasShrBorrows_false hno hsm
  icases llbcLoansAll_nodup_of_ownVal (R := staticRegion :: i.fd.regions) i.hlen_pls hll htm $$ Hown with ⟨Hown, %hnd⟩
  isplitl [Hown Hshr Hwp]
  · iexists f_sem
    isplitl []; · ipureintro; exact ⟨hfn, hll, hlh, hws, htm_raw, hsm_raw⟩
    isplitl [Hown]; · iexact Hown
    isplitl [Hshr]; · iexact Hshr
    · iexact Hwp
  · ipureintro; exact ⟨hll, htm, hshr_nil, hnd⟩

private theorem funSpecPreBodyNested_extract_len_llbcs {hlc : HasLC} {γt : LLBC.ThreadId}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fnEnv : FnEnv Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog} :
    funSpecPreBodyNested γt E fnEnv i ⊢
      funSpecPreBodyNested γt E fnEnv i ∗ ⌜i.arg_llbcs.length = i.fd.params.length⌝ := by
  dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem, %⟨hfn, hll, hlh, hws, htm, hsm⟩, Hown, Hshr, Hwp⟩
  isplitl [Hown Hshr Hwp]
  · iexists f_sem
    isplitl []; · ipureintro; exact ⟨hfn, hll, hlh, hws, htm, hsm⟩
    isplitl [Hown]; · iexact Hown
    isplitl [Hshr]; · iexact Hshr
    · iexact Hwp
  · ipureintro; exact hll

/-- DAG statement-soundness interface dropping the whole-program `wellShapedNested2Sig` requirement
    so flat callers (`BorrowChecksSem`) can invoke general-DAG callees in mixed programs. -/
def StmtNestedInvPropDag {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxInv : NestedResCtx GF → State → Prop) (prog : Prog) : Prop :=
  ∀ {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {R : Type} {fnEnv : FnEnv Eff}
    {bMap : Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_sym_ext : SymCtx} {ctx : NestedResCtx GF},
    ↑LLBC.Iris.syncN ⊆ E →
    (∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup) →
    EnvMatchesBMap bMap env →
    ∀ {Ω : State} {s : Stmt}
      {S : List (Outcome × State)} {K : List (ContITree Eff R)} {e : ContITree Eff R},
      SymEvalStmtITree prog fnEnv Ω s S K e →
      ⊢ StmtNestedInvGoal CtxInv (γt := γt) (st := st) (E := E) (GF := GF)
        prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ctx Ω s S K e

/-- Generic Stage 1b soundness for flat/non-nested functions (`nestedInnerRegions = []`)
    parameterized by an invariant `CtxInv` on `NestedResCtx GF`, using `initSym_mk_entry_nested_sound`,
    `StmtNestedInvPropDag`, and `finalSym_mk_exit_to_funSpecPostNested`. -/
theorem fn_body_sound_sym_flat_in_nested_gen {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {CtxInv : NestedResCtx GF → State → Prop}
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    (hstmt : StmtNestedInvPropDag (GF := GF) Eff CtxInv prog)
    (hctx_init : ∀ {ctx : NestedResCtx GF} {Ω : State},
      UniversalNestedCtxWF ctx →
      ctx.remAbs = (fun _ _ _ => iprop(emp)) →
      ctx.remAbsShr = (fun _ _ => iprop(emp)) →
      ctx.edgeChildTys = (fun _ _ => []) →
      ctx.loanChildSlot? = (fun _ => none) → CtxInv ctx Ω)
    {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hbc : BorrowChecksSem prog fnEnv (toSymbolicFunDecl fd) f_sem)
    (hpure_or_noshr : (toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
         localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
         ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
           ((PL.compileFunDecl fd).params.zip paramBlocks ++
             ((PL.compileFunDecl fd).retVar, retBlock) ::
               ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x⌝ -∗
        (retBlock ↦sz fd.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice List.replicate fd.retTy.sizeof PL.Cell.bot) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd).locals.map fun p => List.replicate p.2 PL.Cell.bot)) -∗
        LLBC.Iris.LWP γt
          (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body))
          st E (funSpecPostNested γt E i) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen_SK,
    hwf_reg, hsem_eq, hexit, _⟩ := hbc
  let fd_sym := toSymbolicFunDecl fd
  have hregs_p_ns : ∀ p ∈ fd_sym.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_sym.regions :=
    FunDecl.regionsStaticWF_params_nonStaticRegions hwf_reg
  have hnodupVars : (fd_sym.retVar ::
      (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup :=
    InitSym.nodup_vars hinit
  have hnodupReg : fd_sym.regions.Nodup := by
    have h1 := hregs_prog i.fnName i.fd i.hfd
    rwa [hi_fd] at h1
  iintro #Hspecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock %⟨hb_len, hl_loc_len, henv⟩ Hret_sz Hret_sl Hblks
  icases funSpecPreBodyNested_extract_len_llbcs $$ Hpre with ⟨Hpre, %hll_i⟩
  have hlen_llbcs : fd_sym.params.length = i.arg_llbcs.length := by
    dsimp only [fd_sym]; rw [← hi_fd, hll_i]
  have hb_len_f : paramBlocks.length = fd.params.length := by
    rw [hb_len, i.hlen_pls, hi_fd]; simp [toSymbolicFunDecl]
  have hl_loc_len_f : localBlocks'.length = fd.locals.length := by
    rw [hl_loc_len]; simp [PL.compileFunDecl]
  have hni_eq : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy = [] := by
    rw [nestedInnerRegionsOf_eq]; exact hnested
  have hni_empty : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.true := by
    rw [hi_fd, hni_eq]; rfl
  iapply LLBC.Iris.LUpd_lwp
  rcases hpure_or_noshr with hno | hpure
  · have hno_i : i.fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false := by rwa [hi_fd]
    icases funSpecPreBodyNested_extract_shrArgs_nil_flat hni_empty hno_i $$ Hpre with ⟨Hpre, %hshr_nil⟩
    have hshr_pure : (fd_sym.params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
        LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true := .inl ⟨hno, hshr_nil⟩
    imod (initSym_mk_entry_nested_sound hi_fd hfind_sem hinit hnested
      hregs_p_ns hsem_eq hb_len hl_loc_len henv) $$ Hpre Hret_sz Hret_sl Hblks with
      ⟨%muts, %paramShrs, %syms, %symBs, %A_out, %ρ₀,
        %⟨hb, hdisjExt, _, hpmut_ext, hpshr_ext, henv_bmap, hrwf₀⟩,
        Hframe₀, Hwp₀⟩
    iapply LLBC.Iris.LUpd_intro
    let ctx₀ : NestedResCtx GF := {}
    have hctx₀ : CtxInv ctx₀ Ω₀ := hctx_init UniversalNestedCtxWF.empty rfl rfl rfl rfl
    have hbody_eq : PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body =
        LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body) := by
      dsimp only [fd_sym, toSymbolicFunDecl]
      rw [ofSymbolicStmt_toSymbolicStmt fd.body]; rfl
    rw [hbody_eq]
    rw [← show (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof).fillItem
        (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) =
        PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) from rfl]
    iapply (LLBC.Iris.lwp_bind_fillItem (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof))
    iapply (LLBC.Iris.lwp_mono (Φ := BranchNestedInvPost CtxInv γt E
        (entryBMap fd_sym paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) (initExtSymCtx symBs)
        S K i.Φ_fail i.Ψ_itree)
      (fun w => by
        dsimp only [PL.Iris.EctxItem.fillItem]
        exact finalSym_mk_exit_to_funSpecPostNested hsub hstateRel hi_fd
          hlen_llbcs hinit hnested
          hnodupVars hnodupReg hwf_reg hb hpmut_ext hpshr_ext hdisjExt hb_len_f hl_loc_len_f hlen_SK hexit hshr_pure w))
    have Hstmt := hstmt (γt := γt) (st := st) (qTargets := shrExtFullFold paramShrs.flatten)
      (L_ext := initLoanExt muts paramShrs.flatten) (S_ext := initShrExt paramShrs.flatten)
      (S_sym_ext := initExtSymCtx symBs) (ctx := ctx₀)
      hsub hregs_prog henv_bmap heval
    dsimp only [StmtNestedInvGoal] at Hstmt
    iapply Hstmt $$ [] %ρ₀ %i.Φ_fail %i.Ψ_itree %⟨hrwf₀, hctx₀⟩ Hframe₀ Hwp₀
    · iexact Hspecs
  · have hshr_pure : (fd_sym.params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
        LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true := .inr hpure
    imod (initSym_mk_entry_nested_sound hi_fd hfind_sem hinit hnested
      hregs_p_ns hsem_eq hb_len hl_loc_len henv) $$ Hpre Hret_sz Hret_sl Hblks with
      ⟨%muts, %paramShrs, %syms, %symBs, %A_out, %ρ₀,
        %⟨hb, hdisjExt, _, hpmut_ext, hpshr_ext, henv_bmap, hrwf₀⟩,
        Hframe₀, Hwp₀⟩
    iapply LLBC.Iris.LUpd_intro
    let ctx₀ : NestedResCtx GF := {}
    have hctx₀ : CtxInv ctx₀ Ω₀ := hctx_init UniversalNestedCtxWF.empty rfl rfl rfl rfl
    have hbody_eq : PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body =
        LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body) := by
      dsimp only [fd_sym, toSymbolicFunDecl]
      rw [ofSymbolicStmt_toSymbolicStmt fd.body]; rfl
    rw [hbody_eq]
    rw [← show (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof).fillItem
        (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) =
        PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) from rfl]
    iapply (LLBC.Iris.lwp_bind_fillItem (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof))
    iapply (LLBC.Iris.lwp_mono (Φ := BranchNestedInvPost CtxInv γt E
        (entryBMap fd_sym paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) (initExtSymCtx symBs)
        S K i.Φ_fail i.Ψ_itree)
      (fun w => by
        dsimp only [PL.Iris.EctxItem.fillItem]
        exact finalSym_mk_exit_to_funSpecPostNested hsub hstateRel hi_fd
          hlen_llbcs hinit hnested
          hnodupVars hnodupReg hwf_reg hb hpmut_ext hpshr_ext hdisjExt hb_len_f hl_loc_len_f hlen_SK hexit hshr_pure w))
    have Hstmt := hstmt (γt := γt) (st := st) (qTargets := shrExtFullFold paramShrs.flatten)
      (L_ext := initLoanExt muts paramShrs.flatten) (S_ext := initShrExt paramShrs.flatten)
      (S_sym_ext := initExtSymCtx symBs) (ctx := ctx₀)
      hsub hregs_prog henv_bmap heval
    dsimp only [StmtNestedInvGoal] at Hstmt
    iapply Hstmt $$ [] %ρ₀ %i.Φ_fail %i.Ψ_itree %⟨hrwf₀, hctx₀⟩ Hframe₀ Hwp₀
    · iexact Hspecs

private theorem initExtern_vals_mem_allRegions_ns {Ω : State} {τ : Ty}
    {A : RegionVar → List Val × List AbsProj}
    (h : InitExtern Ω τ A) {r : RegionVar} {w : Val} (hw : w ∈ (A r).1) :
    r ∈ τ.allRegions := by
  induction h with
  | symbolic _ => simp at hw
  | pair _ _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact List.mem_append_left _ (ih₀ hw₀)
    · exact List.mem_append_right _ (ih₁ hw₁)
  | @shared ρ τ' _ _ _ | @sharedOpaque ρ τ' _ _ _ _ | @«mut» ρ τ' _ _ _ =>
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      rename_i h; rw [beq_iff_eq.mp h]; exact List.mem_cons_self
    · simp at hw
  | @sharedUnfold ρ τ' _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · by_cases hr : r == ρ
      · rw [beq_iff_eq.mp hr]; exact List.mem_cons_self
      · simp [hr] at hw₀
    · exact List.mem_cons_of_mem _ (ih hw₁)
  | symProj _ _ _ _ =>
    dsimp only at hw; split at hw <;> simp at hw

private theorem initExternNested_vals_mem_allRegions_ns {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNested Ω τ A_main A_pipe) {r : RegionVar} {w : Val} (hw : w ∈ (A_main r).1) :
    r ∈ τ.allRegions := by
  induction h with
  | base h0 => exact initExtern_vals_mem_allRegions_ns h0 hw
  | pair h₀ h₁ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact List.mem_append_left _ (ih₀ hw₀)
    · exact List.mem_append_right _ (ih₁ hw₁)
  | @refMutNested ρ' τ_in _ _ _ _ _ _ _ _ =>
    dsimp only at hw; split at hw
    · simp only [List.mem_singleton] at hw; subst hw
      rename_i h; rw [beq_iff_eq.mp h]; exact List.mem_cons_self
    · simp at hw

private theorem initExternNestedList_vals_mem_allRegions_ns {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNestedList Ω τs A_main A_pipe) {r : RegionVar} {w : Val} (hw : w ∈ (A_main r).1) :
    ∃ τ ∈ τs, r ∈ τ.allRegions := by
  induction h with
  | nil => simp at hw
  | cons hh _ _ _ ih =>
    rcases List.mem_append.mp hw with hw₀ | hw₁
    · exact ⟨_, List.mem_cons_self, initExternNested_vals_mem_allRegions_ns hh hw₀⟩
    · obtain ⟨τ, hτ, hr⟩ := ih hw₁; exact ⟨τ, .tail _ hτ, hr⟩

/-- Generic Stage 1b soundness for nested functions (`nestedInnerRegions ≠ []`)
    parameterized by `CtxInv : NestedResCtx GF → State → Prop`, using `initSym_mkNested_entry_sound`,
    `llbcLoansAll_nodup_of_ownVal` / `muts_ℓ_pl_nodup_of_llbcLoansAll_nodup`, `StmtNestedInvPropDag`,
    and `finalSym_mkNested_exit_to_funSpecPostNested`. -/
theorem fn_body_sound_sym_nested_gen {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {CtxInv : NestedResCtx GF → State → Prop}
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    (hstmt : StmtNestedInvPropDag (GF := GF) Eff CtxInv prog)
    (hctx_univ : ∀ ctx Ω, CtxInv ctx Ω → UniversalNestedCtxWF ctx)
    (hctx_init : ∀ {ctx : NestedResCtx GF} {Ω : State},
      UniversalNestedCtxWF ctx →
      ctx.remAbs = (fun _ _ _ => iprop(emp)) →
      ctx.remAbsShr = (fun _ _ => iprop(emp)) →
      ctx.edgeChildTys = (fun _ _ => []) →
      ctx.loanChildSlot? = (fun _ => none) → CtxInv ctx Ω)
    {fnEnv : FnEnv Eff} {fd : SafeFunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hbc : BorrowChecksSemNested prog fnEnv fd.toSymbolicFunDecl f_sem)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
         localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length ∧
         ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
           ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
             ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
               ((PL.compileFunDecl fd.decl).locals.map Prod.fst).zip localBlocks') x⌝ -∗
        (retBlock ↦sz fd.decl.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice List.replicate fd.decl.retTy.sizeof PL.Cell.bot) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd.decl).locals.map fun p => List.replicate p.2 PL.Cell.bot)) -∗
        LLBC.Iris.LWP γt
          (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body))
          st E (funSpecPostNested γt E i) := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen_SK,
    hwf_reg, hsem_eq, hexit⟩ := hbc
  let fd_sym := fd.toSymbolicFunDecl
  have hregs_p_ns : ∀ p ∈ fd_sym.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_sym.regions :=
    FunDecl.regionsStaticWF_params_nonStaticRegions hwf_reg
  have hnodupVars : (fd_sym.retVar ::
      (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup :=
    InitSym.nodup_vars hinit
  have hnodupReg : fd_sym.regions.Nodup := by
    have h1 := hregs_prog i.fnName i.fd i.hfd
    rwa [hi_fd] at h1
  cases hinit with
  | mk _ _ _ _ _ _ _ _ _ hnested _ _ _ _ _ => exact absurd hnested hne
  | mkNested hnested_i hself hlenAbs hlenPipe_i hnodupAll_i hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars_s hnodupReg_s hws2_s houtlives_s hstaticDisj_i hnoStaticReg_i hparamShape_i =>
    rename_i pipeIds_i A_out_params P_ext P_out_params A_in staticId_i
    have hws2 : wellShapedNested2Sig fd_sym.regions (fd_sym.params.map Prod.snd)
        fd_sym.retTy = Bool.true := hws2_s
    let Ω₀_s := fd_sym.initSymState paramVals A_in
    have hΩ₀ : Ω₀_s = fd_sym.initSymState paramVals A_in := rfl
    iintro #Hspecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock %⟨hb_len, hl_loc_len, henv⟩ Hret_sz Hret_sl Hblks
    have hb_len_f : paramBlocks.length = fd.decl.params.length := by
      rw [hb_len, i.hlen_pls, hi_fd]; simp [SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl]
    have hl_loc_len_f : localBlocks'.length = fd.decl.locals.length := by
      rw [hl_loc_len]; simp [PL.compileFunDecl]
    have hni_eq : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy =
        fd_sym.nestedInnerRegions :=
      nestedInnerRegionsOf_eq fd_sym.regions fd_sym.params fd_sym.retTy
    have hni_ne : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.false := by
      rw [hi_fd, hni_eq]; exact List.isEmpty_eq_false_iff.mpr hne
    have hisN2_i : i.fd.isStage1bNested2Sig = Bool.true := by
      rw [hi_fd]
      exact isStage1bNested2Sig_of_ws2_outlives_empty _ (by rw [← hi_fd]; exact hni_ne) hws2 houtlives_s
    have hflat_i : i.fd.isStage1aFlatSig = Bool.false :=
      FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hisN2_i
    icases funSpecPreBodyNested_extract_nested hflat_i hisN2_i $$ Hpre with
      ⟨Hpre, %⟨hll_i, htm_i, hshr_nil_i, hnd_all_i⟩⟩
    have hlen_llbcs : fd_sym.params.length = i.arg_llbcs.length := by
      dsimp only [fd_sym]; rw [← hi_fd, hll_i]
    have htm' : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        fd_sym.params (i.arg_llbcs.zip i.arg_hvs) := by
      dsimp only [fd_sym]; rwa [← hi_fd]
    have hnd_all_loans : ((fd_sym.params.zip i.arg_llbcs).flatMap
        fun q => llbcLoansAll (staticRegion :: fd_sym.regions) q.1.2 q.2).Nodup := by
      dsimp only [fd_sym]; rwa [← hi_fd]
    have hsem_eq' : ∀ args : EraseTuple (fd_sym.params.map Prod.snd),
        f_sem (toDataTuple (fd_sym.params.map Prod.snd) args) =
          initSymWrapITree fd_sym (A_in.map RegionAbs.absId) paramVals A_in e_body
            (toDataTuple (fd_sym.params.map Prod.snd) args) := by
      intro args
      have h1 := hsem_eq args
      rwa [FunDecl.initSymState_abs] at h1
    iapply LLBC.Iris.LUpd_lwp
    imod (initSym_mkNested_entry_sound hi_fd hfind_sem hne hself hlenAbs hlenPipe_i hnodupAll_i
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars_s hnodupReg_s hws2 houtlives_s
      hstaticDisj_i hnoStaticReg_i hparamShape_i hregs_p_ns
      hsem_eq' hb_len hl_loc_len henv) $$ Hpre Hret_sz Hret_sl Hblks with
      ⟨%muts, %paramShrs, %syms, %symBs, %ctx₀, %ρ₀,
        %⟨hb, _, _, hpmut_ext, hpshr_ext, henv_bmap, hrwf₀, hctx₀_rem, hctx₀_remShr, hctx₀_ct, hctx₀_lcs, hctx₀_wf⟩,
        Hframe₀, Hwp₀⟩
    iapply LLBC.Iris.LUpd_intro
    have hmut_regs : ∀ m ∈ muts, m.ρ ∈ staticRegion :: fd_sym.regions := fun m hm => by
      have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
      obtain ⟨τ, hτ, hr⟩ := initExternNestedList_vals_mem_allRegions_ns hext hme
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      exact regionsStaticWF_params_allRegions hwf_reg p hp m.ρ hr
    have hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup :=
      muts_ℓ_pl_nodup_of_llbcLoansAll_nodup (nodup_static_cons_regions hnodupReg hnoStaticReg_i)
        hnd_all_loans hb.mut_llbc hmut_regs
    have hctx₀ : CtxInv ctx₀ Ω₀_s := hctx_init hctx₀_wf hctx₀_rem hctx₀_remShr hctx₀_ct hctx₀_lcs
    have hbody_eq : PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body =
        LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body) := by
      dsimp only [fd_sym, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl]
      rw [ofSymbolicStmt_toSymbolicStmt fd.decl.body]; rfl
    rw [hbody_eq]
    rw [← show (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof).fillItem
        (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) =
        PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
          (LLBC.Iris.toRuntimeStmt calleeEnv (ofSymbolicStmt fd_sym.body)) from rfl]
    iapply (LLBC.Iris.lwp_bind_fillItem (PL.Iris.EctxItem.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof))
    iapply (LLBC.Iris.lwp_mono (Φ := BranchNestedInvPost CtxInv γt E
        (entryBMap fd_sym paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten)
        (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten) (initExtSymCtx symBs)
        S K i.Φ_fail i.Ψ_itree))
    · intro w
      dsimp only [PL.Iris.EctxItem.fillItem, BranchNestedInvPost]
      iintro Hbr
      icases Hbr with (⟨%hw, Habort⟩ | ⟨%idx, %hi, %hk, %ρ', %ctx', %⟨hw_eq, hrwf', hctx'⟩, Hfr, Hwp⟩)
      · subst hw
        iapply LLBC.Iris.lwp_callWrap_abort
        iintro !>
        dsimp only [funSpecPostNested]
        imodintro
        iexact Habort
      · have hk_sub : (K[idx]'hk) ρ' = (K[idx]'(hlen_SK ▸ hi)) ρ' := rfl
        irevert Hwp; rw [hk_sub]; iintro Hwp
        have houter_subsingleton : ∀ r ∈ fd_sym.nestedInnerRegions,
            (fd_sym.outerRegionsOfInner r).length ≤ 1 := fun r hr => by
          dsimp only [FunDecl.outerRegionsOfInner]; rw [← outerRegionsOfInnerTys_eq]
          exact wellShapedNested2Sig_outer_le1 hws2 r (by simpa [nestedInnerRegionsOf_eq, FunDecl.nestedInnerRegions] using hr)
        rcases hexit idx hi with ⟨Ω', Ω₁_p, hs_eq, hfinal_p, hsrel⟩ | ⟨Ω', Ω₁, hs_eq, hfinal, hsrel⟩
        · have hw_p : w = .eff .panic := by rw [hw_eq, hs_eq]; rfl
          subst hw_p
          have hs_snd : (S[idx]'hi).2 = Ω' := congrArg Prod.snd hs_eq
          irevert Hfr; rw [hs_snd]; iintro Hfr
          cases hfinal_p with
          | mk _ hnested _ _ _ => exact absurd hnested hne
          | @mkNested pipeIds A_ext_pipe links A_sig _ _ hlenPipe hnodupAll hpipe₀
              hlinksValid hlinkTys houter_links hlinksOrder hA_sig_eq _ _ =>
            iapply (finalSymPanic_mkNested_exit_to_funSpecPostNested hstateRel hctx_univ hi_fd
              hlen_llbcs htm' hnodupVars hnodupReg hwf_reg hws2 houtlives_s hlenAbs hlenPipe_i hA_in hΩ₀
              hne hlenPipe hnodupAll hpipe₀ hlinksValid hlinkTys hA_sig_eq rfl hsrel
              hb hmut_pl_nodup hpmut_ext hpshr_ext hsub (hs_snd ▸ hrwf') (hs_snd ▸ hctx')
              houter_links houter_subsingleton
              (fun r hr => sortedMutThenSymProj_of_mutBeforeSymProj (hlinksOrder r hr))) $$ Hfr Hwp
        · have hw_ret : w = .eff .ret := by rw [hw_eq, hs_eq]; rfl
          subst hw_ret
          cases hfinal with
          | mk _ _ _ hnested _ _ _ _ => exact absurd hnested hne
          | @mkNested pipeIds A_ext_pipe v_out A_out_ret_main A_out_ret_pipe links A_sig staticId
              hnested_f hself_f hlenPipe hnodupAll hpipe₀ hret₀ hret' hlinksValid hlinkTys
              houter_links hlinksOrder hA_sig_eq hstaticDisj _ _ =>
            have hs_snd : (S[idx]'hi).2 = Ω' := congrArg Prod.snd hs_eq
            irevert Hfr; rw [hs_snd]; iintro Hfr
            have hrwf'' : NestedReorgBaseWF Ω' ρ' := hs_snd ▸ hrwf'
            have hctx'' : CtxInv ctx' Ω' := hs_snd ▸ hctx'
            have hlinks_clean : ∀ r ∈ fd_sym.nestedInnerRegions,
                sortedMutThenSymProj (links r) ∧
                ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨
                  ∃ σ τ, l = .symProj σ τ :=
              fun r hr => sortedMutThenSymProj_of_mutBeforeSymProj (hlinksOrder r hr)
            iapply (finalSym_mkNested_exit_to_funSpecPostNested hstateRel hctx_univ hi_fd
              hlen_llbcs htm' hnodupVars hnodupReg hwf_reg hws2 houtlives_s
              hlenAbs hlenPipe_i hnodupAll_i hA_in hΩ₀ hne hself hlenPipe hnodupAll
              hpipe₀ hret₀ hret' hlinksValid hlinkTys hlinksOrder hA_sig_eq hstaticDisj rfl hsrel
              hb hmut_pl_nodup hpmut_ext hpshr_ext hb_len_f hl_loc_len_f
              hsub hrwf'' hctx'' hpure houter_links houter_subsingleton hlinks_clean) $$ Hfr Hwp
    have Hstmt := hstmt (γt := γt) (st := st) (qTargets := shrExtFullFold paramShrs.flatten)
      (L_ext := initLoanExt muts paramShrs.flatten) (S_ext := initShrExt paramShrs.flatten)
      (S_sym_ext := initExtSymCtx symBs) (ctx := ctx₀)
      hsub hregs_prog henv_bmap heval
    dsimp only [StmtNestedInvGoal] at Hstmt
    iapply Hstmt $$ [] %ρ₀ %i.Φ_fail %i.Ψ_itree %⟨hrwf₀, hctx₀⟩ Hframe₀ Hwp₀
    · iexact Hspecs

/-- Stage 1b soundness for flat/non-nested functions (`nestedInnerRegions = []`)
    instantiated directly at `UniversalNestedCtxWF`. -/
theorem fn_body_sound_sym_flat_in_nested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx))
    (hstmt : StmtNestedInvPropDag (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx) prog)
    {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hbc : BorrowChecksSem prog fnEnv (toSymbolicFunDecl fd) f_sem)
    (hpure_or_noshr : (toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
         localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
         ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
           ((PL.compileFunDecl fd).params.zip paramBlocks ++
             ((PL.compileFunDecl fd).retVar, retBlock) ::
               ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x⌝ -∗
        (retBlock ↦sz fd.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice List.replicate fd.retTy.sizeof PL.Cell.bot) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd).locals.map fun p => List.replicate p.2 PL.Cell.bot)) -∗
        LLBC.Iris.LWP γt
          (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body))
          st E (funSpecPostNested γt E i) :=
  fn_body_sound_sym_flat_in_nested_gen hsub hstateRel hstmt (fun h _ _ _ _ => h)
    hregs_prog hi_fd hfind_sem hnested hbc hpure_or_noshr

/-- Stage 1b soundness for nested functions (`nestedInnerRegions ≠ []`)
    instantiated directly at `UniversalNestedCtxWF`. -/
theorem fn_body_sound_sym_nested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx))
    (hstmt : StmtNestedInvPropDag (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx) prog)
    {fnEnv : FnEnv Eff} {fd : SafeFunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hbc : BorrowChecksSemNested prog fnEnv fd.toSymbolicFunDecl f_sem)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
         localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length ∧
         ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
           ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
             ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
               ((PL.compileFunDecl fd.decl).locals.map Prod.fst).zip localBlocks') x⌝ -∗
        (retBlock ↦sz fd.decl.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice List.replicate fd.decl.retTy.sizeof PL.Cell.bot) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd.decl).locals.map fun p => List.replicate p.2 PL.Cell.bot)) -∗
        LLBC.Iris.LWP γt
          (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body))
          st E (funSpecPostNested γt E i) :=
  fn_body_sound_sym_nested_gen hsub hstateRel hstmt (fun _ _ h => h) (fun h _ _ _ _ => h)
    hregs_prog hi_fd hfind_sem hne hbc hpure

end Stage1bTopLevel

end LeanDev.LLBCSharp.IrisWP
