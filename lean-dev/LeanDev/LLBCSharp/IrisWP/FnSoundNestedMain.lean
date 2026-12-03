import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop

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
    (_hws2 : wellShapedNested2Sig fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy
      fd_sym.paramKeyPreserving = Bool.true)
    {τ : Ty} {v : LLBC.Val} {r : RegionVar}
    (hr : r ∈ fd_sym.nestedInnerRegions)
    (hregs : ∀ ρ ∈ τ.allRegions, ρ ∈ fd_sym.regions)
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
      collectNestedOuter_mem_of_llbcLoansAt hne_r hmem (by simp [isNestedMutSlot, hb, hfl]) hcr
    have hou : r ∈ outerRegionsOfInner fd_sym.params fd_sym.retTy ρ_in := hcol_sub ρ_in hcol
    have hm_reg : ρ_in ∈ fd_sym.regions := by
      have hm_τ : ρ_in ∈ τ.allRegions := by
        clear hb hfl hnc hcol hne_r hcr hou _hws2 _hne hr houter_sub hcol_sub hregs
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
      exact hregs ρ_in hm_τ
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
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpMainNestedG (GF := GF) γt E remAbs r loansIn projMutIn projShrIn remTys.length
        borrowsOutKP projMutOut projShrOut shrIn shrOut v_back pureShr ⊢
      ConcreteAbsInterpMainNestedG γt E remAbs r loansIn projMutIn projShrIn remTys.length
        borrowsOutKP projMutOut projShrOut shrIn shrOut (normalizeBackIn inTys v_back) pureShr := by
  subst hloans_eq hproj_eq
  dsimp only [ConcreteAbsInterpMainNestedG]
  iintro H
  isplit
  · iintro %hp Hshr Hps
    ihave Hl := BI.and_elim_l $$ H
    ihave Hl1 := Hl $$ []
    · ipureintro; exact hp
    ihave Hl2 := Hl1 $$ Hshr
    iapply Hl2; iexact Hps
  · iintro %mainIns %Φ_panic %Ψ %hlen Hwp Hmut Hpmut Hrem Hps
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
    iapply Hr5; iexact Hps

private theorem concreteAbsInterpOuterNestedG_normalizeBackIn_ns
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar}
    {τ_ret : Ty} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (htm_ret : TyMatchesLLBC τ_ret v_ret_llbc hv_ret)
    {loansIn : List (LLBC.Loan × Ty)}
    (hloans_eq : loansIn = llbcLoansAt r τ_ret v_ret_llbc)
    {projMutIn projShrIn : List (Ty × LLBC.Val)}
    (hproj_eq : projMutIn = llbcMutProjSlotsAt r τ_ret v_ret_llbc)
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {childTysLen : Nat} {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor resLoan outerChildEdge r waitingInners
        loansIn projMutIn projShrIn borrowsOutKP projMutOut projShrOut shrIn shrOut childTysLen
        v_back pureShr ⊢
      ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge r waitingInners
        loansIn projMutIn projShrIn borrowsOutKP projMutOut projShrOut shrIn shrOut childTysLen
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

private theorem concreteProjShr_nested_emp_of_hasShrBorrows_false
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.hasShrBorrows = Bool.false →
      (iprop(emp) : IProp GF) ⊢ concreteProjShr γt r (llbcNestedAdtShrSlotsAt r τ v)
  | .pair τ₀ τ₁, v, h => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at h
      simp only [llbcNestedAdtShrSlotsAt]
      iintro _
      ihave H0 := concreteProjShr_nested_emp_of_hasShrBorrows_false γt r (v := v₀) h.1 $$ []
      · ipureintro; trivial
      ihave H1 := concreteProjShr_nested_emp_of_hasShrBorrows_false γt r (v := v₁) h.2 $$ []
      · ipureintro; trivial
      iapply (concreteProjShr_append _ _).mpr
      isplitl [H0]; · iexact H0
      · iexact H1
    | _ => simp [llbcNestedAdtShrSlotsAt, concreteProjShr]; exact BI.pure_intro trivial
  | .refMut _ τ_in, v, h => by
    cases v with
    | borrowMut _ v_in =>
      simp only [Ty.hasShrBorrows] at h
      dsimp only [llbcNestedAdtShrSlotsAt]
      split
      · exact concreteProjShr_emp_of_hasShrBorrows_false γt r v_in h
      · dsimp only [concreteProjShr]; exact BI.pure_intro trivial
    | _ => simp [llbcNestedAdtShrSlotsAt, concreteProjShr]; exact BI.pure_intro trivial
  | .bool, v, _ | .int, v, _ | .unit, v, _ | .rawPtr _, v, _
  | .unsafeCell _, v, _ | .adt _, v, _ | .ref _ _, v, _
  | .sum _ _, v, _ => by
    cases v <;> (simp [llbcNestedAdtShrSlotsAt, concreteProjShr]; exact BI.pure_intro trivial)

private theorem concreteProjShr_nested_flatMap_emp_of_all_hasShrBorrows_false
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (r : RegionVar)
    {ps : List (Var × Ty)} {vs : List LLBC.Val}
    (h : ps.any (fun p => p.2.hasShrBorrows) = Bool.false) :
    (iprop(emp) : IProp GF) ⊢
      concreteProjShr γt r ((ps.zip vs).flatMap fun q =>
        adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) := by
  induction ps generalizing vs with
  | nil => simp [List.zip_nil_left, concreteProjShr]; exact BI.pure_intro trivial
  | cons p ps ih =>
    cases vs with
    | nil => simp [List.zip_nil_right, concreteProjShr]; exact BI.pure_intro trivial
    | cons v vs =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [List.zip_cons_cons, List.flatMap_cons]
      iintro H
      ihave H0a := concreteProjShr_emp_of_hasShrBorrows_false γt r v h.1 $$ H
      ihave H0b := concreteProjShr_nested_emp_of_hasShrBorrows_false γt r (v := v) h.1 $$ []
      · ipureintro; trivial
      ihave H1 := ih h.2 (vs := vs) $$ []
      · ipureintro; trivial
      iapply (concreteProjShr_append _ _).mpr
      isplitl [H0a H0b]
      · iapply (concreteProjShr_append _ _).mpr
        isplitl [H0a]; · iexact H0a
        · iexact H0b
      · iexact H1

private theorem concreteAbsInterpMainNestedG_pureShr_lift_ns
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {r : RegionVar} {fd : FunDecl} {arg_llbcs : List LLBC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_pure : (fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {remTysLen : Nat} {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut : List (Ty × LLBC.Val)} {shrIn : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {targetPure : Bool} :
    ConcreteAbsInterpMainNestedG (GF := GF) γt E remAbs r loansIn projMutIn projShrIn remTysLen
        borrowsOutKP projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) v_back (LeanDev.ITree.Iris.pureShrM GF Eff) ⊢
      ConcreteAbsInterpMainNestedG γt E remAbs r loansIn projMutIn projShrIn remTysLen
        borrowsOutKP projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) v_back targetPure := by
  iintro H
  dsimp only [ConcreteAbsInterpMainNestedG]
  isplit
  · rcases hshr_pure with ⟨hno_shr, hnil⟩ | hpure
    · iintro _ _ _
      imodintro
      rw [hnil]
      isplitl []
      · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
      · iapply (concreteProjShr_nested_flatMap_emp_of_all_hasShrBorrows_false γt r hno_shr)
        ipureintro; trivial
    · iintro _ Hshr Hps
      ihave Hl := BI.and_elim_l $$ H
      ihave Hl1 := Hl $$ []
      · ipureintro; exact hpure
      ihave Hl2 := Hl1 $$ Hshr
      iapply Hl2; iexact Hps
  · icases BI.and_elim_r $$ H with Hr; iexact Hr

private theorem concreteAbsInterpOuterNestedG_pureShr_lift_ns
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar}
    {fd : FunDecl} {arg_llbcs : List LLBC.Val}
    {shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_pure : (fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOutKP : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))}
    {projMutOut : List (Ty × LLBC.Val)} {shrIn : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {childTysLen : Nat} {v_back : BackClosure Eff} {targetPure : Bool} :
    ConcreteAbsInterpOuterNestedG (GF := GF) γt E resBor resLoan outerChildEdge r waitingInners
        loansIn projMutIn projShrIn borrowsOutKP projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) childTysLen v_back (LeanDev.ITree.Iris.pureShrM GF Eff) ⊢
      ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge r waitingInners
        loansIn projMutIn projShrIn borrowsOutKP projMutOut
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
        shrIn (shrTokAt r shrArgs) childTysLen v_back targetPure := by
  iintro H
  dsimp only [ConcreteAbsInterpOuterNestedG]
  isplit
  · rcases hshr_pure with ⟨hno_shr, hnil⟩ | hpure
    · iintro _ _ _
      imodintro
      rw [hnil]
      isplitl []
      · dsimp only [shrTokAt, List.filter, List.map, rawShrTokBag]; ipureintro; trivial
      · iapply (concreteProjShr_flatMap_emp_of_all_hasShrBorrows_false γt r hno_shr)
        ipureintro; trivial
    · iintro _ Hshr Hps
      ihave Hl := BI.and_elim_l $$ H
      ihave Hl1 := Hl $$ []
      · ipureintro; exact hpure
      ihave Hl2 := Hl1 $$ Hshr
      iapply Hl2; iexact Hps
  · icases BI.and_elim_r $$ H with Hr; iexact Hr

private theorem extraOutsEval_eq_of_map_snd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    ∀ {xs ys : List (AbsId × (List DataVal → IProp GF))} {childVals : List DataVal},
      xs.map Prod.snd = ys.map Prod.snd →
      extraOutsEval (GF := GF) xs childVals = extraOutsEval ys childVals
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
  | x :: xs, y :: ys, childVals, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := extraOutsEval_eq_of_map_snd (xs := xs) (ys := ys) (childVals := childVals) h.2
    change iprop(x.2 childVals ∗ extraOutsEval xs childVals) = iprop(y.2 childVals ∗ extraOutsEval ys childVals)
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
            | _ => intro v d hp'; cases v <;> simp [llbcShrLeaves] at hp'
          exact go τ_in v_in hv hp
        exact List.mem_cons_of_mem _ hmem
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
    | _ => simp [llbcShrLeavesNested] at hp
  | .bool, _, _, _, hp | .int, _, _, _, hp | .unit, _, _, _, hp | .rawPtr _, _, _, _, hp
  | .unsafeCell _, _, _, _, hp | .adt _, _, _, _, hp => by
    cases ‹LLBC.Val› <;> cases ‹DataVal› <;> simp [llbcShrLeavesNested] at hp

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
    (hlen_abs : absIds.length = regions.length) (hlen_pipe : pipeIds.length = nestedInner.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup) (hnd_reg : regions.Nodup)
    (hnd_nest : nestedInner.Nodup) (_hsub_nest : ∀ ρ ∈ nestedInner, ρ ∈ regions) :
    ((buildNestedAbsList regions nestedInner absIds pipeIds outerOf pv pp mv mp).map
      RegionAbs.absId).Nodup := by
  obtain ⟨hnd_abs, hnd_pipe, hdisj_ap⟩ := List.nodup_append.mp hnodupAll
  dsimp only [buildNestedAbsList]
  have go : ∀ rs : List RegionVar, rs.Nodup → (∀ r ∈ rs, r ∈ regions) →
      ((rs.flatMap fun ρ =>
        if nestedInner.contains ρ = Bool.true then
          [{ absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0,
             regions := [ρ], vals := pv ρ, projs := pp ρ,
             waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)) },
           { absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [(lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0] }]
        else
          [{ absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [] }]).map RegionAbs.absId).Nodup ∧
      ∀ id ∈ (rs.flatMap fun ρ =>
        if nestedInner.contains ρ = Bool.true then
          [{ absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0,
             regions := [ρ], vals := pv ρ, projs := pp ρ,
             waitsOn := (outerOf ρ).filterMap (lookupRegionAbsId? (absIds.zip regions)) },
           { absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [(lookupRegionAbsId? (pipeIds.zip nestedInner) ρ).getD 0] }]
        else
          [{ absId := (lookupRegionAbsId? (absIds.zip regions) ρ).getD 0,
             regions := [ρ], vals := mv ρ, projs := mp ρ,
             waitsOn := [] }]).map RegionAbs.absId,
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
    | pendingMut _ _ =>
      iintro ⟨Hh, _⟩; irevert Hh; dsimp only [remLinkAtom]; iintro Hh; iexfalso; iexact Hh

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
    [LLBC.Iris.LLBCGS hlc GF] (xs : List (AbsId × (List DataVal → IProp GF))) (vs : List DataVal) :
    extraOutsEval (GF := GF) xs vs ⊣⊢ [∗list] p ∈ xs, p.2 vs := by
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
      {P : RegionVar → List AbsProj} {r : RegionVar} {ℓ : Loan} {σ : SymId} {τ' : Ty},
      ProjOutputNested Ω τ v A P →
      .loanShr ℓ (Val.mkSym σ τ') ∈ (A r).1 → r ∈ τ.allRegions
  | _, _, _, _, _, r, _, _, _, .base h, hm => projOutput_mem_allRegions_ns h hm
  | _, _, _, _, _, r, _, _, _, .pair h₀ h₁ _, hm => by
    simp only [List.mem_append, Ty.allRegions] at hm ⊢
    exact hm.elim (fun h => .inl (projOutputNested_loanShr_mem_allRegions h₀ h))
      (fun h => .inr (projOutputNested_loanShr_mem_allRegions h₁ h))
  | _, _, _, _, _, r, _, _, _, .refMutNested _ _ _ _ _ _, hm => by
    dsimp only at hm
    split at hm <;> simp at hm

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
    (links : RegionVar → List InternalLink) (r : RegionVar) : RegionAbs :=
  { absId := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0,
    regions := [r],
    vals := (links r).flatMap InternalLink.pipeVals,
    projs := A_out_ret_pipe r ++ A_ext_pipe r ++ (links r).flatMap (InternalLink.pipeProjs r),
    waitsOn := (outerOf r).filterMap (lookupRegionAbsId? (absIds.zip regions)) }

private abbrev mainRegAbsM (nestedInner : List RegionVar) (regions : List RegionVar)
    (absIds pipeIds : List AbsId)
    (A_out_ret_main A_ext : RegionVar → List Val × List AbsProj)
    (links : RegionVar → List InternalLink) (r : RegionVar) : RegionAbs :=
  { absId := (lookupRegionAbsId? (absIds.zip regions) r).getD 0,
    regions := [r],
    vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals,
    projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++ (links r).flatMap (InternalLink.mainProjs r),
    waitsOn := if nestedInner.contains r then [(lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0] else [] }

private abbrev pipeInterpM {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val) (v_ret_llbc : LLBC.Val)
    (r : RegionVar) (b_pipe : BackClosure Eff) : IProp GF :=
  let outerParents := ((fd_sym.outerRegionsOfInner r).filter (fun ρ' => fd_sym.regions.contains ρ')).map
    (fun ρ' => (ρ', (fd_sym.outerChildDataTysAt ρ').length))
  ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge r
    (llbcNestedPendingLoansListAt r fd_sym.params arg_llbcs)
    outerParents (llbcNestedPendingBorrowsAt r fd_sym.retTy v_ret_llbc)
    (fd_sym.remSlotTysFor r).length b_pipe (!fd_sym.emitBack)

private abbrev mainInterpM {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (v_ret_llbc : LLBC.Val) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  ConcreteAbsInterpMainNestedG γt E remAbs r
    (llbcLoansAt r fd_sym.retTy v_ret_llbc)
    (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
    (adtShrSlotsAt r fd_sym.retTy v_ret_llbc ++ llbcNestedAdtShrSlotsAt r fd_sym.retTy v_ret_llbc)
    (fd_sym.remSlotTysFor r).length
    (llbcBorrowsOutKPListAtNested r fd_sym.paramKeyPreserving 0 fd_sym.params arg_llbcs)
    (((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
      ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2))
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
      llbcNestedAdtShrSlotsAt r q.1.2 q.2)
    (shrTokAt r shrRets) (shrTokAt r shrArgs) b_main (!fd_sym.emitBack)

private abbrev outerInterpM {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (fd_sym : FunDecl) (arg_llbcs : List LLBC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (v_ret_llbc : LLBC.Val) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (r : RegionVar) (b_main : BackClosure Eff) : IProp GF :=
  let waitingInners := fd_sym.nestedInnerRegions.filter fun ρ_in =>
    (fd_sym.outerRegionsOfInner ρ_in).contains r
  ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge r waitingInners
    (llbcLoansAt r fd_sym.retTy v_ret_llbc)
    (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc)
    (adtShrSlotsAt r fd_sym.retTy v_ret_llbc)
    (llbcBorrowsOutKPListAtNested r fd_sym.paramKeyPreserving 0 fd_sym.params arg_llbcs)
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
    ((fd_sym.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
    (shrTokAt r shrRets) (shrTokAt r shrArgs)
    (fd_sym.outerChildDataTysAt r).length b_main (!fd_sym.emitBack)

theorem mkNested_regions_extract {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hlen_llbcs : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      (toSymbolicFunDecl fd).params (i.arg_llbcs.zip i.arg_hvs))
    {absIds pipeIds : List AbsId} {A_ext : RegionVar → List Val × List AbsProj}
    {P_ext : RegionVar → List AbsProj}
    {paramVals : List Val}
    {A_ext_pipe : RegionVar → List AbsProj}
    {v_out : Val} {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {links : RegionVar → List InternalLink} {A_sig : List RegionAbs}
    (hne : (toSymbolicFunDecl fd).nestedInnerRegions ≠ [])
    (hlenAbs : absIds.length = (toSymbolicFunDecl fd).regions.length)
    (hlenPipe : pipeIds.length = (toSymbolicFunDecl fd).nestedInnerRegions.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hlinksValid : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions, ∀ l ∈ links ρ,
      (l.dataTy ρ).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (links ρ).filterMap (InternalLink.dataTy ρ) = (toSymbolicFunDecl fd).remSlotTysFor ρ)
    (hA_sig_eq : A_sig = buildNestedAbsList (toSymbolicFunDecl fd).regions
      (toSymbolicFunDecl fd).nestedInnerRegions absIds pipeIds
      (toSymbolicFunDecl fd).outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ)))
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup)
    (hregs_p : ∀ p ∈ (toSymbolicFunDecl fd).params, ∀ ρ ∈ p.2.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hregs_r : ∀ ρ ∈ (toSymbolicFunDecl fd).retTy.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hws2 : wellShapedNested2Sig (toSymbolicFunDecl fd).regions ((toSymbolicFunDecl fd).params.map Prod.snd)
      (toSymbolicFunDecl fd).retTy (toSymbolicFunDecl fd).paramKeyPreserving = Bool.true)
    {A_out_params : RegionVar → List Val × List AbsProj} {P_out_params : RegionVar → List AbsProj}
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested (toSymbolicFunDecl fd).params A_ext P_ext paramVals
      A_out_params P_out_params i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs)
    (hA_ext_pipe_eq : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      A_ext_pipe r = (P_ext r ++ P_out_params r).filter AbsProj.isPendingProjLoans)
    (hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2))
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool : FracMap} {ls_pool : List Loan}
    {edges : List (HandoffEdge GF)} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret nestedSymBs_ret : List RetSymBLeaf}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (hsym_ctx : ∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real)
    (hret_b : RetProjBundleNested L S S_sym (toSymbolicFunDecl fd).retTy A_out_ret_main A_out_ret_pipe
      v_ret_llbc hv_ret (retShrFold shrs_ret) FracMap.empty shrRets muts_ret shrs_ret symBs_ret nestedSymBs_ret)
    (hls_pool_nd : ls_pool.Nodup)
    (hls_pool_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hreq_le : ∀ ℓ A, A ∈ A_sig → A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ))))
    (hshr_out_sum : ∀ ℓ q, shrExtFullFold paramShrs.flatten ℓ = some q →
      ((toSymbolicFunDecl fd).finalSymState v_out A_sig).containsBorrowShrRes ℓ ∧
        ¬ ((toSymbolicFunDecl fd).finalSymState v_out A_sig).containsLoanShr ℓ ∧
        optQpAdd (f_pool ℓ) (optQpAdd (retShrFold shrs_ret ℓ) (foldAbsFrac A_sig fracsAbsOut ℓ)) = some q)
    (hL_agree : ∀ ℓ ℓ_pl, initLoanExt muts paramShrs.flatten ℓ = some ℓ_pl → L ℓ = ℓ_pl)
    (hS_agree : ∀ ℓ us, initShrExt paramShrs.flatten ℓ = some us → S ℓ = some us)
    (hedges_wf : HandoffEdgesWF ((toSymbolicFunDecl fd).finalSymState v_out A_sig) edges)
    (hfrac_out_cov : ∀ A ∈ A_sig, ∀ ℓ, (fracsAbsOut A.absId ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hret_pmut : ∀ r hvs,
      (llbcMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc = [] ∨
        llbcNestedRetMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc = []) →
      hvs.length = (llbcMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc ++
        llbcNestedRetMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc).length →
      concreteProjMut (GF := GF) γt r
        (llbcMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc ++
          llbcNestedRetMutProjSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc) hvs ⊢
        absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)
    (hret_pshr : ∀ r,
      rawShrTokBag (GF := GF) γt (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r (adtShrSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc ++
          llbcNestedAdtShrSlotsAt r (toSymbolicFunDecl fd).retTy v_ret_llbc) ⊢
        absProjShrInputs γt S_sym (A_out_ret_main r).2)
    (hctx_childTys : ∀ B ∈ A_sig, ctx₁.childTys B.absId = B.childOutTys)
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hlinks_outer_nil : ∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions → links r = [])
    (houter_child_nil : ∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions →
      (toSymbolicFunDecl fd).outerChildDataTysAt r = [])
    (hpipe_ret_nil : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions, A_out_ret_pipe r = [])
    (houter_subsingleton : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      ((toSymbolicFunDecl fd).outerRegionsOfInner r).length ≤ 1)
    (hmulti_wait_emp : ∀ ρ_out ∉ (toSymbolicFunDecl fd).nestedInnerRegions,
      ((toSymbolicFunDecl fd).nestedInnerRegions.filter
        (fun ρ_in => ((toSymbolicFunDecl fd).outerRegionsOfInner ρ_in).contains ρ_out)).length ≠ 1 →
      ∀ hvs, (iprop(emp) : IProp GF) ⊢
        ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip (toSymbolicFunDecl fd).regions) ρ_out).getD 0) hvs)
    (hlinks_clean : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ)
    (hlinks_align : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (A_out_ret_main r).2 = [] ∨ ∀ l ∈ links r, ∃ σ τ, l = .symProj σ τ)
    (hlinks_sym_pure : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (∀ l ∈ links r, ¬ ∃ σ τ, l = .symProj σ τ) ∨
        LeanDev.ITree.Iris.pureShrM GF Eff = Bool.false) :
    let fd_sym := toSymbolicFunDecl fd
    let nestedInner := fd_sym.nestedInnerRegions
    let outerOf := outerRegionsOfInnerTys (fd_sym.params.map Prod.snd) fd_sym.retTy
    let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
      match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
      | some m => ctx₁.resBor m.ℓ_ext v shr
      | none => iprop(emp)
    let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun ℓ_pl v shr hv =>
      iprop(∃ m : RetMutLeaf, ⌜m ∈ muts_ret ∧ L m.ℓ_ret = ℓ_pl⌝ ∗ ctx₁.resLoan m.ℓ_ret v shr hv)
    let remAbs : RegionVar → List DataVal → IProp GF := fun r hvs =>
      let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
      iprop(remLinksRes (GF := GF) γt L S_sym r (links r) hvs ∗ ctx₁.remAbs id_p [] ∗
        extraOutsEval (edgesExtraOuts edges id_p) [])
    let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF := fun ρ_out ρ_in childVals =>
      let waiting := nestedInner.filter (fun r_in => (outerOf r_in).contains ρ_out)
      let id_out := (lookupRegionAbsId? (absIds.zip fd_sym.regions) ρ_out).getD 0
      let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0
      iprop((if waiting = [ρ_in] then ctx₁.remAbs id_out childVals else iprop(emp)) ∗
        extraOutsEval ((edgesExtraOuts edges id_out).filter fun p => p.1 == id_pipe) childVals)
    OwnAbsListNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ fracsAbsReq fracsAbsOut A_sig
        (edgesExtraOuts edges) (edgesExtraIns edges) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ∃ (backs : List (BackClosure Eff)),
        ⌜backs.length = (if fd_sym.hasMutSignature then fd_sym.regions.length + nestedInner.length else 0) ∧
          lookupBacksITree ρ₁ (A_sig.map RegionAbs.absId) = some backs⌝ ∗
        ([∗list] entry ∈ pairRegionsWithNestedBacks fd_sym.regions nestedInner
            (if fd_sym.hasMutSignature then normalizeFinalBacksNested fd_sym backs else
              fd_sym.regions.flatMap fun r =>
                if nestedInner.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge fd_sym i.arg_llbcs v_ret_llbc r b_pipe ∗
                  mainInterpM γt E remAbs fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main)
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                outerInterpM γt E resBor resLoan outerChildEdge fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main
            | _ => iprop(False)) := by
    let absIds_i := absIds
    let hlenAbs_i := hlenAbs
    let hnodupAll_i := hnodupAll
    let fd_sym := toSymbolicFunDecl fd
    let nestedInner := fd_sym.nestedInnerRegions
    let outerOf := outerRegionsOfInnerTys (fd_sym.params.map Prod.snd) fd_sym.retTy
    have hhasMut : fd_sym.hasMutSignature = Bool.true :=
      hasMutSignature_true_of_nestedInner_ne_nil fd_sym hne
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
    have hret_nested_nil : ∀ r ∈ nestedInner, fd_sym.retTy.nestedMutInnerDataTysAt r = [] := by
      intro r hr
      have h2 := hws2
      dsimp only [wellShapedNested2Sig] at h2
      rw [hws'] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h2
      have hbeq := beq_iff_eq.mp (h2.1.2 r (hni_eq ▸ hr)).1.1.1.1.2
      rw [← hbeq, List.flatMap_eq_nil_iff]
      intro ρ' hρ'
      exact houter_child_nil ρ' (hws2_facts.1 r hr ρ' (List.mem_filter.mp hρ').1).2
    have hparam_noDual : ∀ r ∈ nestedInner,
        (fd_sym.params.map Prod.snd).all (Ty.nestedParamInnerClean r) = Bool.true := by
      intro r hr
      have h2 := hws2
      dsimp only [wellShapedNested2Sig] at h2
      rw [hws'] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h2
      exact List.all_eq_true.mpr (h2.1.2 r (hni_eq ▸ hr)).1.1.1.2
    have hsum_clean : (fd_sym.params.map Prod.snd).all Ty.noNestedMutInSum = Bool.true := by
      have h2 := hws2
      dsimp only [wellShapedNested2Sig] at h2
      rw [hws'] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
      exact h2.1.1.1.1.2
    have hL_mut : ∀ m ∈ muts, L m.ℓ_ext = m.ℓ_pl := fun m hm => by
      apply hL_agree m.ℓ_ext m.ℓ_pl
      dsimp only [initLoanExt]
      rw [list_find?_unique_key InitMutLeaf.ℓ_ext hb.muts_ext_nodup hm]
    have hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup := hret_b.shrs_nodup
    have hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv) := by
      intro e he; have hs := hret_b.shr_LS e he; exact ⟨hs.1, hs.2⟩
    have hnd_ext : (paramShrs.flatten.map InitShrLeaf.ℓ_ext).Nodup := hb.shrs_ext_nodup
    have hLS_ext : ∀ e ∈ paramShrs.flatten, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv) := by
      intro e he
      have hm_none : muts.find? (fun m => m.ℓ_ext == e.ℓ_ext) = none :=
        List.find?_eq_none.mpr fun m hm => by
          intro hbeq; exact hb.ext_mut_shr_disj m hm e he (beq_iff_eq.mp hbeq)
      have hs_some := list_find?_unique_key InitShrLeaf.ℓ_ext hb.shrs_ext_nodup he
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
        mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links r ∈ A_sig ∧
        (nestedInner.contains r = Bool.true →
          pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_pipe A_ext_pipe links r ∈ A_sig) := by
      intro r hr
      rw [hA_sig_eq]
      dsimp only [buildNestedAbsList, mainRegAbsM, pipeRegAbsM, absIds_i]
      by_cases hni : nestedInner.contains r = Bool.true
      · have hni_m : r ∈ (toSymbolicFunDecl fd).nestedInnerRegions := List.contains_iff_mem.mp hni
        refine ⟨List.mem_flatMap.mpr ⟨r, hr, by simp [hni_m, nestedInner, fd_sym]⟩,
          fun _ => List.mem_flatMap.mpr ⟨r, hr, by simp [hni_m, nestedInner, fd_sym]⟩⟩
      · have hnm : r ∉ (toSymbolicFunDecl fd).nestedInnerRegions := fun hm => hni (List.contains_iff_mem.mpr hm)
        refine ⟨?_, fun hc => absurd hc hni⟩
        have hlo : links r = [] := hlinks_outer_nil r hnm
        exact List.mem_flatMap.mpr ⟨r, hr, by simp [hnm, hlo, nestedInner, fd_sym]⟩
    have hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs.flatten, e_r.ℓ_ret ≠ e_i.ℓ_ext := by
      intro e_r her e_i hei heq
      have hncls := (hshr_out_sum e_i.ℓ_ext e_i.q.toShrFrac
        (shrExtFullFold_apply_uniq_ns hnd_ext e_i hei)).2.1
      have hmem_ret : e_r.ρ ∈ fd_sym.regions := by
        have hmem_perm : (e_r.ρ, e_r.ℓ_pl, e_r.q, e_r.u_pl) ∈ shrRets :=
          hret_b.shrRets_perm.symm.subset (List.mem_append_left _ (List.mem_map.mpr ⟨e_r, her, rfl⟩))
        have hmem_f2 : ∀ {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
            {ys : List (RegionVar × LLBC.Loan × Ty × DataVal)}
            {p : RegionVar × LLBC.Loan × PosFrac × LLBC.Val}
            {R : (RegionVar × LLBC.Loan × PosFrac × LLBC.Val) → (RegionVar × LLBC.Loan × Ty × DataVal) → Prop},
            List.Forall₂ R xs ys → p ∈ xs → ∃ y ∈ ys, R p y := by
          intro xs ys p R hfa hp; induction hfa with
          | nil => cases hp
          | cons hr _ ih =>
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨_, .head _, hr⟩
            · obtain ⟨y, hy, hry⟩ := ih htl; exact ⟨y, .tail _ hy, hry⟩
        obtain ⟨l, hl, hl_eq⟩ := hmem_f2 hret_b.shr_match hmem_perm
        have hρ_eq : e_r.ρ = l.1 := hl_eq.1
        rw [hρ_eq]
        exact hregs_r l.1 (llbcShrLeavesNested_mem_allRegions hl)
      have hw_m : Val.loanShr e_r.ℓ_ret (Val.mkSym e_r.σ e_r.τ) ∈
          ((A_out_ret_main e_r.ρ).1 ++ (A_ext e_r.ρ).1 ++ (links e_r.ρ).flatMap InternalLink.mainVals) :=
        List.mem_append_left _ (List.mem_append_left _ ((hret_b.out_mem e_r.ρ _).mpr (.inl ⟨e_r, her, rfl, rfl⟩)))
      have hcls : ((toSymbolicFunDecl fd).finalSymState v_out A_sig).containsLoanShr e_r.ℓ_ret :=
        .inr ⟨_, by rw [FunDecl.finalSymState_abs]; exact (hregion_mem_build hmem_ret).1, by
          dsimp only [RegionAbs.containsLoanShr]
          exact List.any_eq_true.mpr ⟨_, hw_m,
            by cases hbor : e_r.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr]⟩⟩
      exact hncls (heq ▸ hcls)
    have hext_shr_mem : ∀ r w, w ∈ (A_ext r).1 →
        (∃ e ∈ paramShrs.flatten, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
        (∃ m_ℓ m_τ, w = .borrowMut m_ℓ (.ignored m_τ)) := fun r w hw =>
      (hb.ext_mem r w).mp hw |>.elim .inl fun ⟨m, _, _, h⟩ => .inr ⟨m.ℓ_ext, m.τ, h⟩
    have hB_shape : ∀ B ∈ A_sig,
        (∃ id_b r_b, (id_b, r_b) ∈ absIds_i.zip fd_sym.regions ∧ B.absId = id_b ∧
          ∀ ℓ, B.containsBorrowShrRes ℓ = Bool.true →
            ∃ w ∈ (A_out_ret_main r_b).1 ++ (A_ext r_b).1, w.containsBorrowShrRes ℓ = Bool.true) ∨
        (∀ ℓ, B.containsBorrowShrRes ℓ = Bool.false) := by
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
      · have hni' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.true := hni
        simp only [hni', ↓reduceIte, List.mem_cons, List.not_mem_nil, _root_.or_false] at hBr
        rcases hBr with rfl | rfl
        · right; intro ℓ
          dsimp only [RegionAbs.containsBorrowShrRes]
          rw [List.any_eq_false]
          intro w hw
          obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw
          cases l <;> simp [InternalLink.pipeVals] at hlw; cases hlw; simp [Val.containsBorrowShrRes]
        · refine .inl ⟨absIds_i[k]'hk_a, r, hz, hget_id, fun ℓ hc => ?_⟩
          dsimp only [RegionAbs.containsBorrowShrRes] at hc
          obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
          rcases List.mem_append.mp hw with hw1 | hw2
          · exact ⟨w, hw1, hcw⟩
          · exfalso
            obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw2
            cases l <;> simp [InternalLink.mainVals] at hlw <;> cases hlw <;>
              simp [Val.containsBorrowShrRes] at hcw
      · have hnm : r ∉ nestedInner := fun hm => hni (List.contains_iff_mem.mpr hm)
        have hnf' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.false :=
          Bool.eq_false_iff.mpr hni
        simp only [hnf', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBr
        subst hBr
        refine .inl ⟨absIds_i[k]'hk_a, r, hz, hget_id, fun ℓ hc => ?_⟩
        dsimp only [RegionAbs.containsBorrowShrRes] at hc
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
      hext_shr_mem hlenAbs_i hnd_abs_i hnodupReg hdisj_ri hA_nd hfrac_out_cov hB_shape hmain_mem
    have hnd_pairs_r : ((absIds_i.zip fd_sym.regions).map Prod.snd).Nodup := by
      rw [List.map_snd_zip (Nat.le_of_eq hlenAbs_i.symm)]; exact hnodupReg
    have hreq_le_main : ∀ id_r r, (id_r, r) ∈ absIds_i.zip fd_sym.regions →
        (∀ ℓ, (fracsAbsReq id_r ℓ).isSome = Bool.true →
          (mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links r).containsLoanShr ℓ = Bool.true) →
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
              · have heq : ℓ = er.ℓ_ret := by
                  cases hbor : er.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr] at hw_c <;> exact hw_c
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
      dsimp only [regionPoolInFrac]
      have hnot_ret : e.ℓ_ext ∉ ((shrs_ret.filter fun x => x.ρ == r).map RetShrLeaf.ℓ_ret) := by
        intro hm; rcases List.mem_map.mp hm with ⟨er, her_f, her_eq⟩
        exact hdisj_ri er (List.mem_filter.mp her_f).1 e hei her_eq
      have hmem_ext : e.ℓ_ext ∈ ((paramShrs.flatten.filter fun x => x.ρ == r).map InitShrLeaf.ℓ_ext) :=
        List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hei, beq_iff_eq.mpr hr_e⟩, rfl⟩
      simp only [hnot_ret, ↓reduceIte, hmem_ext]
      have hft := (hshr_out_sum e.ℓ_ext e.q.toShrFrac (shrExtFullFold_apply_uniq_ns hnd_ext e hei)).2.2
      rw [hrf_in e hei, hfa_in id_r r hz e hei hr_e] at hft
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
        have hcls : (mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links
            (fd_sym.regions[k]'hk_r)).containsLoanShr e.ℓ_ret = Bool.true := by
          dsimp only [RegionAbs.containsLoanShr]
          exact List.any_eq_true.mpr
            ⟨.loanShr e.ℓ_ret (Val.mkSym e.σ e.τ),
              List.mem_append_left _ (List.mem_append_left _
                ((hret_b.out_mem (fd_sym.regions[k]'hk_r) _).mpr (.inl ⟨e, he_ret, beq_iff_eq.mp hr_e, rfl⟩))),
              by cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr]⟩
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
      hdisj_ri hnd_pairs_r hle_split $$ Hpool
    have hflat_eq : buildNestedAbsList (toSymbolicFunDecl fd).regions (toSymbolicFunDecl fd).nestedInnerRegions
        absIds pipeIds (toSymbolicFunDecl fd).outerRegionsOfInner (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ)) =
        fd_sym.regions.flatMap (fun r => if nestedInner.contains r then
          [pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
            A_out_ret_pipe A_ext_pipe links r,
           mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links r]
        else [mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links r]) := by
      dsimp only [buildNestedAbsList]
      change (List.map _ _).flatten = (List.map _ _).flatten
      congr 1; apply List.map_congr_left; intro r _
      by_cases h : nestedInner.contains r = Bool.true
      · have hm : r ∈ (toSymbolicFunDecl fd).nestedInnerRegions := List.contains_iff_mem.mp h
        simp [hm, mainRegAbsM, pipeRegAbsM, absIds_i, nestedInner, fd_sym]
      · have hnm : r ∉ (toSymbolicFunDecl fd).nestedInnerRegions := fun hm => h (List.contains_iff_mem.mpr hm)
        simp [hnm, mainRegAbsM, absIds_i, nestedInner, fd_sym]
    irevert Habs; rw [hA_sig_eq, hflat_eq]; unfold OwnAbsListNested
    rw [BI.BigSepL.bigSepL_flatMap]
    have hmap_snd : (absIds_i.zip fd_sym.regions).map Prod.snd = fd_sym.regions :=
      List.map_snd_zip (Nat.le_of_eq hlenAbs_i.symm)
    have hmap_abs := BI.BigSepL.bigSepL_map (PROP := IProp GF) (l := absIds_i.zip fd_sym.regions) (f := Prod.snd)
      (Φ := fun _ r => [∗list] A ∈ (if nestedInner.contains r then
        [pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
          A_out_ret_pipe A_ext_pipe links r,
         mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links r]
      else [mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links r]),
        OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ (fracsAbsReq A.absId) (fracsAbsOut A.absId) A
          (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId))
    rw [hmap_snd] at hmap_abs
    rw [hmap_abs]
    iintro Habs
    let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
      match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
      | some m => ctx₁.resBor m.ℓ_ext v shr
      | none => iprop(emp)
    let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun ℓ_pl v shr hv =>
      iprop(∃ m : RetMutLeaf, ⌜m ∈ muts_ret ∧ L m.ℓ_ret = ℓ_pl⌝ ∗ ctx₁.resLoan m.ℓ_ret v shr hv)
    let remAbs : RegionVar → List DataVal → IProp GF := fun r hvs =>
      let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
      iprop(remLinksRes (GF := GF) γt L S_sym r (links r) hvs ∗ ctx₁.remAbs id_p [] ∗
        extraOutsEval (edgesExtraOuts edges id_p) [])
    let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF := fun ρ_out ρ_in childVals =>
      let waiting := nestedInner.filter (fun r_in => (outerOf r_in).contains ρ_out)
      let id_out := (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) ρ_out).getD 0
      let id_pipe := (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0
      iprop((if waiting = [ρ_in] then ctx₁.remAbs id_out childVals else iprop(emp)) ∗
        extraOutsEval ((edgesExtraOuts edges id_out).filter fun p => p.1 == id_pipe) childVals)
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
        ∀ v shr hv, ctx₁.resLoan m.ℓ_ret v shr hv ⊢ resLoan (L m.ℓ_ret) v shr hv := by
      intro r m hm _ _ v shr hv
      dsimp only [resLoan]
      iintro H; iexists m; isplitl []; · ipureintro; exact ⟨hm, rfl⟩
      · iexact H
    have hA_out_noBor : ∀ r w, w ∈ (A_out_ret_main r).1 → activeBorrowMutTys w = [] := fun r w hw => by
      rcases (hret_b.out_mem r w).mp hw with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · cases hbor : e.τ.hasBorrows <;> simp [Val.mkSym, hbor, activeBorrowMutTys]
      · simp [activeBorrowMutTys]
    have hA_ext_noLoan : ∀ r w, w ∈ (A_ext r).1 → activeLoanMutTys w = [] := fun r w hw => by
      rcases (hb.ext_mem r w).mp hw with ⟨e, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [activeLoanMutTys]
    have hprojs_ret_only : ∀ r p, p ∈ (A_out_ret_main r).2 → ∃ σ τ, p = .projLoans σ τ [r] := fun r p hp => by
      obtain ⟨b, _, _, _, rfl⟩ := (hret_b.out_projs_mem r p).mp hp; exact ⟨b.σ, b.τ, rfl⟩
    have hprojs_ext_only : ∀ r p, p ∈ (A_ext r).2 → ∃ σ τ, p = .projBorrows σ τ [r] := fun r p hp => by
      rw [hb.ext_projs_eq] at hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp; exact ⟨b.σ_ext, b.τ, rfl⟩
    have hdisj_base_shr : ∀ r w, w ∈ (A_out_ret_main r).1 ++ (A_ext r).1 →
        ∀ e ∈ paramShrs.flatten, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false := fun r w hw e hei hr_e => by
      rcases List.mem_append.mp hw with hw_out | hw_ext
      · rcases (hret_b.out_mem r w).mp hw_out with ⟨er, her, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · cases hbor : er.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr] <;>
            exact fun heq => hdisj_ri er her e hei heq.symm
        · simp [Val.containsLoanShr]
      · rcases (hb.ext_mem r w).mp hw_ext with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Val.containsLoanShr]
    have hcls_base_cov : ∀ r w, w ∈ (A_out_ret_main r).1 ++ (A_ext r).1 →
        ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs.flatten r := by
      intro r w hw ℓ hc
      rcases List.mem_append.mp hw with hw_out | hw_ext
      · rcases (hret_b.out_mem r w).mp hw_out with ⟨er, her, hr_e, rfl⟩ | ⟨_, _, _, rfl⟩
        · have heq : ℓ = er.ℓ_ret := by
            cases hbor : er.τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsLoanShr] at hc <;> exact hc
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
    have hreq_dom_from_own : ∀ {q_req f_out : FracMap} {A : RegionAbs} {eo ei : List (AbsId × (List DataVal → IProp GF))},
        OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out A eo ei ⊢
          OwnAbsEntryNested γt E L S S_sym ρ₁ ctx₁ q_req f_out A eo ei ∗
          ⌜∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ := by
      intro q_req f_out A eo ei
      dsimp only [OwnAbsEntryNested]
      iintro ⟨Hta, %v_b, %rawH, %appT, %pshH, %pmH, %resH, %⟨hgb, hdom, hno, hex⟩,
        Hraw, Hps, Hpm, Hres, Hinter⟩
      isplitl [Hta Hraw Hps Hpm Hres Hinter]
      · iframe Hta; iexists v_b, rawH, appT, pshH, pmH, resH
        isplitl []; · ipureintro; exact ⟨hgb, hdom, hno, hex⟩
        iframe Hraw Hps Hpm Hres Hinter
      · ipureintro; exact hdom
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
              A_out_ret_pipe A_ext_pipe links p.2,
             mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links p.2]
          else
            [mainRegAbsM nestedInner fd_sym.regions absIds_i pipeIds A_out_ret_main A_ext links p.2]),
            OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁
              (fracsAbsReq A.absId) (fracsAbsOut A.absId) A (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId))) ∗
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
                  A_out_ret_pipe A_ext_pipe links r)
                (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p) ∗
              (∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
                mainInterpM γt E remAbs fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                  (normalizeBackIn (fd_sym.mainInDataTysAt r) b_m)))
          else
            iprop(∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
              outerInterpM γt E resBor resLoan outerChildEdge fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                (normalizeBackIn (fd_sym.retTy.mutBorrowDataTysAt r) b_m)) := by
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
              exact mut_noBor_of_nestedInner_ns hne hws2 hr_ni hregs_r houter_sub hcol_r_ret hm_in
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
              exact mut_noBor_of_nestedInner_ns hne hws2 hr_ni (hregs_p q.1 hq1)
                houter_sub (hcol_r_par q.1 hq1) hq_ll ((beq_iff_eq.mp hm'.2) ▸ hb.mut_nested_props m hm'.1)
            have hpend_bor_nil_r : llbcNestedPendingBorrowsAt r fd_sym.retTy v_ret_llbc = [] := by
              rw [hret_b.pipe_llbc_eq r]
              have hpe := hret_b.pipe_projs_eq r
              rw [hpipe_ret_nil r hr_ni] at hpe
              cases hf : (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
              | nil => rfl
              | cons m ms => rw [hf, List.map_cons] at hpe; cases hpe
            have hret_nmp_r : llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc = [] :=
              (llbcNestedSlotsAt_eq_nil_of_pendingLoans_nil r hpend_bor_nil_r).1
            have hparam_split_mut :
                ((fd_sym.params.zip i.arg_llbcs).flatMap fun q =>
                  llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) =
                ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                  ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) := by
              have hws_p : ((fd_sym.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAt r) = []) ∨
                  ((fd_sym.params.map Prod.snd).all (fun τ => !τ.mayEmitDirectMutProj r) = Bool.true) := by
                have h2 := hws2
                dsimp only [wellShapedNested2Sig] at h2
                rw [hws'] at h2
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
                  Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h2
                rcases (h2.1.2 r (hni_eq ▸ hr_ni)).1.1.2 with h1 | h2'
                · exact .inl h1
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
              fun hvs hlen => hret_pmut r hvs (.inr hret_nmp_r) hlen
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
              · exact hdisj_base_shr r w hw1 e hei hr_e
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
            have hex_out_pipe_to_main :
                extraOutsEval (edgesExtraOuts edges ((lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0)) [] ⊢
                  extraOutsEval (edgesExtraIns edges id_m) [] := by
              let id_p := (lookupRegionAbsId? (pipeIds.zip nestedInner) r).getD 0
              have hfilt_eq : (edges.filter fun e => e.prodId == id_p) = (edges.filter fun e => e.consId == id_m) := by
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
                  · have hni'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.true := hni'
                    have hr'_ni : r' ∈ (toSymbolicFunDecl fd).nestedInnerRegions := List.contains_iff_mem.mp hni'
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
                      have hC_id' : (lookupRegionAbsId? (absIds.zip (toSymbolicFunDecl fd).regions) r').getD 0 = id_m := by
                        rw [← heq_r']; exact hid_eq
                      dsimp only at hC_id; rw [hC_id'] at hC_id; rw [← hC_id] at hc_e; simp at hc_e
                  · have hnf'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.false :=
                      Bool.eq_false_iff.mpr hni'
                    simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                    rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
                · rfl
              dsimp only [edgesExtraOuts, edgesExtraIns]
              rw [extraOutsEval_eq_of_map_snd
                (ys := (edges.filter fun e => e.consId == id_m).map fun e => (e.prodId, e.pred))
                (by rw [hfilt_eq]; simp [List.map_map])]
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
                · have hni'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.true := hni'
                  have hr'_ni : r' ∈ (toSymbolicFunDecl fd).nestedInnerRegions := List.contains_iff_mem.mp hni'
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
                · have hnf'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.false :=
                    Bool.eq_false_iff.mpr hni'
                  simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                  rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
            have halign_r : (llbcMutProjSlotsAt r fd_sym.retTy v_ret_llbc ++
                  llbcNestedRetMutProjSlotsAt r fd_sym.retTy v_ret_llbc) = [] ∨ ls_mut = [] := by
              rcases hlinks_align r hr_ni with hmain_nil | hsym_only
              · left
                have hpl := hret_b.projLoans_len r
                rw [hmain_nil] at hpl
                exact List.eq_nil_of_length_eq_zero hpl.symm
              · right
                cases ls_mut with
                | nil => rfl
                | cons l _ =>
                  exfalso
                  obtain ⟨σ, τ, rfl⟩ := hsym_only l (hls_eq ▸ .head _)
                  obtain ⟨_, _, hc, _⟩ := hmut_l _ (.head _)
                  cases hc
            have hsym_pure_r : ls_sym = [] ∨ LeanDev.ITree.Iris.pureShrM GF Eff = Bool.false := by
              rcases hlinks_sym_pure r hr_ni with hno_sym | hp_f
              · left
                cases ls_sym with
                | nil => rfl
                | cons l _ =>
                  exfalso
                  obtain ⟨σ, τ, rfl⟩ := hsym_l _ (.head _)
                  exact hno_sym _ (hls_eq ▸ List.mem_append_right _ (.head _)) ⟨σ, τ, rfl⟩
              · exact .inr hp_f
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
            have hid_p_ct : ctx₁.childTys (pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds
                fd_sym.outerRegionsOfInner A_out_ret_pipe A_ext_pipe links r).absId = [] :=
              hctx_childTys _ ((hregion_mem_build hr_mem).2 hni)
            dsimp only [pipeRegAbsM] at hid_p_ct
            ihave Hmain_res := main_entry_to_ConcreteAbsInterpMainNestedG
              (E := E) (ρ₁ := ρ₁) (remAbs := remAbs)
              (muts_ret := muts_ret.filter (·.ρ == r)) (muts := muts.filter (·.ρ == r))
              hls_eq hmut_l hsym_l hlinksValid_r (by rw [hlinkTys_r])
              hid_m_ct hid_p_ct (fun _ => rfl)
              hex_in_main hex_out_pipe_to_main hex_out_main
              (hA_out_noBor r) (hA_ext_noLoan r)
              hmut_ret_llbc_r hmut_ret_out_r hmut_ret_r
              hmut_ext_llbc_r hmut_ext_out_r
              (fun m hm => hL_mut m (List.mem_filter.mp hm).1)
              hmut_ext_r (hprojs_ret_only r) (hprojs_ext_only r)
              hpmut_in_r (hret_pshr r) hpmut_out_r (hpshr_ext r S_sym hsym_ctx)
              (hshr_perm_in_fn r) (hshr_perm_out_fn r)
              hreq_le_r hout_sum_r hLS_ret hnd_ret hLS_ext hnd_ext hdisj_ri
              (hret_b.projLoans_len r) (by rw [← hparam_split_mut]; exact hb.projBorrows_len r)
              hdisj_A_shr_r hcls_cov_r halign_r hsym_pure_r $$ [Hmain_abs Hhd_pool]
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
            have hin_eq_r : fd_sym.mainInDataTysAt r =
                fd_sym.retTy.mutBorrowDataTysAt r ++ fd_sym.remSlotTysFor r := by
              dsimp only [FunDecl.mainInDataTysAt]
              rw [hret_nested_nil r hr_ni, List.append_nil]
            have hkp_r : llbcBorrowsOutKPListAtNested r fd_sym.paramKeyPreserving 0 fd_sym.params i.arg_llbcs =
                ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map
                  fun x => (x.1, x.2, (none : Option (LLBC.Val × ShrList))) := by
              change llbcBorrowsOutKPListAtNested r [] 0 fd_sym.params i.arg_llbcs = _
              exact llbcBorrowsOutKPListAtNested_eq_map_none r (by simpa [fd_sym] using hlen_llbcs)
            dsimp only [mainInterpM]
            rw [hkp_r]
            iapply (concreteAbsInterpMainNestedG_pureShr_lift_ns hshr_pure)
            iapply (concreteAbsInterpMainNestedG_normalizeBackIn_ns hret_b.ty_match rfl
              (by rw [hret_nmp_r, List.append_nil]) hrem_dvs_r hin_eq_r)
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
              simpa [fd_sym, hret_nmp_r] using hret_pmut r hvs (.inr hret_nmp_r)
                (by simpa [fd_sym, hret_nmp_r] using hlen)
            have hpshr_in_r : rawShrTokBag (GF := GF) γt
                  (shrTokAt r ((symBs_ret ++ nestedSymBs_ret).flatMap RetSymBLeaf.shrRets)) ∗
                concreteProjShr γt r (adtShrSlotsAt r fd_sym.retTy v_ret_llbc) ⊢
                absProjShrInputs γt S_sym (A_out_ret_main r).2 := by
              simpa [fd_sym, hret_nas_r] using hret_pshr r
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
            have hchild_pack :
                ctx₁.remAbs id_m [] ∗ extraOutsEval (edgesExtraOuts edges id_m) [] ⊢
                  [∗list] ρ_in ∈ nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r),
                    outerChildEdge r ρ_in [] := by
              let waiting := nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains r)
              iintro ⟨Hrem_out, Hex_out⟩
              have hex_part : extraOutsEval (edgesExtraOuts edges id_m) [] ⊢
                  [∗list] ρ_in ∈ waiting,
                    extraOutsEval ((edgesExtraOuts edges id_m).filter fun p =>
                      p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) [] := by
                have hnd_w : (waiting.map fun ρ_in =>
                    (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0).Nodup := by
                  refine hnd_map (hnd_nest.sublist List.filter_sublist) fun a ha b hb heq => ?_
                  exact lookupRegionAbsId?_inj hlenPipe hnd_pipe_i hnd_nest
                    (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 heq
                have hsub_w : ∀ p ∈ edgesExtraOuts edges id_m,
                    p.1 ∈ waiting.map (fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) := by
                  intro p hp
                  obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hp
                  have ⟨he_m, hpm_e⟩ := List.mem_filter.mp he_f
                  obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he_m).2
                  rw [FunDecl.finalSymState_abs, hA_sig_eq] at hC_m
                  obtain ⟨r', _, hC_r'⟩ := List.mem_flatMap.mp hC_m
                  by_cases hni' : nestedInner.contains r' = Bool.true
                  · have hni'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.true := hni'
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
                  · have hnf'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.false :=
                      Bool.eq_false_iff.mpr hni'
                    simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hC_r'
                    rcases hC_r' with rfl; dsimp only at hC_w; cases hC_w
                refine ((extraOutsEval_partition_by_key (hvs := []) Prod.fst hnd_w hsub_w).trans ?_).1
                rw [BI.BigSepL.bigSepL_map]; exact .rfl
              ihave Hex_w := hex_part $$ Hex_out
              have hrem_w : ctx₁.remAbs id_m [] ⊢
                  [∗list] ρ_in ∈ waiting,
                    if waiting = [ρ_in] then ctx₁.remAbs id_m [] else iprop(emp) := by
                cases hw : waiting with
                | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
                | cons w0 ws =>
                  cases ws with
                  | nil =>
                    iintro H; iapply BI.BigSepL.bigSepL_cons.mpr
                    isplitl [H]; · simp only [↓reduceIte]; iexact H
                    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
                  | cons w1 ws' =>
                    iintro _
                    have go_emp : ∀ ws_rem : List RegionVar,
                        (iprop(emp) : IProp GF) ⊢ [∗list] ρ_in ∈ ws_rem,
                          if w0 :: w1 :: ws' = [ρ_in] then ctx₁.remAbs id_m [] else iprop(emp) := by
                      intro ws_rem
                      induction ws_rem with
                      | nil => exact BI.BigSepL.bigSepL_nil.2
                      | cons u us ihu =>
                        iintro _; iapply BI.BigSepL.bigSepL_cons.mpr
                        isplitl []
                        · have hf : ¬ (w0 :: w1 :: ws' = [u]) := by simp
                          simp only [hf, ↓reduceIte]; ipureintro; trivial
                        · iapply ihu; ipureintro; trivial
                    iapply (go_emp (w0 :: w1 :: ws')); ipureintro; trivial
              ihave Hrem_w := hrem_w $$ Hrem_out
              have hsep_pair : ∀ (ws : List RegionVar) (P Q : RegionVar → IProp GF),
                  ([∗list] x ∈ ws, P x) ∗ ([∗list] x ∈ ws, Q x) ⊢ [∗list] x ∈ ws, P x ∗ Q x := by
                intro ws P Q; induction ws with
                | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
                | cons x xs ihx =>
                  iintro ⟨⟨Px, Pxs⟩, ⟨Qx, Qxs⟩⟩; iapply BI.BigSepL.bigSepL_cons.mpr
                  isplitl [Px Qx]
                  · isplitl [Px]
                    · iexact Px
                    · iexact Qx
                  · iapply ihx
                    isplitl [Pxs]
                    · iexact Pxs
                    · iexact Qxs
              ihave Hcomb := hsep_pair waiting _ _ $$ [Hrem_w Hex_w]
              · isplitl [Hrem_w]; · iexact Hrem_w
                · iexact Hex_w
              have hmono : ([∗list] ρ_in ∈ waiting,
                  (if waiting = [ρ_in] then ctx₁.remAbs id_m [] else iprop(emp)) ∗
                  extraOutsEval ((edgesExtraOuts edges id_m).filter fun p =>
                    p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) []) ⊢
                  [∗list] ρ_in ∈ waiting, outerChildEdge r ρ_in [] := by
                refine BI.BigSepL.bigSepL_mono fun {_ _} _ => ?_
                dsimp only [outerChildEdge]; rw [hid_eq]
              iapply hmono; iexact Hcomb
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
            ihave Houter_res := outer_entry_to_ConcreteAbsInterpOuterNestedG
              hid_m_ct hex_in_outer hchild_pack
              (hresBor_out r) (hresLoan_out r) (hA_out_noBor r) (hA_ext_noLoan r)
              (hret_b.mut_llbc r) (hret_b.mut_out r) (hb.mut_llbc r) (hb.mut_ext r) hL_mut
              (hprojs_ret_only r) (hprojs_ext_only r)
              hpmut_in_r hpshr_in_r hpmut_out_r hpshr_out_r
              (hshr_perm_in_fn r) (hshr_perm_out_fn r)
              hreq_le_r hout_sum_r hLS_ret hnd_ret hLS_ext hnd_ext hdisj_ri
              hret_pl_len hext_pb_len (hdisj_base_shr r) (hcls_base_cov r) $$ [Hhd_abs Hhd_pool]
            · isplitl [Hhd_abs]; · iexact Hhd_abs
              · iexact Hhd_pool
            icases Houter_res with ⟨%b_m, %hb_m, Houter_c⟩
            iexists b_m; isplitl []; · ipureintro; exact hb_m
            have hzero_len : (fd_sym.outerChildDataTysAt r).length = 0 := by
              rw [houter_child_nil r hr_not_ni]; rfl
            have hkp_r : llbcBorrowsOutKPListAtNested r fd_sym.paramKeyPreserving 0 fd_sym.params i.arg_llbcs =
                ((fd_sym.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map
                  fun x => (x.1, x.2, (none : Option (LLBC.Val × ShrList))) := by
              change llbcBorrowsOutKPListAtNested r [] 0 fd_sym.params i.arg_llbcs = _
              exact llbcBorrowsOutKPListAtNested_eq_map_none r (by simpa [fd_sym] using hlen_llbcs)
            dsimp only [outerInterpM]
            rw [hzero_len, hkp_r, houter_of_eq]
            iapply (concreteAbsInterpOuterNestedG_pureShr_lift_ns hshr_pure)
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
                  A_out_ret_pipe A_ext_pipe links r)
                (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p) ∗
              (∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
                mainInterpM γt E remAbs fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                  (normalizeBackIn (fd_sym.mainInDataTysAt r) b_m)))
          else
            iprop(∃ b_m, ⌜ρ₁.getBack p.1 = some b_m⌝ ∗
              outerInterpM γt E resBor resLoan outerChildEdge fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r
                (normalizeBackIn (fd_sym.retTy.mutBorrowDataTysAt r) b_m))) ⊢
        ∃ (backs_ps : List (BackClosure Eff)),
          ⌜lookupBacksITree ρ₁ (ps.flatMap fun p =>
            if nestedInner.contains p.2 then [(lookupRegionAbsId? (pipeIds.zip nestedInner) p.2).getD 0, p.1]
            else [p.1]) = some backs_ps⌝ ∗
          ([∗list] entry ∈ pairRegionsWithNestedBacks (ps.map Prod.snd) nestedInner
              (((ps.flatMap fun p =>
                if nestedInner.contains p.2 then [fd_sym.pipeInDataTysAt p.2, fd_sym.mainInDataTysAt p.2]
                else [fd_sym.retTy.mutBorrowDataTysAt p.2]).zip backs_ps).map fun (inTys, b) => normalizeBackIn inTys b),
            let r := entry.1
            if entry.2.1 then
              match entry.2.2 with
              | [b_pipe, b_main] =>
                  iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge fd_sym i.arg_llbcs v_ret_llbc r b_pipe ∗
                    mainInterpM γt E remAbs fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main)
              | _ => iprop(False)
            else
              match entry.2.2 with
              | [b_main] =>
                  outerInterpM γt E resBor resLoan outerChildEdge fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main
              | _ => iprop(False)) := by
      intro ps hps
      induction ps with
      | nil =>
        iintro _; iexists []; isplitl []; · ipureintro; rfl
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
        have hid_eq : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) r).getD 0 = id_m := by
          rw [← (Prod.mk.inj hzk).2, lookupRegionAbsId?_zip_getElem_main hlenAbs_i hnodupReg k hk_a hk_r]
          exact (Prod.mk.inj hzk).1
        iintro ⟨Hhd_1, Htl_1⟩
        icases ih (fun q hq => hps q (.tail _ hq)) $$ Htl_1 with ⟨%bs_tl, %hlook_tl, Htl_res⟩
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
              (fun p => giveBackDataTy? [r] p.2) = fd_sym.pipeInDataTysAt r := by
            rw [llbcNestedPendingLoansListAt_tys_eq r htm_args (by simpa [fd_sym] using hlen_llbcs),
              FunDecl.pipeInDataTysAt, hret_nested_nil r hr_ni, List.append_nil]
          have houter_nil : ∀ p ∈ outerParents, p.2 = 0 := fun p hp => by
            obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.mp hp
            have hρ'_out : ρ' ∈ fd_sym.outerRegionsOfInner r := by
              rw [houter_of_eq]; exact (List.mem_filter.mp hρ').1
            rw [houter_child_nil ρ' (houter_sub r hr_ni ρ' hρ'_out).2]; rfl
          have hpipe_mem := (hregion_mem_build hr_mem).2 hni
          have hpipe_ret_r := hpipe_ret_nil r hr_ni
          have hpipe_out_empty : fracsAbsOut id_p = FracMap.empty := by
            funext ℓ
            have hco := hfrac_out_cov _ hpipe_mem ℓ
            have hf : (pipeRegAbsM nestedInner fd_sym.regions absIds_i pipeIds fd_sym.outerRegionsOfInner
                A_out_ret_pipe A_ext_pipe links r).containsBorrowShrRes ℓ = Bool.false := by
              dsimp only [pipeRegAbsM, RegionAbs.containsBorrowShrRes]
              rw [List.any_eq_false]
              intro w hw
              obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw
              cases l <;> simp [InternalLink.pipeVals] at hlw; cases hlw; simp [Val.containsBorrowShrRes]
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
          have hchild_extract :
              ([∗list] p ∈ outerParents, outerChildEdge p.1 r []) ⊢
                ([∗list] cid ∈ ((fd_sym.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds_i.zip fd_sym.regions))),
                  ctx₁.remAbs cid []) ∗ extraOutsEval (edgesExtraIns edges id_p) [] := by
            let outerWaits := (fd_sym.outerRegionsOfInner r).filterMap (lookupRegionAbsId? (absIds_i.zip fd_sym.regions))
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
            iintro Hedges_op
            irevert Hedges_op; dsimp only [outerChildEdge]; iintro Hedges_op
            icases BI.BigSepL.bigSepL_sep_eqv.1 $$ Hedges_op with ⟨Hrem_op, Hex_op⟩
            isplitl [Hrem_op]
            · have hrem_mono_1 : ([∗list] p ∈ outerParents,
                  if nestedInner.filter (fun r_in => (outerOf r_in).contains p.1) = [r] then
                    ctx₁.remAbs ((lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0) []
                  else iprop(emp)) ⊢@{IProp GF}
                  [∗list] cid ∈ outerParents.map (fun p => (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0),
                    ctx₁.remAbs cid [] := by
                conv => rhs; rw [BI.BigSepL.bigSepL_map]
                refine BI.BigSepL.bigSepL_mono (PROP := IProp GF) (l := outerParents) fun {_ q} hq_m => ?_
                have hq := List.mem_of_getElem? hq_m
                obtain ⟨ρ_out, hρ_out_f, rfl⟩ := List.mem_map.mp hq
                have hρ_out_m := List.mem_filter.mp hρ_out_f
                have hρ_out_not_ni : ρ_out ∉ nestedInner :=
                  (houter_sub r hr_ni ρ_out (houter_of_eq ▸ hρ_out_m.1)).2
                have hr_w : r ∈ nestedInner.filter (fun r_in => (outerOf r_in).contains ρ_out) :=
                  List.mem_filter.mpr ⟨hr_ni, List.contains_iff_mem.mpr hρ_out_m.1⟩
                by_cases hw1 : (nestedInner.filter fun r_in => (outerOf r_in).contains ρ_out).length = 1
                · have hw_eq : nestedInner.filter (fun r_in => (outerOf r_in).contains ρ_out) = [r] := by
                    cases hflt : nestedInner.filter (fun r_in => (outerOf r_in).contains ρ_out) with
                    | nil => rw [hflt] at hr_w; cases hr_w
                    | cons w0 ws =>
                      cases ws with
                      | nil =>
                        rw [hflt] at hr_w
                        rcases List.mem_singleton.mp hr_w with rfl; rfl
                      | cons _ _ => rw [hflt] at hw1; simp at hw1
                  rw [hw_eq]; simp only [↓reduceIte]; exact .rfl
                · have hw1' : ((toSymbolicFunDecl fd).nestedInnerRegions.filter
                      fun ρ_in => ((toSymbolicFunDecl fd).outerRegionsOfInner ρ_in).contains ρ_out).length ≠ 1 := by
                    rw [houter_of_eq]; exact hw1
                  have hmw := hmulti_wait_emp ρ_out hρ_out_not_ni hw1' []
                  by_cases hweq : nestedInner.filter (fun r_in => (outerOf r_in).contains ρ_out) = [r]
                  · rw [hweq]; simp only [↓reduceIte]; exact .rfl
                  · simp only [hweq, ↓reduceIte]; exact BI.affine.trans hmw
              iapply (hrem_mono_1.trans (BI.BigSepL.bigSepL_perm hwaits_perm).2)
              iexact Hrem_op
            · have hcov_in : ∀ e ∈ edges, e.consId = id_p →
                  e.prodId ∈ outerParents.map fun p => (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0 := by
                intro e he hce
                obtain ⟨C, hC_m, hC_id, hC_w⟩ := (hedges_wf e he).2
                rw [FunDecl.finalSymState_abs] at hC_m
                have heq_C := hzip_A hC_m hpipe_mem (by dsimp only [pipeRegAbsM]; rw [hC_id, hce])
                subst heq_C
                dsimp only [pipeRegAbsM] at hC_w
                exact hwaits_perm.subset hC_w
              have hperm_edges := edges_flatMap_filter_perm id_p edges _ hnd_op hcov_in
              have hex_flat : ∀ ps : List (RegionVar × Nat),
                  ([∗list] p ∈ ps,
                    extraOutsEval ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0)).filter
                      fun q => q.1 == id_p) []) ⊣⊢
                  [∗list] e ∈ (ps.flatMap fun p =>
                    edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0) &&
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
                  refine (extraOutsEval_eq_bigSepL _ _).trans ?_
                  rw [BI.BigSepL.bigSepL_map, List.filter_filter]
                  dsimp only [Function.comp_def]
                  have hfeq : (edges.filter fun e => ((e.consId == id_p) &&
                      (e.prodId == (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0))) =
                      (edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0) &&
                        (e.consId == id_p)) := by
                    apply List.filter_congr; intro e _; simp [Bool.and_comm]
                  rw [hfeq]; exact .rfl
              have hperm_map : (outerParents.flatMap fun p =>
                    edges.filter fun e => (e.prodId == (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0) &&
                      (e.consId == id_p)).Perm
                  (edges.filter fun e => e.consId == id_p) := by
                rw [List.flatMap_map] at hperm_edges
                exact hperm_edges
              have hex_ent : ([∗list] p ∈ outerParents,
                  extraOutsEval ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds_i.zip fd_sym.regions) p.1).getD 0)).filter
                    fun q => q.1 == id_p) []) ⊢ extraOutsEval (edgesExtraIns edges id_p) [] := by
                have hmap_ex : ([∗list] p ∈ (edges.filter fun e => e.consId == id_p).map
                      (fun (e : HandoffEdge GF) => (e.prodId, e.pred)), p.2 []) =
                    [∗list] e ∈ edges.filter (fun e => e.consId == id_p), e.pred [] := by
                  rw [BI.BigSepL.bigSepL_map]
                refine (hex_flat outerParents).1.trans ((BI.BigSepL.bigSepL_perm hperm_map).1.trans ?_)
                rw [← hmap_ex]; dsimp only [edgesExtraIns]; exact (extraOutsEval_eq_bigSepL _ _).2
              iapply hex_ent
              iexact Hex_op
          irevert Hpipe_abs; dsimp only [pipeRegAbsM]
          rw [hpipe_ret_r, List.nil_append, hpipe_req_empty, hpipe_out_empty]
          iintro Hpipe_abs
          ihave Hpipe_res := pipe_entry_to_ConcreteAbsInterpPipeG
            (resBor := resBor) (resLoan := resLoan) (remAbs := remAbs) (outerChildEdge := outerChildEdge)
            (pureShr := !fd_sym.emitBack)
            hls_eq hmut_l hsym_l (hlinksValid r hr_ni) (by rw [hlinkTys r hr_ni]) hpipe_ext_eq
            hpending_eq hpending_tys (hresBor_in r) houter_nil (fun _ => rfl)
            (fun cid hcid => by
              obtain ⟨ρ', hρ', hget⟩ := List.mem_filterMap.mp hcid
              have hρ'_reg := (houter_sub r hr_ni ρ' (houter_of_eq ▸ hρ')).1
              have hid_eq' : (lookupRegionAbsId? (absIds_i.zip fd_sym.regions) ρ').getD 0 = cid := by
                rw [hget]; rfl
              have hct := hctx_childTys _ (hregion_mem_build hρ'_reg).1
              dsimp only [mainRegAbsM] at hct
              rwa [hid_eq'] at hct)
            (hctx_childTys _ hpipe_mem) hchild_extract $$ Hpipe_abs
          icases Hpipe_res with ⟨%b_p, %hb_p, Hpipe_c⟩
          iexists (b_p :: b_m :: bs_tl)
          isplitl []
          · ipureintro
            rw [List.flatMap_cons, hni]
            simp only [↓reduceIte, List.cons_append, List.nil_append]
            rw [lookupBacksITree_eq_some_iff] at hlook_tl ⊢
            exact .cons hb_p (.cons hb_m hlook_tl)
          · simp only [List.map_cons, List.flatMap_cons, hni, ↓reduceIte, List.cons_append,
              List.nil_append, List.zip_cons_cons,
              pairRegionsWithNestedBacks]
            iapply BI.BigSepL.bigSepL_cons.mpr
            dsimp only
            simp only [↓reduceIte]
            have hpend_bor_nil_r : llbcNestedPendingBorrowsAt r fd_sym.retTy v_ret_llbc = [] := by
              rw [hret_b.pipe_llbc_eq r]
              have hpe := hret_b.pipe_projs_eq r
              rw [hpipe_ret_nil r hr_ni] at hpe
              cases hf : (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
              | nil => rfl
              | cons m ms => rw [hf, List.map_cons] at hpe; cases hpe
            isplitl [Hpipe_c Hmain_c]
            · isplitl [Hpipe_c]
              · dsimp only [pipeInterpM]; rw [hpend_bor_nil_r, houter_of_eq]; iexact Hpipe_c
              · iexact Hmain_c
            · iexact Htl_res
        · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
          irevert Hhd_1; dsimp only; simp only [hnf, Bool.false_eq_true, ↓reduceIte]; iintro Hhd_1
          icases Hhd_1 with ⟨%b_m, %hb_m, Houter_c⟩
          iexists b_m :: bs_tl
          isplitl []
          · ipureintro
            simp only [List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte, List.cons_append,
              List.nil_append]
            rw [lookupBacksITree_eq_some_iff] at hlook_tl ⊢
            exact .cons hb_m hlook_tl
          · simp only [List.map_cons, List.flatMap_cons, hnf, Bool.false_eq_true, ↓reduceIte,
              List.cons_append, List.nil_append, List.zip_cons_cons,
              pairRegionsWithNestedBacks]
            iapply BI.BigSepL.bigSepL_cons.mpr
            dsimp only
            simp only [Bool.false_eq_true, ↓reduceIte]
            isplitl [Houter_c]; · iexact Houter_c
            · iexact Htl_res
    ihave Hpass2_res := hpass2 (absIds_i.zip fd_sym.regions) (fun _ h => h) $$ Hpass1_res
    icases Hpass2_res with ⟨%backs, %hlook, Hbacks_res⟩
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
      rw [hzip_fm absIds_i (toSymbolicFunDecl fd).regions hlenAbs_i]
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
      · have hni' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.true := hni
        rw [show (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.true from hni']
        simp only [↓reduceIte, List.map_cons, List.map_nil]
        exact congrArg (fun x => [_, x]) hid_eq
      · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        rw [show (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.false from hnf]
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
        · have hni' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.true := hni
          rw [show (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.true from hni']
          simp only [↓reduceIte, List.length_cons, List.length_nil]
        · have hnf : nestedInner.contains r = Bool.false := Bool.eq_false_iff.mpr hni
          rw [show (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.false from hnf]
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
    have hnorm_eq : normalizeFinalBacksNested fd_sym backs =
        (((absIds_i.zip fd_sym.regions).flatMap fun p =>
          if nestedInner.contains p.2 then [fd_sym.pipeInDataTysAt p.2, fd_sym.mainInDataTysAt p.2]
          else [fd_sym.retTy.mutBorrowDataTysAt p.2]).zip backs).map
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
      have hlen_eq_b : backs.length = fd_sym.nestedBackInDataTysList.length := hbacks_len.trans hlen_in.symm
      rw [show (if backs.length = fd_sym.nestedBackInDataTysList.length then
          (fd_sym.nestedBackInDataTysList.zip backs).map (fun x => normalizeBackIn x.1 x.2) else backs) =
          (fd_sym.nestedBackInDataTysList.zip backs).map (fun x => normalizeBackIn x.1 x.2) from by
        rw [hlen_eq_b]; simp only [↓reduceIte], hinTys_eq]
    iexists backs
    isplitl []
    · ipureintro
      refine ⟨by rw [hhasMut]; simp only [↓reduceIte]; exact hbacks_len, ?_⟩
      rw [← hflat_eq, ← hA_sig_eq]; exact hlook'
    · rw [hhasMut]; simp only [↓reduceIte]
      have hpair_eq : pairRegionsWithNestedBacks ((absIds_i.zip fd_sym.regions).map Prod.snd) nestedInner
          (normalizeFinalBacksNested fd_sym backs) =
          pairRegionsWithNestedBacks fd_sym.regions nestedInner (normalizeFinalBacksNested fd_sym backs) := by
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

private theorem concreteAbsInterpPipeG_adapt_drop_take
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (r : RegionVar)
    (pendingLoansIn : List (LLBC.Loan × LLBCSharp.Ty))
    (outerParents : List (RegionVar × Nat))
    (remTysLen : Nat)
    (b_pipe : BackClosure Eff) (pureShr : Bool) :
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge r
      pendingLoansIn outerParents [] remTysLen b_pipe pureShr ⊢
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge r
      pendingLoansIn outerParents [] remTysLen
      (fun pipeIns => LeanDev.ITree.ITree.bind (b_pipe pipeIns) fun outs =>
        .ret (outs.drop remTysLen ++ outs.take remTysLen))
      pureShr := by
  iintro H
  dsimp only [ConcreteAbsInterpPipeG] at *
  isplit
  · iintro %hpure Hpin_shr
    ihave H1 := BI.and_elim_l $$ H
    iapply H1 $$ %hpure Hpin_shr
  · iintro %pipeIns %Φ_panic %Ψ %hlen Hwp_bind Hpin Hchild
    irevert Hwp_bind
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_bind_eq]
    iintro Hwp
    ihave H2 := BI.and_elim_r $$ H
    imod H2 $$ %pipeIns %Φ_panic
      %(fun outs => LeanDev.ITree.Iris.wpMWith E Φ_panic
        (.ret (outs.drop remTysLen ++ outs.take remTysLen)) Ψ)
      %hlen Hwp Hpin Hchild with ⟨%pipeOuts, %hlen_po, Hwp_ret, Hpend_out, Hrem⟩
    have hpo_len : pipeOuts.length = remTysLen := by
      dsimp only [List.filterMap, List.length] at hlen_po
      omega
    have hdrop_take : pipeOuts.drop remTysLen ++ pipeOuts.take remTysLen = pipeOuts := by
      rw [List.drop_of_length_le (Nat.le_of_eq hpo_len),
        List.take_of_length_le (Nat.le_of_eq hpo_len), List.nil_append]
    irevert Hwp_ret
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_ret, hdrop_take]
    iintro HΨ_fupd
    imod HΨ_fupd with HΨ
    imodintro
    iexists pipeOuts
    isplitl []; · ipureintro; exact hlen_po
    iframe HΨ Hpend_out Hrem

private theorem adaptFinalBacksNested_pairRegions_lift
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (fd : FunDecl) (Ω₁ : State) (arg_llbcs : List LLBC.Val)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (v_ret_llbc : LLBC.Val) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (absIds pipeIds : List AbsId)
    (hpipe_nil : ∀ r ∈ fd.nestedInnerRegions, fd.retTy.nestedMutInnerDataTysAt r = [])
    (hperm_eq : ∀ r ∈ fd.nestedInnerRegions,
      permMainNestedIn fd Ω₁ ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0) r = id)
    (houter_nil : ∀ r ∉ fd.nestedInnerRegions, ∀ inVals, outerChildValsFor fd r inVals = [])
    (hpend_bor_nil : ∀ r ∈ fd.nestedInnerRegions,
      llbcNestedPendingBorrowsAt r fd.retTy v_ret_llbc = [])
    (backs : List (BackClosure Eff))
    (hlen_b : backs.length = fd.nestedBackInDataTysList.length) :
    let allAbsIds := fd.regions.flatMap fun ρ =>
      if fd.nestedInnerRegions.contains ρ then
        [(lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0,
         (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0]
      else [(lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0]
    (adaptFinalBacksNested fd Ω₁ allAbsIds backs).length = backs.length ∧
    (([∗list] entry ∈ pairRegionsWithNestedBacks fd.regions fd.nestedInnerRegions
          (normalizeFinalBacksNested fd backs),
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] =>
              iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge fd arg_llbcs v_ret_llbc r b_pipe ∗
                mainInterpM γt E remAbs fd arg_llbcs shrArgs v_ret_llbc shrRets r b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] =>
              outerInterpM γt E resBor resLoan outerChildEdge fd arg_llbcs shrArgs v_ret_llbc shrRets r b_main
          | _ => iprop(False)) ⊢
      ([∗list] entry ∈ pairRegionsWithNestedBacks fd.regions fd.nestedInnerRegions
          (normalizeFinalBacksNested fd (adaptFinalBacksNested fd Ω₁ allAbsIds backs)),
        let r := entry.1
        if entry.2.1 then
          match entry.2.2 with
          | [b_pipe, b_main] =>
              iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge fd arg_llbcs v_ret_llbc r b_pipe ∗
                mainInterpM γt E remAbs fd arg_llbcs shrArgs v_ret_llbc shrRets r b_main)
          | _ => iprop(False)
        else
          match entry.2.2 with
          | [b_main] =>
              outerInterpM γt E resBor resLoan outerChildEdge fd arg_llbcs shrArgs v_ret_llbc shrRets r b_main
          | _ => iprop(False))) := by
  intro allAbsIds
  by_cases hne_e : fd.nestedInnerRegions.isEmpty = Bool.true
  · simp only [adaptFinalBacksNested, hne_e, ↓reduceIte]
    exact ⟨trivial, by iintro H; iexact H⟩
  · have hne_f : fd.nestedInnerRegions.isEmpty = Bool.false := Bool.eq_false_iff.mpr hne_e
    have hpair_cons_true : ∀ (r0 : RegionVar) (rs0 : List RegionVar) (b0 b1 : BackClosure Eff)
        (bs0 : List (BackClosure Eff)), fd.nestedInnerRegions.contains r0 = Bool.true →
        pairRegionsWithNestedBacks (r0 :: rs0) fd.nestedInnerRegions (b0 :: b1 :: bs0) =
          (r0, Bool.true, [b0, b1]) :: pairRegionsWithNestedBacks rs0 fd.nestedInnerRegions bs0 := by
      intro r0 rs0 b0 b1 bs0 hr0
      dsimp only [pairRegionsWithNestedBacks]; rw [hr0]; rfl
    have hpair_cons_false : ∀ (r0 : RegionVar) (rs0 : List RegionVar) (b0 : BackClosure Eff)
        (bs0 : List (BackClosure Eff)), fd.nestedInnerRegions.contains r0 = Bool.false →
        pairRegionsWithNestedBacks (r0 :: rs0) fd.nestedInnerRegions (b0 :: bs0) =
          (r0, Bool.false, [b0]) :: pairRegionsWithNestedBacks rs0 fd.nestedInnerRegions bs0 := by
      intro r0 rs0 b0 bs0 hr0
      dsimp only [pairRegionsWithNestedBacks]; rw [hr0]; rfl
    have his_eq : ∀ r ∈ fd.regions, isNestedInnerRegion fd.params fd.retTy r = fd.nestedInnerRegions.contains r := by
      intro r hr
      cases hc : isNestedInnerRegion fd.params fd.retTy r with
      | true => exact (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hr, hc⟩)).symm
      | false =>
        symm; by_cases hm : fd.nestedInnerRegions.contains r = Bool.true
        · have hmem := List.contains_iff_mem.mp hm
          rw [(List.mem_filter.mp hmem).2] at hc; cases hc
        · exact Bool.eq_false_iff.mpr hm
    let entryProp : RegionVar × Bool × List (BackClosure Eff) → IProp GF := fun entry =>
      let r := entry.1
      if entry.2.1 then
        match entry.2.2 with
        | [b_pipe, b_main] =>
            iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge fd arg_llbcs v_ret_llbc r b_pipe ∗
              mainInterpM γt E remAbs fd arg_llbcs shrArgs v_ret_llbc shrRets r b_main)
        | _ => iprop(False)
      else
        match entry.2.2 with
        | [b_main] =>
            outerInterpM γt E resBor resLoan outerChildEdge fd arg_llbcs shrArgs v_ret_llbc shrRets r b_main
        | _ => iprop(False)
    have go : ∀ (rs : List RegionVar) (ids : List AbsId) (bs : List (BackClosure Eff)),
        (∀ r ∈ rs, r ∈ fd.regions) →
        ids = (rs.flatMap fun ρ =>
          if fd.nestedInnerRegions.contains ρ then
            [(lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0,
             (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0]
          else [(lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0]) →
        bs.length = (rs.flatMap fun ρ =>
          if isNestedInnerRegion fd.params fd.retTy ρ then
            [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
          else [fd.retTy.mutBorrowDataTysAt ρ]).length →
        (adaptFinalBacksNestedAux fd Ω₁ rs ids bs).length = bs.length ∧
        (([∗list] entry ∈ pairRegionsWithNestedBacks rs fd.nestedInnerRegions
              (((rs.flatMap fun ρ =>
                  if isNestedInnerRegion fd.params fd.retTy ρ then
                    [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
                  else [fd.retTy.mutBorrowDataTysAt ρ]).zip bs).map
                  (fun (inTys, b) => normalizeBackIn inTys b)),
            entryProp entry) ⊢
         ([∗list] entry ∈ pairRegionsWithNestedBacks rs fd.nestedInnerRegions
              (((rs.flatMap fun ρ =>
                  if isNestedInnerRegion fd.params fd.retTy ρ then
                    [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
                  else [fd.retTy.mutBorrowDataTysAt ρ]).zip (adaptFinalBacksNestedAux fd Ω₁ rs ids bs)).map
                  (fun (inTys, b) => normalizeBackIn inTys b)),
            entryProp entry)) := by
      intro rs
      induction rs with
      | nil =>
        intro ids bs _ hids hbs
        simp only [List.flatMap_nil, List.length_nil] at hbs
        cases bs with
        | nil =>
          simp only [adaptFinalBacksNestedAux, List.length_nil]
          exact ⟨trivial, by iintro H; iexact H⟩
        | cons => simp at hbs
      | cons r rs' ih =>
        intro ids bs hsub hids hbs
        have hr_mem : r ∈ fd.regions := hsub r (.head _)
        have hsub' : ∀ x ∈ rs', x ∈ fd.regions := fun x hx => hsub x (.tail _ hx)
        have hni_eq := his_eq r hr_mem
        cases rs' with
        | nil =>
          by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
          · have hni_m : r ∈ fd.nestedInnerRegions := List.contains_iff_mem.mp hni
            have his_t : isNestedInnerRegion fd.params fd.retTy r = Bool.true := hni_eq.trans hni
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hni, his_t, ↓reduceIte,
              List.length_cons, List.length_nil] at hids hbs
            rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
            · simp at hbs
            · simp at hbs
            · cases bs_tl with
              | cons => simp at hbs
              | nil =>
                rw [hids]
                dsimp only [adaptFinalBacksNestedAux]
                rw [his_t]; simp only [↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                rw [his_t]; simp only [↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
                  List.map_cons, List.map_nil]
                have hp_eq : normalizeBackIn (fd.pipeInDataTysAt r)
                    (fun pipeIns => LeanDev.ITree.ITree.bind (b_p (pipeIns.take (fd.pipeInPendLenAt r))) fun outs =>
                      .ret (outs.drop (fd.remSlotTysFor r).length ++ outs.take (fd.remSlotTysFor r).length)) =
                    (fun pipeIns => LeanDev.ITree.ITree.bind (normalizeBackIn (fd.pipeInDataTysAt r) b_p pipeIns) fun outs =>
                      .ret (outs.drop (fd.remSlotTysFor r).length ++ outs.take (fd.remSlotTysFor r).length)) := by
                  funext pipeIns
                  dsimp only [normalizeBackIn]
                  have ht_len : (toDataTupleD (fd.pipeInDataTysAt r) (fromDataTupleD (fd.pipeInDataTysAt r) pipeIns)).length =
                      fd.pipeInPendLenAt r := by
                    rw [toDataTupleD_length, FunDecl.pipeInDataTysAt, hpipe_nil r hni_m, List.append_nil]
                  rw [List.take_of_length_le (Nat.le_of_eq ht_len)]
                have hm_eq : (fun mainIns => b_m (permMainNestedIn fd Ω₁
                    ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0) r mainIns)) = b_m := by
                  funext mainIns; rw [hperm_eq r hni_m]; rfl
                refine ⟨rfl, ?_⟩
                rw [hpair_cons_true _ _ _ _ _ hni, hpair_cons_true _ _ _ _ _ hni,
                  BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_cons.to_eq]
                iintro ⟨Hhead, Hnil⟩
                isplitl [Hhead]
                · dsimp only [entryProp]
                  simp only [↓reduceIte]
                  icases Hhead with ⟨Hpipe, Hmain⟩
                  isplitl [Hpipe]
                  · rw [hp_eq]
                    dsimp only [pipeInterpM]
                    rw [hpend_bor_nil r hni_m]
                    iapply (concreteAbsInterpPipeG_adapt_drop_take γt E resBor resLoan remAbs outerChildEdge r
                      _ _ (fd.remSlotTysFor r).length (normalizeBackIn (fd.pipeInDataTysAt r) b_p) (!fd.emitBack))
                    iexact Hpipe
                  · rw [hm_eq]; iexact Hmain
                · iexact Hnil
          · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
            have his_f : isNestedInnerRegion fd.params fd.retTy r = Bool.false := hni_eq.trans hnf
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hnf, his_f,
              Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hids hbs
            rcases bs with _ | ⟨b_m, bs_tl⟩
            · simp at hbs
            · cases bs_tl with
              | cons => simp at hbs
              | nil =>
                rw [hids]
                dsimp only [adaptFinalBacksNestedAux]
                rw [his_f]; simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil]
                rw [his_f]; simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_right,
                  List.map_cons, List.map_nil]
                have ho_eq : (fun inVals => LeanDev.ITree.ITree.bind (b_m inVals) fun outVals =>
                    .ret (outVals ++ outerChildValsFor fd r inVals)) = b_m := by
                  funext inVals
                  simp only [houter_nil r (fun hm => hni (List.contains_iff_mem.mpr hm)) inVals, List.append_nil]
                  exact LeanDev.ITree.bind_ret_right _
                rw [ho_eq]
                exact ⟨rfl, by iintro H; iexact H⟩
        | cons r₁ rs'' =>
          have hids_tail_ne : ∀ (x : RegionVar) (xs : List RegionVar),
              ∃ i₀ is₀, ((x :: xs).flatMap fun ρ =>
                if fd.nestedInnerRegions.contains ρ then
                  [(lookupRegionAbsId? (pipeIds.zip fd.nestedInnerRegions) ρ).getD 0,
                   (lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0]
                else [(lookupRegionAbsId? (absIds.zip fd.regions) ρ).getD 0]) =
                i₀ :: is₀ := by
            intro x xs
            rw [List.flatMap_cons]
            by_cases hc : fd.nestedInnerRegions.contains x = Bool.true
            · simp only [hc, ↓reduceIte]; exact ⟨_, _, rfl⟩
            · have hcf : fd.nestedInnerRegions.contains x = Bool.false := Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, _, rfl⟩
          have hbs_tail_ge : ∀ (x : RegionVar) (xs : List RegionVar) (bs_t : List (BackClosure Eff)),
              bs_t.length = ((x :: xs).flatMap fun ρ =>
                if isNestedInnerRegion fd.params fd.retTy ρ then
                  [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
                else [fd.retTy.mutBorrowDataTysAt ρ]).length →
              ∃ b₀ bs₀, bs_t = b₀ :: bs₀ := by
            intro x xs bs_t hl
            rw [List.flatMap_cons] at hl
            by_cases hx : isNestedInnerRegion fd.params fd.retTy x = Bool.true
            · simp [hx] at hl; cases bs_t with | nil => simp at hl | cons a b => exact ⟨a, b, rfl⟩
            · have hxf : isNestedInnerRegion fd.params fd.retTy x = Bool.false := Bool.eq_false_iff.mpr hx
              simp [hxf] at hl; cases bs_t with | nil => simp at hl | cons a b => exact ⟨a, b, rfl⟩
          by_cases hni : fd.nestedInnerRegions.contains r = Bool.true
          · have hni_m : r ∈ fd.nestedInnerRegions := List.contains_iff_mem.mp hni
            have his_t : isNestedInnerRegion fd.params fd.retTy r = Bool.true := hni_eq.trans hni
            rw [List.flatMap_cons, hni] at hids
            rw [List.flatMap_cons, his_t] at hbs
            simp only [↓reduceIte, List.cons_append, List.nil_append, List.length_cons] at hids hbs
            rcases bs with _ | ⟨b_p, _ | ⟨b_m, bs_tl⟩⟩
            · simp at hbs
            · simp at hbs
            · have hlen_tl : bs_tl.length = ((r₁ :: rs'').flatMap fun ρ =>
                  if isNestedInnerRegion fd.params fd.retTy ρ then
                    [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
                  else [fd.retTy.mutBorrowDataTysAt ρ]).length := by
                simp only [List.length_cons] at hbs; omega
              obtain ⟨ih_len, ih_sep⟩ := ih _ bs_tl hsub' rfl hlen_tl
              rw [hids]
              dsimp only [adaptFinalBacksNestedAux]
              rw [his_t]; simp only [↓reduceIte]
              have hp_eq : normalizeBackIn (fd.pipeInDataTysAt r)
                  (fun pipeIns => LeanDev.ITree.ITree.bind (b_p (pipeIns.take (fd.pipeInPendLenAt r))) fun outs =>
                    .ret (outs.drop (fd.remSlotTysFor r).length ++ outs.take (fd.remSlotTysFor r).length)) =
                  (fun pipeIns => LeanDev.ITree.ITree.bind (normalizeBackIn (fd.pipeInDataTysAt r) b_p pipeIns) fun outs =>
                    .ret (outs.drop (fd.remSlotTysFor r).length ++ outs.take (fd.remSlotTysFor r).length)) := by
                funext pipeIns
                dsimp only [normalizeBackIn]
                have ht_len : (toDataTupleD (fd.pipeInDataTysAt r) (fromDataTupleD (fd.pipeInDataTysAt r) pipeIns)).length =
                    fd.pipeInPendLenAt r := by
                  rw [toDataTupleD_length, FunDecl.pipeInDataTysAt, hpipe_nil r hni_m, List.append_nil]
                rw [List.take_of_length_le (Nat.le_of_eq ht_len)]
              have hm_eq : (fun mainIns => b_m (permMainNestedIn fd Ω₁
                  ((lookupRegionAbsId? (absIds.zip fd.regions) r).getD 0) r mainIns)) = b_m := by
                funext mainIns; rw [hperm_eq r hni_m]; rfl
              refine ⟨by dsimp only [List.length]; rw [ih_len], ?_⟩
              rw [List.flatMap_cons, his_t]
              simp only [↓reduceIte, List.cons_append, List.nil_append, List.zip_cons_cons, List.map_cons]
              rw [hpair_cons_true _ _ _ _ _ hni, hpair_cons_true _ _ _ _ _ hni,
                BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_cons.to_eq]
              iintro ⟨Hhead, Htl⟩
              isplitl [Hhead]
              · dsimp only [entryProp]
                simp only [↓reduceIte]
                icases Hhead with ⟨Hpipe, Hmain⟩
                isplitl [Hpipe]
                · rw [hp_eq]
                  dsimp only [pipeInterpM]
                  rw [hpend_bor_nil r hni_m]
                  iapply (concreteAbsInterpPipeG_adapt_drop_take γt E resBor resLoan remAbs outerChildEdge r
                    _ _ (fd.remSlotTysFor r).length (normalizeBackIn (fd.pipeInDataTysAt r) b_p) (!fd.emitBack))
                  iexact Hpipe
                · rw [hm_eq]; iexact Hmain
              · iapply ih_sep; iexact Htl
          · have hnf : fd.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
            have his_f : isNestedInnerRegion fd.params fd.retTy r = Bool.false := hni_eq.trans hnf
            rw [List.flatMap_cons, hnf] at hids
            rw [List.flatMap_cons, his_f] at hbs
            simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
              List.length_cons] at hids hbs
            obtain ⟨i₁, is₁, hids_t⟩ := hids_tail_ne r₁ rs''
            cases bs with
            | nil => simp at hbs
            | cons b_m bs_tl =>
              have hlen_tl : bs_tl.length = ((r₁ :: rs'').flatMap fun ρ =>
                  if isNestedInnerRegion fd.params fd.retTy ρ then
                    [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
                  else [fd.retTy.mutBorrowDataTysAt ρ]).length := by
                simp only [List.length_cons] at hbs; omega
              obtain ⟨b₁, bs₁, hbs_t⟩ := hbs_tail_ge r₁ rs'' bs_tl hlen_tl
              obtain ⟨ih_len, ih_sep⟩ := ih (i₁ :: is₁) (b₁ :: bs₁) hsub' hids_t.symm (hbs_t ▸ hlen_tl)
              rw [hids, hids_t, hbs_t]
              dsimp only [adaptFinalBacksNestedAux]
              rw [his_f]; simp only [Bool.false_eq_true, ↓reduceIte]
              have ho_eq : (fun inVals => LeanDev.ITree.ITree.bind (b_m inVals) fun outVals =>
                  .ret (outVals ++ outerChildValsFor fd r inVals)) = b_m := by
                funext inVals
                simp only [houter_nil r (fun hm => hni (List.contains_iff_mem.mpr hm)) inVals, List.append_nil]
                exact LeanDev.ITree.bind_ret_right _
              refine ⟨by dsimp only [List.length]; rw [ih_len]; rfl, ?_⟩
              have hfm : ((r :: r₁ :: rs'').flatMap fun ρ =>
                  if isNestedInnerRegion fd.params fd.retTy ρ then
                    [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
                  else [fd.retTy.mutBorrowDataTysAt ρ]) =
                  fd.retTy.mutBorrowDataTysAt r :: ((r₁ :: rs'').flatMap fun ρ =>
                    if isNestedInnerRegion fd.params fd.retTy ρ then
                      [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
                    else [fd.retTy.mutBorrowDataTysAt ρ]) := by
                rw [List.flatMap_cons, his_f]; rfl
              rw [hfm]
              simp only [List.zip_cons_cons, List.map_cons, ho_eq, ← hbs_t]
              rw [hpair_cons_false _ _ _ _ hnf, hpair_cons_false _ _ _ _ hnf,
                BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_cons.to_eq]
              iintro ⟨Hhead, Htl⟩
              isplitl [Hhead]
              · iexact Hhead
              · rw [hbs_t]
                iapply ih_sep
                iexact Htl
    have hgo := go fd.regions allAbsIds backs (fun _ h => h) rfl hlen_b
    dsimp only [normalizeFinalBacksNested, adaptFinalBacksNested]
    rw [hne_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlen_in : fd.nestedBackInDataTysList.length = backs.length := hlen_b.symm
    rw [show List.length (adaptFinalBacksNestedAux fd Ω₁ fd.regions allAbsIds backs) = backs.length from hgo.1,
      ← hlen_in]
    simp only [↓reduceIte]
    exact ⟨trivial, hgo.2⟩

theorem finalSym_mkNested_exit_to_funSpecPostNested_extract {hlc : HasLC} {γt : LLBC.ThreadId}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hlen_llbcs : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      (toSymbolicFunDecl fd).params (i.arg_llbcs.zip i.arg_hvs))
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup)
    (hregs_p : ∀ p ∈ (toSymbolicFunDecl fd).params, ∀ ρ ∈ p.2.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hregs_r : ∀ ρ ∈ (toSymbolicFunDecl fd).retTy.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hws2 : wellShapedNested2Sig (toSymbolicFunDecl fd).regions ((toSymbolicFunDecl fd).params.map Prod.snd)
      (toSymbolicFunDecl fd).retTy (toSymbolicFunDecl fd).paramKeyPreserving = Bool.true)
    {absIds pipeIds_i : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {Ω₀ Ω' : State}
    (hlenAbs : absIds.length = (toSymbolicFunDecl fd).regions.length)
    (hlenPipe_i : pipeIds_i.length = (toSymbolicFunDecl fd).nestedInnerRegions.length)
    (hnodupAll_i : (absIds ++ pipeIds_i).Nodup)
    (hA_in : A_in = buildNestedAbsList (toSymbolicFunDecl fd).regions
      (toSymbolicFunDecl fd).nestedInnerRegions absIds pipeIds_i
      (toSymbolicFunDecl fd).outerRegionsOfInner (fun _ => [])
      (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2))
    (hΩ₀ : Ω₀ = (toSymbolicFunDecl fd).initSymState paramVals A_in)
    {pipeIds : List AbsId} {A_ext_pipe : RegionVar → List AbsProj}
    {v_out : Val} {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {links : RegionVar → List InternalLink} {A_sig : List RegionAbs}
    (hne : (toSymbolicFunDecl fd).nestedInnerRegions ≠ [])
    (hself : hasSelfNestedMut (toSymbolicFunDecl fd).params (toSymbolicFunDecl fd).retTy = Bool.false)
    (hlenPipe : pipeIds.length = (toSymbolicFunDecl fd).nestedInnerRegions.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hpipe₀ : ∀ p ∈ pipeIds.zip (toSymbolicFunDecl fd).nestedInnerRegions,
      ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
    (hret₀ : ProjOutputNested Ω₀ (toSymbolicFunDecl fd).retTy v_out A_out_ret_main A_out_ret_pipe)
    (hret' : ProjOutputNested Ω' (toSymbolicFunDecl fd).retTy v_out A_out_ret_main A_out_ret_pipe)
    (hlinksValid : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions, ∀ l ∈ links ρ,
      (l.dataTy ρ).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (links ρ).filterMap (InternalLink.dataTy ρ) = (toSymbolicFunDecl fd).remSlotTysFor ρ)
    (hlinksOrder : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      InternalLink.mutBeforeSymProj (links ρ) = Bool.true)
    (hA_sig_eq : A_sig = buildNestedAbsList (toSymbolicFunDecl fd).regions
      (toSymbolicFunDecl fd).nestedInnerRegions absIds pipeIds
      (toSymbolicFunDecl fd).outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ)))
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested (toSymbolicFunDecl fd).params A_ext P_ext paramVals
      A_out_params P_out_params i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs)
    (hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2))
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_loc_len : localBlocks'.length = fd.locals.length)
    {ctx₁ : NestedResCtx GF} {ρ₁ : SemEnv Eff}
    (hrwf₁ : NestedReorgBaseWF ((toSymbolicFunDecl fd).finalSymState v_out A_sig) ρ₁)
    (hctx_univ : UniversalNestedCtxWF ctx₁)
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hlinks_outer_nil : ∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions → links r = [])
    (houter_child_nil : ∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions →
      (toSymbolicFunDecl fd).outerChildDataTysAt r = [])
    (hpipe_ret_nil : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions, A_out_ret_pipe r = [])
    (houter_subsingleton : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      ((toSymbolicFunDecl fd).outerRegionsOfInner r).length ≤ 1)
    (hmulti_wait_emp : ∀ ρ_out ∉ (toSymbolicFunDecl fd).nestedInnerRegions,
      ((toSymbolicFunDecl fd).nestedInnerRegions.filter
        (fun ρ_in => ((toSymbolicFunDecl fd).outerRegionsOfInner ρ_in).contains ρ_out)).length ≠ 1 →
      ∀ hvs, (iprop(emp) : IProp GF) ⊢
        ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip (toSymbolicFunDecl fd).regions) ρ_out).getD 0) hvs)
    (hlinks_clean : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ)
    (hlinks_align : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (A_out_ret_main r).2 = [] ∨ ∀ l ∈ links r, ∃ σ τ, l = .symProj σ τ)
    (hlinks_sym_pure : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (∀ l ∈ links r, ¬ ∃ σ τ, l = .symProj σ τ) ∨
        LeanDev.ITree.Iris.pureShrM GF Eff = Bool.false) :
    let fd_sym := toSymbolicFunDecl fd
    let Ω₁_st := fd_sym.finalSymState v_out A_sig
    OwnStateNestedBaseFrameAt γt E (entryBMap fd_sym paramBlocks localBlocks' retBlock)
      (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
      ctx₁ Ω₁_st ρ₁ (initExtSymCtx symBs) ⊢
      LLBC.Iris.LUpd γt E iprop(
        ∃ (bvs : List (PL.BlockId × PL.PLVal)) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
            (backs : List (BackClosure Eff))
            (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
            (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
            (remAbs : RegionVar → List DataVal → IProp GF)
            (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF),
          ⌜bvs.map Prod.fst = paramBlocks ++ localBlocks' ∧
            TyMatchesLLBC fd_sym.retTy v_ret_llbc hv_ret ∧
            ShrTokMatch shrRets (llbcShrLeavesNested fd_sym.retTy v_ret_llbc hv_ret) ∧
            (if fd_sym.retTy == .unit then hv_ret = .lit .unit
              else ρ₁.getVar (.prog fd_sym.retVar) = some hv_ret) ∧
            backs.length = (if fd_sym.hasMutSignature then fd_sym.regions.length + fd_sym.nestedInnerRegions.length else 0) ∧
            lookupBacksITree ρ₁ (Ω₀.abs.map RegionAbs.absId) = some backs ∧
            (adaptFinalBacksNested fd_sym Ω₁_st (Ω₀.abs.map RegionAbs.absId) backs).length = backs.length ∧
            (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
            (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr)⌝ ∗
          PL.Iris.ownBlocks bvs ∗ (retBlock ↦var[γt] v_ret_llbc) ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          ([∗list] entry ∈ pairRegionsWithNestedBacks fd_sym.regions fd_sym.nestedInnerRegions
              (if fd_sym.hasMutSignature then
                normalizeFinalBacksNested fd_sym
                  (adaptFinalBacksNested fd_sym Ω₁_st (Ω₀.abs.map RegionAbs.absId) backs)
               else fd_sym.regions.flatMap fun r =>
                 if fd_sym.nestedInnerRegions.contains r then [unitBackITreeNested, unitBackITreeNested]
                 else [unitBackITreeNested]),
            let r := entry.1
            if entry.2.1 then
              match entry.2.2 with
              | [b_pipe, b_main] =>
                  iprop(pipeInterpM γt E resBor resLoan remAbs outerChildEdge fd_sym i.arg_llbcs v_ret_llbc r b_pipe ∗
                    mainInterpM γt E remAbs fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main)
              | _ => iprop(False)
            else
              match entry.2.2 with
              | [b_main] =>
                  outerInterpM γt E resBor resLoan outerChildEdge fd_sym i.arg_llbcs i.shrArgs v_ret_llbc shrRets r b_main
              | _ => iprop(False))) := by
  intro fd_sym Ω₁_st
  have hfinal : FinalSym fd_sym absIds A_ext Ω₀ Ω' Ω₁_st :=
    FinalSym.mkNested hne hself hlenPipe hnodupAll hpipe₀ hret₀ hret' hlinksValid hlinkTys
      hlinks_outer_nil hlinksOrder hA_sig_eq
  have hnd_nest : fd_sym.nestedInnerRegions.Nodup := hnodupReg.sublist List.filter_sublist
  have hsub_nest : ∀ ρ ∈ fd_sym.nestedInnerRegions, ρ ∈ fd_sym.regions := fun ρ h => (List.mem_filter.mp h).1
  have hpipeIds_eq : pipeIds = pipeIds_i :=
    pipeIds_eq_of_hpipe0 hlenAbs hlenPipe_i hlenPipe hnodupReg hnd_nest hsub_nest hnodupAll
      (by simpa [hΩ₀, FunDecl.initSymState_abs, hA_in] using hpipe₀)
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
    obtain ⟨A_p0, hA_p0_m, hA_p0_id, hA_p0_reg, hA_p0_projs⟩ := hpipe₀ _ hzm_p
    rw [hΩ₀, FunDecl.initSymState_abs, hA_in] at hA_p0_m
    dsimp only [buildNestedAbsList] at hA_p0_m
    obtain ⟨r', hr', hA_r'⟩ := List.mem_flatMap.mp hA_p0_m
    by_cases hni' : fd_sym.nestedInnerRegions.contains r' = Bool.true
    · have hni'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.true := hni'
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
    · have hnf'' : (toSymbolicFunDecl fd).nestedInnerRegions.contains r' = Bool.false :=
        Bool.eq_false_iff.mpr hni'
      simp only [hnf'', Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hA_r'
      exfalso
      rw [hA_r'] at hA_p0_id
      obtain ⟨id_m', hid_m', hlm'⟩ := lookupRegionAbsId?_mem hlenAbs hnodupReg hr'
      dsimp only at hA_p0_id
      rw [hlm', Option.getD_some] at hA_p0_id
      exact hdisj_ap id_m' hid_m' pipeIds[k_p] (List.getElem_mem hk_p') hA_p0_id
  have hA_ret_mem : ∀ r ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ (A_out_ret_main r).1 →
      ∃ A ∈ A_sig, .loanShr ℓ (Val.mkSym σ τ') ∈ A.vals := by
    intro r ℓ σ τ' hm
    have hr_reg : r ∈ fd_sym.regions := hregs_r r (projOutputNested_loanShr_mem_allRegions hret' hm)
    rw [hA_sig_eq]; dsimp only [buildNestedAbsList]
    by_cases hni : fd_sym.nestedInnerRegions.contains r = Bool.true
    · refine ⟨{
          absId := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
          regions := [r]
          vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals
          projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++ (links r).flatMap (InternalLink.mainProjs r)
          waitsOn := [(lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegions) r).getD 0] },
        List.mem_flatMap.mpr ⟨r, hr_reg, ?_⟩, ?_⟩
      · rw [show (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.true from hni]
        simp only [↓reduceIte]
        exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
      · simp [hm]
    · refine ⟨{
          absId := (lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0
          regions := [r]
          vals := (A_out_ret_main r).1 ++ (A_ext r).1 ++ (links r).flatMap InternalLink.mainVals
          projs := (A_out_ret_main r).2 ++ (A_ext r).2 ++ (links r).flatMap (InternalLink.mainProjs r) },
        List.mem_flatMap.mpr ⟨r, hr_reg, ?_⟩, ?_⟩
      · rw [show (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.false from Bool.eq_false_iff.mpr hni]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.mem_singleton.mpr rfl
      · simp [hm]
  have hmap_ids_eq : Ω₀.abs.map RegionAbs.absId = A_sig.map RegionAbs.absId := by
    rw [hΩ₀, FunDecl.initSymState_abs, hA_in, hA_sig_eq]
    exact buildNestedAbsList_map_absId_eq
  iintro Hframe
  imod (finalSym_nested_env_ret_extract (_paramVals := paramVals) hnodupVars hfinal hret' hA_ret_mem
    hb.symBs_ext_nodup hb_len hl_loc_len hrwf₁) $$ Hframe with
    ⟨%bvs, %v_ret_llbc, %hv_ret, %L, %S, %S_sym, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool,
      %edges, %shrRets, %muts_ret, %shrs_ret, %symBs_ret, %nestedSymBs_ret,
      %⟨hbvs_fst, hsym_ctx, hret_b, hls_pool_nd, hls_pool_cov, hreq_le, hshr_out_sum,
        hL_agree, hS_agree, hedges_wf, hfrac_out_cov, hret_cond, hret_pmut, hret_pshr, hchildTys⟩,
      Hbvs, Hret_pt, Hraw_ret, Hpool, Habs⟩
  icases (mkNested_regions_extract hlen_llbcs htm_args hne hlenAbs hlenPipe hnodupAll
    hlinksValid hlinkTys hA_sig_eq hnodupReg hregs_p hregs_r hws2 hb hA_ext_pipe_eq hmut_pl_nodup
    hpmut_ext hpshr_ext hsym_ctx hret_b hls_pool_nd hls_pool_cov hreq_le hshr_out_sum hL_agree
    hS_agree hedges_wf hfrac_out_cov hret_pmut hret_pshr hchildTys hshr_pure
    hlinks_outer_nil houter_child_nil hpipe_ret_nil houter_subsingleton hmulti_wait_emp
    hlinks_clean hlinks_align hlinks_sym_pure) $$ [Habs Hpool] with ⟨%backs, %⟨hlen_b, hlook_b⟩, Hconcs⟩
  · isplitl [Habs]; · iexact Habs
    · iexact Hpool
  have hhasMut : fd_sym.hasMutSignature = Bool.true :=
    hasMutSignature_true_of_nestedInner_ne_nil fd_sym hne
  have hret_nested_nil' : ∀ r ∈ fd_sym.nestedInnerRegions, fd_sym.retTy.nestedMutInnerDataTysAt r = [] := by
    have hni_eq' : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy =
        fd_sym.nestedInnerRegions := nestedInnerRegionsOf_eq fd_sym.regions fd_sym.params fd_sym.retTy
    have hne_of' : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy ≠ [] :=
      hni_eq'.symm ▸ hne
    have hws2_facts := wellShapedNested2Sig_facts hne_of' hws2
    rw [hni_eq'] at hws2_facts
    have hws'_e : (nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy).isEmpty = Bool.false :=
      List.isEmpty_eq_false_iff.mpr hne_of'
    have h2_copy := hws2
    dsimp only [wellShapedNested2Sig] at h2_copy
    rw [hws'_e] at h2_copy
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h2_copy
    intro r hr
    have hbeq := beq_iff_eq.mp (h2_copy.1.2 r (hni_eq' ▸ hr)).1.1.1.1.2
    rw [← hbeq, List.flatMap_eq_nil_iff]
    intro ρ' hρ'
    exact houter_child_nil ρ' (hws2_facts.1 r hr ρ' (List.mem_filter.mp hρ').1).2
  have houter_nil' : ∀ r ∉ fd_sym.nestedInnerRegions, ∀ inVals, outerChildValsFor fd_sym r inVals = [] := by
    have hni_eq' : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy =
        fd_sym.nestedInnerRegions := nestedInnerRegionsOf_eq fd_sym.regions fd_sym.params fd_sym.retTy
    have hne_of' : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy ≠ [] :=
      hni_eq'.symm ▸ hne
    have hws'_e : (nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy).isEmpty = Bool.false :=
      List.isEmpty_eq_false_iff.mpr hne_of'
    have h2_copy := hws2
    dsimp only [wellShapedNested2Sig] at h2_copy
    rw [hws'_e] at h2_copy
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2_copy
    have hce_ok : ∀ ρ_in ∈ fd_sym.nestedInnerRegions, fd_sym.retTy.nestedChildEraseOk ρ_in = Bool.true := by
      intro ρ_in hρ
      have hnc : retNestedChildMatchesErase fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy = Bool.true :=
        h2_copy.2
      dsimp only [retNestedChildMatchesErase] at hnc
      rw [List.all_eq_true] at hnc
      have h1 := hnc ρ_in (hni_eq' ▸ hρ)
      simp only [Bool.and_eq_true] at h1
      exact h1.1.1.2
    exact fun r hr inVals => outerChildValsFor_eq_nil fd_sym r hce_ok (houter_child_nil r hr) inVals
  have hperm_eq : ∀ r ∈ fd_sym.nestedInnerRegions,
      permMainNestedIn fd_sym Ω₁_st ((lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0) r = id := by
    have hnd_nest : fd_sym.nestedInnerRegions.Nodup := hnodupReg.sublist List.filter_sublist
    have hsub_nest : ∀ ρ ∈ fd_sym.nestedInnerRegions, ρ ∈ fd_sym.regions := fun ρ h => (List.mem_filter.mp h).1
    have hA_nd : (A_sig.map RegionAbs.absId).Nodup := by
      rw [hA_sig_eq]
      exact buildNestedAbsList_nodup hlenAbs hlenPipe hnodupAll hnodupReg hnd_nest hsub_nest
    intro r hr_ni
    have hr_reg : r ∈ fd_sym.regions := hsub_nest r hr_ni
    funext mainIns
    dsimp only [permMainNestedIn, id_eq]
    have hnest0 : fd_sym.retTy.nestedMutInnerDataTysAt r = [] := hret_nested_nil' r hr_ni
    have hnn0 : (fd_sym.retTy.nestedMutInnerDataTysAt r).length = 0 := by rw [hnest0]; rfl
    simp only [hnn0] at *
    rcases hlinks_align r hr_ni with hprojs_nil | hsym_only
    · have hp0 : (fd_sym.retTy.projMutDataTysAt r).length = 0 := by
        rw [projOutputNested_projs_nil_implies_projMutDataTysAt_nil hret' hprojs_nil]; rfl
      simp only [hp0, List.take_zero, List.drop_zero, List.append_nil]
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · have hmain_mem : mainRegAbsM fd_sym.nestedInnerRegions fd_sym.regions absIds pipeIds
          A_out_ret_main A_ext links r ∈ A_sig := by
        rw [hA_sig_eq]; dsimp only [buildNestedAbsList, mainRegAbsM]
        have hni_b : fd_sym.nestedInnerRegions.contains r = Bool.true := List.contains_iff_mem.mpr hr_ni
        exact List.mem_flatMap.mpr ⟨r, hr_reg, by
          rw [show (toSymbolicFunDecl fd).nestedInnerRegions.contains r = Bool.true from hni_b]
          simp [fd_sym, List.append_assoc]⟩
      have hfind_main : Ω₁_st.findAbs? ((lookupRegionAbsId? (absIds.zip fd_sym.regions) r).getD 0) =
          some (mainRegAbsM fd_sym.nestedInnerRegions fd_sym.regions absIds pipeIds
            A_out_ret_main A_ext links r) := by
        dsimp only [Ω₁_st, State.findAbs?]
        rw [FunDecl.finalSymState_abs]
        exact list_find?_unique_key RegionAbs.absId hA_nd hmain_mem
      have hlinks_m_nil : (links r).flatMap InternalLink.mainVals = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro l hl; obtain ⟨σ, τ, rfl⟩ := hsym_only l hl; rfl
      have hext_no_loans : (A_ext r).1.flatMap Val.activeLoansMutData = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro w hw
        rcases (hb.ext_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
      have hloans_len : (mainRegAbsM fd_sym.nestedInnerRegions fd_sym.regions absIds pipeIds
          A_out_ret_main A_ext links r).loansMutData.length = (fd_sym.retTy.directMutDataTysAt r).length := by
        dsimp only [RegionAbs.loansMutData, mainRegAbsM]
        rw [hlinks_m_nil, List.append_nil, List.flatMap_append, hext_no_loans, List.append_nil]
        exact projOutputNested_loansMutData_length hret' r
      rw [hfind_main, Option.map_some, Option.getD_some, hloans_len, Nat.sub_self]
      simp only [List.take_zero, List.drop_zero, List.append_nil]
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hlen_inTys : fd_sym.nestedBackInDataTysList.length =
      fd_sym.regions.length + fd_sym.nestedInnerRegions.length := by
    have hnd_nest : fd_sym.nestedInnerRegions.Nodup := hnodupReg.sublist List.filter_sublist
    have hsub_nest : ∀ ρ ∈ fd_sym.nestedInnerRegions, ρ ∈ fd_sym.regions := fun ρ h => (List.mem_filter.mp h).1
    dsimp only [FunDecl.nestedBackInDataTysList]
    have go_len : ∀ (rs : List RegionVar),
        (∀ r ∈ rs, r ∈ fd_sym.regions) →
        (rs.flatMap fun ρ =>
          if isNestedInnerRegion fd_sym.params fd_sym.retTy ρ then
            [fd_sym.pipeInDataTysAt ρ, fd_sym.mainInDataTysAt ρ]
          else [fd_sym.retTy.mutBorrowDataTysAt ρ]).length =
        rs.length + (rs.filter fun ρ => fd_sym.nestedInnerRegions.contains ρ).length := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
        intro hsub
        have hr_m : r ∈ fd_sym.regions := hsub r (.head _)
        have ih' := ih (fun x hx => hsub x (.tail _ hx))
        rw [List.flatMap_cons, List.length_append, ih', List.filter_cons, List.length_cons]
        by_cases hni : fd_sym.nestedInnerRegions.contains r = Bool.true
        · have hr_f := List.contains_iff_mem.mp hni
          have his : isNestedInnerRegion fd_sym.params fd_sym.retTy r = Bool.true := by
            dsimp only [FunDecl.nestedInnerRegions] at hr_f
            exact (List.mem_filter.mp hr_f).2
          rw [hni, his]; simp only [↓reduceIte, List.length_cons, List.length_nil]; omega
        · have hnf : fd_sym.nestedInnerRegions.contains r = Bool.false := Bool.eq_false_iff.mpr hni
          have his : isNestedInnerRegion fd_sym.params fd_sym.retTy r = Bool.false := by
            cases hc : isNestedInnerRegion fd_sym.params fd_sym.retTy r with
            | false => rfl
            | true =>
              exfalso
              exact hni (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hr_m, hc⟩))
          rw [hnf, his]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; omega
    rw [go_len fd_sym.regions (fun _ h => h)]
    congr 1
    have hf_perm : (fd_sym.regions.filter fun ρ => fd_sym.nestedInnerRegions.contains ρ).Perm fd_sym.nestedInnerRegions := by
      apply list_nodup_perm_iff (hnodupReg.sublist List.filter_sublist) hnd_nest
      intro ρ; simp only [List.mem_filter, List.contains_iff_mem, and_iff_right_iff_imp]; exact hsub_nest ρ
    exact hf_perm.length_eq
  have heq_ids : (buildNestedAbsList fd_sym.regions fd_sym.nestedInnerRegions absIds pipeIds
      fd_sym.outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))).map
      RegionAbs.absId =
      fd_sym.regions.flatMap fun ρ =>
        if fd_sym.nestedInnerRegions.contains ρ then
          [(lookupRegionAbsId? (pipeIds.zip fd_sym.nestedInnerRegions) ρ).getD 0,
           (lookupRegionAbsId? (absIds.zip fd_sym.regions) ρ).getD 0]
        else [(lookupRegionAbsId? (absIds.zip fd_sym.regions) ρ).getD 0] := by
    dsimp only [buildNestedAbsList]; rw [List.map_flatMap]
    change (List.map _ _).flatten = (List.map _ _).flatten
    congr 1; apply List.map_congr_left; intro ρ _
    by_cases hc : ρ ∈ fd_sym.nestedInnerRegions <;> simp [hc]
  have hpend_bor_nil_r : ∀ r ∈ fd_sym.nestedInnerRegions,
      llbcNestedPendingBorrowsAt r fd_sym.retTy v_ret_llbc = [] := by
    intro r hr_ni
    rw [hret_b.pipe_llbc_eq r]
    have hpe := hret_b.pipe_projs_eq r
    rw [hpipe_ret_nil r hr_ni] at hpe
    cases hf : (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
    | nil => rfl
    | cons m ms => rw [hf, List.map_cons] at hpe; cases hpe
  let resBor' : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun ℓ_pl v shr =>
    match (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ_pl) with
    | some m => ctx₁.resBor m.ℓ_ext v shr
    | none => iprop(emp)
  let resLoan' : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF := fun ℓ_pl v shr hv =>
    iprop(∃ m : RetMutLeaf, ⌜m ∈ muts_ret ∧ L m.ℓ_ret = ℓ_pl⌝ ∗ ctx₁.resLoan m.ℓ_ret v shr hv)
  obtain ⟨hlen_adapt, hlift_adapt⟩ := adaptFinalBacksNested_pairRegions_lift γt E resBor' resLoan' _ _
    fd_sym Ω₁_st i.arg_llbcs i.shrArgs v_ret_llbc shrRets absIds pipeIds
    hret_nested_nil' hperm_eq houter_nil' hpend_bor_nil_r backs
    (by rw [hlen_b, hhasMut]; simp only [↓reduceIte]; exact hlen_inTys.symm)
  rw [← heq_ids, ← hA_sig_eq, ← hmap_ids_eq] at hlen_adapt hlift_adapt
  iapply LLBC.Iris.LUpd_intro
  iexists bvs, v_ret_llbc, hv_ret, backs, shrRets, resBor', resLoan', _, _
  isplitl []
  · ipureintro
    refine ⟨hbvs_fst, hret_b.ty_match, hret_b.shr_match, hret_cond, hlen_b, ?_, hlen_adapt, ?_, ?_⟩
    · rw [hmap_ids_eq]; exact hlook_b
    · intro ℓ v shr hv₁ hv₂
      dsimp only [resLoan']
      iintro ⟨%m, %hm, Hres⟩
      iexists m
      isplitl []; · ipureintro; exact hm
      · iapply (hctx_univ.hresLoan_indep m.ℓ_ret v shr hv₁ hv₂); iexact Hres
    · intro ℓ v shr
      dsimp only [resBor']
      cases (muts.filter fun m => isNestedMutSlot m.τ).find? (fun m => m.ℓ_pl == ℓ) with
      | none => iintro _; isplitl [] <;> (ipureintro; trivial)
      | some m => exact hctx_univ.hresBor_dup m.ℓ_ext v shr
  isplitl [Hbvs]; · iexact Hbvs
  isplitl [Hret_pt]; · iexact Hret_pt
  isplitl [Hraw_ret]; · iexact Hraw_ret
  · irevert Hconcs
    rw [hhasMut]; simp only [↓reduceIte]
    iintro Hconcs
    iapply hlift_adapt
    iexact Hconcs

theorem finalSym_mkNested_exit_to_funSpecPostNested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {CtxInv : NestedResCtx GF → State → Prop}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    (hctx_univ : ∀ ctx Ω, CtxInv ctx Ω → UniversalNestedCtxWF ctx)
    {prog : Prog} {fd : LLBC.FunDecl}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hlen_llbcs : (toSymbolicFunDecl fd).params.length = i.arg_llbcs.length)
    (htm_args : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
      (toSymbolicFunDecl fd).params (i.arg_llbcs.zip i.arg_hvs))
    (hnodupVars : ((toSymbolicFunDecl fd).retVar ::
      ((toSymbolicFunDecl fd).params.map Prod.fst ++ (toSymbolicFunDecl fd).locals.map Prod.fst)).Nodup)
    (hnodupReg : (toSymbolicFunDecl fd).regions.Nodup)
    (hregs_p : ∀ p ∈ (toSymbolicFunDecl fd).params, ∀ ρ ∈ p.2.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hregs_r : ∀ ρ ∈ (toSymbolicFunDecl fd).retTy.allRegions, ρ ∈ (toSymbolicFunDecl fd).regions)
    (hws2 : wellShapedNested2Sig (toSymbolicFunDecl fd).regions ((toSymbolicFunDecl fd).params.map Prod.snd)
      (toSymbolicFunDecl fd).retTy (toSymbolicFunDecl fd).paramKeyPreserving = Bool.true)
    {absIds pipeIds_i : List AbsId}
    {A_ext A_out_params : RegionVar → List Val × List AbsProj}
    {P_ext P_out_params : RegionVar → List AbsProj}
    {paramVals : List Val} {A_in : List RegionAbs} {Ω₀ Ω' Ω₁ : State}
    (hlenAbs : absIds.length = (toSymbolicFunDecl fd).regions.length)
    (hlenPipe_i : pipeIds_i.length = (toSymbolicFunDecl fd).nestedInnerRegions.length)
    (hnodupAll_i : (absIds ++ pipeIds_i).Nodup)
    (hA_in : A_in = buildNestedAbsList (toSymbolicFunDecl fd).regions
      (toSymbolicFunDecl fd).nestedInnerRegions absIds pipeIds_i
      (toSymbolicFunDecl fd).outerRegionsOfInner (fun _ => [])
      (fun ρ => P_ext ρ ++ P_out_params ρ)
      (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1)
      (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2))
    (hΩ₀ : Ω₀ = (toSymbolicFunDecl fd).initSymState paramVals A_in)
    {pipeIds : List AbsId} {A_ext_pipe : RegionVar → List AbsProj}
    {v_out : Val} {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {links : RegionVar → List InternalLink} {A_sig : List RegionAbs}
    (hne : (toSymbolicFunDecl fd).nestedInnerRegions ≠ [])
    (hself : hasSelfNestedMut (toSymbolicFunDecl fd).params (toSymbolicFunDecl fd).retTy = Bool.false)
    (hlenPipe : pipeIds.length = (toSymbolicFunDecl fd).nestedInnerRegions.length)
    (hnodupAll : (absIds ++ pipeIds).Nodup)
    (hpipe₀ : ∀ p ∈ pipeIds.zip (toSymbolicFunDecl fd).nestedInnerRegions,
      ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
        A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
    (hret₀ : ProjOutputNested Ω₀ (toSymbolicFunDecl fd).retTy v_out A_out_ret_main A_out_ret_pipe)
    (hret' : ProjOutputNested Ω' (toSymbolicFunDecl fd).retTy v_out A_out_ret_main A_out_ret_pipe)
    (hlinksValid : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions, ∀ l ∈ links ρ,
      (l.dataTy ρ).isSome = Bool.true)
    (hlinkTys : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (links ρ).filterMap (InternalLink.dataTy ρ) = (toSymbolicFunDecl fd).remSlotTysFor ρ)
    (hlinksOrder : ∀ ρ ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      InternalLink.mutBeforeSymProj (links ρ) = Bool.true)
    (hA_sig_eq : A_sig = buildNestedAbsList (toSymbolicFunDecl fd).regions
      (toSymbolicFunDecl fd).nestedInnerRegions absIds pipeIds
      (toSymbolicFunDecl fd).outerRegionsOfInner
      (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
      (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
      (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
      (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ)))
    (hΩ₁ : Ω₁ = (toSymbolicFunDecl fd).finalSymState v_out A_sig)
    {k_ret : ContITree Eff (FnRetData Eff)}
    (hsrel : StateRelITree Ω' Ω₁ (finalContNestedITree (toSymbolicFunDecl fd) (Ω₀.abs.map RegionAbs.absId) Ω₁) k_ret)
    {muts : List InitMutLeaf} {paramShrs : List (List InitShrLeaf)}
    {syms : List InitSymLeaf} {symBs : List InitSymBLeaf}
    (hb : InitParamsBundleNested (toSymbolicFunDecl fd).params A_ext P_ext paramVals
      A_out_params P_out_params i.arg_llbcs i.arg_hvs i.shrArgs muts paramShrs syms symBs)
    (hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup)
    (hpmut_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      ∀ hvs, hvs.length = (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
          fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2).length →
        absProjMutOutputs (GF := GF) γt S_sym' (A_ext r).2 hvs ⊢
          concreteProjMut γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcNestedParamMutSlotsAt r q.1.2 q.2) hvs)
    (hpshr_ext : ∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym' b.σ_ext = some b.real) →
      absProjShrOutputs (GF := GF) γt S_sym' (A_ext r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap InitSymBLeaf.shrArgs)) ∗
          concreteProjShr γt r (((toSymbolicFunDecl fd).params.zip i.arg_llbcs).flatMap
            fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2))
    {paramBlocks localBlocks' : List PL.BlockId} {retBlock : PL.BlockId}
    (hb_len : paramBlocks.length = fd.params.length)
    (hl_loc_len : localBlocks'.length = fd.locals.length)
    {ctx : NestedResCtx GF} {ρ' : SemEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (hrwf : NestedReorgBaseWF Ω' ρ') (hctx : CtxInv ctx Ω')
    (hshr_pure : ((toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hlinks_outer_nil : ∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions → links r = [])
    (houter_child_nil : ∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions →
      (toSymbolicFunDecl fd).outerChildDataTysAt r = [])
    (hpipe_ret_nil : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions, A_out_ret_pipe r = [])
    (houter_subsingleton : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      ((toSymbolicFunDecl fd).outerRegionsOfInner r).length ≤ 1)
    (hmulti_wait_emp : ∀ {ctx' : NestedResCtx GF} {ρ_out : RegionVar},
      CtxInv ctx' Ω₁ → ρ_out ∉ (toSymbolicFunDecl fd).nestedInnerRegions →
      ((toSymbolicFunDecl fd).nestedInnerRegions.filter
        (fun ρ_in => ((toSymbolicFunDecl fd).outerRegionsOfInner ρ_in).contains ρ_out)).length ≠ 1 →
      ∀ hvs, (iprop(emp) : IProp GF) ⊢
        ctx'.remAbs ((lookupRegionAbsId? (absIds.zip (toSymbolicFunDecl fd).regions) ρ_out).getD 0) hvs)
    (hlinks_clean : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ)
    (hlinks_align : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (A_out_ret_main r).2 = [] ∨ ∀ l ∈ links r, ∃ σ τ, l = .symProj σ τ)
    (hlinks_sym_pure : ∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
      (∀ l ∈ links r, ¬ ∃ σ τ, l = .symProj σ τ) ∨
        LeanDev.ITree.Iris.pureShrM GF Eff = Bool.false) :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt γt E (entryBMap (toSymbolicFunDecl fd) paramBlocks localBlocks' retBlock)
        (shrExtFullFold paramShrs.flatten) (initLoanExt muts paramShrs.flatten) (initShrExt paramShrs.flatten)
        ctx Ω' ρ' (initExtSymCtx symBs) -∗
      LeanDev.ITree.Iris.wpMWith E i.Φ_panic (k_ret ρ') i.Ψ_itree -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
          (PL.Iris.Expr.val (PL.Iris.RtVal.eff PL.Iris.Effect.ret)))
        st E (funSpecPostNested γt E i) := by
  subst hΩ₁
  let fd_sym := toSymbolicFunDecl fd
  iintro Hframe Hwp_ret
  imod (hstateRel hsub hsrel hrwf hctx) $$ Hframe Hwp_ret with
    ⟨%ρ₁, %ctx₁, %⟨hrwf₁, hctx₁⟩, Hframe₁, Hwp₁⟩
  imod (finalSym_mkNested_exit_to_funSpecPostNested_extract hlen_llbcs htm_args
    hnodupVars hnodupReg hregs_p hregs_r hws2 hlenAbs hlenPipe_i hnodupAll_i hA_in hΩ₀
    hne hself hlenPipe hnodupAll hpipe₀ hret₀ hret' hlinksValid hlinkTys hlinksOrder hA_sig_eq
    hb hmut_pl_nodup hpmut_ext hpshr_ext hb_len hl_loc_len hrwf₁ (hctx_univ ctx₁ _ hctx₁) hshr_pure
    hlinks_outer_nil houter_child_nil hpipe_ret_nil houter_subsingleton
    (fun ρ_out hni hm hvs => hmulti_wait_emp hctx₁ hni hm hvs)
    hlinks_clean hlinks_align hlinks_sym_pure) $$ Hframe₁ with
    ⟨%bvs, %v_ret_llbc, %hv_ret, %backs, %shrRets, %resBor, %resLoan, %remAbs, %outerChildEdge,
      %⟨hbvs_fst, htm_ret, hsm_ret, hret_cond, hlen_b, hlook_b, hlen_adapt, hresLoan_indep, hresBor_dup⟩,
      Hbvs, Hret_pt, Hraw_ret, Hconcs⟩
  have hhasMut : fd_sym.hasMutSignature = Bool.true :=
    hasMutSignature_true_of_nestedInner_ne_nil fd_sym hne
  have hwp_eq := wpWith_finalContNestedITree (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff))
    E i.Φ_panic (toSymbolicFunDecl fd) (Ω₀.abs.map RegionAbs.absId)
    ((toSymbolicFunDecl fd).finalSymState v_out A_sig) ρ₁ hret_cond
    (backs := backs) (by rw [hhasMut]; exact hlook_b) i.Ψ_itree
  irevert Hwp₁
  dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [hwp_eq]
  iintro Hwp_lup
  ihave Hwp_lup' := LLBC.Iris.fupd_LUpd $$ Hwp_lup
  imod Hwp_lup' with HΨ
  have hret_sz_eq : fd_sym.retTy.sizeof = fd.retTy.sizeof := by
    dsimp only [fd_sym, toSymbolicFunDecl]
    have h1 := sizeof_toLLBCTy (toSymbolicTy fd.retTy)
    rw [toLLBCTy_toSymbolicTy_eq_ns fd.retTy] at h1
    exact h1.symm
  iapply (LLBC.Iris.lwp_callWrap_llbc_ret bvs hbvs_fst htm_ret.hasOuterLoan_false
    (htm_ret.sizeof_eq.trans hret_sz_eq)) $$ Hbvs Hret_pt
  iintro !> %vs_ret %hlen_vs_ret Hown_ret
  unfold funSpecPostNested; dsimp only []; rw [hi_fd]
  have hni_eq : nestedInnerRegionsOf (toSymbolicFunDecl fd).regions
      ((toSymbolicFunDecl fd).params.map Prod.snd) (toSymbolicFunDecl fd).retTy =
      (toSymbolicFunDecl fd).nestedInnerRegions :=
    nestedInnerRegionsOf_eq _ _ _
  have hne_empty : (nestedInnerRegionsOf (toSymbolicFunDecl fd).regions
      ((toSymbolicFunDecl fd).params.map Prod.snd) (toSymbolicFunDecl fd).retTy).isEmpty = Bool.false := by
    rw [hni_eq]; exact List.isEmpty_eq_false_iff.mpr hne
  rw [hne_empty]; simp only [Bool.false_eq_true, ↓reduceIte]
  let backs_adapt := adaptFinalBacksNested fd_sym ((toSymbolicFunDecl fd).finalSymState v_out A_sig)
    (Ω₀.abs.map RegionAbs.absId) backs
  have hnorm_len : (normalizeFinalBacksNested fd_sym backs_adapt).length = backs.length := by
    dsimp only [normalizeFinalBacksNested]
    split
    next h =>
      rw [List.length_map, List.length_zip, ← h, Nat.min_self]
      exact hlen_adapt
    next => exact hlen_adapt
  iexists v_ret_llbc, hv_ret, (normalizeFinalBacksNested fd_sym backs_adapt), shrRets, resBor, resLoan, remAbs, outerChildEdge
  isplitl []
  · ipureintro
    refine ⟨hlen_vs_ret.trans hret_sz_eq.symm, htm_ret.isLLBC, htm_ret.hasOuterLoan_false,
      htm_ret.sizeof_eq, htm_ret, ?_, hsm_ret, hresLoan_indep, hresBor_dup⟩
    rw [hnorm_len, hlen_b, hhasMut, hni_eq]
  isplitl [Hown_ret]; · iexact Hown_ret
  isplitl [Hraw_ret]; · iexact Hraw_ret
  isplitl [HΨ]
  · imodintro; rw [hhasMut]; simp only [↓reduceIte]; iexact HΨ
  · irevert Hconcs
    rw [hhasMut, hni_eq]; simp only [↓reduceIte]
    dsimp only [fd_sym, pipeInterpM, mainInterpM, outerInterpM]
    simp only [FunDecl.outerRegionsOfInner, outerRegionsOfInner, outerRegionsOfInnerTys, List.flatMap_map]
    iintro Hconcs
    iexact Hconcs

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
    (r : RegionVar)
    (mutPendingLoans : List (LLBC.Loan × Ty))
    (outerWaiters : List (RegionVar × Nat))
    (mutPendingBorrows : List (LLBC.Loan × Ty))
    (remCount : Nat) (b_pipe : BackClosure Eff) (emitBack : Bool) :
    @ConcreteAbsInterpPipeG hlc GF _ Eff inst₁ γt E resBor resLoan remAbs outerChildEdge
      r mutPendingLoans outerWaiters mutPendingBorrows remCount b_pipe emitBack =
    @ConcreteAbsInterpPipeG hlc GF _ Eff inst₂ γt E resBor resLoan remAbs outerChildEdge
      r mutPendingLoans outerWaiters mutPendingBorrows remCount b_pipe emitBack := by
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
    (r : RegionVar)
    (mutLoans : List (LLBC.Loan × Ty))
    (projMutIn projShrIn : List (Ty × LLBC.Val))
    (remCount : Nat)
    (mutBorrowsOut : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList)))
    (projMutOut projShrOut : List (Ty × LLBC.Val))
    (shrRets shrArgs : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (b_main : BackClosure Eff) (emitBack : Bool) :
    @ConcreteAbsInterpMainNestedG hlc GF _ Eff inst₁ γt E remAbs
      r mutLoans projMutIn projShrIn remCount mutBorrowsOut projMutOut projShrOut shrRets shrArgs b_main emitBack =
    @ConcreteAbsInterpMainNestedG hlc GF _ Eff inst₂ γt E remAbs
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
    (r : RegionVar) (waitingInners : List RegionVar)
    (mutLoans : List (LLBC.Loan × Ty))
    (projMutIn projShrIn : List (Ty × LLBC.Val))
    (mutBorrowsOut : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList)))
    (projMutOut projShrOut : List (Ty × LLBC.Val))
    (shrRets shrArgs : List (LLBC.Loan × ShrFrac × LLBC.Val))
    (childOutCount : Nat) (b_main : BackClosure Eff) (emitBack : Bool) :
    @ConcreteAbsInterpOuterNestedG hlc GF _ Eff inst₁ γt E resBor resLoan outerChildEdge
      r waitingInners mutLoans projMutIn projShrIn mutBorrowsOut projMutOut projShrOut shrRets shrArgs
      childOutCount b_main emitBack =
    @ConcreteAbsInterpOuterNestedG hlc GF _ Eff inst₂ γt E resBor resLoan outerChildEdge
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
    (hne : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.true) :
    funSpecPreNested γt E fnEnv i =
      funSpecPre γt E fnEnv ⟨i.fnName, i.fd, i.hfd, i.arg_pls, i.arg_llbcs, i.arg_hvs,
        i.shrArgs, i.hlen_pls, i.Φ_panic, i.Ψ_itree⟩ := by
  dsimp only [funSpecPreNested, funSpecPre]
  simp [hne]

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
  | .bool, _, v, hv | .int, _, v, hv | .unit, _, v, hv | .rawPtr _, _, v, hv
  | .refMut _ _, _, v, hv | .unsafeCell _, _, v, hv | .adt _, _, v, hv => by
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
  cases hsm; rfl

private theorem funSpecPreBodyNested_extract_shrArgs_nil_flat {hlc : HasLC} {γt : LLBC.ThreadId}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} {fnEnv : FnEnv Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hne_empty : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.true)
    (hno : i.fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false) :
    funSpecPreBodyNested γt E fnEnv i ⊢ funSpecPreBodyNested γt E fnEnv i ∗ ⌜i.shrArgs = []⌝ := by
  dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem, %⟨hfn, hll, hlh, hws, htm, hsm⟩, Hown, Hshr, Hwp⟩
  have hnil_args : i.shrArgs = [] := by
    change ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
      fun q => (if !(nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty
        then llbcShrLeavesNested else llbcShrLeaves) q.1.2 q.2.1 q.2.2) at hsm
    rw [hne_empty] at hsm
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsm
    have hnil : ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      have hf : q.1.2.hasShrBorrows = Bool.false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp hno q.1 (List.of_mem_zip hq).1)
      exact llbcShrLeaves_eq_nil_of_hasShrBorrows_false_ns hf q.2.1 q.2.2
    rw [hnil] at hsm
    cases h_shr : i.shrArgs with
    | nil => rfl
    | cons _ _ => rw [h_shr] at hsm; cases hsm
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
    (hne_ne : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.false) :
    funSpecPreBodyNested γt E fnEnv i ⊢
      funSpecPreBodyNested γt E fnEnv i ∗
        ⌜i.arg_llbcs.length = i.fd.params.length ∧
          List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
          (i.fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false → i.shrArgs = []) ∧
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAll i.fd.regions q.1.2 q.2).Nodup⌝ := by
  dsimp only [funSpecPreBodyNested]
  iintro ⟨%f_sem, %⟨hfn, hll, hlh, hws, htm, hsm⟩, Hown, Hshr, Hwp⟩
  have hshr_nil : i.fd.params.any (fun p => p.2.hasShrBorrows) = Bool.false → i.shrArgs = [] := by
    intro hno
    change ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
      fun q => (if !(nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty
        then llbcShrLeavesNested else llbcShrLeaves) q.1.2 q.2.1 q.2.2) at hsm
    rw [hne_ne] at hsm
    simp only [Bool.not_false, ↓reduceIte] at hsm
    exact shrArgs_nil_of_shrTokMatch_hasShrBorrows_false hno hsm
  icases llbcLoansAll_nodup_of_ownVal (R := i.fd.regions) i.hlen_pls hll htm $$ Hown with ⟨Hown, %hnd⟩
  isplitl [Hown Hshr Hwp]
  · iexists f_sem
    isplitl []; · ipureintro; exact ⟨hfn, hll, hlh, hws, htm, hsm⟩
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

/-- Generic Stage 1b soundness for flat/non-nested functions (`nestedInnerRegions = []`)
    parameterized by an invariant `CtxInv` on `NestedResCtx GF`, using `initSym_mk_entry_nested_sound`,
    `StmtNestedInvProp`, and `finalSym_mk_exit_to_funSpecPostNested`. -/
theorem fn_body_sound_sym_flat_in_nested_gen {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {CtxInv : NestedResCtx GF → State → Prop}
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    (hstmt : StmtNestedInvProp (GF := GF) Eff CtxInv prog)
    (hctx_init : ∀ {ctx : NestedResCtx GF} {Ω : State},
      UniversalNestedCtxWF ctx →
      ctx.remAbs = (fun _ _ => iprop(emp)) →
      ctx.childTys = (fun _ => []) →
      ctx.loanChildSlot? = (fun _ => none) → CtxInv ctx Ω)
    {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    (hws2_prog : ∀ fn fd', prog.findFun? fn = some fd' →
      wellShapedNested2Sig fd'.regions (fd'.params.map Prod.snd) fd'.retTy fd'.paramKeyPreserving = Bool.true)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hbc : BorrowChecksSem prog fnEnv (toSymbolicFunDecl fd) f_sem)
    (hnoEmit : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      (toSymbolicFunDecl fd).body.noEmitBackCalls prog = Bool.true)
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
    hregs_p, hregs_r, hsem_eq, hexit, _⟩ := hbc
  let fd_sym := toSymbolicFunDecl fd
  have hnodupVars : (fd_sym.retVar ::
      (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup := by
    cases hinit with
    | mk _ _ _ _ _ _ _ h _ _ _ => exact h
    | mkNested _ _ _ _ _ _ _ _ _ _ h _ _ => exact h
  have hnodupReg : fd_sym.regions.Nodup := by
    have h1 := hregs_prog i.fnName i.fd i.hfd
    rwa [hi_fd] at h1
  have hexit' : ∀ (idx : Nat) (hidx : idx < S.length),
      (S[idx]).1 = .panic ∨
      ((S[idx]).1 = .ret ∧ ∃ Ω₁,
        FinalSym fd_sym absIds A_ext Ω₀ (S[idx]).2 Ω₁ ∧
        Nonempty (StateRelITree (S[idx]).2 Ω₁ (finalContITree fd_sym absIds)
          (K[idx]'(hlen_SK ▸ hidx)))) := fun idx hidx => by
    rcases hexit idx hidx with ⟨Ω', hs, _⟩ | ⟨Ω', Ω₁, hs, hf, hr⟩
    · left; rw [hs]
    · right; exact ⟨by rw [hs], Ω₁, by rw [hs]; exact hf, ⟨by rw [hs]; exact hr⟩⟩
  have hΩ₀_ids : Ω₀.abs.map RegionAbs.absId = absIds := by
    cases hinit with
    | mk hlenAbs _ _ _ _ _ hA_in _ _ _ _ =>
      have hmap_fst : ∀ (xs : List AbsId) (ys : List RegionVar) (f : AbsId × RegionVar → RegionAbs),
          (∀ p, (f p).absId = p.1) → xs.length = ys.length →
          ((xs.zip ys).map f).map RegionAbs.absId = xs := by
        intro xs ys f hf hlen
        induction xs generalizing ys with
        | nil => cases ys <;> simp at hlen ⊢
        | cons x xs ih =>
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
            simp only [List.zip_cons_cons, List.map_cons, hf, List.cons.injEq, true_and]
            exact ih ys (by simpa using hlen)
      rw [FunDecl.initSymState_abs, hA_in]
      exact hmap_fst absIds fd_sym.regions _ (fun _ => rfl) hlenAbs
    | mkNested hnest_ne _ _ _ _ _ _ _ _ _ _ _ => exact absurd hnested hnest_ne
  have hsem_eq' : ∀ args : EraseTuple (fd_sym.params.map Prod.snd),
      f_sem (toDataTuple (fd_sym.params.map Prod.snd) args) =
        initSymWrapITree fd_sym (Ω₀.abs.map RegionAbs.absId) paramVals Ω₀.abs e_body
          (toDataTuple (fd_sym.params.map Prod.snd) args) := by
    intro args
    rw [hΩ₀_ids]
    exact hsem_eq args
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
      hregs_p hsem_eq' hb_len hl_loc_len henv) $$ Hpre Hret_sz Hret_sl Hblks with
      ⟨%muts, %paramShrs, %syms, %symBs, %A_out, %ρ₀,
        %⟨hb, hdisjExt, _, hpmut_ext, hpshr_ext, henv_bmap, hrwf₀⟩,
        Hframe₀, Hwp₀⟩
    iapply LLBC.Iris.LUpd_intro
    let ctx₀ : NestedResCtx GF := {}
    have hctx₀ : CtxInv ctx₀ Ω₀ := hctx_init UniversalNestedCtxWF.empty rfl rfl rfl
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
        S K i.Φ_panic i.Ψ_itree)
      (fun w => by
        dsimp only [PL.Iris.EctxItem.fillItem]
        exact finalSym_mk_exit_to_funSpecPostNested hsub hstateRel hi_fd
          hlen_llbcs hinit hnested
          hnodupVars hnodupReg hregs_r hb hpmut_ext hpshr_ext hdisjExt hb_len_f hl_loc_len_f hlen_SK hexit' hshr_pure w))
    have Hstmt := hstmt (γt := γt) (st := st) (qTargets := shrExtFullFold paramShrs.flatten)
      (L_ext := initLoanExt muts paramShrs.flatten) (S_ext := initShrExt paramShrs.flatten)
      (S_sym_ext := initExtSymCtx symBs) (ctx := ctx₀)
      hsub hregs_prog hws2_prog henv_bmap heval hnoEmit
    dsimp only [StmtNestedInvGoal] at Hstmt
    iapply Hstmt $$ [] %ρ₀ %i.Φ_panic %i.Ψ_itree %⟨hrwf₀, hctx₀⟩ Hframe₀ Hwp₀
    · iexact Hspecs
  · have hshr_pure : (fd_sym.params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
        LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true := .inr hpure
    imod (initSym_mk_entry_nested_sound hi_fd hfind_sem hinit hnested
      hregs_p hsem_eq' hb_len hl_loc_len henv) $$ Hpre Hret_sz Hret_sl Hblks with
      ⟨%muts, %paramShrs, %syms, %symBs, %A_out, %ρ₀,
        %⟨hb, hdisjExt, _, hpmut_ext, hpshr_ext, henv_bmap, hrwf₀⟩,
        Hframe₀, Hwp₀⟩
    iapply LLBC.Iris.LUpd_intro
    let ctx₀ : NestedResCtx GF := {}
    have hctx₀ : CtxInv ctx₀ Ω₀ := hctx_init UniversalNestedCtxWF.empty rfl rfl rfl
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
        S K i.Φ_panic i.Ψ_itree)
      (fun w => by
        dsimp only [PL.Iris.EctxItem.fillItem]
        exact finalSym_mk_exit_to_funSpecPostNested hsub hstateRel hi_fd
          hlen_llbcs hinit hnested
          hnodupVars hnodupReg hregs_r hb hpmut_ext hpshr_ext hdisjExt hb_len_f hl_loc_len_f hlen_SK hexit' hshr_pure w))
    have Hstmt := hstmt (γt := γt) (st := st) (qTargets := shrExtFullFold paramShrs.flatten)
      (L_ext := initLoanExt muts paramShrs.flatten) (S_ext := initShrExt paramShrs.flatten)
      (S_sym_ext := initExtSymCtx symBs) (ctx := ctx₀)
      hsub hregs_prog hws2_prog henv_bmap heval hnoEmit
    dsimp only [StmtNestedInvGoal] at Hstmt
    iapply Hstmt $$ [] %ρ₀ %i.Φ_panic %i.Ψ_itree %⟨hrwf₀, hctx₀⟩ Hframe₀ Hwp₀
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
    `llbcLoansAll_nodup_of_ownVal` / `muts_ℓ_pl_nodup_of_llbcLoansAll_nodup`, `StmtNestedInvProp`,
    and `finalSym_mkNested_exit_to_funSpecPostNested`. -/
theorem fn_body_sound_sym_nested_gen {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {CtxInv : NestedResCtx GF → State → Prop}
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff CtxInv)
    (hstmt : StmtNestedInvProp (GF := GF) Eff CtxInv prog)
    (hctx_univ : ∀ ctx Ω, CtxInv ctx Ω → UniversalNestedCtxWF ctx)
    (hctx_init : ∀ {ctx : NestedResCtx GF} {Ω : State},
      UniversalNestedCtxWF ctx →
      ctx.remAbs = (fun _ _ => iprop(emp)) →
      ctx.childTys = (fun _ => []) →
      ctx.loanChildSlot? = (fun _ => none) → CtxInv ctx Ω)
    {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    (hws2_prog : ∀ fn fd', prog.findFun? fn = some fd' →
      wellShapedNested2Sig fd'.regions (fd'.params.map Prod.snd) fd'.retTy fd'.paramKeyPreserving = Bool.true)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hne : (toSymbolicFunDecl fd).nestedInnerRegions ≠ [])
    (hbc : BorrowChecksSemNested prog fnEnv (toSymbolicFunDecl fd) f_sem)
    (hnoEmit : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      (toSymbolicFunDecl fd).body.noEmitBackCalls prog = Bool.true)
    (hpure_or_noshr : (toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hbatch1_guards : ∀ {absIds : List AbsId} {v_out : Val}
        {A_out_ret_main : RegionVar → List Val × List AbsProj}
        {A_out_ret_pipe : RegionVar → List AbsProj}
        {links : RegionVar → List InternalLink} {A_sig : List RegionAbs} {Ω₁ : State},
      Ω₁ = (toSymbolicFunDecl fd).finalSymState v_out A_sig →
      (∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions → links r = []) ∧
      (∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions → (toSymbolicFunDecl fd).outerChildDataTysAt r = []) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions, A_out_ret_pipe r = []) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions, ((toSymbolicFunDecl fd).outerRegionsOfInner r).length ≤ 1) ∧
      (∀ {ctx' : NestedResCtx GF} {ρ_out : RegionVar},
        CtxInv ctx' Ω₁ → ρ_out ∉ (toSymbolicFunDecl fd).nestedInnerRegions →
        ((toSymbolicFunDecl fd).nestedInnerRegions.filter
          (fun ρ_in => ((toSymbolicFunDecl fd).outerRegionsOfInner ρ_in).contains ρ_out)).length ≠ 1 →
        ∀ hvs, (iprop(emp) : IProp GF) ⊢
          ctx'.remAbs ((lookupRegionAbsId? (absIds.zip (toSymbolicFunDecl fd).regions) ρ_out).getD 0) hvs) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
        sortedMutThenSymProj (links r) ∧
        ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
        (A_out_ret_main r).2 = [] ∨ ∀ l ∈ links r, ∃ σ τ, l = .symProj σ τ) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
        (∀ l ∈ links r, ¬ ∃ σ τ, l = .symProj σ τ) ∨ LeanDev.ITree.Iris.pureShrM GF Eff = Bool.false)) :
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
    hregs_p, hregs_r, hsem_eq, hexit, _⟩ := hbc
  let fd_sym := toSymbolicFunDecl fd
  have hnodupVars : (fd_sym.retVar ::
      (fd_sym.params.map Prod.fst ++ fd_sym.locals.map Prod.fst)).Nodup := by
    cases hinit with
    | mk _ _ _ _ _ _ _ h _ _ _ => exact h
    | mkNested _ _ _ _ _ _ _ _ _ _ h _ _ => exact h
  have hnodupReg : fd_sym.regions.Nodup := by
    have h1 := hregs_prog i.fnName i.fd i.hfd
    rwa [hi_fd] at h1
  have hws2 : wellShapedNested2Sig fd_sym.regions (fd_sym.params.map Prod.snd)
      fd_sym.retTy fd_sym.paramKeyPreserving = Bool.true := by
    have h1 := hws2_prog i.fnName i.fd i.hfd
    rwa [hi_fd] at h1
  cases hinit with
  | mk _ _ _ _ _ _ _ _ _ hnested _ => exact absurd hnested hne
  | mkNested hnested_i hself hlenAbs hlenPipe_i hnodupAll_i hext hparams hdisjExtParams hdisjExtParamsSym
      hA_in hnodupVars_s hnodupReg_s hws2_s =>
    rename_i pipeIds_i A_out_params P_ext P_out_params A_in
    let Ω₀_s := fd_sym.initSymState paramVals A_in
    have hΩ₀ : Ω₀_s = fd_sym.initSymState paramVals A_in := rfl
    iintro #Hspecs Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock %⟨hb_len, hl_loc_len, henv⟩ Hret_sz Hret_sl Hblks
    have hb_len_f : paramBlocks.length = fd.params.length := by
      rw [hb_len, i.hlen_pls, hi_fd]; simp [toSymbolicFunDecl]
    have hl_loc_len_f : localBlocks'.length = fd.locals.length := by
      rw [hl_loc_len]; simp [PL.compileFunDecl]
    have hni_eq : nestedInnerRegionsOf fd_sym.regions (fd_sym.params.map Prod.snd) fd_sym.retTy =
        fd_sym.nestedInnerRegions :=
      nestedInnerRegionsOf_eq fd_sym.regions fd_sym.params fd_sym.retTy
    have hni_ne : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.false := by
      rw [hi_fd, hni_eq]; exact List.isEmpty_eq_false_iff.mpr hne
    icases funSpecPreBodyNested_extract_nested hni_ne $$ Hpre with
      ⟨Hpre, %⟨hll_i, htm_i, hshr_nil_i, hnd_all_i⟩⟩
    have hlen_llbcs : fd_sym.params.length = i.arg_llbcs.length := by
      dsimp only [fd_sym]; rw [← hi_fd, hll_i]
    have htm' : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        fd_sym.params (i.arg_llbcs.zip i.arg_hvs) := by
      dsimp only [fd_sym]; rwa [← hi_fd]
    have hnd_all_loans : ((fd_sym.params.zip i.arg_llbcs).flatMap
        fun q => llbcLoansAll fd_sym.regions q.1.2 q.2).Nodup := by
      dsimp only [fd_sym]; rwa [← hi_fd]
    have hshr_pure : (fd_sym.params.any (fun p => p.2.hasShrBorrows) = Bool.false ∧ i.shrArgs = []) ∨
        LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true := by
      rcases hpure_or_noshr with hno | hpure
      · left; exact ⟨hno, hshr_nil_i (by rwa [hi_fd])⟩
      · exact .inr hpure
    have hsem_eq' : ∀ args : EraseTuple (fd_sym.params.map Prod.snd),
        f_sem (toDataTuple (fd_sym.params.map Prod.snd) args) =
          initSymWrapITree fd_sym (A_in.map RegionAbs.absId) paramVals A_in e_body
            (toDataTuple (fd_sym.params.map Prod.snd) args) := by
      intro args
      have h1 := hsem_eq args
      rwa [FunDecl.initSymState_abs] at h1
    iapply LLBC.Iris.LUpd_lwp
    imod (initSym_mkNested_entry_sound hi_fd hfind_sem hne hself hlenAbs hlenPipe_i hnodupAll_i
      hext hparams hdisjExtParams hdisjExtParamsSym hA_in hnodupVars_s hnodupReg_s hregs_p
      hsem_eq' hb_len hl_loc_len henv) $$ Hpre Hret_sz Hret_sl Hblks with
      ⟨%muts, %paramShrs, %syms, %symBs, %ctx₀, %ρ₀,
        %⟨hb, _, _, hpmut_ext, hpshr_ext, henv_bmap, hrwf₀, hctx₀_rem, hctx₀_ct, hctx₀_lcs, hctx₀_wf⟩,
        Hframe₀, Hwp₀⟩
    iapply LLBC.Iris.LUpd_intro
    have hmut_regs : ∀ m ∈ muts, m.ρ ∈ fd_sym.regions := fun m hm => by
      have hme := (hb.ext_mem m.ρ (.borrowMut m.ℓ_ext (.ignored m.τ))).mpr (.inr ⟨m, hm, rfl, rfl⟩)
      obtain ⟨τ, hτ, hr⟩ := initExternNestedList_vals_mem_allRegions_ns hext hme
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      exact hregs_p p hp m.ρ hr
    have hmut_pl_nodup : (muts.map InitMutLeaf.ℓ_pl).Nodup :=
      muts_ℓ_pl_nodup_of_llbcLoansAll_nodup hnodupReg hnd_all_loans hb.mut_llbc hmut_regs
    have hctx₀ : CtxInv ctx₀ Ω₀_s := hctx_init hctx₀_wf hctx₀_rem hctx₀_ct hctx₀_lcs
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
        S K i.Φ_panic i.Ψ_itree))
    · intro w
      dsimp only [PL.Iris.EctxItem.fillItem, BranchNestedInvPost]
      iintro Hbr
      icases Hbr with (⟨%hw, Hpanic⟩ | ⟨%idx, %hi, %hk, %ρ', %ctx', %⟨hw_eq, hnot_panic, hrwf', hctx'⟩, Hfr, Hwp⟩)
      · subst hw
        iapply LLBC.Iris.lwp_callWrap_panic
        iintro !>
        dsimp only [funSpecPostNested]
        imodintro
        iexact Hpanic
      · rcases hexit idx hi with ⟨Ω', hs_eq, hk_eq⟩ | ⟨Ω', Ω₁, hs_eq, hfinal, hsrel⟩
        · exfalso
          have hp : (S[idx]'hi).1 = .panic := by rw [hs_eq]
          exact hnot_panic hp
        · have hw_ret : w = .eff .ret := by rw [hw_eq, hs_eq]; rfl
          subst hw_ret
          cases hfinal with
          | mk _ _ _ hnested => exact absurd hnested hne
          | mkNested hnested_f hself_f hlenPipe hnodupAll hpipe₀ hret₀ hret' hlinksValid hlinkTys houter_links hlinksOrder hA_sig_eq =>
            rename_i pipeIds A_ext_pipe v_out A_out_ret_main A_out_ret_pipe links A_sig
            have hk_sub : (K[idx]'hk) ρ' = (K[idx]'(hlen_SK ▸ hi)) ρ' := rfl
            have hs_snd : (S[idx]'hi).2 = Ω' := congrArg Prod.snd hs_eq
            irevert Hfr; rw [hs_snd]; iintro Hfr
            irevert Hwp; rw [hk_sub]; iintro Hwp
            have hrwf'' : NestedReorgBaseWF Ω' ρ' := hs_snd ▸ hrwf'
            have hctx'' : CtxInv ctx' Ω' := hs_snd ▸ hctx'
            obtain ⟨g_out_nil, g_child_nil, g_pipe_nil, g_outer_sub, g_multi_wait,
              g_links_clean, g_links_align, g_links_pure⟩ :=
              hbatch1_guards (absIds := absIds) (v_out := v_out)
                (A_out_ret_main := A_out_ret_main) (A_out_ret_pipe := A_out_ret_pipe)
                (links := links) (A_sig := A_sig) (Ω₁ := fd_sym.finalSymState v_out A_sig) rfl
            iapply (finalSym_mkNested_exit_to_funSpecPostNested hstateRel hctx_univ hi_fd
              hlen_llbcs htm' hnodupVars hnodupReg hregs_p hregs_r hws2
              hlenAbs hlenPipe_i hnodupAll_i hA_in hΩ₀ hne hself hlenPipe hnodupAll
              hpipe₀ hret₀ hret' hlinksValid hlinkTys hlinksOrder hA_sig_eq rfl hsrel
              hb hmut_pl_nodup hpmut_ext hpshr_ext hb_len_f hl_loc_len_f
              hsub hrwf'' hctx'' hshr_pure g_out_nil g_child_nil g_pipe_nil g_outer_sub
              g_multi_wait g_links_clean g_links_align g_links_pure) $$ Hfr Hwp
    have Hstmt := hstmt (γt := γt) (st := st) (qTargets := shrExtFullFold paramShrs.flatten)
      (L_ext := initLoanExt muts paramShrs.flatten) (S_ext := initShrExt paramShrs.flatten)
      (S_sym_ext := initExtSymCtx symBs) (ctx := ctx₀)
      hsub hregs_prog hws2_prog henv_bmap heval hnoEmit
    dsimp only [StmtNestedInvGoal] at Hstmt
    iapply Hstmt $$ [] %ρ₀ %i.Φ_panic %i.Ψ_itree %⟨hrwf₀, hctx₀⟩ Hframe₀ Hwp₀
    · iexact Hspecs

/-- Stage 1b soundness for flat/non-nested functions (`nestedInnerRegions = []`)
    instantiated directly at `UniversalNestedCtxWF`. -/
theorem fn_body_sound_sym_flat_in_nested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx))
    (hstmt : StmtNestedInvProp (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx) prog)
    {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    (hws2_prog : ∀ fn fd', prog.findFun? fn = some fd' →
      wellShapedNested2Sig fd'.regions (fd'.params.map Prod.snd) fd'.retTy fd'.paramKeyPreserving = Bool.true)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hnested : (toSymbolicFunDecl fd).nestedInnerRegions = [])
    (hbc : BorrowChecksSem prog fnEnv (toSymbolicFunDecl fd) f_sem)
    (hnoEmit : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      (toSymbolicFunDecl fd).body.noEmitBackCalls prog = Bool.true)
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
  fn_body_sound_sym_flat_in_nested_gen hsub hstateRel hstmt (fun h _ _ _ => h)
    hregs_prog hws2_prog hi_fd hfind_sem hnested hbc hnoEmit hpure_or_noshr

/-- Stage 1b soundness for nested functions (`nestedInnerRegions ≠ []`)
    instantiated directly at `UniversalNestedCtxWF`. -/
theorem fn_body_sound_sym_nested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog}
    (hstateRel : StateRelNestedInvProp (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx))
    (hstmt : StmtNestedInvProp (GF := GF) Eff (fun ctx _ => UniversalNestedCtxWF ctx) prog)
    {fnEnv : FnEnv Eff} {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    (hregs_prog : ∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup)
    (hws2_prog : ∀ fn fd', prog.findFun? fn = some fd' →
      wellShapedNested2Sig fd'.regions (fd'.params.map Prod.snd) fd'.retTy fd'.paramKeyPreserving = Bool.true)
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = toSymbolicFunDecl fd) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hne : (toSymbolicFunDecl fd).nestedInnerRegions ≠ [])
    (hbc : BorrowChecksSemNested prog fnEnv (toSymbolicFunDecl fd) f_sem)
    (hnoEmit : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      (toSymbolicFunDecl fd).body.noEmitBackCalls prog = Bool.true)
    (hpure_or_noshr : (toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true)
    (hbatch1_guards : ∀ {absIds : List AbsId} {v_out : Val}
        {A_out_ret_main : RegionVar → List Val × List AbsProj}
        {A_out_ret_pipe : RegionVar → List AbsProj}
        {links : RegionVar → List InternalLink} {A_sig : List RegionAbs} {Ω₁ : State},
      Ω₁ = (toSymbolicFunDecl fd).finalSymState v_out A_sig →
      (∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions → links r = []) ∧
      (∀ r, r ∉ (toSymbolicFunDecl fd).nestedInnerRegions → (toSymbolicFunDecl fd).outerChildDataTysAt r = []) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions, A_out_ret_pipe r = []) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions, ((toSymbolicFunDecl fd).outerRegionsOfInner r).length ≤ 1) ∧
      (∀ {ctx' : NestedResCtx GF} {ρ_out : RegionVar},
        UniversalNestedCtxWF ctx' → ρ_out ∉ (toSymbolicFunDecl fd).nestedInnerRegions →
        ((toSymbolicFunDecl fd).nestedInnerRegions.filter
          (fun ρ_in => ((toSymbolicFunDecl fd).outerRegionsOfInner ρ_in).contains ρ_out)).length ≠ 1 →
        ∀ hvs, (iprop(emp) : IProp GF) ⊢
          ctx'.remAbs ((lookupRegionAbsId? (absIds.zip (toSymbolicFunDecl fd).regions) ρ_out).getD 0) hvs) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
        sortedMutThenSymProj (links r) ∧
        ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
        (A_out_ret_main r).2 = [] ∨ ∀ l ∈ links r, ∃ σ τ, l = .symProj σ τ) ∧
      (∀ r ∈ (toSymbolicFunDecl fd).nestedInnerRegions,
        (∀ l ∈ links r, ¬ ∃ σ τ, l = .symProj σ τ) ∨ LeanDev.ITree.Iris.pureShrM GF Eff = Bool.false)) :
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
  fn_body_sound_sym_nested_gen hsub hstateRel hstmt (fun _ _ h => h) (fun h _ _ _ => h)
    hregs_prog hws2_prog hi_fd hfind_sem hne hbc hnoEmit hpure_or_noshr hbatch1_guards

end Stage1bTopLevel

end LeanDev.LLBCSharp.IrisWP
