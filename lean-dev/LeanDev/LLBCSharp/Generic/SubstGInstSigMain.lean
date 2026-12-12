import LeanDev.LLBCSharp.Generic.SubstGInstSig

/-!
# Top-Level Substitution Preservation for `GInstSig` (`Generic/SubstGInstSigMain.lean`)

Companion to `Generic/SubstGInstSig.lean`, lowering `GInstSig` (`expandRefMut = false`) into
concrete `LLBCSharp.InstSig` (`InstSig.mk` in flat mode and `InstSig.mkNested` via
`LLBCSharp.buildNestedAbsList` in 2-level nested mode):
1. `buildCallAbsList` lowering helpers (`buildCallAbsList_filterMap_flat`,
   `buildCallAbsList_filterMap_nested`, `mem_childOutTys_eq_nil_of_substGInstSig`).
2. `gInstSig_subst`: `GInstSig` → `LLBCSharp.InstSig`, state push equality, `noPureShr`, and `childOutTys`.
3. `gInstSig_erasedAbsEmptyVals`: `ErasedAbsEmptyVals tps θ Ω → GInstSig ... → ErasedAbsEmptyVals tps θ Ω'`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open SubstInstSig
open SubstGInstSig

namespace SubstGInstSigMain

/-! ## Section 1: Pure `expandRefMut = false`, `mapRegion`, and `ProjInputsGen` Helpers -/

theorem substGValWith_false_eq (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, substGValWith false loanOf θ v = substGVal θ v
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _
  | .sym _ _ => rfl
  | .symB _ _ => rfl
  | .pair v₀ v₁ => by
    simp [substGVal, substGValWith, substGValWith_false_eq loanOf θ v₀,
      substGValWith_false_eq loanOf θ v₁]
  | .left v _ => by
    simp [substGVal, substGValWith, substGValWith_false_eq loanOf θ v]
  | .right _ v => by
    simp [substGVal, substGValWith, substGValWith_false_eq loanOf θ v]
  | .borrowMut _ v => by
    simp [substGVal, substGValWith, substGValWith_false_eq loanOf θ v]
  | .loanShr _ v => by
    simp [substGVal, substGValWith, substGValWith_false_eq loanOf θ v]

theorem substGRegionAbsWith_false_eq (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) :
    substGRegionAbsWith? false loanOf tps θ keptIds A = substGRegionAbs? tps θ keptIds A := by
  have hm : A.vals.map (substGValWith false loanOf θ) =
      A.vals.map (substGValWith false (fun _ => 0) θ) :=
    List.map_congr_left (fun v _ => by
      rw [substGValWith_false_eq loanOf θ v, substGValWith_false_eq (fun _ => 0) θ v])
  dsimp only [substGRegionAbs?, substGRegionAbsWith?]
  cases A.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte, hm]
  · simp only [↓reduceIte]

theorem substGStateWith_false_eq (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    substGStateWith false loanOf tps θ Ω = substGState tps θ Ω := by
  dsimp only [substGState, substGStateWith]
  congr 1
  · congr 1; funext ⟨id, v⟩ m
    change Iris.Std.insert m id (substGValWith false loanOf θ v) =
      Iris.Std.insert m id (substGValWith false (fun _ => 0) θ v)
    rw [substGValWith_false_eq loanOf θ v, substGValWith_false_eq (fun _ => 0) θ v]
  · congr 1; funext A
    exact substGRegionAbsWith_false_eq loanOf tps θ _ A

theorem mapRegion_length_le_one {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {r : LLBC.RegionVar} (hr : ScopedReg tps θ r) :
    (mapRegion tps θ r).length ≤ 1 := by
  rcases hr with hex | ⟨tp, htp, _, himp_r⟩
  · rw [hex.mapRegion_eq]; simp
  · rw [mapRegion_of_tvar himp_uniq htp himp_r]
    have hlen := (hval tp htp).2.2.2.2.1
    simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hlen

theorem mapRegion_eq_nil_or_singleton {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {r : LLBC.RegionVar} (hr : ScopedReg tps θ r) :
    mapRegion tps θ r = [] ∨ ∃ c, mapRegion tps θ r = [c] := by
  have hlen := mapRegion_length_le_one hval himp_uniq hr
  cases h : mapRegion tps θ r with
  | nil => exact Or.inl rfl
  | cons c tl =>
    cases tl with
    | nil => exact Or.inr ⟨c, rfl⟩
    | cons d tl' => rw [h] at hlen; simp at hlen

theorem projInput_mapRegion_nil_empty {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hnil : mapRegion tps θ r = []) :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs ms ps →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      vs = [] ∧ (∀ p ∈ ms, substGAbsProj? tps θ p = none) ∧ (∀ p ∈ ps, substGAbsProj? tps θ p = none)
  | _, _, _, _, _, .ignore _, _ => ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | _, _, _, _, _, .pair h₀ h₁, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have i₀ := projInput_mapRegion_nil_empty hnil h₀ (fun ρ hρ => hexp ρ (Or.inl hρ))
    have i₁ := projInput_mapRegion_nil_empty hnil h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))
    refine ⟨by simp [i₀.1, i₁.1], fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact i₀.2.1 p h
      · exact i₁.2.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact i₀.2.2 p h
      · exact i₁.2.2 p h
  | _, _, _, _, _, .sumLeft hinner _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInput_mapRegion_nil_empty hnil hinner (fun ρ hρ => hexp ρ (Or.inl hρ))
  | _, _, _, _, _, .sumRight hinner _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInput_mapRegion_nil_empty hnil hinner (fun ρ hρ => hexp ρ (Or.inr hρ))
  | _, _, _, _, _, .shared _, hexp => by
    exfalso
    have hr := hexp r List.mem_cons_self
    rw [hr.mapRegion_eq] at hnil; cases hnil
  | _, _, _, _, _, .mutPlain _ _, hexp => by
    exfalso
    have hr := hexp r List.mem_cons_self
    rw [hr.mapRegion_eq] at hnil; cases hnil
  | _, .refMut ρ' τ_in, _, _, _, .mutNested _ _ _ hinner, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ' := hexp ρ' (Or.inl rfl)
    have hne : r ≠ ρ' := fun heq => by subst heq; rw [hρ'.mapRegion_eq] at hnil; cases hnil
    have ih := projInput_mapRegion_nil_empty hnil hinner (fun ρ hρ => hexp ρ (Or.inr hρ))
    have hne_b : (r == ρ') = false := beq_false_of_ne hne
    refine ⟨by simpa [hne_b] using ih.1, fun p hp => by simp [hne_b] at hp; exact ih.2.1 p hp, fun p hp => ?_⟩
    split at hp
    · rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with rfl | h
      · simp [substGAbsProj?, hnil]
      · exact ih.2.2 p h
    · cases hp
  | _, _, _, _, _, .symProj _ _ _ _, _ => by
    refine ⟨rfl, fun p hp => ?_, fun _ h => by cases h⟩
    rw [List.mem_singleton] at hp; subst hp
    simp [substGAbsProj?, hnil]

theorem projInputs_mapRegion_nil_empty {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hnil : mapRegion tps θ r = []) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      vs_out = [] ∧ (∀ p ∈ ms, substGAbsProj? tps θ p = none) ∧ (∀ p ∈ ps, substGAbsProj? tps θ p = none)
  | [], [], _, _, _, .nil, _ => ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | _ :: _, τ :: _, _, _, _, .cons hh ht, hexp => by
    have ihh := projInput_mapRegion_nil_empty hnil hh (hexp τ List.mem_cons_self)
    have iht := projInputs_mapRegion_nil_empty hnil ht (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))
    refine ⟨by simp [ihh.1, iht.1], fun p hp => ?_, fun p hp => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact ihh.2.1 p h
      · exact iht.2.1 p h
    · rcases List.mem_append.mp hp with h | h
      · exact ihh.2.2 p h
      · exact iht.2.2 p h

theorem projInput_projBorrows_scoped {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hr : ScopedReg tps θ r) :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs ms ps →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → ScopedReg tps θ r') →
      ∀ σ τ_p R, GAbsProj.projBorrows σ τ_p R ∈ ms →
        τ_p.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ_p.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r', τ_p.containsRegion tps r' = true → ScopedReg tps θ r') ∧
        (∀ r' ∈ R, ScopedReg tps θ r') ∧ (∀ r' ∈ R, τ_p.containsRegion tps r' = true)
  | _, _, _, _, _, .ignore _, _, _, _, _, _, h => by cases h
  | _, _, _, _, _, .pair h₀ h₁, hexp, hregs, σ, τ_p, R, hm => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    rcases List.mem_append.mp hm with h | h
    · exact projInput_projBorrows_scoped hr h₀ (fun ρ hρ => hexp ρ (Or.inl hρ))
        (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ_p R h
    · exact projInput_projBorrows_scoped hr h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))
        (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ_p R h
  | _, _, _, _, _, .sumLeft hinner _ _, hexp, hregs, σ, τ_p, R, hm => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInput_projBorrows_scoped hr hinner (fun ρ hρ => hexp ρ (Or.inl hρ))
      (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ_p R hm
  | _, _, _, _, _, .sumRight hinner _ _, hexp, hregs, σ, τ_p, R, hm => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInput_projBorrows_scoped hr hinner (fun ρ hρ => hexp ρ (Or.inr hρ))
      (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ_p R hm
  | _, _, _, _, _, .shared _, _, _, _, _, _, h => by cases h
  | _, _, _, _, _, .mutPlain _ _, _, _, _, _, _, h => by cases h
  | _, .refMut ρ' τ_in, _, _, _, .mutNested _ _ _ hinner, hexp, hregs, σ, τ_p, R, hm => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    split at hm
    · cases hm
    · exact projInput_projBorrows_scoped hr hinner (fun ρ hρ => hexp ρ (Or.inr hρ))
        (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ_p R hm
  | _, τ, _, _, _, .symProj hreg hflat _ _, hexp, hregs, σ, τ_p, R, hm => by
    rw [List.mem_singleton] at hm
    injection hm with hσ hτ hR
    subst hτ hR
    refine ⟨flatMutGen_imp_nestedMutShapeOkGen hflat, hexp, hregs, ?_, ?_⟩
    · intro r' hr'; rw [List.mem_singleton] at hr'; subst hr'; exact hr
    · intro r' hr'; rw [List.mem_singleton] at hr'; subst hr'; exact hreg

theorem projInputs_projBorrows_scoped {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hr : ScopedReg tps θ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, ∀ r', τ.containsRegion tps r' = true → ScopedReg tps θ r') →
      ∀ σ τ_p R, GAbsProj.projBorrows σ τ_p R ∈ ms →
        τ_p.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ_p.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r', τ_p.containsRegion tps r' = true → ScopedReg tps θ r') ∧
        (∀ r' ∈ R, ScopedReg tps θ r') ∧ (∀ r' ∈ R, τ_p.containsRegion tps r' = true)
  | [], [], _, _, _, .nil, _, _, _, _, _, h => by cases h
  | _ :: _, τ :: _, _, _, _, .cons hh ht, hexp, hregs, σ, τ_p, R, hm => by
    rcases List.mem_append.mp hm with h | h
    · exact projInput_projBorrows_scoped hr hh (hexp τ List.mem_cons_self)
        (hregs τ List.mem_cons_self) σ τ_p R h
    · exact projInputs_projBorrows_scoped hr ht (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))
        (fun τ' hτ' => hregs τ' (List.mem_cons_of_mem _ hτ')) σ τ_p R h

private theorem implicitRegsGen_nodup {tps : List TyParamDecl}
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    (implicitRegsGen tps).Nodup := by
  induction tps with
  | nil => exact List.nodup_nil
  | cons tp tps ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at htp_nodup
    have hih := ih htp_nodup.2 (fun a ha b hb =>
      himp_uniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    dsimp only [implicitRegsGen, List.filterMap_cons]
    cases hnb : tp.noBorrows
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases himp_r : tp.implicitRegion with
      | none => exact hih
      | some r_tp =>
        rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, hih⟩
        simp only [List.mem_filterMap] at hmem
        rcases hmem with ⟨tp', htp', hres⟩
        cases hnb' : tp'.noBorrows
        · simp only [hnb', Bool.false_eq_true, ↓reduceIte] at hres
          have hne_id : tp'.id ≠ tp.id := fun heq => htp_nodup.1 ⟨tp', htp', heq⟩
          have hne_imp := himp_uniq tp List.mem_cons_self tp' (List.mem_cons_of_mem _ htp')
            hne_id (by simp [himp_r])
          rw [hres, himp_r] at hne_imp
          exact hne_imp rfl
        · simp [hnb'] at hres
    · simp; exact hih

theorem allRegs_nodup_of_scoped {tps : List TyParamDecl} {θ : TySubst}
    {regions : List LLBC.RegionVar}
    (hnodupRegs : regions.Nodup)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r) :
    (regions ++ implicitRegsGen tps).Nodup := by
  rw [List.nodup_append]
  refine ⟨hnodupRegs, implicitRegsGen_nodup htp_nodup himp_uniq, fun r hr a ha heq => ?_⟩
  subst heq
  simp only [implicitRegsGen, List.mem_filterMap] at ha
  rcases ha with ⟨tp, htp, hres⟩
  split at hres
  · cases hres
  · exact (hreg_disj r hr).1 tp htp hres

theorem allRegs_scoped {tps : List TyParamDecl} {θ : TySubst}
    {regions : List LLBC.RegionVar}
    (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r) :
    ∀ r ∈ regions ++ implicitRegsGen tps, ScopedReg tps θ r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact Or.inl (hreg_disj r hr)
  · simp only [implicitRegsGen, List.mem_filterMap] at hr
    rcases hr with ⟨tp, htp, hres⟩
    cases hnb : tp.noBorrows
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hres
      exact Or.inr ⟨tp, htp, hnb, hres⟩
    · simp [hnb] at hres

theorem regions_c_nodup {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {allRegs : List LLBC.RegionVar}
    (hall_nd : allRegs.Nodup)
    (hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r) :
    (allRegs.flatMap (mapRegion tps θ)).Nodup := by
  induction allRegs with
  | nil => exact List.nodup_nil
  | cons r rs ih =>
    simp only [List.nodup_cons] at hall_nd
    have hih := ih hall_nd.2 (fun r' hr' => hall_sc r' (List.mem_cons_of_mem _ hr'))
    rw [List.flatMap_cons, List.nodup_append]
    have hnd_r : (mapRegion tps θ r).Nodup := by
      rcases mapRegion_eq_nil_or_singleton hval himp_uniq (hall_sc r List.mem_cons_self) with h | ⟨c, h⟩
      · rw [h]; exact List.nodup_nil
      · rw [h]; simp
    refine ⟨hnd_r, hih, fun c hc c' hc' heq => ?_⟩
    subst heq
    rw [List.mem_flatMap] at hc'
    rcases hc' with ⟨r', hr', hc_r'⟩
    have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
      (hall_sc r List.mem_cons_self) (hall_sc r' (List.mem_cons_of_mem _ hr')) hc hc_r'
    subst hreq
    exact hall_nd.1 hr'

private theorem filterMap_flatMap_eq {α β γ : Type _} (f : α → List β) (g : β → Option γ) :
    ∀ (xs : List α), (xs.flatMap f).filterMap g = xs.flatMap (fun x => (f x).filterMap g)
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.filterMap_append]
    rw [filterMap_flatMap_eq f g xs]

private theorem flatMap_flatMap_eq {α β γ : Type _} (f : α → List β) (g : β → List γ) :
    ∀ (xs : List α), (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g)
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.flatMap_append]
    rw [flatMap_flatMap_eq f g xs]

private theorem flatMap_congr_mem {α β : Type _} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, flatMap_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem filterMap_congr_mem {α β : Type _} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons]
    rw [h x List.mem_cons_self, filterMap_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem filterMap_len_eq_flatMap_len {α β γ : Type _}
    (f : α → List β) (g : α → γ) :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).length ≤ 1) →
      (xs.filterMap (fun x => if (f x).isEmpty then none else some (g x))).length =
        (xs.flatMap f).length
  | [], _ => rfl
  | x :: xs, hlen => by
    have ih := filterMap_len_eq_flatMap_len f g (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
    have hx := hlen x List.mem_cons_self
    cases hfx : f x with
    | nil => simp only [List.filterMap_cons, List.flatMap_cons, hfx, List.isEmpty_nil, ↓reduceIte,
        List.nil_append]; exact ih
    | cons c tl =>
      cases tl with
      | nil =>
        simp only [List.filterMap_cons, List.flatMap_cons, hfx, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, List.singleton_append]
        omega
      | cons d tl' => rw [hfx] at hx; simp at hx

private theorem filterMap_zip_flatMap_eq {α β γ : Type _}
    (f : α → List β) (g : α → γ) :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).length ≤ 1) →
      (xs.filterMap (fun x => if (f x).isEmpty then none else some (g x))).zip (xs.flatMap f) =
        xs.filterMap (fun x => match f x with | [c] => some (g x, c) | _ => none)
  | [], _ => rfl
  | x :: xs, hlen => by
    have ih := filterMap_zip_flatMap_eq f g (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
    have hx := hlen x List.mem_cons_self
    cases hfx : f x with
    | nil =>
      simp only [List.filterMap_cons, List.flatMap_cons, hfx, List.isEmpty_nil, ↓reduceIte,
        List.nil_append]
      exact ih
    | cons c tl =>
      cases tl with
      | nil =>
        simp only [List.filterMap_cons, List.flatMap_cons, hfx, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.zip_cons_cons]
        exact congrArg ((g x, c) :: ·) ih
      | cons d tl' => rw [hfx] at hx; simp at hx

private theorem find?_zip_fst_eq {ids : List LLBCSharp.AbsId} {rs : List LLBC.RegionVar}
    (hlen : ids.length = rs.length) (hnd : rs.Nodup) :
    ∀ {r : LLBC.RegionVar}, r ∈ rs →
      ∃ id, (ids.zip rs).find? (fun p => p.2 == r) = some (id, r) ∧ id ∈ ids := by
  intro r hr
  induction ids generalizing rs with
  | nil => cases rs with | nil => cases hr | cons _ _ => simp at hlen
  | cons id ids ih =>
    cases rs with
    | nil => simp at hlen
    | cons r' rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.nodup_cons] at hnd
      rw [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨id, by simp [List.zip_cons_cons], List.mem_cons_self⟩
      · have hne : (r' == r) = false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hr))
        obtain ⟨id', hfind, hid'⟩ := ih hlen hnd.2 hr
        exact ⟨id', by simp [List.zip_cons_cons, hne, hfind], List.mem_cons_of_mem _ hid'⟩

private theorem lookupRegionAbsId?_eq_find?_map (r : LLBC.RegionVar) :
    ∀ (pairs : List (LLBCSharp.AbsId × LLBC.RegionVar)),
      LLBCSharp.lookupRegionAbsId? pairs r = (pairs.find? (fun p => p.2 == r)).map Prod.fst
  | [] => rfl
  | (id, ρ) :: ps => by
    simp only [LLBCSharp.lookupRegionAbsId?, List.findSome?_cons, List.find?_cons]
    cases h : (ρ == r)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact lookupRegionAbsId?_eq_find?_map r ps
    · rfl

private theorem lookupRegionAbsId?_filterMap_zip
    {f : LLBC.RegionVar → List LLBC.RegionVar} (g : LLBC.RegionVar → LLBCSharp.AbsId) :
    ∀ {xs : List LLBC.RegionVar},
      (∀ x ∈ xs, (f x).length ≤ 1) →
      (∀ x ∈ xs, ∀ y ∈ xs, ∀ c, c ∈ f x → c ∈ f y → x = y) →
      ∀ {x₀ : LLBC.RegionVar}, x₀ ∈ xs → ∀ {c : LLBC.RegionVar}, c ∈ f x₀ →
        LLBCSharp.lookupRegionAbsId?
          ((xs.filterMap (fun x => if (f x).isEmpty then none else some (g x))).zip (xs.flatMap f)) c =
          some (g x₀)
  | [], _, _, _, hx₀, _, _ => by cases hx₀
  | x :: xs, hlen, hinj, x₀, hx₀, c, hc => by
    rw [lookupRegionAbsId?_eq_find?_map, filterMap_zip_flatMap_eq f g hlen]
    cases hfx : f x with
    | nil =>
      simp only [List.filterMap_cons, hfx]
      rw [← lookupRegionAbsId?_eq_find?_map,
        ← filterMap_zip_flatMap_eq f g (fun y hy => hlen y (List.mem_cons_of_mem _ hy))]
      have hx₀_ne : x₀ ≠ x := fun heq => by subst heq; rw [hfx] at hc; cases hc
      have hx₀' : x₀ ∈ xs := (List.mem_cons.mp hx₀).resolve_left hx₀_ne
      exact lookupRegionAbsId?_filterMap_zip g
        (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
        (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hx₀' hc
    | cons c' tl =>
      cases tl with
      | nil =>
        simp only [List.filterMap_cons, hfx, List.find?_cons]
        by_cases heqc : c' = c
        · subst heqc
          have heq_x : x = x₀ := hinj x List.mem_cons_self x₀ hx₀ c' (hfx ▸ List.mem_cons_self) hc
          subst heq_x
          simp
        · have hne_b : (c' == c) = false := beq_false_of_ne heqc
          have hx₀_ne : x₀ ≠ x := fun heq => by
            subst heq; rw [hfx, List.mem_singleton] at hc; exact heqc hc.symm
          have hx₀' : x₀ ∈ xs := (List.mem_cons.mp hx₀).resolve_left hx₀_ne
          simp only [hne_b]
          rw [← lookupRegionAbsId?_eq_find?_map,
            ← filterMap_zip_flatMap_eq f g (fun y hy => hlen y (List.mem_cons_of_mem _ hy))]
          exact lookupRegionAbsId?_filterMap_zip g
            (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
            (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hx₀' hc
      | cons d tl' => have hle := hlen x List.mem_cons_self; rw [hfx] at hle; simp at hle

private theorem nodup_zip_fst_inj {α β : Type _} :
    ∀ {xs : List α} {ys : List β}, xs.Nodup →
      ∀ {a : α} {b₁ b₂ : β}, (a, b₁) ∈ xs.zip ys → (a, b₂) ∈ xs.zip ys → b₁ = b₂ := by
  intro xs ys hnd a b₁ b₂ h1 h2
  induction xs generalizing ys with
  | nil => cases h1
  | cons x xs ih =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      simp only [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | h1
      · rcases h2 with ⟨_, rfl⟩ | h2
        · rfl
        · exact absurd (List.of_mem_zip h2).1 hnd.1
      · rcases h2 with ⟨rfl, _⟩ | h2
        · exact absurd (List.of_mem_zip h1).1 hnd.1
        · exact ih hnd.2 h1 h2

private theorem find?_zip_eq_some_iff {ids : List LLBCSharp.AbsId} {rs : List LLBC.RegionVar}
    (hlen : ids.length = rs.length) (hnd_rs : rs.Nodup)
    {r : LLBC.RegionVar} (hr : r ∈ rs) :
    ∃ id, (ids.zip rs).find? (fun p => p.2 == r) = some (id, r) ∧ id ∈ ids ∧ (id, r) ∈ ids.zip rs := by
  obtain ⟨id, hfind, hid⟩ := find?_zip_fst_eq hlen hnd_rs hr
  exact ⟨id, hfind, hid, List.mem_of_find?_eq_some hfind⟩

private theorem collectOuterOf_mem_allExplicitRegions {tps : List TyParamDecl} {r_in : LLBC.RegionVar} :
    ∀ {τ : GTy} {ρ : LLBC.RegionVar}, ρ ∈ τ.collectOuterOf r_in tps → ρ ∈ τ.allExplicitRegions
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h | .adt _, _, h | .tvar _, _, h => by cases h
  | .pair a b, ρ, h | .sum a b, ρ, h => by
    simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append] at h
    simp only [GTy.allExplicitRegions, List.mem_append]
    rcases h with h | h
    · exact Or.inl (collectOuterOf_mem_allExplicitRegions h)
    · exact Or.inr (collectOuterOf_mem_allExplicitRegions h)
  | .ref ρ₀ a, ρ, h => by
    simp only [GTy.allExplicitRegions, List.mem_cons]
    exact Or.inr (collectOuterOf_mem_allExplicitRegions h)
  | .unsafeCell a, ρ, h => by
    dsimp only [GTy.collectOuterOf] at h
    exact collectOuterOf_mem_allExplicitRegions (τ := a) h
  | .refMut ρ₀ a, ρ, h => by
    dsimp only [GTy.collectOuterOf] at h
    simp only [GTy.allExplicitRegions, List.mem_cons]
    split at h
    · rw [List.mem_eraseDups, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (collectOuterOf_mem_allExplicitRegions h)
    · exact Or.inr (collectOuterOf_mem_allExplicitRegions h)

private theorem collectOuterOf_eq_nil_of_hasBorrowsOf_false_m {tps : List TyParamDecl}
    (r_in : LLBC.RegionVar) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.collectOuterOf r_in tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOf, collectOuterOf_eq_nil_of_hasBorrowsOf_false_m r_in a h.1,
      collectOuterOf_eq_nil_of_hasBorrowsOf_false_m r_in b h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell a, h => collectOuterOf_eq_nil_of_hasBorrowsOf_false_m r_in a h

mutual
private theorem mayContainStaticOfList_false_not_containsStatic_m {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (l : GTyList), l.mayContainStaticOf tps = false → l.containsRegion tps LLBCSharp.staticRegion = false
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [GTyList.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion, mayContainStaticOf_false_not_containsStatic_m hnoImpStatic a h.1,
      mayContainStaticOfList_false_not_containsStatic_m hnoImpStatic l' h.2]
termination_by l => sizeOf l

private theorem mayContainStaticOf_false_not_containsStatic_m {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.mayContainStaticOf tps = false → τ.containsRegion tps LLBCSharp.staticRegion = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, mayContainStaticOf_false_not_containsStatic_m hnoImpStatic a h.1,
      mayContainStaticOf_false_not_containsStatic_m hnoImpStatic b h.2]
  | .ref ρ a, h | .refMut ρ a, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (LLBCSharp.staticRegion == ρ) = false := beq_false_of_ne (Ne.symm h.1)
    simp [GTy.containsRegion, hne, mayContainStaticOf_false_not_containsStatic_m hnoImpStatic a h.2]
  | .unsafeCell a, h => mayContainStaticOf_false_not_containsStatic_m hnoImpStatic a h
  | .adt (.mk nm args szm m fr se sy cp rs bms), h => by
    have hsz : sizeOf args < 1 + sizeOf (GAdtSpec.mk nm args szm m fr se sy cp rs bms) := by
      simp only [GAdtSpec.mk.sizeOf_spec]; omega
    simp only [GTy.mayContainStaticOf, GAdtSpec.mayContainStaticOf, Bool.or_eq_false_iff] at h
    dsimp only [GTy.containsRegion, GAdtSpec.containsRegion]
    rw [h.1, mayContainStaticOfList_false_not_containsStatic_m hnoImpStatic args h.2]
    rfl
  | .tvar α, _ => by
    dsimp only [GTy.containsRegion]
    cases hf : tps.find? (·.id == α) with
    | none => rfl
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hf
      have hne := List.all_eq_true.mp hnoImpStatic tp hmem
      rw [bne_iff_ne] at hne
      exact beq_false_of_ne hne
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

private theorem collectOuterOf_static_eq_nil_m {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.staticShapeOkOf tps = true →
      τ.collectOuterOf LLBCSharp.staticRegion tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    simp [GTy.collectOuterOf, collectOuterOf_static_eq_nil_m himp_none hnoImpStatic a hst.1,
      collectOuterOf_static_eq_nil_m himp_none hnoImpStatic b hst.2]
  | .sum a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    simp [GTy.collectOuterOf, collectOuterOf_static_eq_nil_m himp_none hnoImpStatic a hst.1.2,
      collectOuterOf_static_eq_nil_m himp_none hnoImpStatic b hst.2]
  | .unsafeCell a, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    exact collectOuterOf_static_eq_nil_m himp_none hnoImpStatic a hst.2
  | .ref ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      exact collectOuterOf_eq_nil_of_hasBorrowsOf_false_m LLBCSharp.staticRegion a hst.1
    · rw [Bool.eq_false_iff.mpr hρ] at hst; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
      exact collectOuterOf_static_eq_nil_m himp_none hnoImpStatic a hst.2
  | .refMut ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      have hρ_eq : ρ = LLBCSharp.staticRegion := beq_iff_eq.mp hρ
      subst hρ_eq
      dsimp only [GTy.collectOuterOf]
      rw [bne_self_eq_false, Bool.false_and]
      exact collectOuterOf_eq_nil_of_hasBorrowsOf_false_m LLBCSharp.staticRegion a hst.1
    · rw [Bool.eq_false_iff.mpr hρ] at hst
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      dsimp only [GTy.collectOuterOf]
      rw [mayContainStaticOf_false_not_containsStatic_m hnoImpStatic a hst.1,
        collectOuterOf_static_eq_nil_m himp_none hnoImpStatic a hst.2, Bool.and_false]
      rfl

private theorem outerOf_eq_collectNestedOuterRegions_of_ws2 {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    {paramTys : List GTy} {retTy : GTy}
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true)
    (hr_st : retTy.staticShapeOkOf tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hr_regs : ∀ r, retTy.containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hself : (paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps) = true)
    (hws2 : wellShapedNested2SigGen tps regions paramTys retTy = true) :
    let allRegs := regions ++ implicitRegsGen tps
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    let outerOf_c := fun c =>
      (((paramTys.map (substGTySym θ)).flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
        (substGTySym θ retTy).collectNestedOuterRegions c).eraseDups
    (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
      !(outerOf r).isEmpty = true → outerOf_c c = outerOf r) ∧
    (LLBCSharp.nestedInnerRegionsOf (allRegs.flatMap (mapRegion tps θ))
        (paramTys.map (substGTySym θ)) (substGTySym θ retTy) = [] →
      ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r, outerOf r = []) ∧
    (LLBCSharp.nestedInnerRegionsOf (allRegs.flatMap (mapRegion tps θ))
        (paramTys.map (substGTySym θ)) (substGTySym θ retTy) ≠ [] →
      (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r, outerOf_c c = outerOf r) ∧
      (∀ r ∈ allRegs, !(outerOf r).isEmpty = true → ∀ ρ ∈ outerOf r,
        ρ ∈ allRegs ∧ ExplicitRegScoped tps θ ρ)) := by
  intro allRegs outerOf outerOf_c
  let allRegs' := LLBCSharp.staticRegion :: allRegs
  have hall_sc := allRegs_scoped hreg_disj
  have hall_sc' : ∀ r ∈ allRegs', ScopedReg tps θ r := fun r hr =>
    (List.mem_cons.mp hr).elim (fun h => h ▸ scopedReg_staticRegion hval hnoImpStatic) (hall_sc r)
  have hp_regs' : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → r ∈ allRegs' :=
    fun τ hτ r hr => List.mem_cons.mpr (hp_regs τ hτ r hr)
  have hr_regs' : ∀ r, retTy.containsRegion tps r = true → r ∈ allRegs' :=
    fun r hr => List.mem_cons.mpr (hr_regs r hr)
  have houter_static : outerOf LLBCSharp.staticRegion = [] := by
    dsimp only [outerOf]
    have hp_nil : paramTys.flatMap (GTy.collectOuterOf LLBCSharp.staticRegion tps) = [] :=
      List.flatMap_eq_nil_iff.mpr fun τ hτ => collectOuterOf_static_eq_nil_m himp_none hnoImpStatic τ (hp_st τ hτ)
    have hr_nil : retTy.collectOuterOf LLBCSharp.staticRegion tps = [] :=
      collectOuterOf_static_eq_nil_m himp_none hnoImpStatic retTy hr_st
    simp [hp_nil, hr_nil]
  have hni_allRegs' : ∀ r ∈ allRegs', !(outerOf r).isEmpty = true →
      r ∈ allRegs.filter (fun r => !(outerOf r).isEmpty) := by
    intro r hr hne'
    rcases List.mem_cons.mp hr with rfl | hr_all
    · rw [houter_static] at hne'; cases hne'
    · exact List.mem_filter.mpr ⟨hr_all, hne'⟩
  have hco_eq_of_ne :
      (allRegs.filter (fun r => !(outerOf r).isEmpty)) ≠ [] →
      (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r, outerOf_c c = outerOf r) ∧
      (∀ r ∈ allRegs, !(outerOf r).isEmpty = true → ∀ ρ ∈ outerOf r,
        ρ ∈ allRegs ∧ ExplicitRegScoped tps θ ρ) := by
    intro hne
    have hws_un := hws2
    dsimp only [wellShapedNested2SigGen] at hws_un
    split at hws_un
    · next hni_e =>
      exfalso; apply hne
      cases hf : allRegs.filter (fun r => !(outerOf r).isEmpty)
      · rfl
      · rw [hf] at hni_e; cases hni_e
    · simp only [Bool.and_eq_true] at hws_un
      simp only [Bool.and_eq_true] at hself
      have hdisj : ∀ ρ ∈ allRegs.filter (fun r => !(outerOf r).isEmpty),
          ∀ ρ' ∈ outerOf ρ, ρ' ∈ allRegs ∧ ρ' ∉ allRegs.filter (fun r => !(outerOf r).isEmpty) := by
        intro ρ hρ ρ' hρ'
        have hall_pa := List.all_eq_true.mp hws_un.2 ρ hρ
        simp only [Bool.and_eq_true] at hall_pa
        have hpa := List.all_eq_true.mp hall_pa.1.1.1.1.1.1.1.1.1.1 ρ' hρ'
        simp only [Bool.and_eq_true, List.contains_eq_mem, Bool.not_eq_true'] at hpa
        exact ⟨of_decide_eq_true hpa.1, of_decide_eq_false hpa.2⟩
      have hdisj' : ∀ ρ ∈ allRegs.filter (fun r => !(outerOf r).isEmpty),
          ∀ ρ' ∈ outerOf ρ, ρ' ∈ allRegs' ∧ ρ' ∉ allRegs.filter (fun r => !(outerOf r).isEmpty) :=
        fun ρ hρ ρ' hρ' => ⟨List.mem_cons_of_mem _ (hdisj ρ hρ ρ' hρ').1, (hdisj ρ hρ ρ' hρ').2⟩
      have hflat_p : ∀ τ ∈ paramTys, flatInnerMutGen tps τ = true := by
        intro τ hτ
        have hself_τ : τ.hasSelfNestedMutGen tps = false := by
          have hs := List.all_eq_true.mp hself.1 τ hτ
          simpa using hs
        exact flatInnerMutGen_of_wellShaped himp allRegs' outerOf (allRegs.filter (fun r => !(outerOf r).isEmpty))
          hni_allRegs' hdisj' (hp_sh τ hτ) hself_τ (hp_regs' τ hτ)
          (fun r ρ hρ => by
            simp only [outerOf, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
            exact Or.inl ⟨τ, hτ, hρ⟩)
      have hflat_r : flatInnerMutGen tps retTy = true := by
        have hself_r : retTy.hasSelfNestedMutGen tps = false := by
          simpa using hself.2
        exact flatInnerMutGen_of_wellShaped himp allRegs' outerOf (allRegs.filter (fun r => !(outerOf r).isEmpty))
          hni_allRegs' hdisj' hr_sh hself_r hr_regs'
          (fun r ρ hρ => by
            simp only [outerOf, List.mem_eraseDups, List.mem_append]
            exact Or.inr hρ)
      refine ⟨?_, ?_⟩
      · intro r hr c hc
        dsimp only [outerOf_c, outerOf]
        congr 1
        congr 1
        · rw [List.flatMap_map]
          apply flatMap_congr_mem
          intro τ hτ
          exact collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
            hall_sc' (List.mem_cons_of_mem _ hr) hc (hp_sh τ hτ) (hflat_p τ hτ) (hp_exp τ hτ) (hp_regs' τ hτ)
        · exact collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
            hall_sc' (List.mem_cons_of_mem _ hr) hc hr_sh hflat_r hr_exp hr_regs'
      · intro r hr hne' ρ hρ
        have hρ_in := hdisj r (List.mem_filter.mpr ⟨hr, hne'⟩) ρ hρ
        refine ⟨hρ_in.1, ?_⟩
        simp only [outerOf, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hρ
        rcases hρ with ⟨τ, hτ, hρ⟩ | hρ
        · exact hp_exp τ hτ ρ (collectOuterOf_mem_allExplicitRegions hρ)
        · exact hr_exp ρ (collectOuterOf_mem_allExplicitRegions hρ)
  have hsub_if_nil :
      allRegs.filter (fun r => !(outerOf r).isEmpty) = [] →
      ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r, outerOf_c c = [] ∧ outerOf r = [] := by
    intro hnil r hr c hc
    have hr_nil : outerOf r = [] := by
      have hnot : ¬ (r ∈ allRegs.filter (fun r => !(outerOf r).isEmpty)) := by rw [hnil]; simp
      simp only [List.mem_filter, not_and, Bool.not_eq_true] at hnot
      have he := hnot hr
      cases ho : outerOf r <;> simp_all
    refine ⟨?_, hr_nil⟩
    have hc_mem : ∀ ρ, ρ ∉ outerOf_c c := by
      intro ρ hρ
      simp only [outerOf_c, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hρ
      have hmem_o : ρ ∈ outerOf r := by
        simp only [outerOf, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
        rcases hρ with ⟨τ', ⟨τ, hτ, rfl⟩, hρ'⟩ | hρ'
        · exact Or.inl ⟨τ, hτ, collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq
            hall_sc' (List.mem_cons_of_mem _ hr) hc (hp_sh τ hτ) (hp_exp τ hτ) (hp_regs' τ hτ) ρ hρ'⟩
        · exact Or.inr (collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq
            hall_sc' (List.mem_cons_of_mem _ hr) hc hr_sh hr_exp hr_regs' ρ hρ')
      rw [hr_nil] at hmem_o; cases hmem_o
    cases hco : outerOf_c c with
    | nil => rfl
    | cons ρ _ => exact absurd (hco ▸ List.mem_cons_self) (hc_mem ρ)
  have hisNested_eq : ∀ c, LLBCSharp.isNestedInnerRegion
      ((paramTys.map (substGTySym θ)).map (fun τ => ("", τ))) (substGTySym θ retTy) c =
      !(outerOf_c c).isEmpty := by
    intro c
    dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, outerOf_c]
    simp only [List.flatMap_map]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr c hc hne'
    cases hni : allRegs.filter (fun r => !(outerOf r).isEmpty) with
    | nil => exact absurd (hsub_if_nil hni r hr c hc).2 (by cases h : outerOf r <;> simp_all)
    | cons _ _ => exact (hco_eq_of_ne (by simp [hni])).1 r hr c hc
  · intro hni_c r hr c hc
    cases hni : allRegs.filter (fun r => !(outerOf r).isEmpty) with
    | nil => exact (hsub_if_nil hni r hr c hc).2
    | cons _ _ =>
      have hceq := (hco_eq_of_ne (by simp [hni])).1 r hr c hc
      have hnot : c ∉ LLBCSharp.nestedInnerRegionsOf (allRegs.flatMap (mapRegion tps θ))
          (paramTys.map (substGTySym θ)) (substGTySym θ retTy) := by
        rw [hni_c]; simp
      simp only [LLBCSharp.nestedInnerRegionsOf, List.mem_filter, List.mem_flatMap, not_and,
        Bool.not_eq_true] at hnot
      have he := hnot ⟨r, hr, hc⟩
      rw [hisNested_eq c] at he
      rw [← hceq]
      cases ho : outerOf_c c with
      | nil => rfl
      | cons _ _ => rw [ho] at he; cases he
  · intro hne_c
    cases hni : allRegs.filter (fun r => !(outerOf r).isEmpty) with
    | nil =>
      exfalso
      apply hne_c
      cases hni_c : LLBCSharp.nestedInnerRegionsOf (allRegs.flatMap (mapRegion tps θ))
          (paramTys.map (substGTySym θ)) (substGTySym θ retTy) with
      | nil => rfl
      | cons c _ =>
        have hc_in : c ∈ LLBCSharp.nestedInnerRegionsOf (allRegs.flatMap (mapRegion tps θ))
            (paramTys.map (substGTySym θ)) (substGTySym θ retTy) := by rw [hni_c]; exact List.mem_cons_self
        simp only [LLBCSharp.nestedInnerRegionsOf, List.mem_filter, List.mem_flatMap] at hc_in
        rcases hc_in with ⟨⟨r, hr, hc⟩, hne'⟩
        have hnil' := (hsub_if_nil hni r hr c hc).1
        rw [hisNested_eq c, hnil'] at hne'
        cases hne'
    | cons _ _ => exact hco_eq_of_ne (by simp [hni])

private theorem find?_zip_main_some {absIds mainImpIds : List LLBCSharp.AbsId}
    {regions imps : List LLBC.RegionVar}
    (hlen₁ : absIds.length = regions.length) (hlen₂ : mainImpIds.length = imps.length)
    (hnd_all : (regions ++ imps).Nodup)
    {r : LLBC.RegionVar} (hr : r ∈ regions ++ imps) :
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let mainId := ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    (mainPairs.find? (fun p => p.2 == r)).map Prod.fst = some mainId ∧ mainId ∈ absIds ++ mainImpIds := by
  intro mainPairs mainId
  have hmp : mainPairs = (absIds ++ mainImpIds).zip (regions ++ imps) := by
    dsimp only [mainPairs]; rw [List.zip_append hlen₁]
  have hlen : (absIds ++ mainImpIds).length = (regions ++ imps).length := by
    simp [hlen₁, hlen₂]
  obtain ⟨id, hfind, hid⟩ := find?_zip_fst_eq hlen hnd_all hr
  rw [← hmp] at hfind
  have hmap : (mainPairs.find? (fun p => p.2 == r)).map Prod.fst = some id := by
    rw [hfind]; rfl
  have hid_eq : mainId = id := by dsimp only [mainId]; rw [hmap]; rfl
  rw [hid_eq]
  exact ⟨hmap, hid⟩

private theorem find?_zip_mem_fst {ids : List LLBCSharp.AbsId} {rs : List LLBC.RegionVar}
    {p : LLBCSharp.AbsId × LLBC.RegionVar} (h : (ids.zip rs).find? (fun q => q.2 == p.2) = some p) :
    p.1 ∈ ids := (List.of_mem_zip (List.mem_of_find?_eq_some h)).1

private theorem buildCallAbsList_waits_edges_mem (tps : List TyParamDecl)
    (regions : List LLBC.RegionVar) (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length) :
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    ∀ B ∈ newAbs, ∀ id, (id ∈ B.waitsOn ∨ id ∈ B.edgeOutIds) → id ∈ absIds ++ pipeIds ++ mainImpIds := by
  intro newAbs B hB id hid
  dsimp only [newAbs, buildCallAbsList] at hB
  rw [List.mem_flatMap] at hB
  rcases hB with ⟨r, hr, hmem⟩
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedRegs := (regions ++ implicitRegsGen tps).filter (fun r => !(outerOf r).isEmpty)
  let mainPairs := absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)
  let pipePairs := pipeIds.zip nestedRegs
  have hm_in : ∀ x ∈ mainPairs, x.1 ∈ absIds ++ mainImpIds := by
    intro ⟨a, b⟩ hx
    rw [List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (List.of_mem_zip hx).1
    · exact Or.inr (List.of_mem_zip hx).1
  have hp_in : ∀ x ∈ pipePairs, x.1 ∈ pipeIds := fun ⟨a, b⟩ hx => (List.of_mem_zip hx).1
  have hmain := find?_zip_main_some hlenAbs hlenImp hnd_all hr
  have hid_main : ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ mainImpIds := hmain.2
  have houters : ∀ x ∈ (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst),
      x ∈ absIds ++ mainImpIds := by
    intro x hx
    rw [List.mem_filterMap] at hx
    rcases hx with ⟨ρ, _, hres⟩
    cases hf : mainPairs.find? (fun p => p.2 == ρ) with
    | none => simp [hf] at hres
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at hres; subst hres
      exact hm_in p (List.mem_of_find?_eq_some hf)
  have houtEdges : ∀ x ∈ (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
      (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst), x ∈ pipeIds := by
    intro x hx
    rw [List.mem_filterMap] at hx
    rcases hx with ⟨r_in, _, hres⟩
    cases hf : pipePairs.find? (fun p => p.2 == r_in) with
    | none => simp [hf] at hres
    | some p =>
      simp only [hf, Option.map_some, Option.some.injEq] at hres; subst hres
      exact hp_in p (List.mem_of_find?_eq_some hf)
  have hall_mem : ∀ x ∈ absIds ++ mainImpIds, x ∈ absIds ++ pipeIds ++ mainImpIds := by
    intro x hx; rw [List.mem_append, List.mem_append]; rw [List.mem_append] at hx
    rcases hx with h | h; exact Or.inl (Or.inl h); exact Or.inr h
  have hp_all : ∀ x ∈ pipeIds, x ∈ absIds ++ pipeIds ++ mainImpIds := by
    intro x hx; rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr hx)
  split at hmem
  · rw [List.mem_singleton] at hmem; subst hmem
    rcases hid with h | h
    · cases h
    · exact hp_all id (houtEdges id h)
  · next hne =>
    have hr_nest : r ∈ nestedRegs :=
      List.mem_filter.mpr ⟨hr, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hne⟩
    obtain ⟨idp, hfp, hidp⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr_nest
    have hid_pipe : ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ pipeIds := by
      have hmap : (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some idp := by rw [hfp]; rfl
      rw [hmap]; exact hidp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · rcases hid with h | h
      · exact hall_mem id (houters id h)
      · rw [List.mem_singleton] at h; subst h; exact hall_mem _ hid_main
    · rcases hid with h | h
      · rw [List.mem_singleton] at h; subst h; exact hp_all _ hid_pipe
      · cases h

theorem gInstSig_erasedAbsEmptyVals {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r', (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r' = true →
      r' = LLBCSharp.staticRegion ∨ r' ∈ sig.regions.map regMap ++ implicitRegsGen tps) :
    ErasedAbsEmptyVals tps θ Ω' := by
  cases hsig
  next paramTys retTy _ _ _ A_in_vals A_in_projs P_in A_out P_out M_out staticId
      hparamTys hretTy _ _ _ _ _ _ _ hin hout _ _ _ _ _ _ _ _ hnewAbs hΩ' _ _ hnoImpStatic _ _ =>
    subst hparamTys hretTy hΩ' hnewAbs
    have hreg_disj' : ∀ r ∈ LLBCSharp.staticRegion :: sig.regions.map regMap, ExplicitRegScoped tps θ r :=
      fun r hr => (List.mem_cons.mp hr).elim
        (fun h => h ▸ explicitRegScoped_staticRegion hval hnoImpStatic) (hreg_disj r)
    have hr_regs' : ∀ r', (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r' = true →
        r' ∈ (LLBCSharp.staticRegion :: sig.regions.map regMap) ++ implicitRegsGen tps :=
      fun r' hr' => by simpa [List.cons_append] using hr_regs r' hr'
    obtain ⟨_, _, _, _, hn, _, _, _, _, _, _⟩ :=
      projOutputGen_substNested hval himp himp_none himp_uniq htp_uniq hflat_tvar hreg_disj' hout hr_sh hr_exp hr_regs'
    intro B hB hBer
    simp only [GState.pushAbsList, List.mem_append] at hB
    rcases hB with hB | (hB | hB)
    · exact her B hB hBer
    · dsimp only [buildCallAbsList] at hB
      rw [List.mem_flatMap] at hB
      rcases hB with ⟨r, hr, hmem⟩
      have hpi : Nonempty _ := hin r hr
      rcases hpi with ⟨hpi⟩
      have he_r : (mapRegion tps θ r).isEmpty = true := by
        split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        · subst hmem
          dsimp only [GRegionAbs.isErased] at hBer
          simp only [Bool.and_eq_true, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hBer
          exact hBer.2
        · rcases hmem with rfl | rfl <;>
          · dsimp only [GRegionAbs.isErased] at hBer
            simp only [Bool.and_eq_true, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hBer
            exact hBer.2
      have hnil : mapRegion tps θ r = [] := by
        cases hmr : mapRegion tps θ r
        · rfl
        · rw [hmr] at he_r; cases he_r
      obtain ⟨hinv, hinm, hinp⟩ := projInputs_mapRegion_nil_empty hnil hpi hp_exp
      obtain ⟨houtv, houtm, houtm', houtp⟩ := hn r hnil
      have houtv_nil : (A_out r).1 = [] := List.map_eq_nil_iff.mp houtv
      split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      · subst hmem
        refine ⟨by simp [hinv, houtv_nil], fun p hp => ?_⟩
        simp only [List.mem_append] at hp
        rcases hp with (h | h) | h
        · exact hinm p h
        · exact (List.filterMap_eq_nil_iff.mp houtm) p h
        · exact (List.filterMap_eq_nil_iff.mp houtm') p h
      · rcases hmem with rfl | rfl
        · refine ⟨rfl, fun p hp => ?_⟩
          rcases List.mem_append.mp hp with h | h
          · exact hinp p h
          · exact (List.filterMap_eq_nil_iff.mp houtp) p h
        · refine ⟨by simp [hinv, houtv_nil], fun p hp => ?_⟩
          simp only [List.mem_append] at hp
          rcases hp with (h | h) | h
          · exact hinm p h
          · exact (List.filterMap_eq_nil_iff.mp houtm) p h
          · exact (List.filterMap_eq_nil_iff.mp houtm') p h
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
      simp [GRegionAbs.isErased] at hBer

private theorem buildCallAbsList_keepIds_spec {tps : List TyParamDecl} {θ : TySubst}
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId) (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    let imps := implicitRegsGen tps
    let allRegs := regions ++ imps
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let pipePairs := pipeIds.zip nestedRegs
    let mainIdOf := fun r => ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let pipeIdOf := fun r => ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    (∀ r ∈ allRegs, mainIdOf r ∈ keepIds ↔ !(mapRegion tps θ r).isEmpty = true) ∧
    (∀ r ∈ nestedRegs, pipeIdOf r ∈ keepIds ↔ !(mapRegion tps θ r).isEmpty = true) ∧
    (∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs, mainIdOf r₁ = mainIdOf r₂ → r₁ = r₂) ∧
    (∀ r₁ ∈ nestedRegs, ∀ r₂ ∈ nestedRegs, pipeIdOf r₁ = pipeIdOf r₂ → r₁ = r₂) ∧
    (∀ r₁ ∈ allRegs, ∀ r₂ ∈ nestedRegs, mainIdOf r₁ ≠ pipeIdOf r₂) := by
  intro imps allRegs outerOf nestedRegs mainPairs pipePairs mainIdOf pipeIdOf newAbs keepIds
  have hnd_mainIds : (absIds ++ mainImpIds).Nodup := by
    rw [List.nodup_append] at hnodupAbs
    have hnd12 := hnodupAbs.1
    rw [List.nodup_append] at hnd12
    rw [List.nodup_append]
    exact ⟨hnd12.1, hnodupAbs.2.1, fun a ha b hb => hnodupAbs.2.2 a (List.mem_append_left _ ha) b hb⟩
  have hnd_pipeIds : pipeIds.Nodup := by
    rw [List.nodup_append] at hnodupAbs
    exact (List.nodup_append.mp hnodupAbs.1).2.1
  have hnd_nest : nestedRegs.Nodup := hnd_all.filter _
  have hm_pair : ∀ r ∈ allRegs, (mainIdOf r, r) ∈ (absIds ++ mainImpIds).zip allRegs ∧ mainIdOf r ∈ absIds ++ mainImpIds := by
    intro r hr
    have hm := find?_zip_main_some hlenAbs hlenImp hnd_all hr
    have hmp : mainPairs = (absIds ++ mainImpIds).zip allRegs := by
      dsimp only [mainPairs, allRegs, imps]; rw [List.zip_append hlenAbs]
    have hlen : (absIds ++ mainImpIds).length = allRegs.length := by simp [hlenAbs, hlenImp, allRegs, imps]
    obtain ⟨id, hfind, hid⟩ := find?_zip_fst_eq hlen hnd_all hr
    have hmap : (mainPairs.find? (fun p => p.2 == r)).map Prod.fst = some id := by
      rw [hmp, hfind]; rfl
    have hid_eq : mainIdOf r = id := by dsimp only [mainIdOf]; rw [hmap]; rfl
    rw [hid_eq]
    exact ⟨List.mem_of_find?_eq_some hfind, hid⟩
  have hp_pair : ∀ r ∈ nestedRegs, (pipeIdOf r, r) ∈ pipePairs ∧ pipeIdOf r ∈ pipeIds := by
    intro r hr
    obtain ⟨id, hfind, hid⟩ := find?_zip_fst_eq hlenPipe hnd_nest hr
    have hmap : (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some id := by
      dsimp only [pipePairs]; rw [hfind]; rfl
    have hid_eq : pipeIdOf r = id := by dsimp only [pipeIdOf]; rw [hmap]; rfl
    rw [hid_eq]
    exact ⟨List.mem_of_find?_eq_some hfind, hid⟩
  have hm_inj : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs, mainIdOf r₁ = mainIdOf r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    exact nodup_zip_fst_inj hnd_mainIds (hm_pair r₁ hr₁).1 (heq ▸ (hm_pair r₂ hr₂).1)
  have hp_inj : ∀ r₁ ∈ nestedRegs, ∀ r₂ ∈ nestedRegs, pipeIdOf r₁ = pipeIdOf r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    exact nodup_zip_fst_inj hnd_pipeIds (hp_pair r₁ hr₁).1 (heq ▸ (hp_pair r₂ hr₂).1)
  have hmp_disj : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ nestedRegs, mainIdOf r₁ ≠ pipeIdOf r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hm1 := (hm_pair r₁ hr₁).2
    have hp2 := (hp_pair r₂ hr₂).2
    rw [List.nodup_append] at hnodupAbs
    have h12 := (List.nodup_append.mp hnodupAbs.1).2.2
    rcases List.mem_append.mp hm1 with h1 | h1
    · exact h12 (mainIdOf r₁) h1 (pipeIdOf r₂) hp2 heq
    · exact hnodupAbs.2.2 (pipeIdOf r₂) (List.mem_append_right _ hp2) (mainIdOf r₁) h1 heq.symm
  have hnot_erased_eq : ∀ r ∈ allRegs,
      (!((!(regions.contains r) && (mapRegion tps θ r).isEmpty))) = !(mapRegion tps θ r).isEmpty := by
    intro r _
    cases hc : regions.contains r
    · simp
    · have hr_in : r ∈ regions := List.contains_iff_mem.mp hc
      have hmr := (hreg_disj r hr_in).mapRegion_eq
      simp [hmr]
  have hB_spec : ∀ B ∈ newAbs, ∃ r ∈ allRegs,
      (B.absId = mainIdOf r ∨ (r ∈ nestedRegs ∧ B.absId = pipeIdOf r)) ∧
      ((!B.isErased tps θ) = !(mapRegion tps θ r).isEmpty) := by
    intro B hB
    dsimp only [newAbs, buildCallAbsList] at hB
    rw [List.mem_flatMap] at hB
    rcases hB with ⟨r, hr, hmem⟩
    have her_eq : (!B.isErased tps θ) = !(mapRegion tps θ r).isEmpty := by
      have hne_imp : ∀ B' : GRegionAbs, B'.regions = [r] →
          B'.isImplicit = !(regions.contains r) →
          (!B'.isErased tps θ) = !(mapRegion tps θ r).isEmpty := by
        intro B' hreg his
        change (!((B'.isImplicit && (B'.regions.flatMap (mapRegion tps θ)).isEmpty))) = !(mapRegion tps θ r).isEmpty
        rw [hreg, his, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hnot_erased_eq r hr
      split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      · subst hmem; exact hne_imp _ rfl rfl
      · rcases hmem with rfl | rfl <;> exact hne_imp _ rfl rfl
    refine ⟨r, hr, ?_, her_eq⟩
    split at hmem
    · rw [List.mem_singleton] at hmem; subst hmem; exact Or.inl rfl
    · next hne =>
      have hr_nest : r ∈ nestedRegs :=
        List.mem_filter.mpr ⟨hr, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hne⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr ⟨hr_nest, rfl⟩
      · exact Or.inl rfl
  refine ⟨?_, ?_, hm_inj, hp_inj, hmp_disj⟩
  · intro r hr
    constructor
    · intro hmem
      simp only [keepIds, List.mem_map, List.mem_filter] at hmem
      rcases hmem with ⟨B, ⟨hB, hne⟩, hid⟩
      obtain ⟨r', hr', hwhich, heq_er⟩ := hB_spec B hB
      rw [heq_er] at hne
      rcases hwhich with h1 | ⟨hrn', h2⟩
      · rw [h1] at hid
        have rreq := hm_inj r' hr' r hr hid
        subst rreq; exact hne
      · rw [h2] at hid
        exact absurd hid.symm (hmp_disj r hr r' hrn')
    · intro hne
      simp only [keepIds, List.mem_map, List.mem_filter]
      by_cases ho : (outerOf r).isEmpty = true
      · let B : GRegionAbs :=
          { absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
            projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [],
            edgeOutIds := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
              (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst),
            isImplicit := !(regions.contains r), isPipe := false, noPureShr := noPureShr }
        refine ⟨B, ⟨?_, ?_⟩, rfl⟩
        · dsimp only [newAbs, buildCallAbsList]
          rw [List.mem_flatMap]
          refine ⟨r, hr, ?_⟩
          change B ∈ if (outerOf r).isEmpty = true then _ else _
          simp only [ho, ↓reduceIte]
          exact List.mem_cons_self
        · dsimp only [GRegionAbs.isErased, B]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [hnot_erased_eq r hr]; exact hne
      · let B : GRegionAbs :=
          { absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
            projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [pipeIdOf r],
            edgeOutIds := [], isImplicit := !(regions.contains r), isPipe := false, noPureShr := noPureShr }
        refine ⟨B, ⟨?_, ?_⟩, rfl⟩
        · dsimp only [newAbs, buildCallAbsList]
          rw [List.mem_flatMap]
          refine ⟨r, hr, ?_⟩
          change B ∈ if (outerOf r).isEmpty = true then _ else _
          simp only [ho, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · dsimp only [GRegionAbs.isErased, B]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [hnot_erased_eq r hr]; exact hne
  · intro r hr
    have hr_all : r ∈ allRegs := (List.mem_filter.mp hr).1
    have ho_ne : (outerOf r).isEmpty ≠ true := by
      have hf := (List.mem_filter.mp hr).2
      cases hb : (outerOf r).isEmpty <;> simp_all
    constructor
    · intro hmem
      simp only [keepIds, List.mem_map, List.mem_filter] at hmem
      rcases hmem with ⟨B, ⟨hB, hne⟩, hid⟩
      obtain ⟨r', hr', hwhich, heq_er⟩ := hB_spec B hB
      rw [heq_er] at hne
      rcases hwhich with h1 | ⟨hrn', h2⟩
      · rw [h1] at hid
        exact absurd hid (hmp_disj r' hr' r hr)
      · rw [h2] at hid
        have rreq := hp_inj r' hrn' r hr hid
        subst rreq; exact hne
    · intro hne
      simp only [keepIds, List.mem_map, List.mem_filter]
      let B : GRegionAbs :=
        { absId := pipeIdOf r, regions := [r], vals := [], projs := P_in r ++ P_out r,
          waitsOn := (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst),
          edgeOutIds := [mainIdOf r], isImplicit := !(regions.contains r), isPipe := true,
          noPureShr := noPureShr }
      refine ⟨B, ⟨?_, ?_⟩, rfl⟩
      · dsimp only [newAbs, buildCallAbsList]
        rw [List.mem_flatMap]
        refine ⟨r, hr_all, ?_⟩
        change B ∈ if (outerOf r).isEmpty = true then _ else _
        simp only [ho_ne, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_self
      · dsimp only [GRegionAbs.isErased, B]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hnot_erased_eq r hr_all]; exact hne

private theorem filterMap_map_zip_eq {β : Type _}
    (f : LLBC.RegionVar → List LLBC.RegionVar) (g : LLBC.RegionVar → LLBCSharp.AbsId)
    (h : LLBCSharp.AbsId × LLBC.RegionVar → β) :
    ∀ {xs : List LLBC.RegionVar}, (∀ x ∈ xs, (f x).length ≤ 1) →
      ((xs.filterMap (fun x => if (f x).isEmpty then none else some (g x))).zip (xs.flatMap f)).map h =
        xs.flatMap (fun x => match f x with | [c] => [h (g x, c)] | _ => [])
  | [], _ => rfl
  | x :: xs, hlen => by
    have ih := filterMap_map_zip_eq f g h (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
    have hx := hlen x List.mem_cons_self
    cases hfx : f x with
    | nil =>
      simp only [List.filterMap_cons, List.flatMap_cons, hfx, List.isEmpty_nil, ↓reduceIte,
        List.nil_append]
      exact ih
    | cons c tl =>
      cases tl with
      | nil =>
        simp only [List.filterMap_cons, List.flatMap_cons, hfx, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.zip_cons_cons, List.map_cons]
        exact congrArg (h (g x, c) :: ·) ih
      | cons d tl' => rw [hfx] at hx; simp at hx

private theorem filterMap_if_nodup {α β : Type _} (p : α → Bool) (g : α → β) :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, g x = g y → x = y) →
      (xs.filterMap (fun x => if p x then none else some (g x))).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    simp only [List.nodup_cons] at hnd
    have ih := filterMap_if_nodup p g hnd.2
      (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    dsimp only [List.filterMap_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨y, hy, hres⟩
      cases hpy : p y
      · simp only [hpy, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
        have hxy := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hres
        subst hxy
        exact hnd.1 hy
      · simp [hpy] at hres
    · simp only [↓reduceIte]; exact ih

private theorem substGRegionAbs?_eq_none_of_isImplicit {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {B : GRegionAbs} {r : LLBC.RegionVar}
    (hi : B.isImplicit = true) (hr : B.regions = [r]) (hnil : mapRegion tps θ r = []) :
    substGRegionAbs? tps θ keptIds B = none := by
  simp [substGRegionAbs?, substGRegionAbsWith?, GRegionAbs.isErased, hi, hr, hnil]

private theorem substGRegionAbs?_step {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId}
    {id : LLBCSharp.AbsId} {r c : LLBC.RegionVar} (vals : List GVal) (projs : List GAbsProj)
    (waitsOn edgeOutIds : List LLBCSharp.AbsId) {isImp isPipe noPureShr : Bool}
    (hc : mapRegion tps θ r = [c])
    (vals_c : List LLBCSharp.Val) (projs_c : List LLBCSharp.AbsProj)
    (waits_c : List LLBCSharp.AbsId) (edge_c : List (LLBCSharp.AbsId × List LLBC.DataTy))
    (hvals : vals.map (substGVal θ) = vals_c)
    (hprojs : projs.filterMap (substGAbsProj? tps θ) = projs_c)
    (hwaits : waitsOn.filter (fun x => keptIds.contains x) = waits_c)
    (hedge : (edgeOutIds.filter (fun x => keptIds.contains x)).map (fun x => (x, ([] : List LLBC.DataTy))) = edge_c) :
    let B : GRegionAbs :=
      { absId := id, regions := [r], vals := vals, projs := projs, waitsOn := waitsOn,
        edgeOutIds := edgeOutIds, isImplicit := isImp, isPipe := isPipe, noPureShr := noPureShr }
    let Bc : LLBCSharp.RegionAbs :=
      { absId := id, regions := [c], vals := vals_c, projs := projs_c, waitsOn := waits_c,
        edgeOutTys := edge_c, noPureShr := noPureShr }
    substGRegionAbs? tps θ keptIds B = some Bc := by
  intro B Bc
  have hner : B.isErased tps θ = false := by
    simp [B, GRegionAbs.isErased, hc]
  have hvals' : vals.map (substGValWith false (fun _ => 0) θ) = vals_c := by
    rw [← hvals]; exact List.map_congr_left (fun v _ => substGValWith_false_eq _ θ v)
  dsimp only [B, Bc] at hner ⊢
  dsimp only [substGRegionAbs?, substGRegionAbsWith?]
  rw [ite_eq_right_iff.mpr (fun h => by rw [h] at hner; cases hner)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hc, hvals', hprojs, hwaits, hedge,
    Bool.false_eq_true, ↓reduceIte]

theorem buildCallAbsList_filterMap_flat {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    (hnodupRegs : regions.Nodup)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (paramTys : List GTy) (retTy : GTy)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    (noPureShr : Bool)
    {A_in_c A_out_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    (hA_in : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
      (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ))
    (hA_out : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_out_c c).1 = (A_out r).1.map (substGVal θ) ∧
      (A_out_c c).2 = (A_out r).2.filterMap (substGAbsProj? tps θ) ++ (M_out r).filterMap (substGAbsProj? tps θ))
    (hflat_o : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups = []) :
    let imps := implicitRegsGen tps
    let allRegs := regions ++ imps
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let mainIdOf := fun r => ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let regions_c := allRegs.flatMap (mapRegion tps θ)
    let absIds_c := allRegs.filterMap (fun r => if (mapRegion tps θ r).isEmpty then none else some (mainIdOf r))
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    absIds_c.length = regions_c.length ∧
    absIds_c.Nodup ∧
    (∀ id ∈ absIds_c, id ∈ absIds ++ pipeIds ++ mainImpIds) ∧
    newAbs.filterMap (substGRegionAbs? tps θ keepIds) =
      (absIds_c.zip regions_c).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_in_c ρ).1 ++ (A_out_c ρ).1
          projs := (A_in_c ρ).2 ++ (A_out_c ρ).2
          noPureShr := noPureShr }) := by
  intro imps allRegs mainPairs mainIdOf regions_c absIds_c newAbs keepIds
  have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
  have hall_sc := allRegs_scoped hreg_disj
  have hlen_mr : ∀ r ∈ allRegs, (mapRegion tps θ r).length ≤ 1 :=
    fun r hr => mapRegion_length_le_one hval himp_uniq (hall_sc r hr)
  have hks := buildCallAbsList_keepIds_spec hreg_disj absIds pipeIds mainImpIds paramTys retTy
    A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe hnodupAbs
  refine ⟨filterMap_len_eq_flatMap_len (mapRegion tps θ) mainIdOf hlen_mr,
    filterMap_if_nodup (fun r => (mapRegion tps θ r).isEmpty) mainIdOf hnd_all hks.2.2.1,
    ?_, ?_⟩
  · intro id hid
    rw [List.mem_filterMap] at hid
    rcases hid with ⟨r, hr, hres⟩
    split at hres
    · cases hres
    · injection hres with heq; subst heq
      have hfm := (find?_zip_main_some hlenAbs hlenImp hnd_all hr).2
      rw [List.mem_append] at hfm ⊢
      rcases hfm with h1 | h2
      · exact Or.inl (List.mem_append_left _ h1)
      · exact Or.inr h2
  · dsimp only [newAbs, buildCallAbsList]
    rw [filterMap_flatMap_eq]
    rw [filterMap_map_zip_eq (mapRegion tps θ) mainIdOf _ hlen_mr]
    apply flatMap_congr_mem
    intro r hr
    rcases mapRegion_eq_nil_or_singleton hval himp_uniq (hall_sc r hr) with hnil | ⟨c, hc⟩
    · have his : !(regions.contains r) = true := by
        cases hrc : regions.contains r
        · rfl
        · have hmr := (hreg_disj r (List.contains_iff_mem.mp hrc)).mapRegion_eq
          rw [hmr] at hnil; cases hnil
      rw [hnil]
      split
      · simp only [List.filterMap_cons, List.filterMap_nil]
        rw [substGRegionAbs?_eq_none_of_isImplicit his rfl hnil]
      · simp only [List.filterMap_cons, List.filterMap_nil]
        rw [substGRegionAbs?_eq_none_of_isImplicit his rfl hnil, substGRegionAbs?_eq_none_of_isImplicit his rfl hnil]
    · have ho_nil := hflat_o r hr c (hc ▸ List.mem_cons_self)
      have ho_emp : ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups.isEmpty = true := by
        rw [ho_nil]; rfl
      simp only [ho_emp, ↓reduceIte, List.filterMap_cons, List.filterMap_nil, hc]
      have hedge_nil : (((allRegs.filter (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).filter
          (fun r_in => (((paramTys.flatMap (GTy.collectOuterOf r_in tps)) ++ retTy.collectOuterOf r_in tps).eraseDups).contains r)).filterMap
          (fun r_in => ((pipeIds.zip (allRegs.filter (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty))).find?
            (fun p => p.2 == r_in)).map Prod.fst)).filter (fun id => keepIds.contains id) = [] := by
        rw [List.filter_eq_nil_iff]
        intro id hid
        rw [List.mem_filterMap] at hid
        rcases hid with ⟨r_in, hr_in, hres⟩
        have hr_in_f := (List.mem_filter.mp hr_in).1
        have hr_in_all := (List.mem_filter.mp hr_in_f).1
        have hmr_in_nil : mapRegion tps θ r_in = [] := by
          cases hmr : mapRegion tps θ r_in
          · rfl
          · next c_in tl =>
            exfalso
            have ho_in := hflat_o r_in hr_in_all c_in (hmr ▸ List.mem_cons_self)
            have hne_in := (List.mem_filter.mp hr_in_f).2
            rw [ho_in] at hne_in; cases hne_in
        have hid_eq : id = (((pipeIds.zip (allRegs.filter (fun r =>
            !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty))).find?
            (fun p => p.2 == r_in)).map Prod.fst).getD 0 := by
          rw [hres]; rfl
        have hnot_in : id ∉ keepIds := by
          rw [hid_eq, hks.2.1 r_in hr_in_f, hmr_in_nil]; simp
        simpa using hnot_in
      have hain := hA_in r hr c (hc ▸ List.mem_cons_self)
      have haout := hA_out r hr c (hc ▸ List.mem_cons_self)
      have hstep_m := substGRegionAbs?_step (keptIds := keepIds) (id := mainIdOf r)
        (A_in_vals r ++ (A_out r).1) (A_in_projs r ++ (A_out r).2 ++ M_out r) []
        ((allRegs.filter (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).filter
          (fun r_in => (((paramTys.flatMap (GTy.collectOuterOf r_in tps)) ++ retTy.collectOuterOf r_in tps).eraseDups).contains r) |>.filterMap
          (fun r_in => ((pipeIds.zip (allRegs.filter (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty))).find?
            (fun p => p.2 == r_in)).map Prod.fst))
        (isImp := !(regions.contains r)) (isPipe := false) (noPureShr := noPureShr) hc
        ((A_in_c c).1 ++ (A_out_c c).1) ((A_in_c c).2 ++ (A_out_c c).2) [] []
        (by rw [List.map_append, hain.1, haout.1])
        (by simp only [List.filterMap_append, hain.2, haout.2, List.append_assoc])
        rfl
        (by rw [hedge_nil, List.map_nil])
      dsimp only at hstep_m
      rw [hstep_m]

theorem buildCallAbsList_filterMap_nested {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    (hnodupRegs : regions.Nodup)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (paramTys : List GTy) (retTy : GTy)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    (noPureShr : Bool)
    {A_in_c A_out_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {P_in_c P_out_c : LLBC.RegionVar → List LLBCSharp.AbsProj}
    (hA_in : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
      (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ))
    (hP_in : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      P_in_c c = (P_in r).filterMap (substGAbsProj? tps θ))
    (hA_out : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_out_c c).1 = (A_out r).1.map (substGVal θ) ∧
      (A_out_c c).2 = (A_out r).2.filterMap (substGAbsProj? tps θ) ++ (M_out r).filterMap (substGAbsProj? tps θ))
    (hP_out : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      P_out_c c = (P_out r).filterMap (substGAbsProj? tps θ))
    (houter_eq : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (((paramTys.map (substGTySym θ)).flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
        (substGTySym θ retTy).collectNestedOuterRegions c).eraseDups =
      ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups)
    (houter_regs : ∀ r ∈ regions ++ implicitRegsGen tps,
      !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty = true →
      ∀ ρ ∈ ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups,
        ρ ∈ regions ++ implicitRegsGen tps ∧ ExplicitRegScoped tps θ ρ) :
    let imps := implicitRegsGen tps
    let allRegs := regions ++ imps
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let pipePairs := pipeIds.zip nestedRegs
    let mainIdOf := fun r => ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let pipeIdOf := fun r => ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let regions_c := allRegs.flatMap (mapRegion tps θ)
    let paramTys_c := paramTys.map (substGTySym θ)
    let retTy_c := substGTySym θ retTy
    let nestedInner_c := LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c
    let absIds_c := allRegs.filterMap (fun r => if (mapRegion tps θ r).isEmpty then none else some (mainIdOf r))
    let pipeIds_c := nestedRegs.filterMap (fun r => if (mapRegion tps θ r).isEmpty then none else some (pipeIdOf r))
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    nestedInner_c = nestedRegs.flatMap (mapRegion tps θ) ∧
    absIds_c.length = regions_c.length ∧
    pipeIds_c.length = nestedInner_c.length ∧
    (absIds_c ++ pipeIds_c).Nodup ∧
    (∀ id ∈ absIds_c ++ pipeIds_c, id ∈ absIds ++ pipeIds ++ mainImpIds) ∧
    newAbs.filterMap (substGRegionAbs? tps θ keepIds) =
      LLBCSharp.buildNestedAbsList regions_c nestedInner_c absIds_c pipeIds_c
        (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c)
        (fun _ => []) (fun ρ => P_in_c ρ ++ P_out_c ρ)
        (fun ρ => (A_in_c ρ).1 ++ (A_out_c ρ).1) (fun ρ => (A_in_c ρ).2 ++ (A_out_c ρ).2)
        (fun _ => []) (fun _ _ => []) noPureShr := by
  intro imps allRegs outerOf nestedRegs mainPairs pipePairs mainIdOf pipeIdOf regions_c
    paramTys_c retTy_c nestedInner_c absIds_c pipeIds_c newAbs keepIds
  have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
  have hall_sc := allRegs_scoped hreg_disj
  have hlen_mr : ∀ r ∈ allRegs, (mapRegion tps θ r).length ≤ 1 :=
    fun r hr => mapRegion_length_le_one hval himp_uniq (hall_sc r hr)
  have hks := buildCallAbsList_keepIds_spec hreg_disj absIds pipeIds mainImpIds paramTys retTy
    A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe hnodupAbs
  have hni_eq : nestedInner_c = nestedRegs.flatMap (mapRegion tps θ) := by
    dsimp only [nestedInner_c, LLBCSharp.nestedInnerRegionsOf, regions_c, nestedRegs]
    have hff : ∀ {α β : Type _} (p : α → Bool) (f : α → List β) (xs : List α),
        (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
      intro α β p f xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.flatMap_cons]
        cases hpx : p x <;> simp [ih]
    rw [List.filter_flatMap, hff]
    apply flatMap_congr_mem
    intro r hr
    rcases mapRegion_eq_nil_or_singleton hval himp_uniq (hall_sc r hr) with hnil | ⟨c, hc⟩
    · rw [hnil]; simp
    · rw [hc]
      have ho_eq := houter_eq r hr c (hc ▸ List.mem_cons_self)
      have his_n : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c =
          !(outerOf r).isEmpty := by
        dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, paramTys_c, retTy_c, outerOf]
        rw [List.flatMap_map]; dsimp only
        rw [ho_eq]
      simp only [List.filter_cons, List.filter_nil, his_n]
  have hlen_a : absIds_c.length = regions_c.length :=
    filterMap_len_eq_flatMap_len (mapRegion tps θ) mainIdOf hlen_mr
  have hlen_p : pipeIds_c.length = nestedInner_c.length := by
    rw [hni_eq]
    exact filterMap_len_eq_flatMap_len (mapRegion tps θ) pipeIdOf (fun r hr => hlen_mr r (List.mem_filter.mp hr).1)
  have hnd_a : absIds_c.Nodup :=
    filterMap_if_nodup (fun r => (mapRegion tps θ r).isEmpty) mainIdOf hnd_all hks.2.2.1
  have hnd_p : pipeIds_c.Nodup :=
    filterMap_if_nodup (fun r => (mapRegion tps θ r).isEmpty) pipeIdOf (hnd_all.filter _) hks.2.2.2.1
  have hnd_ap : (absIds_c ++ pipeIds_c).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_a, hnd_p, fun a ha b hb => ?_⟩
    rw [List.mem_filterMap] at ha hb
    rcases ha with ⟨r₁, hr₁, hres₁⟩; split at hres₁; cases hres₁; injection hres₁ with h₁; subst h₁
    rcases hb with ⟨r₂, hr₂, hres₂⟩; split at hres₂; cases hres₂; injection hres₂ with h₂; subst h₂
    exact hks.2.2.2.2 r₁ hr₁ r₂ hr₂
  have hmem_ap : ∀ id ∈ absIds_c ++ pipeIds_c, id ∈ absIds ++ pipeIds ++ mainImpIds := by
    intro id hid
    rcases List.mem_append.mp hid with h | h
    · rw [List.mem_filterMap] at h
      rcases h with ⟨r, hr, hres⟩; split at hres; cases hres; injection hres with h'; subst h'
      have hf := (find?_zip_main_some hlenAbs hlenImp hnd_all hr).2
      rcases List.mem_append.mp hf with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    · rw [List.mem_filterMap] at h
      rcases h with ⟨r, hr, hres⟩
      cases he : (mapRegion tps θ r).isEmpty
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        obtain ⟨idp, hfp, hp⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr
        have hid_eq : pipeIdOf r = idp := by dsimp only [pipeIdOf, pipePairs]; rw [hfp]; rfl
        rw [hid_eq]
        exact List.mem_append_left _ (List.mem_append_right _ hp)
      · simp [he] at hres
  have hinj_mr : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs, ∀ c, c ∈ mapRegion tps θ r₁ → c ∈ mapRegion tps θ r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ _ hc₁ hc₂ => mapRegion_inj_of_scoped hval himp_uniq htp_uniq (hall_sc r₁ hr₁) (hall_sc r₂ hr₂) hc₁ hc₂
  have hlook_main : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
      LLBCSharp.lookupRegionAbsId? (absIds_c.zip regions_c) c = some (mainIdOf r) :=
    fun r hr c hc => lookupRegionAbsId?_filterMap_zip mainIdOf hlen_mr hinj_mr hr hc
  have hlook_pipe : ∀ r ∈ nestedRegs, ∀ c ∈ mapRegion tps θ r,
      LLBCSharp.lookupRegionAbsId? (pipeIds_c.zip nestedInner_c) c = some (pipeIdOf r) := by
    intro r hr c hc
    rw [hni_eq]
    exact lookupRegionAbsId?_filterMap_zip pipeIdOf
      (fun x hx => hlen_mr x (List.mem_filter.mp hx).1)
      (fun r₁ hr₁ r₂ hr₂ => hinj_mr r₁ (List.mem_filter.mp hr₁).1 r₂ (List.mem_filter.mp hr₂).1) hr hc
  refine ⟨hni_eq, hlen_a, hlen_p, hnd_ap, hmem_ap, ?_⟩
  dsimp only [newAbs, buildCallAbsList, LLBCSharp.buildNestedAbsList]
  rw [filterMap_flatMap_eq, flatMap_flatMap_eq]
  apply flatMap_congr_mem
  intro r hr
  rcases mapRegion_eq_nil_or_singleton hval himp_uniq (hall_sc r hr) with hnil | ⟨c, hc⟩
  · have his : !(regions.contains r) = true := by
      cases hrc : regions.contains r
      · rfl
      · have hmr := (hreg_disj r (List.contains_iff_mem.mp hrc)).mapRegion_eq
        rw [hmr] at hnil; cases hnil
    rw [hnil]
    split
    · simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_nil]
      rw [substGRegionAbs?_eq_none_of_isImplicit his rfl hnil]
    · simp only [List.filterMap_cons, List.filterMap_nil, List.flatMap_nil]
      rw [substGRegionAbs?_eq_none_of_isImplicit his rfl hnil, substGRegionAbs?_eq_none_of_isImplicit his rfl hnil]
  · have hc_in : c ∈ mapRegion tps θ r := hc ▸ List.mem_cons_self
    have ho_eq := houter_eq r hr c hc_in
    have hlook_m := hlook_main r hr c hc_in
    have hni_mem : nestedInner_c.contains c = !(outerOf r).isEmpty := by
      have hc_reg : c ∈ regions_c := List.mem_flatMap.mpr ⟨r, hr, hc_in⟩
      have his_n : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c =
          !(outerOf r).isEmpty := by
        dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, paramTys_c, retTy_c, outerOf]
        rw [List.flatMap_map]; dsimp only
        rw [ho_eq]
      cases he : !(outerOf r).isEmpty
      · cases hcn : nestedInner_c.contains c
        · rfl
        · have hm := List.contains_iff_mem.mp hcn
          dsimp only [nestedInner_c, LLBCSharp.nestedInnerRegionsOf] at hm
          rw [List.mem_filter, his_n, he] at hm
          cases hm.2
      · rw [List.contains_iff_mem]
        dsimp only [nestedInner_c, LLBCSharp.nestedInnerRegionsOf]
        exact List.mem_filter.mpr ⟨hc_reg, by rw [his_n, he]⟩
    have hain := hA_in r hr c hc_in
    have haout := hA_out r hr c hc_in
    have hpin := hP_in r hr c hc_in
    have hpout := hP_out r hr c hc_in
    have hm_keep : keepIds.contains (mainIdOf r) = true := by
      rw [List.contains_iff_mem, hks.1 r hr, hc]; rfl
    rw [hc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases ho : (outerOf r).isEmpty = true
    · have hni_false : nestedInner_c.contains c = false := by rw [hni_mem, ho]; rfl
      simp only [↓reduceIte, hni_false, Bool.false_eq_true]
      rw [ite_eq_left_iff.mpr (fun h => absurd ho h)]
      dsimp only [List.filterMap_cons, List.filterMap_nil]
      have hedge_eq :
          (((nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
              (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst)).filter
              (fun x => keepIds.contains x)).map (fun x => (x, ([] : List LLBC.DataTy))) =
          (nestedInner_c.filter (fun c_in =>
              (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c_in).contains c)).filterMap
              (fun c_in => (LLBCSharp.lookupRegionAbsId? (pipeIds_c.zip nestedInner_c) c_in).map
                (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy)))) := by
        have hstep : ∀ {xs : List LLBC.RegionVar}, (∀ x ∈ xs, x ∈ nestedRegs) →
            (((xs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
                (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst)).filter
                (fun x => keepIds.contains x)).map (fun x => (x, ([] : List LLBC.DataTy))) =
            ((xs.flatMap (mapRegion tps θ)).filter (fun c_in =>
                (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c_in).contains c)).filterMap
                (fun c_in => (LLBCSharp.lookupRegionAbsId? (pipeIds_c.zip nestedInner_c) c_in).map
                  (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy)))) := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons r_in rs ih =>
            have ih' := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
            have hr_in_n := hxs r_in List.mem_cons_self
            have hr_in_all := (List.mem_filter.mp hr_in_n).1
            have ho_ne_in : !(outerOf r_in).isEmpty = true := (List.mem_filter.mp hr_in_n).2
            obtain ⟨idp, hfp, _⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr_in_n
            have hfind_p : (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst = some (pipeIdOf r_in) := by
              dsimp only [pipeIdOf, pipePairs]; rw [hfp]; rfl
            rcases mapRegion_eq_nil_or_singleton hval himp_uniq (hall_sc r_in hr_in_all) with hnil_in | ⟨c_in, hc_in'⟩
            · have hnot_in : keepIds.contains (pipeIdOf r_in) = false := by
                cases hkp' : keepIds.contains (pipeIdOf r_in)
                · rfl
                · have hm := List.contains_iff_mem.mp hkp'
                  rw [hks.2.1 r_in hr_in_n, hnil_in] at hm; cases hm
              simp only [List.filter_cons, List.flatMap_cons, hnil_in, List.nil_append]
              cases (outerOf r_in).contains r
              · exact ih'
              · simp only [List.filterMap_cons, hfind_p, List.filter_cons, hnot_in, Bool.false_eq_true, ↓reduceIte]
                exact ih'
            · have hc_in_mem : c_in ∈ mapRegion tps θ r_in := hc_in' ▸ List.mem_cons_self
              have hin_keep : keepIds.contains (pipeIdOf r_in) = true := by
                rw [List.contains_iff_mem, hks.2.1 r_in hr_in_n, hc_in']; rfl
              have ho_eq_in := houter_eq r_in hr_in_all c_in hc_in_mem
              have ho_out_eq : (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c_in).contains c =
                  (outerOf r_in).contains r := by
                have ho_c_eq : LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c_in = outerOf r_in := by
                  dsimp only [LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner, paramTys_c, retTy_c, outerOf]
                  rw [List.flatMap_map]; dsimp only
                  exact ho_eq_in
                rw [ho_c_eq]
                apply Bool.eq_iff_iff.mpr
                rw [List.contains_iff_mem, List.contains_iff_mem]
                constructor
                · intro hcm
                  have hc_exp := (houter_regs r_in hr_in_all ho_ne_in c hcm).2
                  have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
                    (Or.inl hc_exp) (hall_sc r hr)
                    (by rw [hc_exp.mapRegion_eq]; exact List.mem_singleton.mpr rfl) hc_in
                  subst hreq; exact hcm
                · intro hrm
                  have hr_exp' := (houter_regs r_in hr_in_all ho_ne_in r hrm).2
                  rw [hr_exp'.mapRegion_eq, List.mem_singleton] at hc_in
                  subst hc_in; exact hrm
              have hlook_p := hlook_pipe r_in hr_in_n c_in hc_in_mem
              simp only [List.filter_cons, List.flatMap_cons, hc_in', List.singleton_append, ho_out_eq]
              cases (outerOf r_in).contains r
              · exact ih'
              · simp only [List.filterMap_cons, hfind_p, List.filter_cons, hin_keep,
                  List.map_cons, hlook_p, Option.map_some, ↓reduceIte]
                exact congrArg ((pipeIdOf r_in, []) :: ·) ih'
        exact (hstep (fun x hx => hx)).trans (congrArg (fun ys =>
          (ys.filter (fun c_in => (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c_in).contains c)).filterMap
            (fun c_in => (LLBCSharp.lookupRegionAbsId? (pipeIds_c.zip nestedInner_c) c_in).map
              (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy))))) hni_eq.symm)
      have hm_eq : mainIdOf r = (LLBCSharp.lookupRegionAbsId? (absIds_c.zip regions_c) c).getD 0 := by
        rw [hlook_m]; rfl
      have hstep_m := substGRegionAbs?_step (keptIds := keepIds) (id := mainIdOf r)
        (A_in_vals r ++ (A_out r).1) (A_in_projs r ++ (A_out r).2 ++ M_out r) []
        ((nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
          (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst))
        (isImp := !(regions.contains r)) (isPipe := false) (noPureShr := noPureShr) hc
        ((A_in_c c).1 ++ (A_out_c c).1) ((A_in_c c).2 ++ (A_out_c c).2) []
        ((nestedInner_c.filter (fun c_in =>
            (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c_in).contains c)).filterMap
            (fun c_in => (LLBCSharp.lookupRegionAbsId? (pipeIds_c.zip nestedInner_c) c_in).map
              (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy)))))
        (by rw [List.map_append, hain.1, haout.1])
        (by simp only [List.filterMap_append, hain.2, haout.2, List.append_assoc])
        rfl hedge_eq
      dsimp only at hstep_m
      rw [hstep_m, ← hm_eq]
    · have hr_nest : r ∈ nestedRegs :=
        List.mem_filter.mpr ⟨hr, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb ho⟩
      have hni_true : nestedInner_c.contains c = true := by
        rw [hni_mem]; cases hb : (outerOf r).isEmpty; rfl; exact absurd hb ho
      have hlook_p := hlook_pipe r hr_nest c hc_in
      have hp_keep : keepIds.contains (pipeIdOf r) = true := by
        rw [List.contains_iff_mem, hks.2.1 r hr_nest, hc]; rfl
      rw [ite_eq_right_iff.mpr (fun h => absurd h ho), ite_eq_left_iff.mpr (fun h => absurd hni_true h)]
      dsimp only [List.filterMap_cons, List.filterMap_nil]
      have hwaits_pipe :
          ((outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)).filter
            (fun x => keepIds.contains x) =
          (LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c).filterMap
            (LLBCSharp.lookupRegionAbsId? (absIds_c.zip regions_c)) := by
        have ho_c_eq : LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c = outerOf r := by
          dsimp only [LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner, paramTys_c, retTy_c, outerOf]
          rw [List.flatMap_map]; dsimp only
          exact ho_eq
        rw [ho_c_eq]
        have hstep : ∀ {xs : List LLBC.RegionVar},
            (∀ ρ ∈ xs, ρ ∈ allRegs ∧ ExplicitRegScoped tps θ ρ) →
            (xs.filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)).filter
              (fun x => keepIds.contains x) =
            xs.filterMap (LLBCSharp.lookupRegionAbsId? (absIds_c.zip regions_c)) := by
          intro xs hxs
          induction xs with
          | nil => rfl
          | cons ρ xs ih =>
            have ih' := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
            obtain ⟨hρ_all, hρ_exp⟩ := hxs ρ List.mem_cons_self
            have hmf := (find?_zip_main_some hlenAbs hlenImp hnd_all hρ_all).1
            have hρ_mr : mapRegion tps θ ρ = [ρ] := hρ_exp.mapRegion_eq
            have hρ_keep : keepIds.contains (mainIdOf ρ) = true := by
              rw [List.contains_iff_mem, hks.1 ρ hρ_all, hρ_mr]; rfl
            have hlook_ρ := hlook_main ρ hρ_all ρ (hρ_mr ▸ List.mem_cons_self)
            rw [List.filterMap_cons, hmf]
            have hget : ((absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)).find? (fun p => p.snd == ρ)
                |>.map Prod.fst).getD 0 = mainIdOf ρ := rfl
            dsimp only
            rw [hget]
            simp only [List.filter_cons, hρ_keep, ↓reduceIte, List.filterMap_cons, hlook_ρ]
            exact congrArg (mainIdOf ρ :: ·) ih'
        exact hstep (houter_regs r hr (by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb ho))
      have hm_eq : mainIdOf r = (LLBCSharp.lookupRegionAbsId? (absIds_c.zip regions_c) c).getD 0 := by
        rw [hlook_m]; rfl
      have hp_eq : pipeIdOf r = (LLBCSharp.lookupRegionAbsId? (pipeIds_c.zip nestedInner_c) c).getD 0 := by
        rw [hlook_p]; rfl
      have hstep_p := substGRegionAbs?_step (keptIds := keepIds) (id := pipeIdOf r)
        [] (P_in r ++ P_out r)
        ((outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst))
        [mainIdOf r]
        (isImp := !(regions.contains r)) (isPipe := true) (noPureShr := noPureShr) hc
        [] (P_in_c c ++ P_out_c c)
        ((LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c c).filterMap
          (LLBCSharp.lookupRegionAbsId? (absIds_c.zip regions_c)))
        [(mainIdOf r, [])]
        rfl
        (by simp only [List.filterMap_append, hpin, hpout])
        hwaits_pipe
        (by simp only [List.filter_cons, hm_keep, ↓reduceIte, List.filter_nil]; rfl)
      have hstep_m := substGRegionAbs?_step (keptIds := keepIds) (id := mainIdOf r)
        (A_in_vals r ++ (A_out r).1) (A_in_projs r ++ (A_out r).2 ++ M_out r) [pipeIdOf r] []
        (isImp := !(regions.contains r)) (isPipe := false) (noPureShr := noPureShr) hc
        ((A_in_c c).1 ++ (A_out_c c).1) ((A_in_c c).2 ++ (A_out_c c).2) [pipeIdOf r] []
        (by rw [List.map_append, hain.1, haout.1])
        (by simp only [List.filterMap_append, hain.2, haout.2, List.append_assoc])
        (by simp only [List.filter_cons, hp_keep, ↓reduceIte, List.filter_nil])
        rfl
      dsimp only at hstep_p hstep_m
      rw [hstep_p, hstep_m, ← hm_eq, ← hp_eq]

/-! ### Section 3: Final `gInstSig_subst` Lowering -/

private theorem collectNestedOuterRegions_nil_imp_noNestedAt_noNestBeforeDir (c : LLBC.RegionVar) :
    ∀ τ₀ : LLBCSharp.Ty,
      τ₀.collectNestedOuterRegions c = [] →
      τ₀.nestedMutShapeOk = true →
      SubstInstSig.noNestedAt c τ₀ = true ∧ SubstInstSig.noNestBeforeDir c τ₀ = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .ref _ _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ => ⟨rfl, rfl⟩
  | .pair τ₀ τ₁, hc, hsh => by
    simp only [LLBCSharp.Ty.nestedMutShapeOk, Bool.and_eq_true] at hsh
    have hc' := SubstInstSig.collectNestedOuterRegions_nil_pair_left hc
    have r₀ := collectNestedOuterRegions_nil_imp_noNestedAt_noNestBeforeDir c τ₀ hc'.1 hsh.1
    have r₁ := collectNestedOuterRegions_nil_imp_noNestedAt_noNestBeforeDir c τ₁ hc'.2 hsh.2
    exact ⟨by simp [SubstInstSig.noNestedAt, r₀.1, r₁.1],
      by simp [SubstInstSig.noNestBeforeDir, r₀.2, r₁.2, r₀.1]⟩
  | .sum τ₀ τ₁, hc, hsh => by
    simp only [LLBCSharp.Ty.nestedMutShapeOk, Bool.and_eq_true] at hsh
    have hc' := SubstInstSig.collectNestedOuterRegions_nil_sum_left hc
    have r₀ := collectNestedOuterRegions_nil_imp_noNestedAt_noNestBeforeDir c τ₀ hc'.1 hsh.1
    have r₁ := collectNestedOuterRegions_nil_imp_noNestedAt_noNestBeforeDir c τ₁ hc'.2 hsh.2
    exact ⟨by simp [SubstInstSig.noNestedAt, r₀.1, r₁.1],
      by simp [SubstInstSig.noNestBeforeDir, r₀.2, r₁.2]⟩
  | .refMut ρ' τ_in, hc, hsh => by
    simp only [LLBCSharp.Ty.nestedMutShapeOk] at hsh
    have hc' := SubstInstSig.collectNestedOuterRegions_nil_refMut hc
    have r_in := collectNestedOuterRegions_nil_imp_noNestedAt_noNestBeforeDir c τ_in hc'.2 hsh
    have hcond : (ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = false := by
      by_cases hne : ρ' = c
      · subst hne; simp
      · cases hb : τ_in.hasBorrows
        · simp
        · cases hf : τ_in.flatMut
          · simp
          · simp [hc'.1 hne hb hf]
    exact ⟨by simp [SubstInstSig.noNestedAt, hcond, r_in.1],
      by simp [SubstInstSig.noNestBeforeDir, r_in.2]⟩

private theorem collectNestedOuterRegions_nil_imp_noNestBeforeDirList (c : LLBC.RegionVar) :
    ∀ {τs : List LLBCSharp.Ty},
      (∀ τ ∈ τs, τ.collectNestedOuterRegions c = []) →
      (∀ τ ∈ τs, τ.nestedMutShapeOk = true) →
      SubstInstSig.noNestBeforeDirList c τs = true
  | [], _, _ => rfl
  | τ :: τs, hc, hsh => by
    have r₀ := collectNestedOuterRegions_nil_imp_noNestedAt_noNestBeforeDir c τ
      (hc τ List.mem_cons_self) (hsh τ List.mem_cons_self)
    have ih := collectNestedOuterRegions_nil_imp_noNestBeforeDirList c
      (fun τ' hτ' => hc τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hsh τ' (List.mem_cons_of_mem _ hτ'))
    simp [SubstInstSig.noNestBeforeDirList, r₀.1, r₀.2, ih]

private theorem list_eraseDups_eq_nil_iff {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.eraseDups = [] → xs = []
  | [], _ => rfl
  | x :: xs, h => by
    exfalso
    have hm : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hm; cases hm

private theorem nestedInnerRegionsOf_nil_imp_collectOuter_nil
    {regions_c : List LLBC.RegionVar} {paramTys_c : List LLBCSharp.Ty} {retTy_c : LLBCSharp.Ty}
    (hni : LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c = []) :
    ∀ c ∈ regions_c,
      (∀ τ_c ∈ paramTys_c, τ_c.collectNestedOuterRegions c = []) ∧
      retTy_c.collectNestedOuterRegions c = [] := by
  intro c hc
  have hnot_mem : c ∉ LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c := by
    rw [hni]; exact List.not_mem_nil
  have his_false : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c = false := by
    cases hb : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c
    · rfl
    · exact absurd (List.mem_filter.mpr ⟨hc, hb⟩) hnot_mem
  dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner] at his_false
  rw [List.flatMap_map] at his_false
  dsimp only at his_false
  have he_nil : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
      retTy_c.collectNestedOuterRegions c).eraseDups = [] := by
    cases he : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
        retTy_c.collectNestedOuterRegions c).eraseDups
    · rfl
    · rw [he] at his_false; cases his_false
  have happ_nil := list_eraseDups_eq_nil_iff he_nil
  rw [List.append_eq_nil_iff] at happ_nil
  refine ⟨fun τ_c hτ_c => ?_, happ_nil.2⟩
  rw [List.flatMap_eq_nil_iff] at happ_nil
  exact happ_nil.1 τ_c hτ_c

private theorem preimage_some_of_mem {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) :
    ∀ {xs : List LLBC.RegionVar},
      (∀ r ∈ xs, ScopedReg tps θ r) →
      ∀ {r c : LLBC.RegionVar}, r ∈ xs → c ∈ mapRegion tps θ r →
        xs.find? (fun r' => (mapRegion tps θ r').contains c) = some r
  | [], _, _, _, hr, _ => by cases hr
  | r₀ :: xs, hsc, r, c, hr, hc => by
    dsimp only [List.find?]
    cases hcont : (mapRegion tps θ r₀).contains c
    · have hne : r₀ ≠ r := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hc] at hcont; cases hcont
      have hr' : r ∈ xs := (List.mem_cons.mp hr).resolve_left hne.symm
      exact preimage_some_of_mem hval himp_uniq htp_uniq
        (fun x hx => hsc x (List.mem_cons_of_mem _ hx)) hr' hc
    · have hc₀ : c ∈ mapRegion tps θ r₀ := List.contains_iff_mem.mp hcont
      have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
        (hsc r₀ List.mem_cons_self) (hsc r hr) hc₀ hc
      rw [hreq]

private theorem flatMap_A_in_projs_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {regions : List LLBC.RegionVar} {argVals : List GVal} {paramTys : List GTy}
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hin : ∀ r ∈ regions ++ implicitRegsGen tps,
      Nonempty (ProjInputsGen tps r argVals paramTys (A_in_vals r) (A_in_projs r) (P_in r)))
    (hA_in_projs : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ)) :
    ∀ {xs : List LLBC.RegionVar},
      (∀ r ∈ xs, r ∈ regions ++ implicitRegsGen tps) →
      (∀ r ∈ xs, ScopedReg tps θ r) →
      (xs.flatMap (mapRegion tps θ)).flatMap (fun c => (A_in_c c).2) =
        (xs.flatMap A_in_projs).filterMap (substGAbsProj? tps θ)
  | [], _, _ => rfl
  | r :: xs, hmem, hsc => by
    have ih := flatMap_A_in_projs_eq hval himp_uniq hp_exp hin hA_in_projs
      (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsc x (List.mem_cons_of_mem _ hx))
    have hr := hmem r List.mem_cons_self
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
      SubstInstSig.list_filterMap_append, ih]
    rcases mapRegion_eq_nil_or_singleton hval himp_uniq (hsc r List.mem_cons_self) with hnil | ⟨c, hc⟩
    · rw [hnil, List.flatMap_nil, List.nil_append]
      obtain ⟨hpi⟩ := hin r hr
      have hinm := (projInputs_mapRegion_nil_empty hnil hpi hp_exp).2.1
      rw [List.filterMap_eq_nil_iff.mpr hinm, List.nil_append]
    · rw [hc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hA_in_projs r hr c (hc ▸ List.mem_cons_self)]

private theorem buildCallAbsList_absIds_mem (tps : List TyParamDecl)
    (regions : List LLBC.RegionVar) (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length) :
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    ∀ B ∈ newAbs, B.absId ∈ absIds ++ pipeIds ++ mainImpIds ∧ B.noPureShr = noPureShr := by
  intro newAbs B hB
  dsimp only [newAbs, buildCallAbsList] at hB
  rw [List.mem_flatMap] at hB
  rcases hB with ⟨r, hr, hmem⟩
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedRegs := (regions ++ implicitRegsGen tps).filter (fun r => !(outerOf r).isEmpty)
  let mainPairs := absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)
  let pipePairs := pipeIds.zip nestedRegs
  have hid_main : ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ pipeIds ++ mainImpIds := by
    have hm := (find?_zip_main_some hlenAbs hlenImp hnd_all hr).2
    rw [List.mem_append, List.mem_append]
    rcases List.mem_append.mp hm with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  split at hmem
  · rw [List.mem_singleton] at hmem; subst hmem
    exact ⟨hid_main, rfl⟩
  · next hne =>
    have hr_nest : r ∈ nestedRegs :=
      List.mem_filter.mpr ⟨hr, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hne⟩
    obtain ⟨idp, hfp, hidp⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr_nest
    have hid_pipe : ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ pipeIds ++ mainImpIds := by
      have hmap : (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some idp := by rw [hfp]; rfl
      rw [hmap]
      exact List.mem_append_left _ (List.mem_append_right _ hidp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨hid_pipe, rfl⟩
    · exact ⟨hid_main, rfl⟩

private theorem substGRegionAbs?_fields {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {B : GRegionAbs} {A : LLBCSharp.RegionAbs}
    (h : substGRegionAbs? tps θ keptIds B = some A) :
    A.noPureShr = B.noPureShr ∧ A.childOutTys = [] := by
  dsimp only [substGRegionAbs?, substGRegionAbsWith?] at h
  split at h
  · cases h
  · injection h with heq; subst heq
    refine ⟨rfl, ?_⟩
    dsimp only [LLBCSharp.RegionAbs.childOutTys]
    rw [List.flatMap_map]
    exact List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

private theorem map_childOutTys_zip_eq_replicate (vals : LLBC.RegionVar → List LLBCSharp.Val)
    (projs : LLBC.RegionVar → List LLBCSharp.AbsProj) (noPureShr : Bool) :
    ∀ {ids : List LLBCSharp.AbsId} {rs : List LLBC.RegionVar},
      ids.length = rs.length →
      ((ids.zip rs).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ], vals := vals ρ, projs := projs ρ,
           noPureShr := noPureShr } : LLBCSharp.RegionAbs))).map LLBCSharp.RegionAbs.childOutTys =
        List.replicate rs.length []
  | [], [], _ => rfl
  | _ :: _, _ :: _, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.map_cons]
    exact congrArg ([] :: ·) (map_childOutTys_zip_eq_replicate vals projs noPureShr hlen)

private theorem hasSelfNestedMutTys_of_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {paramTys : List GTy} {retTy : GTy}
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hself : (paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps) = true) :
    LLBCSharp.hasSelfNestedMutTys (paramTys.map (substGTySym θ)) (substGTySym θ retTy) = false := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hself
  dsimp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut]
  rw [Bool.or_eq_false_iff, List.map_map]
  refine ⟨?_, hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hself.2 hr_sh hr_exp⟩
  cases h : (paramTys.map ((fun τ => ("", τ)) ∘ substGTySym θ)).any (fun (_, τ) => τ.hasSelfNestedMut)
  · rfl
  · rw [List.any_eq_true] at h
    rcases h with ⟨⟨_, τ_c⟩, hm, hτ_c⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨τ, hτ, heq⟩
    injection heq with _ hτ_eq
    subst hτ_eq
    have hff := hasSelfNestedMutGen_subst hval himp himp_none himp_uniq
      (hself.1 τ hτ) (hp_sh τ hτ) (hp_exp τ hτ)
    dsimp only at hτ_c
    rw [hff] at hτ_c; cases hτ_c

private theorem gInstSig_shrValid_subst {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {argVals : List GVal}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = true →
      ∃ h v_shr, Ω.lookupHole? h = some (.loanShr ℓ v_shr)) :
    ∀ v ∈ argVals.map (substGVal θ), ∀ ℓ, v.containsBorrowShrRes ℓ = true →
      ∃ h v_shr, (substGState tps θ Ω).lookup h = some (.loanShr ℓ v_shr) := by
  intro v hv ℓ hℓ
  rw [List.mem_map] at hv
  rcases hv with ⟨v₀, hv₀, rfl⟩
  have hℓ₀ : v₀.containsBorrowShrRes ℓ = true := by
    rwa [← substGValWith_containsBorrowShrRes false (fun _ => 0) θ ℓ v₀]
  obtain ⟨h, v_shr, hlook⟩ := hshrValid v₀ hv₀ ℓ hℓ₀
  have hlook' := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hlook
  rw [substGStateWith_false_eq (fun _ => 0) tps θ Ω] at hlook'
  exact ⟨substGHole h, substGVal θ v_shr, by simpa [substGVal, substGValWith] using hlook'⟩

private theorem gInstSig_disjOut_subst {θ : TySubst}
    {argVals : List GVal} {retVal : GVal}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_out M_out : LLBC.RegionVar → List GAbsProj}
    {Ac : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    (h1 : ∀ c ℓ, (Ac c).1.any (LLBCSharp.Val.containsLoan ℓ) = true →
      ∃ r, (A_out r).1.any (GVal.containsLoan ℓ) = true)
    (h2 : ∀ c ℓ, (Ac c).2.any (LLBCSharp.AbsProj.containsLoan ℓ) = true →
      ∃ r, (A_out r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M_out r).any (GAbsProj.containsLoan ℓ) = true)
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
      (retVal.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) →
      v.containsLoan ℓ = false) :
    ∀ v ∈ argVals.map (substGVal θ), ∀ ℓ,
      ((substGVal θ retVal).containsLoan ℓ = true ∨ LLBCSharp.AbsMap.containsLoan Ac ℓ) →
      v.containsLoan ℓ = false := by
  intro v hv ℓ hdisj
  rw [List.mem_map] at hv
  rcases hv with ⟨v₀, hv₀, rfl⟩
  rw [substGVal_containsLoan]
  apply hdisjOut v₀ hv₀ ℓ
  rcases hdisj with hret | ⟨c, ⟨w, hw, hwl⟩ | ⟨p, hp, hpl⟩⟩
  · exact Or.inl (by simpa [substGVal_containsLoan] using hret)
  · obtain ⟨r, hr⟩ := h1 c ℓ (List.any_eq_true.mpr ⟨w, hw, hwl⟩)
    exact Or.inr ⟨r, Or.inl hr⟩
  · obtain ⟨r, hr⟩ := h2 c ℓ (List.any_eq_true.mpr ⟨p, hp, hpl⟩)
    rcases hr with hr | hr
    · exact Or.inr ⟨r, Or.inr (Or.inl hr)⟩
    · exact Or.inr ⟨r, Or.inr (Or.inr (Or.inr hr))⟩

private theorem gInstSig_substGState_pushAbsList {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState}
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
    {regions : List LLBC.RegionVar} {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {staticId : LLBCSharp.AbsId}
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hfreshAbs : ∀ id ∈ absIds ++ pipeIds ++ mainImpIds, Ω.FreshAbsId id)
    (hstaticFresh : Ω.FreshAbsId staticId) :
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr ++
      mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    substGState tps θ (Ω.pushAbsList newAbs) =
      (substGState tps θ Ω).pushAbsList (newAbs.filterMap (substGRegionAbs? tps θ keepIds)) := by
  intro newAbs keepIds
  apply substGState_pushAbsList Ω newAbs
  · intro A hA B hB
    rcases List.mem_append.mp hB with hB | hB
    · have hid := (buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe B hB).1
      have hfr := hfreshAbs B.absId hid
      exact ⟨fun hm => hfreshEdges A hA B.absId (List.mem_append_left _ hm) hfr,
        fun hm => hfreshEdges A hA B.absId (List.mem_append_right _ hm) hfr⟩
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
      exact ⟨fun hm => hfreshEdges A hA staticId (List.mem_append_left _ hm) hstaticFresh,
        fun hm => hfreshEdges A hA staticId (List.mem_append_right _ hm) hstaticFresh⟩
  · intro B hB A hA
    rcases List.mem_append.mp hB with hB | hB
    · have hmem := buildCallAbsList_waits_edges_mem tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe B hB
      have hne : ∀ id, (id ∈ B.waitsOn ∨ id ∈ B.edgeOutIds) → A.absId ≠ id := by
        intro id hid heq
        have hfr := hfreshAbs id (hmem id hid)
        dsimp only [GState.FreshAbsId, GState.hasAbsId] at hfr
        have htrue : Ω.abs.any (fun C => C.absId == id) = true :=
          List.any_eq_true.mpr ⟨A, hA, by simp [heq]⟩
        rw [htrue] at hfr; cases hfr
      exact ⟨fun hm => hne A.absId (Or.inl hm) rfl, fun hm => hne A.absId (Or.inr hm) rfl⟩
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
      exact ⟨fun hm => (by cases hm), fun hm => (by cases hm)⟩

private theorem list_filter_congr_mem {α : Type _} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.filter p = xs.filter q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x List.mem_cons_self,
      list_filter_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem mkStaticOutGAbs_filterMap_substGRegionAbs? {tps : List TyParamDecl} {θ : TySubst}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (keptIds : List LLBCSharp.AbsId) (staticId : LLBCSharp.AbsId) (vals : List GVal) :
    (mkStaticOutGAbs staticId vals).filterMap (substGRegionAbs? tps θ keptIds) =
      LLBCSharp.mkStaticOutAbs staticId (vals.map (substGVal θ)) := by
  cases vals with
  | nil => rfl
  | cons v vs =>
    simp only [mkStaticOutGAbs_cons, List.map_cons, LLBCSharp.mkStaticOutAbs_cons,
      List.filterMap_cons, List.filterMap_nil]
    have hstep := substGRegionAbs?_step (keptIds := keptIds) (id := staticId)
      (v :: vs) [] [] [] (isImp := false) (isPipe := false) (noPureShr := false)
      (mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic)
      (substGVal θ v :: vs.map (substGVal θ)) [] [] []
      rfl rfl rfl rfl
    dsimp only at hstep
    rw [hstep]

private theorem buildCallAbsList_append_mkStaticOutGAbs_filterMap {tps : List TyParamDecl} {θ : TySubst}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (regions : List LLBC.RegionVar) (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool) (staticId : LLBCSharp.AbsId) (vals : List GVal)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hstaticDisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    let callAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    let newAbs := callAbs ++ mkStaticOutGAbs staticId vals
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let keepIds_call := (callAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    newAbs.filterMap (substGRegionAbs? tps θ keepIds) =
      callAbs.filterMap (substGRegionAbs? tps θ keepIds_call) ++
      LLBCSharp.mkStaticOutAbs staticId (vals.map (substGVal θ)) := by
  intro callAbs newAbs keepIds keepIds_call
  dsimp only [newAbs]
  rw [List.filterMap_append, mkStaticOutGAbs_filterMap_substGRegionAbs? hnoImpStatic keepIds staticId vals]
  congr 1
  refine filterMap_congr_mem fun B hB => ?_
  dsimp only [substGRegionAbs?, substGRegionAbsWith?]
  split
  · rfl
  · have hmem := buildCallAbsList_waits_edges_mem tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe B hB
    have hcont_eq : ∀ aid, (aid ∈ B.waitsOn ∨ aid ∈ B.edgeOutIds) →
        keepIds.contains aid = keepIds_call.contains aid := by
      intro aid hid
      have hne : aid ≠ staticId := fun heq => hstaticDisj (heq ▸ hmem aid hid)
      dsimp only [keepIds, keepIds_call, newAbs]
      rw [List.filter_append, List.map_append]
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_append]
      refine ⟨fun h => h.elim id fun hs => ?_, Or.inl⟩
      exfalso
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hs
      obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs (List.mem_filter.mp hC).1
      exact hne rfl
    have hwaits_eq : B.waitsOn.filter (keepIds.contains ·) = B.waitsOn.filter (keepIds_call.contains ·) :=
      list_filter_congr_mem fun aid hid => hcont_eq aid (Or.inl hid)
    have hedges_eq : B.edgeOutIds.filter (keepIds.contains ·) = B.edgeOutIds.filter (keepIds_call.contains ·) :=
      list_filter_congr_mem fun aid hid => hcont_eq aid (Or.inr hid)
    rw [hwaits_eq, hedges_eq]

private theorem flatMap_mapRegion_containsStatic_false_m {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {regions : List LLBC.RegionVar}
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ((regions ++ implicitRegsGen tps).flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion = false := by
  rw [Bool.eq_false_iff]
  intro hcont
  obtain ⟨r, hr, hmr⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hcont)
  dsimp only [mapRegion] at hmr
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | some tp =>
    rw [hfind] at hmr
    have htp : tp ∈ tps := List.mem_of_find?_eq_some hfind
    have hcs := (containsRegion_llbc_iff_mem_allRegions (LLBCSharp.toSymbolicTy (θ tp.id)) LLBCSharp.staticRegion).mpr hmr
    rw [hval.not_containsStatic htp] at hcs; cases hcs
  | none =>
    rw [hfind, List.mem_singleton] at hmr
    subst hmr
    rcases List.mem_append.mp hr with hr_reg | hr_imp
    · rw [List.contains_iff_mem.mpr hr_reg] at hnoStaticReg; cases hnoStaticReg
    · obtain ⟨tp, htp, _, himp_eq⟩ := mem_implicitRegsGen_iff.mp hr_imp
      have hne := List.all_eq_true.mp hnoImpStatic tp htp
      rw [bne_iff_ne] at hne
      exact hne himp_eq

private theorem not_isStatic_of_mem_callAbs_filterMap {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {regions : List LLBC.RegionVar}
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {paramTys : List GTy} {retTy : GTy}
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    {noPureShr : Bool} {keptIds : List LLBCSharp.AbsId} {A : LLBCSharp.RegionAbs}
    (hA : A ∈ (buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr).filterMap
      (substGRegionAbs? tps θ keptIds)) :
    A.isStatic = false := by
  have hno_c := flatMap_mapRegion_containsStatic_false_m hval hnoStaticReg hnoImpStatic
  obtain ⟨B, hB, hres⟩ := List.mem_filterMap.mp hA
  have hBr : ∃ r ∈ regions ++ implicitRegsGen tps, B.regions = [r] := by
    dsimp only [buildCallAbsList] at hB
    rw [List.mem_flatMap] at hB
    rcases hB with ⟨r, hr, hmem⟩
    split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    · subst hmem; exact ⟨r, hr, rfl⟩
    · rcases hmem with rfl | rfl <;> exact ⟨r, hr, rfl⟩
  obtain ⟨r, hr, hBr_eq⟩ := hBr
  dsimp only [substGRegionAbs?, substGRegionAbsWith?] at hres
  split at hres
  · cases hres
  · injection hres with heq; subst heq
    dsimp only [LLBCSharp.RegionAbs.isStatic]
    rw [beq_eq_false_iff_ne]
    intro heq_st
    have hmem_st : LLBCSharp.staticRegion ∈ B.regions.flatMap (mapRegion tps θ) := by
      rw [heq_st]; exact List.mem_cons_self
    rw [hBr_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem_st
    have hmem_c : LLBCSharp.staticRegion ∈ (regions ++ implicitRegsGen tps).flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨r, hr, hmem_st⟩
    rw [List.contains_iff_mem.mpr hmem_c] at hno_c
    cases hno_c

end SubstGInstSigMain

open SubstGInstSigMain in
theorem gInstSig_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nv : ∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
    (hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsOf
        ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
        (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      SubstInstSig.noNestBeforeDirList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true) :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    LLBCSharp.InstSig (substGState tps θ Ω) regions_c paramTys_c (argVals.map (substGVal θ)) retTy_c
      newAbs_c (substGVal θ retVal) ∧
    substGState tps θ Ω' = (substGState tps θ Ω).pushAbsList newAbs_c ∧
    (∀ A ∈ newAbs_c,
      A.noPureShr = (if A.isStatic then false else !(sig.pureShrOk && !sig.emitBack)) ∧
      A.childOutTys = []) := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in A_out P_out M_out staticId
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs htyped
      hin hout hshrValid hdisjOut _ hprojPart hopaqueRet hself hws2 hord hnewAbs hΩ'
      hstaticId hnoStaticReg hnoImpStatic hparamShape hretShape =>
    let regions := sig.regions.map regMap
    let allRegs := regions ++ implicitRegsGen tps
    let regions_c := allRegs.flatMap (mapRegion tps θ)
    let paramTys_c := paramTys.map (substGTySym θ)
    let retTy_c := substGTySym θ retTy
    let callAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack))
    let keepIds_call := (callAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    rw [← hparamTys] at hp_nt hp_sh hp_exp hp_regs hnbd ⊢
    rw [← hretTy] at hr_sh hr_exp hr_regs htvar_er hnbd ⊢
    subst hΩ' hnewAbs
    have hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true := List.all_eq_true.mp hparamShape
    have hp_shape_c : paramTys_c.all LLBCSharp.Ty.staticShapeOk = true := by
      rw [List.all_eq_true]
      intro τ_c hτ_c; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
      exact substGTySym_staticShapeOk_of_validTySubst hval (hp_st τ hτ)
    have hr_shape_c : retTy_c.staticShapeOk = true :=
      substGTySym_staticShapeOk_of_validTySubst hval hretShape
    have hnoStaticReg_c : regions_c.contains LLBCSharp.staticRegion = false :=
      flatMap_mapRegion_containsStatic_false_m hval hnoStaticReg.2 hnoImpStatic
    have hstaticFresh_c : (substGState tps θ Ω).FreshAbsId staticId := by
      rw [← substGStateWith_false_eq (fun _ => 0) tps θ Ω]
      exact substGStateWith_freshAbsId false (fun _ => 0) tps θ hstaticId.2
    have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
    have hall_sc := allRegs_scoped hreg_disj
    have hnd_reg_c := regions_c_nodup hval himp_uniq htp_uniq hnd_all hall_sc
    have hpush := gInstSig_substGState_pushAbsList (θ := θ) (staticId := staticId)
      hfreshEdges paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out
      (!(sig.pureShrOk && !sig.emitBack)) hlenAbs hlenImp hnd_all hlenPipe hfreshAbs hstaticId.2
    have hsplit_abs := buildCallAbsList_append_mkStaticOutGAbs_filterMap (θ := θ) hnoImpStatic
      regions absIds pipeIds mainImpIds paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out
      (!(sig.pureShrOk && !sig.emitBack)) staticId (A_out LLBCSharp.staticRegion).1
      hlenAbs hlenImp hnd_all hlenPipe hstaticId.1
    dsimp only at hsplit_abs
    have hnoPure : ∀ A ∈ (callAbs ++ mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1).filterMap
        (substGRegionAbs? tps θ (((callAbs ++ mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1).filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
        A.noPureShr = (if A.isStatic then false else !(sig.pureShrOk && !sig.emitBack)) ∧
        A.childOutTys = [] := by
      intro A hA
      rw [hsplit_abs, List.mem_append] at hA
      rcases hA with hA | hA
      · have hnot_st : A.isStatic = false :=
          not_isStatic_of_mem_callAbs_filterMap hval hnoStaticReg.2 hnoImpStatic hA
        rw [List.mem_filterMap] at hA
        rcases hA with ⟨B, hB, hres⟩
        have hB_nps := (buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds paramTys retTy
          A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack))
          hlenAbs hlenImp hnd_all hlenPipe B hB).2
        have hA_f := substGRegionAbs?_fields hres
        simp only [hnot_st, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hA_f.1.trans hB_nps, hA_f.2⟩
      · have hst : A.isStatic = true := LLBCSharp.isStatic_of_mem_mkStaticOutAbs hA
        obtain ⟨_, rfl⟩ := LLBCSharp.mem_mkStaticOutAbs hA
        simp only [hst, ↓reduceIte]
        exact ⟨trivial, rfl⟩
    have hshr := gInstSig_shrValid_subst her hshrValid
    have hself_c := hasSelfNestedMutTys_of_gen hval himp himp_none himp_uniq hp_sh hr_sh hp_exp hr_exp hself
    have hopaque_c := opaqueSharedRetOkGen_subst hval himp himp_none himp_uniq htp_uniq htyped
      hp_sh hp_exp (fun τ hτ r hr => (hp_regs τ hτ r hr).elim
        (fun h => h ▸ scopedReg_staticRegion hval hnoImpStatic) (hall_sc r))
      hr_sh hr_exp (fun r hr => (hr_regs r hr).elim
        (fun h => h ▸ scopedReg_staticRegion hval hnoImpStatic) (hall_sc r)) hopaqueRet
    have hin_sc : ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ allRegs.flatMap A_in_projs →
        τ.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
        (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) := by
      intro σ τ R hm
      rw [List.mem_flatMap] at hm
      rcases hm with ⟨r, hr, hmr⟩
      obtain ⟨hpi⟩ := hin r hr
      exact projInputs_projBorrows_scoped (hall_sc r hr) hpi hp_exp
        (fun τ' hτ' r' hr' => (hp_regs τ' hτ' r' hr').elim
          (fun h => h ▸ scopedReg_staticRegion hval hnoImpStatic) (hall_sc r')) σ τ R hmr
    have hpart_c := projPartitionOkGen_subst hval himp himp_none himp_uniq htp_uniq her hin_sc habs_sc hprojPart
    have hws_outer := outerOf_eq_collectNestedOuterRegions_of_ws2 hval himp himp_none himp_uniq htp_uniq
      hnoImpStatic hreg_disj hp_sh hr_sh hp_st hretShape hp_exp hr_exp hp_regs hr_regs hself hws2
    let pre := fun c : LLBC.RegionVar => allRegs.find? (fun r => (mapRegion tps θ r).contains c)
    cases hni : LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c with
    | nil =>
      have hcol_nil := nestedInnerRegionsOf_nil_imp_collectOuter_nil hni
      have hp_cnil : ∀ τ ∈ paramTys, ∀ c ∈ regions_c, (substGTySym θ τ).collectNestedOuterRegions c = [] :=
        fun τ hτ c hc => (hcol_nil c hc).1 (substGTySym θ τ) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      have hr_cnil : ∀ c ∈ regions_c, retTy_c.collectNestedOuterRegions c = [] :=
        fun c hc => (hcol_nil c hc).2
      have hflat_o := hws_outer.2.1 hni
      let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun c =>
        match pre c with
        | some r => ((A_in_vals r).map (substGVal θ), (A_in_projs r).filterMap (substGAbsProj? tps θ))
        | none => ([], [])
      have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
          (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
          (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ) := by
        intro r hr c hc
        have hpre := preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc
        dsimp only [A_in_c, pre]
        rw [hpre]
        exact ⟨rfl, rfl⟩
      obtain ⟨A_out_c, hout_c, haout_c, _, h1, h2, _, _⟩ :=
        projOutputGen_subst hval himp himp_none himp_uniq htp_uniq hflat_tvar hnoImpStatic hreg_disj hout
          hr_sh hretShape hr_exp hr_regs hr_cnil
      have hA_out_static : (A_out_c LLBCSharp.staticRegion).1 =
          (A_out LLBCSharp.staticRegion).1.map (substGVal θ) :=
        (haout_c LLBCSharp.staticRegion LLBCSharp.staticRegion
          (List.mem_append_left _ List.mem_cons_self)
          (by rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]; exact List.mem_cons_self)).1
      have hflat_res := buildCallAbsList_filterMap_flat hval himp_uniq hreg_disj hnodupRegs htp_nodup
        hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs (P_in := P_in) (P_out := P_out)
        (!(sig.pureShrOk && !sig.emitBack)) hA_in
        (fun r hr c hc =>
          let hm := haout_c r c (by simpa [List.cons_append] using Or.inr hr) hc
          ⟨hm.1, hm.2.1⟩) hflat_o
      have hinst : LLBCSharp.InstSig (substGState tps θ Ω) regions_c paramTys_c
          (argVals.map (substGVal θ)) retTy_c
          ((callAbs ++ mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1).filterMap
            (substGRegionAbs? tps θ (((callAbs ++ mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1).filter
              (fun B => !B.isErased tps θ)).map GRegionAbs.absId)))
          (substGVal θ retVal) := by
        dsimp only at hflat_res
        rw [hsplit_abs, hflat_res.2.2.2, ← hA_out_static]
        exact LLBCSharp.InstSig.mk (A_in := A_in_c) (A_out := A_out_c) hflat_res.1 hflat_res.2.1
          (fun id hid => substGStateWith_freshAbsId false (fun _ => 0) tps θ
            (hfreshAbs id (hflat_res.2.2.1 id hid)))
          (wellTypedArgsGen_subst hval himp himp_none himp_uniq hflat_tvar hnoImpStatic her htyped
            hp_nv hp_nt hp_sh hp_st hp_exp hp_regs hp_cnil)
          (fun c hc => by
            have hc_reg := hc
            rw [List.mem_flatMap] at hc
            rcases hc with ⟨r, hr, hcr⟩
            obtain ⟨hpi⟩ := hin r hr
            have hin_c := projInputsGen_subst hval himp himp_none himp_uniq htp_uniq
              hflat_tvar hnoImpStatic hreg_disj her hall_sc hr hcr hc_reg hpi htyped
              hp_nv hp_nt hp_sh hp_st hp_exp hp_regs hp_cnil
            have hain_c := hA_in r hr c hcr
            rw [hain_c.1, hain_c.2]
            exact hin_c.1)
          hout_c hshr (gInstSig_disjOut_subst h1 h2 hdisjOut)
          (by rw [← flatMap_A_in_projs_eq hval himp_uniq hp_exp hin (fun r hr c hc => (hA_in r hr c hc).2)
                (fun _ hx => hx) hall_sc] at hpart_c
              exact hpart_c)
          hopaque_c hni hself_c (!(sig.pureShrOk && !sig.emitBack)) staticId
          (fun hm => hstaticId.1 (hflat_res.2.2.1 staticId hm))
          hstaticFresh_c hnoStaticReg_c hp_shape_c hr_shape_c
      exact ⟨hinst, hpush, hnoPure⟩
    | cons _ _ =>
      have hni_ne : LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c ≠ [] := by
        intro h; rw [hni] at h; cases h
      have hp_sh_c : ∀ τ_c ∈ paramTys_c, τ_c.nestedMutShapeOk = true := by
        intro τ_c hτ_c
        rw [List.mem_map] at hτ_c
        rcases hτ_c with ⟨τ, hτ, rfl⟩
        exact substGTySym_nestedMutShapeOk_of_gen hval τ (hp_sh τ hτ)
      let packOf : ∀ c : LLBC.RegionVar,
          { p : List LLBCSharp.Val × List LLBCSharp.Val × List LLBCSharp.AbsProj × List LLBCSharp.AbsProj //
            ∀ r, pre c = some r →
              LLBCSharp.ProjInputsNested (substGState tps θ Ω) c
                (argVals.map (substGVal θ)) paramTys_c p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
              (SubstInstSig.noNestBeforeDirList c paramTys_c = true →
                p.1 ++ p.2.1 = (A_in_vals r).map (substGVal θ)) ∧
              p.2.2.1 = (A_in_projs r).filterMap (substGAbsProj? tps θ) ∧
              p.2.2.2 = (P_in r).filterMap (substGAbsProj? tps θ) } := fun c =>
        match hpre : pre c with
        | none => ⟨([], [], [], []), fun _ h => by cases h⟩
        | some r₀ =>
          have hpre_eq : allRegs.find? (fun r => (mapRegion tps θ r).contains c) = some r₀ := hpre
          have hr₀ : r₀ ∈ allRegs := List.mem_of_find?_eq_some hpre_eq
          have hc₀ : c ∈ mapRegion tps θ r₀ :=
            List.contains_iff_mem.mp (List.find?_some (p := fun r => (mapRegion tps θ r).contains c) hpre_eq)
          have hpi : ProjInputsGen tps r₀ argVals paramTys (A_in_vals r₀) (A_in_projs r₀) (P_in r₀) :=
            Classical.choice (hin r₀ hr₀)
          have hex := projInputsGen_substNested hval himp himp_none himp_uniq htp_uniq
            hflat_tvar hreg_disj hr₀ hc₀ hpi htyped hp_nv hp_nt hp_sh hp_exp
          let dirs := Classical.choose hex
          let hex1 : ∃ nests,
              LLBCSharp.ProjInputsNested (substGState tps θ Ω) c (argVals.map (substGVal θ)) paramTys_c
                dirs nests ((A_in_projs r₀).filterMap (substGAbsProj? tps θ))
                ((P_in r₀).filterMap (substGAbsProj? tps θ)) ∧
              (SubstInstSig.noDirectAtList c paramTys_c = true → dirs = []) ∧
              (SubstInstSig.noNestedAtList c paramTys_c = true → nests = []) ∧
              (SubstInstSig.noNestBeforeDirList c paramTys_c = true →
                dirs ++ nests = (A_in_vals r₀).map (substGVal θ)) :=
            Classical.choose_spec hex
          let nests := Classical.choose hex1
          have hspec := Classical.choose_spec hex1
          ⟨(dirs, nests, (A_in_projs r₀).filterMap (substGAbsProj? tps θ),
              (P_in r₀).filterMap (substGAbsProj? tps θ)),
            fun r' hr' => by
              have req : r' = r₀ := (Option.some.inj hr').symm
              subst req
              exact ⟨hspec.1, hspec.2.2.2, rfl, rfl⟩⟩
      let A_in_dir := fun c => (packOf c).1.1
      let A_in_nest := fun c => (packOf c).1.2.1
      let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj :=
        fun c => (A_in_dir c ++ A_in_nest c, (packOf c).1.2.2.1)
      let P_in_c := fun c => (packOf c).1.2.2.2
      have hnbd_all : ∀ c ∈ regions_c, SubstInstSig.noNestBeforeDirList c paramTys_c = true := by
        intro c hc
        by_cases hcn : c ∈ LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c
        · exact hnbd c hcn
        · have his_f : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c = false := by
            cases hb : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c
            · rfl
            · exact absurd (List.mem_filter.mpr ⟨hc, hb⟩) hcn
          dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner] at his_f
          rw [List.flatMap_map] at his_f; dsimp only at his_f
          have he_nil : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
              retTy_c.collectNestedOuterRegions c).eraseDups = [] := by
            cases he : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++
                retTy_c.collectNestedOuterRegions c).eraseDups
            · rfl
            · rw [he] at his_f; cases his_f
          have happ := list_eraseDups_eq_nil_iff he_nil
          rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at happ
          exact collectNestedOuterRegions_nil_imp_noNestBeforeDirList c happ.1 hp_sh_c
      have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
          (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
          (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ) := by
        intro r hr c hc
        have hpre := preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc
        have hpk := (packOf c).2 r hpre
        exact ⟨hpk.2.1 (hnbd_all c (List.mem_flatMap.mpr ⟨r, hr, hc⟩)), hpk.2.2.1⟩
      have hP_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
          P_in_c c = (P_in r).filterMap (substGAbsProj? tps θ) := by
        intro r hr c hc
        have hpre := preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc
        exact ((packOf c).2 r hpre).2.2.2
      have hreg_disj' : ∀ r ∈ LLBCSharp.staticRegion :: regions, ExplicitRegScoped tps θ r :=
        fun r hr => (List.mem_cons.mp hr).elim
          (fun h => h ▸ explicitRegScoped_staticRegion hval hnoImpStatic) (hreg_disj r)
      have hr_regs' : ∀ r', retTy.containsRegion tps r' = true →
          r' ∈ (LLBCSharp.staticRegion :: regions) ++ implicitRegsGen tps :=
        fun r' hr' => List.mem_cons.mpr (hr_regs r' hr')
      obtain ⟨A_out_c, P_out_c, hout_c, hmatch_c, _, h1, h2, _, _, _, _⟩ :=
        projOutputGen_substNested hval himp himp_none himp_uniq htp_uniq hflat_tvar hreg_disj'
          hout hr_sh hr_exp hr_regs'
      have hA_out_static : (A_out_c LLBCSharp.staticRegion).1 =
          (A_out LLBCSharp.staticRegion).1.map (substGVal θ) :=
        (hmatch_c LLBCSharp.staticRegion LLBCSharp.staticRegion
          (List.mem_append_left _ List.mem_cons_self)
          (by rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]; exact List.mem_cons_self)).1
      have hnest_outer := hws_outer.2.2 hni_ne
      have hnest_res := buildCallAbsList_filterMap_nested hval himp_uniq htp_uniq hreg_disj hnodupRegs htp_nodup
        hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs (P_in := P_in) (P_out := P_out)
        (!(sig.pureShrOk && !sig.emitBack)) hA_in hP_in
        (fun r hr c hc =>
          let hm := hmatch_c r c (List.mem_cons_of_mem _ hr) hc
          ⟨hm.1, hm.2.1⟩)
        (fun r hr c hc => (hmatch_c r c (List.mem_cons_of_mem _ hr) hc).2.2)
        hnest_outer.1 hnest_outer.2
      have hws2_c := wellShapedNested2SigGen_subst hval himp himp_none himp_uniq htp_uniq htvar_ns
        hnoImpStatic hnodupRegs hreg_disj hp_sh hr_sh hp_st hretShape hp_exp hr_exp hp_regs hr_regs
        (projOutputGen_isProjOutputShapeGen hout) htvar_er hws2
      have hord_c := nestedArgMutOrderOkGen_subst hval himp himp_none himp_uniq htp_uniq
        hnoImpStatic hreg_disj htyped hp_exp hp_regs hord
      have hinst : LLBCSharp.InstSig (substGState tps θ Ω) regions_c paramTys_c
          (argVals.map (substGVal θ)) retTy_c
          ((callAbs ++ mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1).filterMap
            (substGRegionAbs? tps θ (((callAbs ++ mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1).filter
              (fun B => !B.isErased tps θ)).map GRegionAbs.absId)))
          (substGVal θ retVal) := by
        dsimp only at hnest_res
        rw [hsplit_abs, hnest_res.2.2.2.2.2, ← hA_out_static]
        exact LLBCSharp.InstSig.mkNested (A_in := A_in_c) (A_out := A_out_c)
          (A_in_dir := A_in_dir) (A_in_nest := A_in_nest) (P_in := P_in_c) (P_out := P_out_c)
          hni_ne hself_c hnd_reg_c hnest_res.2.1 hnest_res.2.2.1 hnest_res.2.2.2.1
          (fun id hid => substGStateWith_freshAbsId false (fun _ => 0) tps θ
            (hfreshAbs id (hnest_res.2.2.2.2.1 id hid)))
          (wellTypedArgsGen_substNested hval himp himp_none himp_uniq hflat_tvar her htyped
            hp_nv hp_nt hp_sh hp_exp hall_sc)
          (fun c hc => by
            have hc' := hc
            rw [List.mem_flatMap] at hc'
            rcases hc' with ⟨r, hr, hcr⟩
            have hpre := preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hcr
            exact ((packOf c).2 r hpre).1)
          (fun _ _ => rfl) hout_c hshr (gInstSig_disjOut_subst h1 h2 hdisjOut)
          (by rw [← flatMap_A_in_projs_eq hval himp_uniq hp_exp hin (fun r hr c hc => (hA_in r hr c hc).2)
                (fun _ hx => hx) hall_sc] at hpart_c
              exact hpart_c)
          hopaque_c hws2_c hord_c (fun _ => []) (fun _ _ => []) (!(sig.pureShrOk && !sig.emitBack)) staticId
          (fun hm => hstaticId.1 (hnest_res.2.2.2.2.1 staticId hm))
          hstaticFresh_c hnoStaticReg_c hp_shape_c hr_shape_c
      exact ⟨hinst, hpush, hnoPure⟩

open SubstGInstSigMain in
theorem gInstSig_childOutTys_flat {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hni : LLBCSharp.nestedInnerRegionsOf
        ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
        (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) = []) :
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbs? tps θ keepIds)
    (newAbs_c.filter (!·.isStatic)).map LLBCSharp.RegionAbs.childOutTys =
      List.replicate ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ)).length [] := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in A_out P_out M_out staticId
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs _ _ _ hout _ _ _ _ _ hself hws2 _ hnewAbs _
      hstaticId hnoStaticReg hnoImpStatic hparamShape hretShape =>
    let regions := sig.regions.map regMap
    let allRegs := regions ++ implicitRegsGen tps
    let regions_c := allRegs.flatMap (mapRegion tps θ)
    let paramTys_c := paramTys.map (substGTySym θ)
    let retTy_c := substGTySym θ retTy
    rw [← hparamTys] at hp_sh hp_exp hp_regs hni
    rw [← hretTy] at hr_sh hr_exp hr_regs hni
    subst hnewAbs
    have hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true := List.all_eq_true.mp hparamShape
    have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
    have hall_sc := allRegs_scoped hreg_disj
    have hcol_nil := nestedInnerRegionsOf_nil_imp_collectOuter_nil hni
    have hr_cnil : ∀ c ∈ regions_c, retTy_c.collectNestedOuterRegions c = [] :=
      fun c hc => (hcol_nil c hc).2
    have hflat_o := (outerOf_eq_collectNestedOuterRegions_of_ws2 hval himp himp_none himp_uniq htp_uniq
      hnoImpStatic hreg_disj hp_sh hr_sh hp_st hretShape hp_exp hr_exp hp_regs hr_regs hself hws2).2.1 hni
    let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun c =>
      match allRegs.find? (fun r => (mapRegion tps θ r).contains c) with
      | some r => ((A_in_vals r).map (substGVal θ), (A_in_projs r).filterMap (substGAbsProj? tps θ))
      | none => ([], [])
    have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
        (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProj? tps θ) := by
      intro r hr c hc
      have hpre := preimage_some_of_mem hval himp_uniq htp_uniq hall_sc hr hc
      dsimp only [A_in_c]
      rw [hpre]
      exact ⟨rfl, rfl⟩
    obtain ⟨A_out_c, _, haout_c, _, _, _, _, _⟩ :=
      projOutputGen_subst hval himp himp_none himp_uniq htp_uniq hflat_tvar hnoImpStatic hreg_disj hout
        hr_sh hretShape hr_exp hr_regs hr_cnil
    have hflat_res := buildCallAbsList_filterMap_flat hval himp_uniq hreg_disj hnodupRegs htp_nodup
      hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs (P_in := P_in) (P_out := P_out)
      (!(sig.pureShrOk && !sig.emitBack)) hA_in
      (fun r hr c hc =>
        let hm := haout_c r c (by simpa [List.cons_append] using Or.inr hr) hc
        ⟨hm.1, hm.2.1⟩) hflat_o
    have hsplit_abs := buildCallAbsList_append_mkStaticOutGAbs_filterMap (θ := θ) hnoImpStatic
      regions absIds pipeIds mainImpIds paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out
      (!(sig.pureShrOk && !sig.emitBack)) staticId (A_out LLBCSharp.staticRegion).1
      hlenAbs hlenImp hnd_all hlenPipe hstaticId.1
    dsimp only at hflat_res hsplit_abs ⊢
    rw [hsplit_abs, List.filter_append]
    have hfilt_call : ((buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack))).filterMap
        (substGRegionAbs? tps θ (((buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
          A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack))).filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId))).filter (!·.isStatic) =
      (buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack))).filterMap
        (substGRegionAbs? tps θ (((buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
          A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack))).filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId)) := by
      rw [List.filter_eq_self]
      intro A hA
      simp [not_isStatic_of_mem_callAbs_filterMap hval hnoStaticReg.2 hnoImpStatic hA]
    have hfilt_static : (LLBCSharp.mkStaticOutAbs staticId
        ((A_out LLBCSharp.staticRegion).1.map (substGVal θ))).filter (!·.isStatic) = [] := by
      rw [List.filter_eq_nil_iff]
      intro A hA
      simp [LLBCSharp.isStatic_of_mem_mkStaticOutAbs hA]
    rw [hfilt_call, hfilt_static, List.append_nil, hflat_res.2.2.2]
    exact map_childOutTys_zip_eq_replicate (fun ρ => (A_in_c ρ).1 ++ (A_out_c ρ).1)
      (fun ρ => (A_in_c ρ).2 ++ (A_out_c ρ).2) (!(sig.pureShrOk && !sig.emitBack)) hflat_res.1

end LeanDev.LLBCSharp.Generic
