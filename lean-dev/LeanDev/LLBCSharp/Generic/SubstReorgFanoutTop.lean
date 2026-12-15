import LeanDev.LLBCSharp.Generic.SubstReorgFanout

/-!
# Multi-Region Fan-Out Reorganization Lowering — Nested End & Multi-Split Top (`SubstReorgFanoutTop`)

Completes Stage 3b-3 Track 2B on top of `.olean`-locked `SubstReorgFanout`:
1. **Section 1:** `GAbsProj` / `ReleaseAbsProjsGen` projection-slice & uniqueness helpers.
2. **Section 2:** `ProjsSliceRel` and `lowerReleaseProjsAtAux_sound`.
3. **Section 3:** `lowerEndAbsNestedTailCont_sound` and `reorgGen_endAbstractionNested_fanout_sound`.
4. **Section 4:** `reorgGen_splitPendingMutBorrow_fanout_sound` and `reorgGen_substFanout_itree_comp`
   (parameterized by `taintFloor : Bool := false`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE SumE)

/-! ## Section 1: Projection-Slice & Ancestor-Uniqueness Helpers -/

theorem substGAbsProjAt?_isProjLoans {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj}
    (hsub : substGAbsProjAt? tps θ c pg = some pc) (hpl : pc.isProjLoans = true) :
    pg.isProjLoansGen = true ∧
      ∃ σ τ R, pg = .projLoans σ τ R ∧ pc = .projLoans σ (substGTySym θ τ) [c] ∧
        pg.containsSym σ = true := by
  cases pg with
  | projLoans σ τ R =>
    dsimp only [substGAbsProjAt?] at hsub
    split at hsub <;> cases hsub
    exact ⟨rfl, σ, τ, R, rfl, rfl, by simp [GAbsProj.containsSym]⟩
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    dsimp only [substGAbsProjAt?] at hsub
    split at hsub <;> cases hsub <;> simp [LLBCSharp.AbsProj.isProjLoans] at hpl

theorem substGAbsProjDedup?_isProjLoans {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj}
    (hsub : substGAbsProjDedup? tps θ pg = some pc) (hpl : pc.isProjLoans = true) :
    pg.isProjLoansGen = true ∧
      ∃ σ τ R, pg = .projLoans σ τ R ∧
        pc = .projLoans σ (substGTySym θ τ) ((R.flatMap (mapRegionDedup tps θ)).eraseDups) ∧
        pg.containsSym σ = true := by
  cases pg with
  | projLoans σ τ R =>
    dsimp only [substGAbsProjDedup?] at hsub
    split at hsub <;> cases hsub
    exact ⟨rfl, σ, τ, R, rfl, rfl, by simp [GAbsProj.containsSym]⟩
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    dsimp only [substGAbsProjDedup?] at hsub
    split at hsub <;> cases hsub <;> simp [LLBCSharp.AbsProj.isProjLoans] at hpl

private theorem flatMap_mapRegionDedup_eraseDups_contains (tps : List TyParamDecl) (θ : TySubst)
    (R : List LLBC.RegionVar) (c : LLBC.RegionVar) :
    ((R.flatMap (mapRegionDedup tps θ)).eraseDups).contains c = (R.flatMap (mapRegion tps θ)).contains c := by
  by_cases hc : c ∈ R.flatMap (mapRegion tps θ)
  · have h1 : c ∈ (R.flatMap (mapRegionDedup tps θ)).eraseDups :=
      List.mem_eraseDups.mpr (mem_flatMap_mapRegionDedup_iff.mpr hc)
    rw [List.contains_iff_mem.mpr h1, List.contains_iff_mem.mpr hc]
  · have h1 : c ∉ (R.flatMap (mapRegionDedup tps θ)).eraseDups := fun hm =>
      hc (mem_flatMap_mapRegionDedup_iff.mp (List.mem_eraseDups.mp hm))
    simp [hc, h1]

theorem substGAbsProj?_isProjLoans {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj}
    (hsub : substGAbsProj? tps θ pg = some pc) (hpl : pc.isProjLoans = true) :
    pg.isProjLoansGen = true ∧
      ∃ σ τ R, pg = .projLoans σ τ R ∧
        pc = .projLoans σ (substGTySym θ τ) (R.flatMap (mapRegion tps θ)) ∧
        pg.containsSym σ = true := by
  cases pg with
  | projLoans σ τ R =>
    dsimp only [substGAbsProj?] at hsub
    split at hsub <;> cases hsub
    exact ⟨rfl, σ, τ, R, rfl, rfl, by simp [GAbsProj.containsSym]⟩
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    dsimp only [substGAbsProj?] at hsub
    split at hsub <;> cases hsub <;> simp [LLBCSharp.AbsProj.isProjLoans] at hpl

theorem substGAbsProjAt?_regions {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj}
    (hsub : substGAbsProjAt? tps θ c pg = some pc) : pc.regions = [c] := by
  cases pg <;> dsimp only [substGAbsProjAt?] at hsub <;>
    split at hsub <;> cases hsub <;> rfl

theorem gstate_lookupAbs?_eq_some_of_mem {Ω : GState} {aid : LLBCSharp.AbsId}
    {B : GRegionAbs} (huniq : Ω.UniqueAbsAt aid) (hmem : B ∈ Ω.abs) (hBid : B.absId = aid) :
    Ω.lookupAbs? aid = some B := by
  dsimp only [GState.UniqueAbsAt, GState.lookupAbs?] at huniq ⊢
  generalize hxs : Ω.abs = xs at huniq hmem
  clear hxs
  induction xs with
  | nil => cases hmem
  | cons C Cs ih =>
    simp only [List.filter_cons, List.find?_cons] at huniq ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [hBid]
    · by_cases hC : C.absId == aid
      · simp only [hC, ↓reduceIte, List.length_cons] at huniq
        have hmem_flt : B ∈ Cs.filter (fun A : GRegionAbs => A.absId == aid) :=
          List.mem_filter.mpr ⟨hmem', beq_iff_eq.mpr hBid⟩
        have hpos : 0 < (Cs.filter (fun A : GRegionAbs => A.absId == aid)).length :=
          List.length_pos_of_mem hmem_flt
        omega
      · simp only [hC, Bool.false_eq_true, ↓reduceIte] at huniq ⊢
        exact ih huniq hmem'

theorem gstate_uniqueAbsAt_eq {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (B : GRegionAbs) (hB : B ∈ Ω.abs) (hBid : B.absId = aid) : B = A := by
  have h1 := gstate_lookupAbs?_eq_some_of_mem huniq hB hBid
  rw [hA] at h1; cases h1; rfl

theorem idxOf_zipIdx_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (k : Nat) {c : α}, c ∈ xs →
      (c, k + xs.idxOf c) ∈ xs.zipIdx k
  | [], _, _, hc => by cases hc
  | a :: xs, k, c, hc => by
    rw [List.zipIdx_cons, List.mem_cons]
    by_cases hca : a == c
    · have hae : a = c := beq_iff_eq.mp hca
      subst hae
      simp [List.idxOf_cons_self]
    · have hc_ne : a ≠ c := fun h => hca (beq_iff_eq.mpr h)
      have hc' : c ∈ xs := (List.mem_cons.mp hc).resolve_left hc_ne.symm
      have hidx : (a :: xs).idxOf c = xs.idxOf c + 1 := by
        dsimp only [List.idxOf]
        simp [List.findIdx_cons, beq_false_of_ne hc_ne]
      rw [hidx]
      exact Or.inr (by simpa [Nat.add_assoc, Nat.add_comm 1] using idxOf_zipIdx_mem xs (k + 1) hc')

theorem eq_idxOf_of_mem_zipIdx_eq {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.Nodup → ∀ {k : Nat} {c : α} {j : Nat},
      (c, j) ∈ xs.zipIdx k → j = k + xs.idxOf c
  | [], _, _, _, _, hp => by simp [List.zipIdx] at hp
  | a :: xs, hnd, k, c, j, hp => by
    rw [List.zipIdx_cons, List.mem_cons] at hp
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : a ∉ xs := (List.nodup_cons.mp hnd).1
    rcases hp with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [List.idxOf_cons_self]
    · have hc : c ∈ xs := List.mem_of_getElem? (mem_zipIdx_reorg xs (k + 1) c j h).2.2
      have hne : a ≠ c := fun heq => hnot (heq ▸ hc)
      have hidx : (a :: xs).idxOf c = xs.idxOf c + 1 := by
        dsimp only [List.idxOf]
        simp [List.findIdx_cons, beq_false_of_ne hne]
      rw [hidx]
      have := eq_idxOf_of_mem_zipIdx_eq hnd_xs h
      omega

theorem lookupAbs?_updateAbsProjs_self {Ω : GState}
    {aid : LLBCSharp.AbsId} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? aid = some A) :
    (Ω.updateAbsProjs aid projs').lookupAbs? aid = some { A with projs := projs' } := by
  dsimp only [GState.lookupAbs?, GState.updateAbsProjs] at hA ⊢
  generalize hxs : Ω.abs = xs at hA
  clear hxs
  induction xs with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons] at hA ⊢
    have hid : (if B.absId == aid then { B with projs := projs' } else B).absId = B.absId := by
      split <;> rfl
    rw [hid]
    cases hbeq : B.absId == aid
    · simp only [hbeq] at hA ⊢; exact ih hA
    · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hA ⊢; subst hA; rfl

theorem lookupAbs?_updateAbsProjs_ne {Ω : GState}
    {aid aid' : LLBCSharp.AbsId} {projs' : List GAbsProj}
    (hne : aid' ≠ aid) :
    (Ω.updateAbsProjs aid projs').lookupAbs? aid' = Ω.lookupAbs? aid' := by
  dsimp only [GState.lookupAbs?, GState.updateAbsProjs]
  generalize hxs : Ω.abs = xs
  clear hxs
  induction xs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hid : (if B.absId == aid then { B with projs := projs' } else B).absId = B.absId := by
      split <;> rfl
    rw [hid]
    cases hbeq : B.absId == aid'
    · simp only [ih]
    · have hneB : B.absId ≠ aid := by rw [beq_iff_eq.mp hbeq]; exact hne
      simp only [beq_false_of_ne hneB, Bool.false_eq_true, ↓reduceIte]

theorem releaseAbsProjsGen_noChange_outside_regions {tps : List TyParamDecl} {θ : TySubst}
    {A_isFannedOut : Bool} {A_fanoutRegs : List LLBC.RegionVar} :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj}
      (hr : ReleaseAbsProjsGen tps Ω_g ps Ω_p),
      hr.validFanout A_isFannedOut A_fanoutRegs tps θ →
      ∀ {c : LLBC.RegionVar}, c ∉ A_fanoutRegs →
      ∀ {aid : LLBCSharp.AbsId} {A_g A_p : GRegionAbs},
        Ω_g.lookupAbs? aid = some A_g → Ω_p.lookupAbs? aid = some A_p →
        A_p.projs.filterMap (substGAbsProjAt? tps θ c) =
          A_g.projs.filterMap (substGAbsProjAt? tps θ c)
  | _, _, _, .nil _, _, _, _, _, A_g, A_p, hAg, hAp => by
    rw [hAg] at hAp; cases hAp; rfl
  | Ω_g, Ω_p, _, .projBorrows (σ := σ) (τ := τ) (R := R) (ancId := ancId) (A_anc := A_anc)
      (pre := pre) (suf := suf) (τ' := τ') (R' := R') hanc _ hprojs _ _ _ hregs _ _ hrest,
      hv, c, hc_not, aid, A_g, A_p, hAg, hAp => by
    have ih := @releaseAbsProjsGen_noChange_outside_regions tps θ A_isFannedOut A_fanoutRegs
      (Ω_g.updateAbsProjs ancId (pre ++ suf)) Ω_p _ hrest hv.2.2.2.2.2 c hc_not aid
    have hc_not_R : (R'.flatMap (mapRegion tps θ)).contains c = false := by
      rw [← hregs]
      by_cases hcon : (R.flatMap (mapRegion tps θ)).contains c = true
      · exfalso
        exact hc_not (List.contains_iff_mem.mp (List.all_eq_true.mp hv.1 c
          (List.mem_eraseDups.mpr (mem_flatMap_mapRegionDedup_iff.mpr (List.contains_iff_mem.mp hcon)))))
      · exact Bool.eq_false_iff.mpr hcon
    have hnone_at : substGAbsProjAt? tps θ c (.projLoans σ τ' R') = none := by
      simp only [substGAbsProjAt?, hc_not_R, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : aid = ancId
    · rw [ha] at hAg hAp ih
      rw [hanc] at hAg; cases hAg
      have hmid : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? ancId =
          some { A_anc with projs := pre ++ suf } := lookupAbs?_updateAbsProjs_self hanc
      have ih_eq := ih hmid hAp
      dsimp only at ih_eq
      rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, hnone_at, List.append_nil, ← List.filterMap_append]
      exact ih_eq
    · have hmid : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? aid = some A_g := by
        rw [lookupAbs?_updateAbsProjs_ne ha]; exact hAg
      exact ih hmid hAp

theorem releaseAbsProjsGen_nonFanned_unchanged {tps : List TyParamDecl} {θ : TySubst}
    {A_fanoutRegs : List LLBC.RegionVar} (hlen : 1 < A_fanoutRegs.length) :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj}
      (hr : ReleaseAbsProjsGen tps Ω_g ps Ω_p),
      hr.validFanout true A_fanoutRegs tps θ →
      ∀ {aid : LLBCSharp.AbsId} {A_g A_p : GRegionAbs},
        Ω_g.lookupAbs? aid = some A_g → Ω_p.lookupAbs? aid = some A_p →
        A_g.isFannedOut = false → A_p.projs = A_g.projs
  | _, _, _, .nil _, _, _, _, _, hAg, hAp, _ => by rw [hAg] at hAp; cases hAp; rfl
  | Ω_g, Ω_p, _, .projBorrows (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
      hanc _ _ _ _ _ _ _ _ hrest, hv, aid, A_g, A_p, hAg, hAp, hnf => by
    have hanc_fanned : A_anc.isFannedOut = true := by
      rcases hv.2.2.2.1 rfl with h | hle
      · exact h
      · omega
    have hne : aid ≠ ancId := by
      intro heq; subst heq; rw [hanc] at hAg; cases hAg; rw [hnf] at hanc_fanned; cases hanc_fanned
    have hmid : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? aid = some A_g := by
      rw [lookupAbs?_updateAbsProjs_ne hne]; exact hAg
    exact releaseAbsProjsGen_nonFanned_unchanged hlen hrest hv.2.2.2.2.2 hmid hAp hnf

theorem releaseAbsProjsGen_proj_subset {tps : List TyParamDecl} :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_p →
      ∀ {aid : LLBCSharp.AbsId} {A_g A_p : GRegionAbs},
        Ω_g.lookupAbs? aid = some A_g → Ω_p.lookupAbs? aid = some A_p →
        ∀ p ∈ A_p.projs, p ∈ A_g.projs
  | _, _, _, .nil _, _, _, _, hAg, hAp, _, hp => by rw [hAg] at hAp; cases hAp; exact hp
  | Ω_g, _, _, .projBorrows (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
      hanc _ hprojs _ _ _ _ _ _ hrest, aid, A_g, A_p, hAg, hAp, p, hp => by
    by_cases ha : aid = ancId
    · rw [ha] at hAg hAp
      rw [hanc] at hAg; cases hAg
      have hmid : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? ancId =
          some { A_anc with projs := pre ++ suf } := lookupAbs?_updateAbsProjs_self hanc
      have hmem := releaseAbsProjsGen_proj_subset hrest hmid hAp p hp
      rw [hprojs]
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    · have hmid : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? aid = some A_g := by
        rw [lookupAbs?_updateAbsProjs_ne ha]; exact hAg
      exact releaseAbsProjsGen_proj_subset hrest hmid hAp p hp

theorem substGStateFanout_updateAbsProjs_mask_eq (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (aid : LLBCSharp.AbsId) (projs' : List GAbsProj) :
    List.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn })
      (substGStateFanout tps θ (Ω.updateAbsProjs aid projs')).abs =
    List.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn })
      (substGStateFanout tps θ Ω).abs := by
  let f : GRegionAbs → GRegionAbs := fun B => if B.absId == aid then { B with projs := projs' } else B
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C => { C with projs := [], waitsOn := C.waitsOn }
  have hf_meta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := fun B => by
    dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hinterleave : ∀ xs ys : List LLBCSharp.RegionAbs,
      (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g) := by
    intro xs ys; induction xs generalizing ys with
    | nil => simp [interleavePairs]
    | cons x xs ih => cases ys with
      | nil => simp [interleavePairs]
      | cons y ys => simp [interleavePairs, ih]
  have hsubB : ∀ (metaList : List FanoutMeta) (B : GRegionAbs),
      (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (f B)).map g =
        (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList B).map g := by
    intro metaList B
    dsimp only [substGRegionAbsFanout?]
    obtain ⟨_, h2, _, h4, _⟩ := hf_meta B
    have hfr : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := by
      dsimp only [f]; split <;> rfl
    rw [h4, h2, hfr]
    split
    · rfl
    · split
      · simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro ⟨c, idx⟩ _; dsimp only [f, substGRegionAbsOne, g]; split <;> rfl
      · dsimp only [f, substGRegionAbsOne, g]; split <;> rfl
  have hsub_aux : ∀ (metaList : List FanoutMeta) (n : Nat) (xs : List GRegionAbs),
      xs.length ≤ n →
      (substGAbsListFanoutAux false (fun _ => 0) tps θ metaList (xs.map f)).map g =
        (substGAbsListFanoutAux false (fun _ => 0) tps θ metaList xs).map g := by
    intro metaList n
    induction n with
    | zero =>
      intro xs hle
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hle
    | succ n ih =>
      intro xs hle
      cases xs with
      | nil => rfl
      | cons B₁ rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons, List.map_nil, substGAbsListFanoutAux]
          exact hsubB metaList B₁
        | cons B₂ tl =>
          simp only [List.map_cons, substGAbsListFanoutAux]
          have hpair : isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂ := by
            dsimp only [isFanoutPipeMainPair, f]; split <;> split <;> rfl
          rw [hpair]
          split
          · simp only [List.map_append]
            rw [hinterleave, hinterleave, hsubB metaList B₁, hsubB metaList B₂]
            congr 1
            exact ih tl (by simp at hle; omega)
          · simp only [List.map_append]
            rw [hsubB metaList B₁]
            congr 1
            exact ih (B₂ :: tl) (by simp at hle; omega)
  have hmk : mkFanoutMeta tps θ (Ω.abs.map f) = mkFanoutMeta tps θ Ω.abs := by
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hf_meta B
      simp only [mkFanoutMeta, List.map_cons, List.filterMap_cons, h1, h2, h3, h4, h5]
      split
      · exact ih
      · exact congrArg (_ :: ·) ih
  dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout, GState.updateAbsProjs]
  rw [hmk]
  exact hsub_aux (mkFanoutMeta tps θ Ω.abs) Ω.abs.length Ω.abs (Nat.le_refl _)

def ReleaseAbsProjsGen.noOtherLoansIn (Ω_mid : GState) :
    ∀ {tps : List TyParamDecl} {Ω_g : GState} {ps : List GAbsProj} {Ω_p : GState},
      ReleaseAbsProjsGen tps Ω_g ps Ω_p → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .projBorrows (ancId := ancId) (σ := σ) _ _ _ _ _ _ _ _ _ hrest =>
    (∀ aid_mid B_mid, Ω_mid.lookupAbs? aid_mid = some B_mid → aid_mid ≠ ancId →
      ∀ τq Rq, .projLoans σ τq Rq ∉ B_mid.projs) ∧
    hrest.noOtherLoansIn Ω_mid

private theorem releaseAbsProjsGen_noOtherLoansIn_aux {tps : List TyParamDecl} :
    ∀ {Ω_mid Ω_g Ω_p : GState} {ps : List GAbsProj}
      (hr : ReleaseAbsProjsGen tps Ω_g ps Ω_p),
      (∀ aid, Ω_g.UniqueAbsAt aid) →
      (∀ aid B_mid, Ω_mid.lookupAbs? aid = some B_mid →
        ∃ B_g, Ω_g.lookupAbs? aid = some B_g ∧ ∀ p ∈ B_g.projs, p ∈ B_mid.projs) →
      (∀ aid B_mid, Ω_mid.lookupAbs? aid = some B_mid →
        ∀ B_g, Ω_g.lookupAbs? aid = some B_g →
        ∀ σ₀ τ₀ R₀, .projLoans σ₀ τ₀ R₀ ∈ B_mid.projs → .projLoans σ₀ τ₀ R₀ ∉ B_g.projs →
        ∀ aid₂ B₂, Ω_g.lookupAbs? aid₂ = some B₂ → aid₂ ≠ aid →
        ∀ q ∈ B₂.projs, ¬ (q.isProjLoansGen = true ∧ q.containsSym σ₀ = true)) →
      hr.noOtherLoansIn Ω_mid
  | _, _, _, _, .nil _, _, _, _ => trivial
  | _, _, _, _, .projBorrows (Ω := Ω_g) (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
      (σ := σ) (τ' := τ') (R' := R')
      hanc _ hprojs _ huniqLender _ _ _ _ hrest, huniqAll, hsub, hdiff => by
    have hanc_eq : A_anc.absId = ancId :=
      beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == ancId) hanc)
    refine ⟨?_, ?_⟩
    · intro aid_mid B_mid hB_mid hne τq Rq hq_mid
      obtain ⟨B_g, hB_g, _⟩ := hsub aid_mid B_mid hB_mid
      have hB_eq : B_g.absId = aid_mid :=
        beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid_mid) hB_g)
      by_cases hmem : .projLoans σ τq Rq ∈ B_g.projs
      · exact huniqLender B_g (List.mem_of_find?_eq_some hB_g) (by rw [hB_eq]; exact hne)
          _ hmem ⟨rfl, by simp [GAbsProj.containsSym]⟩
      · have hloan_anc : .projLoans σ τ' R' ∈ A_anc.projs := by
          rw [hprojs]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        exact hdiff aid_mid B_mid hB_mid B_g hB_g σ τq Rq hq_mid hmem
          ancId A_anc hanc hne.symm _ hloan_anc ⟨rfl, by simp [GAbsProj.containsSym]⟩
    · refine releaseAbsProjsGen_noOtherLoansIn_aux hrest
        (fun aid => uniqueAbsAt_updateAbsProjs (huniqAll aid) _) ?_ ?_
      · intro aid B_mid hB_mid
        obtain ⟨B_g, hB_g, hB_sub⟩ := hsub aid B_mid hB_mid
        by_cases ha : aid = ancId
        · rw [ha] at hB_g ⊢
          rw [hanc] at hB_g; cases hB_g
          refine ⟨{ A_anc with projs := pre ++ suf }, lookupAbs?_updateAbsProjs_self hanc, ?_⟩
          intro p hp
          refine hB_sub p ?_
          rw [hprojs]
          rcases List.mem_append.mp hp with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        · exact ⟨B_g, by rw [lookupAbs?_updateAbsProjs_ne ha]; exact hB_g, hB_sub⟩
      · intro aid B_mid hB_mid B_g' hB_g' σ₀ τ₀ R₀ hq_mid hq_not' aid₂ B₂' hB₂' hne₂ q hq₂
        have hB₂_sub : ∃ B₂, Ω_g.lookupAbs? aid₂ = some B₂ ∧ q ∈ B₂.projs ∧ B₂.absId = aid₂ := by
          by_cases ha₂ : aid₂ = ancId
          · rw [ha₂] at hB₂' ⊢
            rw [lookupAbs?_updateAbsProjs_self hanc] at hB₂'; cases hB₂'
            refine ⟨A_anc, hanc, ?_, hanc_eq⟩
            rw [hprojs]
            rcases List.mem_append.mp hq₂ with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ h1)
            · exact List.mem_append_right _ h2
          · rw [lookupAbs?_updateAbsProjs_ne ha₂] at hB₂'
            exact ⟨B₂', hB₂', hq₂,
              beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid₂) hB₂')⟩
        obtain ⟨B₂, hB₂, hq₂_pre, hB₂_eq⟩ := hB₂_sub
        obtain ⟨B_g, hB_g, _⟩ := hsub aid B_mid hB_mid
        by_cases ha : aid = ancId
        · rw [ha] at hB_g hB_g' hne₂
          rw [hanc] at hB_g; cases hB_g
          rw [lookupAbs?_updateAbsProjs_self hanc] at hB_g'; cases hB_g'
          by_cases hmem_g : .projLoans σ₀ τ₀ R₀ ∈ A_anc.projs
          · have hσ_eq : GAbsProj.projLoans σ₀ τ₀ R₀ = GAbsProj.projLoans σ τ' R' := by
              rw [hprojs] at hmem_g
              rcases List.mem_append.mp hmem_g with h1 | h2
              · rcases List.mem_append.mp h1 with hpre | hmid
                · exact False.elim (hq_not' (List.mem_append_left _ hpre))
                · exact List.mem_singleton.mp hmid
              · exact False.elim (hq_not' (List.mem_append_right _ h2))
            cases hσ_eq
            exact huniqLender B₂ (List.mem_of_find?_eq_some hB₂) (by rw [hB₂_eq]; exact hne₂)
              q hq₂_pre
          · exact hdiff ancId B_mid (ha ▸ hB_mid) A_anc hanc σ₀ τ₀ R₀ hq_mid hmem_g
              aid₂ B₂ hB₂ hne₂ q hq₂_pre
        · rw [lookupAbs?_updateAbsProjs_ne ha] at hB_g'
          rw [hB_g] at hB_g'; cases hB_g'
          exact hdiff aid B_mid hB_mid B_g' hB_g σ₀ τ₀ R₀ hq_mid hq_not' aid₂ B₂ hB₂ hne₂ q hq₂_pre

theorem releaseAbsProjsGen_noOtherLoansIn_self {tps : List TyParamDecl}
    {Ω_mid Ω_p : GState} {ps : List GAbsProj}
    (hr : ReleaseAbsProjsGen tps Ω_mid ps Ω_p)
    (huniqAll : ∀ aid, Ω_mid.UniqueAbsAt aid) :
    hr.noOtherLoansIn Ω_mid :=
  releaseAbsProjsGen_noOtherLoansIn_aux hr huniqAll
    (fun _ B hB => ⟨B, hB, fun _ hp => hp⟩)
    (fun _ _ hB₁ _ hB' _ _ _ h1 h2 => by
      rw [hB₁] at hB'; cases hB'; exact absurd h1 h2)

/-! ## Section 2: `ProjsSliceRel` & `lowerReleaseProjsAtAux_sound` -/

/-- State invariant connecting concrete state `Ω_c` during slice `curOpt` (after `doneRegs`, with
    remaining tail copies `remIds` of `A` and remaining wait IDs `remWaitsIds`) with intermediate
    `Ω_g` on `ReleaseAbsProjsGen tps Ω_mid ps Ω_p`. -/
def ProjsSliceRel (tps : List TyParamDecl) (θ : TySubst)
    (doneRegs : List LLBC.RegionVar) (curOpt : Option LLBC.RegionVar)
    (remIds remWaitsIds : List LLBCSharp.AbsId)
    (Ω_mid Ω_g Ω_p : GState) (Ω_c : LLBCSharp.State) : Prop :=
  (∀ q, Ω_c q = (substGStateFanout tps θ Ω_g) q) ∧
  (∀ x, Ω_c.UniqueAbsAt x) ∧
  (∀ aid, Ω_g.UniqueAbsAt aid) ∧
  (∀ B ∈ Ω_c.abs, B.absId ∈ remIds → B.hasNoActiveLoans = true) ∧
  List.map (fun B : LLBCSharp.RegionAbs =>
    { B with projs := [], waitsOn := B.waitsOn.filter (fun w => !remWaitsIds.contains w) })
    (Ω_c.abs.filter (fun B => !remIds.contains B.absId)) =
  List.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn })
    (substGStateFanout tps θ Ω_g).abs ∧
  (∀ aid B_g, Ω_g.lookupAbs? aid = some B_g → B_g.isErased tps θ = false →
    ∃ B_mid B_p, Ω_mid.lookupAbs? aid = some B_mid ∧ Ω_p.lookupAbs? aid = some B_p ∧
      (B_g.isFannedOut = false →
        ∃ B_c, Ω_c.findAbs? (fanoutAbsId B_g.absId 0) = some B_c ∧
          B_c.projs = fanoutMappedProjs false tps θ none B_g.projs) ∧
      (B_g.isFannedOut = true →
        ∀ p ∈ (B_g.fanoutRegions tps θ).zipIdx,
          ∃ B_c, Ω_c.findAbs? (fanoutAbsId B_g.absId p.2) = some B_c ∧
            B_c.projs =
              if curOpt = none ∨ curOpt = some p.1 then
                fanoutMappedProjs false tps θ (some p.1) B_g.projs
              else if p.1 ∈ doneRegs then
                fanoutMappedProjs false tps θ (some p.1) B_p.projs
              else
                fanoutMappedProjs false tps θ (some p.1) B_mid.projs))

private theorem state_findAbs?_updateAbsProjs_self {Ω : LLBCSharp.State}
    {aid : LLBCSharp.AbsId} {A : LLBCSharp.RegionAbs} {projs' : List LLBCSharp.AbsProj}
    (hfind : Ω.findAbs? aid = some A) :
    (Ω.updateAbsProjs aid projs').findAbs? aid = some { A with projs := projs' } := by
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsProjs] at hfind ⊢
  generalize hxs : Ω.abs = xs at hfind
  clear hxs
  induction xs with
  | nil => cases hfind
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons] at hfind ⊢
    have hid : (if B.absId == aid then { B with projs := projs' } else B).absId = B.absId := by
      split <;> rfl
    rw [hid]
    cases hbeq : B.absId == aid
    · simp only [hbeq] at hfind ⊢; exact ih hfind
    · simp only [hbeq, ↓reduceIte, Option.some.injEq] at hfind ⊢; subst hfind; rfl

private theorem state_findAbs?_updateAbsProjs_ne {Ω : LLBCSharp.State}
    {aid aid' : LLBCSharp.AbsId} {projs' : List LLBCSharp.AbsProj}
    (hne : aid' ≠ aid) :
    (Ω.updateAbsProjs aid projs').findAbs? aid' = Ω.findAbs? aid' := by
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsProjs]
  generalize hxs : Ω.abs = xs
  clear hxs
  induction xs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hid : (if B.absId == aid then { B with projs := projs' } else B).absId = B.absId := by
      split <;> rfl
    rw [hid]
    cases hbeq : B.absId == aid'
    · simp only [ih]
    · have hneB : B.absId ≠ aid := by rw [beq_iff_eq.mp hbeq]; exact hne
      simp only [beq_false_of_ne hneB, Bool.false_eq_true, ↓reduceIte]

private theorem state_findAbs?_eq_of_mask_mem {Ω_c : LLBCSharp.State}
    {remIds remWaitsIds : List LLBCSharp.AbsId} {abs_g : List LLBCSharp.RegionAbs}
    (hmask :
      List.map (fun B : LLBCSharp.RegionAbs =>
        { B with projs := [], waitsOn := B.waitsOn.filter (fun w => !remWaitsIds.contains w) })
        (Ω_c.abs.filter (fun B => !remIds.contains B.absId)) =
      List.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) abs_g)
    {B_c : LLBCSharp.RegionAbs} (hBc : B_c ∈ Ω_c.abs) (hnrem : B_c.absId ∉ remIds) :
    ∃ B_g ∈ abs_g, B_g.absId = B_c.absId := by
  have hmem_flt : B_c ∈ Ω_c.abs.filter (fun B => !remIds.contains B.absId) :=
    List.mem_filter.mpr ⟨hBc, by simp [hnrem]⟩
  have hmem_map : { B_c with projs := [], waitsOn := B_c.waitsOn.filter (fun w => !remWaitsIds.contains w) } ∈
      List.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) abs_g := by
    rw [← hmask]
    exact List.mem_map_of_mem hmem_flt
  rw [List.mem_map] at hmem_map
  rcases hmem_map with ⟨B_g, hBg, hEq⟩
  exact ⟨B_g, hBg, by have := congrArg LLBCSharp.RegionAbs.absId hEq; simpa using this⟩

private theorem mem_substGAbsListFanoutAux_regions_unpack
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} {B_base : LLBCSharp.RegionAbs}
    (hmem : B_base ∈ (substGStateFanout tps θ Ω).abs) :
    ∃ Bg ∈ Ω.abs, Bg.isErased tps θ = false ∧
      ((Bg.isFannedOut = false ∧ B_base.absId = fanoutAbsId Bg.absId 0) ∨
       (Bg.isFannedOut = true ∧ ∃ c' j, (c', j) ∈ (Bg.fanoutRegions tps θ).zipIdx ∧
         B_base.absId = fanoutAbsId Bg.absId j)) := by
  dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout] at hmem
  have hflat := (substGAbsListFanoutAux_perm_flatMap false (fun _ => 0) tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs).mem_iff.mp hmem
  rw [List.mem_flatMap] at hflat
  rcases hflat with ⟨Bg, hBg, hIn⟩
  by_cases hger : Bg.isErased tps θ = true
  · simp [substGRegionAbsFanout?, hger] at hIn
  · have hgner : Bg.isErased tps θ = false := Bool.eq_false_iff.mpr hger
    by_cases hgf : Bg.isFannedOut = true
    · simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte, hgf,
        List.mem_map] at hIn
      rcases hIn with ⟨⟨c', j⟩, hzip, rfl⟩
      exact ⟨Bg, hBg, hgner, Or.inr ⟨hgf, c', j, hzip, rfl⟩⟩
    · have hgnf : Bg.isFannedOut = false := Bool.eq_false_iff.mpr hgf
      simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte, hgnf,
        List.mem_singleton] at hIn
      subst hIn
      exact ⟨Bg, hBg, hgner, Or.inl ⟨hgnf, rfl⟩⟩

private theorem fanoutMappedProjs_false_eq (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) :
    fanoutMappedProjs false tps θ cOpt projs =
      projs.filterMap (match cOpt with | some c => substGAbsProjAt? tps θ c | none => substGAbsProjDedup? tps θ) := by
  dsimp only [fanoutMappedProjs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem releaseProjs_step_core
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω_mid Ω_g Ω_p : GState} {Ω_c : LLBCSharp.State}
    {remIds remWaitsIds : List LLBCSharp.AbsId}
    {doneRegs : List LLBC.RegionVar} {curOpt : Option LLBC.RegionVar}
    (hrel : ProjsSliceRel tps θ doneRegs curOpt remIds remWaitsIds Ω_mid Ω_g Ω_p Ω_c)
    (hsub_mid : ∀ B ∈ Ω_mid.abs, ∀ B' ∈ Ω_g.abs, B.absId = B'.absId →
      ∀ p ∈ B'.projs, p ∈ B.projs)
    {σ : LLBCSharp.SymId} {τ τ' : GTy} {R R' : List LLBC.RegionVar}
    {ps_rest : List GAbsProj} {ancId : LLBCSharp.AbsId}
    {A_anc : GRegionAbs} {pre suf : List GAbsProj}
    (hno_mid_cur : ∀ aid_mid B_mid, Ω_mid.lookupAbs? aid_mid = some B_mid →
      aid_mid ≠ ancId → ∀ τq Rq, .projLoans σ τq Rq ∉ B_mid.projs)
    (hanc : Ω_g.lookupAbs? ancId = some A_anc)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoansGen = true ∧ p.containsSym σ = true))
    (_hty : τ = τ') (_hregs : R = R') (hnr : τ.noRawPtrRegionsStrictGen tps = true)
    (hrest_gen : ReleaseAbsProjsGen tps (Ω_g.updateAbsProjs ancId (pre ++ suf)) ps_rest Ω_p)
    {R_c : List LLBC.RegionVar} {ancId_c : LLBCSharp.AbsId} {Ac_anc : LLBCSharp.RegionAbs}
    {pre_c suf_c : List LLBCSharp.AbsProj}
    (hanc_info : (A_anc.isFannedOut = false ∧ ancId_c = fanoutAbsId ancId 0) ∨
      (A_anc.isFannedOut = true ∧ ∃ c ∈ A_anc.fanoutRegions tps θ,
        ancId_c = fanoutAbsId ancId ((A_anc.fanoutRegions tps θ).idxOf c) ∧ R_c = [c]))
    (hanc_c : Ω_c.findAbs? ancId_c = some Ac_anc)
    (hAc_projs : Ac_anc.projs = pre_c ++ [.projLoans σ (substGTySym θ τ) R_c] ++ suf_c)
    (hpre_suf_sub : ∀ p ∈ pre_c ++ suf_c, ∃ pg ∈ pre ++ suf,
      (∃ c, substGAbsProjAt? tps θ c pg = some p) ∨ substGAbsProjDedup? tps θ pg = some p)
    {links : List LLBCSharp.ProjReleaseLink} {Ω_out : LLBCSharp.State}
    {ps_c : List LLBCSharp.AbsProj}
    (hrest_I : LLBCSharp.ReleaseAbsProjsI (Ω_c.updateAbsProjs ancId_c (pre_c ++ suf_c))
      ps_c Ω_out links)
    {p_c : LLBCSharp.AbsProj} (hpc : p_c = .projBorrows σ (substGTySym θ τ) R_c) :
    LLBCSharp.ReleaseAbsProjsI Ω_c (p_c :: ps_c) Ω_out
      (match LLBCSharp.giveBackDataTy? R_c (substGTySym θ τ), Ω_c.findAbs? ancId_c with
       | some dty, some Ac =>
         { ancId := ancId_c
           inSlotsBefore := Ac.inSlotData
           inSlotsAfter := ({ Ac with projs := pre_c ++ suf_c }).inSlotData
           ancSlot := .symProj σ R_c
           dty := dty
           childSlot := .symProj σ R_c } :: links
       | _, _ => links) := by
  have hanc_eq : A_anc.absId = ancId :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == ancId) hanc)
  have huniqSlot_c : ∀ p ∈ pre_c ++ suf_c, ¬ (p.isProjLoans = true ∧ p.symId = σ ∧ p.regions = R_c) := by
    intro p hp ⟨hpl, hsym, _⟩
    rcases hpre_suf_sub p hp with ⟨pg, hpg, ⟨c, hsub⟩ | hsub⟩
    · obtain ⟨hgen, _, _, _, rfl, rfl, hcs⟩ := substGAbsProjAt?_isProjLoans hsub hpl
      simp only [LLBCSharp.AbsProj.symId] at hsym; subst hsym
      exact huniqSlot _ hpg ⟨hgen, hcs⟩
    · obtain ⟨hgen, _, _, _, rfl, rfl, hcs⟩ := substGAbsProjDedup?_isProjLoans hsub hpl
      simp only [LLBCSharp.AbsProj.symId] at hsym; subst hsym
      exact huniqSlot _ hpg ⟨hgen, hcs⟩
  have huniqLender_c : ∀ B ∈ Ω_c.abs, B.absId ≠ ancId_c → ∀ p ∈ B.projs,
      ¬ (p.isProjLoans = true ∧ p.symId = σ ∧ p.regions = R_c) := by
    intro B hB hne_anc p hp ⟨hpl, hsym, hreg⟩
    by_cases hremB : B.absId ∈ remIds
    · have hnoL := hrel.2.2.2.1 B hB hremB
      simp only [LLBCSharp.RegionAbs.hasNoActiveLoans, LLBCSharp.RegionAbs.hasNoLoans,
        Bool.and_eq_true, List.all_eq_true] at hnoL
      have := hnoL.2 p hp
      cases p with
      | projLoans _ _ _ => simp [LLBCSharp.AbsProj.isActiveProj] at this
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [LLBCSharp.AbsProj.isProjLoans] at hpl
    · obtain ⟨B_base, hB_base, hBid_eq⟩ := state_findAbs?_eq_of_mask_mem hrel.2.2.2.2.1 hB hremB
      obtain ⟨Bg, hBg, hgner, hB_kind⟩ := mem_substGAbsListFanoutAux_regions_unpack hB_base
      have hBg_lu : Ω_g.lookupAbs? Bg.absId = some Bg :=
        gstate_lookupAbs?_eq_some_of_mem (hrel.2.2.1 Bg.absId) hBg rfl
      obtain ⟨B_mid, B_p, hB_mid, hB_p, hnf_s, hf_s⟩ := hrel.2.2.2.2.2 Bg.absId Bg hBg_lu hgner
      have hB_find : Ω_c.findAbs? B.absId = some B :=
        state_findAbs?_eq_some_of_mem_reorg (hrel.2.1 B.absId) hB rfl
      rw [← hBid_eq] at hB_find
      by_cases hBg_anc : Bg.absId = ancId
      · have hBg_eq : Bg = A_anc := gstate_uniqueAbsAt_eq hanc (hrel.2.2.1 ancId) Bg hBg hBg_anc
        rw [hBg_eq] at hB_kind hBg_anc
        rcases hB_kind with ⟨hbnf, hbid⟩ | ⟨hbf, c', j, hzip, hbid⟩
        · rcases hanc_info with ⟨_, heq⟩ | ⟨hft, _⟩
          · exact hne_anc (hBid_eq.symm.trans (hbid.trans (by rw [hBg_anc, heq])))
          · rw [hbnf] at hft; cases hft
        · rcases hanc_info with ⟨hfnf, _⟩ | ⟨_, c, hc, heq, hRc⟩
          · rw [hbf] at hfnf; cases hfnf
          · obtain ⟨Bc, hBc_find, hBc_projs⟩ := hf_s (by rw [hBg_eq]; exact hbf) (c', j) (by rw [hBg_eq]; exact hzip)
            rw [hBg_eq] at hBc_find
            rw [← hbid, hB_find] at hBc_find
            cases hBc_find
            have hp_sub : ∃ qg, substGAbsProjAt? tps θ c' qg = some p := by
              rw [hBc_projs] at hp
              by_cases hc1 : curOpt = none ∨ curOpt = some c'
              · simp only [hc1, ↓reduceIte, fanoutMappedProjs_false_eq] at hp
                rw [List.mem_filterMap] at hp; rcases hp with ⟨qg, _, hq⟩; exact ⟨qg, hq⟩
              · simp only [hc1, ↓reduceIte] at hp
                by_cases hc2 : c' ∈ doneRegs
                · simp only [hc2, ↓reduceIte, fanoutMappedProjs_false_eq] at hp
                  rw [List.mem_filterMap] at hp; rcases hp with ⟨qg, _, hq⟩; exact ⟨qg, hq⟩
                · simp only [hc2, ↓reduceIte, fanoutMappedProjs_false_eq] at hp
                  rw [List.mem_filterMap] at hp; rcases hp with ⟨qg, _, hq⟩; exact ⟨qg, hq⟩
            rcases hp_sub with ⟨qg, hqg⟩
            have hreg' : p.regions = [c'] := substGAbsProjAt?_regions hqg
            rw [hreg, hRc] at hreg'
            have hc_eq : c' = c := by cases hreg'; rfl
            subst hc_eq
            have hj_eq : j = (GRegionAbs.fanoutRegions tps θ A_anc).idxOf c' := by
              simpa using eq_idxOf_of_mem_zipIdx_eq (fanoutRegions_nodup_of_isFannedOut hval hbf) hzip
            have hbid_eq : B.absId = ancId_c := by
              rw [← hBid_eq, hbid, hBg_anc, hj_eq]; exact heq.symm
            exact hne_anc hbid_eq
      · have hB_mid_eq : B_mid.absId = Bg.absId :=
          beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == Bg.absId) hB_mid)
        have hB_in_mid : ∃ τq Rq, .projLoans σ τq Rq ∈ B_mid.projs := by
          rcases hB_kind with ⟨hbnf, hbid⟩ | ⟨hbf, c', j, hzip, hbid⟩
          · obtain ⟨Bc, hBc_find, hBc_projs⟩ := hnf_s hbnf
            rw [← hbid, hB_find] at hBc_find
            cases hBc_find
            rw [hBc_projs, fanoutMappedProjs_false_eq, List.mem_filterMap] at hp
            rcases hp with ⟨qg, hqg_mem, hqg_sub⟩
            obtain ⟨_, σg, τg, Rg, rfl, hpc_eq, _⟩ := substGAbsProjDedup?_isProjLoans hqg_sub hpl
            rw [hpc_eq] at hsym; simp only [LLBCSharp.AbsProj.symId] at hsym; subst hsym
            exact ⟨τg, Rg, hsub_mid B_mid (List.mem_of_find?_eq_some hB_mid) Bg hBg hB_mid_eq _ hqg_mem⟩
          · obtain ⟨Bc, hBc_find, hBc_projs⟩ := hf_s hbf (c', j) hzip
            rw [← hbid, hB_find] at hBc_find
            cases hBc_find
            have hmem_Bg : ∃ qg ∈ B_mid.projs, substGAbsProjAt? tps θ c' qg = some p := by
              rw [hBc_projs] at hp
              by_cases hc1 : curOpt = none ∨ curOpt = some c'
              · simp only [hc1, ↓reduceIte, fanoutMappedProjs_false_eq] at hp
                rw [List.mem_filterMap] at hp
                rcases hp with ⟨qg, hqg_mem, hqg_sub⟩
                exact ⟨qg, hsub_mid B_mid (List.mem_of_find?_eq_some hB_mid) Bg hBg hB_mid_eq _ hqg_mem, hqg_sub⟩
              · simp only [hc1, ↓reduceIte] at hp
                by_cases hc2 : c' ∈ doneRegs
                · simp only [hc2, ↓reduceIte, fanoutMappedProjs_false_eq] at hp
                  rw [List.mem_filterMap] at hp
                  rcases hp with ⟨qg, hqg_mem, hqg_sub⟩
                  have hBg_next : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? Bg.absId = some Bg := by
                    rw [lookupAbs?_updateAbsProjs_ne hBg_anc]; exact hBg_lu
                  have hsub1 := releaseAbsProjsGen_proj_subset hrest_gen hBg_next hB_p qg hqg_mem
                  exact ⟨qg, hsub_mid B_mid (List.mem_of_find?_eq_some hB_mid) Bg hBg hB_mid_eq _ hsub1, hqg_sub⟩
                · simp only [hc2, ↓reduceIte, fanoutMappedProjs_false_eq] at hp
                  rw [List.mem_filterMap] at hp
                  rcases hp with ⟨qg, hqg_mem, hqg_sub⟩
                  exact ⟨qg, hqg_mem, hqg_sub⟩
            rcases hmem_Bg with ⟨qg, hqg_mem, hqg_sub⟩
            obtain ⟨_, σg, τg, Rg, rfl, hpc_eq, _⟩ := substGAbsProjAt?_isProjLoans hqg_sub hpl
            rw [hpc_eq] at hsym; simp only [LLBCSharp.AbsProj.symId] at hsym; subst hsym
            exact ⟨τg, Rg, hqg_mem⟩
        rcases hB_in_mid with ⟨τq, Rq, hq_mem⟩
        exact hno_mid_cur Bg.absId B_mid hB_mid hBg_anc τq Rq hq_mem
  have hmask_c : LLBCSharp.projMaskMatch (substGTySym θ τ) R_c (substGTySym θ τ) R_c = true :=
    LLBCSharp.projMaskMatch_refl _ _
  have hnr_c : (substGTySym θ τ).noRawPtrRegions = true :=
    substGTySym_noRawPtrRegions_of_strictGen_multi hval _ hnr
  rw [hpc, hanc_c]
  cases hd : LLBCSharp.giveBackDataTy? R_c (substGTySym θ τ) with
  | none =>
    exact LLBCSharp.ReleaseAbsProjsI.projBorrowsEmpty hanc_c (hrel.2.1 ancId_c) hAc_projs
      huniqSlot_c huniqLender_c hmask_c hnr_c hd hd hrest_I
  | some dty =>
    exact LLBCSharp.ReleaseAbsProjsI.projBorrows hanc_c (hrel.2.1 ancId_c) hAc_projs
      huniqSlot_c huniqLender_c hmask_c hnr_c hd hd hrest_I

private theorem projsSliceRel_step_upd
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω_mid Ω_g Ω_p : GState} {Ω_c : LLBCSharp.State}
    {A_id : LLBCSharp.AbsId} {remIds remWaitsIds : List LLBCSharp.AbsId}
    (hrem_sub : ∀ id ∈ remIds, ∃ j, id = fanoutAbsId A_id j)
    (hA_fresh : Ω_g.lookupAbs? A_id = none)
    {doneRegs : List LLBC.RegionVar} {curOpt : Option LLBC.RegionVar}
    (hrel : ProjsSliceRel tps θ doneRegs curOpt remIds remWaitsIds Ω_mid Ω_g Ω_p Ω_c)
    {σ : LLBCSharp.SymId} {τ τ' : GTy} {R R' : List LLBC.RegionVar}
    {ancId : LLBCSharp.AbsId} {A_anc : GRegionAbs} {pre suf : List GAbsProj}
    (hanc : Ω_g.lookupAbs? ancId = some A_anc)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (_hty : τ = τ') (hregs : R = R')
    {ancId_c : LLBCSharp.AbsId} {Ac_anc : LLBCSharp.RegionAbs}
    {pre_c suf_c : List LLBCSharp.AbsProj}
    (hanc_c : Ω_c.findAbs? ancId_c = some Ac_anc)
    (hanc_info : (A_anc.isFannedOut = false ∧ ancId_c = fanoutAbsId ancId 0 ∧
        pre_c ++ suf_c = fanoutMappedProjs false tps θ none (pre ++ suf)) ∨
      (A_anc.isFannedOut = true ∧ ∃ c_anc ∈ A_anc.fanoutRegions tps θ,
        ancId_c = fanoutAbsId ancId ((A_anc.fanoutRegions tps θ).idxOf c_anc) ∧
        (curOpt = none ∨ curOpt = some c_anc) ∧
        (curOpt = none → (R.flatMap (mapRegionDedup tps θ)).eraseDups = [c_anc]) ∧
        pre_c ++ suf_c = fanoutMappedProjs false tps θ (some c_anc) (pre ++ suf))) :
    ProjsSliceRel tps θ doneRegs curOpt remIds remWaitsIds Ω_mid
      (Ω_g.updateAbsProjs ancId (pre ++ suf)) Ω_p
      (Ω_c.updateAbsProjs ancId_c (pre_c ++ suf_c)) := by
  have hne_A : ancId ≠ A_id := fun heq => by rw [heq, hA_fresh] at hanc; cases hanc
  have hnot_rem : ancId_c ∉ remIds := by
    intro hmem
    obtain ⟨j, hj⟩ := hrem_sub ancId_c hmem
    rcases hanc_info with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩
    · exact hne_A (fanoutAbsId_inj (heq.symm.trans hj)).1
    · exact hne_A (fanoutAbsId_inj (heq.symm.trans hj)).1
  have hanc_eq : A_anc.absId = ancId :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == ancId) hanc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q; exact hrel.1 q
  · intro x; exact state_uniqueAbsAt_updateAbsProjs (hrel.2.1 x)
  · intro aid; exact uniqueAbsAt_updateAbsProjs (hrel.2.2.1 aid) _
  · intro B hB hBrem
    dsimp only [LLBCSharp.State.updateAbsProjs] at hB
    rw [List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    by_cases hbeq : (B₀.absId == ancId_c) = true
    · exfalso; exact hnot_rem (beq_iff_eq.mp hbeq ▸ (by simpa [hbeq] using hBrem))
    · have hBrem₀ : B₀.absId ∈ remIds := by simpa [hbeq] using hBrem
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact hrel.2.2.2.1 B₀ hB₀ hBrem₀
  · have hflt : (Ω_c.updateAbsProjs ancId_c (pre_c ++ suf_c)).abs.filter (fun B => !remIds.contains B.absId) =
        (Ω_c.abs.filter (fun B => !remIds.contains B.absId)).map
          (fun B => if B.absId == ancId_c then { B with projs := pre_c ++ suf_c } else B) := by
      dsimp only [LLBCSharp.State.updateAbsProjs]
      clear hanc hanc_c hanc_info hrel hnot_rem
      induction Ω_c.abs with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.map_cons, List.filter_cons]
        have hid : (if B.absId == ancId_c then { B with projs := pre_c ++ suf_c } else B).absId = B.absId := by
          split <;> rfl
        rw [hid]
        cases hrem : !remIds.contains B.absId
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) ih
    rw [hflt, List.map_map, substGStateFanout_updateAbsProjs_mask_eq, ← hrel.2.2.2.2.1]
    apply List.map_congr_left
    intro B _; dsimp only [Function.comp_def]; split <;> rfl
  · intro aid B_g' hBg' hner'
    by_cases ha : aid = ancId
    · rw [ha] at hBg' ⊢
      rw [lookupAbs?_updateAbsProjs_self hanc] at hBg'
      cases hBg'
      have hner_anc : A_anc.isErased tps θ = false := hner'
      obtain ⟨B_mid, B_p, hB_mid, hB_p, hnf_s, hf_s⟩ := hrel.2.2.2.2.2 ancId A_anc hanc hner_anc
      refine ⟨B_mid, B_p, hB_mid, hB_p, ?_, ?_⟩
      · intro hnf
        have hnf' : A_anc.isFannedOut = false := hnf
        rcases hanc_info with ⟨_, h_id, hps⟩ | ⟨hft, _⟩
        · subst h_id
          obtain ⟨Bc, hBc, _⟩ := hnf_s hnf'
          refine ⟨{ Bc with projs := pre_c ++ suf_c }, ?_, ?_⟩
          · dsimp only; rw [hanc_eq] at hBc ⊢
            exact state_findAbs?_updateAbsProjs_self hBc
          · exact hps
        · rw [hnf'] at hft; cases hft
      · intro hf ⟨c', j⟩ hzip
        have hf' : A_anc.isFannedOut = true := hf
        have hzip' : (c', j) ∈ (A_anc.fanoutRegions tps θ).zipIdx := hzip
        rcases hanc_info with ⟨hfnf, _⟩ | ⟨_, c_anc, hc_anc, h_id, hc_cur, hR_eq, hps⟩
        · rw [hf'] at hfnf; cases hfnf
        · obtain ⟨Bc, hBc, hBc_projs⟩ := hf_s hf' (c', j) hzip'
          by_cases hc_eq : c' = c_anc
          · subst hc_eq
            have hj_eq : j = (A_anc.fanoutRegions tps θ).idxOf c' := by
              simpa using eq_idxOf_of_mem_zipIdx_eq (fanoutRegions_nodup_of_isFannedOut hval hf') hzip'
            dsimp only; rw [hj_eq, hanc_eq]
            refine ⟨{ Bc with projs := pre_c ++ suf_c }, ?_, ?_⟩
            · rw [hanc_eq, hj_eq] at hBc; rw [h_id]; exact state_findAbs?_updateAbsProjs_self hBc
            · simp [hc_cur, hps]
          · have hj_ne : fanoutAbsId A_anc.absId j ≠ ancId_c := by
              intro heq; rw [hanc_eq, h_id] at heq
              have hj_inj := (fanoutAbsId_inj heq).2
              have hj_eq : j = (A_anc.fanoutRegions tps θ).idxOf c' := by
                simpa using eq_idxOf_of_mem_zipIdx_eq (fanoutRegions_nodup_of_isFannedOut hval hf') hzip'
              have hmem_idx := idxOf_zipIdx_mem (A_anc.fanoutRegions tps θ) 0 hc_anc
              have hc'_get := (mem_zipIdx_reorg (A_anc.fanoutRegions tps θ) 0 c' j hzip').2.2
              have hca_get := (mem_zipIdx_reorg (A_anc.fanoutRegions tps θ) 0 c_anc
                ((A_anc.fanoutRegions tps θ).idxOf c_anc) (by simpa using hmem_idx)).2.2
              rw [hj_inj] at hc'_get; rw [hca_get] at hc'_get
              exact hc_eq (Option.some.inj hc'_get.symm)
            refine ⟨Bc, by dsimp only; rw [state_findAbs?_updateAbsProjs_ne hj_ne]; exact hBc, ?_⟩
            rw [hBc_projs]
            rcases hc_cur with hnone | hsome
            · subst hnone
              have hnone_at : substGAbsProjAt? tps θ c' (.projLoans σ τ' R') = none := by
                have hR : (R'.flatMap (mapRegionDedup tps θ)).eraseDups = [c_anc] := by rw [← hregs]; exact hR_eq rfl
                have hnot : (R'.flatMap (mapRegion tps θ)).contains c' = false := by
                  rw [← flatMap_mapRegionDedup_eraseDups_contains, hR]
                  exact Bool.eq_false_iff.mpr (fun h => hc_eq (List.mem_singleton.mp (List.contains_iff_mem.mp h)))
                dsimp only [substGAbsProjAt?]
                rw [hnot]; simp
              simp only [true_or, ↓reduceIte, fanoutMappedProjs_false_eq]
              rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
                List.filterMap_nil, hnone_at]
              dsimp only; rw [List.append_nil, ← List.filterMap_append]
            · rw [hsome]
              have hne1 : ¬ (some c_anc = none ∨ some c_anc = some c') := by
                intro h; rcases h with h | h
                · cases h
                · exact hc_eq (Option.some.inj h).symm
              simp only [hne1, ↓reduceIte]
    · rw [lookupAbs?_updateAbsProjs_ne ha] at hBg'
      obtain ⟨B_mid, B_p, hB_mid, hB_p, hnf_s, hf_s⟩ := hrel.2.2.2.2.2 aid B_g' hBg' hner'
      have hBg_eq : B_g'.absId = aid :=
        beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hBg')
      refine ⟨B_mid, B_p, hB_mid, hB_p, ?_, ?_⟩
      · intro hnf
        obtain ⟨Bc, hBc, hBc_projs⟩ := hnf_s hnf
        have hne_c : fanoutAbsId B_g'.absId 0 ≠ ancId_c := by
          rcases hanc_info with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩
          · rw [heq]; exact fanoutAbsId_ne_of_fst_ne (by rw [hBg_eq]; exact ha)
          · rw [heq]; exact fanoutAbsId_ne_of_fst_ne (by rw [hBg_eq]; exact ha)
        exact ⟨Bc, by rw [state_findAbs?_updateAbsProjs_ne hne_c]; exact hBc, hBc_projs⟩
      · intro hf p hp
        obtain ⟨Bc, hBc, hBc_projs⟩ := hf_s hf p hp
        have hne_c : fanoutAbsId B_g'.absId p.2 ≠ ancId_c := by
          rcases hanc_info with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩
          · rw [heq]; exact fanoutAbsId_ne_of_fst_ne (by rw [hBg_eq]; exact ha)
          · rw [heq]; exact fanoutAbsId_ne_of_fst_ne (by rw [hBg_eq]; exact ha)
        exact ⟨Bc, by rw [state_findAbs?_updateAbsProjs_ne hne_c]; exact hBc, hBc_projs⟩

private theorem projsSliceRel_step_noop
    {tps : List TyParamDecl} {θ : TySubst}
    {A_isFannedOut : Bool} {A_fanoutRegs : List LLBC.RegionVar}
    {doneRegs : List LLBC.RegionVar} {curOpt : Option LLBC.RegionVar}
    (hcur : (A_isFannedOut = false ∧ curOpt = none ∧ doneRegs = []) ∨
      (A_isFannedOut = true ∧ ∃ c ∈ A_fanoutRegs, curOpt = some c ∧ c ∉ doneRegs))
    {remIds remWaitsIds : List LLBCSharp.AbsId}
    {Ω_mid Ω_g Ω_p : GState} {Ω_c : LLBCSharp.State}
    (hrel : ProjsSliceRel tps θ doneRegs curOpt remIds remWaitsIds Ω_mid Ω_g Ω_p Ω_c)
    {σ : LLBCSharp.SymId} {τ τ' : GTy} {R R' : List LLBC.RegionVar}
    {ancId : LLBCSharp.AbsId} {A_anc : GRegionAbs} {pre suf : List GAbsProj}
    (hanc : Ω_g.lookupAbs? ancId = some A_anc)
    (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
    (hty : τ = τ') (hregs : R = R')
    (hv1 : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).all (fun c => A_fanoutRegs.contains c) = true)
    (hv2221 : A_isFannedOut = true → A_anc.isFannedOut = true ∨ A_fanoutRegs.length ≤ 1)
    (hv22221 : A_isFannedOut ≠ A_anc.isFannedOut →
      ∀ c ∈ (R.flatMap (mapRegionDedup tps θ)).eraseDups, (substGTySym θ τ).containsRegion c = true)
    (hno_hit : (match curOpt with
      | none => !((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty
      | some c => ((R.flatMap (mapRegionDedup tps θ)).eraseDups).contains c && (substGTySym θ τ).containsRegion c) = false) :
    ProjsSliceRel tps θ doneRegs curOpt remIds remWaitsIds Ω_mid
      (Ω_g.updateAbsProjs ancId (pre ++ suf)) Ω_p Ω_c := by
  have hanc_eq : A_anc.absId = ancId :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == ancId) hanc)
  refine ⟨?_, hrel.2.1, ?_, hrel.2.2.2.1, ?_, ?_⟩
  · intro q; exact hrel.1 q
  · intro aid; exact uniqueAbsAt_updateAbsProjs (hrel.2.2.1 aid) _
  · rw [hrel.2.2.2.2.1, substGStateFanout_updateAbsProjs_mask_eq]
  · intro aid B_g' hBg' hner'
    by_cases ha : aid = ancId
    · rw [ha] at hBg' ⊢
      rw [lookupAbs?_updateAbsProjs_self hanc] at hBg'
      cases hBg'
      obtain ⟨B_mid, B_p, hB_mid, hB_p, hnf_s, hf_s⟩ := hrel.2.2.2.2.2 ancId A_anc hanc hner'
      refine ⟨B_mid, B_p, hB_mid, hB_p, ?_, ?_⟩
      · intro hnf
        have hnf' : A_anc.isFannedOut = false := hnf
        obtain ⟨Bc, hBc, hBc_projs⟩ := hnf_s hnf'
        refine ⟨Bc, hBc, ?_⟩
        rw [hBc_projs]
        have hR_emp : ((R'.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
          rw [← hregs]
          rcases hcur with ⟨_, rfl, _⟩ | ⟨rfl, c, hc_in, rfl, _⟩
          · simpa using hno_hit
          · by_cases hne : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true
            · exact hne
            · exfalso
              have hle1 : A_fanoutRegs.length ≤ 1 := by
                rcases hv2221 rfl with hft | hle
                · rw [hnf'] at hft; cases hft
                · exact hle
              cases hregs_case : A_fanoutRegs with
              | nil => rw [hregs_case] at hc_in; cases hc_in
              | cons c₀ rest =>
                have hrest_nil : rest = [] := by
                  rw [hregs_case, List.length_cons] at hle1; cases rest <;> simp_all
                subst hrest_nil
                have hc_eq : c = c₀ := List.mem_singleton.mp (hregs_case ▸ hc_in)
                subst hc_eq
                have hne_nil : (R.flatMap (mapRegionDedup tps θ)).eraseDups ≠ [] := fun he => by simp [he] at hne
                obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil _ hne_nil
                have hr₀_in := List.contains_iff_mem.mp (List.all_eq_true.mp hv1 r₀ hr₀)
                have hr₀_eq : r₀ = c := List.mem_singleton.mp (hregs_case ▸ hr₀_in)
                subst hr₀_eq
                have hcont := hv22221 (by simp [hnf']) r₀ hr₀
                have hmem_c : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).contains r₀ = true := List.contains_iff_mem.mpr hr₀
                simp only [hmem_c, hcont, Bool.and_self] at hno_hit
                cases hno_hit
        have hnone_sub : substGAbsProjDedup? tps θ (.projLoans σ τ' R') = none := by
          simp [substGAbsProjDedup?, hR_emp]
        simp only [fanoutMappedProjs_false_eq]
        rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, hnone_sub]
        dsimp only; rw [List.append_nil, ← List.filterMap_append]
      · intro hf ⟨c', j⟩ hzip
        have hf' : A_anc.isFannedOut = true := hf
        have hzip' : (c', j) ∈ (A_anc.fanoutRegions tps θ).zipIdx := hzip
        obtain ⟨Bc, hBc, hBc_projs⟩ := hf_s hf' (c', j) hzip'
        refine ⟨Bc, hBc, ?_⟩
        rw [hBc_projs]
        by_cases hc1 : curOpt = none ∨ curOpt = some c'
        · simp only [hc1, ↓reduceIte, fanoutMappedProjs_false_eq]
          have hnone_at : substGAbsProjAt? tps θ c' (.projLoans σ τ' R') = none := by
            rw [← hregs, ← hty]
            rcases hc1 with rfl | rfl
            · have hR_nil : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
                simpa using hno_hit
              have hR_raw : (R.flatMap (mapRegion tps θ)).isEmpty = true := by
                rw [← flatMap_mapRegionDedup_eraseDups_isEmpty]; exact hR_nil
              have hR_nil' : R.flatMap (mapRegion tps θ) = [] := by
                cases h : R.flatMap (mapRegion tps θ) with
                | nil => rfl
                | cons _ _ => rw [h] at hR_raw; cases hR_raw
              simp only [substGAbsProjAt?, hR_nil', List.contains_nil, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.and_eq_false_iff, flatMap_mapRegionDedup_eraseDups_contains] at hno_hit
              rcases hno_hit with h1 | h2
              · simp only [substGAbsProjAt?, h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              · simp only [substGAbsProjAt?, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
            List.filterMap_nil, hnone_at]
          dsimp only; rw [List.append_nil, ← List.filterMap_append]
        · simp only [hc1, ↓reduceIte]
    · rw [lookupAbs?_updateAbsProjs_ne ha] at hBg'
      exact hrel.2.2.2.2.2 aid B_g' hBg' hner'

theorem lowerReleaseProjsAtAux_sound
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {A_id : LLBCSharp.AbsId} {A_isFannedOut : Bool} {A_fanoutRegs : List LLBC.RegionVar}
    {doneRegs : List LLBC.RegionVar} {curOpt : Option LLBC.RegionVar}
    (hcur : (A_isFannedOut = false ∧ curOpt = none ∧ doneRegs = []) ∨
      (A_isFannedOut = true ∧ ∃ c ∈ A_fanoutRegs, curOpt = some c ∧ c ∉ doneRegs))
    {remIds remWaitsIds : List LLBCSharp.AbsId}
    (hrem_sub : ∀ id ∈ remIds, ∃ j, id = fanoutAbsId A_id j)
    {Ω_mid Ω_p : GState} (_hA_fresh : Ω_mid.lookupAbs? A_id = none) :
    ∀ {Ω_g : GState} {ps : List GAbsProj} {Ω_c : LLBCSharp.State}
      (hr : ReleaseAbsProjsGen tps Ω_g ps Ω_p),
      hr.validFanout A_isFannedOut A_fanoutRegs tps θ →
      Ω_g.lookupAbs? A_id = none →
      (∀ B ∈ Ω_mid.abs, ∀ B' ∈ Ω_g.abs, B.absId = B'.absId →
        ∀ p ∈ B'.projs, p ∈ B.projs) →
      hr.noOtherLoansIn Ω_mid →
      ProjsSliceRel tps θ doneRegs curOpt remIds remWaitsIds Ω_mid Ω_g Ω_p Ω_c →
      let (links, Ω_out) := lowerReleaseProjsAtAux tps θ curOpt Ω_c hr
      LLBCSharp.ReleaseAbsProjsI Ω_c
        (fanoutMappedProjs false tps θ curOpt ps) Ω_out links ∧
      ProjsSliceRel tps θ doneRegs curOpt remIds remWaitsIds Ω_mid Ω_p Ω_p Ω_out := by
  intro Ω_g ps Ω_c hr hv hA_g hsub_mid hno_mid hrel
  induction hr generalizing Ω_c with
  | nil _ =>
    dsimp only [lowerReleaseProjsAtAux, fanoutMappedProjs, List.filterMap_nil]
    exact ⟨.nil _, hrel⟩
  | @projBorrows Ω_g _ σ τ τ' R R' ps_rest ancId A_anc pre suf
      hanc huniq hprojs huniqSlot _ hty hregs hnr _ hrest ih =>
    dsimp only [lowerReleaseProjsAtAux, fanoutMappedProjs]
    have hanc_eq : A_anc.absId = ancId :=
      beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == ancId) hanc)
    have hA_next : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? A_id = none := by
      have hne : A_id ≠ ancId := fun heq => by rw [← heq] at hanc; rw [hA_g] at hanc; cases hanc
      rw [lookupAbs?_updateAbsProjs_ne hne]; exact hA_g
    have hsub_next : ∀ B ∈ Ω_mid.abs, ∀ B' ∈ (Ω_g.updateAbsProjs ancId (pre ++ suf)).abs,
        B.absId = B'.absId → ∀ p ∈ B'.projs, p ∈ B.projs := by
      intro B hB B' hB' heq p hp
      dsimp only [GState.updateAbsProjs] at hB'
      rw [List.mem_map] at hB'
      rcases hB' with ⟨Bg, hBg, rfl⟩
      by_cases hba : (Bg.absId == ancId) = true
      · simp only [hba, ↓reduceIte] at heq hp
        have hBg_eq : Bg = A_anc := gstate_uniqueAbsAt_eq hanc huniq Bg hBg (beq_iff_eq.mp hba)
        refine hsub_mid B hB A_anc (List.mem_of_find?_eq_some hanc) (hBg_eq ▸ heq) p ?_
        rw [hprojs]
        rcases List.mem_append.mp hp with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ h2
      · simp only [hba, Bool.false_eq_true, ↓reduceIte] at heq hp
        exact hsub_mid B hB Bg hBg heq p hp
    have hno_cur := hno_mid.1
    have hno_next := hno_mid.2
    let R_all := (R.flatMap (mapRegionDedup tps θ)).eraseDups
    let τ_c := substGTySym θ τ
    cases curOpt with
    | some c =>
      by_cases hhit : (R_all.contains c && τ_c.containsRegion c) = true
      · have hhit_raw : (((R.flatMap (mapRegionDedup tps θ)).eraseDups).contains c &&
            (substGTySym θ τ).containsRegion c) = true := hhit
        simp only [hhit_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Bool.and_eq_true] at hhit
        have hc_R : c ∈ R_all := List.contains_iff_mem.mp hhit.1
        have hR_ne : ¬ R_all.isEmpty := by
          intro hEmp
          have hnil : R_all = [] := by cases hR : R_all <;> simp_all
          rw [hnil] at hc_R; cases hc_R
        have ⟨hanc_ner, hanc_regs⟩ := hv.2.1 hR_ne
        obtain ⟨B_mid, B_p, hB_mid, hB_p, hnf_s, hf_s⟩ :=
          hrel.2.2.2.2.2 ancId A_anc hanc hanc_ner
        have hc_raw_c : (R.flatMap (mapRegion tps θ)).contains c = true := by
          rw [← flatMap_mapRegionDedup_eraseDups_contains]; exact hhit.1
        have hhead_c : substGAbsProjAt? tps θ c (.projBorrows σ τ R) =
            some (.projBorrows σ (substGTySym θ τ) [c]) := by
          dsimp only [substGAbsProjAt?]
          have h1 : (R.flatMap (mapRegion tps θ)).contains c = true := hc_raw_c
          have h2 : (substGTySym θ τ).containsRegion c = true := hhit.2
          simp only [h1, h2, Bool.and_self, ↓reduceIte]
        rw [List.filterMap_cons, hhead_c]
        dsimp only
        by_cases hfan : A_anc.isFannedOut = true
        · have hc_anc : c ∈ A_anc.fanoutRegions tps θ :=
            List.contains_iff_mem.mp (List.all_eq_true.mp (hanc_regs hfan) c hc_R)
          have hzip_anc : (c, (A_anc.fanoutRegions tps θ).idxOf c) ∈ (A_anc.fanoutRegions tps θ).zipIdx := by
            simpa using idxOf_zipIdx_mem (A_anc.fanoutRegions tps θ) 0 hc_anc
          obtain ⟨Bc, hBc_find, hBc_projs⟩ := hf_s hfan _ hzip_anc
          rw [hanc_eq] at hBc_find
          have hloan_at : substGAbsProjAt? tps θ c (.projLoans σ τ' R') =
              some (.projLoans σ (substGTySym θ τ) [c]) := by
            rw [← hty, ← hregs]
            dsimp only [substGAbsProjAt?]
            have h1 : (R.flatMap (mapRegion tps θ)).contains c = true := hc_raw_c
            have h2 : (substGTySym θ τ).containsRegion c = true := hhit.2
            simp only [h1, h2, Bool.and_self, ↓reduceIte]
          have hBc_projs' : Bc.projs = pre.filterMap (substGAbsProjAt? tps θ c) ++
              [.projLoans σ (substGTySym θ τ) [c]] ++ suf.filterMap (substGAbsProjAt? tps θ c) := by
            have hBc_ite : Bc.projs = fanoutMappedProjs false tps θ (some c) A_anc.projs := by
              rw [hBc_projs]; dsimp only
              exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inr rfl))
            rw [hBc_ite, fanoutMappedProjs_false_eq]
            dsimp only
            rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
              List.filterMap_nil, hloan_at]
          have hrel_next := projsSliceRel_step_upd hval hrem_sub hA_g hrel hanc hprojs hty hregs hBc_find
            (pre_c := pre.filterMap (substGAbsProjAt? tps θ c))
            (suf_c := suf.filterMap (substGAbsProjAt? tps θ c))
            (Or.inr ⟨hfan, c, hc_anc, rfl, Or.inr rfl, (fun h => by cases h),
              by simp only [fanoutMappedProjs_false_eq, List.filterMap_append]⟩)
          have ⟨ih1, ih2⟩ := ih hv.2.2.2.2.2 hA_next hsub_next hno_next hrel_next
          simp only [hfan, ↓reduceIte]
          have hstep := releaseProjs_step_core hval hrel hsub_mid hno_cur hanc hprojs huniqSlot
            hty hregs hnr hrest (Or.inr ⟨hfan, c, hc_anc, rfl, rfl⟩) hBc_find hBc_projs'
            (fun p hp => by
              rcases List.mem_append.mp hp with hp | hp <;>
              · rw [List.mem_filterMap] at hp
                rcases hp with ⟨pg, hpg, hsub⟩
                exact ⟨pg, by simp [hpg], Or.inl ⟨c, hsub⟩⟩)
            (by simpa only [fanoutMappedProjs_false_eq] using ih1) rfl
          dsimp only at hBc_find
          rw [hBc_find] at hstep ⊢
          cases hgb : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ) <;>
          · simp only [hgb] at hstep ⊢
            exact ⟨hstep, ih2⟩
        · have hanc_nf : A_anc.isFannedOut = false := Bool.eq_false_iff.mpr hfan
          have hA_fan : A_isFannedOut = true := by
            rcases hcur with ⟨_, hnone, _⟩ | ⟨ht, _⟩
            · cases hnone
            · exact ht
          have hR_le : R_all.length ≤ 1 := by
            rcases hv.2.2.1 with heq | hle
            · rw [hA_fan, hanc_nf] at heq; cases heq
            · exact hle
          have hR_eq_c : R_all = [c] := by
            cases hR : R_all with
            | nil => rw [hR] at hc_R; cases hc_R
            | cons r₀ rs =>
              have hrs : rs = [] := by
                rw [hR, List.length_cons] at hR_le; cases rs <;> simp_all
              subst hrs
              have := List.mem_singleton.mp (hR ▸ hc_R)
              subst this; rfl
          obtain ⟨Bc, hBc_find, hBc_projs⟩ := hnf_s hanc_nf
          rw [hanc_eq] at hBc_find
          have hloan_sub : substGAbsProjDedup? tps θ (.projLoans σ τ' R') =
              some (.projLoans σ (substGTySym θ τ) [c]) := by
            rw [← hty, ← hregs]
            dsimp only [substGAbsProjDedup?]
            have hR' : (R.flatMap (mapRegionDedup tps θ)).eraseDups = [c] := hR_eq_c
            rw [hR']; rfl
          have hBc_projs' : Bc.projs = pre.filterMap (substGAbsProjDedup? tps θ) ++
              [.projLoans σ (substGTySym θ τ) [c]] ++ suf.filterMap (substGAbsProjDedup? tps θ) := by
            rw [hBc_projs, fanoutMappedProjs_false_eq]
            dsimp only
            rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
              List.filterMap_nil, hloan_sub]
          have hrel_next := projsSliceRel_step_upd hval hrem_sub hA_g hrel hanc hprojs hty hregs hBc_find
            (pre_c := pre.filterMap (substGAbsProjDedup? tps θ))
            (suf_c := suf.filterMap (substGAbsProjDedup? tps θ))
            (Or.inl ⟨hanc_nf, rfl, by simp only [fanoutMappedProjs_false_eq, List.filterMap_append]⟩)
          have ⟨ih1, ih2⟩ := ih hv.2.2.2.2.2 hA_next hsub_next hno_next hrel_next
          simp only [hanc_nf, Bool.false_eq_true, ↓reduceIte]
          have hstep := releaseProjs_step_core hval hrel hsub_mid hno_cur hanc hprojs huniqSlot
            hty hregs hnr hrest (Or.inl ⟨hanc_nf, rfl⟩) hBc_find hBc_projs'
            (fun p hp => by
              rcases List.mem_append.mp hp with hp | hp <;>
              · rw [List.mem_filterMap] at hp
                rcases hp with ⟨pg, hpg, hsub⟩
                exact ⟨pg, by simp [hpg], Or.inr hsub⟩)
            (by simpa only [fanoutMappedProjs_false_eq] using ih1) rfl
          rw [hBc_find] at hstep ⊢
          cases hgb : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ) <;>
          · simp only [hgb] at hstep ⊢
            exact ⟨hstep, ih2⟩
      · have hno_hit : (R_all.contains c && τ_c.containsRegion c) = false := Bool.eq_false_iff.mpr hhit
        have hno_hit_raw : (((R.flatMap (mapRegionDedup tps θ)).eraseDups).contains c &&
            (substGTySym θ τ).containsRegion c) = false := hno_hit
        have hhead_none : substGAbsProjAt? tps θ c (.projBorrows σ τ R) = none := by
          rw [Bool.and_eq_false_iff] at hno_hit_raw
          rcases hno_hit_raw with h1 | h2
          · have h1' : (R.flatMap (mapRegion tps θ)).contains c = false := by
              rw [← flatMap_mapRegionDedup_eraseDups_contains]; exact h1
            simp only [substGAbsProjAt?, h1', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · simp only [substGAbsProjAt?, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        simp only [hno_hit_raw, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.filterMap_cons, hhead_none]
        simpa only [fanoutMappedProjs_false_eq] using
          ih hv.2.2.2.2.2 hA_next hsub_next hno_next
            (projsSliceRel_step_noop hcur hrel hanc hprojs hty hregs hv.1 hv.2.2.2.1 hv.2.2.2.2.1 hno_hit)
    | none =>
      by_cases hhit : (!R_all.isEmpty) = true
      · have hhit_raw : (!((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty) = true := hhit
        simp only [hhit_raw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hR_ne : ¬ R_all.isEmpty := by
          intro hEmp; rw [hEmp] at hhit; cases hhit
        have ⟨hanc_ner, hanc_regs⟩ := hv.2.1 hR_ne
        obtain ⟨B_mid, B_p, hB_mid, hB_p, hnf_s, hf_s⟩ :=
          hrel.2.2.2.2.2 ancId A_anc hanc hanc_ner
        have hhead_none : substGAbsProjDedup? tps θ (.projBorrows σ τ R) =
            some (.projBorrows σ (substGTySym θ τ) R_all) := by
          dsimp only [substGAbsProjDedup?]
          have hR_emp_f : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = false :=
            Bool.eq_false_iff.mpr hR_ne
          simp only [hR_emp_f, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [List.filterMap_cons, hhead_none]
        dsimp only [Bool.false_eq_true]
        by_cases hfan : A_anc.isFannedOut = true
        · have hA_nf : A_isFannedOut = false := by
            rcases hcur with ⟨hnf, _⟩ | ⟨_, _, _, hs, _⟩
            · exact hnf
            · cases hs
          have hR_le : R_all.length ≤ 1 := by
            rcases hv.2.2.1 with heq | hle
            · rw [hA_nf, hfan] at heq; cases heq
            · exact hle
          obtain ⟨c, hR_eq_c⟩ : ∃ c, R_all = [c] := by
            cases hR : R_all with
            | nil => simp [hR] at hR_ne
            | cons r₀ rs =>
              have hrs : rs = [] := by
                rw [hR, List.length_cons] at hR_le; cases rs <;> simp_all
              subst hrs; exact ⟨r₀, rfl⟩
          have hc_R_all : c ∈ R_all := by rw [hR_eq_c]; exact List.mem_singleton.mpr rfl
          have hc_R_raw : c ∈ R.flatMap (mapRegion tps θ) :=
            mem_flatMap_mapRegionDedup_iff.mp (List.mem_eraseDups.mp hc_R_all)
          have hc_anc : c ∈ A_anc.fanoutRegions tps θ :=
            List.contains_iff_mem.mp (List.all_eq_true.mp (hanc_regs hfan) c hc_R_all)
          have hcont_c : τ_c.containsRegion c = true :=
            hv.2.2.2.2.1 (by simp [hA_nf, hfan]) c hc_R_all
          have hzip_anc : (c, (A_anc.fanoutRegions tps θ).idxOf c) ∈ (A_anc.fanoutRegions tps θ).zipIdx := by
            simpa using idxOf_zipIdx_mem (A_anc.fanoutRegions tps θ) 0 hc_anc
          obtain ⟨Bc, hBc_find, hBc_projs⟩ := hf_s hfan _ hzip_anc
          rw [hanc_eq] at hBc_find
          have hloan_at : substGAbsProjAt? tps θ c (.projLoans σ τ' R') =
              some (.projLoans σ (substGTySym θ τ) [c]) := by
            rw [← hty, ← hregs]
            dsimp only [substGAbsProjAt?]
            have h1 : (R.flatMap (mapRegion tps θ)).contains c = true :=
              List.contains_iff_mem.mpr hc_R_raw
            have h2 : (substGTySym θ τ).containsRegion c = true := hcont_c
            simp only [h1, h2, Bool.and_self, ↓reduceIte]
          have hBc_projs' : Bc.projs = pre.filterMap (substGAbsProjAt? tps θ c) ++
              [.projLoans σ (substGTySym θ τ) [c]] ++ suf.filterMap (substGAbsProjAt? tps θ c) := by
            have hBc_ite : Bc.projs = fanoutMappedProjs false tps θ (some c) A_anc.projs := by
              rw [hBc_projs]; dsimp only
              exact ite_eq_left_of_eq_true _ _ (eq_true (Or.inl rfl))
            rw [hBc_ite, fanoutMappedProjs_false_eq]
            dsimp only
            rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
              List.filterMap_nil, hloan_at]
          have hrel_next := projsSliceRel_step_upd hval hrem_sub hA_g hrel hanc hprojs hty hregs hBc_find
            (pre_c := pre.filterMap (substGAbsProjAt? tps θ c))
            (suf_c := suf.filterMap (substGAbsProjAt? tps θ c))
            (Or.inr ⟨hfan, c, hc_anc, rfl, Or.inl rfl, (fun _ => hR_eq_c),
              by simp only [fanoutMappedProjs_false_eq, List.filterMap_append]⟩)
          have ⟨ih1, ih2⟩ := ih hv.2.2.2.2.2 hA_next hsub_next hno_next hrel_next
          have hR_eq_c_raw : (R.flatMap (mapRegionDedup tps θ)).eraseDups = [c] := hR_eq_c
          simp only [hfan, ↓reduceIte, hR_eq_c_raw, hR_eq_c]
          have hstep := releaseProjs_step_core hval hrel hsub_mid hno_cur hanc hprojs huniqSlot
            hty hregs hnr hrest (Or.inr ⟨hfan, c, hc_anc, rfl, rfl⟩) hBc_find hBc_projs'
            (fun p hp => by
              rcases List.mem_append.mp hp with hp | hp <;>
              · rw [List.mem_filterMap] at hp
                rcases hp with ⟨pg, hpg, hsub⟩
                exact ⟨pg, by simp [hpg], Or.inl ⟨c, hsub⟩⟩)
            (by simpa only [fanoutMappedProjs_false_eq] using ih1) rfl
          dsimp only at hBc_find
          rw [hBc_find] at hstep ⊢
          cases hgb : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ) <;>
          · simp only [hgb] at hstep ⊢
            exact ⟨hstep, ih2⟩
        · have hanc_nf : A_anc.isFannedOut = false := Bool.eq_false_iff.mpr hfan
          obtain ⟨Bc, hBc_find, hBc_projs⟩ := hnf_s hanc_nf
          rw [hanc_eq] at hBc_find
          have hloan_sub : substGAbsProjDedup? tps θ (.projLoans σ τ' R') =
              some (.projLoans σ (substGTySym θ τ) R_all) := by
            rw [← hty, ← hregs]
            dsimp only [substGAbsProjDedup?]
            have hR_emp_f : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = false :=
              Bool.eq_false_iff.mpr hR_ne
            simp only [hR_emp_f, Bool.false_eq_true, ↓reduceIte]; rfl
          have hBc_projs' : Bc.projs = pre.filterMap (substGAbsProjDedup? tps θ) ++
              [.projLoans σ (substGTySym θ τ) R_all] ++ suf.filterMap (substGAbsProjDedup? tps θ) := by
            rw [hBc_projs, fanoutMappedProjs_false_eq]
            dsimp only
            rw [hprojs, List.filterMap_append, List.filterMap_append, List.filterMap_cons,
              List.filterMap_nil, hloan_sub]
          have hrel_next := projsSliceRel_step_upd hval hrem_sub hA_g hrel hanc hprojs hty hregs hBc_find
            (pre_c := pre.filterMap (substGAbsProjDedup? tps θ))
            (suf_c := suf.filterMap (substGAbsProjDedup? tps θ))
            (Or.inl ⟨hanc_nf, rfl, by simp only [fanoutMappedProjs_false_eq, List.filterMap_append]⟩)
          have ⟨ih1, ih2⟩ := ih hv.2.2.2.2.2 hA_next hsub_next hno_next hrel_next
          simp only [hanc_nf, Bool.false_eq_true, ↓reduceIte]
          have hstep := releaseProjs_step_core hval hrel hsub_mid hno_cur hanc hprojs huniqSlot
            hty hregs hnr hrest (Or.inl ⟨hanc_nf, rfl⟩) hBc_find hBc_projs'
            (fun p hp => by
              rcases List.mem_append.mp hp with hp | hp <;>
              · rw [List.mem_filterMap] at hp
                rcases hp with ⟨pg, hpg, hsub⟩
                exact ⟨pg, by simp [hpg], Or.inr hsub⟩)
            (by simpa only [fanoutMappedProjs_false_eq] using ih1) rfl
          rw [hBc_find] at hstep ⊢
          cases hgb : LLBCSharp.giveBackDataTy? R_all (substGTySym θ τ) <;>
          · simp only [hgb] at hstep ⊢
            exact ⟨hstep, ih2⟩
      · have hno_hit : (!R_all.isEmpty) = false := Bool.eq_false_iff.mpr hhit
        have hno_hit_raw : (!((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty) = false := hno_hit
        have hhead_none : substGAbsProjDedup? tps θ (.projBorrows σ τ R) = none := by
          have hR_emp : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := by
            simpa using hno_hit_raw
          simp only [substGAbsProjDedup?, hR_emp, ↓reduceIte]
        simp only [hno_hit_raw, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.filterMap_cons, hhead_none]
        simpa only [fanoutMappedProjs_false_eq] using
          ih hv.2.2.2.2.2 hA_next hsub_next hno_next
            (projsSliceRel_step_noop hcur hrel hanc hprojs hty hregs hv.1 hv.2.2.2.1 hv.2.2.2.2.1 hno_hit)

/-! ## Section 3: `lowerEndAbsNestedTailCont_sound` & `reorgGen_endAbstractionNested_fanout_sound` -/

private theorem lookupAbs?_releaseAbsProjsGen {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_p →
      ∀ {aid : LLBCSharp.AbsId} {B_g : GRegionAbs},
        Ω_g.lookupAbs? aid = some B_g →
        ∃ B_p, Ω_p.lookupAbs? aid = some B_p ∧
          B_p.absId = B_g.absId ∧ B_p.isFannedOut = B_g.isFannedOut ∧
          B_p.fanoutRegions tps θ = B_g.fanoutRegions tps θ ∧
          B_p.isErased tps θ = B_g.isErased tps θ
  | _, _, _, .nil _, _, B_g, hB => ⟨B_g, hB, rfl, rfl, rfl, rfl⟩
  | _, _, _, .projBorrows (Ω := Ω_g) (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
      hanc _ _ _ _ _ _ _ _ hrest, aid, B_g, hB => by
    by_cases ha : aid = ancId
    · subst ha
      rw [hanc] at hB; cases hB
      have hmid := lookupAbs?_updateAbsProjs_self hanc (projs' := pre ++ suf)
      obtain ⟨B_p, hBp, h1, h2, h3, h4⟩ := lookupAbs?_releaseAbsProjsGen (θ := θ) hrest hmid
      exact ⟨B_p, hBp, h1, h2, h3, h4⟩
    · have hmid : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? aid = some B_g := by
        rw [lookupAbs?_updateAbsProjs_ne ha]; exact hB
      exact lookupAbs?_releaseAbsProjsGen (θ := θ) hrest hmid

private theorem substGStateFanout_releaseAbsProjsGen_mask_eq
    {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_p →
      (substGStateFanout tps θ Ω_p).abs.map
          (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) =
        (substGStateFanout tps θ Ω_g).abs.map
          (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn })
  | _, _, _, .nil _ => rfl
  | _, _, _, .projBorrows (Ω := Ω_g) (ancId := ancId) (pre := pre) (suf := suf)
      _ _ _ _ _ _ _ _ _ hrest => by
    have ih := substGStateFanout_releaseAbsProjsGen_mask_eq (θ := θ) hrest
    exact ih.trans (substGStateFanout_updateAbsProjs_mask_eq tps θ Ω_g ancId (pre ++ suf))

private theorem lookupIdent?_releaseAbsProjsGen {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_p →
      ∀ q, substGStateFanout tps θ Ω_p q = substGStateFanout tps θ Ω_g q
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .projBorrows (Ω := Ω) (ancId := ancId) (pre := pre) (suf := suf)
      _ _ _ _ _ _ _ _ _ hrest, q => by
    have ih := lookupIdent?_releaseAbsProjsGen (θ := θ) hrest q
    rw [ih]
    dsimp only [substGStateFanout]
    rw [substGStateFanoutWith_lookupIdent?, substGStateFanoutWith_lookupIdent?]
    rfl

private theorem lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh
    {tps : List TyParamDecl} {θ : TySubst} {curOpt : Option LLBC.RegionVar}
    {A_id : LLBCSharp.AbsId} (idx : Nat) :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj} {Ω_c : LLBCSharp.State}
      (hr : ReleaseAbsProjsGen tps Ω_g ps Ω_p),
      Ω_g.lookupAbs? A_id = none →
      (lowerReleaseProjsAtAux tps θ curOpt Ω_c hr).2.findAbs? (fanoutAbsId A_id idx) =
        Ω_c.findAbs? (fanoutAbsId A_id idx)
  | _, _, _, _, .nil _, _ => rfl
  | _, _, _, Ω_c, .projBorrows (Ω := Ω_g) (R := R) (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
      hanc _ _ _ _ _ _ _ _ hrest, hA_fresh => by
    have hne : ancId ≠ A_id := fun heq => by rw [heq, hA_fresh] at hanc; cases hanc
    have hA_next : (Ω_g.updateAbsProjs ancId (pre ++ suf)).lookupAbs? A_id = none := by
      rw [lookupAbs?_updateAbsProjs_ne hne.symm]; exact hA_fresh
    have hne_c : ∀ j, fanoutAbsId A_id idx ≠ fanoutAbsId ancId j :=
      fun j => fanoutAbsId_ne_of_fst_ne hne.symm
    cases curOpt with
    | none =>
      dsimp only [lowerReleaseProjsAtAux]
      split
      · exact lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh idx hrest hA_next
      · split <;> dsimp only <;>
          rw [lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh idx hrest hA_next]
        · cases A_anc.isFannedOut
          · exact state_findAbs?_updateAbsProjs_ne (hne_c 0)
          · cases (R.flatMap (mapRegionDedup tps θ)).eraseDups with
            | nil => exact state_findAbs?_updateAbsProjs_ne (hne_c 0)
            | cons _ rs =>
              cases rs with
              | nil => exact state_findAbs?_updateAbsProjs_ne (hne_c _)
              | cons _ _ => exact state_findAbs?_updateAbsProjs_ne (hne_c 0)
        · cases A_anc.isFannedOut
          · exact state_findAbs?_updateAbsProjs_ne (hne_c 0)
          · cases (R.flatMap (mapRegionDedup tps θ)).eraseDups with
            | nil => exact state_findAbs?_updateAbsProjs_ne (hne_c 0)
            | cons _ rs =>
              cases rs with
              | nil => exact state_findAbs?_updateAbsProjs_ne (hne_c _)
              | cons _ _ => exact state_findAbs?_updateAbsProjs_ne (hne_c 0)
    | some c =>
      dsimp only [lowerReleaseProjsAtAux]
      split
      · exact lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh idx hrest hA_next
      · have hupd_id : ∃ j, (if A_anc.isFannedOut then
              ([c], fanoutAbsId ancId ((A_anc.fanoutRegions tps θ).idxOf c),
                pre.filterMap (substGAbsProjAt? tps θ c), suf.filterMap (substGAbsProjAt? tps θ c))
            else ([c], fanoutAbsId ancId 0,
                pre.filterMap (substGAbsProjDedup? tps θ), suf.filterMap (substGAbsProjDedup? tps θ))).2.1 =
              fanoutAbsId ancId j := by
          split <;> exact ⟨_, rfl⟩
        rcases hupd_id with ⟨j0, hj0⟩
        split <;> dsimp only <;>
          rw [lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh idx hrest hA_next, hj0,
            state_findAbs?_updateAbsProjs_ne (hne_c j0)]

private theorem findAbs?_removeWaitsOnAll_some {Ω : LLBCSharp.State}
    {aid cid : LLBCSharp.AbsId} {A : LLBCSharp.RegionAbs}
    (h : Ω.findAbs? aid = some A) :
    (Ω.removeWaitsOnAll cid).findAbs? aid =
      some { A with waitsOn := A.waitsOn.filter (· != cid) } := by
  rw [LLBCSharp.State.findAbs?_removeWaitsOnAll, h]; rfl

private theorem projsSliceRel_removeWaitsOnAll
    {tps : List TyParamDecl} {θ : TySubst}
    {doneRegs doneRegs' : List LLBC.RegionVar} {curOpt : Option LLBC.RegionVar}
    (hdone : ∀ r, r ∈ doneRegs' ↔ (curOpt = some r ∨ r ∈ doneRegs))
    {remIds remWaitsRest : List LLBCSharp.AbsId} {cid : LLBCSharp.AbsId}
    {Ω_mid Ω_p : GState} {Ω_c : LLBCSharp.State}
    (hrel : ProjsSliceRel tps θ doneRegs curOpt remIds (cid :: remWaitsRest) Ω_mid Ω_p Ω_p Ω_c) :
    ProjsSliceRel tps θ doneRegs' curOpt remIds remWaitsRest Ω_mid Ω_p Ω_p (Ω_c.removeWaitsOnAll cid) := by
  refine ⟨fun q => hrel.1 q, fun x => state_uniqueAbsAt_removeWaitsOnAll (hrel.2.1 x),
    hrel.2.2.1, ?_, ?_, ?_⟩
  · intro B hB hmem
    dsimp only [LLBCSharp.State.removeWaitsOnAll] at hB
    rw [List.mem_map] at hB
    rcases hB with ⟨B₀, hB₀, rfl⟩
    exact hrel.2.2.2.1 B₀ hB₀ hmem
  · have hmask := hrel.2.2.2.2.1
    rw [← hmask]
    dsimp only [LLBCSharp.State.removeWaitsOnAll]
    rw [List.filter_map]
    simp only [List.map_map, Function.comp_def]
    have hflt_eq : (fun B : LLBCSharp.RegionAbs =>
        !remIds.contains (B.removeWaitsOn cid).absId) =
        (fun B : LLBCSharp.RegionAbs => !remIds.contains B.absId) := by
      funext B; rfl
    rw [hflt_eq]
    apply List.map_congr_left
    intro B _
    dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro w _
    simp only [List.contains_cons, Bool.not_or]
    exact Bool.and_comm _ _
  · intro aid B_p hBp hner
    obtain ⟨B_mid, B_p', hB_mid, hB_p', hnf_s, hf_s⟩ := hrel.2.2.2.2.2 aid B_p hBp hner
    rw [hBp] at hB_p'; cases hB_p'
    refine ⟨B_mid, B_p, hB_mid, hBp, ?_, ?_⟩
    · intro hnf
      obtain ⟨Bc, hBc, hBc_projs⟩ := hnf_s hnf
      exact ⟨{ Bc with waitsOn := Bc.waitsOn.filter (· != cid) },
        findAbs?_removeWaitsOnAll_some hBc, hBc_projs⟩
    · intro hf p hp
      obtain ⟨Bc, hBc, hBc_projs⟩ := hf_s hf p hp
      refine ⟨{ Bc with waitsOn := Bc.waitsOn.filter (· != cid) },
        findAbs?_removeWaitsOnAll_some hBc, ?_⟩
      dsimp only
      rw [hBc_projs]
      by_cases hc1 : curOpt = none ∨ curOpt = some p.1
      · simp only [hc1, ↓reduceIte]
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : p.1 ∈ doneRegs
        · have hc2' : p.1 ∈ doneRegs' := (hdone p.1).mpr (Or.inr hc2)
          simp only [hc2, hc2', ↓reduceIte]
        · have hc2' : p.1 ∉ doneRegs' := fun hm => by
            rcases (hdone p.1).mp hm with h1 | h2
            · exact hc1 (Or.inr h1)
            · exact hc2 h2
          simp only [hc2, hc2', ↓reduceIte]

private theorem projsSliceRel_step_tail
    {tps : List TyParamDecl} {θ : TySubst}
    {A_id : LLBCSharp.AbsId} {A_fanoutRegs : List LLBC.RegionVar}
    {A_projs : List GAbsProj}
    {doneRegs : List LLBC.RegionVar} {prevOpt : Option LLBC.RegionVar}
    (hprev : ∃ c_prev ∈ doneRegs, prevOpt = some c_prev)
    {cid : LLBCSharp.AbsId} {remRest remWaitsIds : List LLBCSharp.AbsId}
    (hrem_sub : ∀ id ∈ cid :: remRest, ∃ j, id = fanoutAbsId A_id j)
    {Ω_mid Ω_p : GState} (hA_fresh : Ω_mid.lookupAbs? A_id = none)
    (huniq_mid : ∀ aid, Ω_mid.UniqueAbsAt aid)
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A_projs Ω_p)
    (hvProjs : hrelProjs.validFanout true A_fanoutRegs tps θ)
    (hlen : 1 < A_fanoutRegs.length)
    {c : LLBC.RegionVar} (hc_not_done : c ∉ doneRegs)
    {Ω_c : LLBCSharp.State}
    (hrel : ProjsSliceRel tps θ doneRegs prevOpt (cid :: remRest) remWaitsIds Ω_mid Ω_p Ω_p Ω_c) :
    ProjsSliceRel tps θ doneRegs (some c) remRest remWaitsIds Ω_mid Ω_mid Ω_p (Ω_c.removeAbs cid) := by
  refine ⟨fun q => ?_, fun x => state_uniqueAbsAt_removeAbs (hrel.2.1 x), huniq_mid, ?_, ?_, ?_⟩
  · have hget : (Ω_c.removeAbs cid) q = Ω_c q := rfl
    rw [hget, hrel.1 q, lookupIdent?_releaseAbsProjsGen hrelProjs q]
  · intro B hB hmem
    dsimp only [LLBCSharp.State.removeAbs] at hB
    rw [List.mem_filter] at hB
    exact hrel.2.2.2.1 B hB.1 (List.mem_cons_of_mem _ hmem)
  · have hmask := hrel.2.2.2.2.1
    rw [substGStateFanout_releaseAbsProjsGen_mask_eq hrelProjs] at hmask
    rw [← hmask]
    dsimp only [LLBCSharp.State.removeAbs]
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro B _
    simp only [List.contains_cons, Bool.not_or]
    exact Bool.and_comm _ _
  · intro aid B_g hBg hner
    obtain ⟨B_p, hBp, hBp_id, hBf, hBregs, hBer⟩ := lookupAbs?_releaseAbsProjsGen hrelProjs hBg
    obtain ⟨B_mid, B_p', hB_mid, hB_p', hnf_s, hf_s⟩ :=
      hrel.2.2.2.2.2 aid B_p hBp (by rw [hBer]; exact hner)
    rw [hBg] at hB_mid; cases hB_mid
    rw [hBp] at hB_p'; cases hB_p'
    have hBg_eq : B_g.absId = aid :=
      beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hBg)
    have hne_A : aid ≠ A_id := fun heq => by rw [heq, hA_fresh] at hBg; cases hBg
    refine ⟨B_g, B_p, hBg, hBp, ?_, ?_⟩
    · intro hnf
      have hnf_p : B_p.isFannedOut = false := by rw [hBf]; exact hnf
      obtain ⟨Bc, hBc, hBc_projs⟩ := hnf_s hnf_p
      have hne_cid : fanoutAbsId B_p.absId 0 ≠ cid := by
        obtain ⟨j, hj⟩ := hrem_sub cid List.mem_cons_self
        rw [hj, hBp_id, hBg_eq]
        exact fanoutAbsId_ne_of_fst_ne hne_A
      refine ⟨Bc, ?_, ?_⟩
      · rw [LLBCSharp.State.findAbs?_removeAbs_ne _ (by rw [← hBp_id]; exact hne_cid)]
        rw [← hBp_id]
        exact hBc
      · rw [hBc_projs, fanoutMappedProjs_false_eq, fanoutMappedProjs_false_eq]
        dsimp only
        rw [releaseAbsProjsGen_nonFanned_unchanged hlen hrelProjs hvProjs hBg hBp hnf]
    · intro hf p hp
      have hf_p : B_p.isFannedOut = true := by rw [hBf]; exact hf
      have hp_p : p ∈ (B_p.fanoutRegions tps θ).zipIdx := by rw [hBregs]; exact hp
      obtain ⟨Bc, hBc, hBc_projs⟩ := hf_s hf_p p hp_p
      have hne_cid : fanoutAbsId B_g.absId p.2 ≠ cid := by
        obtain ⟨j, hj⟩ := hrem_sub cid List.mem_cons_self
        rw [hj, hBg_eq]; exact fanoutAbsId_ne_of_fst_ne hne_A
      refine ⟨Bc, ?_, ?_⟩
      · rw [LLBCSharp.State.findAbs?_removeAbs_ne _ hne_cid]
        rw [← hBp_id]
        exact hBc
      · rw [hBc_projs]
        rcases hprev with ⟨c_prev, hc_prev_done, hprev_eq⟩
        by_cases hpc : p.1 = c
        · subst hpc
          have hnot_prev : ¬ (prevOpt = none ∨ prevOpt = some p.1) := by
            rw [hprev_eq]
            rintro (h | h)
            · cases h
            · cases h; exact hc_not_done hc_prev_done
          simp only [hnot_prev, hc_not_done, ↓reduceIte]
          split <;> rfl
        · have hnot_c : ¬ (some c = none ∨ some c = some p.1) := by
            rintro (h | h)
            · cases h
            · exact hpc (Option.some.inj h).symm
          simp only [hnot_c, ↓reduceIte]
          by_cases hc_prev_eq : p.1 = c_prev
          · subst hc_prev_eq
            simp only [hprev_eq, hc_prev_done, ↓reduceIte]
            split <;> rfl
          · have hnot_prev : ¬ (prevOpt = none ∨ prevOpt = some p.1) := by
              rw [hprev_eq]
              rintro (h | h)
              · cases h
              · exact hc_prev_eq (Option.some.inj h).symm
            simp only [hnot_prev, ↓reduceIte]

private theorem state_ext_of_mask_and_projs {tps : List TyParamDecl} {θ : TySubst}
    {Ω_c : LLBCSharp.State} {Ω_p : GState}
    (hvar : ∀ q, Ω_c q = substGStateFanout tps θ Ω_p q)
    (hmask : Ω_c.abs.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) =
      (substGStateFanout tps θ Ω_p).abs.map
        (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }))
    (huniq_p : ∀ aid, (substGStateFanout tps θ Ω_p).UniqueAbsAt aid)
    (hprojs_eq : ∀ Bp ∈ (substGStateFanout tps θ Ω_p).abs,
      ∃ Bc, Ω_c.findAbs? Bp.absId = some Bc ∧ Bc.projs = Bp.projs) :
    Ω_c = substGStateFanout tps θ Ω_p := by
  apply LLBCSharp.State.ext hvar
  have hlen : Ω_c.abs.length = (substGStateFanout tps θ Ω_p).abs.length := by
    simpa using congrArg List.length hmask
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hi_eq := congrArg (fun l => l[i]?) hmask
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.some.injEq] at hi_eq
  have hid_eq : Ω_c.abs[i].absId = (substGStateFanout tps θ Ω_p).abs[i].absId := by
    have := congrArg LLBCSharp.RegionAbs.absId hi_eq; exact this
  have huniq_c : Ω_c.UniqueAbsAt (substGStateFanout tps θ Ω_p).abs[i].absId := by
    dsimp only [LLBCSharp.State.UniqueAbsAt]
    have hcnt := congrArg (List.countP (fun B : LLBCSharp.RegionAbs =>
      B.absId == (substGStateFanout tps θ Ω_p).abs[i].absId)) hmask
    simp only [List.countP_map, Function.comp_def] at hcnt
    have : ∀ xs : List LLBCSharp.RegionAbs,
        xs.countP (fun B => ({ B with projs := [], waitsOn := B.waitsOn }.absId ==
          (substGStateFanout tps θ Ω_p).abs[i].absId)) =
        xs.countP (fun B => B.absId == (substGStateFanout tps θ Ω_p).abs[i].absId) := by
      intro xs; rfl
    rw [this, this] at hcnt
    rw [hcnt]
    exact huniq_p _
  have hfind_i : Ω_c.findAbs? (substGStateFanout tps θ Ω_p).abs[i].absId = some Ω_c.abs[i] :=
    state_findAbs?_eq_some_of_mem_reorg huniq_c (List.getElem_mem hi1) hid_eq
  obtain ⟨Bc, hBc, hBc_projs⟩ := hprojs_eq _ (List.getElem_mem hi2)
  rw [hfind_i] at hBc; cases hBc
  cases hci : Ω_c.abs[i]
  cases hpi : (substGStateFanout tps θ Ω_p).abs[i]
  simp only [hci, hpi] at hi_eq hBc_projs
  simp only [LLBCSharp.RegionAbs.mk.injEq] at hi_eq
  rcases hi_eq with ⟨h1, h2, h3, _, h5, h6, h7⟩
  subst h1 h2 h3 h5 h6 h7 hBc_projs; rfl

theorem lowerEndAbsNestedTailCont_sound {E : Effect.{0}} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {A : GRegionAbs} (hner : A.isErased tps θ = false)
    (hA_fan : A.isFannedOut = true)
    {Ω_mid Ω_p : GState} (hA_fresh : Ω_mid.lookupAbs? A.absId = none)
    (huniq_mid : ∀ aid, Ω_mid.UniqueAbsAt aid)
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A.projs Ω_p)
    (hvProjs : hrelProjs.validFanout true (A.fanoutRegions tps θ) tps θ) :
    ∀ (rest : List (LLBC.RegionVar × Nat))
      (doneRegs : List LLBC.RegionVar) (prevOpt : Option LLBC.RegionVar),
      (∃ c_prev ∈ doneRegs, prevOpt = some c_prev) →
      (∀ d ∈ doneRegs, d ∈ A.fanoutRegions tps θ) →
      (∀ c ∈ A.fanoutRegions tps θ, c ∈ doneRegs ∨ c ∈ rest.map Prod.fst) →
      (∀ p ∈ rest, p.1 ∈ A.fanoutRegions tps θ ∧ p.1 ∉ doneRegs) →
      (rest.map Prod.fst).Nodup →
      (rest.map Prod.snd).Nodup →
      ∀ {Ω_c : LLBCSharp.State},
        (∀ p ∈ rest, ∃ Ac, Ω_c.findAbs? (fanoutAbsId A.absId p.2) = some Ac ∧
          Ac.vals = [] ∧ Ac.waitsOn = [] ∧ Ac.hasNoActiveLoans = true ∧
          Ac.projs = fanoutMappedProjs false tps θ (some p.1) A.projs ∧
          Ac.isStatic = false) →
        ProjsSliceRel tps θ doneRegs prevOpt
          (rest.map (fun p => fanoutAbsId A.absId p.2))
          (rest.map (fun p => fanoutAbsId A.absId p.2))
          Ω_mid Ω_p Ω_p Ω_c →
        (k : LLBCSharp.ContITree E R) →
        LLBCSharp.ReorgITree Ω_c (substGStateFanout tps θ (Ω_p.removeWaitsOnAll A.absId)) k
          (lowerEndAbsNestedTailCont tps θ A.absId Ω_c hrelProjs rest k)
  | [], doneRegs, prevOpt, _, _, hcov, _, _, _, Ω_c, _, hrel, k => by
    dsimp only [lowerEndAbsNestedTailCont]
    have huniq_p : ∀ aid, (substGStateFanout tps θ Ω_p).UniqueAbsAt aid := fun aid =>
      uniqueAbsAt_substGStateFanout θ (fun x => uniqueAbsAt_releaseAbsProjsGen (huniq_mid x) hrelProjs) aid
    have hfresh_p : Ω_p.FreshAbsId A.absId := by
      refine freshAbsId_releaseAbsProjsGen hrelProjs ?_
      dsimp only [GState.FreshAbsId, GState.hasAbsId]
      rw [List.any_eq_false]
      intro B hB heq
      have hlu := gstate_lookupAbs?_eq_some_of_mem (huniq_mid A.absId) hB (beq_iff_eq.mp heq)
      rw [hA_fresh] at hlu; cases hlu
    have hwaits_eq : substGStateFanout tps θ (Ω_p.removeWaitsOnAll A.absId) =
        substGStateFanout tps θ Ω_p := by
      dsimp only [substGStateFanout]
      exact substGStateFanoutWith_removeWaitsOnAll_of_fresh false (fun _ => 0) tps θ hfresh_p
    rw [hwaits_eq]
    have hmask : Ω_c.abs.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) =
        (substGStateFanout tps θ Ω_p).abs.map
          (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) := by
      have hm := hrel.2.2.2.2.1
      have hf1 : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l :=
        fun l => List.filter_eq_self.mpr (fun _ _ => rfl)
      simp only [List.map_nil, List.contains_nil, Bool.not_false, hf1] at hm
      exact hm
    have hprojs_eq : ∀ Bp ∈ (substGStateFanout tps θ Ω_p).abs,
        ∃ Bc, Ω_c.findAbs? Bp.absId = some Bc ∧ Bc.projs = Bp.projs := by
      intro Bp hBp
      obtain ⟨Bg, hBg, hgner, hB_kind⟩ := mem_substGAbsListFanoutAux_regions_unpack hBp
      have hBg_lu : Ω_p.lookupAbs? Bg.absId = some Bg :=
        gstate_lookupAbs?_eq_some_of_mem
          (uniqueAbsAt_releaseAbsProjsGen (huniq_mid Bg.absId) hrelProjs) hBg rfl
      obtain ⟨B_mid, B_p', hB_mid, hB_p', hnf_s, hf_s⟩ := hrel.2.2.2.2.2 Bg.absId Bg hBg_lu hgner
      rw [hBg_lu] at hB_p'; cases hB_p'
      have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hgner
      rcases hB_kind with ⟨hbnf, hbid⟩ | ⟨hbf, c', j, hzip, hbid⟩
      · have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
          hBg_lu (uniqueAbsAt_releaseAbsProjsGen (huniq_mid Bg.absId) hrelProjs) hgner hcnt_pos
        simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte, hbnf,
          List.getElem?_cons_zero] at hfind
        have hBp_find : (substGStateFanout tps θ Ω_p).findAbs? (fanoutAbsId Bg.absId 0) = some Bp :=
          state_findAbs?_eq_some_of_mem_reorg (huniq_p _) hBp hbid
        dsimp only [substGStateFanout] at hBp_find
        rw [hfind] at hBp_find
        have hBprojs : Bp.projs = fanoutMappedProjs false tps θ none Bg.projs := by
          cases hBp_find; rfl
        obtain ⟨Bc, hBc, hBc_projs⟩ := hnf_s hbnf
        refine ⟨Bc, by rw [hbid]; exact hBc, by rw [hBc_projs, hBprojs]⟩
      · have hidx_lt : j < (Bg.fanoutRegions tps θ).length := by
          simpa using (mem_zipIdx_reorg (Bg.fanoutRegions tps θ) 0 c' j hzip).2.1
        have hcnt_lt : j < Bg.fanoutCount tps θ := by
          simpa [GRegionAbs.fanoutCount, hgner, hbf] using hidx_lt
        have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
          hBg_lu (uniqueAbsAt_releaseAbsProjsGen (huniq_mid Bg.absId) hrelProjs) hgner hcnt_lt
        have hget : (Bg.fanoutRegions tps θ)[j]? = some c' :=
          (mem_zipIdx_reorg _ 0 c' j hzip).2.2
        simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte, hbf,
          List.getElem?_map, List.getElem?_zipIdx, hget, Option.map_some, Nat.zero_add] at hfind
        have hBp_find : (substGStateFanout tps θ Ω_p).findAbs? (fanoutAbsId Bg.absId j) = some Bp :=
          state_findAbs?_eq_some_of_mem_reorg (huniq_p _) hBp hbid
        dsimp only [substGStateFanout] at hBp_find
        rw [hfind] at hBp_find
        have hBprojs : Bp.projs = fanoutMappedProjs false tps θ (some c') Bg.projs := by
          cases hBp_find; rfl
        obtain ⟨Bc, hBc, hBc_projs⟩ := hf_s hbf (c', j) hzip
        refine ⟨Bc, by rw [hbid]; exact hBc, ?_⟩
        rw [hBc_projs, hBprojs]
        by_cases hc1 : prevOpt = none ∨ prevOpt = some c'
        · simp only [hc1, ↓reduceIte]
        · simp only [hc1, ↓reduceIte]
          by_cases hc2 : c' ∈ doneRegs
          · simp only [hc2, ↓reduceIte]
          · simp only [hc2, ↓reduceIte]
            have hc_not_A : c' ∉ A.fanoutRegions tps θ := fun hm => by
              rcases hcov c' hm with hd | hd
              · exact hc2 hd
              · cases hd
            rw [fanoutMappedProjs_false_eq, fanoutMappedProjs_false_eq]
            dsimp only
            exact (releaseAbsProjsGen_noChange_outside_regions hrelProjs hvProjs hc_not_A hB_mid hBg_lu).symm
    have hΩc_eq := state_ext_of_mask_and_projs hrel.1 hmask huniq_p hprojs_eq
    rw [hΩc_eq]
    exact LLBCSharp.ReorgITreeM.none
  | (c, idx) :: rest, doneRegs, prevOpt, hprev, hsub_done, hcov, hdj, hnd_fst, hnd_snd,
      Ω_c, htail_find, hrel, k => by
    dsimp only [lowerEndAbsNestedTailCont]
    obtain ⟨Ac, hAc_find, hAc_vals, hAc_waits, hAc_noLoans, hAc_projs, hAc_ns⟩ :=
      htail_find (c, idx) List.mem_cons_self
    rw [hAc_find]
    dsimp only
    let cid := fanoutAbsId A.absId idx
    let Ω_rem := Ω_c.removeAbs cid
    let res := lowerReleaseProjsAtAux tps θ (some c) Ω_rem hrelProjs
    let links := res.1
    let Ω_p_c := res.2
    let Ω_next := Ω_p_c.removeWaitsOnAll cid
    have ⟨hc_in_A, hc_not_done⟩ := hdj (c, idx) List.mem_cons_self
    have hlen : 1 < (A.fanoutRegions tps θ).length := by
      rcases hprev with ⟨c_prev, hc_prev_done, _⟩
      have hc_prev_in := hsub_done c_prev hc_prev_done
      have hne_c : c ≠ c_prev := fun heq => hc_not_done (heq ▸ hc_prev_done)
      cases hregs : A.fanoutRegions tps θ with
      | nil => rw [hregs] at hc_in_A; cases hc_in_A
      | cons r₀ rs =>
        cases rs with
        | nil =>
          rw [hregs, List.mem_singleton] at hc_in_A hc_prev_in
          exact False.elim (hne_c (hc_in_A.trans hc_prev_in.symm))
        | cons r₁ rs' => simp [List.length_cons]
    have hrem_sub : ∀ id ∈ (cid :: rest.map (fun p => fanoutAbsId A.absId p.2)),
        ∃ j, id = fanoutAbsId A.absId j := by
      intro id hid
      rcases List.mem_cons.mp hid with rfl | hmem
      · exact ⟨idx, rfl⟩
      · rw [List.mem_map] at hmem
        rcases hmem with ⟨p, _, rfl⟩
        exact ⟨p.2, rfl⟩
    have hrel_rem := projsSliceRel_step_tail hprev hrem_sub hA_fresh huniq_mid hrelProjs hvProjs hlen
      hc_not_done (by simpa [List.map_cons, cid] using hrel)
    have hrem_sub' : ∀ id ∈ rest.map (fun p => fanoutAbsId A.absId p.2),
        ∃ j, id = fanoutAbsId A.absId j := fun id hid => hrem_sub id (List.mem_cons_of_mem _ hid)
    have hno_other_mid := releaseAbsProjsGen_noOtherLoansIn_self hrelProjs huniq_mid
    have hrel_p := lowerReleaseProjsAtAux_sound hval (Or.inr ⟨hA_fan, c, hc_in_A, rfl, hc_not_done⟩)
      hrem_sub' hA_fresh hrelProjs (by rw [hA_fan]; exact hvProjs) hA_fresh
      (fun B hB B' hB' heq p hp => by
        have hlu := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB rfl
        have hlu' := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB' heq.symm
        rw [hlu] at hlu'; cases hlu'; exact hp)
      hno_other_mid hrel_rem
    rcases hrel_p with ⟨hrelI, hslice_p⟩
    have hAc_id : Ac.absId = cid :=
      beq_iff_eq.mp (List.find?_some (p := fun C : LLBCSharp.RegionAbs => C.absId == cid) hAc_find)
    have hstep_c : LLBCSharp.ReorgITree Ω_c Ω_next
        (lowerEndAbsNestedTailCont tps θ A.absId Ω_next hrelProjs rest k)
        (LLBCSharp.applyReorgEndAbsNestedITree Ac Ω_rem.abs Ω_p_c links [] []
          (lowerEndAbsNestedTailCont tps θ A.absId Ω_next hrelProjs rest k)) := by
      have hst := LLBCSharp.ReorgITreeM.endAbstractionNested (.inr rfl)
        (by rw [hAc_id]; exact hAc_find) hAc_noLoans hAc_waits
        (by rw [hAc_id, hAc_vals]; exact .nil _)
        (by rw [hAc_projs]; exact hrelI)
        (LLBCSharp.BindShrReleasesITree.nil
          (lowerEndAbsNestedTailCont tps θ A.absId Ω_next hrelProjs rest k))
        (by rw [hAc_id]; exact hrel.2.1 cid)
        hAc_ns
      simpa [hAc_id] using hst
    have hdone_next : ∀ r, r ∈ (c :: doneRegs) ↔ (some c = some r ∨ r ∈ doneRegs) := by
      intro r; simp [List.mem_cons, eq_comm]
    have hslice_next := projsSliceRel_removeWaitsOnAll hdone_next
      (by simpa [List.map_cons, cid] using hslice_p)
    have htail_find_next : ∀ p ∈ rest, ∃ Ac', Ω_next.findAbs? (fanoutAbsId A.absId p.2) = some Ac' ∧
        Ac'.vals = [] ∧ Ac'.waitsOn = [] ∧ Ac'.hasNoActiveLoans = true ∧
        Ac'.projs = fanoutMappedProjs false tps θ (some p.1) A.projs ∧
        Ac'.isStatic = false := by
      intro p hp
      obtain ⟨Ac', hAc'_f, hAc'_v, hAc'_w, hAc'_nl, hAc'_p, hAc'_ns⟩ :=
        htail_find p (List.mem_cons_of_mem _ hp)
      have hne_idx : fanoutAbsId A.absId p.2 ≠ cid := by
        intro heq
        have hp2 := (fanoutAbsId_inj heq).2
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_snd
        exact hnd_snd.1 ⟨p, hp, hp2⟩
      have hrem_f : Ω_rem.findAbs? (fanoutAbsId A.absId p.2) = some Ac' := by
        rw [LLBCSharp.State.findAbs?_removeAbs_ne _ hne_idx]; exact hAc'_f
      have hp_f : Ω_p_c.findAbs? (fanoutAbsId A.absId p.2) = some Ac' := by
        rw [lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh p.2 hrelProjs hA_fresh]; exact hrem_f
      refine ⟨{ Ac' with waitsOn := Ac'.waitsOn.filter (· != cid) },
        findAbs?_removeWaitsOnAll_some hp_f, hAc'_v, ?_, hAc'_nl, hAc'_p, hAc'_ns⟩
      simp [hAc'_w]
    have hsub_done_next : ∀ d ∈ (c :: doneRegs), d ∈ A.fanoutRegions tps θ := fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hc_in_A
      · exact hsub_done d hd'
    have hcov_next : ∀ c' ∈ A.fanoutRegions tps θ, c' ∈ (c :: doneRegs) ∨ c' ∈ rest.map Prod.fst := by
      intro c' hc'
      rcases hcov c' hc' with hc_d | hc_r
      · exact Or.inl (List.mem_cons_of_mem _ hc_d)
      · rcases List.mem_cons.mp hc_r with rfl | hc_r'
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hc_r'
    have hdj_next : ∀ p ∈ rest, p.1 ∈ A.fanoutRegions tps θ ∧ p.1 ∉ (c :: doneRegs) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hdj p (List.mem_cons_of_mem _ hp)
      refine ⟨hp1, fun hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_fst
        exact hnd_fst.1 ⟨p, hp, rfl⟩
      · exact hp2 hm'
    have hnd_fst_next : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd_fst).2
    have hnd_snd_next : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hnd_snd).2
    have ih := lowerEndAbsNestedTailCont_sound hval hner hA_fan hA_fresh huniq_mid hrelProjs hvProjs
      rest (c :: doneRegs) (some c) ⟨c, List.mem_cons_self, rfl⟩ hsub_done_next hcov_next hdj_next
      hnd_fst_next hnd_snd_next htail_find_next hslice_next k
    exact LLBCSharp.ReorgITreeM.seq hstep_c ih

private theorem releaseAbsProjsGen_allProjBorrows {tps : List TyParamDecl} :
    ∀ {Ω_g Ω_p : GState} {ps : List GAbsProj},
      ReleaseAbsProjsGen tps Ω_g ps Ω_p →
      ∀ p ∈ ps, ∃ σ τ R, p = GAbsProj.projBorrows σ τ R
  | _, _, _, .nil _, _, hp => by cases hp
  | _, _, _, .projBorrows (σ := σ) (τ := τ) (R := R) _ _ _ _ _ _ _ _ _ hrest, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨σ, τ, R, rfl⟩
    · exact releaseAbsProjsGen_allProjBorrows hrest p hp'

private theorem freshAbsId_releaseAbsValsGen {tps : List TyParamDecl} {aid : LLBCSharp.AbsId} :
    ∀ {Ω_g Ω_g' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω_g vs Ω_g' rels → Ω_g.FreshAbsId aid → Ω_g'.FreshAbsId aid
  | _, _, _, _, .nil _, hfr => hfr
  | _, _, _, _, .plain _ hrest, hfr => freshAbsId_releaseAbsValsGen hrest hfr
  | _, _, _, _, .sharedBorrow _ hrest, hfr => freshAbsId_releaseAbsValsGen hrest hfr
  | _, _, _, _, .mutBorrow (Ω := Ω_g) _ _ _ _ _ _ _ hrest, hfr => by
    refine freshAbsId_releaseAbsValsGen hrest ?_
    dsimp only [GState.FreshAbsId, GState.hasAbsId] at hfr ⊢
    rw [show (GState.setIdent Ω_g _ _).abs = Ω_g.abs from rfl]
    exact hfr
  | _, _, _, _, .mutBorrowPending _ _ _ _ _ _ hrest, hfr => by
    refine freshAbsId_releaseAbsValsGen hrest ?_
    dsimp only [GState.FreshAbsId, GState.hasAbsId, GState.resolvePendingLoanProjs] at hfr ⊢
    rw [show ∀ S id v, (GState.setIdent S id v).abs = S.abs from fun _ _ _ => rfl]
    simpa [List.any_map, Function.comp_def] using hfr

private theorem fanoutMappedProjs_symId_imp_containsSym {tps : List TyParamDecl} {θ : TySubst}
    {cOpt : Option LLBC.RegionVar} {ps : List GAbsProj}
    (hall : ∀ p ∈ ps, ∃ σ τ R, p = GAbsProj.projBorrows σ τ R)
    {σ : LLBCSharp.SymId} (hnot : ps.any (fun p => p.containsSym σ) = false) :
    ((fanoutMappedProjs false tps θ cOpt ps).any fun p => p.symId == σ) = false := by
  rw [fanoutMappedProjs_false_eq]
  rw [Bool.eq_false_iff]; intro hmem
  rw [List.any_eq_true] at hmem
  rcases hmem with ⟨pc, hpc_mem, hpc_sym⟩
  rw [List.mem_filterMap] at hpc_mem
  rcases hpc_mem with ⟨pg, hpg_mem, hsub⟩
  rcases hall pg hpg_mem with ⟨σg, τg, Rg, rfl⟩
  cases cOpt with
  | none =>
    dsimp only [substGAbsProjDedup?] at hsub
    split at hsub <;> cases hsub
    simp only [LLBCSharp.AbsProj.symId, beq_iff_eq] at hpc_sym; subst hpc_sym
    have hcs : (GAbsProj.projBorrows σg τg Rg).containsSym σg = true := by
      simp [GAbsProj.containsSym]
    have := List.any_eq_true.mpr ⟨GAbsProj.projBorrows σg τg Rg, hpg_mem, hcs⟩
    rw [this] at hnot; cases hnot
  | some c =>
    dsimp only [substGAbsProjAt?] at hsub
    split at hsub <;> cases hsub
    simp only [LLBCSharp.AbsProj.symId, beq_iff_eq] at hpc_sym; subst hpc_sym
    have hcs : (GAbsProj.projBorrows σg τg Rg).containsSym σg = true := by
      simp [GAbsProj.containsSym]
    have := List.any_eq_true.mpr ⟨GAbsProj.projBorrows σg τg Rg, hpg_mem, hcs⟩
    rw [this] at hnot; cases hnot

private theorem valsTailRel_to_projsSliceRel {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (_hval : ValidTySubstMulti tps fnRegs θ)
    {A : GRegionAbs} {cOpt0 : Option LLBC.RegionVar}
    {Ω_mid Ω_p : GState} (huniq_mid : ∀ aid, Ω_mid.UniqueAbsAt aid)
    (hA_fresh : Ω_mid.lookupAbs? A.absId = none)
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A.projs Ω_p)
    {Ω_mid0 : LLBCSharp.State}
    (htail : ValsTailRel tps θ A.isFannedOut A.projs (A.fanoutIds tps θ)
      ((A.fanoutIds tps θ).drop 1) Ω_mid Ω_mid0)
    (huniq0 : ∀ x, Ω_mid0.UniqueAbsAt x)
    (hnoLoans_rem : ∀ B ∈ Ω_mid0.abs,
      B.absId ∈ (A.fanoutIds tps θ).drop 1 → B.hasNoActiveLoans = true) :
    ProjsSliceRel tps θ [] cOpt0 ((A.fanoutIds tps θ).drop 1) (A.fanoutIds tps θ)
      Ω_mid Ω_mid Ω_p Ω_mid0 := by
  refine ⟨htail.1, huniq0, huniq_mid, hnoLoans_rem, ?_, ?_⟩
  · have hm := htail.2.1
    have hmap : ∀ (S : LLBCSharp.State),
        List.map (fun B : LLBCSharp.RegionAbs =>
            { B with projs := [], waitsOn := B.waitsOn.filter (fun w => !(A.fanoutIds tps θ).contains w) })
          (S.abs.filter (fun B => !((A.fanoutIds tps θ).drop 1).contains B.absId)) =
        List.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn })
          (((A.fanoutIds tps θ).foldl LLBCSharp.State.removeWaitsOnAll S).abs.filter
            (fun B => !((A.fanoutIds tps θ).drop 1).contains B.absId)) := by
      intro S
      rw [foldl_removeWaitsOnAll_eq, List.filter_map]
      simp only [List.map_map, Function.comp_def]
    rw [hmap, hm]
  · intro aid B_mid hB_mid hner
    obtain ⟨B_p, hB_p, _, _, _, _⟩ := lookupAbs?_releaseAbsProjsGen (θ := θ) hrelProjs hB_mid
    have hB_mid_eq : B_mid.absId = aid :=
      beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hB_mid)
    have hne_A : B_mid.absId ≠ A.absId := fun heq => by
      rw [hB_mid_eq] at heq; rw [heq, hA_fresh] at hB_mid; cases hB_mid
    have hfrom_exp : ∀ {idx : Nat} {B_exp : LLBCSharp.RegionAbs},
        (substGStateFanout tps θ Ω_mid).findAbs? (fanoutAbsId B_mid.absId idx) = some B_exp →
        ∃ Bc, Ω_mid0.findAbs? (fanoutAbsId B_mid.absId idx) = some Bc ∧ Bc.projs = B_exp.projs := by
      intro idx B_exp hfind_exp
      have hmem_exp : B_exp ∈ (substGStateFanout tps θ Ω_mid).abs :=
        List.mem_of_find?_eq_some hfind_exp
      rw [← htail.2.1, foldl_removeWaitsOnAll_abs_eq,
        List.mem_filter, List.mem_map] at hmem_exp
      rcases hmem_exp.1 with ⟨Bc, hBc_mem, hBc_eq⟩
      have hBc_id : Bc.absId = fanoutAbsId B_mid.absId idx := by
        have h1 : B_exp.absId = fanoutAbsId B_mid.absId idx :=
          beq_iff_eq.mp (List.find?_some (p := fun C : LLBCSharp.RegionAbs =>
            C.absId == fanoutAbsId B_mid.absId idx) hfind_exp)
        have h2 : Bc.absId = B_exp.absId := by
          simpa using congrArg LLBCSharp.RegionAbs.absId hBc_eq
        exact h2.trans h1
      have hBc_find := state_findAbs?_eq_some_of_mem_reorg (huniq0 _) hBc_mem hBc_id
      have hBc_projs : Bc.projs = B_exp.projs := by
        simpa using congrArg LLBCSharp.RegionAbs.projs hBc_eq
      exact ⟨Bc, hBc_find, hBc_projs⟩
    refine ⟨B_mid, B_p, hB_mid, hB_p, ?_, ?_⟩
    · intro hnf
      have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
      have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
        (hB_mid_eq ▸ hB_mid) (hB_mid_eq ▸ huniq_mid aid) hner hcnt_pos
      simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hnf,
        List.getElem?_cons_zero] at hfind
      obtain ⟨Bc, hBc_find, hBc_projs⟩ := hfrom_exp (by simpa [substGStateFanout] using hfind)
      refine ⟨Bc, hBc_find, ?_⟩
      rw [hBc_projs]; rfl
    · intro hf ⟨c', j⟩ hzip
      have hidx_lt : j < (B_mid.fanoutRegions tps θ).length := by
        simpa using (mem_zipIdx_reorg (B_mid.fanoutRegions tps θ) 0 c' j hzip).2.1
      have hcnt_lt : j < B_mid.fanoutCount tps θ := by
        simpa [GRegionAbs.fanoutCount, hner, hf] using hidx_lt
      have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
        (hB_mid_eq ▸ hB_mid) (hB_mid_eq ▸ huniq_mid aid) hner hcnt_lt
      simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hf,
        List.getElem?_map, List.getElem?_zipIdx] at hfind
      have hget : (B_mid.fanoutRegions tps θ)[j]? = some c' :=
        (mem_zipIdx_reorg (B_mid.fanoutRegions tps θ) 0 c' j hzip).2.2
      simp only [hget, Option.map_some, Nat.zero_add] at hfind
      obtain ⟨Bc, hBc_find, hBc_projs⟩ := hfrom_exp (by simpa [substGStateFanout] using hfind)
      refine ⟨Bc, hBc_find, ?_⟩
      dsimp only
      rw [hBc_projs]
      by_cases h1 : cOpt0 = none ∨ cOpt0 = some c'
      · simp only [h1, ↓reduceIte]; rfl
      · simp only [h1, ↓reduceIte, List.not_mem_nil]; rfl

private theorem list_map_fst_zipIdx {α : Type} :
    ∀ (xs : List α) (k : Nat), (xs.zipIdx k).map Prod.fst = xs
  | [], _ => rfl
  | _ :: xs, k => by simp [List.zipIdx_cons, list_map_fst_zipIdx xs (k + 1)]

theorem reorgGen_endAbstractionNested_fanout_sound {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω_mid Ω_p : GState} {A : GRegionAbs} {rels : List (LLBCSharp.Unnamed × GVal)}
    (hA : Ω.lookupAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = [])
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω_mid rels)
    (hfreshProjs : hrel.freshForProjsGen A.projs)
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A.projs Ω_p)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (hadj : PipePairsAdjacent Ω.abs)
    (hv : (ReorgGen.endAbstractionNested hA hnoLoans hwaits hnoEdgeOut hrel hfreshProjs hrelProjs huniq hnotStatic).validFanout false tps θ)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω) (substGStateFanout tps θ (Ω_p.removeWaitsOnAll A.absId)) k
      (lowerReorgGenContFanout tps θ
        (ReorgGen.endAbstractionNested hA hnoLoans hwaits hnoEdgeOut hrel hfreshProjs hrelProjs huniq hnotStatic) k) := by
  dsimp only [lowerReorgGenContFanout]
  by_cases herA : A.isErased tps θ = true
  · simp only [herA, ↓reduceIte]
    rw [erased_endAbstractionNested_eq hA hrel hrelProjs her huniqAll hadj herA]
    exact LLBCSharp.ReorgITreeM.none
  · have hner : A.isErased tps θ = false := Bool.eq_false_iff.mpr herA
    simp only [hner, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hv_rel, hv_projs, hshr_ok⟩ := hv hner
    have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
    have hfind0 := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    cases hget0 : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A)[0]? with
    | none =>
      have hlen : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).length =
          A.fanoutCount tps θ := by
        by_cases hf : A.isFannedOut = true <;>
          simp [substGRegionAbsFanout?, GRegionAbs.fanoutCount, hner, hf]
      have hlt : 0 < (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).length := by
        rw [hlen]; exact hcnt_pos
      have hle := List.getElem?_eq_none_iff.mp hget0
      omega
    | some Ac₀ =>
      rw [hget0] at hfind0
      have hfr_ns : (A.fanoutRegions tps θ).contains LLBCSharp.staticRegion = false :=
        fanoutRegions_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnotStatic
      have hAc0_def : ∃ regs cOpt,
          regs.contains LLBCSharp.staticRegion = false ∧
          cOpt = (if A.isFannedOut then (A.fanoutRegions tps θ)[0]? else none) ∧
          Ac₀ = substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A 0 regs cOpt := by
        by_cases hf : A.isFannedOut = true
        · simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hf,
            List.getElem?_map, Option.map_eq_some_iff] at hget0
          rcases hget0 with ⟨⟨c, idx⟩, hzip, rfl⟩
          rw [List.getElem?_zipIdx] at hzip
          cases h0 : (A.fanoutRegions tps θ)[0]? with
          | none => simp [h0] at hzip
          | some c0 =>
            simp only [h0, Option.map_some, Nat.zero_add, Option.some.injEq, Prod.mk.injEq] at hzip
            rcases hzip with ⟨rfl, rfl⟩
            have hc0_ns : [c0].contains LLBCSharp.staticRegion = false := by
              rw [Bool.eq_false_iff]; intro hm
              have hst : LLBCSharp.staticRegion = c0 := List.mem_singleton.mp (List.contains_iff_mem.mp hm)
              have hc0_mem := List.mem_of_getElem? h0
              rw [← hst] at hc0_mem
              exact Bool.noConfusion ((List.contains_iff_mem.mpr hc0_mem).symm.trans hfr_ns)
            exact ⟨[c0], some c0, hc0_ns, by simp [hf], rfl⟩
        · have hff : A.isFannedOut = false := Bool.eq_false_iff.mpr hf
          simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hff,
            List.getElem?_cons_zero, Option.some.injEq] at hget0
          exact ⟨A.fanoutRegions tps θ, none, hfr_ns, by simp [hff], hget0.symm⟩
      rcases hAc0_def with ⟨regs0, cOpt0, hregs0_ns, hcOpt0, hAc0_eq⟩
      have hAc0_notStatic : Ac₀.isStatic = false := by
        rw [hAc0_eq]; dsimp only [substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic]
        rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hregs0_ns; simp at hregs0_ns
      have hAc0_id : Ac₀.absId = fanoutAbsId A.absId 0 := by rw [hAc0_eq]; rfl
      have hAc0_vals : Ac₀.vals = A.vals.map (substGValWith false (fun _ => 0) θ) := by
        rw [hAc0_eq]; simp [substGRegionAbsOne, fanoutExtraVals]
      have hAc0_projs : Ac₀.projs = fanoutMappedProjs false tps θ cOpt0 A.projs := by
        rw [hAc0_eq]; rfl
      have hAc0_waits : Ac₀.waitsOn = [] := by
        rw [hAc0_eq]; simp [substGRegionAbsOne, hwaits]
      have hAc0_noLoans : Ac₀.hasNoActiveLoans = true := by
        rw [hAc0_eq]; exact hasNoActiveLoans_of_substGRegionAbsOne _ hnoLoans 0 regs0 cOpt0
      dsimp only [substGStateFanout] at *
      rw [hfind0]
      dsimp only
      let Ω₀ := substGStateFanout tps θ Ω
      let Ω_rem0 := Ω₀.removeAbs (fanoutAbsId A.absId 0)
      have htail0 := valsTailRel_init_rem0 hA huniq hner hnoLoans hnoEdgeOut hadj (A.fanoutIds tps θ) (Or.inr rfl)
      have hnoAct : A.projs.any GAbsProj.isActiveProj = false := by
        rw [List.any_eq_false]
        intro p hp hact
        rcases releaseAbsProjsGen_allProjBorrows hrelProjs p hp with ⟨_, _, _, rfl⟩
        simp [GAbsProj.isActiveProj] at hact
      have hprojs_c : ∀ σ, A.projs.any (fun p => p.containsSym σ) = false →
          (Ac₀.projs.any fun p => p.symId == σ) = false := by
        intro σ hnot
        rw [hAc0_projs]
        exact fanoutMappedProjs_symId_imp_containsSym (releaseAbsProjsGen_allProjBorrows hrelProjs) hnot
      have hvals := lowerReleaseValsAuxFanout_sound hval Ac₀.projs hnoAct hprojs_c
        hrel hv_rel hfreshProjs htail0
      rcases hvals with ⟨hrelI_vals, htail_mid, _⟩
      rw [← hAc0_vals] at hrelI_vals
      have hshr_some := bindShrReleasesITreeFanout?_isSome (E := E) (R := R) hshr_ok
      rw [Option.isSome_iff_exists] at hshr_some
      obtain ⟨K_shr, hK_shr⟩ := hshr_some
      have hK_eq : (bindShrReleasesITreeFanout? ((substGStateFanoutWith false (fun _ => 0) tps θ Ω).removeAbs (fanoutAbsId A.absId 0))
          (lowerReleaseValsAuxFanout θ ((substGStateFanoutWith false (fun _ => 0) tps θ Ω).removeAbs (fanoutAbsId A.absId 0)) hrel).2.2.1).getD id = K_shr := by
        rw [hK_shr]; rfl
      rw [hK_eq]
      rw [← hcOpt0]
      let Ω_mid0 := (lowerReleaseValsAuxFanout θ Ω_rem0 hrel).2.2.2
      let res0 := lowerReleaseProjsAtAux tps θ cOpt0 Ω_mid0 hrelProjs
      let links0 := res0.1
      let Ω_p0 := res0.2
      let Ω_after0 := Ω_p0.removeWaitsOnAll (fanoutAbsId A.absId 0)
      let tailZip := if A.isFannedOut then (A.fanoutRegions tps θ).zipIdx.drop 1 else []
      have hrem_fresh : (Ω.removeAbs A.absId).lookupAbs? A.absId = none := by
        dsimp only [GState.lookupAbs?, GState.removeAbs]
        rw [List.find?_eq_none]
        intro B hB
        rw [List.mem_filter] at hB
        simpa using hB.2
      have hA_fresh : Ω_mid.lookupAbs? A.absId = none := by
        have hfr_mid : Ω_mid.FreshAbsId A.absId := by
          refine freshAbsId_releaseAbsValsGen hrel ?_
          dsimp only [GState.FreshAbsId, GState.hasAbsId, GState.removeAbs]
          rw [List.any_eq_false]
          intro B hB heq
          rw [List.mem_filter] at hB
          exact (bne_iff_ne.mp hB.2) (beq_iff_eq.mp heq)
        dsimp only [GState.lookupAbs?]
        rw [List.find?_eq_none]
        intro B hB heq
        dsimp only [GState.FreshAbsId, GState.hasAbsId] at hfr_mid
        rw [List.any_eq_false] at hfr_mid
        exact hfr_mid B hB heq
      have huniq_rem : ∀ aid, (Ω.removeAbs A.absId).UniqueAbsAt aid :=
        fun aid => uniqueAbsAt_removeAbs (huniqAll aid)
      have huniq_mid : ∀ aid, Ω_mid.UniqueAbsAt aid :=
        fun aid => uniqueAbsAt_releaseAbsValsGen (huniq_rem aid) hrel
      have huniq_rem0 : ∀ x, Ω_rem0.UniqueAbsAt x :=
        fun x => state_uniqueAbsAt_removeAbs (uniqueAbsAt_substGStateFanout θ huniqAll x)
      have huniq0 : ∀ x, Ω_mid0.UniqueAbsAt x := uniq_lowerReleaseValsAuxFanout θ hrel huniq_rem0
      have htail_find : ∀ p ∈ tailZip, ∃ Ac, Ω_mid0.findAbs? (fanoutAbsId A.absId p.2) = some Ac ∧
          Ac.vals = [] ∧ Ac.waitsOn = [] ∧ Ac.hasNoActiveLoans = true ∧
          Ac.projs = fanoutMappedProjs false tps θ (some p.1) A.projs ∧
          Ac.isStatic = false := by
        intro ⟨c, idx⟩ hp
        by_cases hf : A.isFannedOut = true
        · simp only [tailZip, hf, ↓reduceIte] at hp
          have hp' : (c, idx) ∈ (A.fanoutRegions tps θ).zipIdx := List.mem_of_mem_drop hp
          have ⟨_, hidxLt, _⟩ := mem_zipIdx_reorg (A.fanoutRegions tps θ) 0 c idx hp'
          have hidx1 : 1 ≤ idx := by
            have := List.mem_iff_getElem.mp hp
            obtain ⟨j, hj, hEq⟩ := this
            rw [List.getElem_drop, List.getElem_zipIdx] at hEq
            have : idx = 1 + j := by have := (Prod.mk.inj hEq).2; omega
            omega
          have hcnt_lt : idx < A.fanoutCount tps θ := by
            simpa [GRegionAbs.fanoutCount, hner, hf] using hidxLt
          have hfind_idx := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
            hA huniq hner hcnt_lt
          simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hf,
            List.getElem?_map, List.getElem?_zipIdx] at hfind_idx
          have hget : (A.fanoutRegions tps θ)[idx]? = some c := (mem_zipIdx_reorg _ 0 c idx hp').2.2
          simp only [hget, Option.map_some, Nat.zero_add] at hfind_idx
          let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A idx [c] (some c)
          have hne0 : fanoutAbsId A.absId idx ≠ fanoutAbsId A.absId 0 := fun heq =>
            by have := (fanoutAbsId_inj heq).2; omega
          have hrem_find : Ω_rem0.findAbs? (fanoutAbsId A.absId idx) = some Ac := by
            rw [LLBCSharp.State.findAbs?_removeAbs_ne _ hne0]; exact hfind_idx
          have hAc_npl : ∀ ℓ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ Ac.projs := by
            intro ℓ τ R hmem
            dsimp only [Ac, substGRegionAbsOne] at hmem
            rw [fanoutMappedProjs_false_eq, List.mem_filterMap] at hmem
            rcases hmem with ⟨pg, hpg, hsub⟩
            have hnot_act : pg.isActiveProj = false := by
              cases hact : pg.isActiveProj
              · rfl
              · exfalso
                have := List.any_eq_true.mpr ⟨pg, hpg, hact⟩
                rw [this] at hnoAct; cases hnoAct
            cases pg with
            | projLoans _ _ _ | pendingProjLoans _ _ _ => simp [GAbsProj.isActiveProj] at hnot_act
            | projBorrows _ _ _ =>
              dsimp only [substGAbsProjAt?] at hsub
              split at hsub <;> cases hsub
            | pendingProjBorrows _ _ _ =>
              dsimp only [substGAbsProjAt?] at hsub
              split at hsub <;> cases hsub
          have hmid_find := findAbs?_lowerReleaseValsAuxFanout θ hrel hrem_find hAc_npl
          have hAc_ns : Ac.isStatic = false := by
            dsimp only [Ac, substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic]
            rw [beq_eq_false_iff_ne]; intro heq
            have hc_eq : c = LLBCSharp.staticRegion := List.singleton_inj.mp heq
            have hc_mem := List.mem_of_getElem? hget
            rw [hc_eq] at hc_mem
            exact Bool.noConfusion ((List.contains_iff_mem.mpr hc_mem).symm.trans hfr_ns)
          refine ⟨Ac, hmid_find, ?_, ?_,
            hasNoActiveLoans_of_substGRegionAbsOne _ hnoLoans idx [c] (some c), rfl, hAc_ns⟩
          · have : (idx == 0) = false := beq_false_of_ne (by omega)
            simp [Ac, substGRegionAbsOne, fanoutExtraVals, this]
          · simp [Ac, substGRegionAbsOne, hwaits]
        · simp [tailZip, Bool.eq_false_iff.mpr hf] at hp
      have hnoLoans_rem : ∀ B ∈ Ω_mid0.abs,
          B.absId ∈ (A.fanoutIds tps θ).drop 1 → B.hasNoActiveLoans = true := by
        intro B hB hmem
        rw [← zipIdx_drop1_map_fanoutIds A tps θ hner] at hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨c, idx⟩, hp, hBeq⟩
        obtain ⟨Ac, hAc_find, _, _, hAc_nl, _, _⟩ := htail_find (c, idx) hp
        have hB_find := state_findAbs?_eq_some_of_mem_reorg (huniq0 B.absId) hB rfl
        dsimp only at hBeq
        rw [← hBeq, hAc_find] at hB_find
        cases hB_find; exact hAc_nl
      have hslice_mid0 := valsTailRel_to_projsSliceRel (cOpt0 := cOpt0) hval huniq_mid hA_fresh hrelProjs
        htail_mid huniq0 hnoLoans_rem
      have hrem_sub : ∀ id ∈ (A.fanoutIds tps θ).drop 1, ∃ j, id = fanoutAbsId A.absId j := by
        intro id hid
        rw [← zipIdx_drop1_map_fanoutIds A tps θ hner, List.mem_map] at hid
        rcases hid with ⟨p, _, rfl⟩
        exact ⟨p.2, rfl⟩
      have hno_other_mid := releaseAbsProjsGen_noOtherLoansIn_self hrelProjs huniq_mid
      have hstep0 : LLBCSharp.ReorgITree Ω₀ Ω_after0
          (lowerEndAbsNestedTailCont tps θ A.absId Ω_after0 hrelProjs tailZip k)
          (LLBCSharp.applyReorgEndAbsNestedITree Ac₀ Ω_rem0.abs Ω_p0 links0
            (lowerReleaseValsAuxFanout θ Ω_rem0 hrel).1
            (lowerReleaseValsAuxFanout θ Ω_rem0 hrel).2.1
            (K_shr (lowerEndAbsNestedTailCont tps θ A.absId Ω_after0 hrelProjs tailZip k))) := by
        -- ReleaseAbsProjsI at step 0
        have hcur0 : (A.isFannedOut = false ∧ cOpt0 = none ∧ ([] : List LLBC.RegionVar) = []) ∨
            (A.isFannedOut = true ∧ ∃ c ∈ A.fanoutRegions tps θ, cOpt0 = some c ∧ c ∉ ([] : List LLBC.RegionVar)) := by
          by_cases hf : A.isFannedOut = true
          · refine Or.inr ⟨hf, ?_⟩
            simp only [hcOpt0, hf, ↓reduceIte]
            cases h0 : (A.fanoutRegions tps θ)[0]? with
            | none =>
              exfalso
              have hne : A.fanoutRegions tps θ ≠ [] := by
                intro hemp; simp [GRegionAbs.fanoutCount, hner, hf, hemp] at hcnt_pos
              cases hregs : A.fanoutRegions tps θ with
              | nil => exact hne hregs
              | cons c₀ _ => simp [hregs] at h0
            | some c0 =>
              have hc0_mem : c0 ∈ A.fanoutRegions tps θ := by
                cases hregs : A.fanoutRegions tps θ with
                | nil => simp [hregs] at h0
                | cons _ _ => simp [hregs] at h0; subst h0; exact List.mem_cons_self
              exact ⟨c0, hc0_mem, rfl, by simp⟩
          · have hff : A.isFannedOut = false := Bool.eq_false_iff.mpr hf
            exact Or.inl ⟨hff, by simp [hcOpt0, hff], rfl⟩
        have hprojs0 := (lowerReleaseProjsAtAux_sound hval hcur0 hrem_sub hA_fresh hrelProjs hv_projs
          hA_fresh (fun B hB B' hB' heq p hp => by
            have hlu := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB rfl
            have hlu' := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB' heq.symm
            rw [hlu] at hlu'; cases hlu'; exact hp)
          hno_other_mid hslice_mid0).1
        dsimp only [substGStateFanout] at hrelI_vals hprojs0
        have hst := LLBCSharp.ReorgITreeM.endAbstractionNested (.inr rfl)
          (by simpa [hAc0_id] using hfind0) hAc0_noLoans hAc0_waits
          (by simpa [hAc0_id, hAc0_projs] using hrelI_vals)
          (by simpa [hAc0_id, hAc0_projs] using hprojs0)
          (by rw [hAc0_id]
              simpa [substGStateFanout] using
                bindShrReleasesITree_of_bindShrReleasesITreeFanout? hK_shr
                  (lowerEndAbsNestedTailCont tps θ A.absId Ω_after0 hrelProjs tailZip k))
          (by simpa [hAc0_id] using substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0)
          hAc0_notStatic
        dsimp only [substGStateFanout, Ω₀, Ω_rem0, Ω_mid0, res0, links0, Ω_p0, Ω_after0] at hst ⊢
        simpa [hAc0_id] using hst
      by_cases hf : A.isFannedOut = true
      · have hcOpt0_some : ∃ c0 ∈ A.fanoutRegions tps θ, cOpt0 = some c0 := by
          rw [hcOpt0]; simp only [hf, ↓reduceIte]
          cases h0 : (A.fanoutRegions tps θ)[0]? with
          | none =>
            exfalso
            have hne : A.fanoutRegions tps θ ≠ [] := by
              intro hemp; simp [GRegionAbs.fanoutCount, hner, hf, hemp] at hcnt_pos
            cases hregs : A.fanoutRegions tps θ with
            | nil => exact hne hregs
            | cons c₀ _ => simp [hregs] at h0
          | some c0 =>
            cases hregs : A.fanoutRegions tps θ with
            | nil => simp [hregs] at h0
            | cons c₀ _ =>
              simp only [hregs, List.getElem?_cons_zero, Option.some.injEq] at h0
              exact ⟨c0, by rw [← h0]; exact List.mem_cons_self, rfl⟩
        rcases hcOpt0_some with ⟨c0, hc0_mem, hc0_eq⟩
        have hcur0 : (A.isFannedOut = false ∧ cOpt0 = none ∧ ([] : List LLBC.RegionVar) = []) ∨
            (A.isFannedOut = true ∧ ∃ c ∈ A.fanoutRegions tps θ, cOpt0 = some c ∧ c ∉ ([] : List LLBC.RegionVar)) :=
          Or.inr ⟨hf, c0, hc0_mem, hc0_eq, by simp⟩
        have hslice_p0 := (lowerReleaseProjsAtAux_sound hval hcur0 hrem_sub hA_fresh hrelProjs hv_projs
          hA_fresh (fun B hB B' hB' heq p hp => by
            have hlu := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB rfl
            have hlu' := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB' heq.symm
            rw [hlu] at hlu'; cases hlu'; exact hp)
          hno_other_mid hslice_mid0).2
        have hcons := fanoutIds_cons_drop1 hner
        rw [hcons] at hslice_p0
        have hdone0 : ∀ r, r ∈ [c0] ↔ (cOpt0 = some r ∨ r ∈ ([] : List LLBC.RegionVar)) := by
          intro r; rw [hc0_eq]; simp [eq_comm]
        have hslice_after0 := projsSliceRel_removeWaitsOnAll hdone0 hslice_p0
        rw [← zipIdx_drop1_map_fanoutIds A tps θ hner] at hslice_after0
        simp only [List.drop_succ_cons, List.drop_zero, hf, ↓reduceIte] at hslice_after0
        simp only [tailZip, hf, ↓reduceIte] at hstep0 ⊢
        have hnd_regs := fanoutRegions_nodup_of_isFannedOut hval hf
        have hnd_fst : (((A.fanoutRegions tps θ).zipIdx.drop 1).map Prod.fst).Nodup := by
          have h1 : (A.fanoutRegions tps θ).zipIdx.map Prod.fst = A.fanoutRegions tps θ :=
            list_map_fst_zipIdx (A.fanoutRegions tps θ) 0
          rw [List.map_drop, h1]
          exact hnd_regs.sublist (List.drop_sublist _ _)
        have hnd_snd : (((A.fanoutRegions tps θ).zipIdx.drop 1).map Prod.snd).Nodup := by
          simpa [tailZip, hf] using nodup_tailZip_fanout A tps θ
        have hsub_done0 : ∀ d ∈ [c0], d ∈ A.fanoutRegions tps θ := fun d hd => by
          rw [List.mem_singleton] at hd; subst hd; exact hc0_mem
        have hcov0 : ∀ c ∈ A.fanoutRegions tps θ,
            c ∈ [c0] ∨ c ∈ ((A.fanoutRegions tps θ).zipIdx.drop 1).map Prod.fst := by
          intro c hc
          cases hregs : A.fanoutRegions tps θ with
          | nil => rw [hregs] at hc; cases hc
          | cons r₀ rs =>
            have hc0_r0 : c0 = r₀ := by
              have : (A.fanoutRegions tps θ)[0]? = some r₀ := by simp [hregs]
              rw [hcOpt0, hf] at hc0_eq; simp only [↓reduceIte, this] at hc0_eq
              exact Option.some.inj hc0_eq.symm
            rcases List.mem_cons.mp (hregs ▸ hc) with rfl | hc'
            · exact Or.inl (by simp [hc0_r0])
            · refine Or.inr ?_
              rw [List.zipIdx_cons, List.drop_succ_cons, List.drop_zero,
                list_map_fst_zipIdx]
              exact hc'
        have hdj0 : ∀ p ∈ (A.fanoutRegions tps θ).zipIdx.drop 1,
            p.1 ∈ A.fanoutRegions tps θ ∧ p.1 ∉ [c0] := by
          intro ⟨c, idx⟩ hp
          have hp' := List.mem_of_mem_drop hp
          refine ⟨List.mem_of_getElem? (mem_zipIdx_reorg _ 0 c idx hp').2.2, fun hm => ?_⟩
          rw [List.mem_singleton] at hm; subst hm
          cases hregs : A.fanoutRegions tps θ with
          | nil => rw [hregs] at hp'; simp at hp'
          | cons r₀ rs =>
            have hc0_r0 : c = r₀ := by
              have : (A.fanoutRegions tps θ)[0]? = some r₀ := by simp [hregs]
              rw [hcOpt0, hf] at hc0_eq; simp only [↓reduceIte, this] at hc0_eq
              exact Option.some.inj hc0_eq.symm
            rw [hregs, List.zipIdx_cons, List.drop_succ_cons, List.drop_zero] at hp
            have : r₀ ∈ rs := by
              simpa [← hc0_r0, list_map_fst_zipIdx] using List.mem_map_of_mem (f := Prod.fst) hp
            rw [hregs, List.nodup_cons] at hnd_regs
            exact hnd_regs.1 (hc0_r0 ▸ this)
        have htail_find0 : ∀ p ∈ (A.fanoutRegions tps θ).zipIdx.drop 1,
            ∃ Ac, Ω_after0.findAbs? (fanoutAbsId A.absId p.2) = some Ac ∧
            Ac.vals = [] ∧ Ac.waitsOn = [] ∧ Ac.hasNoActiveLoans = true ∧
            Ac.projs = fanoutMappedProjs false tps θ (some p.1) A.projs ∧
            Ac.isStatic = false := by
          intro p hp
          obtain ⟨Ac, hAc_f, hAc_v, hAc_w, hAc_nl, hAc_p, hAc_ns⟩ := htail_find p (by
            simp only [tailZip, hf, ↓reduceIte]; exact hp)
          have hpf : Ω_p0.findAbs? (fanoutAbsId A.absId p.2) = some Ac := by
            rw [lowerReleaseProjsAtAux_preserves_findAbs?_of_fresh p.2 hrelProjs hA_fresh]; exact hAc_f
          refine ⟨{ Ac with waitsOn := Ac.waitsOn.filter (· != fanoutAbsId A.absId 0) },
            findAbs?_removeWaitsOnAll_some hpf, hAc_v, by simp [hAc_w], hAc_nl, hAc_p, hAc_ns⟩
        have hstep_tail := lowerEndAbsNestedTailCont_sound hval hner hf hA_fresh huniq_mid hrelProjs
          (by rw [← hf]; exact hv_projs)
          ((A.fanoutRegions tps θ).zipIdx.drop 1) [c0] cOpt0 ⟨c0, List.mem_cons_self, hc0_eq⟩
          hsub_done0 hcov0 hdj0 hnd_fst hnd_snd htail_find0 hslice_after0 k
        exact LLBCSharp.ReorgITreeM.seq hstep0 hstep_tail
      · have hff : A.isFannedOut = false := Bool.eq_false_iff.mpr hf
        have hcur0 : (A.isFannedOut = false ∧ cOpt0 = none ∧ ([] : List LLBC.RegionVar) = []) ∨
            (A.isFannedOut = true ∧ ∃ c ∈ A.fanoutRegions tps θ, cOpt0 = some c ∧ c ∉ ([] : List LLBC.RegionVar)) :=
          Or.inl ⟨hff, by simp [hcOpt0, hff], rfl⟩
        have hslice_p0 := (lowerReleaseProjsAtAux_sound hval hcur0 hrem_sub hA_fresh hrelProjs hv_projs
          hA_fresh (fun B hB B' hB' heq p hp => by
            have hlu := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB rfl
            have hlu' := gstate_lookupAbs?_eq_some_of_mem (huniq_mid B.absId) hB' heq.symm
            rw [hlu] at hlu'; cases hlu'; exact hp)
          hno_other_mid hslice_mid0).2
        have hdrop : (A.fanoutIds tps θ).drop 1 = [] := by
          simp only [GRegionAbs.fanoutIds, GRegionAbs.fanoutCount, hner, Bool.false_eq_true,
            ↓reduceIte, hff]
          rfl
        have hids : A.fanoutIds tps θ = [fanoutAbsId A.absId 0] := by
          rw [fanoutIds_cons_drop1 hner, hdrop]
        rw [hdrop, hids] at hslice_p0
        have hdone0 : ∀ r, r ∈ ([] : List LLBC.RegionVar) ↔
            (cOpt0 = some r ∨ r ∈ ([] : List LLBC.RegionVar)) := by
          intro r; simp [hcOpt0, hff]
        have hslice_after0 := projsSliceRel_removeWaitsOnAll hdone0 hslice_p0
        have huniq_p : ∀ aid, (substGStateFanout tps θ Ω_p).UniqueAbsAt aid := fun aid =>
          uniqueAbsAt_substGStateFanout θ (fun x => uniqueAbsAt_releaseAbsProjsGen (huniq_mid x) hrelProjs) aid
        have hfresh_p : Ω_p.FreshAbsId A.absId := by
          refine freshAbsId_releaseAbsProjsGen hrelProjs ?_
          dsimp only [GState.FreshAbsId, GState.hasAbsId]
          rw [List.any_eq_false]
          intro B hB heq
          have hlu := gstate_lookupAbs?_eq_some_of_mem (huniq_mid A.absId) hB (beq_iff_eq.mp heq)
          rw [hA_fresh] at hlu; cases hlu
        have hwaits_eq : substGStateFanout tps θ (Ω_p.removeWaitsOnAll A.absId) =
            substGStateFanout tps θ Ω_p := by
          dsimp only [substGStateFanout]
          exact substGStateFanoutWith_removeWaitsOnAll_of_fresh false (fun _ => 0) tps θ hfresh_p
        have hmask : Ω_after0.abs.map (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) =
            (substGStateFanout tps θ Ω_p).abs.map
              (fun B : LLBCSharp.RegionAbs => { B with projs := [], waitsOn := B.waitsOn }) := by
          have hm := hslice_after0.2.2.2.2.1
          have hf1 : ∀ {α : Type} (l : List α), l.filter (fun _ => true) = l :=
            fun l => List.filter_eq_self.mpr (fun _ _ => rfl)
          simp only [List.contains_nil, Bool.not_false, hf1] at hm
          exact hm
        have hprojs_eq : ∀ Bp ∈ (substGStateFanout tps θ Ω_p).abs,
            ∃ Bc, Ω_after0.findAbs? Bp.absId = some Bc ∧ Bc.projs = Bp.projs := by
          intro Bp hBp
          obtain ⟨Bg, hBg, hgner, hB_kind⟩ := mem_substGAbsListFanoutAux_regions_unpack hBp
          have hBg_lu : Ω_p.lookupAbs? Bg.absId = some Bg :=
            gstate_lookupAbs?_eq_some_of_mem
              (uniqueAbsAt_releaseAbsProjsGen (huniq_mid Bg.absId) hrelProjs) hBg rfl
          obtain ⟨_, _, _, hB_p', hnf_s, hf_s⟩ := hslice_after0.2.2.2.2.2 Bg.absId Bg hBg_lu hgner
          rw [hBg_lu] at hB_p'; cases hB_p'
          have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hgner
          rcases hB_kind with ⟨hbnf, hbid⟩ | ⟨hbf, c', j, hzip, hbid⟩
          · have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
              hBg_lu (uniqueAbsAt_releaseAbsProjsGen (huniq_mid Bg.absId) hrelProjs) hgner hcnt_pos
            simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte, hbnf,
              List.getElem?_cons_zero] at hfind
            have hBp_find : (substGStateFanout tps θ Ω_p).findAbs? (fanoutAbsId Bg.absId 0) = some Bp :=
              state_findAbs?_eq_some_of_mem_reorg (huniq_p _) hBp hbid
            dsimp only [substGStateFanout] at hBp_find
            rw [hfind] at hBp_find
            have hBprojs : Bp.projs = fanoutMappedProjs false tps θ none Bg.projs := by
              cases hBp_find; rfl
            obtain ⟨Bc, hBc, hBc_projs⟩ := hnf_s hbnf
            exact ⟨Bc, by rw [hbid]; exact hBc, by rw [hBc_projs, hBprojs]⟩
          · have hidx_lt : j < (Bg.fanoutRegions tps θ).length := by
              simpa using (mem_zipIdx_reorg (Bg.fanoutRegions tps θ) 0 c' j hzip).2.1
            have hcnt_lt : j < Bg.fanoutCount tps θ := by
              simpa [GRegionAbs.fanoutCount, hgner, hbf] using hidx_lt
            have hfind := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ
              hBg_lu (uniqueAbsAt_releaseAbsProjsGen (huniq_mid Bg.absId) hrelProjs) hgner hcnt_lt
            have hget : (Bg.fanoutRegions tps θ)[j]? = some c' :=
              (mem_zipIdx_reorg _ 0 c' j hzip).2.2
            simp only [substGRegionAbsFanout?, hgner, Bool.false_eq_true, ↓reduceIte, hbf,
              List.getElem?_map, List.getElem?_zipIdx, hget, Option.map_some, Nat.zero_add] at hfind
            have hBp_find : (substGStateFanout tps θ Ω_p).findAbs? (fanoutAbsId Bg.absId j) = some Bp :=
              state_findAbs?_eq_some_of_mem_reorg (huniq_p _) hBp hbid
            dsimp only [substGStateFanout] at hBp_find
            rw [hfind] at hBp_find
            have hBprojs : Bp.projs = fanoutMappedProjs false tps θ (some c') Bg.projs := by
              cases hBp_find; rfl
            obtain ⟨Bc, hBc, hBc_projs⟩ := hf_s hbf (c', j) hzip
            have hc0_none : cOpt0 = none := by simp [hcOpt0, hff]
            simp only [hc0_none, true_or, ↓reduceIte] at hBc_projs
            exact ⟨Bc, by rw [hbid]; exact hBc, by rw [hBc_projs, hBprojs]⟩
        have hΩ_eq := state_ext_of_mask_and_projs hslice_after0.1 hmask huniq_p hprojs_eq
        simp only [tailZip, hff, Bool.false_eq_true, ↓reduceIte, lowerEndAbsNestedTailCont] at hstep0 ⊢
        dsimp only [substGStateFanout] at hwaits_eq hΩ_eq ⊢
        rw [hwaits_eq, ← hΩ_eq]
        exact hstep0

/-! ## Section 4: `splitPendingMutBorrow` Soundness & Top-Level `reorgGen_substFanout_itree_comp` -/

theorem reorgGen_splitPendingMutBorrow_fanout_sound {E : Effect} {R : Type}
    (taintFloor : Bool) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω₁ Ω₂ : GState} {h_loan h_borrow : GHole}
    {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hloan : Ω.lookupHole? h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = true)
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = false)
    (hnotInAbs : h_borrow.insideAbs = false)
    (hborTy : τ_in.hasBorrowsOf tps = true)
    (hsize : sizeEqBool v_gb.ty τ_in = true)
    (hty_gb : v_gb.ty.eqUpToRegions τ_in = true)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? h_loan (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniqAll : ∀ aid, Ω.UniqueAbsAt aid)
    (hv : (ReorgGen.splitPendingMutBorrow htargets_ne htargets_nd htargets_disj hloan hloanAbs
      hbor hnotInBor hnotInAbs hborTy hsize hty_gb hupd₁ hupd₂ hpipes huniqLoan).validFanout taintFloor tps θ)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (taintFloorState taintFloor (substGStateFanout tps θ Ω))
      (taintFloorState taintFloor (substGStateFanout tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in)))
      k
      (lowerReorgGenContFanout tps θ
        (ReorgGen.splitPendingMutBorrow htargets_ne htargets_nd htargets_disj hloan hloanAbs
          hbor hnotInBor hnotInAbs hborTy hsize hty_gb hupd₁ hupd₂ hpipes huniqLoan) k) := by
  dsimp only [lowerReorgGenContFanout]
  obtain ⟨⟨hne_t, hnd_t, hdisj_t, hty_t, hval_t, hsplit_eq, hupd_eq, _,
    hpipes_c, hok_c, hnoOther_c, hnoOv_c, hnoNest_c⟩, htaint⟩ := hv
  have hnot_emp : (expandGSplitTargets tps θ Ω₂ τ_in targets).isEmpty = false := by
    cases h : expandGSplitTargets tps θ Ω₂ τ_in targets with
    | nil => exact False.elim (hne_t h)
    | cons _ _ => rfl
  simp only [hnot_emp, Bool.false_eq_true, ↓reduceIte]
  have hclean_loan := lookupHole?_some_isRootedClean hloan
  have hclean_bor := lookupHole?_some_isRootedClean hbor
  have huniq_bor := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have huniq_loan₁ := uniqueAbsIn_of_all_reorg
    (fun aid => uniqueAbsAt_updateHole? (huniqAll aid) hupd₁) h_loan
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have hloanc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniqLoan hloan
  have hborc := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_bor hbor
  have hupd₁c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_bor hupd₁
  have hupd₂c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_loan₁ hupd₂
  dsimp only [substGValWith] at hloanc hborc hupd₁c
  have hbot : substGTySym θ (.refMut 0 v_gb.ty) =
      .refMut 0 (substGValWith false (fun _ => 0) θ v_gb).ty := by
    rw [substGValWith_false_ty_eq_fanout]; rfl
  rw [hbot] at hupd₁c
  have hv_eq : substGVal θ v_gb = substGValWith false (fun _ => 0) θ v_gb := rfl
  have hsplit_eq' : substGVal θ (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 =
      substGValWith false (fun _ => 0) θ
        (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 := rfl
  rw [← hv_eq] at hborc hupd₁c
  rw [← hsplit_eq', hsplit_eq] at hupd₂c
  have hstep := LLBCSharp.ReorgITreeM.splitPendingMutBorrowMulti (E := E) (R := R) (m := .llbcSharp) (k := k)
    hne_t hnd_t hdisj_t hloanc
    (by simpa [substGHoleFanout_insideAbs hclean_loan] using hloanAbs)
    hborc
    (by simpa [substGHoleFanout_insideBorrowedValue hclean_bor] using hnotInBor)
    (by simpa [substGHoleFanout_insideAbs hclean_bor] using hnotInAbs)
    hty_t hval_t hupd₁c hupd₂c hpipes_c
    (substGStateFanoutWith_uniqueAbsIn false (fun _ => 0) tps θ hclean_loan huniqLoan)
    hok_c hnoOther_c hnoOv_c hnoNest_c
  have hlifted := reorgITreeM_taintFloorState taintFloor hstep
  dsimp only [ReorgGen.splitPendingTaintOkFanout, substGStateFanout] at htaint
  dsimp only [substGStateFanout] at hupd_eq ⊢
  have htaint_comm : taintFloorState taintFloor
      (LLBCSharp.updateAbsListMulti (substGStateFanoutWith false (fun _ => 0) tps θ Ω₂)
        (expandGSplitTargets tps θ Ω₂ τ_in targets) (substGVal θ v_gb) (substGTySym θ τ_in)) =
      LLBCSharp.updateAbsListMulti (taintFloorState taintFloor (substGStateFanoutWith false (fun _ => 0) tps θ Ω₂))
        (expandGSplitTargets tps θ Ω₂ τ_in targets) (substGVal θ v_gb) (substGTySym θ τ_in) := by
    cases taintFloor
    · rfl
    · exact taintFloorState_updateAbsListMulti (substGStateFanoutWith false (fun _ => 0) tps θ Ω₂)
        (expandGSplitTargets tps θ Ω₂ τ_in targets) (substGVal θ v_gb) (substGTySym θ τ_in)
  rw [htaint_comm,
    ← updateAbsListMultiKeepNoPureShr_eq_updateAbsListMulti _ _ _ _ htaint,
    ← taintFloorState_updateAbsListMultiKeepNoPureShr taintFloor
      (substGStateFanoutWith false (fun _ => 0) tps θ Ω₂)
      (expandGSplitTargets tps θ Ω₂ τ_in targets) (substGVal θ v_gb) (substGTySym θ τ_in),
    ← hupd_eq]
    at hlifted
  exact hlifted

theorem substGStateFanoutWith_not_containsBorrowMut
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (hno : Ω.containsBorrowMut ℓ = false) :
    ¬ (substGStateFanoutWith expandRefMut loanOf tps θ Ω).containsBorrowMut ℓ := by
  intro hc
  have h1 : Ω.containsBorrowMut ℓ = true := by
    simp only [GState.containsBorrowMut, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Ac, hAc, hbor⟩
    · rw [substGStateFanoutWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        have hmem_env : ∀ {xs : List (LLBCSharp.Ident × GVal)},
            xs.lookup id = some vg → (id, vg) ∈ xs := by
          intro xs h
          induction xs with
          | nil => cases h
          | cons hd tl ih =>
            rcases hd with ⟨a, b⟩
            dsimp only [List.lookup] at h
            cases hka : id == a
            · rw [hka] at h; exact List.mem_cons_of_mem _ (ih h)
            · rw [hka] at h; injection h with hb; subst hb
              rw [beq_iff_eq.mp hka]; exact List.mem_cons_self
        exact Or.inl ⟨(id, vg), hmem_env hl,
          substGValWith_containsBorrowMut_imp expandRefMut loanOf θ hne hv⟩
    · dsimp only [substGStateFanoutWith] at hAc
      rw [mem_substGAbsListFanout_iff] at hAc
      obtain ⟨A, hA, hsub⟩ := hAc
      dsimp only [substGRegionAbsFanout?] at hsub
      split at hsub
      · cases hsub
      · have hex : ∃ idx regs cOpt,
            Ac = substGRegionAbsOne expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A idx regs cOpt := by
          split at hsub
          · obtain ⟨⟨c, idx⟩, _, rfl⟩ := List.mem_map.mp hsub
            exact ⟨idx, [c], some c, rfl⟩
          · simp only [List.mem_singleton] at hsub; exact ⟨0, A.fanoutRegions tps θ, none, hsub⟩
        rcases hex with ⟨idx, regs, cOpt, rfl⟩
        simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_eq_true, substGRegionAbsOne] at hbor
        obtain ⟨v, hv_mem, hv_bor⟩ := hbor
        rcases List.mem_append.mp hv_mem with hv_vals | hv_extra
        · split at hv_vals
          · obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hv_vals
            exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨vg, hvg,
              substGValWith_containsBorrowMut_imp expandRefMut loanOf θ hne hv_bor⟩⟩
          · cases hv_vals
        · dsimp only [fanoutExtraVals] at hv_extra
          cases he : expandRefMut
          · rw [he] at hv_extra; cases hv_extra
          · rw [he] at hv_extra
            simp only [↓reduceIte, List.mem_filterMap] at hv_extra
            obtain ⟨p, _, hp_ex⟩ := hv_extra
            cases p with
            | projLoans σ τ R =>
              dsimp only [] at hp_ex
              cases hτ : substGTySym θ τ <;> rw [hτ] at hp_ex <;> try cases hp_ex
              cases cOpt <;> dsimp only [] at hp_ex
              · split at hp_ex
                · injection hp_ex with hv_eq; subst hv_eq; cases hv_bor
                · cases hp_ex
              · split at hp_ex
                · injection hp_ex with hv_eq; subst hv_eq; cases hv_bor
                · cases hp_ex
            | projBorrows σ τ R =>
              dsimp only [] at hp_ex
              cases hτ : substGTySym θ τ <;> rw [hτ] at hp_ex <;> try cases hp_ex
              cases cOpt <;> dsimp only [] at hp_ex
              · split at hp_ex
                · injection hp_ex with hv_eq; subst hv_eq
                  have heq : ℓ = loanOf σ := by simpa [LLBCSharp.Val.containsBorrowMut] using hv_bor
                  exact False.elim (hne he σ heq.symm)
                · cases hp_ex
              · split at hp_ex
                · injection hp_ex with hv_eq; subst hv_eq
                  have heq : ℓ = loanOf σ := by simpa [LLBCSharp.Val.containsBorrowMut] using hv_bor
                  exact False.elim (hne he σ heq.symm)
                · cases hp_ex
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp_ex
  rw [hno] at h1; cases h1

theorem reorgGen_dropStaticMut_fanout_sound {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω' : GState} {h_bor : GHole} {ℓ : LLBC.Loan} {v_plain : GVal}
    {A : GRegionAbs} {τ : GTy}
    (hlook : Ω.lookupHole? h_bor = some (.borrowMut ℓ v_plain))
    (hnotInBor : h_bor.insideBorrowedValue = false)
    (hnotInAbs : h_bor.insideAbs = false)
    (hplain : v_plain.isPlain tps = true)
    (hA : A ∈ Ω.abs)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hloan : .loanMut ℓ τ ∈ A.vals)
    (hnoBor : τ.hasBorrowsOf tps = false)
    (hnr : τ.noRawPtrRegionsOf tps = true)
    (hupd : Ω.updateHole? h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree (substGStateFanout tps θ Ω) (substGStateFanout tps θ Ω') k k := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_b hlook
  dsimp only [substGValWith] at hlook_c
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd
  have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v_plain.ty)) =
      .bot (.refMut 0 (substGValWith false (fun _ => 0) θ v_plain).ty) := by
    simp [substGValWith, substGValWith_ty_eq_of_isPlain false (fun _ => 0) θ hplain]
  rw [hbot] at hupd_c
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A 0 (A.fanoutRegions tps θ) none
  have hAc_mem : Ac ∈ (substGStateFanout tps θ Ω).abs := by
    dsimp only [substGStateFanout, substGStateFanoutWith]
    rw [mem_substGAbsListFanout_iff]
    exact ⟨A, hA, by simp [substGRegionAbsFanout?, hner, hnf, Ac]⟩
  have hAc_st : Ac.isStatic = true := by
    simp [Ac, substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
  have hloan_c : LLBCSharp.Val.loanMut ℓ (substGTySym θ τ) ∈ Ac.vals := by
    dsimp only [Ac, substGRegionAbsOne, fanoutExtraVals]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact by simpa [substGValWith] using List.mem_map_of_mem (f := substGValWith false (fun _ => 0) θ) hloan
  exact LLBCSharp.ReorgITreeM.dropStaticMut hlook_c
    (by simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor)
    (by simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs)
    (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
    hAc_mem hAc_st hloan_c
    (substGTySym_hasBorrows_false_multi hval hnoBor)
    (substGTySym_noRawPtrRegions_multi hval τ hnr)
    hupd_c

theorem reorgGen_dropStaticLoanMut_fanout_sound {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {τ : GTy} {pre suf : List GVal}
    (hA : Ω.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (_hprojs : A.projs = [])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
    (hnoBor : Ω.containsBorrowMut ℓ = false)
    (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω.UniqueAbsAt A.absId)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω)
      (substGStateFanout tps θ (Ω.updateAbsVals A.absId (pre ++ suf))) k k := by
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  obtain ⟨Ac, hsubA, hupd_eq⟩ :=
    substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hner (pre ++ suf)
  have hAc_eq : Ac = substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A 0
      (A.fanoutRegions tps θ) none := by
    simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hnf,
      List.drop_succ_cons, List.drop_nil, List.cons.injEq, and_true] at hsubA
    exact hsubA.symm
  have hdrop_nil : Ac.vals.drop (A.vals.map (substGValWith false (fun _ => 0) θ)).length = [] := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals]
  rw [hdrop_nil, List.append_nil, List.map_append] at hupd_eq
  have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := by rw [hAc_eq]; rfl
  have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
  have hfind : (substGStateFanout tps θ Ω).findAbs? Ac.absId = some Ac := by
    rw [hAc_id]
    have hf := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    rw [hAc_eq]
    simpa [substGStateFanout, substGRegionAbsFanout?, hner, hnf] using hf
  have hAc_st : Ac.isStatic = true := by
    rw [hAc_eq]; simp [substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
  have hAc_vals : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
      [.loanMut ℓ (substGTySym θ τ)] ++ suf.map (substGValWith false (fun _ => 0) θ) := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals, hvals, substGValWith]
  have hfresh_c := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLoan
  dsimp only [substGStateFanout] at hfind ⊢
  rw [hupd_eq, ← hAc_id] at hfresh_c ⊢
  exact LLBCSharp.ReorgITreeM.dropStaticLoanMut hfind hAc_st hAc_vals
    (substGStateFanoutWith_not_containsBorrowMut false (fun _ => 0) tps θ (fun h => by cases h) hnoBor)
    hfresh_c
    (hAc_id ▸ substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0)

theorem reorgGen_freezeStatic_fanout_sound {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω Ω₁ : GState} {h_bor : GHole} {ℓ_leak ℓ_s : LLBC.Loan} {v_plain : GVal}
    {A : GRegionAbs} {τ : GTy} {pre suf : List GVal}
    (hlook : Ω.lookupHole? h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInBor : h_bor.insideBorrowedValue = false)
    (hnotInAbs : h_bor.insideAbs = false)
    (hplain : v_plain.isPlain tps = true)
    (hty : v_plain.ty.eqUpToRegions τ = true)
    (hupd : Ω.updateHole? h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hnoBorMut : Ω₁.containsBorrowMut ℓ_leak = false)
    (hA : Ω₁.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (_hprojs : A.projs = [])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (hnoBor : τ.hasBorrowsOf tps = false)
    (hnr : τ.noRawPtrRegionsOf tps = true)
    (huniq : Ω₁.UniqueAbsAt A.absId)
    (hfreshLeak : (Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak)
    (hnoBorRes : Ω₁.containsBorrowRes ℓ_s = false)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree
      (substGStateFanout tps θ Ω)
      (substGStateFanout tps θ (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)))
      k k := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_b hlook
  dsimp only [substGValWith] at hlook_c
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd
  have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v_plain.ty)) =
      .bot (.refMut 0 (substGValWith false (fun _ => 0) θ v_plain).ty) := by
    simp [substGValWith, substGValWith_ty_eq_of_isPlain false (fun _ => 0) θ hplain]
  rw [hbot] at hupd_c
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  obtain ⟨Ac, hsubA, hupd_vals⟩ :=
    substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hner
      (pre ++ [.loanShr ℓ_s v_plain] ++ suf)
  obtain ⟨Ac₀, hsubA₀, hupd_vals₀⟩ :=
    substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hner (pre ++ suf)
  have hAc_eq : Ac = substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω₁.abs) A 0
      (A.fanoutRegions tps θ) none := by
    simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hnf,
      List.drop_succ_cons, List.drop_nil, List.cons.injEq, and_true] at hsubA
    exact hsubA.symm
  have hAc₀_eq : Ac₀ = Ac := by
    rw [hAc_eq]
    simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hnf,
      List.drop_succ_cons, List.drop_nil, List.cons.injEq, and_true] at hsubA₀
    exact hsubA₀.symm
  rw [hAc₀_eq] at hupd_vals₀
  have hdrop_nil : Ac.vals.drop (A.vals.map (substGValWith false (fun _ => 0) θ)).length = [] := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals]
  rw [hdrop_nil, List.append_nil] at hupd_vals hupd_vals₀
  have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := by rw [hAc_eq]; rfl
  have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
  have hfind : (substGStateFanout tps θ Ω₁).findAbs? Ac.absId = some Ac := by
    rw [hAc_id]
    have hf := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    rw [hAc_eq]
    simpa [substGStateFanout, substGRegionAbsFanout?, hner, hnf] using hf
  have hAc_st : Ac.isStatic = true := by
    rw [hAc_eq]; simp [substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
  have hAc_vals : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
      [.loanMut ℓ_leak (substGTySym θ τ)] ++ suf.map (substGValWith false (fun _ => 0) θ) := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals, hvals, substGValWith]
  have hfresh_c := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLeak
  dsimp only [substGStateFanout] at hfind ⊢
  rw [hupd_vals₀, List.map_append, ← hAc_id] at hfresh_c
  rw [hupd_vals, List.map_append, List.map_append, ← hAc_id]
  dsimp only [List.map, substGValWith]
  exact LLBCSharp.ReorgITreeM.freezeStatic hlook_c
    (by simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor)
    (by simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs)
    (substGValWith_hasPlainTy_multi false (fun _ => 0) hval hplain hty hnoBor hnr)
    hupd_c
    (substGStateFanoutWith_not_containsBorrowMut false (fun _ => 0) tps θ (fun h => by cases h) hnoBorMut)
    hfind hAc_st hAc_vals
    (substGTySym_hasBorrows_false_multi hval hnoBor)
    (substGTySym_noRawPtrRegions_multi hval τ hnr)
    (hAc_id ▸ substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0)
    hfresh_c
    (substGStateFanoutWith_not_containsBorrowRes false (fun _ => 0) tps θ hnoBorRes)

theorem reorgGen_clearStaticAbs_fanout_sound {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs}
    (hA : Ω.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hempty : A.vals = [] ∧ A.projs = [])
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hadj : PipePairsAdjacent Ω.abs)
    (k : LLBCSharp.ContITree E R) :
    LLBCSharp.ReorgITree (substGStateFanout tps θ Ω)
      (substGStateFanout tps θ (Ω.removeAbs A.absId)) k k := by
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  have hids : A.fanoutIds tps θ = [fanoutAbsId A.absId 0] := by
    simp [GRegionAbs.fanoutIds, GRegionAbs.fanoutCount, hner, hnf]
  have hrem := substGStateFanoutWith_removeAbs_of_not_erased false (fun _ => 0) tps θ
    hA huniq hnoEdgeOut (fun C hC _ => hnoWaiter C hC) hadj
  rw [hids, List.foldl_cons, List.foldl_nil] at hrem
  let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A 0
    (A.fanoutRegions tps θ) none
  have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := rfl
  have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
  have hfind : (substGStateFanout tps θ Ω).findAbs? Ac.absId = some Ac := by
    have hf := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    simpa [substGStateFanout, substGRegionAbsFanout?, hner, hnf, Ac, hAc_id] using hf
  have hAc_st : Ac.isStatic = true := by
    simp [Ac, substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
  have hAc_empty : Ac.vals = [] ∧ Ac.projs = [] := by
    simp [Ac, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, hempty.1, hempty.2]
  have hAc_waits : Ac.waitsOn = [] := by simp [Ac, substGRegionAbsOne, hwaits]
  have hnoWaiter_c : ∀ C ∈ (substGStateFanout tps θ Ω).abs, Ac.absId ∉ C.waitsOn := by
    intro C hC hin
    have hself := substGStateFanoutWith_removeWaitsOnAll_eq_self false (fun _ => 0) tps θ hnoWaiter 0
    have hBc_map := congrArg LLBCSharp.State.abs hself
    dsimp only [LLBCSharp.State.removeWaitsOnAll] at hBc_map
    have hmem_map : ∀ {α : Type} {f : α → α} {xs : List α}, xs.map f = xs → ∀ x ∈ xs, f x = x := by
      intro α f xs hm x hx
      induction xs with
      | nil => cases hx
      | cons y ys ih =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases List.mem_cons.mp hx with rfl | hy
        · exact hm.1
        · exact ih hm.2 hy
    have hCeq := hmem_map hBc_map C hC
    have hflt : C.waitsOn.filter (· != fanoutAbsId A.absId 0) = C.waitsOn :=
      congrArg LLBCSharp.RegionAbs.waitsOn hCeq
    rw [hAc_id, ← hflt, List.mem_filter] at hin
    simp at hin
  dsimp only [substGStateFanout] at hfind hnoWaiter_c ⊢
  rw [hrem, ← hAc_id]
  exact LLBCSharp.ReorgITreeM.clearStaticAbs hfind hAc_st hAc_empty hAc_waits hnoWaiter_c
    (hAc_id ▸ substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0)

/-- Top-level fan-out lowering theorem for `ReorgGen` into `LLBCSharp.ReorgITree`,
    parameterized by `taintFloor : Bool := false`. -/
theorem reorgGen_substFanout_itree_comp {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (taintFloor : Bool := false) :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁),
      ErasedAbsEmptyVals tps θ Ω₀ → (∀ aid, Ω₀.UniqueAbsAt aid) →
      PipePairsAdjacent Ω₀.abs →
      h.validFanout taintFloor tps θ →
      (k : LLBCSharp.ContITree E R) →
      LLBCSharp.ReorgITree
        (taintFloorState taintFloor (substGStateFanout tps θ Ω₀))
        (taintFloorState taintFloor (substGStateFanout tps θ Ω₁))
        k (lowerReorgGenContFanout tps θ h k)
  | _, _, .refl _, _, _, _, _, _ => LLBCSharp.ReorgITreeM.none
  | _, _, .trans h₀₁ h₁₂, her, huniqAll, hadj, hv, k =>
    have h1 := reorgGen_substFanout_itree_comp hval taintFloor h₁₂
      (erasedAbsEmptyVals_reorgGen tps θ h₀₁ her huniqAll hv.1)
      (fun aid => uniqueAbsAt_reorgGen h₀₁ aid (huniqAll aid))
      (pipePairsAdjacent_reorgGen h₀₁ hadj) hv.2 k
    have h0 := reorgGen_substFanout_itree_comp hval taintFloor h₀₁ her huniqAll hadj hv.1
      (lowerReorgGenContFanout tps θ h₁₂ k)
    LLBCSharp.ReorgITreeM.seq h0 h1
  | _, _, .endMutBorrow hloan hbor hnb hna hvalid hupd₁ hupd₂ hsize hty hplain hnr huniq hnp hnst,
      her, huniqAll, _, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_endMutBorrow_fanout_sound hval hloan hbor hnb hna hvalid hupd₁ hupd₂
        hsize hty hplain hnr huniq hnp hnst her huniqAll k)
  | _, _, .endShrBorrow hlook hv_b hnb hna hloan hupd, her, huniqAll, _, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_endShrBorrow_fanout_sound tps θ hlook hv_b hnb hna hloan hupd her huniqAll k)
  | _, _, .endSharedLoan hlook hnoBor hupd hfres hnoTop huniq hnst, her, _, _, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_endSharedLoan_fanout_sound tps θ (fun _ htp => hval.not_containsStatic htp)
        hlook hnoBor hupd hfres hnoTop huniq hnst her k)
  | _, _, .activateReserved hloan hbor hlna hbna hvalid hns hc₁ hc₂ hnl hu₁ hu₂ hs ht,
      her, _, _, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_activateReserved_fanout_sound tps θ hloan hbor hlna hbna hvalid hns
        hc₁ hc₂ hnl hu₁ hu₂ hs ht her k)
  | _, _, .endAbstraction hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq hnst,
      her, huniqAll, hadj, hv, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_endAbstraction_fanout_sound hval hA hnoLoans hwaits hnoWaiter hnoEdgeOut
        hrel hprojs huniq hnst her huniqAll hadj hv k)
  | _, _, .endAbstractionNested hA hnoLoans hwaits hnoEdgeOut hrel hfreshProjs hrelProjs huniq hnst,
      her, huniqAll, hadj, hv, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_endAbstractionNested_fanout_sound hval hA hnoLoans hwaits hnoEdgeOut
        hrel hfreshProjs hrelProjs huniq hnst her huniqAll hadj hv k)
  | _, _, .splitPendingMutBorrow hne hnd hdisj hloan hloanAbs hbor hnb hna hbt hs htg hu₁ hu₂ hpipes huniq,
      her, huniqAll, _, hv, k =>
    reorgGen_splitPendingMutBorrow_fanout_sound taintFloor tps θ hne hnd hdisj hloan hloanAbs
      hbor hnb hna hbt hs htg hu₁ hu₂ hpipes huniq her huniqAll hv k
  | _, _, .dropStaticMut hlook hnb hna hplain hA hnotImp hregs hnoImp hloan hnoBor hnr hupd,
      her, _, _, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_dropStaticMut_fanout_sound hval hlook hnb hna hplain hA hnotImp hregs hnoImp
        hloan hnoBor hnr hupd her k)
  | _, _, .dropStaticLoanMut hA hnotImp hregs hprojs hnoImp hvals hnoBor hfresh huniq,
      _, _, _, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_dropStaticLoanMut_fanout_sound tps θ hA hnotImp hregs hprojs hnoImp
        hvals hnoBor hfresh huniq k)
  | _, _, .dropStaticLoanShr .., _, _, _, hv, _ => False.elim hv
  | _, _, .freezeStatic hlook hnb hna hplain hty hupd hnoBorMut hA hnotImp hregs hprojs hnoImp
      hvals hnoBor hnr huniq hfresh hnoBorRes, her, _, _, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_freezeStatic_fanout_sound hval hlook hnb hna hplain hty hupd hnoBorMut
        hA hnotImp hregs hprojs hnoImp hvals hnoBor hnr huniq hfresh hnoBorRes her k)
  | _, _, .clearStaticAbs hA hnotImp hregs hnoImp hempty hwaits hnoWaiter hnoEdgeOut huniq,
      _, _, hadj, _, k =>
    reorgITreeM_taintFloorState taintFloor
      (reorgGen_clearStaticAbs_fanout_sound tps θ hA hnotImp hregs hnoImp hempty hwaits
        hnoWaiter hnoEdgeOut huniq hadj k)

end LeanDev.LLBCSharp.Generic
