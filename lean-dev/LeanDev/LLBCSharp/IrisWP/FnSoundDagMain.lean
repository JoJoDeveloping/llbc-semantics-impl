import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetBridge
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetHelpers
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetPipe
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedRetMain
import LeanDev.LLBCSharp.IrisWP.FnSoundNestedMultiWait
import LeanDev.LLBCSharp.StateWF.DagWF

/-!
# Stage 2b General-DAG Exit Extraction (`FnSoundDagMain`)

Proves general-DAG exit extraction for `FinalSymDag` (`Basic/SemanticsBase.lean`) from
`OwnStateNestedBaseFrameAt` + `NestedReorgBaseWF` into `funSpecPostNested` Branch 3
(`StmtSoundNested.lean`, using `TyMatchesLLBCDag`, `ConcreteAbsInterpDagPipeG`,
`ConcreteAbsInterpDagMainG`, `outlEdge`/`outlEdgeShr`, and `hresLoan_dup`):

1. **Section 1 (`RetProjBundleDag` & `retProjOutputDag_extract`)**:
   Extracts `TyMatchesLLBCDag`, `ShrTokMatch`, `llbcLoansAt`, `llbcDagPendingBorrowsAt`,
   `llbcDagRetMutProjSlotsAt`, `llbcDagAdtShrSlotsAt`, and `retResLoanPullback` (with
   `retResLoanPullback_dup` and `retResLoanPullback_indep`) from `ProjOutputDag` over
   arbitrary-depth `.refMut` returns (`nestedMutShapeOk`).
2. **Section 2 (`permMainDagIn`, `permMainDagOut`, `outerChildValsForDag`, & `remLinksResDag`)**:
   Pure slot-count, permutation, `DataValHasTy`, and `InternalLink.mutBeforeSymProjDag`
   bridges for `pipeLinks` (including depth >= 3 nested mutable links) and `outlLinks`.
3. **Section 3 (`pipe_entry_to_ConcreteAbsInterpDagPipeG` & `main_entry_to_ConcreteAbsInterpDagMainG`)**:
   Region-level bridges from `OwnAbsEntryNested` + `remLinksResDag` + `retOuterChildEdge`
   onto `ConcreteAbsInterpDagPipeG` and `ConcreteAbsInterpDagMainG`.
4. **Section 4 (`finalSymDag_exit_to_funSpecPostNested`)**:
   Full `FinalSymDag` exit extraction onto `funSpecPostNested` Branch 3 at `finalContDagITree`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `RetProjBundleDag`, `retProjOutputDag_extract`, & `retResLoanPullback_dup` -/

section DagRetExtract

theorem symShrLeaves_to_shrTokMatch_refl_of_nestedMutShapeOk
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList}
    (hshape : τ.nestedMutShapeOk = Bool.true) (hm : SymTyMatchesOwn τ v_llbc hv)
    (hsm : SymShrTokMatch shr (symShrLeaves τ v_llbc hv)) :
    ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
      ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
      (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr := by
  suffices hgen : ∀ (n : Nat),
      (∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal),
        SymTyMatchesOwn τ v_llbc hv → ∀ (shr : ShrList),
        shr.length ≤ n → τ.nestedMutShapeOk = Bool.true →
        SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
          ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
          (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr) ∧
      (∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal),
        SymTyMatchesShr τ v_llbc hv → ∀ (shr : ShrList),
        shr.length ≤ n → τ.nestedMutShapeOk = Bool.true →
        SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
          ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
          (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr) from
    (hgen shr.length).1 τ v_llbc hv hm shr (Nat.le_refl _) hshape hsm
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  have hshr_part : ∀ (τ : Ty) (v_llbc : LLBC.Val) (hv : DataVal),
      SymTyMatchesShr τ v_llbc hv → ∀ (shr : ShrList),
      shr.length ≤ n → τ.nestedMutShapeOk = Bool.true →
      SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
      ∃ xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val),
        ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) ∧
        (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)) = shr := by
    intro τ v_llbc hv hm
    induction hm with
    | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ | adt _ _ _ =>
      intro shr _ _ hsm
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      rw [SymShrTokMatch.nil_iff] at hsm; subst hsm
      exact ⟨[], ShrTokMatch.nil, rfl⟩
    | @refMut _ τ_in _ u_in hv _ _ _ _ _ _ hbor ih =>
      intro shr hlen hshape hsm
      dsimp only [Ty.nestedMutShapeOk] at hshape
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      cases hhr : τ_in.hasRef with
      | false =>
        simp only [hhr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at hsm ⊢
        subst hsm; exact ⟨[], ShrTokMatch.nil, rfl⟩
      | true =>
        simp only [hhr, ↓reduceIte] at hsm ⊢
        have htb : τ_in.hasBorrows = Bool.true := Ty.hasBorrows_of_hasRef hhr
        exact ih htb shr hlen hshape hsm
    | @ref ρ τ₀ ℓ hv₀ _ =>
      intro shr hlen hshape hsm
      have hflat : τ₀.flatMut = Bool.true := hshape
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      cases shr with
      | nil => simp at hsm
      | cons x rest =>
        rcases x with ⟨ℓ_pl, q, u_pl⟩
        rw [SymShrTokMatch_cons_cons] at hsm
        rcases hsm with ⟨rfl, hshr_u, hsz_u, htail⟩
        have hmatch_pt :
            (if τ₀.hasBorrows then SymTyMatchesShr τ₀ u_pl hv₀ ∧ τ₀.flatMut = Bool.true
             else ShrPlainValTy τ₀ u_pl hv₀) := by
          split
          · exact ⟨hshr_u, hflat⟩
          · rename_i hnb; exact hshr_u.to_shrPlainValTy (Bool.eq_false_iff.mpr hnb)
        cases hhr : τ₀.hasRef
        · simp only [hhr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
          subst htail
          refine ⟨[(ρ, ℓ_pl, q, u_pl)], ?_, rfl⟩
          rw [ShrTokMatch_cons_cons]
          exact ⟨rfl, rfl, hmatch_pt, hsz_u, by simp [hhr]⟩
        · simp only [hhr, ↓reduceIte] at htail
          cases hsp : splitShrFor τ₀ u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some p =>
            rcases p with ⟨shr_sub, shr_after⟩
            rw [hsp] at htail; dsimp only at htail
            rcases htail with ⟨hsub, hafter⟩
            rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ; subst happ
            obtain ⟨xs_sub, hxs_sub, hmap_sub⟩ :=
              (ih_n shr_sub.length (by simp at hlen; omega)).2 τ₀ u_pl hv₀ hshr_u shr_sub
                (Nat.le_refl _) (Ty.flatMut_imp_nestedMutShapeOk hflat) hsub
            have hsp_xs : splitCallShrFor τ₀ u_pl xs_sub = some (xs_sub, []) :=
              ShrTokMatch_splitCallShrFor_eq_some_of_shr hshr_u hxs_sub
            refine ⟨(ρ, ℓ_pl, q, u_pl) :: xs_sub, ?_, by simp [hmap_sub]⟩
            rw [ShrTokMatch_cons_cons]
            refine ⟨rfl, rfl, hmatch_pt, hsz_u, ?_⟩
            simp only [hhr, ↓reduceIte, hsp_xs]
            exact ⟨hxs_sub, ShrTokMatch.nil⟩
    | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ _ _ ih₀ ih₁ =>
      intro shr hlen hshape hsm
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
      obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := SymShrTokMatch.split_append hsm
      obtain ⟨xs₀, hxs₀, heq₀⟩ := ih₀ s₀ (by simp at hlen; omega) hshape.1 hs₀
      obtain ⟨xs₁, hxs₁, heq₁⟩ := ih₁ s₁ (by simp at hlen; omega) hshape.2 hs₁
      exact ⟨xs₀ ++ xs₁, .append hxs₀ hxs₁, by rw [List.map_append, heq₀, heq₁]⟩
    | left _ _ ih =>
      intro shr hlen hshape hsm
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      exact ih shr hlen hshape.1 hsm
    | right _ _ ih =>
      intro shr hlen hshape hsm
      simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
      exact ih shr hlen hshape.2 hsm
  refine ⟨?_, hshr_part⟩
  intro τ v_llbc hv hm
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ =>
    intro shr _ _ hsm
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    rw [SymShrTokMatch.nil_iff] at hsm; subst hsm
    exact ⟨[], ShrTokMatch.nil, rfl⟩
  | @refMut _ τ_in _ v_in hv _ _ _ _ _ _ fbor ih =>
    intro shr hlen hshape hsm
    dsimp only [Ty.nestedMutShapeOk] at hshape
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    cases hhr : τ_in.hasRef with
    | false =>
      simp only [hhr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at hsm ⊢
      subst hsm; exact ⟨[], ShrTokMatch.nil, rfl⟩
    | true =>
      simp only [hhr, ↓reduceIte] at hsm ⊢
      have htb : τ_in.hasBorrows = Bool.true := Ty.hasBorrows_of_hasRef hhr
      exact ih htb shr hlen hshape hsm
  | @ref ρ τ₀ ℓ hv₀ _ =>
    intro shr hlen hshape hsm
    have hflat : τ₀.flatMut = Bool.true := hshape
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    cases shr with
    | nil => simp at hsm
    | cons x rest =>
      rcases x with ⟨ℓ_pl, q, u_pl⟩
      rw [SymShrTokMatch_cons_cons] at hsm
      rcases hsm with ⟨rfl, hshr_u, hsz_u, htail⟩
      have hmatch_pt :
          (if τ₀.hasBorrows then SymTyMatchesShr τ₀ u_pl hv₀ ∧ τ₀.flatMut = Bool.true
           else ShrPlainValTy τ₀ u_pl hv₀) := by
        split
        · exact ⟨hshr_u, hflat⟩
        · rename_i hnb; exact hshr_u.to_shrPlainValTy (Bool.eq_false_iff.mpr hnb)
      cases hhr : τ₀.hasRef
      · simp only [hhr, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
        subst htail
        refine ⟨[(ρ, ℓ_pl, q, u_pl)], ?_, rfl⟩
        rw [ShrTokMatch_cons_cons]
        exact ⟨rfl, rfl, hmatch_pt, hsz_u, by simp [hhr]⟩
      · simp only [hhr, ↓reduceIte] at htail
        cases hsp : splitShrFor τ₀ u_pl rest with
        | none => rw [hsp] at htail; cases htail
        | some p =>
          rcases p with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail; dsimp only at htail
          rcases htail with ⟨hsub, hafter⟩
          rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          rw [List.append_nil] at happ; subst happ
          obtain ⟨xs_sub, hxs_sub, hmap_sub⟩ :=
            (ih_n shr_sub.length (by simp at hlen; omega)).2 τ₀ u_pl hv₀ hshr_u shr_sub
              (Nat.le_refl _) (Ty.flatMut_imp_nestedMutShapeOk hflat) hsub
          have hsp_xs : splitCallShrFor τ₀ u_pl xs_sub = some (xs_sub, []) :=
            ShrTokMatch_splitCallShrFor_eq_some_of_shr hshr_u hxs_sub
          refine ⟨(ρ, ℓ_pl, q, u_pl) :: xs_sub, ?_, by simp [hmap_sub]⟩
          rw [ShrTokMatch_cons_cons]
          refine ⟨rfl, rfl, hmatch_pt, hsz_u, ?_⟩
          simp only [hhr, ↓reduceIte, hsp_xs]
          exact ⟨hxs_sub, ShrTokMatch.nil⟩
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ _ _ ih₀ ih₁ =>
    intro shr hlen hshape hsm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    dsimp only [symShrLeaves, llbcShrLeaves] at hsm ⊢
    obtain ⟨s₀, s₁, rfl, hs₀, hs₁⟩ := SymShrTokMatch.split_append hsm
    obtain ⟨xs₀, hxs₀, heq₀⟩ := ih₀ s₀ (by simp at hlen; omega) hshape.1 hs₀
    obtain ⟨xs₁, hxs₁, heq₁⟩ := ih₁ s₁ (by simp at hlen; omega) hshape.2 hs₁
    exact ⟨xs₀ ++ xs₁, .append hxs₀ hxs₁, by rw [List.map_append, heq₀, heq₁]⟩
  | left _ _ ih =>
    intro shr hlen hshape hsm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    exact ih shr hlen hshape.1 hsm
  | right _ _ ih =>
    intro shr hlen hshape hsm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hshape
    exact ih shr hlen hshape.2 hsm

private theorem projOutputDag_flatMut_to_projOutput {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → τ.flatMut = Bool.true →
      ProjOutput Ω τ v A ∧ ∀ r, P r = []
  | _, _, _, _, .symbolic hnb hf, _ => ⟨.symbolic hnb hf, fun _ => rfl⟩
  | _, _, _, _, .pair h₀ h₁ hdisj, hflat => by
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    obtain ⟨hp₀, hP₀⟩ := projOutputDag_flatMut_to_projOutput h₀ hflat.1
    obtain ⟨hp₁, hP₁⟩ := projOutputDag_flatMut_to_projOutput h₁ hflat.2
    refine ⟨.pair hp₀ hp₁ ?_, fun r => by simp [hP₀ r, hP₁ r]⟩
    refine ⟨fun ℓ hl => ?_, fun σ hσ => ?_⟩
    · have := hdisj.1 ℓ (by
        rcases hl with h | ⟨r, hw | hp⟩
        · exact .inl h
        · exact .inr (.inl ⟨r, .inl hw⟩)
        · exact .inr (.inl ⟨r, .inr hp⟩))
      refine ⟨this.1, ?_⟩
      rintro ⟨r, hw | hp⟩
      · exact this.2.1 ⟨r, .inl hw⟩
      · exact this.2.1 ⟨r, .inr hp⟩
    · have := hdisj.2 σ (by
        rcases hσ with h | ⟨r, hw | hp⟩
        · exact .inl h
        · exact .inr (.inl ⟨r, .inl hw⟩)
        · exact .inr (.inl ⟨r, .inr hp⟩))
      refine ⟨this.1, ?_⟩
      rintro ⟨r, hw | hp⟩
      · exact this.2.1 ⟨r, .inl hw⟩
      · exact this.2.1 ⟨r, .inr hp⟩
  | _, _, _, _, .shared hf hs hl hn ht, _ => ⟨.shared hf hs hl hn ht, fun _ => rfl⟩
  | _, _, _, _, .sharedUnfold hb hunf hl hinner hdisj, _ => by
    obtain ⟨hp, hP⟩ := projOutputDag_flatMut_to_projOutput hinner (Ty.canUnfoldShared_flatMut hunf)
    refine ⟨.sharedUnfold hb hunf hl hp ⟨hdisj.1, ?_⟩, hP⟩
    rintro ⟨r, hw | hpr⟩
    · exact hdisj.2.1 ⟨r, .inl hw⟩
    · exact hdisj.2.1 ⟨r, .inr hpr⟩
  | _, _, _, _, .mut hnb hs hl, _ => ⟨.mut hnb hs hl, fun _ => rfl⟩
  | _, _, _, _, .refMutNested hbor _ _ _ _ _, hflat => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    exact absurd hbor (Bool.eq_false_iff.mp hflat)
  | _, _, _, _, .symProj hbor hf hfr hhead hn, _ => ⟨.symProj hbor hf hfr hhead hn, fun _ => rfl⟩

/-- Stage 2b symbolic borrow-box leaf for `ProjOutputDag` (`nestedMutShapeOk = true`). -/
structure FnRetSymBLeafDag where
  σ : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  noRefInRef : τ.noRefInRef = Bool.true
  shapeOk : τ.nestedMutShapeOk = Bool.true
  hasBorrows : τ.hasBorrows = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrRets (llbcShrLeaves τ lv hv) ∧
        shrOrig = shrRets.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        isOwned = Bool.true
    | .shared lv shrOrig =>
      τ.hasTopRef = Bool.false ∧ shrOrig = [] ∧ shrRets = [] ∧
        SymTyMatchesShr τ lv hv ∧ lv.sizeof = τ.sizeof ∧ isOwned = Bool.false

def RetSymBLeaf.toDag (b : RetSymBLeaf) : FnRetSymBLeafDag where
  σ := b.σ
  τ := b.τ
  hv := b.hv
  real := b.real
  shrRets := b.shrRets
  isOwned := b.isOwned
  noRefInRef := b.noRefInRef
  shapeOk := Ty.flatMut_imp_nestedMutShapeOk b.flatMut
  hasBorrows := b.hasBorrows
  real_wf := b.real_wf

/-- Stage 2b DAG return bundle extracted from `ProjOutputDag` + `OwnValLoanFrac` + `symRawShrBagOf`. -/
structure RetProjBundleDag (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (τ : Ty)
    (A_out_ret_main : RegionVar → List Val × List AbsProj)
    (A_out_ret_pipe : RegionVar → List AbsProj)
    (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
    (f_bor f_loan : FracMap) (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeaf) (shrs : List RetShrLeaf)
    (symBs : List FnRetSymBLeafDag) : Prop where
  f_loan_empty : f_loan = FracMap.empty
  f_bor_eq : f_bor = retShrEnvFold shrs
  ty_match : TyMatchesLLBCDag τ v_ret_llbc hv_ret
  shr_match : ShrTokMatch shrRets (llbcShrLeavesDag τ v_ret_llbc hv_ret)
  shrRets_perm : shrRets.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
      symBs.flatMap FnRetSymBLeafDag.shrRets)
  shr_LS : ∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)
  symB_S : ∀ b ∈ symBs, S_sym b.σ = some b.real
  v_in_noBorrowMut : ∀ e ∈ shrs, e.v_in.activeBorrowsMutData = []
  mut_out : ∀ r, (A_out_ret_main r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ret, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_ret_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (L m.ℓ_ret, m.τ)
  mut_nested_props : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false ∨
    (m.τ.hasBorrows = Bool.true ∧ m.τ.nestedMutShapeOk = Bool.true ∧
      m.τ.noRefInRef = Bool.true ∧ m.τ.containsRegion m.ρ = Bool.false)
  pipe_projs_eq : ∀ r, A_out_ret_pipe r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjBorrows m.ℓ_ret m.τ [r]
  pipe_llbc_eq : ∀ r, llbcDagPendingBorrowsAt r τ v_ret_llbc =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      (L m.ℓ_ret, m.τ)
  out_mem : ∀ r w, w ∈ (A_out_ret_main r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_ret e.v_in) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_ret m.τ)
  out_projs_mem : ∀ r p, p ∈ (A_out_ret_main r).2 ↔
    ∃ b ∈ symBs,
      b.isOwned = Bool.true ∧ b.τ.containsRegion r = Bool.true ∧ p = .projLoans b.σ b.τ [r]
  shrs_nodup : (shrs.map RetShrLeaf.ℓ_ret).Nodup
  projLoans_len : ∀ r, ((A_out_ret_main r).2.filterMap AbsProj.projLoansSlotData?).length =
    (llbcMutProjSlotsAt r τ v_ret_llbc ++ llbcDagRetMutProjSlotsAt r τ v_ret_llbc).length

private theorem hasBorrows_false_imp_flatMut_dag :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.flatMut, hasBorrows_false_imp_flatMut_dag h.1, hasBorrows_false_imp_flatMut_dag h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [Ty.hasBorrows] at h
    simp [Ty.flatMut, h]
  | .adt s, h => by
    dsimp only [Ty.hasBorrows] at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    dsimp only [Ty.flatMut]
    rw [LLBC.AdtSpec.flatMut_eq]
    simp [h.2]

private theorem llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.flatMut = Bool.true → llbcDagRetMutProjSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hf
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    cases v with
    | pair v₀ v₁ =>
      simp [llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt, ih₀ hf.1, ih₁ hf.2]
    | _ => rfl
  | refMut _ τ_in =>
    intro v hf
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    cases v <;> simp [llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt, hf]
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcDagPendingLoansAt_eq_nil_of_flatMut {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.flatMut = Bool.true → llbcDagPendingLoansAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hf
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    cases v with
    | pair v₀ v₁ =>
      simp [llbcDagPendingLoansAt, ih₀ hf.1, ih₁ hf.2]
    | _ => rfl
  | refMut _ τ_in =>
    intro v hf
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    cases v <;> simp [llbcDagPendingLoansAt, hf]
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem llbcDagAdtShrSlotsAt_eq_nil_of_flatMut {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.flatMut = Bool.true → llbcDagAdtShrSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hf
    simp only [Ty.flatMut, Bool.and_eq_true] at hf
    cases v with
    | pair v₀ v₁ =>
      simp [llbcDagAdtShrSlotsAt, ih₀ hf.1, ih₁ hf.2]
    | _ => rfl
  | refMut _ τ_in =>
    intro v hf
    simp only [Ty.flatMut, Bool.not_eq_true'] at hf
    cases v <;> simp [llbcDagAdtShrSlotsAt, hf]
  | bool | int | unit | rawPtr _ | ref _ _ | sum _ _ | adt _ | unsafeCell _ =>
    intro v _; cases v <;> rfl

private theorem retProjOutputDag_extract_flatMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω₀ : State}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {τ : Ty} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    (hret : ProjOutputDag Ω₀ τ v_out A_out_ret_main A_out_ret_pipe)
    (hflat : τ.flatMut = Bool.true)
    (hshr_val : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ v u_pl hv_s S_sym)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup)
    {f_bor f_loan f_pool : FracMap} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (hf_cov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hf_pos : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 → optFracIsPos (f_pool ℓ)) :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v_out v_ret_llbc hv_ret S_sym ∗
      symRawShrBagOf γt S_sym (valAllSymBs v_out) ∗
      shrTokBag γt L S f_pool ls_pool ⊢
      ∃ (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (muts : List RetMutLeaf) (shrs : List RetShrLeaf)
          (symBs : List FnRetSymBLeafDag) (f_pool' : FracMap),
        ⌜RetProjBundleDag L S S_sym τ A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
            f_bor f_loan shrRets muts shrs symBs ∧
          f_pool = FracMap.add (retShrPoolFold shrs) f_pool' ∧
          (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
        rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        shrTokBag γt L S f_pool' ls_pool ∗
        ⌜(∀ r hvs,
            (llbcMutProjSlotsAt r τ v_ret_llbc = [] ∨
              llbcDagRetMutProjSlotsAt r τ v_ret_llbc = []) →
            hvs.length =
              (llbcMutProjSlotsAt r τ v_ret_llbc ++
                llbcDagRetMutProjSlotsAt r τ v_ret_llbc).length →
            (concreteProjMut (GF := GF) γt r
              (llbcMutProjSlotsAt r τ v_ret_llbc ++
                llbcDagRetMutProjSlotsAt r τ v_ret_llbc) hvs ⊢
              absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)) ∧
         (∀ r,
          (rawShrTokBag (GF := GF) γt
              (shrTokAt r (symBs.flatMap FnRetSymBLeafDag.shrRets)) ∗
            concreteProjShr γt r
              (adtShrSlotsAt r τ v_ret_llbc ++ llbcDagAdtShrSlotsAt r τ v_ret_llbc) ⊢
            absProjShrInputs γt S_sym (A_out_ret_main r).2))⌝ := by
  obtain ⟨hp, hP⟩ := projOutputDag_flatMut_to_projOutput hret hflat
  iintro H
  icases (retProjOutput_extract (GF := GF) (γt := γt) hp hshr_val hls_nd hf_cov hf_pos) $$ H with
    ⟨%shrRets, %muts, %shrs, %symBs, %f_pool', ⟨%hb, %hf_eq', %hf_cov', %hf_pos'⟩, Hraw, Hpool', ⟨%hpm, %hps⟩⟩
  have hno_bor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false := fun m hm => by
    have hw : .loanMut m.ℓ_ret m.τ ∈ (A_out_ret_main m.ρ).1 :=
      (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩)
    exact retProjOutput_mut_noBor_ns hp m.ρ _ hw m.ℓ_ret m.τ rfl
  have hfil_nil : ∀ r, (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) = [] := fun r =>
    List.filter_eq_nil_iff.mpr fun m hm => by
      simp [isNestedMutSlot, hno_bor m hm]
  iexists shrRets, muts, shrs, (symBs.map RetSymBLeaf.toDag), f_pool'
  isplitl []
  · ipureintro
    refine ⟨⟨hb.f_loan_empty, hb.f_bor_eq, hb.ty_match.to_tyMatchesLLBCDag,
      by rw [llbcShrLeavesDag_eq_llbcShrLeaves]; exact hb.shr_match,
      by simpa [List.flatMap_map, Function.comp_def, RetSymBLeaf.toDag] using hb.shrRets_perm,
      hb.shr_LS,
      fun b hb_m => by
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb_m
        exact hb.symB_S b₀ hb₀,
      hb.v_in_noBorrowMut, hb.mut_out, hb.mut_llbc,
      fun m hm => .inl (hno_bor m hm),
      fun r => by rw [hP r, hfil_nil r]; rfl,
      fun r => by
        rw [hfil_nil r, List.map_nil]
        exact llbcDagPendingLoansAt_eq_nil_of_flatMut hflat,
      hb.out_mem,
      fun r p => by
        rw [hb.out_projs_mem r p]
        constructor
        · rintro ⟨b, hb_m, h1, h2, h3⟩; exact ⟨b.toDag, List.mem_map_of_mem hb_m, h1, h2, h3⟩
        · rintro ⟨b', hb'_m, h1, h2, h3⟩
          obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb'_m
          exact ⟨b, hb_m, h1, h2, h3⟩,
      hb.shrs_nodup, fun r => ?_⟩,
      hf_eq', hf_cov', hf_pos'⟩
    change ((A_out_ret_main r).2.filterMap AbsProj.projLoansSlotData?).length =
      (llbcMutProjSlotsAt r τ v_ret_llbc ++ llbcDagRetMutProjSlotsAt r τ v_ret_llbc).length
    rw [llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut hflat, List.append_nil]
    exact hb.projLoans_len r
  isplitl [Hraw]; · iexact Hraw
  isplitl [Hpool']; · iexact Hpool'
  · ipureintro
    refine ⟨fun r hvs _ hlen => ?_, fun r => ?_⟩
    · change hvs.length =
        (llbcMutProjSlotsAt r τ v_ret_llbc ++ llbcDagRetMutProjSlotsAt r τ v_ret_llbc).length at hlen
      change concreteProjMut γt r
        (llbcMutProjSlotsAt r τ v_ret_llbc ++ llbcDagRetMutProjSlotsAt r τ v_ret_llbc) hvs ⊢ _
      rw [llbcDagRetMutProjSlotsAt_eq_nil_of_flatMut hflat, List.append_nil] at hlen ⊢
      exact hpm r hvs hlen
    · rw [llbcDagAdtShrSlotsAt_eq_nil_of_flatMut hflat, List.append_nil, List.flatMap_map]
      exact hps r

private theorem symShrLeaves_eq_nil_of_hasRef_false :
    ∀ (τ : Ty) (v : LLBC.Val) (hv : DataVal), τ.hasRef = Bool.false → symShrLeaves τ v hv = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ =>
    intro v hv _; cases v <;> cases hv <;> rfl
  | ref _ _ => intro _ _ h; simp [Ty.hasRef] at h
  | refMut _ _ =>
    intro v hv h
    dsimp only [Ty.hasRef] at h
    cases v <;> simp [symShrLeaves, h]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hv h
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [symShrLeaves]
    exact ⟨ih₀ _ _ h.1, ih₁ _ _ h.2⟩
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v hv h
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> simp [symShrLeaves]
    · exact ih₀ _ _ h.1
    · exact ih₁ _ _ h.2

theorem retProjOutputDag_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω₀ : State}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {τ : Ty} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    (hret : ProjOutputDag Ω₀ τ v_out A_out_ret_main A_out_ret_pipe)
    (hshr_val : ∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ v u_pl hv_s S_sym)
    {ls_pool : List Loan} (hls_nd : ls_pool.Nodup) :
    ∀ {f_bor f_loan f_pool : FracMap} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal},
      (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) →
      (∀ r ℓ v, .loanShr ℓ v ∈ (A_out_ret_main r).1 → optFracIsPos (f_pool ℓ)) →
      OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v_out v_ret_llbc hv_ret S_sym ∗
        symRawShrBagOf γt S_sym (valAllSymBs v_out) ∗
        shrTokBag γt L S f_pool ls_pool ⊢
        ∃ (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
            (muts : List RetMutLeaf) (shrs : List RetShrLeaf)
            (symBs : List FnRetSymBLeafDag) (f_pool' : FracMap),
          ⌜RetProjBundleDag L S S_sym τ A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
              f_bor f_loan shrRets muts shrs symBs ∧
            f_pool = FracMap.add (retShrPoolFold shrs) f_pool' ∧
            (∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
            (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
          rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          shrTokBag γt L S f_pool' ls_pool ∗
          ⌜(∀ r hvs,
              (llbcMutProjSlotsAt r τ v_ret_llbc = [] ∨
                llbcDagRetMutProjSlotsAt r τ v_ret_llbc = []) →
              hvs.length =
                (llbcMutProjSlotsAt r τ v_ret_llbc ++
                  llbcDagRetMutProjSlotsAt r τ v_ret_llbc).length →
              (concreteProjMut (GF := GF) γt r
                (llbcMutProjSlotsAt r τ v_ret_llbc ++
                  llbcDagRetMutProjSlotsAt r τ v_ret_llbc) hvs ⊢
                absProjMutInputs γt S_sym (A_out_ret_main r).2 hvs)) ∧
           (∀ r,
            (rawShrTokBag (GF := GF) γt
                (shrTokAt r (symBs.flatMap FnRetSymBLeafDag.shrRets)) ∗
              concreteProjShr γt r
                (adtShrSlotsAt r τ v_ret_llbc ++ llbcDagAdtShrSlotsAt r τ v_ret_llbc) ⊢
              absProjShrInputs γt S_sym (A_out_ret_main r).2))⌝ := by
  induction hret with
  | @symbolic τ σ hnb hf =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    exact retProjOutputDag_extract_flatMut (.symbolic hnb hf)
      (hasBorrows_false_imp_flatMut_dag hnb) hshr_val hls_nd hf_cov hf_pos
  | @shared ρ' τ' σ ℓ hflat hfs hfl hn ht =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    exact retProjOutputDag_extract_flatMut (.shared hflat hfs hfl hn ht)
      hflat hshr_val hls_nd hf_cov hf_pos
  | @sharedUnfold ρ' τ' ℓ v_in A_in P_in hbor hunf hfl hinner hdisj _ =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    exact retProjOutputDag_extract_flatMut (.sharedUnfold hbor hunf hfl hinner hdisj)
      (Ty.canUnfoldShared_flatMut hunf) hshr_val hls_nd hf_cov hf_pos
  | @«mut» ρ' τ' σ ℓ hnb hfs hfl =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    exact retProjOutputDag_extract_flatMut (.«mut» hnb hfs hfl)
      (by simp [Ty.flatMut, hnb]) hshr_val hls_nd hf_cov hf_pos
  | @symProj τ' σ hbor hflat hfr hhead hn =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    exact retProjOutputDag_extract_flatMut (.symProj hbor hflat hfr hhead hn)
      hflat hshr_val hls_nd hf_cov hf_pos
  | @refMutNested ρ' τ_in ℓ σ hbor hshape hnoSelf _ _ hnoRef =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov _
    dsimp only [OwnValLoanFrac, valAllSymBs, symRawShrBagOf]
    iintro ⟨⟨%v_in_llbc, %hveq, %shrOrig, ⟨%hρ_lk, %hS_sym, %hsym_own, %hsm_orig, %hsz, %hfb, %hfl⟩⟩, Hsb, Hpool⟩
    subst hveq
    irevert Hsb; rw [hS_sym]; dsimp only [SymReal.shrOrig]; iintro ⟨Htok, _⟩
    obtain ⟨shrRets, hsm_r, hmap_eq⟩ :=
      symShrLeaves_to_shrTokMatch_refl_of_nestedMutShapeOk hshape hsym_own hsm_orig
    let m : RetMutLeaf := ⟨ρ', ℓ, L ℓ, τ_in⟩
    let b : FnRetSymBLeafDag := ⟨σ, τ_in, hv_ret, .owned v_in_llbc shrOrig, shrRets, true,
      hnoRef, hshape, hbor, ⟨hsym_own, hsm_orig, hsm_r, hmap_eq.symm, rfl⟩⟩
    have htm_r : TyMatchesLLBCDag τ_in v_in_llbc hv_ret :=
      TyMatchesLLBCDag.of_symTyMatchesOwn hsym_own hshape
    have htm_mut : TyMatchesLLBCDag (.refMut ρ' τ_in) (.borrowMut (L ℓ) v_in_llbc) hv_ret :=
      .mutProj hbor hshape hsym_own
    have hmap_fr : shrOrig.map (fun x => (x.1, x.2.1.toShrFrac, x.2.2)) =
        shrRets.map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
      rw [← hmap_eq, List.map_map]; rfl
    iexists shrRets, [m], [], [b], f_pool
    isplitl []
    · ipureintro
      refine ⟨⟨hfl, hfb, htm_mut, ?_, by simp [b], (by nofun),
        fun b' hb' => by simp only [List.mem_singleton] at hb'; subst hb'; exact hS_sym,
        (by nofun),
        fun r => ?_, fun r => ?_,
        fun m' hm' => by simp only [List.mem_singleton] at hm'; subst hm'; exact .inr ⟨hbor, hshape, hnoRef, hnoSelf⟩,
        fun r => ?_, fun r => ?_, fun r w => ?_, fun r p => ?_, .nil, fun r => ?_⟩,
        (FracMap.empty_add f_pool).symm, hf_cov, fun _ h => h⟩
      · rw [llbcShrLeavesDag_eq_llbcShrLeaves]
        dsimp only [llbcShrLeaves]
        cases hhr : τ_in.hasRef
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have heq_s : symShrLeaves τ_in v_in_llbc hv_ret = [] :=
            symShrLeaves_eq_nil_of_hasRef_false τ_in v_in_llbc hv_ret hhr
          rw [heq_s, SymShrTokMatch.nil_iff] at hsm_orig
          have hr_nil : shrRets = [] := List.map_eq_nil_iff.mp (hmap_eq.trans hsm_orig)
          rw [hr_nil]; exact ShrTokMatch.nil
        · simp only [↓reduceIte]; exact hsm_r
      · by_cases h : ρ' == r
        · have h' : r == ρ' := by rw [beq_iff_eq] at h ⊢; exact h.symm
          simp [m, h, h', activeLoanMutTys]
        · have h' : (r == ρ') = false := Bool.eq_false_iff.mpr fun hc => h (by rw [beq_iff_eq] at hc ⊢; exact hc.symm)
          simp [m, h, h']
      · by_cases h : ρ' = r <;> simp [m, h, llbcLoansAt]
      · by_cases hcr : τ_in.containsRegion r = Bool.true
        · simp [m, isNestedMutSlot, hbor, hshape, hcr]
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp [m, isNestedMutSlot, hbor, hshape, hcf]
      · have hne_or : (ρ' != r) = true ∨ τ_in.containsRegion r = Bool.false := by
          by_cases hcr : τ_in.containsRegion r = Bool.true
          · left; simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          · right; exact Bool.eq_false_iff.mpr hcr
        rcases hne_or with hne | hcf
        · by_cases hcr : τ_in.containsRegion r = Bool.true
          · simp [m, isNestedMutSlot, hbor, hshape, llbcDagPendingBorrowsAt, llbcDagPendingLoansAt, hne, hcr]
          · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
            simp [m, isNestedMutSlot, hbor, hshape, llbcDagPendingBorrowsAt, llbcDagPendingLoansAt, hne, hcf]
        · simp [m, isNestedMutSlot, hbor, hshape, llbcDagPendingBorrowsAt, llbcDagPendingLoansAt, hcf]
      · by_cases h : r = ρ'
        · subst h; simp [m]
        · have h' : ρ' ≠ r := fun hc => h hc.symm
          simp [m, h, h']
      · by_cases hcr : τ_in.containsRegion r = Bool.true <;> simp [hcr, b]
      · simp only [llbcMutProjSlotsAt, List.nil_append, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt]
        by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = true := by
            simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [hcr, hne, hbor, hshape, Bool.and_self, ↓reduceIte, AbsProj.projLoansSlotData?,
            List.filterMap_cons, List.filterMap_nil]
          cases hgb : giveBackDataTy? [r] τ_in <;>
            simp [giveBackDataTyDag?, hgb]
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp [hcf]
    isplitl [Htok]
    · rw [← hmap_fr]
      iapply (symRawShrTokBag_iff_rawShrTokBag (GF := GF) (γt := γt) shrOrig).mp $$ Htok
    isplitl [Hpool]; · iexact Hpool
    · ipureintro
      refine ⟨fun r hvs _ hlen => ?_, fun r => ?_⟩
      · by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = true := by
            simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [llbcMutProjSlotsAt, List.nil_append, llbcDagRetMutProjSlotsAt,
            llbcDagParamMutSlotsAt, hne, hbor, hshape, hcr, Bool.and_self, ↓reduceIte] at hlen ⊢
          cases hgb : giveBackDataTy? [r] τ_in with
          | none =>
            have hgb' : giveBackDataTyDag? [r] τ_in = none := hgb
            simp only [hgb', Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hlen ⊢
            cases hvs with
            | nil => dsimp only [absProjMutInputs]; rw [hgb]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            have hgb' : (giveBackDataTyDag? [r] τ_in).isSome = Bool.true := by
              change (giveBackDataTy? [r] τ_in).isSome = Bool.true; simp [hgb]
            simp only [hgb', ↓reduceIte, List.length_cons, List.length_nil] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [concreteProjMut, absProjMutInputs, projMutAtom]
                rw [hS_sym, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp only [llbcMutProjSlotsAt, List.nil_append, llbcDagRetMutProjSlotsAt,
            llbcDagParamMutSlotsAt, hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hlen ⊢
          cases hvs with
          | nil => dsimp only [absProjMutInputs]; iintro _; ipureintro; trivial
          | cons _ _ => simp at hlen
      · simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, b,
          adtShrSlotsAt, llbcDagAdtShrSlotsAt]
        by_cases hcr : τ_in.containsRegion r = Bool.true
        · have hne : (ρ' != r) = true := by
            simp only [bne_iff_ne, ne_eq]; intro heq; subst heq; rw [hnoSelf] at hcr; cases hcr
          simp only [hcr, hne, hbor, hshape, Bool.and_self, ↓reduceIte, absProjShrInputs, projShrAtom]
          rw [hS_sym]; dsimp only [SymReal.shrOrig, SymReal.lv]; rw [← hmap_eq]
          iintro ⟨Hraw, Hconc⟩
          isplitl [Hraw Hconc]
          · have hsm_dag : ShrTokMatch shrRets (llbcShrLeavesDag τ_in v_in_llbc hv_ret) := by
              rw [llbcShrLeavesDag_eq_llbcShrLeaves]; exact hsm_r
            iapply (projResShr_iff_rawShrTokBag_concreteProjShr_of_nestedMutShapeOk
              (γt := γt) (r := r) htm_r hshape hsm_dag).mpr
            iframe Hraw Hconc
          · ipureintro; trivial
        · have hcf : τ_in.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
          simp only [hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, absProjShrInputs]
          iintro _; ipureintro; trivial
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro f_bor f_loan f_pool v_ret_llbc hv_ret hf_cov hf_pos
    dsimp only [OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, ⟨%hveq, %hheq, %hfb, %hfl⟩, Hv₀, Hv₁⟩, Hsb, Hpool⟩
    subst hveq hheq
    icases (symRawShrBagOf_append _ _).mp $$ Hsb with ⟨Hsb₀, Hsb₁⟩
    icases ih₀ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_left _ hm))
      hf_cov (fun r ℓ v hm => hf_pos r ℓ v (List.mem_append_left _ hm)) $$ [Hv₀ Hsb₀ Hpool] with
      ⟨%xr₀, %m₀, %sh₀, %sb₀, %f_pool₁, ⟨%hb₀, %hf_eq₀, %hf_cov₀, %hf_pos₀⟩, Hraw₀, Hpool₁, ⟨%hpm₀, %hps₀⟩⟩
    · iframe Hv₀ Hsb₀ Hpool
    icases ih₁ (fun r ℓ v hm => hshr_val r ℓ v (List.mem_append_right _ hm))
      hf_cov₀ (fun r ℓ v hm => hf_pos₀ ℓ (hf_pos r ℓ v (List.mem_append_right _ hm))) $$ [Hv₁ Hsb₁ Hpool₁] with
      ⟨%xr₁, %m₁, %sh₁, %sb₁, %f_pool₂, ⟨%hb₁, %hf_eq₁, %hf_cov₁, %hf_pos₁⟩, Hraw₁, Hpool₂, ⟨%hpm₁, %hps₁⟩⟩
    · iframe Hv₁ Hsb₁ Hpool₁
    iexists xr₀ ++ xr₁, m₀ ++ m₁, sh₀ ++ sh₁, sb₀ ++ sb₁, f_pool₂
    isplitl []
    · ipureintro
      refine ⟨⟨by rw [hfl, hb₀.f_loan_empty, hb₁.f_loan_empty, FracMap.empty_add],
        by rw [hfb, hb₀.f_bor_eq, hb₁.f_bor_eq, retShrEnvFold_append],
        .pair hb₀.ty_match hb₁.ty_match,
        by
          have h0 := hb₀.shr_match; have h1 := hb₁.shr_match
          rw [llbcShrLeavesDag_eq_llbcShrLeaves] at h0 h1 ⊢
          exact h0.append h1,
        ?_,
        fun e he => (List.mem_append.mp he).elim (hb₀.shr_LS e) (hb₁.shr_LS e),
        fun b hb => (List.mem_append.mp hb).elim (hb₀.symB_S b) (hb₁.symB_S b),
        fun e he => (List.mem_append.mp he).elim (hb₀.v_in_noBorrowMut e) (hb₁.v_in_noBorrowMut e),
        fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
        fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
        fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_nested_props m) (hb₁.mut_nested_props m),
        fun r => by simp [List.filter_append, hb₀.pipe_projs_eq r, hb₁.pipe_projs_eq r],
        fun r => by simp [llbcDagPendingBorrowsAt, llbcDagPendingLoansAt, List.filter_append,
          hb₀.pipe_llbc_eq r, hb₁.pipe_llbc_eq r],
        ?_, ?_, ?_, ?_⟩,
        by rw [retShrPoolFold_append, FracMap.add_assoc, ← hf_eq₁, hf_eq₀],
        hf_cov₁, fun ℓ hp => hf_pos₁ ℓ (hf_pos₀ ℓ hp)⟩
      · refine (List.Perm.append hb₀.shrRets_perm hb₁.shrRets_perm).trans ?_
        rw [List.map_append, List.flatMap_append]
        simpa [List.append_assoc] using
          (List.Perm.append (.refl _) (List.perm_append_comm_assoc _ _ _))
      · intro r w; rw [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
        constructor
        · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
          · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
          · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
          · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
        · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
          · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
          · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
      · intro r p; rw [List.mem_append, hb₀.out_projs_mem r p, hb₁.out_projs_mem r p]
        constructor
        · rintro (⟨b, h, h1, h2, h3⟩ | ⟨b, h, h1, h2, h3⟩)
          · exact ⟨b, List.mem_append_left _ h, h1, h2, h3⟩
          · exact ⟨b, List.mem_append_right _ h, h1, h2, h3⟩
        · rintro ⟨b, hb, h1, h2, h3⟩
          exact (List.mem_append.mp hb).elim (fun h => .inl ⟨b, h, h1, h2, h3⟩) (fun h => .inr ⟨b, h, h1, h2, h3⟩)
      · rw [List.map_append, List.nodup_append]
        refine ⟨hb₀.shrs_nodup, hb₁.shrs_nodup, fun _ ha _ hb heq => ?_⟩
        obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
        have hlo₀ : AbsMapDag.containsLoan A₀ a.ℓ_ret :=
          ⟨a.ρ, .inl ⟨.loanShr a.ℓ_ret a.v_in,
            (hb₀.out_mem a.ρ _).mpr (.inl ⟨a, ha_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        have hlo₁ : AbsMapDag.containsLoan A₁ b.ℓ_ret :=
          ⟨b.ρ, .inl ⟨.loanShr b.ℓ_ret b.v_in,
            (hb₁.out_mem b.ρ _).mpr (.inl ⟨b, hb_m, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩
        exact (hdisj.2 a.ℓ_ret (.inr (.inl hlo₀))).2.1 (heq ▸ hlo₁)
      · intro r
        simp only [List.filterMap_append, List.length_append, llbcMutProjSlotsAt,
          llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt]
        have h0 := hb₀.projLoans_len r; have h1 := hb₁.projLoans_len r
        dsimp only [llbcDagRetMutProjSlotsAt] at h0 h1
        rw [h0, h1]; simp only [List.length_append]; omega
    isplitl [Hraw₀ Hraw₁]
    · rw [List.map_append]; iapply (rawShrTokBag_append (γt := γt) _ _).mpr; iframe Hraw₀ Hraw₁
    isplitl [Hpool₂]; · iexact Hpool₂
    · ipureintro
      refine ⟨fun r hvs hdual hlen => ?_, fun r => ?_⟩
      · dsimp only [llbcMutProjSlotsAt, llbcDagRetMutProjSlotsAt, llbcDagParamMutSlotsAt] at hdual hlen ⊢
        rcases hdual with hm_nil | hn_nil
        · obtain ⟨hm0, hm1⟩ := List.append_eq_nil_iff.mp hm_nil
          have hlen0 := hb₀.projLoans_len r
          dsimp only [llbcDagRetMutProjSlotsAt] at hlen0
          rw [hm0, List.nil_append] at hlen0
          rw [hm0, hm1, List.nil_append, List.nil_append] at hlen ⊢
          exact concreteProjMut_ent_absProjMutInputs_append hlen0
            (fun hvs₀ hl₀ => by
              have h' := hpm₀ r hvs₀ (.inl hm0) (by simpa [hm0] using hl₀)
              simpa [hm0] using h')
            (fun hvs₁ hl₁ => by
              have h' := hpm₁ r hvs₁ (.inl hm1) (by simpa [hm1] using hl₁)
              simpa [hm1] using h')
            hvs hlen
        · obtain ⟨hn0, hn1⟩ := List.append_eq_nil_iff.mp hn_nil
          have hlen0 := hb₀.projLoans_len r
          dsimp only [llbcDagRetMutProjSlotsAt] at hlen0
          rw [hn0, List.append_nil] at hlen0
          rw [hn0, hn1, List.append_nil, List.append_nil] at hlen ⊢
          exact concreteProjMut_ent_absProjMutInputs_append hlen0
            (fun hvs₀ hl₀ => by
              have h' := hpm₀ r hvs₀ (.inr hn0) (by simpa [hn0] using hl₀)
              simpa [hn0] using h')
            (fun hvs₁ hl₁ => by
              have h' := hpm₁ r hvs₁ (.inr hn1) (by simpa [hn1] using hl₁)
              simpa [hn1] using h')
            hvs hlen
      · simp only [List.flatMap_append, adtShrSlotsAt, llbcDagAdtShrSlotsAt]
        have hshr_app : shrTokAt r (sb₀.flatMap FnRetSymBLeafDag.shrRets ++ sb₁.flatMap FnRetSymBLeafDag.shrRets) =
            shrTokAt r (sb₀.flatMap FnRetSymBLeafDag.shrRets) ++
              shrTokAt r (sb₁.flatMap FnRetSymBLeafDag.shrRets) := by
          simp [shrTokAt, List.filter_append, List.map_append]
        iintro ⟨Hraw, Hconc⟩
        rw [hshr_app]
        icases (rawShrTokBag_append (γt := γt) _ _).mp $$ Hraw with ⟨Hraw₀, Hraw₁⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hconc with ⟨Hc_m, Hc_n⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hc_m with ⟨Hm₀, Hm₁⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hc_n with ⟨Hn₀, Hn₁⟩
        iapply (absProjShrInputs_append (A₀ r).2 (A₁ r).2).mpr
        isplitl [Hraw₀ Hm₀ Hn₀]
        · iapply (hps₀ r); isplitl [Hraw₀]; · iexact Hraw₀
          · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hm₀ Hn₀
        · iapply (hps₁ r); isplitl [Hraw₁]; · iexact Hraw₁
          · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hm₁ Hn₁

end DagRetExtract

/-! ## Section 2: `remLinksResDag`, `permMainDag{In,Out}`, & `InitParamsBundleDag` -/

section DagLinksAndPerms

theorem mutBeforeSymProjDag_split :
    ∀ {ls : List InternalLink},
      InternalLink.mutBeforeSymProjDag ls = Bool.true →
      ∃ ls_mut ls_sym,
        ls = ls_mut ++ ls_sym ∧
        (∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
          (τ.hasBorrows = Bool.false ∨
            (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true ∧ τ.hasShrBorrows = Bool.false))) ∧
        (∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ ∧ τ.hasShrBorrows = Bool.false)
  | [], _ => ⟨[], [], rfl, nofun, nofun⟩
  | .mutLoan ℓ τ :: rest, h => by
    simp only [InternalLink.mutBeforeSymProjDag, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at h
    obtain ⟨ls_m, ls_s, rfl, hm, hs⟩ := mutBeforeSymProjDag_split h.2
    refine ⟨.mutLoan ℓ τ :: ls_m, ls_s, rfl, fun l hl => ?_, hs⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · refine ⟨ℓ, τ, rfl, ?_⟩
      rcases h.1 with hnb | ⟨hsh, hns⟩
      · exact .inl hnb
      · cases hb : τ.hasBorrows
        · exact .inl rfl
        · exact .inr ⟨rfl, hsh, hns⟩
    · exact hm l hl'
  | .symProj σ τ :: rest, h => by
    simp only [InternalLink.mutBeforeSymProjDag, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true] at h
    refine ⟨[], .symProj σ τ :: rest, rfl, nofun, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact ⟨σ, τ, rfl, h.1⟩
    · have h1 := h.2 l hl'
      cases l with
      | mutLoan _ _ => cases h1
      | symProj σ' τ' =>
        simp only [Bool.not_eq_true'] at h1
        exact ⟨σ', τ', rfl, h1⟩

noncomputable def remLinkAtomDag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar)
    (l : InternalLink) (hv : DataVal) : IProp GF :=
  match l with
  | .mutLoan ℓ τ =>
      if isNestedMutSlot τ then
        iprop(∃ (v_llbc : LLBC.Val) (shr : ShrList),
          (L ℓ ↦mut[γt] v_llbc) ∗ symRawShrTokBag γt shr ∗
          ⌜SymTyMatchesOwn τ v_llbc hv ∧ SymShrTokMatch shr (symShrLeaves τ v_llbc hv)⌝)
      else
        iprop(∃ v_llbc : LLBC.Val, (L ℓ ↦mut[γt] v_llbc) ∗ ⌜OwnPlainValTy τ v_llbc hv⌝)
  | .symProj σ τ =>
      iprop(projMutAtom γt S_sym σ τ [r] hv ∗ projShrAtom γt S_sym σ τ [r])

noncomputable def remLinksResDag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar) :
    List InternalLink → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | l :: ls, hvs =>
      match l.dataTy r with
      | some _ =>
          match hvs with
          | hv :: hvs' => iprop(remLinkAtomDag γt L S_sym r l hv ∗ remLinksResDag γt L S_sym r ls hvs')
          | [] => iprop(False)
      | none => remLinksResDag γt L S_sym r ls hvs
  | [], _ :: _ => iprop(False)

theorem remLinksResDag_append {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx) (r : RegionVar) :
    ∀ {ls₀ ls₁ : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls₀, (l.dataTy r).isSome = Bool.true) →
      (ls₀.filterMap (InternalLink.dataTy r)).length ≤ hvs.length →
      remLinksResDag (GF := GF) γt L S_sym r (ls₀ ++ ls₁) hvs ⊣⊢
        remLinksResDag γt L S_sym r ls₀ (hvs.take (ls₀.filterMap (InternalLink.dataTy r)).length) ∗
          remLinksResDag γt L S_sym r ls₁ (hvs.drop (ls₀.filterMap (InternalLink.dataTy r)).length)
  | [], ls₁, hvs, _, _ => by
    simp only [List.nil_append, List.filterMap_nil, List.length_nil,
      List.take_zero, List.drop_zero, remLinksResDag]
    exact BI.emp_sep.symm
  | l :: ls₀, ls₁, hvs, hvalid, hlen => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid l (.head _))
    cases hvs with
    | nil => simp [hdty] at hlen
    | cons hv hvs' =>
      simp only [List.cons_append, remLinksResDag, hdty, List.filterMap_cons, List.length_cons,
        List.take_succ_cons, List.drop_succ_cons]
      have hlen' : (ls₀.filterMap (InternalLink.dataTy r)).length ≤ hvs'.length := by
        simp [hdty] at hlen; omega
      exact (BI.sep_congr_right
        (remLinksResDag_append γt L S_sym r (fun q hq => hvalid q (.tail _ hq)) hlen')).trans
        BI.sep_assoc.symm

theorem remLinksResDag_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx)
    (r : RegionVar) :
    ∀ {ls : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls, (l.dataTy r).isSome = Bool.true) →
      remLinksResDag (GF := GF) γt L S_sym r ls hvs ⊢
        remLinksResDag γt L S_sym r ls hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (ls.filterMap (InternalLink.dataTy r))⌝
  | [], [], _ => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], _ :: _, _ => by dsimp only [remLinksResDag]; iintro H; iexfalso; iexact H
  | l :: ls, [], hvalid => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid l (.head _))
    dsimp only [remLinksResDag]; rw [hdty]; iintro H; iexfalso; iexact H
  | l :: ls, hv :: hvs, hvalid => by
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hvalid l (.head _))
    dsimp only [remLinksResDag]; rw [hdty]
    simp only [List.filterMap_cons, hdty]
    iintro ⟨Hhd, Htl⟩
    icases remLinksResDag_extract_dataValHasTy γt L S_sym r
      (fun q hq => hvalid q (.tail _ hq)) $$ Htl with ⟨Htl', %hfa⟩
    cases l with
    | mutLoan ℓ τ =>
      dsimp only [InternalLink.dataTy] at hdty; cases hdty
      irevert Hhd; dsimp only [remLinkAtomDag]
      by_cases hn : isNestedMutSlot τ = Bool.true
      · simp only [hn, ↓reduceIte]
        iintro ⟨%v_l, %shr, Hmut, Hbag, %⟨hsym, hsm⟩⟩
        have hdv : DataValHasTy hv (eraseTyData τ) := hsym.valHasType
        isplitl [Hmut Hbag Htl']
        · isplitl [Hmut Hbag]
          · iexists v_l, shr; iframe Hmut Hbag; ipureintro; exact ⟨hsym, hsm⟩
          · iexact Htl'
        · ipureintro; exact .cons hdv hfa
      · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%v_l, Hmut, %hown⟩
        have hdv : DataValHasTy hv (eraseTyData τ) := hown.valHasType
        isplitl [Hmut Htl']
        · isplitl [Hmut]
          · iexists v_l; isplitl [Hmut]; · iexact Hmut
            · ipureintro; exact hown
          · iexact Htl'
        · ipureintro; exact .cons hdv hfa
    | symProj σ τ =>
      dsimp only [InternalLink.dataTy] at hdty
      irevert Hhd; dsimp only [remLinkAtomDag]; iintro ⟨Hpm, Hps⟩
      ihave Hpm' : projMutAtom γt S_sym σ τ [r] hv ∗ ⌜DataValHasTy hv dty⌝ $$ [Hpm]
      · dsimp only [projMutAtom]
        cases hS : S_sym σ with
        | none => iexfalso; iexact Hpm
        | some r_s =>
          have hgb : giveBackDataTy [r] τ = dty := by simp [giveBackDataTy, hdty]
          ihave Hpm_c : concreteProjMut γt r [(τ, r_s.lv)] [hv] ∗
              ⌜List.Forall₂ DataValHasTy [hv] ([(τ, r_s.lv)].map fun p => giveBackDataTy [r] p.1)⌝ $$ [Hpm]
          · iapply concreteProjMut_extract_dataValHasTy
            dsimp only [concreteProjMut]
            isplitl [Hpm]; · iexact Hpm
            · ipureintro; trivial
          icases Hpm_c with ⟨Hpm_c', %hfa_c⟩
          have hdef : concreteProjMut (GF := GF) γt r [(τ, r_s.lv)] [hv] ⊢
              iprop(ProjResMut γt [r] τ r_s.lv hv ∗ ⌜True⌝) := by
            dsimp only [concreteProjMut]; iintro H; iexact H
          icases hdef $$ Hpm_c' with ⟨Hpm_r, _⟩
          cases hfa_c with
          | cons hdv _ =>
            dsimp only at hdv; rw [hgb] at hdv
            isplitl [Hpm_r]; · iexact Hpm_r
            · ipureintro; exact hdv
      icases Hpm' with ⟨Hpm'', %hdv⟩
      isplitl [Hpm'' Hps Htl']
      · isplitl [Hpm'' Hps]
        · isplitl [Hpm'']; · iexact Hpm''
          · iexact Hps
        · iexact Htl'
      · ipureintro; exact .cons hdv hfa

theorem absMutBorrowOutputsNested_to_remLinksResDag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {ctx₁ : NestedResCtx GF} {r : RegionVar} :
    ∀ {ls : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
        (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true))) →
      absMutBorrowOutputsNested (GF := GF) γt L ctx₁
          (ls.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none) hvs ⊢
        remLinksResDag γt L S_sym r ls hvs
  | [], [], _ => .rfl
  | [], _ :: _, _ => BI.false_elim
  | l :: ls, hvs, hl => by
    obtain ⟨ℓ, τ, rfl, hτ⟩ := hl l (.head _)
    have htl := fun q hq => hl q (.tail _ hq)
    cases hvs with
    | nil =>
      dsimp only [List.filterMap_cons, absMutBorrowOutputsNested]
      exact BI.false_elim
    | cons hv hvs =>
      dsimp only [List.filterMap_cons, absMutBorrowOutputsNested, remLinksResDag,
        InternalLink.dataTy, remLinkAtomDag]
      rcases hτ with hnb | ⟨hb, hsh⟩
      · have hnf : isNestedMutSlot τ = Bool.false := by simp [isNestedMutSlot, hnb]
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        exact BI.sep_mono .rfl (absMutBorrowOutputsNested_to_remLinksResDag htl)
      · have hnt : isNestedMutSlot τ = Bool.true := by simp [isNestedMutSlot, hb, hsh]
        simp only [hnt, ↓reduceIte]
        refine BI.sep_mono ?_ (absMutBorrowOutputsNested_to_remLinksResDag htl)
        iintro ⟨%v_new, %shr_new, Hpt, Hbag, _Hbor, %hp⟩
        iexists v_new, shr_new
        iframe Hpt Hbag
        ipureintro; exact hp

theorem absProjOutputs_to_remLinksResDag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls, ∃ σ τ, l = .symProj σ τ) →
      (∀ l ∈ ls, (l.dataTy r).isSome = Bool.true) →
      absProjMutOutputs (GF := GF) γt S_sym (ls.flatMap (InternalLink.pipeProjs r)) hvs ∗
        absProjShrOutputs γt S_sym (ls.flatMap (InternalLink.pipeProjs r)) ⊢
        remLinksResDag γt L S_sym r ls hvs
  | [], [], _, _ => by
    simp only [List.flatMap_nil, absProjMutOutputs, absProjShrOutputs, remLinksResDag]
    iintro _; ipureintro; trivial
  | [], _ :: _, _, _ => by
    simp only [List.flatMap_nil, absProjMutOutputs]
    iintro ⟨H, _⟩; iexfalso; iexact H
  | l :: ls, hvs, hsym, hval => by
    obtain ⟨σ, τ, rfl⟩ := hsym l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hval (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    cases hvs with
    | nil =>
      simp only [List.flatMap_cons, InternalLink.pipeProjs, List.singleton_append,
        absProjMutOutputs]
      rw [hdty]
      iintro ⟨H, _⟩; iexfalso; iexact H
    | cons hv hvs =>
      simp only [List.flatMap_cons, InternalLink.pipeProjs, List.singleton_append,
        absProjMutOutputs, absProjShrOutputs, remLinksResDag, InternalLink.dataTy, remLinkAtomDag]
      rw [hdty]
      iintro ⟨⟨Hpm, Hpm_tl⟩, ⟨Hps, Hps_tl⟩⟩
      isplitl [Hpm Hps]
      · isplitl [Hpm]; · iexact Hpm
        · iexact Hps
      · iapply (absProjOutputs_to_remLinksResDag
          (fun q hq => hsym q (.tail _ hq)) (fun q hq => hval q (.tail _ hq)))
        iframe Hpm_tl Hps_tl

theorem remLinksResDag_to_absMutLoanInputsNested {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls, ∃ ℓ τ, l = .mutLoan ℓ τ) →
      remLinksResDag (GF := GF) γt L S_sym r ls hvs ⊢
        ∃ nestedIns : List (LLBC.Val × ShrList),
          absMutLoanInputsNested γt L
            (ls.filterMap fun l => match l with | .mutLoan ℓ τ => some (ℓ, τ) | _ => none)
            hvs nestedIns
  | [], [], _ => by
    iintro _; iexists []; dsimp only [List.filterMap_nil, absMutLoanInputsNested]; ipureintro; trivial
  | [], _ :: _, _ => by
    dsimp only [remLinksResDag]; iintro H; iexfalso; iexact H
  | l :: ls, [], hl => by
    obtain ⟨ℓ, τ, rfl⟩ := hl l (.head _)
    dsimp only [remLinksResDag, InternalLink.dataTy]
    iintro H; iexfalso; iexact H
  | l :: ls, hv :: hvs, hl => by
    obtain ⟨ℓ, τ, rfl⟩ := hl l (.head _)
    have htl := fun q hq => hl q (.tail _ hq)
    dsimp only [remLinksResDag, InternalLink.dataTy, remLinkAtomDag, List.filterMap_cons]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      iintro ⟨⟨%v_l, %shr, Hpt, Hbag, %hp⟩, Htl⟩
      icases (remLinksResDag_to_absMutLoanInputsNested htl) $$ Htl with ⟨%nis_tl, Hni_tl⟩
      iexists (v_l, shr) :: nis_tl
      dsimp only [absMutLoanInputsNested]
      simp only [hn, ↓reduceIte]
      isplitl [Hpt Hbag]
      · iframe Hpt Hbag; ipureintro; exact hp
      · iexact Hni_tl
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases (remLinksResDag_to_absMutLoanInputsNested htl) $$ Htl with ⟨%nis_tl, Hni_tl⟩
      iexists nis_tl
      dsimp only [absMutLoanInputsNested]
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      isplitl [Hhd]; · iexact Hhd
      · iexact Hni_tl

theorem remLinksResDag_to_absProjInputs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {r : RegionVar} :
    ∀ {ls : List InternalLink} {hvs : List DataVal},
      (∀ l ∈ ls, ∃ σ τ, l = .symProj σ τ) →
      (∀ l ∈ ls, (l.dataTy r).isSome = Bool.true) →
      remLinksResDag (GF := GF) γt L S_sym r ls hvs ⊢
        absProjMutInputs γt S_sym (ls.flatMap (InternalLink.mainProjs r)) hvs ∗
          absProjShrInputs γt S_sym (ls.flatMap (InternalLink.mainProjs r))
  | [], [], _, _ => by
    simp only [remLinksResDag, List.flatMap_nil, absProjMutInputs, absProjShrInputs]
    iintro _
    isplitl [] <;> (ipureintro; trivial)
  | [], _ :: _, _, _ => by
    dsimp only [remLinksResDag]; exact BI.false_elim
  | l :: ls, [], hl, hval => by
    obtain ⟨σ, τ, rfl⟩ := hl l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hval (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    dsimp only [remLinksResDag, InternalLink.dataTy]; rw [hdty]
    exact BI.false_elim
  | l :: ls, hv :: hvs, hl, hval => by
    obtain ⟨σ, τ, rfl⟩ := hl l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hval (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    simp only [remLinksResDag, InternalLink.dataTy, remLinkAtomDag,
      List.flatMap_cons, InternalLink.mainProjs, List.singleton_append,
      absProjMutInputs, absProjShrInputs]
    rw [hdty]
    iintro ⟨⟨Hpm, Hps⟩, Htl⟩
    icases (remLinksResDag_to_absProjInputs (fun q hq => hl q (.tail _ hq))
      (fun q hq => hval q (.tail _ hq))) $$ Htl with ⟨Hpm_tl, Hps_tl⟩
    isplitl [Hpm Hpm_tl]
    · isplitl [Hpm]; · iexact Hpm
      · iexact Hpm_tl
    · isplitl [Hps]; · iexact Hps
      · iexact Hps_tl

theorem absMutLoanInputsNested_append_split {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs₀ hvs₁ : List DataVal} {ni₀ ni₁ : List (LLBC.Val × ShrList)},
      slots₀.length = hvs₀.length →
      absMutLoanInputsNested (GF := GF) γt L slots₀ hvs₀ ni₀ ∗
        absMutLoanInputsNested γt L slots₁ hvs₁ ni₁ ⊢
        absMutLoanInputsNested γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ni₀ ++ ni₁)
  | [], slots₁, [], hvs₁, [], ni₁, _ => by
    dsimp only [absMutLoanInputsNested, List.nil_append]
    exact BI.emp_sep.1
  | [], _, [], _, _ :: _, _, _ => by
    dsimp only [absMutLoanInputsNested]
    iintro ⟨H, _⟩; iexfalso; iexact H
  | [], _, _ :: _, _, _, _, hlen | _ :: _, _, [], _, _, _, hlen => by simp at hlen
  | (ℓ, τ) :: slots₀, slots₁, hv :: hvs₀, hvs₁, ni₀, ni₁, hlen => by
    dsimp only [List.cons_append, absMutLoanInputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases ni₀ with
      | nil => iintro ⟨H, _⟩; iexfalso; iexact H
      | cons p ni₀' =>
        dsimp only [List.cons_append]
        iintro ⟨⟨Hhd, Htl0⟩, Htl1⟩
        isplitl [Hhd]; · iexact Hhd
        · iapply (absMutLoanInputsNested_append_split (Nat.succ.inj hlen))
          iframe Htl0 Htl1
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨Hhd, Htl0⟩, Htl1⟩
      isplitl [Hhd]; · iexact Hhd
      · iapply (absMutLoanInputsNested_append_split (Nat.succ.inj hlen))
        iframe Htl0 Htl1

theorem absNestedLoanResiduals_drop_suffix {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs₀ hvs₁ : List DataVal} {ni₀ ni₁ : List (LLBC.Val × ShrList)},
      slots₀.length = hvs₀.length →
      (slots₀.filter fun p => isNestedMutSlot p.2).length = ni₀.length →
      absNestedLoanResiduals (GF := GF) ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) (ni₀ ++ ni₁) ⊢
        absNestedLoanResiduals ctx slots₀ hvs₀ ni₀
  | [], slots₁, [], hvs₁, [], ni₁, _, _ => by
    dsimp only [absNestedLoanResiduals]; exact BI.affine
  | [], _, [], _, _ :: _, _, _, hnl => by simp at hnl
  | [], _, _ :: _, _, _, _, hlen, _ | _ :: _, _, [], _, _, _, hlen, _ => by simp at hlen
  | (ℓ, τ) :: slots₀, slots₁, hv :: hvs₀, hvs₁, ni₀, ni₁, hlen, hnl => by
    dsimp only [List.cons_append, absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      simp only [List.filter_cons, hn, ↓reduceIte, List.length_cons] at hnl
      cases ni₀ with
      | nil => simp at hnl
      | cons p ni₀' =>
        dsimp only [List.cons_append]
        exact BI.sep_mono .rfl (absNestedLoanResiduals_drop_suffix (Nat.succ.inj hlen) (Nat.succ.inj hnl))
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hnl
      exact absNestedLoanResiduals_drop_suffix (Nat.succ.inj hlen) hnl

theorem absMutBorrowOutputsNested_append_split {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs₀ hvs₁ : List DataVal},
      slots₀.length = hvs₀.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx (slots₀ ++ slots₁) (hvs₀ ++ hvs₁) ⊢
        absMutBorrowOutputsNested γt L ctx slots₀ hvs₀ ∗
          absMutBorrowOutputsNested γt L ctx slots₁ hvs₁
  | [], slots₁, [], hvs₁, _ => by
    dsimp only [List.nil_append, absMutBorrowOutputsNested]
    exact BI.emp_sep.2
  | [], _, _ :: _, _, hlen | _ :: _, _, [], _, hlen => by simp at hlen
  | (ℓ, τ) :: slots₀, slots₁, hv :: hvs₀, hvs₁, hlen => by
    dsimp only [List.cons_append, absMutBorrowOutputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases (absMutBorrowOutputsNested_append_split (Nat.succ.inj hlen)) $$ Htl with ⟨Htl0, Htl1⟩
      isplitl [Hhd Htl0]
      · isplitl [Hhd]; · iexact Hhd
        · iexact Htl0
      · iexact Htl1
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases (absMutBorrowOutputsNested_append_split (Nat.succ.inj hlen)) $$ Htl with ⟨Htl0, Htl1⟩
      isplitl [Hhd Htl0]
      · isplitl [Hhd]; · iexact Hhd
        · iexact Htl0
      · iexact Htl1

theorem concreteAbsMutOutputsDag_of_absMutBorrowOutputsNested
    {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {borrowsOut : List (LLBC.Loan × Ty)} {hvs : List DataVal}
    {muts : List InitMutLeaf}
    (hmut_llbc : borrowsOut = muts.map fun m => (m.ℓ_pl, m.τ))
    (hL_mut : ∀ m ∈ muts, L m.ℓ_ext = m.ℓ_pl)
    (hresBor : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true →
      ∀ v shr, ctx₁.resBor m.ℓ_ext v shr ⊢ resBor m.ℓ_pl v shr) :
    absMutBorrowOutputsNested (GF := GF) γt L ctx₁ (muts.map fun m => (m.ℓ_ext, m.τ)) hvs ⊢
      concreteAbsMutOutputsDag γt resBor borrowsOut hvs := by
  subst hmut_llbc
  induction muts generalizing hvs with
  | nil =>
    cases hvs with
    | nil => exact .rfl
    | cons _ _ => exact BI.false_elim
  | cons m ms ih =>
    cases hvs with
    | nil => exact BI.false_elim
    | cons hv hvs' =>
      have hL_m := hL_mut m (.head _)
      simp only [List.map_cons, absMutBorrowOutputsNested, concreteAbsMutOutputsDag]
      by_cases hn : isNestedMutSlot m.τ = Bool.true
      · simp only [hn, ↓reduceIte]
        iintro ⟨⟨%v_new, %shr_new, Hpt, Hbag, Hbor, %hp⟩, Htl⟩
        isplitl [Hpt Hbag Hbor]
        · iexists v_new, shr_new
          isplitl [Hpt]
          · rw [← hL_m]; iexact Hpt
          isplitl [Hbag]
          · iexact Hbag
          isplitl [Hbor]
          · iapply (hresBor m (.head _) hn v_new shr_new); iexact Hbor
          · ipureintro; exact hp
        · iapply (ih (fun q hq => hL_mut q (.tail _ hq)) (fun q hq => hresBor q (.tail _ hq)))
          iexact Htl
      · have hnf : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr hn
        simp only [hnf, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨⟨%v_out, Hpt, %hp⟩, Htl⟩
        isplitl [Hpt]
        · iexists v_out; rw [← hL_m]; isplitl [Hpt]; · iexact Hpt
          · ipureintro; exact hp
        · iapply (ih (fun q hq => hL_mut q (.tail _ hq)) (fun q hq => hresBor q (.tail _ hq)))
          iexact Htl

theorem llbcMutProjSlotsAt_map_giveBackDataTy_dag {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      TyMatchesLLBCDag τ v_llbc hv →
      (llbcMutProjSlotsAt r τ v_llbc).map (fun p => giveBackDataTy [r] p.1) = τ.projMutDataTysAt r
  | _, _, _, .plain hnb _ => by
    have h1 : ∀ {τ₀ : Ty} {v₀ : LLBC.Val}, τ₀.hasBorrows = Bool.false →
        llbcMutProjSlotsAt r τ₀ v₀ = [] := by
      intro τ₀ v₀ ht
      induction τ₀ generalizing v₀ with
      | pair τa τb iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        cases v₀ with
        | pair va vb => simp [llbcMutProjSlotsAt, iha ht.1, ihb ht.2]
        | _ => rfl
      | sum _ _ | adt _ => cases v₀ <;> simp [llbcMutProjSlotsAt, giveBackDataTy?_eq_none_of_hasBorrows_false [r] ht]
      | _ => cases v₀ <;> rfl
    have h2 : ∀ {τ₀ : Ty}, τ₀.hasBorrows = Bool.false → τ₀.projMutDataTysAt r = [] := by
      intro τ₀ ht
      induction τ₀ with
      | pair τa τb iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.projMutDataTysAt, iha ht.1, ihb ht.2]
      | sum _ _ | adt _ => simp [Ty.projMutDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [r] ht]
      | _ => rfl
    rw [h1 hnb, h2 hnb]; rfl
  | _, _, _, .pair h₀ h₁ => by
    simp [llbcMutProjSlotsAt, Ty.projMutDataTysAt, List.map_append,
      llbcMutProjSlotsAt_map_giveBackDataTy_dag h₀,
      llbcMutProjSlotsAt_map_giveBackDataTy_dag h₁]
  | _, _, _, .«mut» _ _ | _, _, _, .mutProj _ _ _ | _, _, _, .shr _
  | _, _, _, .shrProj _ _ _ => rfl
  | .sum τ₀ τ₁, .left _ _, _, .left _ _ => by
    dsimp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt]
    cases hgb : giveBackDataTy? [r] (.sum τ₀ τ₁)
    · simp
    · have hb : (τ₀.sum τ₁).hasBorrows = Bool.true := by
        cases h : (τ₀.sum τ₁).hasBorrows
        · rw [giveBackDataTy?_eq_none_of_hasBorrows_false [r] h] at hgb; cases hgb
        · rfl
      simp [hb, giveBackDataTy, hgb]
  | .sum τ₀ τ₁, .right _ _, _, .right _ _ => by
    dsimp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt]
    cases hgb : giveBackDataTy? [r] (.sum τ₀ τ₁)
    · simp
    · have hb : (τ₀.sum τ₁).hasBorrows = Bool.true := by
        cases h : (τ₀.sum τ₁).hasBorrows
        · rw [giveBackDataTy?_eq_none_of_hasBorrows_false [r] h] at hgb; cases hgb
        · rfl
      simp [hb, giveBackDataTy, hgb]
  | .adt s, .adt s_llbc _ _ _, _, .adt hb _ _ _ => by
    dsimp only [llbcMutProjSlotsAt, Ty.projMutDataTysAt]
    have hb' : (!s.regionArgs.isEmpty || s.typeArgs.hasBorrows) = Bool.true := by
      rw [← LLBC.AdtSpec.hasBorrows_eq]; exact hb
    cases hgb : giveBackDataTy? [r] (.adt s) with
    | none => simp
    | some val => simp [hb', giveBackDataTy, hgb]

theorem llbcMutProjSlotsAt_eq_nil_of_mayEmit_false {r : RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      TyMatchesLLBCDag τ v hv → τ.mayEmitDirectMutProjDag r = Bool.false →
      llbcMutProjSlotsAt r τ v = [] := by
  intro τ v hv htm hm
  have hnil : ∀ τ' : Ty, τ'.mayEmitDirectMutProjDag r = Bool.false → τ'.projMutDataTysAt r = [] := by
    intro τ' h'
    induction τ' with
    | pair τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.mayEmitDirectMutProjDag, Bool.or_eq_false_iff] at h'
      simp [Ty.projMutDataTysAt, ih₀ h'.1, ih₁ h'.2]
    | sum τ₀ τ₁ =>
      simp only [Ty.mayEmitDirectMutProjDag, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h'
      simp [Ty.projMutDataTysAt, h']
    | adt s =>
      dsimp only [Ty.mayEmitDirectMutProjDag] at h'
      by_cases hb : s.hasBorrows = Bool.true
      · simp only [hb, Bool.true_and, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h'
        simp [Ty.projMutDataTysAt, h']
      · have hbf : (Ty.adt s).hasBorrows = Bool.false := Bool.eq_false_iff.mpr hb
        simp [Ty.projMutDataTysAt, giveBackDataTy?_eq_none_of_hasBorrows_false [r] hbf]
    | _ => rfl
  have hmap := llbcMutProjSlotsAt_map_giveBackDataTy_dag (r := r) htm
  rw [hnil τ hm] at hmap
  exact List.map_eq_nil_iff.mp hmap

theorem llbcDagParamMutSlotsAt_eq_nil_of_not_inner
    {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty} {r : RegionVar}
    (hr_reg : r ∈ regions) (hr_nni : r ∉ nestedInnerRegionsDagOf regions paramTys retTy) :
    (∀ τ ∈ paramTys, ∀ v, llbcDagParamMutSlotsAt r τ v = []) ∧
    (∀ v, llbcDagRetMutProjSlotsAt r retTy v = []) := by
  have go_ty : ∀ (τ : Ty), (∀ ρ_in ∈ τ.collectNestedOuterRegionsDag r, False) →
      ∀ v, llbcDagParamMutSlotsAt r τ v = [] := by
    intro τ hno v
    induction τ generalizing v with
    | pair τ₀ τ₁ ih₀ ih₁ =>
      cases v with
      | pair v₀ v₁ =>
        simp only [llbcDagParamMutSlotsAt, List.append_eq_nil_iff]
        exact ⟨ih₀ (fun ρ hρ => hno ρ (by simp [Ty.collectNestedOuterRegionsDag, hρ])) v₀,
          ih₁ (fun ρ hρ => hno ρ (by simp [Ty.collectNestedOuterRegionsDag, hρ])) v₁⟩
      | _ => rfl
    | refMut ρ' τ_in =>
      cases v with
      | borrowMut _ _ =>
        dsimp only [llbcDagParamMutSlotsAt]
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
      exfalso
      apply hr_nni
      dsimp only [nestedInnerRegionsDagOf]
      refine List.mem_filter.mpr ⟨hr_reg, ?_⟩
      have hne' : outerRegionsOfInnerDag (paramTys.map (fun τ => ("", τ))) retTy r = x :: xs := by
        simpa [outerRegionsOfInnerDag, outerRegionsOfInnerDagTys, List.flatMap_map] using hne
      simp [isNestedInnerRegionDag, hne']
  dsimp only [outerRegionsOfInnerDagTys] at hno_outer
  have hemp : (paramTys.flatMap (Ty.collectNestedOuterRegionsDag r) ++
      retTy.collectNestedOuterRegionsDag r) = [] := by
    cases hxs : (paramTys.flatMap (Ty.collectNestedOuterRegionsDag r) ++
        retTy.collectNestedOuterRegionsDag r) with
    | nil => rfl
    | cons x xs =>
      simp [outerRegionsOfInnerDag, List.flatMap_map, hxs] at hno_outer
      simp [List.eraseDups_cons] at hno_outer
  obtain ⟨hp_nil, hr_nil⟩ := List.append_eq_nil_iff.mp hemp
  rw [List.flatMap_eq_nil_iff] at hp_nil
  refine ⟨fun τ hτ v => go_ty τ (fun ρ hρ => by rw [hp_nil τ hτ] at hρ; cases hρ) v,
    fun v => go_ty retTy (fun ρ hρ => by rw [hr_nil] at hρ; cases hρ) v⟩

private theorem extractOuterChildFromDirectValsDag_length {ρ_out ρ_in : RegionVar} :
    ∀ (τ : Ty) (dvs : List DataVal),
      (τ.directMutDataTysAt ρ_out).length ≤ dvs.length →
      (extractOuterChildFromDirectValsDag ρ_out ρ_in τ dvs).1.length =
        (Ty.nestedMutInnerDataTysForOuterDag ρ_out ρ_in τ).length ∧
      (extractOuterChildFromDirectValsDag ρ_out ρ_in τ dvs).2.length =
        dvs.length - (τ.directMutDataTysAt ρ_out).length
  | .pair τ₀ τ₁, dvs, hle => by
    simp only [Ty.directMutDataTysAt, List.length_append] at hle ⊢
    have hle₀ : (τ₀.directMutDataTysAt ρ_out).length ≤ dvs.length := by omega
    have ih₀ := extractOuterChildFromDirectValsDag_length (ρ_in := ρ_in) τ₀ dvs hle₀
    have hle₁ : (τ₁.directMutDataTysAt ρ_out).length ≤
        (extractOuterChildFromDirectValsDag ρ_out ρ_in τ₀ dvs).2.length := by
      rw [ih₀.2]; omega
    have ih₁ := extractOuterChildFromDirectValsDag_length (ρ_in := ρ_in) τ₁
      (extractOuterChildFromDirectValsDag ρ_out ρ_in τ₀ dvs).2 hle₁
    dsimp only [extractOuterChildFromDirectValsDag, Ty.nestedMutInnerDataTysForOuterDag]
    rw [List.length_append, List.length_append, ih₀.1, ih₁.1, ih₁.2, ih₀.2]
    refine ⟨rfl, ?_⟩
    omega
  | .refMut ρ' τ_in, dvs, hle => by
    dsimp only [Ty.directMutDataTysAt] at hle ⊢
    dsimp only [extractOuterChildFromDirectValsDag, Ty.nestedMutInnerDataTysForOuterDag]
    by_cases hρ : (ρ' == ρ_out) = Bool.true
    · simp only [hρ, ↓reduceIte, List.length_singleton] at hle ⊢
      cases dvs with
      | nil => simp only [List.length_nil] at hle; omega
      | cons dv rest =>
        simp only [List.length_cons]
        by_cases hc : (ρ' != ρ_in && τ_in.hasBorrows && τ_in.nestedMutShapeOk &&
            τ_in.containsRegion ρ_in && (giveBackDataTyDag? [ρ_in] τ_in).isSome) = Bool.true
        · simp only [Bool.and_eq_true] at hc
          simp only [hc]
          cases hgb : giveBackDataTyDag? [ρ_in] τ_in with
          | none => simp [hgb] at hc
          | some _ => simp
        · have hcf : (ρ' != ρ_in && τ_in.hasBorrows && τ_in.nestedMutShapeOk &&
              τ_in.containsRegion ρ_in && (giveBackDataTyDag? [ρ_in] τ_in).isSome) = Bool.false :=
            Bool.eq_false_iff.mpr hc
          simp only [Bool.and_eq_false_iff] at hcf
          rcases hcf with (((h1 | h2) | h3) | h4) | h5
          · simp [h1]
          · simp [h2]
          · simp [h3]
          · simp [h4]
          · simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h5
            simp [h5]
    · have hρf : (ρ' == ρ_out) = Bool.false := Bool.eq_false_iff.mpr hρ
      simp [hρf]
  | .bool, dvs, _ | .int, dvs, _ | .unit, dvs, _ | .rawPtr _, dvs, _
  | .ref _ _, dvs, _ | .sum _ _, dvs, _ | .adt _, dvs, _ | .unsafeCell _, dvs, _ => by
    simp [extractOuterChildFromDirectValsDag, Ty.nestedMutInnerDataTysForOuterDag, Ty.directMutDataTysAt]

theorem outerChildValsForDag_length (fd : FunDecl) (r : RegionVar) (ins : List DataVal)
    (hlen : (fd.retTy.directMutDataTysAt r).length ≤ ins.length) :
    (outerChildValsForDag fd r ins).length =
      ((fd.nestedInnerRegionsDag.filter (fun ρ_in =>
          (fd.outerRegionsOfInnerDag ρ_in).contains r)).map
        (fun ρ_in => (fd.dagOuterEdgeDataTysAt r ρ_in).length)).sum := by
  dsimp only [outerChildValsForDag, FunDecl.dagOuterEdgeDataTysAt]
  have houter_eq : (fun ρ_in => (fd.outerRegionsOfInnerDag ρ_in).contains r) =
      (fun ρ_in => (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains r) := by
    funext ρ_in
    simp only [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDag, outerRegionsOfInnerDagTys,
      List.flatMap_map]
  rw [houter_eq]
  change (List.flatMap (fun ρ_in => (extractOuterChildFromDirectValsDag r ρ_in fd.retTy ins).1)
      (List.filter (fun ρ_in => (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains r)
        (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy))).length = _
  have hgen : ∀ L : List RegionVar,
      (L.flatMap (fun ρ_in => (extractOuterChildFromDirectValsDag r ρ_in fd.retTy ins).1)).length =
      (L.map (fun ρ_in => (Ty.nestedMutInnerDataTysForOuterDag r ρ_in fd.retTy).length)).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons ρ_in rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.length_append, List.sum_cons, ih,
        (extractOuterChildFromDirectValsDag_length fd.retTy ins hlen).1]
  exact hgen _

theorem absMutLoanInputsNested_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L slots hvs nestedIns ⊢
        absMutLoanInputsNested γt L slots hvs nestedIns ∗
          ⌜List.Forall₂ DataValHasTy hvs (slots.map fun p => eraseTyData p.2)⌝
  | [], [], [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ => BI.false_elim
  | (ℓ, τ) :: rest, hv :: hvs, nis => by
    dsimp only [absMutLoanInputsNested, List.map_cons]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nis with
      | nil => exact BI.false_elim
      | cons ni nis' =>
        iintro ⟨⟨Hpt, Hbag, %hp⟩, Htl⟩
        icases absMutLoanInputsNested_extract_dataValHasTy (slots := rest) (hvs := hvs) (nestedIns := nis')
          $$ Htl with ⟨Htl', %hfa⟩
        isplitl [Hpt Hbag Htl']
        · isplitl [Hpt Hbag]
          · iframe Hpt Hbag; ipureintro; exact hp
          · iexact Htl'
        · ipureintro
          have hshape : τ.nestedMutShapeOk = Bool.true := ((Bool.and_eq_true _ _).mp hn).2
          obtain ⟨xs, hxs, _⟩ :=
            symShrLeaves_to_shrTokMatch_refl_of_nestedMutShapeOk hshape hp.1 hp.2
          have hxs_dag : ShrTokMatch xs (llbcShrLeavesDag τ ni.1 hv) := by
            rw [llbcShrLeavesDag_eq_llbcShrLeaves]; exact hxs
          exact .cons ((TyMatchesLLBCDag.of_symTyMatchesOwn hp.1 hshape).dataValHasTy hxs_dag) hfa
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨%v_in, Hpt, %hp⟩, Htl⟩
      icases absMutLoanInputsNested_extract_dataValHasTy (slots := rest) (hvs := hvs) (nestedIns := nis)
        $$ Htl with ⟨Htl', %hfa⟩
      isplitl [Hpt Htl']
      · isplitl [Hpt]
        · iexists v_in; isplitl [Hpt]; · iexact Hpt
          · ipureintro; exact hp
        · iexact Htl'
      · ipureintro; exact .cons hp.valHasType hfa

/-! ### `llbcLoansAll_nodup` & `muts_ret_nodup` for `TyMatchesLLBCDag` -/

private def llbcLoansAllDag (R : List RegionVar) : Ty → LLBC.Val → List LLBC.Loan
  | .pair τ₀ τ₁, .pair v₀ v₁ => llbcLoansAllDag R τ₀ v₀ ++ llbcLoansAllDag R τ₁ v₁
  | .refMut ρ' _, .borrowMut ℓ_pl _ => if R.contains ρ' then [ℓ_pl] else []
  | _, _ => []

private theorem ownValCells_head_cell_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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
    iintro ⟨Hv₀, _⟩; iapply (ownValCells_head_cell_dag his.1 hout.1); iexact Hv₀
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

private theorem ownValCellsNoAddr_to_loans_dag {hlc : HasLC} {GF : BundledGFunctors}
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
    · iapply ownValCellsNoAddr_to_loans_dag h₀; iexact H₀
    · iapply ownValCellsNoAddr_to_loans_dag h₁; iexact H₁
  | .refMut ρ' _, .borrowMut _ _, _, .«mut» _ hp => by
    dsimp only [llbcLoansAllDag]
    by_cases hR : R.contains ρ' = Bool.true
    · simp only [hR, ↓reduceIte]
      dsimp only [LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨%a', Htok, Hcells⟩
      iapply BI.BigSepL.bigSepL_singleton.mpr
      icases ownValCells_head_cell_dag hp.to_ownPlainVal.isLLBC hp.to_ownPlainVal.hasOuterLoan_false
        $$ Hcells with ⟨%c, Hc, _⟩
      iexists a', c; isplitl [Htok]; · iexact Htok
      · isplitl [Hc]; · iexact Hc
        · ipureintro; trivial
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
      icases ownValCells_head_cell_dag hm_in.isLLBC hm_in.hasOuterLoan_false
        $$ Hcells with ⟨%c, Hc, _⟩
      iexists a', c; isplitl [Htok]; · iexact Htok
      · isplitl [Hc]; · iexact Hc
        · ipureintro; trivial
    · have hRf : R.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hR
      simp only [hRf, Bool.false_eq_true, ↓reduceIte]
      exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | τ_p, v_p, _, .plain hnb hp => by
    clear hp
    have hnil : llbcLoansAllDag R τ_p v_p = [] := by
      induction τ_p generalizing v_p with
      | pair _ _ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        cases v_p <;> simp [llbcLoansAllDag, ih₀ _ hnb.1, ih₁ _ hnb.2]
      | refMut _ _ | ref _ _ => simp [Ty.hasBorrows] at hnb
      | _ => rfl
    rw [hnil]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr
  | .ref _ _, _, _, .shr _
  | .sum _ _, _, _, .left _ _ | .sum _ _, _, _, .right _ _ | .adt _, _, _, .adt _ _ _ _
  | .ref _ _, _, _, .shrProj _ _ _ => by
    dsimp only [llbcLoansAllDag]
    exact BI.entails_trans BI.affine BI.BigSepL.bigSepL_nil.mpr

private theorem loanCellToks_dup_false_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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
      iapply (loanCellToks_dup_false_dag hm')
      isplitl [Htok₁ Hc₁]
      · iexists a₁, c₁; isplitl [Htok₁]; · iexact Htok₁
        · isplitl [Hc₁]; · iexact Hc₁
          · ipureintro; trivial
      · iexact Htl

private theorem loanCellToks_nodup_false_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] :
    ∀ {ls : List LLBC.Loan}, ¬ ls.Nodup →
      ([∗list] x ∈ ls, ∃ a' c, (x ↦addr a') ∗ (a' ↦cell c) ∗ iprop(True)) ⊢@{IProp GF} False
  | [], hnd => absurd List.nodup_nil hnd
  | ℓ :: ls, hnd => by
    rw [List.nodup_cons, not_and] at hnd
    iintro Hls
    icases BI.BigSepL.bigSepL_cons.mp $$ Hls with ⟨Hhd, Htl⟩
    by_cases hm : ℓ ∈ ls
    · iapply (loanCellToks_dup_false_dag hm)
      isplitl [Hhd]; · iexact Hhd
      · iexact Htl
    · iapply (loanCellToks_nodup_false_dag (hnd hm)); iexact Htl

private theorem regions_flatMap_llbcLoansAt_empty_dag {R : List RegionVar}
    {τx : Ty} {vx : LLBC.Val}
    (h1 : ∀ r, llbcLoansAt r τx vx = []) (h2 : llbcLoansAllDag R τx vx = []) :
    (R.flatMap fun r => (llbcLoansAt r τx vx).map Prod.fst).Perm (llbcLoansAllDag R τx vx) := by
  rw [h2]; clear h2
  induction R with
  | nil => exact .nil
  | cons r rs ih => simp [h1 r, ih]

private theorem flatMap_ite_perm_contains_dag (ρ' : RegionVar) (ℓ_pl : LLBC.Loan) (τ_in : Ty) :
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
      exact flatMap_ite_perm_contains_dag ρ' ℓ_pl τ_in rs hnd'

private theorem regions_flatMap_llbcLoansAt_perm_dag {R : List RegionVar} (hnd : R.Nodup) :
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
      exact hsplit.trans (.append (regions_flatMap_llbcLoansAt_perm_dag hnd) (regions_flatMap_llbcLoansAt_perm_dag hnd))
    | _ => exact regions_flatMap_llbcLoansAt_empty_dag (fun _ => rfl) rfl
  | .refMut ρ' τ_in, v => by
    cases v with
    | borrowMut ℓ_pl _ => exact flatMap_ite_perm_contains_dag ρ' ℓ_pl τ_in R hnd
    | _ => exact regions_flatMap_llbcLoansAt_empty_dag (fun _ => rfl) rfl
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _
  | .sum _ _, _ | .unsafeCell _, _ | .adt _, _ =>
    regions_flatMap_llbcLoansAt_empty_dag (fun _ => rfl) rfl

theorem muts_ret_nodup_of_ownVal_dag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω' : State} {R : List RegionVar} (hndR : R.Nodup)
    {retTy : Ty} {v_out : Val} {A_out_ret_main : RegionVar → List Val × List AbsProj}
    {A_out_ret_pipe : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal} {vs_ret : PL.PLVal}
    {f_bor f_loan : FracMap} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts_ret : List RetMutLeaf} {shrs_ret : List RetShrLeaf} {symBs_ret : List FnRetSymBLeafDag}
    (_hret' : ProjOutputDag Ω' retTy v_out A_out_ret_main A_out_ret_pipe)
    (hret_b : RetProjBundleDag L S S_sym retTy A_out_ret_main A_out_ret_pipe v_ret_llbc hv_ret
      f_bor f_loan shrRets muts_ret shrs_ret symBs_ret)
    (hregs_r : ∀ r, (A_out_ret_main r).1 ≠ [] → r ∈ R) :
    LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret ⊢
      LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret ∗
        ⌜(muts_ret.map fun m => L m.ℓ_ret).Nodup⌝ := by
  have hnd_all : LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret ⊢
      LLBC.Iris.ownVal (GF := GF) γt v_ret_llbc vs_ret ∗ ⌜(llbcLoansAllDag R retTy v_ret_llbc).Nodup⌝ := by
    by_cases hnd : (llbcLoansAllDag R retTy v_ret_llbc).Nodup
    · iintro H; isplitl [H]; · iexact H
      · ipureintro; exact hnd
    · iintro H; iexfalso
      iapply (loanCellToks_nodup_false_dag hnd)
      irevert H; dsimp only [LLBC.Iris.ownVal]; iintro ⟨_, Hcells⟩
      iapply (ownValCellsNoAddr_to_loans_dag hret_b.ty_match); iexact Hcells
  iintro H
  icases hnd_all $$ H with ⟨H', %hnd_loans⟩
  isplitl [H']; · iexact H'
  ipureintro
  have hmut_regs : ∀ m ∈ muts_ret, m.ρ ∈ R := fun m hm =>
    hregs_r m.ρ (fun hnil => by
      have hm' := (hret_b.out_mem m.ρ (.loanMut m.ℓ_ret m.τ)).mpr (.inr ⟨m, hm, rfl, rfl⟩)
      rw [hnil] at hm'; cases hm')
  have hp1 : (muts_ret.map fun m => L m.ℓ_ret).Perm
      (R.flatMap fun r => (muts_ret.filter fun m => m.ρ == r).map fun m => L m.ℓ_ret) := by
    have hsplit : ∀ (rs : List RegionVar) (ms : List RetMutLeaf), rs.Nodup →
        (∀ m ∈ ms, m.ρ ∈ rs) →
        ms.Perm (rs.flatMap fun r => ms.filter fun m => m.ρ == r) := by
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
        have hfilt : (rs.flatMap fun r' => ms.filter fun m => m.ρ == r') =
            rs.flatMap fun r' => (ms.filter fun m => !(m.ρ == r)).filter fun m => m.ρ == r' := by
          show (rs.map fun r' => ms.filter fun m => m.ρ == r').flatten =
            (rs.map fun r' => (ms.filter fun m => !(m.ρ == r)).filter fun m => m.ρ == r').flatten
          congr 1; apply List.map_congr_left; intro r' hr'
          rw [List.filter_filter]; apply List.filter_congr; intro m _
          have hne : r' ≠ r := fun he => hnr (he ▸ hr')
          cases hr1 : (m.ρ == r') <;> cases hr2 : (m.ρ == r) <;> simp_all
        rw [List.flatMap_cons, hfilt]
        have hperm_m : ms.Perm ((ms.filter fun m => m.ρ == r) ++ ms.filter fun m => !(m.ρ == r)) := by
          clear hndr hndr' hnr hcov ih' hfilt
          induction ms with
          | nil => exact .nil
          | cons m ms ih_m =>
            by_cases hm : (m.ρ == r) = Bool.true
            · simp only [List.filter_cons, hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                List.cons_append]
              exact List.Perm.cons m ih_m
            · have hmf : (m.ρ == r) = Bool.false := Bool.eq_false_iff.mpr hm
              simp only [List.filter_cons, hmf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              exact (List.Perm.cons m ih_m).trans List.perm_middle.symm
        exact hperm_m.trans (.append (.refl _) ih')
    have hp := ((hsplit R muts_ret hndR hmut_regs).map fun m => L m.ℓ_ret)
    simpa [List.map_flatMap] using hp
  have hp2 : (R.flatMap fun r => (muts_ret.filter fun m => m.ρ == r).map fun m => L m.ℓ_ret) =
      R.flatMap fun r => (llbcLoansAt r retTy v_ret_llbc).map Prod.fst := by
    clear hp1 hnd_loans hnd_all hndR hmut_regs hregs_r
    induction R with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons]
      have h1 := congrArg (List.map Prod.fst) (hret_b.mut_llbc r)
      simp only [List.map_map, Function.comp_def] at h1 ⊢
      rw [← h1, ih]
  have hp3 : (R.flatMap fun r => (llbcLoansAt r retTy v_ret_llbc).map Prod.fst).Perm
      (llbcLoansAllDag R retTy v_ret_llbc) :=
    regions_flatMap_llbcLoansAt_perm_dag hndR
  exact (hp1.trans (hp2 ▸ hp3)).nodup_iff.mpr hnd_loans

end DagLinksAndPerms

/-! ## Section 3: `DagInitParamsBundle`, Permutation Slices & Generalized `outlEdge` Bridges -/

section DagInitAndEdgeBridge

/-- Parameter `.symB` leaf for Stage 2b exit extraction (`FnSoundDagMain`), decoupled from
    `FnSoundDagInit` symbol names to prevent downstream namespace collisions. -/
structure DagInitSymBLeaf where
  σ : SymId
  σ_ext : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  noRefInRef : τ.noRefInRef = Bool.true
  shapeOk : τ.nestedMutShapeOk = Bool.true
  hasBorrows : τ.hasBorrows = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrArgs (llbcShrLeavesDag τ lv hv) ∧
        shrOrig = shrArgs.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        isOwned = Bool.true
    | .shared u_pl shrOrig =>
      τ.hasTopRef = Bool.false ∧ shrOrig = [] ∧ shrArgs = [] ∧
        SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧
        isOwned = Bool.false

/-- Minimal external symbolic map built from `DagInitSymBLeaf`s. -/
def dagInitExtSymCtx (symBs : List DagInitSymBLeaf) (σ : SymId) : Option SymReal :=
  ((symBs.filter DagInitSymBLeaf.isOwned).find? (fun b => b.σ_ext == σ)).map DagInitSymBLeaf.real

theorem dagInitExtSymCtx_apply_of_mem {symBs : List DagInitSymBLeaf}
    (hnd : ((symBs.filter DagInitSymBLeaf.isOwned).map DagInitSymBLeaf.σ_ext).Nodup)
    {b : DagInitSymBLeaf} (hb : b ∈ symBs) (hown : b.isOwned = Bool.true) :
    dagInitExtSymCtx symBs b.σ_ext = some b.real := by
  have hm : b ∈ symBs.filter DagInitSymBLeaf.isOwned := List.mem_filter.mpr ⟨hb, hown⟩
  dsimp only [dagInitExtSymCtx]
  generalize hf : symBs.filter DagInitSymBLeaf.isOwned = xs at hnd hm ⊢
  clear hf
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rw [List.map_cons] at hnd
    obtain ⟨hx_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [List.find?_cons]; simp only [beq_self_eq_true, Option.map_some]
    · have hne : (x.σ_ext == b.σ_ext) = Bool.false := by
        rw [beq_eq_false_iff_ne]; intro heq
        exact hx_not (heq ▸ List.mem_map_of_mem hm')
      rw [List.find?_cons, hne]
      exact ih hnd_tl hm'

/-- Exit-side parameter bundle for Stage 2b general DAGs (`InitExternDagList`). -/
structure DagInitParamsBundle (params : List (Var × Ty))
    (A_ext : RegionVar → List Val × List AbsProj) (P_ext : RegionVar → List AbsProj)
    (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
    (shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List InitMutLeaf) (shrs : List InitShrLeaf)
    (symBs : List DagInitSymBLeaf) : Prop where
  shrArgs_perm : shrArgs.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap DagInitSymBLeaf.shrArgs)
  shr_match : ∀ e ∈ shrs, e.u_pl.sizeof = e.τ.sizeof
  mut_nested_props : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false ∨
    (m.τ.hasBorrows = Bool.true ∧ m.τ.nestedMutShapeOk = Bool.true ∧
      m.τ.noRefInRef = Bool.true ∧ m.τ.containsRegion m.ρ = Bool.false)
  mut_ext : ∀ r, (A_ext r).1.flatMap activeBorrowMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_ext, m.τ)
  mut_llbc : ∀ r, (params.zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1.2 q.2) =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  ext_mem : ∀ r w, w ∈ (A_ext r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .borrowShr e.ℓ_ext e.τ) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .borrowMut m.ℓ_ext (.ignored m.τ))
  ext_projs_eq : ∀ r, (A_ext r).2 =
    (symBs.filter fun b => b.isOwned && b.τ.containsRegion r).map fun b => .projBorrows b.σ_ext b.τ [r]
  pipe_ext_eq : ∀ r, P_ext r =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m =>
      .pendingProjLoans m.ℓ_ext m.τ [r]
  pipe_llbc_eq : ∀ r, llbcDagPendingLoansListAt r params arg_llbcs =
    (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map fun m => (m.ℓ_pl, m.τ)
  shrs_ext_nodup : (shrs.map InitShrLeaf.ℓ_ext).Nodup
  muts_ext_nodup : (muts.map InitMutLeaf.ℓ_ext).Nodup
  ext_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_ext ≠ e.ℓ_ext
  symBs_ext_nodup : ((symBs.filter DagInitSymBLeaf.isOwned).map DagInitSymBLeaf.σ_ext).Nodup
  projBorrows_len : ∀ r, ((A_ext r).2.filterMap AbsProj.projBorrowsSlotData?).length =
    ((params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2 ++ llbcDagParamMutSlotsAt r q.1.2 q.2).length
  ext_proj_mut : ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} (r : RegionVar) (hvs : List DataVal),
    (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) →
    ((params.zip arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] ∨
      (params.zip arg_llbcs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) = []) →
    hvs.length =
      ((params.zip arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
        (params.zip arg_llbcs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)).length →
    (absProjMutOutputs (GF := GF) γt S_sym (A_ext r).2 hvs ⊢
      concreteProjMut γt r
        ((params.zip arg_llbcs).flatMap (fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          (params.zip arg_llbcs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2)) hvs)
  ext_proj_shr : ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} (r : RegionVar),
    (∀ b ∈ symBs, b.isOwned = Bool.true → S_sym b.σ_ext = some b.real) →
    (absProjShrOutputs (GF := GF) γt S_sym (A_ext r).2 ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap DagInitSymBLeaf.shrArgs)) ∗
      concreteProjShr γt r
        ((params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2))

theorem permMainDagIn_slices (fd : FunDecl) (Ω₁ : State) (id_pipe? : Option AbsId)
    (id_main : AbsId) (r : RegionVar) (mainIns : List DataVal)
    {nDirect nProjMut nNestedMut nRemPipe nOutlIn nPipeMut nOutlMut : Nat}
    (hnD : nDirect = (fd.retTy.directMutDataTysAt r).length)
    (hnP : nProjMut = (fd.retTy.projMutDataTysAt r).length)
    (hnN : nNestedMut =
      if fd.nestedInnerRegionsDag.contains r then (fd.retTy.nestedMutInnerDataTysAtDag r).length else 0)
    (hnR : nRemPipe = if fd.nestedInnerRegionsDag.contains r then (fd.remSlotTysFor r).length else 0)
    (hnPM : nPipeMut = match id_pipe? with
      | some id_pipe => ((Ω₁.findAbs? id_pipe).map (fun A => A.borrowsMutData.length)).getD 0
      | none => 0)
    (hnLM : ((Ω₁.findAbs? id_main).map (fun A => A.loansMutData.length)).getD nDirect - nDirect =
      nPipeMut + nOutlMut)
    (hpm_le : nPipeMut ≤ nRemPipe) (hom_le : nOutlMut ≤ nOutlIn)
    (hlen : mainIns.length = nDirect + nProjMut + nNestedMut + nRemPipe + nOutlIn) :
    let direct := mainIns.take nDirect
    let projMut := (mainIns.drop nDirect).take nProjMut
    let nestedMut := (mainIns.drop (nDirect + nProjMut)).take nNestedMut
    let remPipe := (mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe
    let remOutlIn := mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)
    let permed := permMainDagIn fd Ω₁ id_pipe? id_main r mainIns
    permed.length =
      (nDirect + nPipeMut + nOutlMut) +
        (nProjMut + nNestedMut + (nRemPipe - nPipeMut) + (nOutlIn - nOutlMut)) ∧
    permed.take (nDirect + nPipeMut + nOutlMut) =
      direct ++ remPipe.take nPipeMut ++ remOutlIn.take nOutlMut ∧
    permed.drop (nDirect + nPipeMut + nOutlMut) =
      projMut ++ nestedMut ++ remPipe.drop nPipeMut ++ remOutlIn.drop nOutlMut := by
  have hmain_slices :
      let direct := mainIns.take nDirect
      let projMut := (mainIns.drop nDirect).take nProjMut
      let nestedMut := (mainIns.drop (nDirect + nProjMut)).take nNestedMut
      let remPipe := (mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe
      let remOutlIn := mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)
      let permed :=
        direct ++ remPipe.take nPipeMut ++ remOutlIn.take nOutlMut ++
          projMut ++ nestedMut ++ remPipe.drop nPipeMut ++ remOutlIn.drop nOutlMut
      permed.length =
        (nDirect + nPipeMut + nOutlMut) +
          (nProjMut + nNestedMut + (nRemPipe - nPipeMut) + (nOutlIn - nOutlMut)) ∧
      permed.take (nDirect + nPipeMut + nOutlMut) =
        direct ++ remPipe.take nPipeMut ++ remOutlIn.take nOutlMut ∧
      permed.drop (nDirect + nPipeMut + nOutlMut) =
        projMut ++ nestedMut ++ remPipe.drop nPipeMut ++ remOutlIn.drop nOutlMut := by
    have hd : (mainIns.take nDirect).length = nDirect := by rw [List.length_take]; omega
    have hp : ((mainIns.drop nDirect).take nProjMut).length = nProjMut := by
      rw [List.length_take, List.length_drop]; omega
    have hn : ((mainIns.drop (nDirect + nProjMut)).take nNestedMut).length = nNestedMut := by
      rw [List.length_take, List.length_drop]; omega
    have hrp : ((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).length = nRemPipe := by
      rw [List.length_take, List.length_drop]; omega
    have hro : (mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).length = nOutlIn := by
      rw [List.length_drop]; omega
    have ht_pm : (((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).take nPipeMut).length =
        nPipeMut := by rw [List.length_take, hrp]; omega
    have ht_om : ((mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).take nOutlMut).length =
        nOutlMut := by rw [List.length_take, hro]; omega
    have hd_pm : (((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).drop nPipeMut).length =
        nRemPipe - nPipeMut := by rw [List.length_drop, hrp]
    have hd_om : ((mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).drop nOutlMut).length =
        nOutlIn - nOutlMut := by rw [List.length_drop, hro]
    have hpref_len : (mainIns.take nDirect ++
        ((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).take nPipeMut ++
        (mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).take nOutlMut).length =
        nDirect + nPipeMut + nOutlMut := by
      rw [List.length_append, List.length_append, hd, ht_pm, ht_om]
    have hsuf_len : ((mainIns.drop nDirect).take nProjMut ++
        (mainIns.drop (nDirect + nProjMut)).take nNestedMut ++
        ((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).drop nPipeMut ++
        (mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).drop nOutlMut).length =
        nProjMut + nNestedMut + (nRemPipe - nPipeMut) + (nOutlIn - nOutlMut) := by
      rw [List.length_append, List.length_append, List.length_append, hp, hn, hd_pm, hd_om]
    have hsplit_eq :
        (mainIns.take nDirect ++
          ((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).take nPipeMut ++
          (mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).take nOutlMut ++
          (mainIns.drop nDirect).take nProjMut ++
          (mainIns.drop (nDirect + nProjMut)).take nNestedMut ++
          ((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).drop nPipeMut ++
          (mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).drop nOutlMut) =
        (mainIns.take nDirect ++
          ((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).take nPipeMut ++
          (mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).take nOutlMut) ++
        ((mainIns.drop nDirect).take nProjMut ++
          (mainIns.drop (nDirect + nProjMut)).take nNestedMut ++
          ((mainIns.drop (nDirect + nProjMut + nNestedMut)).take nRemPipe).drop nPipeMut ++
          (mainIns.drop (nDirect + nProjMut + nNestedMut + nRemPipe)).drop nOutlMut) := by
      simp only [List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append] at hpref_len hsuf_len ⊢; omega
    · rw [hsplit_eq, List.take_append_of_le_length (Nat.le_of_eq hpref_len.symm),
        List.take_of_length_le (Nat.le_of_eq hpref_len)]
    · rw [hsplit_eq, List.drop_append_of_le_length (Nat.le_of_eq hpref_len.symm),
        List.drop_of_length_le (Nat.le_of_eq hpref_len), List.nil_append]
  dsimp only [permMainDagIn]
  cases id_pipe? with
  | none =>
    dsimp only at hnPM ⊢
    rw [← hnD, ← hnP, ← hnN, ← hnR, ← hnPM, hnLM, Nat.add_sub_cancel_left]
    simpa only [List.drop_drop, Nat.add_comm, Nat.add_assoc] using hmain_slices
  | some id_p =>
    dsimp only at hnPM ⊢
    rw [← hnD, ← hnP, ← hnN, ← hnR, ← hnPM, hnLM, Nat.add_sub_cancel_left]
    simpa only [List.drop_drop, Nat.add_comm, Nat.add_assoc] using hmain_slices

theorem permMainDagOut_slices (fd : FunDecl) (Ω₁ : State) (id_main : AbsId) (r : RegionVar)
    (mainIns outVals : List DataVal)
    {nDirectOut nOutlMutOut nProjOut nNestOut nOutlSymOut nNestChild : Nat}
    (hnD : nDirectOut = ((fd.params.map Prod.snd).flatMap (fun τ => τ.directMutDataTysAt r)).length)
    (hnP : nProjOut = ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length)
    (hnN : nNestOut = if fd.nestedInnerRegionsDag.contains r then
      ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)
    (hnOM : ((Ω₁.findAbs? id_main).map (fun A => A.borrowsMutData.length)).getD nDirectOut - nDirectOut =
      nOutlMutOut)
    (hchild_len : (outerChildValsForDag fd r mainIns).length = nNestChild)
    (hlen : outVals.length = nDirectOut + nOutlMutOut + nProjOut + nNestOut + nOutlSymOut) :
    let directOut := outVals.take nDirectOut
    let outlMutOut := (outVals.drop nDirectOut).take nOutlMutOut
    let projOut := (outVals.drop (nDirectOut + nOutlMutOut)).take nProjOut
    let nestOut := (outVals.drop (nDirectOut + nOutlMutOut + nProjOut)).take nNestOut
    let outlSymOut := outVals.drop (nDirectOut + nOutlMutOut + nProjOut + nNestOut)
    let permed := permMainDagOut fd Ω₁ id_main r mainIns outVals
    permed.length = nDirectOut + (nProjOut + nNestOut) + nNestChild + (nOutlMutOut + nOutlSymOut) ∧
    permed.take nDirectOut = directOut ∧
    (permed.drop nDirectOut).take (nProjOut + nNestOut) = projOut ++ nestOut ∧
    (permed.drop (nDirectOut + (nProjOut + nNestOut))).take nNestChild =
      outerChildValsForDag fd r mainIns ∧
    permed.drop (nDirectOut + (nProjOut + nNestOut) + nNestChild) = outlMutOut ++ outlSymOut := by
  dsimp only [permMainDagOut]
  rw [← hnD, ← hnP, ← hnN, hnOM]
  simp only [List.drop_drop]
  have hd : (outVals.take nDirectOut).length = nDirectOut := by rw [List.length_take]; omega
  have hom : ((outVals.drop nDirectOut).take nOutlMutOut).length = nOutlMutOut := by
    rw [List.length_take, List.length_drop]; omega
  have hp : ((outVals.drop (nOutlMutOut + nDirectOut)).take nProjOut).length = nProjOut := by
    rw [List.length_take, List.length_drop]; omega
  have hn : ((outVals.drop (nProjOut + (nOutlMutOut + nDirectOut))).take nNestOut).length = nNestOut := by
    rw [List.length_take, List.length_drop]; omega
  have hos : (outVals.drop (nNestOut + (nProjOut + (nOutlMutOut + nDirectOut)))).length = nOutlSymOut := by
    rw [List.length_drop]; omega
  have hsix : ∀ {α : Type _} (a b c d e f : List α) {na nb nc nd ne nf : Nat},
      a.length = na → b.length = nb → c.length = nc →
      d.length = nd → e.length = ne → f.length = nf →
      let l := a ++ b ++ c ++ d ++ e ++ f
      l.length = na + (nb + nc) + nd + (ne + nf) ∧
      l.take na = a ∧
      (l.drop na).take (nb + nc) = b ++ c ∧
      (l.drop (na + (nb + nc))).take nd = d ∧
      l.drop (na + (nb + nc) + nd) = e ++ f := by
    intro α a b c d e f na nb nc nd ne nf ha hb hc hdd he hf
    have hbc : (b ++ c).length = nb + nc := by rw [List.length_append, hb, hc]
    have hd_bc : (d ++ (e ++ f)).length = nd + (ne + nf) := by
      rw [List.length_append, List.length_append, hdd, he, hf]
    have hlen_l : (a ++ b ++ c ++ d ++ e ++ f).length = na + (nb + nc) + nd + (ne + nf) := by
      simp only [List.length_append, ha, hb, hc, hdd, he, hf]; omega
    have hr1 : a ++ b ++ c ++ d ++ e ++ f = a ++ (b ++ c ++ (d ++ (e ++ f))) := by
      simp only [List.append_assoc]
    have hr2 : b ++ c ++ (d ++ (e ++ f)) = (b ++ c) ++ (d ++ (e ++ f)) := by
      simp only [List.append_assoc]
    have hr3 : a ++ b ++ c ++ d ++ e ++ f = (a ++ (b ++ c)) ++ (d ++ (e ++ f)) := by
      simp only [List.append_assoc]
    have hr4 : a ++ b ++ c ++ d ++ e ++ f = ((a ++ (b ++ c)) ++ d) ++ (e ++ f) := by
      simp only [List.append_assoc]
    have hpre3 : (a ++ (b ++ c)).length = na + (nb + nc) := by rw [List.length_append, ha, hbc]
    have hpre4 : ((a ++ (b ++ c)) ++ d).length = na + (nb + nc) + nd := by
      rw [List.length_append, hpre3, hdd]
    refine ⟨hlen_l, ?_, ?_, ?_, ?_⟩
    · rw [hr1, List.take_append_of_le_length (Nat.le_of_eq ha.symm), List.take_of_length_le (Nat.le_of_eq ha)]
    · rw [hr1, List.drop_append_of_le_length (Nat.le_of_eq ha.symm),
        List.drop_of_length_le (Nat.le_of_eq ha), List.nil_append, hr2,
        List.take_append_of_le_length (Nat.le_of_eq hbc.symm), List.take_of_length_le (Nat.le_of_eq hbc)]
    · rw [hr3, List.drop_append_of_le_length (Nat.le_of_eq hpre3.symm),
        List.drop_of_length_le (Nat.le_of_eq hpre3), List.nil_append,
        List.take_append_of_le_length (Nat.le_of_eq hdd.symm), List.take_of_length_le (Nat.le_of_eq hdd)]
    · rw [hr4, List.drop_append_of_le_length (Nat.le_of_eq hpre4.symm),
        List.drop_of_length_le (Nat.le_of_eq hpre4), List.nil_append]
  have hp_eq : nOutlMutOut + nDirectOut = nDirectOut + nOutlMutOut := Nat.add_comm _ _
  have hpn_eq : nProjOut + (nDirectOut + nOutlMutOut) = nDirectOut + nOutlMutOut + nProjOut := by omega
  have hnpn_eq : nNestOut + (nDirectOut + nOutlMutOut + nProjOut) =
      nDirectOut + nOutlMutOut + nProjOut + nNestOut := by omega
  have hres :=
    hsix (outVals.take nDirectOut)
      ((outVals.drop (nOutlMutOut + nDirectOut)).take nProjOut)
      ((outVals.drop (nProjOut + (nOutlMutOut + nDirectOut))).take nNestOut)
      (outerChildValsForDag fd r mainIns)
      ((outVals.drop nDirectOut).take nOutlMutOut)
      (outVals.drop (nNestOut + (nProjOut + (nOutlMutOut + nDirectOut))))
      hd hp hn hchild_len hom hos
  rw [hp_eq] at hres
  rw [hpn_eq] at hres
  rw [hnpn_eq] at hres
  exact hres

/-- Pure `remAbs + extraOutsEval` carrier for an `outlives` edge `(r_short, r_long)`. -/
def dagOutlEdgeBase {GF : BundledGFunctors}
    (ctx₁ : NestedResCtx GF) (edges : List (HandoffEdge GF))
    (regions : List RegionVar) (absIds : List AbsId)
    (r_short r_long : RegionVar) : IProp GF :=
  let id_short := (lookupRegionAbsId? (absIds.zip regions) r_short).getD 0
  let id_long := (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0
  iprop(ctx₁.remAbs id_short id_long [] ∗
    extraOutsEval ctx₁ id_short ((edgesExtraOuts edges id_short).filter fun p => p.1 == id_long) [])

/-- Combined `outlEdge` for Stage 2b DAGs: carries both `dagOutlEdgeBase` and `remLinksResDag`
    so `.mutLoan` and `.symProj` links along `(r_short, r_long)` reach `main_{r_long}`. -/
noncomputable def dagOutlEdge {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) (S_sym : SymCtx)
    (ctx₁ : NestedResCtx GF) (edges : List (HandoffEdge GF))
    (regions : List RegionVar) (absIds : List AbsId)
    (outlLinks : RegionVar × RegionVar → List InternalLink)
    (r_short r_long : RegionVar) (cvs : List DataVal) : IProp GF :=
  iprop(dagOutlEdgeBase ctx₁ edges regions absIds r_short r_long ∗
    remLinksResDag γt L S_sym r_short (outlLinks (r_short, r_long)) cvs)

/-- Shared `outlEdgeShr` for Stage 2b DAGs. -/
def dagOutlEdgeShr {GF : BundledGFunctors}
    (ctx₁ : NestedResCtx GF) (edges : List (HandoffEdge GF))
    (regions : List RegionVar) (absIds : List AbsId)
    (r_short r_long : RegionVar) : IProp GF :=
  let id_short := (lookupRegionAbsId? (absIds.zip regions) r_short).getD 0
  let id_long := (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0
  iprop(ctx₁.remAbsShr id_short id_long ∗
    extraShrEval ((edgesExtraShrOuts edges id_short).filter fun p => p.1 == id_long))

private theorem extraOutsEval_nil_eq_bigSepL_dm {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (ctx : NestedResCtx GF) (prodId : AbsId)
    (xs : List (AbsId × (List DataVal → IProp GF))) :
    extraOutsEval (GF := GF) ctx prodId xs [] ⊣⊢ [∗list] p ∈ xs, p.2 [] := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    have hsl : edgeSliceOf ctx prodId x.1 [] = [] := by
      dsimp only [edgeSliceOf]
      induction (ctx.consumers prodId) with
      | nil => rfl
      | cons c cs ihc => dsimp only [edgeSliceAux]; split <;> simp [ihc]
    dsimp only [extraOutsEval, List.foldr_cons, BI.BigSepL.bigSepL_cons]
    rw [hsl]
    exact BI.sep_congr .rfl ih

private theorem extraShrEval_eq_bigSepL_dm {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (xs : List (AbsId × IProp GF)) :
    extraShrEval (GF := GF) xs ⊣⊢ [∗list] p ∈ xs, p.2 := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    dsimp only [extraShrEval, List.foldr_cons, BI.BigSepL.bigSepL_cons]
    exact BI.sep_congr .rfl ih

private theorem edgesExtra_split_disj_dm {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {α : Type _} (key : α → AbsId)
    (xs : List α) (P : α → IProp GF) :
    ∀ {cids₀ cids₁ : List AbsId}, (cids₀ ++ cids₁).Nodup →
      (∀ x ∈ xs, key x ∈ cids₀ ∨ key x ∈ cids₁) →
      ([∗list] x ∈ xs, P x) ⊢
        ([∗list] cid ∈ cids₀, [∗list] x ∈ xs.filter (fun x => key x == cid), P x) ∗
        ([∗list] cid ∈ cids₁, [∗list] x ∈ xs.filter (fun x => key x == cid), P x) := by
  intro cids₀ cids₁ hnd hcov
  have hperm_part : ∀ (l : List AbsId) (ys : List α), l.Nodup → (∀ y ∈ ys, key y ∈ l) →
      (l.flatMap fun cid => ys.filter fun x => key x == cid).Perm ys := by
    intro l
    induction l with
    | nil =>
      intro ys _ hc
      cases ys with
      | nil => exact .nil
      | cons y _ => cases hc y (.head _)
    | cons c cs ih =>
      intro ys hndl hc
      obtain ⟨hnot, hndl'⟩ := List.nodup_cons.mp hndl
      have ih' := ih (ys.filter fun x => !(key x == c)) hndl' (fun y hy => by
        obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
        rcases List.mem_cons.mp (hc y hy1) with rfl | hmem
        · simp at hy2
        · exact hmem)
      have hfeq : (cs.flatMap fun cid => ys.filter fun x => key x == cid) =
          cs.flatMap fun cid => (ys.filter fun x => !(key x == c)).filter fun x => key x == cid := by
        show (cs.map fun cid => ys.filter fun x => key x == cid).flatten =
          (cs.map fun cid => (ys.filter fun x => !(key x == c)).filter fun x => key x == cid).flatten
        congr 1; apply List.map_congr_left; intro cid hcid
        rw [List.filter_filter]; apply List.filter_congr; intro y _
        have hne : cid ≠ c := fun he => hnot (he ▸ hcid)
        cases h1 : (key y == cid) <;> cases h2 : (key y == c) <;> simp_all
      rw [List.flatMap_cons, hfeq]
      have hp : ys.Perm ((ys.filter fun x => key x == c) ++ ys.filter fun x => !(key x == c)) := by
        clear hndl hndl' hnot hc ih' hfeq
        induction ys with
        | nil => exact .nil
        | cons y ys ih_y =>
          by_cases hy : (key y == c) = Bool.true
          · simp only [List.filter_cons, hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.cons_append]
            exact .cons y ih_y
          · have hyf : (key y == c) = Bool.false := Bool.eq_false_iff.mpr hy
            simp only [List.filter_cons, hyf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            exact (List.Perm.cons y ih_y).trans List.perm_middle.symm
      exact (List.Perm.append (.refl _) ih').trans hp.symm
  have hp := hperm_part (cids₀ ++ cids₁) xs hnd (fun x hx => List.mem_append.mpr (hcov x hx))
  have h1 : ([∗list] x ∈ xs, P x) ⊢
      [∗list] x ∈ (cids₀ ++ cids₁).flatMap (fun cid => xs.filter fun x => key x == cid), P x :=
    (BI.BigSepL.bigSepL_perm hp).2
  have h2 : ∀ (l : List AbsId),
      ([∗list] x ∈ l.flatMap (fun cid => xs.filter fun x => key x == cid), P x) ⊣⊢
      ([∗list] cid ∈ l, [∗list] x ∈ xs.filter fun x => key x == cid, P x) := fun l => by
    induction l with
    | nil => exact .rfl
    | cons c cs ih =>
      rw [List.flatMap_cons]
      exact (BI.BigSepL.bigSepL_append).trans ((BI.sep_congr .rfl ih).trans
        (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => [∗list] x ∈ xs.filter (fun x => key x == cid), P x)).symm)
  exact h1.trans (List.flatMap_append ▸ (BI.BigSepL.bigSepL_append.1).trans (BI.sep_mono (h2 cids₀).1 (h2 cids₁).1))

theorem dagMainChildOuts_split {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {id_m : AbsId} {nestInners outlLongs : List RegionVar}
    (hcons_perm : (ctx₁.consumers id_m).Perm
      ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlLongs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)))
    (hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [])
    (hnd_all : ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlLongs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)).Nodup)
    (hcov_out : ∀ p ∈ edgesExtraOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlLongs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hcov_shr : ∀ p ∈ edgesExtraShrOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlLongs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)) :
    (absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
      extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
      ([∗list] ρ_in ∈ nestInners,
        ctx₁.remAbs id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) [] ∗
        extraOutsEval ctx₁ id_m ((edgesExtraOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) []) ∗
      ([∗list] r_long ∈ outlLongs,
        ctx₁.remAbs id_m ((lookupRegionAbsId? (absIds.zip regions) r_long).getD 0) [] ∗
        extraOutsEval ctx₁ id_m ((edgesExtraOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0) [])) ∧
    (absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
      extraShrEval (edgesExtraShrOuts edges id_m) ⊢
      ([∗list] ρ_in ∈ nestInners,
        ctx₁.remAbsShr id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∗
        extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0)) ∗
      ([∗list] r_long ∈ outlLongs,
        ctx₁.remAbsShr id_m ((lookupRegionAbsId? (absIds.zip regions) r_long).getD 0) ∗
        extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))) := by
  have hchild_nil_eq : ∀ cids : List AbsId,
      (∀ cid ∈ cids, ctx₁.edgeChildTys id_m cid = []) →
      absChildOutOutputs ctx₁ id_m cids [] ⊢ [∗list] cid ∈ cids, ctx₁.remAbs id_m cid [] := by
    intro cids hc
    induction cids with
    | nil => exact BI.BigSepL.bigSepL_nil.mpr
    | cons c cs ih =>
      dsimp only [absChildOutOutputs]
      rw [hc c (.head _), List.length_nil, List.take_zero, List.drop_zero]
      simp only [Nat.zero_le, ↓reduceIte]
      exact (BI.sep_mono .rfl (ih fun q hq => hc q (.tail _ hq))).trans
        (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => ctx₁.remAbs id_m cid [])).mpr
  have hshr_eq : ∀ cids : List AbsId,
      absChildOutShrOutputs (GF := GF) ctx₁ id_m cids ⊣⊢
        [∗list] cid ∈ cids, ctx₁.remAbsShr id_m cid := by
    intro cids
    induction cids with
    | nil => exact .rfl
    | cons c cs ih =>
      dsimp only [absChildOutShrOutputs]
      exact (BI.sep_congr .rfl ih).trans
        (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => ctx₁.remAbsShr id_m cid)).symm
  constructor
  · have hr1 : absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ⊢
        ([∗list] ρ_in ∈ nestInners,
          ctx₁.remAbs id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) []) ∗
        ([∗list] r_long ∈ outlLongs,
          ctx₁.remAbs id_m ((lookupRegionAbsId? (absIds.zip regions) r_long).getD 0) []) := by
      refine (hchild_nil_eq _ hcons_nil).trans ((BI.BigSepL.bigSepL_perm hcons_perm).1.trans ?_)
      refine (BI.BigSepL.bigSepL_append.1).trans (BI.sep_mono ?_ ?_) <;>
        · rw [BI.BigSepL.bigSepL_map]
    have he1 : extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ⊢
        ([∗list] ρ_in ∈ nestInners, extraOutsEval ctx₁ id_m ((edgesExtraOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) []) ∗
        ([∗list] r_long ∈ outlLongs, extraOutsEval ctx₁ id_m ((edgesExtraOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0) []) := by
      refine (extraOutsEval_nil_eq_bigSepL_dm ctx₁ id_m _).1.trans ?_
      refine (edgesExtra_split_disj_dm (fun p : AbsId × (List DataVal → IProp GF) => p.1)
        _ (fun p => p.2 []) hnd_all hcov_out).trans ?_
      refine BI.sep_mono ?_ ?_ <;>
        · rw [BI.BigSepL.bigSepL_map]
          exact BI.BigSepL.bigSepL_mono fun {_ _} _ => (extraOutsEval_nil_eq_bigSepL_dm _ _ _).2
    refine (BI.sep_mono hr1 he1).trans ?_
    iintro ⟨⟨Hrn, Hro⟩, ⟨Hen, Heo⟩⟩
    isplitl [Hrn Hen]
    · iapply BI.BigSepL.bigSepL_sep_eqv.2; isplitl [Hrn]; · iexact Hrn
      · iexact Hen
    · iapply BI.BigSepL.bigSepL_sep_eqv.2; isplitl [Hro]; · iexact Hro
      · iexact Heo
  · have hr2 : absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ⊢
        ([∗list] ρ_in ∈ nestInners,
          ctx₁.remAbsShr id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0)) ∗
        ([∗list] r_long ∈ outlLongs,
          ctx₁.remAbsShr id_m ((lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)) := by
      refine (hshr_eq _).1.trans ((BI.BigSepL.bigSepL_perm hcons_perm).1.trans ?_)
      refine (BI.BigSepL.bigSepL_append.1).trans (BI.sep_mono ?_ ?_) <;>
        · rw [BI.BigSepL.bigSepL_map]
    have he2 : extraShrEval (edgesExtraShrOuts edges id_m) ⊢
        ([∗list] ρ_in ∈ nestInners, extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0)) ∗
        ([∗list] r_long ∈ outlLongs, extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)) := by
      refine (extraShrEval_eq_bigSepL_dm _).1.trans ?_
      refine (edgesExtra_split_disj_dm Prod.fst _ (fun p => p.2) hnd_all hcov_shr).trans ?_
      refine BI.sep_mono ?_ ?_ <;>
        · rw [BI.BigSepL.bigSepL_map]
          exact BI.BigSepL.bigSepL_mono fun {_ _} _ => (extraShrEval_eq_bigSepL_dm _).2
    refine (BI.sep_mono hr2 he2).trans ?_
    iintro ⟨⟨Hrn, Hro⟩, ⟨Hen, Heo⟩⟩
    isplitl [Hrn Hen]
    · iapply BI.BigSepL.bigSepL_sep_eqv.2; isplitl [Hrn]; · iexact Hrn
      · iexact Hen
    · iapply BI.BigSepL.bigSepL_sep_eqv.2; isplitl [Hro]; · iexact Hro
      · iexact Heo

theorem dagOutlEdgeBase_extract {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions : List RegionVar} {absIds : List AbsId}
    {r_long : RegionVar} {id_long : AbsId}
    {inRegions : List RegionVar} {waits : List AbsId}
    (hid_long : (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0 = id_long)
    (hnd_in : (inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0).Nodup)
    (hwaits_perm : (inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0).Perm waits)
    (hwait_nil : ∀ w ∈ waits, ctx₁.edgeChildTys w id_long = [])
    (hcov_in : ∀ e ∈ edges, e.consId = id_long →
      e.prodId ∈ inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) :
    ([∗list] rs ∈ inRegions, dagOutlEdgeBase ctx₁ edges regions absIds rs r_long) ⊢
      absChildOutInputs ctx₁ id_long waits [] ∗
      extraOutsEval ctx₁ id_long (edgesExtraIns edges id_long) [] := by
  have hsplit : ([∗list] rs ∈ inRegions, dagOutlEdgeBase ctx₁ edges regions absIds rs r_long) ⊢
      ([∗list] rs ∈ inRegions, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long []) ∗
      ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
        ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
          fun q => q.1 == id_long) []) := by
    iintro H
    iapply BI.BigSepL.bigSepL_sep_eqv.1
    iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ rs =>
        dagOutlEdgeBase ctx₁ edges regions absIds rs r_long)
      (Ψ := fun _ rs =>
        BI.sep (ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long [])
          (extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
            ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_long) [])) fun {_ rs} _ => by
      dsimp only [dagOutlEdgeBase]; rw [hid_long])
    iexact H
  have hrem : ([∗list] rs ∈ inRegions, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long []) ⊢
      absChildOutInputs ctx₁ id_long waits [] := by
    have hmap : ([∗list] cid ∈ inRegions.map (fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0),
        ctx₁.remAbs cid id_long []) =
        [∗list] rs ∈ inRegions, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long [] :=
      BI.BigSepL.bigSepL_map (f := fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
        (Φ := fun _ cid => ctx₁.remAbs cid id_long [])
    refine (hmap ▸ (BI.BigSepL.bigSepL_perm hwaits_perm).1).trans ?_
    clear hmap hwaits_perm hnd_in hcov_in hid_long hsplit
    induction waits with
    | nil => exact BI.BigSepL.bigSepL_nil.mp
    | cons w ws ih =>
      dsimp only [absChildOutInputs]
      rw [hwait_nil w (.head _), List.length_nil]
      simp only [List.take_nil, List.drop_nil]
      exact (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => ctx₁.remAbs cid id_long [])).mp |>.trans
        (BI.sep_mono .rfl (ih fun q hq => hwait_nil q (.tail _ hq)))
  have hex : ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
        ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
          fun q => q.1 == id_long) []) ⊢
      extraOutsEval ctx₁ id_long (edgesExtraIns edges id_long) [] := by
    have hflat : ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
          ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_long) []) ⊢
        [∗list] e ∈ edges.filter (fun e => e.consId == id_long), e.pred [] := by
      have h1 : ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
            ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_long) []) ⊢
          [∗list] rs ∈ inRegions, [∗list] e ∈ edges.filter (fun e =>
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)),
            e.pred [] := by
        refine BI.BigSepL.bigSepL_mono fun {_ rs} _ => ?_
        refine (extraOutsEval_nil_eq_bigSepL_dm _ _ _).1.trans ?_
        dsimp only [edgesExtraOuts]; rw [List.filter_map, BI.BigSepL.bigSepL_map, List.filter_filter]
        simp only [Function.comp_def]
        have hfeq : (edges.filter fun e => (e.consId == id_long) &&
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)) =
            edges.filter fun e =>
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long) := by
          apply List.filter_congr; intro e _; simp [Bool.and_comm]
        rw [hfeq]
      refine h1.trans ?_
      have hcov_cons : ∀ e ∈ edges.filter (fun e => e.consId == id_long),
          e.prodId ∈ inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0 := fun e he =>
        hcov_in e (List.mem_filter.mp he).1 (beq_iff_eq.mp (List.mem_filter.mp he).2)
      have hback : ([∗list] rs ∈ inRegions, [∗list] e ∈ edges.filter (fun e =>
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)),
              e.pred []) ⊢
          [∗list] e ∈ (inRegions.flatMap fun rs => edges.filter fun e =>
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)),
              e.pred [] := by
        clear h1 hnd_in hcov_cons hcov_in hwaits_perm hsplit hrem
        induction inRegions with
        | nil => exact .rfl
        | cons rs rest ih =>
          rw [List.flatMap_cons]
          exact (BI.BigSepL.bigSepL_cons (Φ := fun _ rs => [∗list] e ∈ _, _)).mp |>.trans
            ((BI.sep_mono .rfl ih).trans BI.BigSepL.bigSepL_append.mpr)
      refine hback.trans ?_
      have hperm_e : (inRegions.flatMap fun rs => edges.filter fun e =>
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)).Perm
          (edges.filter fun e => e.consId == id_long) := by
        have hp_c := edges_flatMap_filter_perm_dm id_long edges _ hnd_in hcov_in
        rw [List.flatMap_map] at hp_c; exact hp_c
      exact (BI.BigSepL.bigSepL_perm hperm_e).1
    refine hflat.trans ?_
    have hmap : ([∗list] p ∈ (edges.filter fun e => e.consId == id_long).map
          (fun (e : HandoffEdge GF) => (e.prodId, e.pred)), p.2 []) =
        [∗list] e ∈ edges.filter (fun e => e.consId == id_long), e.pred [] := by
      rw [BI.BigSepL.bigSepL_map]
    dsimp only [edgesExtraIns]; rw [← hmap]
    exact (extraOutsEval_nil_eq_bigSepL_dm _ _ _).2
  exact hsplit.trans (BI.sep_mono hrem hex)
where
  edges_flatMap_filter_perm_dm (id_p : AbsId) (es : List (HandoffEdge GF)) :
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
      have ih := edges_flatMap_filter_perm_dm id_p (es.filter fun e => !(e.prodId == id_o)) ids hnd' hcov'
      have hfilt_eq : (ids.flatMap fun id' => es.filter fun e => (e.prodId == id') && (e.consId == id_p)) =
          (ids.flatMap fun id' => (es.filter fun e => !(e.prodId == id_o)).filter
            fun e => (e.prodId == id') && (e.consId == id_p)) := by
        change (List.map _ ids).flatten = (List.map _ ids).flatten
        congr 1; apply List.map_congr_left; intro id' hid'
        rw [List.filter_filter]; apply List.filter_congr; intro e _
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

theorem dagOutlEdgeShr_extract {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions : List RegionVar} {absIds : List AbsId}
    {r_long : RegionVar} {id_long : AbsId}
    {inRegions : List RegionVar} {waits : List AbsId}
    (hid_long : (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0 = id_long)
    (hnd_in : (inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0).Nodup)
    (hwaits_perm : (inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0).Perm waits)
    (hcov_in : ∀ e ∈ edges, e.consId = id_long →
      e.prodId ∈ inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) :
    ([∗list] rs ∈ inRegions, dagOutlEdgeShr ctx₁ edges regions absIds rs r_long) ⊢
      ([∗list] cid ∈ waits, ctx₁.remAbsShr cid id_long) ∗
      extraShrEval (edgesExtraShrIns edges id_long) := by
  have hsplit : ([∗list] rs ∈ inRegions, dagOutlEdgeShr ctx₁ edges regions absIds rs r_long) ⊢
      ([∗list] rs ∈ inRegions, ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long) ∗
      ([∗list] rs ∈ inRegions, extraShrEval
        ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
          fun q => q.1 == id_long)) := by
    iintro H
    iapply BI.BigSepL.bigSepL_sep_eqv.1
    iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ rs =>
        dagOutlEdgeShr ctx₁ edges regions absIds rs r_long)
      (Ψ := fun _ rs =>
        BI.sep (ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long)
          (extraShrEval ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_long))) fun {_ rs} _ => by
      dsimp only [dagOutlEdgeShr]; rw [hid_long])
    iexact H
  have hrem : ([∗list] rs ∈ inRegions, ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long) ⊢
      [∗list] cid ∈ waits, ctx₁.remAbsShr cid id_long := by
    have hmap : ([∗list] cid ∈ inRegions.map (fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0),
        ctx₁.remAbsShr cid id_long) =
        [∗list] rs ∈ inRegions, ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_long :=
      BI.BigSepL.bigSepL_map (f := fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
        (Φ := fun _ cid => ctx₁.remAbsShr cid id_long)
    exact hmap ▸ (BI.BigSepL.bigSepL_perm hwaits_perm).1
  have hex : ([∗list] rs ∈ inRegions, extraShrEval
        ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
          fun q => q.1 == id_long)) ⊢
      extraShrEval (edgesExtraShrIns edges id_long) := by
    have hflat : ([∗list] rs ∈ inRegions, extraShrEval
          ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_long)) ⊢
        [∗list] e ∈ edges.filter (fun e => e.consId == id_long), e.shrPred := by
      have h1 : ([∗list] rs ∈ inRegions, extraShrEval
            ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_long)) ⊢
          [∗list] rs ∈ inRegions, [∗list] e ∈ edges.filter (fun e =>
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)),
            e.shrPred := by
        refine BI.BigSepL.bigSepL_mono fun {_ rs} _ => ?_
        refine (extraShrEval_eq_bigSepL_dm _).1.trans ?_
        dsimp only [edgesExtraShrOuts]; rw [List.filter_map, BI.BigSepL.bigSepL_map, List.filter_filter]
        simp only [Function.comp_def]
        have hfeq : (edges.filter fun e => (e.consId == id_long) &&
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)) =
            edges.filter fun e =>
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long) := by
          apply List.filter_congr; intro e _; simp [Bool.and_comm]
        rw [hfeq]
      refine h1.trans ?_
      have hback : ([∗list] rs ∈ inRegions, [∗list] e ∈ edges.filter (fun e =>
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)),
              e.shrPred) ⊢
          [∗list] e ∈ (inRegions.flatMap fun rs => edges.filter fun e =>
              (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)),
              e.shrPred := by
        clear h1 hnd_in hcov_in hwaits_perm hsplit hrem
        induction inRegions with
        | nil => exact .rfl
        | cons rs rest ih =>
          rw [List.flatMap_cons]
          exact (BI.BigSepL.bigSepL_cons (Φ := fun _ rs => [∗list] e ∈ _, _)).mp |>.trans
            ((BI.sep_mono .rfl ih).trans BI.BigSepL.bigSepL_append.mpr)
      refine hback.trans ?_
      have hperm_e : (inRegions.flatMap fun rs => edges.filter fun e =>
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_long)).Perm
          (edges.filter fun e => e.consId == id_long) := by
        have hp_c := dagOutlEdgeBase_extract.edges_flatMap_filter_perm_dm id_long edges _ hnd_in hcov_in
        rw [List.flatMap_map] at hp_c; exact hp_c
      exact (BI.BigSepL.bigSepL_perm hperm_e).1
    refine hflat.trans ?_
    have hmap : ([∗list] p ∈ (edges.filter fun e => e.consId == id_long).map
          (fun (e : HandoffEdge GF) => (e.prodId, e.shrPred)), p.2) =
        [∗list] e ∈ edges.filter (fun e => e.consId == id_long), e.shrPred := by
      rw [BI.BigSepL.bigSepL_map]
    dsimp only [edgesExtraShrIns]; rw [← hmap]
    exact (extraShrEval_eq_bigSepL_dm _).2
  exact hsplit.trans (BI.sep_mono hrem hex)

end DagInitAndEdgeBridge

/-! ## Section 4: Region-Level `pipe_r` & `main_r` DAG Contract Extraction -/

section DagRegionExtract

private theorem pendingProjBorrowAtom_congr_hv_in_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {ctx : NestedResCtx GF}
    (hindep : ∀ ℓ v shr hv₁ hv₂, ctx.resLoan ℓ v shr hv₁ ⊢ ctx.resLoan ℓ v shr hv₂)
    {ℓ : LLBC.Loan} {τ : Ty} {R : List RegionVar} {hv₁ hv₂ hv_ret : DataVal} :
    pendingProjBorrowAtom (GF := GF) γt E ctx ℓ τ R hv₁ hv_ret ⊢
      pendingProjBorrowAtom γt E ctx ℓ τ R hv₂ hv_ret := by
  dsimp only [pendingProjBorrowAtom]
  iintro H
  iintro %v_gb %shr_gb Hres
  ihave Hres' := hindep ℓ v_gb shr_gb hv₂ hv₁ $$ Hres
  iapply H $$ %v_gb %shr_gb Hres'

theorem concreteDagPendingProjInputs_to_abs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List InitMutLeaf} {hvs : List DataVal},
      (∀ m ∈ ms, m.ℓ_pl = L m.ℓ_ext) →
      (∀ m ∈ ms, ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx.resBor m.ℓ_ext v shr) →
      concreteDagPendingProjInputs (GF := GF) γt resBor r (ms.map fun m => (m.ℓ_pl, m.τ)) hvs ⊢
        absPendingProjInputs γt ctx (ms.map fun m => .pendingProjLoans m.ℓ_ext m.τ [r]) hvs
  | [], [], _, _ => .rfl
  | [], _ :: _, _, _ => BI.false_elim
  | m :: ms, hvs, hL, hrb => by
    have hL_m := hL m (.head _)
    simp only [List.map_cons, concreteDagPendingProjInputs, absPendingProjInputs]
    cases hgb : giveBackDataTy? [r] m.τ with
    | none =>
      have hgb' : giveBackDataTyDag? [r] m.τ = none := hgb
      rw [hgb']
      dsimp only [pendingProjLoanShrAtom, mkConcreteDagResCtx]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · icases Hhd with ⟨%v, %shr, Hrb, Hps⟩
        iexists v, shr
        isplitl [Hrb]; · iapply (hrb m (.head _) v shr); iexact Hrb
        · iexact Hps
      · iapply (concreteDagPendingProjInputs_to_abs
          (fun q hq => hL q (.tail _ hq)) (fun q hq => hrb q (.tail _ hq)))
        iexact Htl
    | some dty =>
      have hgb' : giveBackDataTyDag? [r] m.τ = some dty := hgb
      rw [hgb']
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        dsimp only [pendingProjLoanAtom, mkConcreteDagResCtx]
        iintro ⟨Hhd, Htl⟩
        isplitl [Hhd]
        · icases Hhd with ⟨%v, %shr, Hrb, Hrest⟩
          iexists v, shr
          isplitl [Hrb]; · iapply (hrb m (.head _) v shr); iexact Hrb
          · iexact Hrest
        · iapply (concreteDagPendingProjInputs_to_abs
            (fun q hq => hL q (.tail _ hq)) (fun q hq => hrb q (.tail _ hq)))
          iexact Htl

theorem concreteDagPendingProjShrInputs_to_abs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List InitMutLeaf},
      (∀ m ∈ ms, m.ℓ_pl = L m.ℓ_ext) →
      (∀ m ∈ ms, ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx.resBor m.ℓ_ext v shr) →
      concreteDagPendingProjShrInputs (GF := GF) γt resBor r (ms.map fun m => (m.ℓ_pl, m.τ)) ⊢
        absPendingProjShrInputs γt ctx (ms.map fun m => .pendingProjLoans m.ℓ_ext m.τ [r])
  | [], _, _ => .rfl
  | m :: ms, hL, hrb => by
    simp only [List.map_cons, concreteDagPendingProjShrInputs, absPendingProjShrInputs,
      pendingProjLoanShrAtom, mkConcreteDagResCtx]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · icases Hhd with ⟨%v, %shr, Hrb, Hps⟩
      iexists v, shr
      isplitl [Hrb]; · iapply (hrb m (.head _) v shr); iexact Hrb
      · iexact Hps
    · iapply (concreteDagPendingProjShrInputs_to_abs
        (fun q hq => hL q (.tail _ hq)) (fun q hq => hrb q (.tail _ hq)))
      iexact Htl

theorem concreteDagPendingProjInputs_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF} {r : RegionVar} :
    ∀ {slots : List (LLBC.Loan × Ty)} {hvs : List DataVal},
      concreteDagPendingProjInputs (GF := GF) γt resBor r slots hvs ⊢
        concreteDagPendingProjInputs γt resBor r slots hvs ∗
          ⌜List.Forall₂ DataValHasTy hvs (slots.filterMap fun p => giveBackDataTyDag? [r] p.2)⌝
  | [], [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact .nil
  | [], _ :: _ => BI.false_elim
  | (ℓ, τ) :: rest, hvs => by
    dsimp only [concreteDagPendingProjInputs, List.filterMap_cons]
    cases hgb : giveBackDataTyDag? [r] τ with
    | none =>
      dsimp only [Option.toList]
      iintro ⟨Hhd, Htl⟩
      icases concreteDagPendingProjInputs_dataValHasTy (slots := rest) (hvs := hvs) $$ Htl with ⟨Htl', %hfa⟩
      isplitl [Hhd Htl']; · iframe Hhd Htl'
      · ipureintro; exact hfa
    | some dty =>
      dsimp only
      cases hvs with
      | nil => exact BI.false_elim
      | cons hv hvs' =>
        iintro ⟨Hhd, Htl⟩
        icases concreteDagPendingProjInputs_dataValHasTy (slots := rest) (hvs := hvs') $$ Htl with ⟨Htl', %hfa⟩
        dsimp only [pendingProjLoanAtom]
        icases Hhd with ⟨%v_new, %shr_new, Hrb, Hps, Hpm⟩
        have hgb_eq : giveBackDataTy [r] τ = dty := by simp [giveBackDataTy, hgb]
        ihave Hpm_c : concreteProjMut γt r [(τ, v_new)] [hv] ∗
            ⌜List.Forall₂ DataValHasTy [hv] ([(τ, v_new)].map fun p => giveBackDataTy [r] p.1)⌝ $$ [Hpm]
        · iapply concreteProjMut_extract_dataValHasTy
          dsimp only [concreteProjMut]
          isplitl [Hpm]; · iexact Hpm
          · ipureintro; trivial
        icases Hpm_c with ⟨Hpm_c', %hfa_c⟩
        have hdef : concreteProjMut (GF := GF) γt r [(τ, v_new)] [hv] ⊢
            iprop(ProjResMut γt [r] τ v_new hv ∗ ⌜True⌝) := by
          dsimp only [concreteProjMut]; iintro H; iexact H
        icases hdef $$ Hpm_c' with ⟨Hpm', _⟩
        cases hfa_c with
        | cons hdv _ =>
          dsimp only at hdv; rw [hgb_eq] at hdv
          isplitl [Hrb Hps Hpm' Htl']
          · isplitl [Hrb Hps Hpm']
            · iexists v_new, shr_new; iframe Hrb Hps Hpm'
            · iexact Htl'
          · ipureintro; exact .cons hdv hfa

private theorem absPendingProjShrOutputs_to_concreteDag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} :
    ∀ {ms : List RetMutLeaf},
      (∀ m ∈ ms, ∀ v shr hv, resLoan (L m.ℓ_ret) v shr hv ⊢ ctx.resLoan m.ℓ_ret v shr hv) →
      absPendingProjShrOutputs (GF := GF) γt E ctx
          (ms.map fun m => .pendingProjBorrows m.ℓ_ret m.τ [r]) ⊢
        concreteDagPendingProjShrOutputs γt E resLoan r (ms.map fun m => (L m.ℓ_ret, m.τ))
  | [], _ => .rfl
  | m :: ms, hrl => by
    dsimp only [List.map, absPendingProjShrOutputs, concreteDagPendingProjShrOutputs,
      pendingProjBorrowShrAtom, mkConcreteDagResCtx]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · iintro %v_gb %shr_gb %hv_gb Hres
      ihave Hres' := hrl m (.head _) v_gb shr_gb hv_gb $$ Hres
      iapply Hhd $$ %v_gb %shr_gb %hv_gb Hres'
    · iapply (absPendingProjShrOutputs_to_concreteDag fun q hq => hrl q (.tail _ hq))
      iexact Htl

private theorem absPendingProjOutputs_append_emp_tail_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps₁, p.isPendingProjBorrows = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₀ ++ ps₁) hvs =
        absPendingProjOutputs γt M ctx inTable ps₀ hvs
  | [], ps₁, hvs, hnp => by
    cases hvs <;> simp only [List.nil_append] <;>
    · induction ps₁ with
      | nil => rfl
      | cons p ps ih =>
        have hp := hnp p (.head _)
        cases p with
        | pendingProjBorrows _ _ _ => simp [AbsProj.isPendingProjBorrows] at hp
        | _ => exact ih (fun q hq => hnp q (.tail _ hq))
  | .pendingProjBorrows ℓ τ R :: ps₀, ps₁, hvs, hnp => by
    simp only [List.cons_append, absPendingProjOutputs]
    cases giveBackDataTy? R τ with
    | none =>
      exact congrArg (fun q => iprop(_ ∗ q))
        (absPendingProjOutputs_append_emp_tail_dag (ps₀ := ps₀) (ps₁ := ps₁) (hvs := hvs) hnp)
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons _ hvs' =>
        exact congrArg (fun q => iprop(_ ∗ q))
          (absPendingProjOutputs_append_emp_tail_dag (ps₀ := ps₀) (ps₁ := ps₁) (hvs := hvs') hnp)
  | .projLoans _ _ _ :: ps₀, ps₁, hvs, hnp
  | .projBorrows _ _ _ :: ps₀, ps₁, hvs, hnp
  | .pendingProjLoans _ _ _ :: ps₀, ps₁, hvs, hnp =>
    absPendingProjOutputs_append_emp_tail_dag (ps₀ := ps₀) (ps₁ := ps₁) (hvs := hvs) hnp

private theorem absPendingProjOutputs_to_concreteDag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {ctx : NestedResCtx GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {r : RegionVar} {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ms : List RetMutLeaf} {childHVs retHVs : List DataVal},
      (∀ m ∈ ms, ∀ v shr hv₁ hv₂, resLoan (L m.ℓ_ret) v shr hv₁ ⊢ ctx.resLoan m.ℓ_ret v shr hv₂) →
      childHVs.length = ((ms.map fun m => (L m.ℓ_ret, m.τ)).filterMap fun p => giveBackDataTyDag? [r] p.2).length →
      absPendingProjOutputs (GF := GF) γt E ctx inTable
          (ms.map fun m => .pendingProjBorrows m.ℓ_ret m.τ [r]) retHVs ⊢
        concreteDagPendingProjOutputs γt E resLoan r childHVs
          (ms.map fun m => (L m.ℓ_ret, m.τ)) retHVs
  | [], childHVs, [], _, hcl => by
    cases childHVs with
    | nil => exact .rfl
    | cons _ _ => simp at hcl
  | [], _, _ :: _, _, _ => by
    dsimp only [List.map, absPendingProjOutputs]
    exact BI.false_elim
  | m :: ms, childHVs, retHVs, hrl, hcl => by
    dsimp only [List.map, absPendingProjOutputs]
    cases hgb : giveBackDataTy? [r] m.τ with
    | none =>
      have hgb' : giveBackDataTyDag? [r] m.τ = none := hgb
      have hconc_none : concreteDagPendingProjOutputs (GF := GF) γt E resLoan r childHVs
          ((L m.ℓ_ret, m.τ) :: ms.map fun q => (L q.ℓ_ret, q.τ)) retHVs =
          iprop(pendingProjBorrowShrAtom γt E (mkConcreteDagResCtx (fun _ _ _ => iprop(emp)) resLoan)
            (L m.ℓ_ret) m.τ [r] ∗
            concreteDagPendingProjOutputs γt E resLoan r childHVs
              (ms.map fun q => (L q.ℓ_ret, q.τ)) retHVs) := by
        cases childHVs <;> cases retHVs <;> simp [concreteDagPendingProjOutputs, hgb']
      rw [hconc_none]
      dsimp only [pendingProjBorrowShrAtom, mkConcreteDagResCtx]
      have hcl' : childHVs.length =
          ((ms.map fun q => (L q.ℓ_ret, q.τ)).filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
        simpa [List.map, hgb'] using hcl
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · iintro %v_gb %shr_gb %hv_gb Hres
        ihave Hres' := hrl m (.head _) v_gb shr_gb hv_gb hv_gb $$ Hres
        iapply Hhd $$ %v_gb %shr_gb %hv_gb Hres'
      · iapply (absPendingProjOutputs_to_concreteDag (fun q hq => hrl q (.tail _ hq)) hcl')
        iexact Htl
    | some dty =>
      have hgb' : giveBackDataTyDag? [r] m.τ = some dty := hgb
      cases retHVs with
      | nil => exact BI.false_elim
      | cons hv_ret retHVs' =>
        cases childHVs with
        | nil => simp [List.map, hgb'] at hcl
        | cons hv_in childHVs' =>
          dsimp only [concreteDagPendingProjOutputs]
          rw [hgb']
          have hcl' : childHVs'.length =
              ((ms.map fun q => (L q.ℓ_ret, q.τ)).filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
            simpa [List.map, hgb'] using hcl
          iintro ⟨Hhd, Htl⟩
          isplitl [Hhd]
          · dsimp only [pendingProjBorrowAtom, mkConcreteDagResCtx]
            iintro %v_gb %shr_gb Hres
            ihave Hres' := hrl m (.head _) v_gb shr_gb hv_in
              (lookupPendingLoanInVal ctx inTable m.ℓ_ret m.τ) $$ Hres
            iapply Hhd $$ %v_gb %shr_gb Hres'
          · iapply (absPendingProjOutputs_to_concreteDag (fun q hq => hrl q (.tail _ hq)) hcl')
            iexact Htl

private theorem mutBeforeSymProjDag_all_symProj_of_append :
    ∀ {ls₀ ls₁ : List InternalLink},
      InternalLink.mutBeforeSymProjDag (ls₀ ++ ls₁) = Bool.true →
      (∃ l ∈ ls₀, ∃ σ τ, l = .symProj σ τ) →
      ∀ l ∈ ls₁, ∃ σ τ, l = .symProj σ τ ∧ τ.hasShrBorrows = Bool.false
  | [], _, _, ⟨_, hm, _⟩ => by cases hm
  | .symProj _ _ :: rest, ls₁, hord, _ => by
    rw [List.cons_append] at hord
    dsimp only [InternalLink.mutBeforeSymProjDag] at hord
    obtain ⟨_, hrest⟩ := Bool.and_eq_true _ _ |>.mp hord
    rw [List.all_eq_true] at hrest
    intro l hl
    have hl' := hrest l (List.mem_append_right _ hl)
    cases l with
    | mutLoan _ _ => simp at hl'
    | symProj σ τ => exact ⟨σ, τ, rfl, Bool.eq_false_iff.mpr (by simpa using hl')⟩
  | .mutLoan _ _ :: rest, ls₁, hord, ⟨l, hm, hsym⟩ => by
    rw [List.cons_append] at hord
    dsimp only [InternalLink.mutBeforeSymProjDag] at hord
    obtain ⟨_, hrest⟩ := Bool.and_eq_true _ _ |>.mp hord
    rcases List.mem_cons.mp hm with rfl | hm'
    · obtain ⟨_, _, hcon⟩ := hsym; cases hcon
    · exact mutBeforeSymProjDag_all_symProj_of_append hrest ⟨l, hm', hsym⟩

private abbrev linkMutSlot? : InternalLink → Option (Loan × Ty)
  | .mutLoan ℓ τ => some (ℓ, τ)
  | _ => none

private theorem filterMap_flatMap_eq {α β γ : Type _} (f : α → List β) (g : β → Option γ) :
    ∀ (xs : List α), (xs.flatMap fun x => (f x).filterMap g) = (xs.flatMap f).filterMap g
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.filterMap_append, filterMap_flatMap_eq f g xs]

private theorem flatMap_flatMap_eq {α β γ : Type _} (f : α → List β) (g : β → List γ) :
    ∀ (xs : List α), (xs.flatMap fun x => (f x).flatMap g) = (xs.flatMap f).flatMap g
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.flatMap_append, flatMap_flatMap_eq f g xs]

theorem outlInEdges_extract_rem {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {outlLinks : RegionVar × RegionVar → List InternalLink} {r : RegionVar} :
    ∀ (inRegions : List RegionVar) (cvs : List DataVal),
      InternalLink.mutBeforeSymProjDag (inRegions.flatMap fun rs => outlLinks (rs, r)) = Bool.true →
      (∀ rs ∈ inRegions, InternalLink.mutBeforeSymProjDag (outlLinks (rs, r)) = Bool.true) →
      (∀ rs ∈ inRegions, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true) →
      cvs.length = (inRegions.map fun rs => (outlLinks (rs, r)).length).sum →
      let allMutSlots := inRegions.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?
      let allProjs := inRegions.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)
      concreteChildEdgesIn (fun rs _ cvs => remLinksResDag γt L S_sym rs (outlLinks (rs, r)) cvs) r
        (inRegions.map fun rs => (rs, (outlLinks (rs, r)).length)) cvs ⊢
        ∃ nestedIns : List (LLBC.Val × ShrList),
          absMutLoanInputsNested (GF := GF) γt L allMutSlots (cvs.take allMutSlots.length) nestedIns ∗
          absProjMutInputs γt S_sym allProjs (cvs.drop allMutSlots.length) ∗
          absProjShrInputs γt S_sym allProjs
  | [], cvs, _, _, _, hlen => by
    cases cvs with
    | nil =>
      simp only [List.map_nil, concreteChildEdgesIn, List.flatMap_nil, List.take_nil, List.drop_nil]
      iintro _
      iexists []; dsimp only [absMutLoanInputsNested, absProjMutInputs, absProjShrInputs]
      isplitl []; · ipureintro; trivial
      · isplitl [] <;> (ipureintro; trivial)
    | cons _ _ => simp at hlen
  | rs :: rest, cvs, hflat_ord, hord, hvalid, hlen => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons] at hlen hflat_ord ⊢
    have hle_rs : (outlLinks (rs, r)).length ≤ cvs.length := by omega
    dsimp only [concreteChildEdgesIn]
    simp only [hle_rs, ↓reduceIte]
    have hlen_drop : (cvs.drop (outlLinks (rs, r)).length).length =
        (rest.map fun rs' => (outlLinks (rs', r)).length).sum := by
      rw [List.length_drop]; omega
    obtain ⟨ls_mut, ls_sym, heq_rs, hmut_rs, hsym_rs⟩ :=
      mutBeforeSymProjDag_split (hord rs (.head _))
    have hvalid_rs := hvalid rs (.head _)
    have hvalid_mut : ∀ l ∈ ls_mut, (l.dataTy rs).isSome = Bool.true := fun l hl =>
      hvalid_rs l (heq_rs ▸ List.mem_append_left _ hl)
    have hvalid_sym : ∀ l ∈ ls_sym, (l.dataTy rs).isSome = Bool.true := fun l hl =>
      hvalid_rs l (heq_rs ▸ List.mem_append_right _ hl)
    have hm_len : (ls_mut.filterMap (InternalLink.dataTy rs)).length = ls_mut.length := by
      clear hflat_ord hord hlen hlen_drop heq_rs hsym_rs hvalid_rs hvalid_sym hvalid_mut
      induction ls_mut with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨ℓ, τ, rfl, _⟩ := hmut_rs l (.head _)
        simp only [List.filterMap_cons, InternalLink.dataTy, List.length_cons,
          ih (fun q hq => hmut_rs q (.tail _ hq))]
    have hrs_len : (outlLinks (rs, r)).length = ls_mut.length + ls_sym.length := by
      rw [heq_rs, List.length_append]
    have hmut_le_take : ls_mut.length ≤ (cvs.take (outlLinks (rs, r)).length).length := by
      rw [List.length_take, Nat.min_eq_left hle_rs, hrs_len]; exact Nat.le_add_right _ _
    have hmut_fm : (outlLinks (rs, r)).filterMap linkMutSlot? = ls_mut.filterMap linkMutSlot? := by
      rw [heq_rs, List.filterMap_append]
      have hnil_s : ls_sym.filterMap linkMutSlot? = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro l hl; obtain ⟨_, _, rfl, _⟩ := hsym_rs l hl; rfl
      rw [hnil_s, List.append_nil]
    have hmut_fm_len : (ls_mut.filterMap linkMutSlot?).length = ls_mut.length := by
      clear hflat_ord hord hlen hlen_drop heq_rs hsym_rs hvalid_rs hm_len hrs_len hmut_le_take hmut_fm hvalid_mut hvalid_sym
      induction ls_mut with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨ℓ, τ, rfl, _⟩ := hmut_rs l (.head _)
        simp [linkMutSlot?, ih (fun q hq => hmut_rs q (.tail _ hq))]
    have hproj_fm : (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs) =
        ls_sym.flatMap (InternalLink.mainProjs rs) := by
      rw [heq_rs, List.flatMap_append]
      have hnil_m : ls_mut.flatMap (InternalLink.mainProjs rs) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro l hl; obtain ⟨_, _, rfl, _⟩ := hmut_rs l hl; rfl
      rw [hnil_m, List.nil_append]
    have hord_rest : InternalLink.mutBeforeSymProjDag (rest.flatMap fun rs' => outlLinks (rs', r)) = Bool.true := by
      clear hord hvalid hlen hlen_drop heq_rs hmut_rs hsym_rs hvalid_rs hm_len hrs_len hmut_le_take
        hmut_fm hmut_fm_len hproj_fm hvalid_mut hvalid_sym hle_rs
      generalize hxs_eq : (outlLinks (rs, r)) = xs at hflat_ord
      clear hxs_eq
      induction xs with
      | nil => exact hflat_ord
      | cons l ls ih =>
        cases l with
        | mutLoan _ τ =>
          dsimp only [List.cons_append, InternalLink.mutBeforeSymProjDag] at hflat_ord
          exact ih ((Bool.and_eq_true _ _).mp hflat_ord).2
        | symProj _ τ =>
          dsimp only [List.cons_append, InternalLink.mutBeforeSymProjDag] at hflat_ord
          have hall := ((Bool.and_eq_true _ _).mp hflat_ord).2
          rw [List.all_eq_true] at hall
          have hsub : ∀ l' ∈ rest.flatMap (fun rs' => outlLinks (rs', r)),
              ∃ σ' τ', l' = .symProj σ' τ' ∧ τ'.hasShrBorrows = Bool.false := fun l' hl' => by
            have hb := hall l' (List.mem_append_right _ hl')
            cases l' with
            | mutLoan _ _ => simp at hb
            | symProj σ' τ' => exact ⟨σ', τ', rfl, Bool.eq_false_iff.mpr (by simpa using hb)⟩
          clear hall hflat_ord ih ls
          generalize hrest_eq : (rest.flatMap fun rs' => outlLinks (rs', r)) = ls_rest
          rw [hrest_eq] at hsub
          clear hrest_eq
          induction ls_rest with
          | nil => rfl
          | cons l' ls' _ =>
            obtain ⟨σ', τ', rfl, hns⟩ := hsub l' (.head _)
            simp only [InternalLink.mutBeforeSymProjDag, hns, Bool.not_false, Bool.true_and, List.all_eq_true]
            intro q hq
            obtain ⟨σ'', τ'', rfl, hqns⟩ := hsub q (.tail _ hq)
            simp [hqns]
    iintro ⟨Hhd, Htl⟩
    have Hhd_split : remLinksResDag (GF := GF) γt L S_sym rs (outlLinks (rs, r)) (cvs.take (outlLinks (rs, r)).length) ⊢
        (∃ nis₀ : List (LLBC.Val × ShrList),
          absMutLoanInputsNested γt L
            (ls_mut.filterMap linkMutSlot?)
            ((cvs.take (outlLinks (rs, r)).length).take ls_mut.length) nis₀) ∗
        (absProjMutInputs γt S_sym (ls_sym.flatMap (InternalLink.mainProjs rs))
            ((cvs.take (outlLinks (rs, r)).length).drop ls_mut.length) ∗
          absProjShrInputs γt S_sym (ls_sym.flatMap (InternalLink.mainProjs rs))) := by
      rw [heq_rs]
      refine (remLinksResDag_append γt L S_sym rs hvalid_mut (by rw [← heq_rs, hm_len]; exact hmut_le_take)).1.trans ?_
      rw [hm_len]
      exact BI.sep_mono
        (remLinksResDag_to_absMutLoanInputsNested (S_sym := S_sym) (r := rs) (fun l hl =>
          ⟨_, _, (hmut_rs l hl).choose_spec.choose_spec.1⟩))
        (remLinksResDag_to_absProjInputs (L := L) (fun l hl =>
          ⟨_, _, (hsym_rs l hl).choose_spec.choose_spec.1⟩) hvalid_sym)
    icases Hhd_split $$ Hhd with ⟨⟨%nis₀, Hmut₀⟩, ⟨Hpm₀, Hps₀⟩⟩
    icases (outlInEdges_extract_rem rest (cvs.drop (outlLinks (rs, r)).length) hord_rest
        (fun q hq => hord q (.tail _ hq)) (fun q hq => hvalid q (.tail _ hq)) hlen_drop) $$ Htl
      with ⟨%nis_tl, Hmut_tl, Hpm_tl, Hps_tl⟩
    by_cases hsym_case : ls_sym = []
    · have hrs_eq_mut : (outlLinks (rs, r)).length = ls_mut.length := by rw [hrs_len, hsym_case]; simp
      have htake_mut_all : (cvs.take (outlLinks (rs, r)).length).take ls_mut.length =
          cvs.take ls_mut.length := by rw [hrs_eq_mut, List.take_take, Nat.min_self]
      have hproj_nil : ls_sym.flatMap (InternalLink.mainProjs rs) = [] := by rw [hsym_case]; rfl
      have hcvs_take :
          cvs.take (ls_mut.length + (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?).length) =
          cvs.take ls_mut.length ++
          (cvs.drop (outlLinks (rs, r)).length).take
            (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?).length := by
        rw [hrs_eq_mut, List.take_add]
      have hcvs_drop :
          cvs.drop (ls_mut.length + (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?).length) =
          (cvs.drop (outlLinks (rs, r)).length).drop
            (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?).length := by
        rw [hrs_eq_mut, List.drop_drop, Nat.add_comm]
      iclear Hpm₀ Hps₀
      iexists nis₀ ++ nis_tl
      rw [hmut_fm, hproj_fm, hproj_nil, List.nil_append, List.length_append, hmut_fm_len, hcvs_take, hcvs_drop]
      isplitl [Hmut₀ Hmut_tl]
      · iapply (absMutLoanInputsNested_append_split (by
          rw [hmut_fm_len, List.length_take, Nat.min_eq_left (by omega)]))
        rw [← htake_mut_all]
        iframe Hmut₀ Hmut_tl
      · isplitl [Hpm_tl]; · iexact Hpm_tl
        · iexact Hps_tl
    · obtain ⟨l₀, ls₀, hsym_cons⟩ := List.exists_cons_of_ne_nil hsym_case
      have hall_rest := mutBeforeSymProjDag_all_symProj_of_append hflat_ord
        ⟨l₀, heq_rs ▸ List.mem_append_right _ (hsym_cons ▸ .head _),
          (hsym_rs l₀ (hsym_cons ▸ .head _)).choose,
          (hsym_rs l₀ (hsym_cons ▸ .head _)).choose_spec.choose,
          (hsym_rs l₀ (hsym_cons ▸ .head _)).choose_spec.choose_spec.1⟩
      have hrest_mut_nil :
          (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro rs' hrs'
        rw [List.filterMap_eq_nil_iff]
        intro q hq
        obtain ⟨_, _, rfl, _⟩ := hall_rest q (List.mem_flatMap.mpr ⟨rs', hrs', hq⟩)
        rfl
      have htake_mut : cvs.take ((ls_mut.filterMap linkMutSlot?).length) =
          (cvs.take (outlLinks (rs, r)).length).take ls_mut.length := by
        rw [hmut_fm_len, List.take_take, Nat.min_eq_left (by rw [hrs_len]; exact Nat.le_add_right _ _)]
      have hdrop_mut : cvs.drop ((ls_mut.filterMap linkMutSlot?).length) =
          (cvs.take (outlLinks (rs, r)).length).drop ls_mut.length ++
            cvs.drop (outlLinks (rs, r)).length := by
        rw [hmut_fm_len]
        have hle_take : ls_mut.length ≤ (cvs.take (outlLinks (rs, r)).length).length := by
          rw [List.length_take, Nat.min_eq_left hle_rs, hrs_len]; exact Nat.le_add_right _ _
        have h := congrArg (List.drop ls_mut.length) (List.take_append_drop (outlLinks (rs, r)).length cvs)
        rw [List.drop_append_of_le_length hle_take] at h
        exact h.symm
      have hmut_tl_eq :
          absMutLoanInputsNested (GF := GF) γt L
            (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?)
            ((cvs.drop (outlLinks (rs, r)).length).take
              (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?).length)
            nis_tl =
          absMutLoanInputsNested γt L [] [] nis_tl := by
        rw [hrest_mut_nil, List.length_nil, List.take_zero]
      have hpm_tl_eq :
          absProjMutInputs (GF := GF) γt S_sym
            (rest.flatMap fun rs' => (outlLinks (rs', r)).flatMap (InternalLink.mainProjs rs'))
            ((cvs.drop (outlLinks (rs, r)).length).drop
              (rest.flatMap fun rs' => (outlLinks (rs', r)).filterMap linkMutSlot?).length) =
          absProjMutInputs γt S_sym
            (rest.flatMap fun rs' => (outlLinks (rs', r)).flatMap (InternalLink.mainProjs rs'))
            (cvs.drop (outlLinks (rs, r)).length) := by
        rw [hrest_mut_nil, List.length_nil, List.drop_zero]
      ihave Hmut_tl' : absMutLoanInputsNested (GF := GF) γt L [] [] nis_tl $$ [Hmut_tl]
      · rw [← hmut_tl_eq]; iexact Hmut_tl
      ihave Hpm_tl' : absProjMutInputs (GF := GF) γt S_sym
          (rest.flatMap fun rs' => (outlLinks (rs', r)).flatMap (InternalLink.mainProjs rs'))
          (cvs.drop (outlLinks (rs, r)).length) $$ [Hpm_tl]
      · rw [← hpm_tl_eq]; iexact Hpm_tl
      have hnis_tl_nil : ∀ {nis : List (LLBC.Val × ShrList)},
          absMutLoanInputsNested (GF := GF) γt L [] [] nis ⊢ ⌜nis = []⌝ := by
        intro nis; cases nis with
        | nil => iintro _; ipureintro; rfl
        | cons _ _ => exact BI.false_elim
      icases hnis_tl_nil $$ Hmut_tl' with %hnis_nil; subst hnis_nil
      iexists nis₀
      rw [hmut_fm, hrest_mut_nil, List.append_nil, hproj_fm, htake_mut, hdrop_mut]
      isplitl [Hmut₀]; · iexact Hmut₀
      isplitl [Hpm₀ Hpm_tl']
      · have hsym_slot_len_aux : ∀ (ls : List InternalLink),
            (∀ l ∈ ls, ∃ σ τ, l = .symProj σ τ ∧ τ.hasShrBorrows = Bool.false) →
            (∀ l ∈ ls, (l.dataTy rs).isSome = Bool.true) →
            ((ls.flatMap (InternalLink.mainProjs rs)).filterMap AbsProj.projLoansSlotData?).length = ls.length := by
          intro ls
          induction ls with
          | nil => intro _ _; rfl
          | cons l ls ih =>
            intro hs hv_all
            have hv := hv_all l (.head _)
            obtain ⟨σ, τ, rfl, _⟩ := hs l (.head _)
            dsimp only [InternalLink.dataTy] at hv
            obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp hv
            simp [InternalLink.mainProjs, AbsProj.projLoansSlotData?, hdty,
              ih (fun q hq => hs q (.tail _ hq)) (fun q hq => hv_all q (.tail _ hq))]
        have hsym_slot_len := hsym_slot_len_aux ls_sym hsym_rs hvalid_sym
        have hlen_p0 : ((cvs.take (outlLinks (rs, r)).length).drop ls_mut.length).length =
            ((ls_sym.flatMap (InternalLink.mainProjs rs)).filterMap AbsProj.projLoansSlotData?).length := by
          rw [hsym_slot_len, List.length_drop, List.length_take, Nat.min_eq_left hle_rs, hrs_len]; omega
        iapply (absProjMutInputs_append hlen_p0).mpr
        iframe Hpm₀ Hpm_tl'
      · iapply (absProjShrInputs_append (ls_sym.flatMap (InternalLink.mainProjs rs)) _).mpr
        iframe Hps₀ Hps_tl

theorem outlOutTargets_pack_rem {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF}
    {outlLinks : RegionVar × RegionVar → List InternalLink} {r : RegionVar} :
    ∀ (outRegions : List RegionVar) (cvsMut cvsSym : List DataVal),
      InternalLink.mutBeforeSymProjDag (outRegions.flatMap fun rl => outlLinks (r, rl)) = Bool.true →
      (∀ rl ∈ outRegions, InternalLink.mutBeforeSymProjDag (outlLinks (r, rl)) = Bool.true) →
      (∀ rl ∈ outRegions, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true) →
      let allMutSlots := outRegions.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?
      let allProjs := outRegions.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)
      cvsMut.length = allMutSlots.length →
      cvsSym.length = allProjs.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx₁ allMutSlots cvsMut ∗
        absProjMutOutputs γt S_sym allProjs cvsSym ∗
        absProjShrOutputs γt S_sym allProjs ⊢
        concreteChildEdgesOut (fun r rl cvs => remLinksResDag γt L S_sym r (outlLinks (r, rl)) cvs) r
          (outRegions.map fun rl => (rl, (outlLinks (r, rl)).length)) (cvsMut ++ cvsSym) := by
  intro outRegions cvsMut cvsSym hflat_ord hord hvalid allMutSlots allProjs hm_len hs_len
  obtain ⟨ls_mut, ls_sym, heq_all, hmut_all, hsym_all⟩ := mutBeforeSymProjDag_split hflat_ord
  have hvalid_all : ∀ l ∈ outRegions.flatMap (fun rl => outlLinks (r, rl)),
      (l.dataTy r).isSome = Bool.true := fun l hl => by
    obtain ⟨rl, hrl, hl'⟩ := List.mem_flatMap.mp hl
    exact hvalid rl hrl l hl'
  have hm_eq : allMutSlots = ls_mut.filterMap linkMutSlot? := by
    dsimp only [allMutSlots]
    rw [filterMap_flatMap_eq, heq_all, List.filterMap_append]
    have hnil_s : ls_sym.filterMap linkMutSlot? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro l hl; obtain ⟨_, _, rfl, _⟩ := hsym_all l hl; rfl
    rw [hnil_s, List.append_nil]
  have hp_eq : allProjs = ls_sym.flatMap (InternalLink.pipeProjs r) := by
    dsimp only [allProjs]
    rw [flatMap_flatMap_eq, heq_all, List.flatMap_append]
    have hnil_m : ls_mut.flatMap (InternalLink.pipeProjs r) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro l hl; obtain ⟨_, _, rfl, _⟩ := hmut_all l hl; rfl
    rw [hnil_m, List.nil_append]
  have hm_tys_len : (ls_mut.filterMap (InternalLink.dataTy r)).length = ls_mut.length := by
    clear hm_len hs_len hm_eq hp_eq hflat_ord hord hsym_all heq_all hvalid hvalid_all
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_all l (.head _)
      simp [InternalLink.dataTy, ih (fun q hq => hmut_all q (.tail _ hq))]
  have hm_fm_len : (ls_mut.filterMap linkMutSlot?).length = ls_mut.length := by
    clear hm_len hs_len hm_eq hp_eq hflat_ord hord hsym_all heq_all hvalid hvalid_all hm_tys_len
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_all l (.head _)
      simp [linkMutSlot?, ih (fun q hq => hmut_all q (.tail _ hq))]
  have hmut_len : cvsMut.length = (ls_mut.filterMap (InternalLink.dataTy r)).length := by
    rw [hm_len, hm_eq, hm_fm_len, hm_tys_len]
  have hflat_rem :
      absMutBorrowOutputsNested (GF := GF) γt L ctx₁ allMutSlots cvsMut ∗
        absProjMutOutputs γt S_sym allProjs cvsSym ∗
        absProjShrOutputs γt S_sym allProjs ⊢
        remLinksResDag γt L S_sym r (outRegions.flatMap fun rl => outlLinks (r, rl)) (cvsMut ++ cvsSym) := by
    rw [hm_eq, hp_eq, heq_all]
    have hstep2 := (remLinksResDag_append (GF := GF) γt L S_sym r (ls₀ := ls_mut) (ls₁ := ls_sym)
      (hvs := cvsMut ++ cvsSym)
      (fun l hl => hvalid_all l (heq_all ▸ List.mem_append_left _ hl))
      (by rw [List.length_append, ← hmut_len]; exact Nat.le_add_right _ _)).2
    rw [← hmut_len, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _),
      List.drop_append_of_le_length (Nat.le_refl _), List.drop_of_length_le (Nat.le_refl _), List.nil_append] at hstep2
    refine BI.entails_trans ?_ hstep2
    exact BI.sep_mono
      (absMutBorrowOutputsNested_to_remLinksResDag fun l hl => by
        obtain ⟨ℓ, τ, h1, h2⟩ := hmut_all l hl
        exact ⟨ℓ, τ, h1, by rcases h2 with ha | hb; exact .inl ha; exact .inr ⟨hb.1, hb.2.1⟩⟩)
      (absProjOutputs_to_remLinksResDag
        (fun l hl => ⟨_, _, (hsym_all l hl).choose_spec.choose_spec.1⟩)
        (fun l hl => hvalid_all l (heq_all ▸ List.mem_append_right _ hl)))
  have hsplit_rem : ∀ (rs : List RegionVar) (cvs : List DataVal),
      (∀ rl ∈ rs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true) →
      cvs.length = (rs.map fun rl => (outlLinks (r, rl)).length).sum →
      remLinksResDag (GF := GF) γt L S_sym r (rs.flatMap fun rl => outlLinks (r, rl)) cvs ⊢
        concreteChildEdgesOut (fun r rl cvs => remLinksResDag γt L S_sym r (outlLinks (r, rl)) cvs) r
          (rs.map fun rl => (rl, (outlLinks (r, rl)).length)) cvs := by
    intro rs
    induction rs with
    | nil =>
      intro cvs _ hc
      cases cvs with
      | nil => exact .rfl
      | cons _ _ => simp at hc
    | cons rl rest ih =>
      intro cvs hv hc
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons] at hc ⊢
      have hle : (outlLinks (r, rl)).length ≤ cvs.length := by omega
      dsimp only [concreteChildEdgesOut]
      simp only [hle, ↓reduceIte]
      have hv_rl := hv rl (.head _)
      have hm_dty : ((outlLinks (r, rl)).filterMap (InternalLink.dataTy r)).length =
          (outlLinks (r, rl)).length := by
        clear hc hle hv ih
        generalize hls_rl : outlLinks (r, rl) = ls_rl at hv_rl ⊢
        clear hls_rl
        induction ls_rl with
        | nil => rfl
        | cons l ls ih_l =>
          obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hv_rl l (.head _))
          simp [hdty, ih_l (fun q hq => hv_rl q (.tail _ hq))]
      refine (remLinksResDag_append γt L S_sym r hv_rl (by rw [hm_dty]; exact hle)).1.trans ?_
      rw [hm_dty]
      refine BI.sep_mono .rfl (ih (cvs.drop (outlLinks (r, rl)).length) (fun q hq => hv q (.tail _ hq))
        (by rw [List.length_drop]; omega))
  have hs_sym_len : (ls_sym.flatMap (InternalLink.pipeProjs r)).length = ls_sym.length := by
    clear hm_len hs_len hm_eq hp_eq hflat_ord hord heq_all hvalid hvalid_all hm_tys_len hm_fm_len hmut_len
      hflat_rem hsplit_rem
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl, _⟩ := hsym_all l (.head _)
      simp [InternalLink.pipeProjs, ih (fun q hq => hsym_all q (.tail _ hq))]
  have hcvs_all_len : (cvsMut ++ cvsSym).length =
      (outRegions.map fun rl => (outlLinks (r, rl)).length).sum := by
    have hsum_flat : (outRegions.map fun rl => (outlLinks (r, rl)).length).sum =
        (outRegions.flatMap fun rl => outlLinks (r, rl)).length := by
      clear hm_len hs_len hm_eq hp_eq hflat_ord hord heq_all hvalid hvalid_all hm_tys_len hm_fm_len hmut_len
        hflat_rem hsplit_rem hs_sym_len hmut_all hsym_all
      induction outRegions with
      | nil => rfl
      | cons rl rest ih => rw [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_append, ih]
    rw [hsum_flat, heq_all, List.length_append, List.length_append, hm_len, hm_eq, hm_fm_len,
      hs_len, hp_eq, hs_sym_len]
  exact hflat_rem.trans (hsplit_rem outRegions (cvsMut ++ cvsSym) hvalid hcvs_all_len)

private theorem absProjShrInputs_nil_of_projBorrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : RegionVar}
    (ps : List AbsProj) (hps : ∀ p ∈ ps, ∃ σ τ, p = AbsProj.projBorrows σ τ [r]) :
    absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
    exact ih fun q hq => hps q (.tail _ hq)

private theorem absProjMutInputs_nil_of_projBorrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, ∃ σ τ R, p = .projBorrows σ τ R) →
      absProjMutInputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | p :: ps, hp => by
    obtain ⟨σ, τ, R, rfl⟩ := hp p (.head _)
    exact absProjMutInputs_nil_of_projBorrows_dag (ps := ps) fun q hq => hp q (List.mem_cons_of_mem _ hq)

private theorem absChildOutInputs_eq_bigSepL_of_childTys_nil_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId : AbsId} :
    ∀ {cids : List AbsId},
      (∀ cid ∈ cids, ctx.edgeChildTys cid consId = []) →
      ([∗list] cid ∈ cids, ctx.remAbs cid consId []) ⊢ absChildOutInputs ctx consId cids []
  | [], _ => by dsimp only [absChildOutInputs]; iintro _; ipureintro; trivial
  | cid :: cids, hnil => by
    have h0 := hnil cid (.head _)
    dsimp only [absChildOutInputs]
    rw [h0, List.length_nil, List.take_zero, List.drop_zero]
    simp only [Nat.zero_le, ↓reduceIte]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil_dag fun q hq => hnil q (.tail _ hq))
      iexact Htl

private theorem absChildOutShrInputs_iff_bigSepL_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {ctx : NestedResCtx GF} {consId : AbsId} :
    ∀ {cids : List AbsId},
      absChildOutShrInputs ctx consId cids ⊣⊢ [∗list] cid ∈ cids, ctx.remAbsShr cid consId
  | [] => by dsimp only [absChildOutShrInputs]; exact BI.BigSepL.bigSepL_nil.symm
  | cid :: cids => by
    dsimp only [absChildOutShrInputs]
    refine .trans ?_ BI.BigSepL.bigSepL_cons.symm
    exact BI.sep_congr .rfl absChildOutShrInputs_iff_bigSepL_dag

private theorem toDataTupleD_fromDataTupleD_take_of_forall2_dag :
    ∀ {inTys : List DataTy} {inVals : List DataVal},
      List.Forall₂ DataValHasTy (inVals.take inTys.length) inTys →
      toDataTupleD inTys (fromDataTupleD inTys inVals) = inVals.take inTys.length
  | [], _, _ => rfl
  | [_], dv :: _, h => by
    cases h with
    | cons hhd htl =>
      cases htl
      simp [fromDataTupleD, toDataTupleD, toDataValD_fromDataValD_of_hasTy hhd]
  | [_], [], h => by cases h
  | _ :: τ₁ :: τs, dv :: rest, h => by
    simp only [List.length_cons, List.take_succ_cons] at h
    cases h with
    | cons hhd htl =>
      have ih := toDataTupleD_fromDataTupleD_take_of_forall2_dag (inTys := τ₁ :: τs) (inVals := rest) htl
      simp only [fromDataTupleD, toDataTupleD, List.headD_cons, List.tail_cons,
        toDataValD_fromDataValD_of_hasTy hhd, List.length_cons, List.take_succ_cons]
      exact congrArg (dv :: ·) ih
  | _ :: _ :: _, [], h => by cases h

private theorem normalizeBackIn_take_of_forall2_dag {E : LeanDev.ITree.Effect}
    (b : BackClosure E) {inTys : List DataTy} {inVals : List DataVal}
    (h : List.Forall₂ DataValHasTy (inVals.take inTys.length) inTys) :
    normalizeBackIn inTys b inVals = b (inVals.take inTys.length) :=
  congrArg b (toDataTupleD_fromDataTupleD_take_of_forall2_dag h)

/-- General-DAG `pipe_entry_to_ConcreteAbsInterpDagPipeG`: bridges `OwnAbsEntryNested` for `pipe_r`
    (with arbitrary depth `nestedMutShapeOk` links in `pipeLinks r` and multi-outer `outerParents`)
    onto `ConcreteAbsInterpDagPipeG`. -/
theorem pipe_entry_to_ConcreteAbsInterpDagPipeG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {id_p : AbsId}
    {links_r ls_mut ls_sym : List InternalLink}
    {A_ret_pipe_r A_ext_pipe_r : List AbsProj}
    {outerWaits : List AbsId}
    {pipeEdgeOutTys : List (AbsId × List DataTy)}
    {edges : List (HandoffEdge GF)}
    {muts_ret : List RetMutLeaf}
    {muts : List InitMutLeaf}
    {pendingLoansIn pendingBorrowsOut : List (LLBC.Loan × Ty)}
    {outerParents : List (RegionVar × Nat)}
    {pipeInTys : List DataTy}
    {remTysLen nPendIn nRem : Nat}
    (hlinks_eq : links_r = ls_mut ++ ls_sym)
    (hmut_l : ∀ l ∈ ls_mut, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hsym_l : ∀ l ∈ ls_sym, ∃ σ τ, l = .symProj σ τ)
    (hlinksValid : ∀ l ∈ links_r, (l.dataTy r).isSome = Bool.true)
    (hlinkTys : (links_r.filterMap (InternalLink.dataTy r)).length = remTysLen)
    (hpipe_ret : A_ret_pipe_r = (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => .pendingProjBorrows m.ℓ_ret m.τ [r])
    (hpend_out : pendingBorrowsOut = (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => (L m.ℓ_ret, m.τ))
    (hpipe_ext : A_ext_pipe_r = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => .pendingProjLoans m.ℓ_ext m.τ [r])
    (hpending_eq : pendingLoansIn = (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
      fun m => (m.ℓ_pl, m.τ))
    (hpending_tys : (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2) = pipeInTys)
    (hnPendIn : nPendIn = (pendingLoansIn.filterMap fun p => giveBackDataTyDag? [r] p.2).length)
    (hnRem : nRem = remTysLen)
    (hnChild_eq : (outerParents.map Prod.snd).sum =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length)
    (hL_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.ℓ_pl = L m.ℓ_ext)
    (hresBor_eq : ∀ m ∈ muts, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr, resBor m.ℓ_pl v shr ⊢ ctx₁.resBor m.ℓ_ext v shr)
    (hresLoan_in : ∀ m ∈ muts_ret, isNestedMutSlot m.τ = Bool.true → m.τ.containsRegion r = Bool.true →
      ∀ v shr hv₁ hv₂, resLoan (L m.ℓ_ret) v shr hv₁ ⊢ ctx₁.resLoan m.ℓ_ret v shr hv₂)
    (hrem_def : ∀ hvs, remAbs r hvs =
      iprop(remLinksResDag (GF := GF) γt L S_sym r links_r hvs ∗
        absChildOutOutputs ctx₁ id_p (ctx₁.consumers id_p) [] ∗
        extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []))
    (hremShr_def : remAbsShr r =
      iprop(absChildOutShrOutputs ctx₁ id_p (ctx₁.consumers id_p) ∗
        extraShrEval (edgesExtraShrOuts edges id_p)))
    (hchild_nil : ∀ cid ∈ outerWaits, ctx₁.edgeChildTys cid id_p = [])
    (hpipe_child_nil : ctx₁.childTys id_p = [])
    (hchild_extract : ∀ cvs : List DataVal, cvs.length = (outerParents.map Prod.snd).sum →
      concreteChildEdgesIn outerChildEdge r outerParents cvs ⊢
        ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗
        extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [])
    (hchild_shr_extract :
      ([∗list] p ∈ outerParents, outerChildEdgeShr p.1 r) ⊢
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗
        extraShrEval (edgesExtraShrIns edges id_p)) :
    let pipe_r : RegionAbs :=
      { absId := id_p, regions := [r], vals := links_r.flatMap InternalLink.pipeVals,
        projs := A_ret_pipe_r ++ A_ext_pipe_r ++ links_r.flatMap (InternalLink.pipeProjs r),
        waitsOn := outerWaits, edgeOutTys := pipeEdgeOutTys, noPureShr := Bool.false }
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ FracMap.empty FracMap.empty pipe_r
        (edgesExtraOuts edges id_p) (edgesExtraIns edges id_p)
        (edgesExtraShrOuts edges id_p) (edgesExtraShrIns edges id_p) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_p = some v_back⌝ ∗
        ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
          remAbsShr outerChildEdgeShr r
          pendingLoansIn outerParents pendingBorrowsOut remTysLen
          (normalizeBackIn pipeInTys (fun ins =>
            LeanDev.ITree.ITree.bind (v_back (ins.take nPendIn)) fun outs =>
              .ret (outs.drop nRem ++ outs.take nRem)))
          (LeanDev.ITree.Iris.pureShrM GF Eff) := by
  intro pipe_r
  have hmut_valid : ∀ l ∈ ls_mut, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_left _ hl)
  have hsym_valid : ∀ l ∈ ls_sym, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hlinksValid l (hlinks_eq ▸ List.mem_append_right _ hl)
  have hpipe_vals : pipe_r.vals = ls_mut.filterMap (fun l => match l with
      | .mutLoan ℓ τ => some (Val.borrowMut ℓ (.ignored τ))
      | _ => none) := by
    dsimp only [pipe_r]; rw [hlinks_eq, List.flatMap_append]
    have h1 : (ls_sym.flatMap InternalLink.pipeVals) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; rfl
    rw [h1, List.append_nil]
    clear h1 hsym_l hsym_valid hlinksValid hlinks_eq hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.pipeVals, List.filterMap_cons, List.singleton_append,
        ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hbor_tys : regionAbsBorrowMutTys pipe_r = ls_mut.filterMap (fun l => match l with
      | .mutLoan ℓ τ => some (ℓ, τ)
      | _ => none) := by
    rw [regionAbsBorrowMutTys, hpipe_vals]
    clear hpipe_vals hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, activeBorrowMutTys, Val.ty, List.singleton_append,
        ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_projs : links_r.flatMap (InternalLink.pipeProjs r) =
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) := by
    rw [hlinks_eq, List.flatMap_append]
    have h1 : ls_mut.flatMap (InternalLink.pipeProjs r) = [] :=
      List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl, _⟩ := hmut_l l hl; rfl
    rw [h1, List.nil_append]
    clear h1 hmut_l hmut_valid hlinksValid hlinks_eq hlinkTys
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      simp only [List.flatMap_cons, InternalLink.pipeProjs, List.filterMap_cons, List.singleton_append]
      rw [ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hpipe_projs : pipe_r.projs = A_ret_pipe_r ++ A_ext_pipe_r ++
      ls_sym.filterMap (fun l => match l with | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) := by
    dsimp only [pipe_r]; rw [hsym_projs]
  have hno_loan_mut : regionAbsLoanMutTys pipe_r = [] := by
    dsimp only [regionAbsLoanMutTys]; rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [activeLoanMutTys, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hloansMutI_nil : pipe_r.loansMutI = [] := by
    dsimp only [RegionAbs.loansMutI]; rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys hno_loan_mut
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeLoansMutI, List.nil_append]
      exact ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))
  have hloansMutData_nil : pipe_r.vals.flatMap Val.activeLoansMutData = [] := by
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hlinks_eq hsym_l hsym_valid hlinksValid hlinkTys hno_loan_mut hloansMutI_nil
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeLoansMutData, List.nil_append]
      exact ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))
  have hnumLoans : pipe_r.numLoansMut = 0 := by
    dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI]; rw [hloansMutI_nil]; rfl
  have hprojLoans_nil : pipe_r.projLoansData = [] := by
    rw [RegionAbs.projLoansData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h0 : A_ret_pipe_r.filterMap AbsProj.projLoansSlotData? = [] := by
      rw [hpipe_ret]; induction muts_ret <;> simp_all [AbsProj.projLoansSlotData?]
    have h1 : A_ext_pipe_r.filterMap AbsProj.projLoansSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.projLoansSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap AbsProj.projLoansSlotData? = [] := by
      clear h0 h1 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h0, h1, h2]; rfl
  have hchildOut_nil : pipe_r.childOutSlotData ctx₁.edgeChildTys = [] := by
    dsimp only [RegionAbs.childOutSlotData, pipe_r]
    rw [List.flatMap_eq_nil_iff]
    intro cid hcid
    simp [hchild_nil cid hcid]
  have hpendIn_len : pipe_r.pendingProjLoansData.length = nPendIn := by
    rw [RegionAbs.pendingProjLoansData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h0 : A_ret_pipe_r.filterMap AbsProj.pendingProjLoansSlotData? = [] := by
      rw [hpipe_ret]; induction muts_ret <;> simp_all [AbsProj.pendingProjLoansSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap
        AbsProj.pendingProjLoansSlotData? = [] := by
      clear h0 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hlinks_eq
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h0, h2, List.nil_append, List.append_nil, hnPendIn, hpipe_ext, hpending_eq]
    clear h0 h2 hpipe_projs hsym_projs hpipe_vals hbor_tys hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hlinks_eq
    induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
      have hgb_eq : giveBackDataTy? [r] m.τ = giveBackDataTyDag? [r] m.τ := rfl
      rw [hgb_eq]
      cases giveBackDataTyDag? [r] m.τ
      · exact ih
      · dsimp only [List.length_cons]; exact congrArg Nat.succ ih
  have hallIn_len : (pipe_r.allInSlotData ctx₁.edgeChildTys).length = nPendIn := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData]
    rw [List.length_append, List.length_append, List.length_append, List.length_map,
      hloansMutData_nil, hprojLoans_nil, hchildOut_nil, hpendIn_len]
    simp
  have hmut_tys_len : (ls_mut.filterMap (InternalLink.dataTy r)).length = ls_mut.length := by
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp [InternalLink.dataTy, ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq))]
  have hsym_tys_len : (ls_sym.filterMap (InternalLink.dataTy r)).length = ls_sym.length := by
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp [InternalLink.dataTy, hdty, ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))]
  have hnumBor_eq : pipe_r.numBorrowsMut = ls_mut.length := by
    dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hmut_tys_len hsym_tys_len
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeBorrowsMutI, List.singleton_append, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq)))
  have hborrowsMutData_len : (pipe_r.vals.flatMap Val.activeBorrowsMutData).length = ls_mut.length := by
    rw [hpipe_vals]
    clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hmut_tys_len hsym_tys_len
    induction ls_mut with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hmut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, Val.activeBorrowsMutData, List.singleton_append, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hmut_l q (.tail _ hq)) (fun q hq => hmut_valid q (.tail _ hq)))
  have hprojBor_len : pipe_r.projBorrowsData.length = ls_sym.length := by
    rw [RegionAbs.projBorrowsData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h0 : A_ret_pipe_r.filterMap AbsProj.projBorrowsSlotData? = [] := by
      rw [hpipe_ret]; induction muts_ret <;> simp_all [AbsProj.projBorrowsSlotData?]
    have h1 : A_ext_pipe_r.filterMap AbsProj.projBorrowsSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.projBorrowsSlotData?]
    rw [h0, h1, List.nil_append, List.nil_append]
    clear h0 h1 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hmut_tys_len hsym_tys_len
    induction ls_sym with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
      obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hsym_valid (.symProj σ τ) (.head _))
      dsimp only [InternalLink.dataTy] at hdty
      simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?, hdty, List.length_cons]
      exact congrArg Nat.succ (ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq)))
  have hpendOut_len : pipe_r.pendingProjBorrowsData.length =
      (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
    rw [RegionAbs.pendingProjBorrowsData, hpipe_projs, List.filterMap_append, List.filterMap_append]
    have h1 : A_ext_pipe_r.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
      rw [hpipe_ext]; induction muts <;> simp_all [AbsProj.pendingProjBorrowsSlotData?]
    have h2 : (ls_sym.filterMap fun l => match l with
        | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none).filterMap
        AbsProj.pendingProjBorrowsSlotData? = [] := by
      clear h1 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hprojBor_len hmut_tys_len hsym_tys_len
      induction ls_sym with
      | nil => rfl
      | cons l ls ih =>
        obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
        simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
        exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
    rw [h1, h2, List.append_nil, List.append_nil, hpipe_ret, hpend_out]
    clear h1 h2 hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil hnumLoans hlinks_eq hnumBor_eq hborrowsMutData_len hprojBor_len hmut_tys_len hsym_tys_len
    induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
      have hgb_eq : giveBackDataTy? [r] m.τ = giveBackDataTyDag? [r] m.τ := rfl
      rw [hgb_eq]
      cases giveBackDataTyDag? [r] m.τ
      · exact ih
      · dsimp only [List.length_cons]; exact congrArg Nat.succ ih
  have hnumOut : pipe_r.numOutSlots = nRem := by
    rw [RegionAbs.numOutSlots_eq, hnumBor_eq, hnRem]
    change ls_mut.length + pipe_r.projBorrowsData.length = _
    rw [hprojBor_len, ← hmut_tys_len, ← hsym_tys_len, ← List.length_append,
      ← List.filterMap_append, ← hlinks_eq, hlinkTys]
  have hallOut_len : pipe_r.allOutSlotData.length =
      nRem + (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
    dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData]
    rw [List.length_append, List.length_append, List.length_map,
      hpendOut_len, hborrowsMutData_len, hprojBor_len, hnRem,
      ← hmut_tys_len, ← hsym_tys_len, ← List.length_append, ← List.filterMap_append, ← hlinks_eq, hlinkTys]
  dsimp only [OwnAbsEntryNested]
  iintro ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hback, _, _, hex_in⟩, Hraw, Hpsh, Hpm, Hres, Hinterp⟩
  dsimp only [InterpAbsNested]
  icases Hinterp with ⟨_, Hfull⟩
  iexists v_back
  isplitl []
  · ipureintro; exact hback
  dsimp only [ConcreteAbsInterpDagPipeG]
  isplit
  · icases BI.and_elim_l $$ Hfull with Hshr_pure
    iintro %hpure Hpend_shr_in Hchild_shr
    have hpshr_abs_nil : absProjShrInputs (GF := GF) γt S_sym pipe_r.projs = iprop(emp) := by
      rw [hpipe_projs]
      have hskip : ∀ ps, absProjShrInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ A_ext_pipe_r ++ ps) =
          absProjShrInputs γt S_sym ps := fun ps => by
        rw [List.append_assoc]
        have h1 : ∀ qs, absProjShrInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) =
            absProjShrInputs γt S_sym qs := fun qs => by
          rw [hpipe_ret]
          induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
          | nil => rfl
          | cons m ms ih => simp [absProjShrInputs, ih]
        rw [h1, hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrInputs, ih]
      rw [hskip]
      exact absProjShrInputs_nil_of_projBorrows_dag _ fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl
        cases hlm; exact ⟨σ, τ, rfl⟩
    have hpend_shr_in_ent : concreteDagPendingProjShrInputs γt resBor r pendingLoansIn ⊢
        absPendingProjShrInputs γt ctx₁ pipe_r.projs := by
      rw [hpipe_projs, List.append_assoc]
      have hskip1 : ∀ qs, absPendingProjShrInputs (GF := GF) γt ctx₁ (A_ret_pipe_r ++ qs) =
          absPendingProjShrInputs γt ctx₁ qs := fun qs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absPendingProjShrInputs, ih]
      have hskip2 : ∀ qs, (∀ p ∈ qs, ∃ σ τ, p = .projBorrows σ τ [r]) →
          absPendingProjShrInputs (GF := GF) γt ctx₁ (A_ext_pipe_r ++ qs) =
            absPendingProjShrInputs γt ctx₁ A_ext_pipe_r := fun qs hqs => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil =>
          induction qs with
          | nil => rfl
          | cons q qs' ihq =>
            obtain ⟨σ, τ, rfl⟩ := hqs q (.head _)
            exact ihq fun x hx => hqs x (.tail _ hx)
        | cons m ms ihm =>
          simp only [List.map_cons, List.cons_append, absPendingProjShrInputs, ihm]
      rw [hskip1, hskip2 _ (fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, rfl⟩)]
      rw [hpending_eq, hpipe_ext]
      exact concreteDagPendingProjShrInputs_to_abs (L := L)
        (fun m hm =>
          have hm' := List.mem_filter.mp hm
          have hba := (Bool.and_eq_true _ _).mp hm'.2
          hL_eq m hm'.1 hba.1)
        (fun m hm v shr =>
          have hm' := List.mem_filter.mp hm
          have hba := (Bool.and_eq_true _ _).mp hm'.2
          hresBor_eq m hm'.1 hba.1 hba.2 v shr)
    ihave Hpend_shr_abs : absPendingProjShrInputs γt ctx₁ pipe_r.projs $$ [Hpend_shr_in]
    · iapply hpend_shr_in_ent; iexact Hpend_shr_in
    have hshr_emp : (emp : IProp GF) ⊢ shrTokBag γt L S FracMap.empty [] := by
      iintro _; dsimp only [shrTokBag]; ipureintro; trivial
    ihave ⟨Hrem_waits_shr, Hex_shr_in⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗ extraShrEval (edgesExtraShrIns edges id_p) $$ [Hchild_shr]
    · iapply hchild_shr_extract; iexact Hchild_shr
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ pipe_r.absId pipe_r.waitsOn $$ [Hrem_waits_shr]
    · iapply absChildOutShrInputs_iff_bigSepL_dag.mpr; iexact Hrem_waits_shr
    let emp_ls : List Loan := []
    imod Hshr_pure $$ %⟨hpure, rfl⟩ %emp_ls %⟨.nil, fun ℓ hq => by simp [FracMap.empty] at hq⟩
      [] Hraw Hpsh [] Hpend_shr_abs Hch_shr_abs Hex_shr_in with
        ⟨%ls_out, _, _Hshr_out, _Hpso, Hpend_shr_out, Hrem_shr_out, Hextra_shr_out⟩
    · iapply hshr_emp; ipureintro; trivial
    · rw [hpshr_abs_nil]; ipureintro; trivial
    · have hpend_shr_out_eq : absPendingProjShrOutputs (GF := GF) γt E ctx₁ pipe_r.projs =
          absPendingProjShrOutputs γt E ctx₁ A_ret_pipe_r := by
        rw [hpipe_projs, List.append_assoc]
        have htail_emp : absPendingProjShrOutputs (GF := GF) γt E ctx₁
            (A_ext_pipe_r ++ ls_sym.filterMap fun l => match l with
              | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) = iprop(emp) := by
          have h1 : ∀ qs, absPendingProjShrOutputs (GF := GF) γt E ctx₁ (A_ext_pipe_r ++ qs) =
              absPendingProjShrOutputs γt E ctx₁ qs := fun qs => by
            rw [hpipe_ext]
            induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
            | nil => rfl
            | cons m ms ih => simp [absPendingProjShrOutputs, ih]
          rw [h1]
          clear h1 hlinks_eq hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut
            hloansMutI_nil hloansMutData_nil hnumLoans hprojLoans_nil hchildOut_nil hpendIn_len
            hallIn_len hmut_tys_len hsym_tys_len hnumBor_eq hborrowsMutData_len hprojBor_len
            hpendOut_len hnumOut hallOut_len
          induction ls_sym with
          | nil => rfl
          | cons l ls ih =>
            obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
            simp only [List.filterMap_cons, absPendingProjShrOutputs]
            exact ih (fun q hq => hsym_l q (.tail _ hq)) (fun q hq => hsym_valid q (.tail _ hq))
        have happ : ∀ ps₁ ps₂, absPendingProjShrOutputs (GF := GF) γt E ctx₁ ps₂ = iprop(emp) →
            absPendingProjShrOutputs γt E ctx₁ (ps₁ ++ ps₂) = absPendingProjShrOutputs γt E ctx₁ ps₁ := by
          intro ps₁ ps₂ h₂
          induction ps₁ with
          | nil => simp [h₂]; rfl
          | cons p ps ih =>
            cases p <;> simp [absPendingProjShrOutputs, ih]
        exact happ _ _ htail_emp
      irevert Hpend_shr_out
      rw [hpend_shr_out_eq, hpipe_ret, hpend_out]
      iintro Hpend_shr_out
      imodintro
      isplitl [Hpend_shr_out]
      · iapply (absPendingProjShrOutputs_to_concreteDag (L := L) fun m hm v shr hv =>
          have hm' := List.mem_filter.mp hm
          have hba := (Bool.and_eq_true _ _).mp hm'.2
          hresLoan_in m hm'.1 hba.1 hba.2 v shr hv hv)
        iexact Hpend_shr_out
      · rw [hremShr_def]
        isplitl [Hrem_shr_out]
        · iexact Hrem_shr_out
        · iexact Hextra_shr_out
  · icases BI.and_elim_r $$ Hfull with Hrun
    iintro %pipeIns %Φ_panic %Ψ %hlen_p Hwp_norm Hpend Hchild Hchild_shr
    irevert Hpend Hchild
    rw [← hnPendIn]
    iintro Hpend Hchild
    have hpipeInTys_len : pipeInTys.length = nPendIn := by
      rw [← hpending_tys, ← hnPendIn]
    have hlen_take : (pipeIns.take nPendIn).length = nPendIn := by
      rw [List.length_take]; omega
    have hlen_drop : (pipeIns.drop nPendIn).length = (outerParents.map Prod.snd).sum := by
      rw [List.length_drop]; omega
    icases concreteDagPendingProjInputs_dataValHasTy (γt := γt) (resBor := resBor) (r := r) $$ Hpend
      with ⟨Hpend', %hfa_in⟩
    rw [hpending_tys] at hfa_in
    have hfa_in' : List.Forall₂ DataValHasTy (pipeIns.take pipeInTys.length) pipeInTys := by
      rw [hpipeInTys_len]; exact hfa_in
    irevert Hwp_norm
    rw [normalizeBackIn_take_of_forall2_dag _ hfa_in', hpipeInTys_len, List.take_take, Nat.min_self]
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_bind_eq]
    iintro Hwp
    ihave ⟨Hrem_waits, Hex_in_out⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbs cid id_p []) ∗ extraOutsEval ctx₁ id_p (edgesExtraIns edges id_p) [] $$ [Hchild]
    · iapply (hchild_extract (pipeIns.drop nPendIn) hlen_drop)
      iexact Hchild
    ihave Hch_abs : absChildOutInputs ctx₁ pipe_r.absId pipe_r.waitsOn
        ((pipeIns.take nPendIn).drop (pipe_r.numInSlots + pipe_r.pendingProjLoansData.length)) $$ [Hrem_waits]
    · have hnumIn : pipe_r.numInSlots = 0 := by
        rw [RegionAbs.numInSlots_eq, hnumLoans]
        change 0 + pipe_r.projLoansData.length = 0
        rw [hprojLoans_nil]; rfl
      rw [hnumIn, Nat.zero_add, hpendIn_len, List.drop_of_length_le (Nat.le_of_eq hlen_take)]
      iapply (absChildOutInputs_eq_bigSepL_of_childTys_nil_dag hchild_nil)
      iexact Hrem_waits
    ihave ⟨Hrem_waits_shr, Hex_shr_in⟩ :
        ([∗list] cid ∈ outerWaits, ctx₁.remAbsShr cid id_p) ∗ extraShrEval (edgesExtraShrIns edges id_p) $$ [Hchild_shr]
    · iapply hchild_shr_extract; iexact Hchild_shr
    ihave Hch_shr_abs : absChildOutShrInputs ctx₁ pipe_r.absId pipe_r.waitsOn $$ [Hrem_waits_shr]
    · iapply absChildOutShrInputs_iff_bigSepL_dag.mpr; iexact Hrem_waits_shr
    ihave Hex_in : extraInsEval ctx₁ id_p (edgesExtraIns edges id_p)
        (appliedTable ++ (pipe_r.allInSlotData ctx₁.edgeChildTys).zip (pipeIns.take nPendIn)) $$ [Hex_in_out]
    · iapply (extraInsEval_eq_extraOutsEval_of_childTys_nil _ fun p hp =>
        hchild_nil p.1 (hex_in p hp)).mpr
      iexact Hex_in_out
    have hno_pend_shr : absProjShrInputs (GF := GF) γt S_sym pipe_r.projs = iprop(emp) := by
      rw [hpipe_projs, List.append_assoc]
      have h1 : ∀ qs, absProjShrInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) =
          absProjShrInputs γt S_sym qs := fun qs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrInputs, ih]
      have h2 : ∀ qs, absProjShrInputs (GF := GF) γt S_sym (A_ext_pipe_r ++ qs) =
          absProjShrInputs γt S_sym qs := fun qs => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrInputs, ih]
      rw [h1, h2]
      exact absProjShrInputs_nil_of_projBorrows_dag _ fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl
        cases hlm; exact ⟨σ, τ, rfl⟩
    have hpend_in' : concreteDagPendingProjInputs γt resBor r pendingLoansIn (pipeIns.take nPendIn) ⊢
        absPendingProjInputs γt ctx₁ pipe_r.projs
          (((pipeIns.take nPendIn).drop pipe_r.numInSlots).take pipe_r.pendingProjLoansData.length) := by
      have hnumIn : pipe_r.numInSlots = 0 := by
        rw [RegionAbs.numInSlots_eq, hnumLoans]
        change 0 + pipe_r.projLoansData.length = 0
        rw [hprojLoans_nil]; rfl
      rw [hnumIn, List.drop_zero, hpendIn_len, List.take_of_length_le (Nat.le_of_eq hlen_take)]
      rw [hpipe_projs, List.append_assoc]
      have hskip_ret : ∀ ps vs, absPendingProjInputs (GF := GF) γt ctx₁ (A_ret_pipe_r ++ ps) vs =
          absPendingProjInputs γt ctx₁ ps vs := fun ps vs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absPendingProjInputs, ih]
      have hskip_b : ∀ ps, (∀ p ∈ ps, ∃ σ τ, p = .projBorrows σ τ [r]) →
          ∀ vs, absPendingProjInputs (GF := GF) γt ctx₁ (A_ext_pipe_r ++ ps) vs =
            absPendingProjInputs γt ctx₁ A_ext_pipe_r vs := fun ps hps vs => by
        rw [hpipe_ext]
        clear hnumIn hskip_ret
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) generalizing vs with
        | nil =>
          induction ps generalizing vs with
          | nil => rfl
          | cons p ps ihp =>
            obtain ⟨σ, τ, rfl⟩ := hps p (.head _)
            exact ihp (fun q hq => hps q (.tail _ hq)) vs
        | cons m ms ihm =>
          simp only [List.map_cons, List.cons_append, absPendingProjInputs]
          cases giveBackDataTy? [r] m.τ <;> dsimp only
          · rw [ihm]
          · cases vs with
            | nil => rfl
            | cons v vs' => dsimp only; rw [ihm vs']
      rw [hskip_ret, hskip_b _ (fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, rfl⟩)]
      rw [hpending_eq, hpipe_ext]
      exact concreteDagPendingProjInputs_to_abs (L := L)
        (fun m hm =>
          have hm' := List.mem_filter.mp hm
          have hba := (Bool.and_eq_true _ _).mp hm'.2
          hL_eq m hm'.1 hba.1)
        (fun m hm v shr =>
          have hm' := List.mem_filter.mp hm
          have hba := (Bool.and_eq_true _ _).mp hm'.2
          hresBor_eq m hm'.1 hba.1 hba.2 v shr)
    ihave Hpend_abs : absPendingProjInputs γt ctx₁ pipe_r.projs
        (((pipeIns.take nPendIn).drop pipe_r.numInSlots).take pipe_r.pendingProjLoansData.length) $$ [Hpend']
    · iapply hpend_in'; iexact Hpend'
    have hmut_nil : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys pipe_r)
        ((pipeIns.take nPendIn).take pipe_r.numLoansMut) [] = iprop(emp) := by
      rw [hno_loan_mut, hnumLoans, List.take_zero]; rfl
    have hpmut_nil : absProjMutInputs (GF := GF) γt S_sym pipe_r.projs
        (((pipeIns.take nPendIn).drop pipe_r.numLoansMut).take pipe_r.projLoansData.length) = iprop(emp) := by
      rw [hprojLoans_nil, List.length_nil, List.take_zero]
      rw [hpipe_projs, List.append_assoc]
      have h0 : ∀ qs, absProjMutInputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) [] =
          absProjMutInputs γt S_sym qs [] := fun qs => by
        rw [hpipe_ret]
        induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutInputs, ih]
      have h1 : ∀ qs, absProjMutInputs (GF := GF) γt S_sym (A_ext_pipe_r ++ qs) [] =
          absProjMutInputs γt S_sym qs [] := fun qs => by
        rw [hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutInputs, ih]
      rw [h0, h1]
      exact absProjMutInputs_nil_of_projBorrows_dag fun p hp => by
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp
        obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; exact ⟨σ, τ, [r], rfl⟩
    have hshr_emp : (emp : IProp GF) ⊢ shrTokBag γt L S FracMap.empty [] := by
      iintro _; dsimp only [shrTokBag]; ipureintro; trivial
    let emp_nis : List (LLBC.Val × ShrList) := []
    let emp_ls : List Loan := []
    imod Hrun $$ %(pipeIns.take nPendIn) %emp_nis %Φ_panic
      %(fun outs => LeanDev.ITree.Iris.wpMWith E Φ_panic (.ret (outs.drop nRem ++ outs.take nRem)) Ψ)
      %emp_ls %⟨hlen_take.trans hallIn_len.symm, .nil, fun ℓ hq => by simp [FracMap.empty] at hq⟩
      Hwp [] [] Hpend_abs Hch_abs Hch_shr_abs Hpm Hres Hex_in Hex_shr_in [] Hraw Hpsh [] with
      ⟨%outs, %ls_out, %⟨hallOut_eq, _, _⟩, Hwp_ret, Hbm, Hpout, Hpend_out, _Hres_out,
        Hrem_out, Hrem_shr_out, _Hshr_out, Hpso, Hextra_out, Hextra_shr_out⟩
    · rw [hmut_nil]; ipureintro; trivial
    · rw [hpmut_nil]; ipureintro; trivial
    · iapply hshr_emp; ipureintro; trivial
    · rw [hno_pend_shr]; ipureintro; trivial
    · let nPendOut := (pendingBorrowsOut.filterMap fun p => giveBackDataTyDag? [r] p.2).length
      have hlen_outs : outs.length = nRem + nPendOut := by
        rw [hallOut_eq, hpipe_child_nil, List.length_nil, Nat.add_zero, hallOut_len]
      have htake_all : outs.take pipe_r.allOutSlotData.length = outs :=
        List.take_of_length_le (by rw [hallOut_eq, hpipe_child_nil]; simp)
      have hdrop_all : outs.drop pipe_r.allOutSlotData.length = [] :=
        List.drop_of_length_le (by rw [hallOut_eq, hpipe_child_nil]; simp)
      have htake_rem : (outs.drop nRem ++ outs.take nRem).take nPendOut = outs.drop nRem := by
        have hdn : (outs.drop nRem).length = nPendOut := by rw [List.length_drop, hlen_outs]; omega
        rw [List.take_append_of_le_length (Nat.le_of_eq hdn.symm),
          List.take_of_length_le (Nat.le_of_eq hdn)]
      have hdrop_rem : (outs.drop nRem ++ outs.take nRem).drop nPendOut = outs.take nRem := by
        have hdn : (outs.drop nRem).length = nPendOut := by rw [List.length_drop, hlen_outs]; omega
        rw [List.drop_append_of_le_length (Nat.le_of_eq hdn.symm),
          List.drop_of_length_le (Nat.le_of_eq hdn), List.nil_append]
      irevert Hwp_ret
      dsimp only [LeanDev.ITree.Iris.wpMWith]
      rw [LeanDev.ITree.Iris.wpWith_ret]
      iintro HΨ_fupd
      imod HΨ_fupd with HΨ
      irevert Hbm Hpout Hpend_out Hrem_out Hextra_out
      rw [htake_all, hdrop_all, hnumOut]
      iintro Hbm Hpout Hpend_out Hrem_out Hextra_out
      have hp_take1 : outs.take pipe_r.numBorrowsMut =
          (outs.take nRem).take (ls_mut.filterMap (InternalLink.dataTy r)).length := by
        rw [List.take_take, hnumBor_eq, ← hmut_tys_len, Nat.min_eq_left (by
          rw [hnRem, ← hlinkTys, hlinks_eq, List.filterMap_append, List.length_append]
          exact Nat.le_add_right _ _)]
      have hp_drop1 : (outs.take nRem).drop pipe_r.numBorrowsMut =
          (outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length := by
        rw [hnumBor_eq, hmut_tys_len]
      irevert Hbm Hpout
      rw [hp_take1, hp_drop1]
      iintro Hbm Hpout
      ihave Hrem_mut : remLinksResDag (GF := GF) γt L S_sym r ls_mut
          ((outs.take nRem).take (ls_mut.filterMap (InternalLink.dataTy r)).length) $$ [Hbm]
      · irevert Hbm; rw [hbor_tys]; iintro Hbm
        iapply (absMutBorrowOutputsNested_to_remLinksResDag hmut_l)
        iexact Hbm
      have hskip_pout : ∀ ps, absProjMutOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ A_ext_pipe_r ++ ps)
            ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) =
          absProjMutOutputs γt S_sym ps
            ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) := fun ps => by
        rw [List.append_assoc]
        have h0 : ∀ qs, absProjMutOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs)
              ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) =
            absProjMutOutputs γt S_sym qs
              ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) := fun qs => by
          rw [hpipe_ret]
          induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
          | nil => rfl
          | cons m ms ih => simp [absProjMutOutputs, ih]
        rw [h0, hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjMutOutputs, ih]
      have hskip_pshr : ∀ ps, absProjShrOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ A_ext_pipe_r ++ ps) =
          absProjShrOutputs γt S_sym ps := fun ps => by
        rw [List.append_assoc]
        have h0 : ∀ qs, absProjShrOutputs (GF := GF) γt S_sym (A_ret_pipe_r ++ qs) =
            absProjShrOutputs γt S_sym qs := fun qs => by
          rw [hpipe_ret]
          induction (muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
          | nil => rfl
          | cons m ms ih => simp [absProjShrOutputs, ih]
        rw [h0, hpipe_ext]
        induction (muts.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r) with
        | nil => rfl
        | cons m ms ih => simp [absProjShrOutputs, ih]
      irevert Hpout Hpso
      rw [hpipe_projs, hskip_pout, hskip_pshr]
      iintro Hpout Hpso
      ihave Hrem_sym : remLinksResDag (GF := GF) γt L S_sym r ls_sym
          ((outs.take nRem).drop (ls_mut.filterMap (InternalLink.dataTy r)).length) $$ [Hpout Hpso]
      · have hsym_pipe : (ls_sym.filterMap fun l => match l with
            | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none) =
            ls_sym.flatMap (InternalLink.pipeProjs r) := by
          clear hpipe_vals hbor_tys hsym_projs hpipe_projs hno_loan_mut hloansMutI_nil hloansMutData_nil
            hnumLoans hprojLoans_nil hchildOut_nil hpendIn_len hallIn_len hmut_tys_len hsym_tys_len
            hnumBor_eq hborrowsMutData_len hprojBor_len hpendOut_len hnumOut hallOut_len
            hlinks_eq hlinkTys hmut_l hsym_valid hmut_valid
          induction ls_sym with
          | nil => rfl
          | cons l ls ih =>
            obtain ⟨σ, τ, rfl⟩ := hsym_l l (.head _)
            simp only [List.filterMap_cons, List.flatMap_cons, InternalLink.pipeProjs, List.singleton_append]
            exact congrArg (_ :: ·) (ih fun q hq => hsym_l q (.tail _ hq))
        iapply (absProjOutputs_to_remLinksResDag hsym_l hsym_valid)
        rw [hsym_pipe]
        isplitl [Hpout]; · iexact Hpout
        · iexact Hpso
      have hle_mut : (ls_mut.filterMap (InternalLink.dataTy r)).length ≤ (outs.take nRem).length := by
        rw [List.length_take, Nat.min_eq_left (by rw [hlen_outs]; exact Nat.le_add_right _ _),
          hnRem, ← hlinkTys, hlinks_eq, List.filterMap_append, List.length_append]
        exact Nat.le_add_right _ _
      ihave Hrem_all : remLinksResDag (GF := GF) γt L S_sym r links_r (outs.take nRem) $$ [Hrem_mut Hrem_sym]
      · rw [hlinks_eq]
        iapply (remLinksResDag_append γt L S_sym r hmut_valid hle_mut).mpr
        isplitl [Hrem_mut]; · iexact Hrem_mut
        · iexact Hrem_sym
      have hpend_out_eq : absPendingProjOutputs (GF := GF) γt E ctx₁
            (appliedTable ++ (pipe_r.allInSlotData ctx₁.edgeChildTys).zip (pipeIns.take nPendIn))
            (A_ret_pipe_r ++ A_ext_pipe_r ++ ls_sym.filterMap fun l => match l with
              | .symProj σ τ => some (.projBorrows σ τ [r]) | _ => none)
            (outs.drop nRem) =
          absPendingProjOutputs γt E ctx₁
            (appliedTable ++ (pipe_r.allInSlotData ctx₁.edgeChildTys).zip (pipeIns.take nPendIn))
            A_ret_pipe_r (outs.drop nRem) := by
        rw [List.append_assoc]
        refine absPendingProjOutputs_append_emp_tail_dag ?_
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rw [hpipe_ext] at h1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
        · obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp h2
          obtain ⟨σ, τ, rfl⟩ := hsym_l l hl; cases hlm; rfl
      irevert Hpend_out
      rw [hpend_out_eq, hpipe_ret]
      iintro Hpend_out
      ihave Hpend_conc : concreteDagPendingProjOutputs γt E resLoan r (pipeIns.drop nPendIn)
          pendingBorrowsOut ((outs.drop nRem ++ outs.take nRem).take nPendOut) $$ [Hpend_out]
      · rw [htake_rem, hpend_out]
        have hcl_drop : (pipeIns.drop nPendIn).length =
            (((muts_ret.filter fun m => isNestedMutSlot m.τ && m.τ.containsRegion r).map
              fun m => (L m.ℓ_ret, m.τ)).filterMap fun p => giveBackDataTyDag? [r] p.2).length := by
          rw [hlen_drop, hnChild_eq, hpend_out]
        iapply (absPendingProjOutputs_to_concreteDag (L := L)
          (fun m hm v shr hv₁ hv₂ =>
            have hm' := List.mem_filter.mp hm
            have hba := (Bool.and_eq_true _ _).mp hm'.2
            hresLoan_in m hm'.1 hba.1 hba.2 v shr hv₁ hv₂)
          hcl_drop)
        iexact Hpend_out
      imodintro
      iexists (outs.drop nRem ++ outs.take nRem)
      isplitl []
      · ipureintro
        rw [List.length_append, List.length_drop, List.length_take, hlen_outs]
        change (nRem + nPendOut - nRem) + min nRem (nRem + nPendOut) = nPendOut + remTysLen
        rw [hnRem]; omega
      isplitl [HΨ]; · iexact HΨ
      isplitl [Hpend_conc]; · iexact Hpend_conc
      isplitl [Hrem_all Hrem_out Hextra_out]
      · rw [hdrop_rem, hrem_def (outs.take nRem)]
        isplitl [Hrem_all]; · iexact Hrem_all
        isplitl [Hrem_out]; · iexact Hrem_out
        · iexact Hextra_out
      · rw [hremShr_def]
        isplitl [Hrem_shr_out]; · iexact Hrem_shr_out
        · iexact Hextra_shr_out

end DagRegionExtract

/-! ## Section 4b: Unified General-DAG `main_r` Adapter (`main_entry_to_ConcreteAbsInterpDagMainG`) -/

section DagMainExtract

private theorem absMutLoanInputsNested_id_map_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (L : Loan → LLBC.Loan) :
    ∀ {ms : List RetMutLeaf} {hvs : List DataVal} {nis : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt id (ms.map fun m => (L m.ℓ_ret, m.τ)) hvs nis ⊢
        absMutLoanInputsNested γt L (ms.map fun m => (m.ℓ_ret, m.τ)) hvs nis
  | [], [], [] => .rfl
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ => BI.false_elim
  | m :: ms, hv :: hvs, nis => by
    dsimp only [List.map, absMutLoanInputsNested]
    by_cases hn : isNestedMutSlot m.τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nis with
      | nil => exact BI.false_elim
      | cons ni nis' =>
        exact BI.sep_mono .rfl (absMutLoanInputsNested_id_map_dag γt L)
    · have hnf : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact BI.sep_mono .rfl (absMutLoanInputsNested_id_map_dag γt L)

private theorem absMutLoanInputsNested_lengths_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {nis : List (LLBC.Val × ShrList)},
      absMutLoanInputsNested (GF := GF) γt L slots hvs nis ⊢
        absMutLoanInputsNested γt L slots hvs nis ∗
          ⌜slots.length = hvs.length ∧ (slots.filter fun p => isNestedMutSlot p.2).length = nis.length⌝
  | [], [], [] => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; exact ⟨rfl, rfl⟩
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ => BI.false_elim
  | (ℓ, τ) :: rest, hv :: hvs, nis => by
    dsimp only [absMutLoanInputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nis with
      | nil => exact BI.false_elim
      | cons ni nis' =>
        iintro ⟨Hhd, Htl⟩
        icases absMutLoanInputsNested_lengths_dag $$ Htl with ⟨Htl', %⟨hl1, hl2⟩⟩
        isplitl [Hhd Htl']
        · isplitl [Hhd]; · iexact Hhd
          · iexact Htl'
        · ipureintro
          simp only [List.length_cons, List.filter_cons, hn, ↓reduceIte]
          exact ⟨congrArg Nat.succ hl1, congrArg Nat.succ hl2⟩
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhd, Htl⟩
      icases absMutLoanInputsNested_lengths_dag $$ Htl with ⟨Htl', %⟨hl1, hl2⟩⟩
      isplitl [Hhd Htl']
      · isplitl [Hhd]; · iexact Hhd
        · iexact Htl'
      · ipureintro
        simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨congrArg Nat.succ hl1, hl2⟩

private theorem absNestedLoanResiduals_pullback_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {muts_ret : List RetMutLeaf} :
    ∀ {ms : List RetMutLeaf} {hvs : List DataVal} {nis : List (LLBC.Val × ShrList)},
      (∀ m ∈ ms, m ∈ muts_ret) →
      (∀ m ∈ muts_ret, ∀ v shr hv, ctx₁.resLoan m.ℓ_ret v shr hv ⊢ resLoan (L m.ℓ_ret) v shr hv) →
      absNestedLoanResiduals (GF := GF) ctx₁ (ms.map fun m => (m.ℓ_ret, m.τ)) hvs nis ⊢
        absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
          (ms.map fun m => (L m.ℓ_ret, m.τ)) hvs nis
  | [], [], [], _, _ => .rfl
  | [], [], _ :: _, _, _ | [], _ :: _, _, _, _ | _ :: _, [], _, _, _ => BI.false_elim
  | m :: ms, hv :: hvs, nis, hmem, hrl => by
    dsimp only [List.map, absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot m.τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases nis with
      | nil => exact BI.false_elim
      | cons ni nis' =>
        dsimp only [mkConcreteDagResCtx]
        exact BI.sep_mono (hrl m (hmem m (.head _)) ni.1 ni.2 hv)
          (absNestedLoanResiduals_pullback_dag (fun q hq => hmem q (.tail _ hq)) hrl)
    · have hnf : isNestedMutSlot m.τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_pullback_dag (fun q hq => hmem q (.tail _ hq)) hrl

private theorem concreteChildEdgesOut_of_ignore_cvs_dag {GF : BundledGFunctors}
    {edge : RegionVar → RegionVar → List DataVal → IProp GF}
    {base : RegionVar → IProp GF}
    {r : RegionVar} :
    ∀ (targets : List (RegionVar × Nat)) (cvs : List DataVal),
      (∀ p ∈ targets, ∀ xs, edge r p.1 xs = base p.1) →
      cvs.length = (targets.map Prod.snd).sum →
      ([∗list] p ∈ targets, base p.1) ⊢ concreteChildEdgesOut edge r targets cvs
  | [], cvs, _, hc => by
    cases cvs with
    | nil => exact .rfl
    | cons _ _ => simp at hc
  | (ρ', n) :: rest, cvs, heq, hc => by
    simp only [List.map_cons, List.sum_cons] at hc
    have hle : n ≤ cvs.length := by omega
    dsimp only [concreteChildEdgesOut]
    simp only [hle, ↓reduceIte, heq (ρ', n) (.head _)]
    exact (BI.BigSepL.bigSepL_cons (Φ := fun _ (p : RegionVar × Nat) => base p.1)).mp |>.trans
      (BI.sep_mono .rfl (concreteChildEdgesOut_of_ignore_cvs_dag rest (cvs.drop n)
        (fun q hq => heq q (.tail _ hq)) (by rw [List.length_drop, hc]; omega)))

private theorem dagOutlEdge_pack {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions : List RegionVar} {absIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink} {r : RegionVar} :
    ∀ (outRegions : List RegionVar) (cvs : List DataVal),
      cvs.length = (outRegions.map fun rl => (outlLinks (r, rl)).length).sum →
      ([∗list] rl ∈ outRegions, dagOutlEdgeBase ctx₁ edges regions absIds r rl) ∗
        concreteChildEdgesOut (fun r rl cvs => remLinksResDag γt L S_sym r (outlLinks (r, rl)) cvs) r
          (outRegions.map fun rl => (rl, (outlLinks (r, rl)).length)) cvs ⊢
        concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks) r
          (outRegions.map fun rl => (rl, (outlLinks (r, rl)).length)) cvs
  | [], cvs, hc => by
    cases cvs with
    | nil => simp only [List.map_nil, concreteChildEdgesOut]; iintro ⟨_, _⟩; ipureintro; trivial
    | cons _ _ => simp at hc
  | rl :: rest, cvs, hc => by
    simp only [List.map_cons, List.sum_cons] at hc
    have hle : (outlLinks (r, rl)).length ≤ cvs.length := by omega
    simp only [List.map_cons, concreteChildEdgesOut, hle, ↓reduceIte]
    iintro ⟨Hbase, Hrem, Htl⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hbase with ⟨Hb_hd, Hb_tl⟩
    isplitl [Hb_hd Hrem]
    · dsimp only [dagOutlEdge]; iframe Hb_hd Hrem
    · iapply (dagOutlEdge_pack rest (cvs.drop (outlLinks (r, rl)).length) (by rw [List.length_drop, hc]; omega))
      iframe Hb_tl Htl

private theorem dagOutlEdge_extract {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions : List RegionVar} {absIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink} {r : RegionVar} :
    ∀ (inRegions : List RegionVar) (cvs : List DataVal),
      cvs.length = (inRegions.map fun rs => (outlLinks (rs, r)).length).sum →
      concreteChildEdgesIn (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks) r
          (inRegions.map fun rs => (rs, (outlLinks (rs, r)).length)) cvs ⊢
        ([∗list] rs ∈ inRegions, dagOutlEdgeBase ctx₁ edges regions absIds rs r) ∗
        concreteChildEdgesIn (fun rs _ cvs => remLinksResDag γt L S_sym rs (outlLinks (rs, r)) cvs) r
          (inRegions.map fun rs => (rs, (outlLinks (rs, r)).length)) cvs
  | [], cvs, hc => by
    cases cvs with
    | nil =>
      simp only [List.map_nil, concreteChildEdgesIn]; iintro _
      isplitl []
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      · ipureintro; trivial
    | cons _ _ => simp at hc
  | rs :: rest, cvs, hc => by
    simp only [List.map_cons, List.sum_cons] at hc
    have hle : (outlLinks (rs, r)).length ≤ cvs.length := by omega
    simp only [List.map_cons, concreteChildEdgesIn, hle, ↓reduceIte, dagOutlEdge]
    iintro ⟨⟨Hb_hd, Hrem_hd⟩, Htl⟩
    icases (dagOutlEdge_extract rest (cvs.drop (outlLinks (rs, r)).length)
      (by rw [List.length_drop, hc]; omega)) $$ Htl with ⟨Hb_tl, Hrem_tl⟩
    isplitl [Hb_hd Hb_tl]
    · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hb_hd Hb_tl
    · iframe Hrem_hd Hrem_tl

private theorem outlInEdges_extract_dataValHasTy {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {outlLinks : RegionVar × RegionVar → List InternalLink} {r : RegionVar} :
    ∀ (inRegions : List RegionVar) (cvs : List DataVal),
      (∀ rs ∈ inRegions, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true) →
      cvs.length = (inRegions.map fun rs => (outlLinks (rs, r)).length).sum →
      concreteChildEdgesIn (fun rs _ cvs => remLinksResDag (GF := GF) γt L S_sym rs (outlLinks (rs, r)) cvs) r
          (inRegions.map fun rs => (rs, (outlLinks (rs, r)).length)) cvs ⊢
        concreteChildEdgesIn (fun rs _ cvs => remLinksResDag (GF := GF) γt L S_sym rs (outlLinks (rs, r)) cvs) r
          (inRegions.map fun rs => (rs, (outlLinks (rs, r)).length)) cvs ∗
        ⌜List.Forall₂ DataValHasTy cvs (inRegions.flatMap fun rs => (outlLinks (rs, r)).filterMap (InternalLink.dataTy rs))⌝
  | [], cvs, _, hc => by
    cases cvs with
    | nil =>
      simp only [List.map_nil, concreteChildEdgesIn, List.flatMap_nil]
      iintro _; isplitl []
      · ipureintro; trivial
      · ipureintro; exact .nil
    | cons _ _ => simp at hc
  | rs :: rest, cvs, hv, hc => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons] at hc ⊢
    have hle : (outlLinks (rs, r)).length ≤ cvs.length := by omega
    dsimp only [concreteChildEdgesIn]
    simp only [hle, ↓reduceIte]
    iintro ⟨Hhd, Htl⟩
    icases remLinksResDag_extract_dataValHasTy γt L S_sym rs (hv rs (.head _)) $$ Hhd with ⟨Hhd', %hfa_hd⟩
    icases outlInEdges_extract_dataValHasTy rest (cvs.drop (outlLinks (rs, r)).length)
      (fun q hq => hv q (.tail _ hq)) (by rw [List.length_drop, hc]; omega) $$ Htl with ⟨Htl', %hfa_tl⟩
    isplitl [Hhd' Htl']; · iframe Hhd' Htl'
    · ipureintro
      rw [← List.take_append_drop (outlLinks (rs, r)).length cvs]
      exact .append hfa_hd hfa_tl

private theorem dagMainWaitsBase_extract {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions : List RegionVar} {absIds : List AbsId}
    {r : RegionVar} {id_m id_p : AbsId} (isInner : Bool)
    {inRegions : List RegionVar} {waits : List AbsId}
    (hid_m : (lookupRegionAbsId? (absIds.zip regions) r).getD 0 = id_m)
    (hwaits_eq : waits = (if isInner then [id_p] else []) ++
      inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
    (hnd_waits : waits.Nodup)
    (hwait_nil : ∀ w ∈ waits, ctx₁.edgeChildTys w id_m = [])
    (hcov_in : ∀ e ∈ edges, e.consId = id_m → e.prodId ∈ waits)
    (hpipe_cons : isInner = Bool.true → ∀ e ∈ edges, e.prodId = id_p → e.consId = id_m) :
    (if isInner then ctx₁.remAbs id_p id_m [] ∗ extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) ∗
      ([∗list] rs ∈ inRegions, dagOutlEdgeBase ctx₁ edges regions absIds rs r) ⊢
      absChildOutInputs ctx₁ id_m waits [] ∗
      extraOutsEval ctx₁ id_m (edgesExtraIns edges id_m) [] := by
  have hnd_outl : (inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0).Nodup := by
    rw [hwaits_eq] at hnd_waits
    cases isInner <;> simp at hnd_waits
    · exact hnd_waits
    · exact hnd_waits.2
  have hrem_split :
      (if isInner then ctx₁.remAbs id_p id_m [] else iprop(emp)) ∗
        ([∗list] rs ∈ inRegions, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m []) ⊢
        absChildOutInputs ctx₁ id_m waits [] := by
    have hbig : (if isInner then ctx₁.remAbs id_p id_m [] else iprop(emp)) ∗
          ([∗list] rs ∈ inRegions, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m []) ⊢
          [∗list] cid ∈ waits, ctx₁.remAbs cid id_m [] := by
      rw [hwaits_eq]
      cases isInner
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        iintro ⟨_, H⟩; rw [BI.BigSepL.bigSepL_map]; iexact H
      · simp only [↓reduceIte, List.cons_append, List.nil_append]
        iintro ⟨Hhd, Htl⟩; iapply BI.BigSepL.bigSepL_cons.mpr
        rw [BI.BigSepL.bigSepL_map]; iframe Hhd Htl
    refine hbig.trans ?_
    have aux : ∀ ws, (∀ w ∈ ws, ctx₁.edgeChildTys w id_m = []) →
        ([∗list] cid ∈ ws, ctx₁.remAbs cid id_m []) ⊢ absChildOutInputs ctx₁ id_m ws [] := by
      intro ws
      induction ws with
      | nil => intro _; exact BI.BigSepL.bigSepL_nil.mp
      | cons w ws ih =>
        intro hwn
        dsimp only [absChildOutInputs]
        rw [hwn w (.head _), List.length_nil]
        simp only [List.take_nil, List.drop_nil]
        exact (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => ctx₁.remAbs cid id_m [])).mp |>.trans
          (BI.sep_mono .rfl (ih fun q hq => hwn q (.tail _ hq)))
    exact aux waits hwait_nil
  have hex_split :
      (if isInner then extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) ∗
        ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
          ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_m) []) ⊢
        extraOutsEval ctx₁ id_m (edgesExtraIns edges id_m) [] := by
    have houtl_flat : ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
          ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_m) []) ⊢
        [∗list] cid ∈ inRegions.map (fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0),
          [∗list] e ∈ edges.filter (fun e => (e.prodId == cid) && (e.consId == id_m)), e.pred [] := by
      rw [BI.BigSepL.bigSepL_map]
      refine BI.BigSepL.bigSepL_mono fun {_ rs} _ => ?_
      refine (extraOutsEval_nil_eq_bigSepL_dm _ _ _).1.trans ?_
      dsimp only [edgesExtraOuts]; rw [List.filter_map, BI.BigSepL.bigSepL_map, List.filter_filter]
      simp only [Function.comp_def]
      have hfeq : (edges.filter fun e => (e.consId == id_m) &&
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)) =
          edges.filter fun e =>
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_m) := by
        apply List.filter_congr; intro e _; simp [Bool.and_comm]
      rw [hfeq]
    have hwait_flat : (if isInner then extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) ∗
          ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
            ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_m) []) ⊢
        [∗list] cid ∈ waits, [∗list] e ∈ edges.filter (fun e => (e.prodId == cid) && (e.consId == id_m)), e.pred [] := by
      rw [hwaits_eq]
      cases hi : isInner
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        iintro ⟨_, H⟩; iapply houtl_flat; iexact H
      · simp only [↓reduceIte, List.cons_append, List.nil_append]
        have hpipe_eq : extraOutsEval (GF := GF) ctx₁ id_p (edgesExtraOuts edges id_p) [] ⊢
            [∗list] e ∈ edges.filter (fun e => (e.prodId == id_p) && (e.consId == id_m)), e.pred [] := by
          refine (extraOutsEval_nil_eq_bigSepL_dm _ _ _).1.trans ?_
          dsimp only [edgesExtraOuts]; rw [BI.BigSepL.bigSepL_map]
          have hfeq : edges.filter (fun e => e.prodId == id_p) =
              edges.filter (fun e => (e.prodId == id_p) && (e.consId == id_m)) := by
            apply List.filter_congr; intro e he
            by_cases hp : e.prodId = id_p
            · have hc := hpipe_cons hi e he hp; simp [hp, hc]
            · simp [hp]
          rw [hfeq]
        iintro ⟨Hp, Ho⟩
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hp]; · iapply hpipe_eq; iexact Hp
        · iapply houtl_flat; iexact Ho
    refine hwait_flat.trans ?_
    have hflat_join : ∀ ws : List AbsId,
        ([∗list] cid ∈ ws, [∗list] e ∈ edges.filter (fun e => (e.prodId == cid) && (e.consId == id_m)), e.pred []) ⊢
        [∗list] e ∈ ws.flatMap (fun cid => edges.filter fun e => (e.prodId == cid) && (e.consId == id_m)), e.pred [] := by
      intro ws
      induction ws with
      | nil => exact .rfl
      | cons c cs ih =>
        rw [List.flatMap_cons]
        exact (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => [∗list] e ∈ _, _)).mp |>.trans
          ((BI.sep_mono .rfl ih).trans BI.BigSepL.bigSepL_append.mpr)
    refine (hflat_join waits).trans ?_
    have hperm_e := dagOutlEdgeBase_extract.edges_flatMap_filter_perm_dm id_m edges waits hnd_waits hcov_in
    refine (BI.BigSepL.bigSepL_perm hperm_e).1.trans ?_
    have hmap : ([∗list] p ∈ (edges.filter fun e => e.consId == id_m).map
          (fun (e : HandoffEdge GF) => (e.prodId, e.pred)), p.2 []) =
        [∗list] e ∈ edges.filter (fun e => e.consId == id_m), e.pred [] := by
      rw [BI.BigSepL.bigSepL_map]
    dsimp only [edgesExtraIns]; rw [← hmap]
    exact (extraOutsEval_nil_eq_bigSepL_dm _ _ _).2
  have hreorg :
      (if isInner then ctx₁.remAbs id_p id_m [] ∗ extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) ∗
        ([∗list] rs ∈ inRegions, dagOutlEdgeBase ctx₁ edges regions absIds rs r) ⊢
        ((if isInner then ctx₁.remAbs id_p id_m [] else iprop(emp)) ∗
          [∗list] rs ∈ inRegions, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m []) ∗
        ((if isInner then extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) ∗
          [∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
            ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_m) []) := by
    iintro ⟨Hpipe, Houtl⟩
    ihave ⟨Ho_rem, Ho_ex⟩ :
        ([∗list] rs ∈ inRegions, ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m []) ∗
        ([∗list] rs ∈ inRegions, extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
          ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_m) []) $$ [Houtl]
    · iapply (BI.BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1
      iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ rs => dagOutlEdgeBase ctx₁ edges regions absIds rs r)
        (Ψ := fun _ rs => BI.sep
          (ctx₁.remAbs ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m [])
          (extraOutsEval ctx₁ ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
            ((edgesExtraOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_m) []))
        fun {_ rs} _ => by dsimp only [dagOutlEdgeBase]; rw [hid_m])
      iexact Houtl
    cases isInner
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl [Ho_rem]
      · isplitl []; · ipureintro; trivial
        · iexact Ho_rem
      · isplitl []; · ipureintro; trivial
        · iexact Ho_ex
    · simp only [↓reduceIte]
      icases Hpipe with ⟨Hp_rem, Hp_ex⟩
      isplitl [Hp_rem Ho_rem]; · iframe Hp_rem Ho_rem
      · iframe Hp_ex Ho_ex
  exact hreorg.trans (BI.sep_mono hrem_split hex_split)

private theorem dagMainWaitsShr_extract {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {ctx₁ : NestedResCtx GF} {edges : List (HandoffEdge GF)}
    {regions : List RegionVar} {absIds : List AbsId}
    {r : RegionVar} {id_m id_p : AbsId} (isInner : Bool)
    {inRegions : List RegionVar} {waits : List AbsId}
    (hid_m : (lookupRegionAbsId? (absIds.zip regions) r).getD 0 = id_m)
    (hwaits_eq : waits = (if isInner then [id_p] else []) ++
      inRegions.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)
    (hnd_waits : waits.Nodup)
    (hcov_in : ∀ e ∈ edges, e.consId = id_m → e.prodId ∈ waits)
    (hpipe_cons : isInner = Bool.true → ∀ e ∈ edges, e.prodId = id_p → e.consId = id_m) :
    (if isInner then ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) ∗
      ([∗list] rs ∈ inRegions, dagOutlEdgeShr ctx₁ edges regions absIds rs r) ⊢
      ([∗list] cid ∈ waits, ctx₁.remAbsShr cid id_m) ∗
      extraShrEval (edgesExtraShrIns edges id_m) := by
  have hrem_split :
      (if isInner then ctx₁.remAbsShr id_p id_m else iprop(emp)) ∗
        ([∗list] rs ∈ inRegions, ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m) ⊢
        [∗list] cid ∈ waits, ctx₁.remAbsShr cid id_m := by
    rw [hwaits_eq]
    cases isInner
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      iintro ⟨_, H⟩; rw [BI.BigSepL.bigSepL_map]; iexact H
    · simp only [↓reduceIte, List.cons_append, List.nil_append]
      iintro ⟨Hhd, Htl⟩; iapply BI.BigSepL.bigSepL_cons.mpr
      rw [BI.BigSepL.bigSepL_map]; iframe Hhd Htl
  have hex_split :
      (if isInner then extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) ∗
        ([∗list] rs ∈ inRegions, extraShrEval
          ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_m)) ⊢
        extraShrEval (edgesExtraShrIns edges id_m) := by
    have houtl_flat : ([∗list] rs ∈ inRegions, extraShrEval
          ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_m)) ⊢
        [∗list] cid ∈ inRegions.map (fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0),
          [∗list] e ∈ edges.filter (fun e => (e.prodId == cid) && (e.consId == id_m)), e.shrPred := by
      rw [BI.BigSepL.bigSepL_map]
      refine BI.BigSepL.bigSepL_mono fun {_ rs} _ => ?_
      refine (extraShrEval_eq_bigSepL_dm _).1.trans ?_
      dsimp only [edgesExtraShrOuts]; rw [List.filter_map, BI.BigSepL.bigSepL_map, List.filter_filter]
      simp only [Function.comp_def]
      have hfeq : (edges.filter fun e => (e.consId == id_m) &&
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)) =
          edges.filter fun e =>
            (e.prodId == (lookupRegionAbsId? (absIds.zip regions) rs).getD 0) && (e.consId == id_m) := by
        apply List.filter_congr; intro e _; simp [Bool.and_comm]
      rw [hfeq]
    have hwait_flat : (if isInner then extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) ∗
          ([∗list] rs ∈ inRegions, extraShrEval
            ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_m)) ⊢
        [∗list] cid ∈ waits, [∗list] e ∈ edges.filter (fun e => (e.prodId == cid) && (e.consId == id_m)), e.shrPred := by
      rw [hwaits_eq]
      cases hi : isInner
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        iintro ⟨_, H⟩; iapply houtl_flat; iexact H
      · simp only [↓reduceIte, List.cons_append, List.nil_append]
        have hpipe_eq : extraShrEval (GF := GF) (edgesExtraShrOuts edges id_p) ⊢
            [∗list] e ∈ edges.filter (fun e => (e.prodId == id_p) && (e.consId == id_m)), e.shrPred := by
          refine (extraShrEval_eq_bigSepL_dm _).1.trans ?_
          dsimp only [edgesExtraShrOuts]; rw [BI.BigSepL.bigSepL_map]
          have hfeq : edges.filter (fun e => e.prodId == id_p) =
              edges.filter (fun e => (e.prodId == id_p) && (e.consId == id_m)) := by
            apply List.filter_congr; intro e he
            by_cases hp : e.prodId = id_p
            · have hc := hpipe_cons hi e he hp; simp [hp, hc]
            · simp [hp]
          rw [hfeq]
        iintro ⟨Hp, Ho⟩
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hp]; · iapply hpipe_eq; iexact Hp
        · iapply houtl_flat; iexact Ho
    refine hwait_flat.trans ?_
    have hflat_join : ∀ ws : List AbsId,
        ([∗list] cid ∈ ws, [∗list] e ∈ edges.filter (fun e => (e.prodId == cid) && (e.consId == id_m)), e.shrPred) ⊢
        [∗list] e ∈ ws.flatMap (fun cid => edges.filter fun e => (e.prodId == cid) && (e.consId == id_m)), e.shrPred := by
      intro ws
      induction ws with
      | nil => exact .rfl
      | cons c cs ih =>
        rw [List.flatMap_cons]
        exact (BI.BigSepL.bigSepL_cons (Φ := fun _ cid => [∗list] e ∈ _, _)).mp |>.trans
          ((BI.sep_mono .rfl ih).trans BI.BigSepL.bigSepL_append.mpr)
    refine (hflat_join waits).trans ?_
    have hperm_e := dagOutlEdgeBase_extract.edges_flatMap_filter_perm_dm id_m edges waits hnd_waits hcov_in
    refine (BI.BigSepL.bigSepL_perm hperm_e).1.trans ?_
    have hmap : ([∗list] p ∈ (edges.filter fun e => e.consId == id_m).map
          (fun (e : HandoffEdge GF) => (e.prodId, e.shrPred)), p.2) =
        [∗list] e ∈ edges.filter (fun e => e.consId == id_m), e.shrPred := by
      rw [BI.BigSepL.bigSepL_map]
    dsimp only [edgesExtraShrIns]; rw [← hmap]
    exact (extraShrEval_eq_bigSepL_dm _).2
  have hreorg :
      (if isInner then ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) ∗
        ([∗list] rs ∈ inRegions, dagOutlEdgeShr ctx₁ edges regions absIds rs r) ⊢
        ((if isInner then ctx₁.remAbsShr id_p id_m else iprop(emp)) ∗
          [∗list] rs ∈ inRegions, ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m) ∗
        ((if isInner then extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) ∗
          [∗list] rs ∈ inRegions, extraShrEval
            ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_m)) := by
    iintro ⟨Hpipe, Houtl⟩
    ihave ⟨Ho_rem, Ho_ex⟩ :
        ([∗list] rs ∈ inRegions, ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m) ∗
        ([∗list] rs ∈ inRegions, extraShrEval
          ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
            fun q => q.1 == id_m)) $$ [Houtl]
    · iapply (BI.BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).1
      iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ rs => dagOutlEdgeShr ctx₁ edges regions absIds rs r)
        (Ψ := fun _ rs => BI.sep
          (ctx₁.remAbsShr ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0) id_m)
          (extraShrEval
            ((edgesExtraShrOuts edges ((lookupRegionAbsId? (absIds.zip regions) rs).getD 0)).filter
              fun q => q.1 == id_m)))
        fun {_ rs} _ => by dsimp only [dagOutlEdgeShr]; rw [hid_m])
      iexact Houtl
    cases isInner
    · simp only [Bool.false_eq_true, ↓reduceIte]
      isplitl [Ho_rem]
      · isplitl []; · ipureintro; trivial
        · iexact Ho_rem
      · isplitl []; · ipureintro; trivial
        · iexact Ho_ex
    · simp only [↓reduceIte]
      icases Hpipe with ⟨Hp_rem, Hp_ex⟩
      isplitl [Hp_rem Ho_rem]; · iframe Hp_rem Ho_rem
      · iframe Hp_ex Ho_ex
  exact hreorg.trans (BI.sep_mono hrem_split hex_split)

private theorem activeLoanMutTys_length_dag : ∀ (w : Val),
    (activeLoanMutTys w).length = (Val.activeLoansMutI w).length
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ | .loanMut _ _ => rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => activeLoanMutTys_length_dag v
  | .pair v₀ v₁ => by simp [activeLoanMutTys, Val.activeLoansMutI, activeLoanMutTys_length_dag v₀, activeLoanMutTys_length_dag v₁]

private theorem activeBorrowMutTys_length_dag : ∀ (w : Val),
    (activeBorrowMutTys w).length = (Val.activeBorrowsMutI w).length
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _
  | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ | .borrowMut _ _ => rfl
  | .left v _ | .right v _ | .loanShr _ v => activeBorrowMutTys_length_dag v
  | .pair v₀ v₁ => by simp [activeBorrowMutTys, Val.activeBorrowsMutI, activeBorrowMutTys_length_dag v₀, activeBorrowMutTys_length_dag v₁]

private theorem flatMap_activeLoanMutTys_length_dag (vs : List Val) :
    (vs.flatMap activeLoanMutTys).length = (vs.flatMap Val.activeLoansMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, activeLoanMutTys_length_dag, ih]

private theorem flatMap_activeBorrowMutTys_length_dag (vs : List Val) :
    (vs.flatMap activeBorrowMutTys).length = (vs.flatMap Val.activeBorrowsMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, activeBorrowMutTys_length_dag, ih]

private theorem flatMap_activeLoansMutData_length_dag (vs : List Val) :
    (vs.flatMap Val.activeLoansMutData).length = (vs.flatMap Val.activeLoansMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, Val.activeLoansMutData_length, ih]

private theorem flatMap_activeBorrowsMutData_length_dag (vs : List Val) :
    (vs.flatMap Val.activeBorrowsMutData).length = (vs.flatMap Val.activeBorrowsMutI).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [List.flatMap_cons, Val.activeBorrowsMutData_length, ih]

private theorem rawShrTokBag_to_shrTokBag_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {shrs : List RetShrLeaf},
      (∀ e ∈ shrs, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)) →
      (shrs.map RetShrLeaf.ℓ_ret).Nodup →
      rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
        shrTokBag γt L S (retShrFold shrs) (shrs.map RetShrLeaf.ℓ_ret)
  | [], _, _ => .rfl
  | e :: es, hLS, hnd => by
    obtain ⟨hne, hnd_tl⟩ := List.nodup_cons.mp hnd
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    dsimp only [List.map, rawShrTokBag, rawShrTok, shrTokBag]
    iintro ⟨⟨%a_pl, Htok, Haddr⟩, Htl⟩
    have hnone_tl : retShrFold es e.ℓ_ret = none := by
      rw [retShrFold_apply hnd_tl]
      have hf : es.find? (fun x => x.ℓ_ret == e.ℓ_ret) = none := by
        rw [List.find?_eq_none]
        intro x hx; simp only [beq_iff_eq]; intro heq
        exact hne (heq ▸ List.mem_map_of_mem hx)
      simp [hf]
    have hhd : retShrFold (e :: es) e.ℓ_ret = some e.q.toShrFrac := by
      change FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) e.ℓ_ret = some e.q.toShrFrac
      simp [FracMap.add_apply, FracMap.single, hnone_tl, optQpAdd]
    ihave Htail := rawShrTokBag_to_shrTokBag_dag (fun x hx => hLS x (.tail _ hx)) hnd_tl $$ Htl
    isplitl [Htok Haddr]
    · rw [hhd]; dsimp only [optShrTok]; iexists a_pl, e.u_pl, e.hv
      rw [← hLe]; isplitl []; · ipureintro; exact hSe
      · iframe Htok Haddr
    · have hcongr : shrTokBag (GF := GF) γt L S (retShrFold (e :: es)) (es.map RetShrLeaf.ℓ_ret) =
          shrTokBag γt L S (retShrFold es) (es.map RetShrLeaf.ℓ_ret) := by
        apply shrTokBag_congr_ns; intro ℓ hmem
        have hne_e : ℓ ≠ e.ℓ_ret := fun heq => hne (heq ▸ hmem)
        change FracMap.add (FracMap.single e.ℓ_ret e.q.toShrFrac) (retShrFold es) ℓ = retShrFold es ℓ
        simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hne_e, optQpAdd]
      rw [hcongr]; iexact Htail

private theorem shrTokBag_to_rawShrTokBag_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {es : List InitShrLeaf},
      (∀ e ∈ es, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv)) →
      (es.map InitShrLeaf.ℓ_ext).Nodup →
      shrTokBag (GF := GF) γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) ⊢
        rawShrTokBag γt (es.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl))
  | [], _, _ => .rfl
  | e :: es, hLS, hnd => by
    obtain ⟨hne, hnd_tl⟩ := List.nodup_cons.mp hnd
    obtain ⟨hLe, hSe⟩ := hLS e (.head _)
    dsimp only [List.map, rawShrTokBag, rawShrTok, shrTokBag]
    iintro ⟨Hhd, Htl⟩
    have hnone_tl : shrExtFullFold es e.ℓ_ext = none := by
      clear hnd_tl hLS hnd
      induction es with
      | nil => rfl
      | cons x xs ih =>
        have hmem : x.ℓ_ext ≠ e.ℓ_ext := fun heq => hne (by simp [heq])
        have hne' : e.ℓ_ext ∉ xs.map InitShrLeaf.ℓ_ext := fun hm => hne (by simp [hm])
        simp [shrExtFullFold, FracMap.add_apply, FracMap.single, beq_false_of_ne hmem.symm, optQpAdd, ih hne']
    have hhd : shrExtFullFold (e :: es) e.ℓ_ext = some e.q.toShrFrac := by
      change FracMap.add (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es) e.ℓ_ext = some e.q.toShrFrac
      simp [FracMap.add_apply, FracMap.single, hnone_tl, optQpAdd]
    irevert Hhd; rw [hhd]; dsimp only [optShrTok]; iintro Hhd
    icases Hhd with ⟨%a_pl, %u_s, %hv_s, %hS_eq, Htok, Haddr⟩
    rw [hSe] at hS_eq; cases hS_eq
    have hcongr : shrTokBag (GF := GF) γt L S (shrExtFullFold (e :: es)) (es.map InitShrLeaf.ℓ_ext) =
        shrTokBag γt L S (shrExtFullFold es) (es.map InitShrLeaf.ℓ_ext) := by
      apply shrTokBag_congr_ns; intro ℓ hmem
      have hne_e : ℓ ≠ e.ℓ_ext := fun heq => hne (heq ▸ hmem)
      change FracMap.add (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es) ℓ = shrExtFullFold es ℓ
      simp [FracMap.add_apply, FracMap.single, beq_false_of_ne hne_e, optQpAdd]
    irevert Htl; rw [hcongr]; iintro Htl
    isplitl [Htok Haddr]
    · rw [← hLe]; iexists a_pl; iframe Htok Haddr
    · iapply (shrTokBag_to_rawShrTokBag_dag (fun x hx => hLS x (.tail _ hx)) hnd_tl); iexact Htl

private def mergeNodupLs_dag (xs ys : List Loan) : List Loan :=
  xs.foldr (fun x acc => if x ∈ acc then acc else x :: acc) ys

private theorem mem_mergeNodupLs_dag {x : Loan} {xs ys : List Loan} :
    x ∈ mergeNodupLs_dag xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [mergeNodupLs_dag]
  | cons a xs ih =>
    dsimp only [mergeNodupLs_dag, List.foldr_cons]
    change (x ∈ if a ∈ mergeNodupLs_dag xs ys then mergeNodupLs_dag xs ys else a :: mergeNodupLs_dag xs ys) ↔ _
    by_cases ha : a ∈ mergeNodupLs_dag xs ys
    · simp only [ha, ↓reduceIte, List.mem_cons]; rw [ih]
      constructor
      · intro h; rcases h with h1 | h2; exact .inl (.inr h1); exact .inr h2
      · intro h; rcases h with (rfl | h1) | h2
        · exact ih.mp ha
        · exact .inl h1
        · exact .inr h2
    · simp only [ha, ↓reduceIte, List.mem_cons]; rw [ih, or_assoc]

private theorem mergeNodupLs_nodup_dag {xs ys : List Loan} (hy : ys.Nodup) :
    (mergeNodupLs_dag xs ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    dsimp only [mergeNodupLs_dag, List.foldr_cons]
    change (if a ∈ mergeNodupLs_dag xs ys then mergeNodupLs_dag xs ys else a :: mergeNodupLs_dag xs ys).Nodup
    by_cases ha : a ∈ mergeNodupLs_dag xs ys
    · simp only [ha, ↓reduceIte]; exact ih
    · simp only [ha, ↓reduceIte]; exact List.nodup_cons.mpr ⟨ha, ih⟩

private theorem shr_pool_in_split_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {f_pool_r q_req : FracMap} {r : RegionVar}
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      ((f_pool_r.add (retShrFold (shrs_ret.filter (·.ρ == r)))) ℓ)) :
    let shrs_ret_r := shrs_ret.filter (·.ρ == r)
    let ls_all := regionPoolInLs shrs_ret paramShrs_flat r
    shrTokBag (GF := GF) γt L S f_pool_r ls_all ∗
        rawShrTokBag γt (shrs_ret_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      shrTokBag γt L S q_req ls_all ∗
        shrTokBag γt L S ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ls_all := by
  intro shrs_ret_r ls_all
  have hnd_all : ls_all.Nodup := regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r
  have hnd_ret_r : (shrs_ret_r.map RetShrLeaf.ℓ_ret).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd_ret
  iintro ⟨Hpool, Hraw⟩
  ihave Hret_bag : shrTokBag γt L S (retShrFold shrs_ret_r) (shrs_ret_r.map RetShrLeaf.ℓ_ret) $$ [Hraw]
  · iapply (rawShrTokBag_to_shrTokBag_dag (fun e he => hLS_ret e (List.mem_filter.mp he).1) hnd_ret_r)
    iexact Hraw
  ihave Hret_all : shrTokBag γt L S (retShrFold shrs_ret_r) ls_all $$ [Hret_bag]
  · dsimp only [ls_all, regionPoolInLs]
    iapply (shrTokBag_subset (γt := γt) (L := L) (S := S) (f := retShrFold shrs_ret_r)
        (fun ℓ hℓ => List.mem_append_left _ hℓ) hnd_ret_r hnd_all
        (fun ℓ _ hnin => by
          cases h : retShrFold shrs_ret_r ℓ with
          | none => rfl
          | some q => exfalso; exact hnin (retShrFold_mem_ns (by rw [h]; rfl)))).mp
    iexact Hret_bag
  ihave Hcomb : shrTokBag γt L S (f_pool_r.add (retShrFold shrs_ret_r)) ls_all $$ [Hpool Hret_all]
  · iapply (shrTokBag_add γt L S f_pool_r (retShrFold shrs_ret_r) ls_all).mpr
    iframe Hpool Hret_all
  iapply (shrTokBag_split_le γt L S hreq_le ls_all).mp
  iexact Hcomb

private theorem shr_pool_out_collect_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {f_pool_r q_req f_out : FracMap} {r : RegionVar} {ls_out : List Loan}
    (hLS_ext : ∀ e ∈ paramShrs_flat, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hls_out : ls_out.Nodup)
    (hcov_out : ∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)
    (hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none)
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd (f_pool_r e.ℓ_ext) (f_out e.ℓ_ext) = some e.q.toShrFrac) :
    let shrs_ret_r := shrs_ret.filter (·.ρ == r)
    let paramShrs_r := paramShrs_flat.filter (·.ρ == r)
    let ls_all := regionPoolInLs shrs_ret paramShrs_flat r
    shrTokBag (GF := GF) γt L S ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ls_all ∗
        shrTokBag γt L S f_out ls_out ⊢
      rawShrTokBag γt (paramShrs_r.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) := by
  intro shrs_ret_r paramShrs_r ls_all
  have hnd_all : ls_all.Nodup := regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r
  have hnd_ext_r : (paramShrs_r.map InitShrLeaf.ℓ_ext).Nodup :=
    List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) hnd_ext
  let ls_comb := mergeNodupLs_dag ls_all ls_out
  have hnd_comb : ls_comb.Nodup := mergeNodupLs_nodup_dag hls_out
  let f_rem : FracMap := fun ℓ => if ℓ ∈ ls_all then ((f_pool_r.add (retShrFold shrs_ret_r)).sub q_req) ℓ else none
  iintro ⟨Hrem, Hout⟩
  ihave Hrem_f : shrTokBag γt L S f_rem ls_all $$ [Hrem]
  · rw [shrTokBag_congr_ns (L := L) (S := S) (g := f_rem) (fun ℓ hℓ => by simp [f_rem, hℓ])]
    iexact Hrem
  ihave Hrem_c : shrTokBag γt L S f_rem ls_comb $$ [Hrem_f]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S)
        (fun ℓ hℓ => (mem_mergeNodupLs_dag (xs := ls_all) (ys := ls_out)).mpr (.inl hℓ))
        hnd_all hnd_comb (fun ℓ _ hnin => by simp [f_rem, hnin])).mp
    iexact Hrem_f
  ihave Hout_c : shrTokBag γt L S f_out ls_comb $$ [Hout]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S)
        (fun ℓ hℓ => (mem_mergeNodupLs_dag (xs := ls_all) (ys := ls_out)).mpr (.inr hℓ))
        hls_out hnd_comb (fun ℓ _ hnin => by
          cases h : f_out ℓ with
          | none => rfl
          | some q => exfalso; exact hnin (hcov_out ℓ (by simp [h])))).mp
    iexact Hout
  ihave Hmerged : shrTokBag γt L S (f_rem.add f_out) ls_comb $$ [Hrem_c Hout_c]
  · iapply (shrTokBag_add γt L S f_rem f_out ls_comb).mpr
    iframe Hrem_c Hout_c
  have hle_ext : ∀ ℓ, optQpLe (shrExtFullFold paramShrs_r ℓ) ((f_rem.add f_out) ℓ) := by
    intro ℓ
    cases h : shrExtFullFold paramShrs_r ℓ with
    | none => exact optQpLe_none _
    | some q =>
      have hmem_m : ℓ ∈ paramShrs_r.map InitShrLeaf.ℓ_ext := shrExtFullFold_mem_ns (by rw [h]; rfl)
      obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hmem_m
      have he_flat := (List.mem_filter.mp he_mem).1
      have he_rho : e.ρ = r := beq_iff_eq.mp (List.mem_filter.mp he_mem).2
      have hq_eq : shrExtFullFold paramShrs_r e.ℓ_ext = some e.q.toShrFrac :=
        shrExtFullFold_apply_uniq_ns hnd_ext_r e he_mem
      rw [h] at hq_eq
      have hmem_all : e.ℓ_ext ∈ ls_all := List.mem_append_right _ hmem_m
      have hret_none : retShrFold shrs_ret_r e.ℓ_ext = none := by
        cases hrt : retShrFold shrs_ret_r e.ℓ_ext with
        | none => rfl
        | some q' =>
          exfalso
          have hm := retShrFold_mem_ns (by rw [hrt]; rfl)
          obtain ⟨er, her, heq⟩ := List.mem_map.mp hm
          exact hdisj_ri er (List.mem_filter.mp her).1 e he_flat heq
      have hrem_eq : f_rem e.ℓ_ext = f_pool_r e.ℓ_ext := by
        dsimp only [f_rem, FracMap.sub]
        simp only [hmem_all, ↓reduceIte, hreq_disj_ext e he_flat he_rho, FracMap.add, hret_none]
        have hadd0 : optQpAdd (f_pool_r e.ℓ_ext) none = f_pool_r e.ℓ_ext := by cases f_pool_r e.ℓ_ext <;> rfl
        rw [hadd0, optQpSub_none_right]
      dsimp only [FracMap.add]
      rw [hrem_eq, hout_sum e he_flat he_rho, ← hq_eq]
      exact optQpLe_refl _
  icases (shrTokBag_split_le γt L S hle_ext ls_comb).mp $$ Hmerged with ⟨Hext_c, _⟩
  ihave Hext : shrTokBag γt L S (shrExtFullFold paramShrs_r) (paramShrs_r.map InitShrLeaf.ℓ_ext) $$ [Hext_c]
  · iapply (shrTokBag_subset (γt := γt) (L := L) (S := S) (f := shrExtFullFold paramShrs_r)
        (fun ℓ hℓ => (mem_mergeNodupLs_dag (xs := ls_all) (ys := ls_out)).mpr (.inl (List.mem_append_right _ hℓ)))
        hnd_ext_r hnd_comb (fun ℓ _ hnin => by
          cases h : shrExtFullFold paramShrs_r ℓ with
          | none => rfl
          | some q => exfalso; exact hnin (shrExtFullFold_mem_ns (by rw [h]; rfl)))).mpr
    iexact Hext_c
  iapply (shrTokBag_to_rawShrTokBag_dag (fun e he => hLS_ext e (List.mem_filter.mp he).1) hnd_ext_r)
  iexact Hext

private theorem ownAbsEntryNested_extract_qreq_dom_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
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
    · iframe Hraw Hps Hpm Hres Hinter
  · ipureintro; exact hdom

private theorem absPendingProjInputs_nil_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      (∀ p ∈ ps, ∃ σ τ R, p = .projLoans σ τ R ∨ p = .projBorrows σ τ R) →
      absPendingProjInputs (GF := GF) γt ctx ps hvs = if hvs.isEmpty then iprop(emp) else iprop(False)
  | [], hvs, _ => by cases hvs <;> rfl
  | p :: ps, hvs, hps => by
    rcases hps p (.head _) with ⟨σ, τ, R, rfl | rfl⟩ <;>
      exact absPendingProjInputs_nil_dag ps hvs (fun q hq => hps q (.tail _ hq))

private theorem absPendingProjShrInputs_nil_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ (ps : List AbsProj),
      (∀ p ∈ ps, ∃ σ τ R, p = .projLoans σ τ R ∨ p = .projBorrows σ τ R) →
      absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, hps => by
    rcases hps p (.head _) with ⟨σ, τ, R, rfl | rfl⟩ <;>
      exact absPendingProjShrInputs_nil_dag ps (fun q hq => hps q (.tail _ hq))

private theorem absProjShrInputs_nil_of_projBorrows_dag' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps : List AbsProj),
      (∀ p ∈ ps, ∃ σ τ R, p = AbsProj.projBorrows σ τ R) →
      absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, hps => by
    obtain ⟨σ, τ, R, rfl⟩ := hps p (.head _)
    exact absProjShrInputs_nil_of_projBorrows_dag' ps fun q hq => hps q (.tail _ hq)

private theorem absProjShrOutputs_nil_of_projLoans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps : List AbsProj),
      (∀ p ∈ ps, ∃ σ τ R, p = AbsProj.projLoans σ τ R) →
      absProjShrOutputs (GF := GF) γt S_sym ps = iprop(emp)
  | [], _ => rfl
  | p :: ps, hps => by
    obtain ⟨σ, τ, R, rfl⟩ := hps p (.head _)
    exact absProjShrOutputs_nil_of_projLoans_dag ps fun q hq => hps q (.tail _ hq)

private theorem absProjMutInputs_middle_projBorrows_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ ps₃ : List AbsProj) (vs : List DataVal),
      (∀ p ∈ ps₂, ∃ σ τ R, p = .projBorrows σ τ R) →
      absProjMutInputs (GF := GF) γt S_sym (ps₁ ++ (ps₂ ++ ps₃)) vs =
        absProjMutInputs γt S_sym (ps₁ ++ ps₃) vs
  | [], ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.nil_append]
    induction ps₂ with
    | nil => rfl
    | cons p ps₂ ih =>
      obtain ⟨σ, τ, R, rfl⟩ := hps₂ p (.head _)
      exact ih (fun q hq => hps₂ q (.tail _ hq))
  | p :: ps₁, ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.cons_append]
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjMutInputs]
      cases giveBackDataTy? R τ
      · exact absProjMutInputs_middle_projBorrows_dag ps₁ ps₂ ps₃ vs hps₂
      · cases vs with
        | nil => rfl
        | cons v vs' =>
          dsimp only; rw [absProjMutInputs_middle_projBorrows_dag ps₁ ps₂ ps₃ vs' hps₂]
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact absProjMutInputs_middle_projBorrows_dag ps₁ ps₂ ps₃ vs hps₂

private theorem absProjMutInputs_split_projLoans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ : List AbsProj) (n : Nat) (hvs : List DataVal),
      (∀ p ∈ ps₁, ∃ σ τ R, p = .projLoans σ τ R) →
      (ps₁.filterMap AbsProj.projLoansSlotData?).length = n →
      n ≤ hvs.length →
      absProjMutInputs (GF := GF) γt S_sym ps₁ (hvs.take n) ∗
          absProjMutInputs γt S_sym ps₂ (hvs.drop n) ⊢
        absProjMutInputs γt S_sym (ps₁ ++ ps₂) hvs
  | [], ps₂, n, hvs, _, hn, _ => by
    dsimp only [List.filterMap, List.length] at hn; subst hn
    dsimp only [List.take_zero, List.drop_zero, List.nil_append, absProjMutInputs]
    exact BI.emp_sep.1
  | p :: ps₁, ps₂, n, hvs, hp₁, hn, hle => by
    obtain ⟨σ, τ, R, rfl⟩ := hp₁ p (.head _)
    have hp₁' : ∀ q ∈ ps₁, ∃ σ τ R, q = .projLoans σ τ R := fun q hq => hp₁ q (.tail _ hq)
    dsimp only [List.filterMap, AbsProj.projLoansSlotData?, List.cons_append, absProjMutInputs] at hn ⊢
    cases hgb : giveBackDataTy? R τ with
    | none =>
      rw [hgb] at hn; dsimp only at hn ⊢
      exact absProjMutInputs_split_projLoans_dag ps₁ ps₂ n hvs hp₁' hn hle
    | some dty =>
      rw [hgb] at hn; simp only [Option.map_some, List.length_cons] at hn; subst hn
      cases hvs with
      | nil => simp at hle
      | cons hv hvs' =>
        simp only [List.take_succ_cons, List.drop_succ_cons]
        exact BI.sep_assoc.1.trans
          (BI.sep_mono .rfl (absProjMutInputs_split_projLoans_dag ps₁ ps₂ _ hvs' hp₁' rfl (Nat.le_of_succ_le_succ hle)))

private theorem absProjMutOutputs_append_projLoans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ : List AbsProj) (vs : List DataVal),
      (∀ p ∈ ps₁, ∃ σ τ R, p = AbsProj.projLoans σ τ R) →
      absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ ps₂) vs =
        absProjMutOutputs γt S_sym ps₂ vs
  | [], _, _, _ => rfl
  | p :: ps₁, ps₂, vs, hps₁ => by
    obtain ⟨σ, τ, R, rfl⟩ := hps₁ p (.head _)
    exact absProjMutOutputs_append_projLoans_dag ps₁ ps₂ vs fun q hq => hps₁ q (.tail _ hq)

private theorem absProjMutOutputs_skip_middle_projLoans_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps₁ ps₂ ps₃ : List AbsProj) (vs : List DataVal),
      (∀ p ∈ ps₂, ∃ σ τ R, p = .projLoans σ τ R) →
      absProjMutOutputs (GF := GF) γt S_sym (ps₁ ++ (ps₂ ++ ps₃)) vs =
        absProjMutOutputs γt S_sym (ps₁ ++ ps₃) vs
  | [], ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.nil_append]; exact absProjMutOutputs_append_projLoans_dag ps₂ ps₃ vs hps₂
  | p :: ps₁, ps₂, ps₃, vs, hps₂ => by
    dsimp only [List.cons_append]
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjMutOutputs]
      cases giveBackDataTy? R τ
      · exact absProjMutOutputs_skip_middle_projLoans_dag ps₁ ps₂ ps₃ vs hps₂
      · cases vs with
        | nil => rfl
        | cons _ vs' =>
          dsimp only; rw [absProjMutOutputs_skip_middle_projLoans_dag ps₁ ps₂ ps₃ vs' hps₂]
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      exact absProjMutOutputs_skip_middle_projLoans_dag ps₁ ps₂ ps₃ vs hps₂

private def mkDagMainRegionAbs
    (outlLinks : RegionVar × RegionVar → List InternalLink)
    (r : RegionVar) (id_m : AbsId) (pipeLinks_r : List InternalLink)
    (outlInRegs outlOutRegs : List RegionVar)
    (A_out_ret_vals : List Val) (A_out_ret_projs : List AbsProj)
    (A_ext_vals : List Val) (A_ext_projs : List AbsProj)
    (waits : List AbsId) (mainEdgeOutTys : List (AbsId × List DataTy)) : RegionAbs :=
  { absId := id_m, regions := [r],
    vals := A_out_ret_vals ++ A_ext_vals ++ pipeLinks_r.flatMap InternalLink.mainVals ++
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap InternalLink.mainVals) ++
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap InternalLink.pipeVals),
    projs := A_out_ret_projs ++ A_ext_projs ++ pipeLinks_r.flatMap (InternalLink.mainProjs r) ++
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)) ++
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)),
    waitsOn := waits, edgeOutTys := mainEdgeOutTys, noPureShr := Bool.false }

private theorem dagMain_hnD_in {r : RegionVar} {fd : FunDecl} {loansIn : List (LLBC.Loan × Ty)}
    (hloans_tys : (loansIn.map fun p => eraseTyData p.2) = fd.retTy.directMutDataTysAt r) :
    loansIn.length = (fd.retTy.directMutDataTysAt r).length := by
  have h1 := congrArg List.length hloans_tys
  simp only [List.length_map] at h1; exact h1

private theorem dagMain_hnP_in {r : RegionVar} (isInner : Bool) {fd : FunDecl} {projMutIn : List (Ty × LLBC.Val)}
    (hpmut_tys : (projMutIn.map fun p => giveBackDataTy [r] p.1) =
      fd.retTy.projMutDataTysAt r ++ (if isInner then fd.retTy.nestedMutInnerDataTysAtDag r else [])) :
    (fd.retTy.projMutDataTysAt r).length +
      (if isInner then (fd.retTy.nestedMutInnerDataTysAtDag r).length else 0) = projMutIn.length := by
  have h1 := congrArg List.length hpmut_tys
  simp only [List.length_map, List.length_append] at h1
  cases isInner <;> simp at h1 ⊢ <;> omega

private theorem dagMain_pipe_vals {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ) :
    pipeLinks_r.flatMap InternalLink.mainVals =
      ls_mut_p.filterMap (fun l => match l with | .mutLoan ℓ τ => some (Val.loanMut ℓ τ) | _ => none) := by
  rw [hpipe_links_eq, List.flatMap_append]
  have h1 : ls_sym_p.flatMap InternalLink.mainVals = [] :=
    List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl⟩ := hpipe_sym_l l hl; rfl
  rw [h1, List.append_nil]; clear h1 hpipe_sym_l hpipe_links_eq
  induction ls_mut_p with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨ℓ, τ, rfl, _⟩ := hpipe_mut_l l (.head _)
    simp only [List.flatMap_cons, InternalLink.mainVals, List.filterMap_cons, List.singleton_append]
    rw [ih (fun q hq => hpipe_mut_l q (.tail _ hq))]

private theorem dagMain_pipe_projs {r : RegionVar} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ) :
    pipeLinks_r.flatMap (InternalLink.mainProjs r) =
      ls_sym_p.filterMap (fun l => match l with | .symProj σ τ => some (.projLoans σ τ [r]) | _ => none) := by
  rw [hpipe_links_eq, List.flatMap_append]
  have h1 : ls_mut_p.flatMap (InternalLink.mainProjs r) = [] :=
    List.flatMap_eq_nil_iff.mpr fun l hl => by obtain ⟨_, _, rfl, _⟩ := hpipe_mut_l l hl; rfl
  rw [h1, List.nil_append]; clear h1 hpipe_mut_l hpipe_links_eq
  induction ls_sym_p with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨σ, τ, rfl⟩ := hpipe_sym_l l (.head _)
    simp only [List.flatMap_cons, InternalLink.mainProjs, List.filterMap_cons, List.singleton_append]
    rw [ih (fun q hq => hpipe_sym_l q (.tail _ hq))]

private theorem dagMain_pipe_projs_eq_sym {r : RegionVar} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true))) :
    pipeLinks_r.flatMap (InternalLink.mainProjs r) = ls_sym_p.flatMap (InternalLink.mainProjs r) := by
  rw [hpipe_links_eq, List.flatMap_append,
    List.flatMap_eq_nil_iff.mpr (fun l hl => by obtain ⟨_, _, rfl, _⟩ := hpipe_mut_l l hl; rfl),
    List.nil_append]

private theorem dagMain_pipe_mut_tys_len {r : RegionVar} {ls_mut_p : List InternalLink}
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true))) :
    (ls_mut_p.filterMap (InternalLink.dataTy r)).length = ls_mut_p.length := by
  induction ls_mut_p with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨ℓ, τ, rfl, _⟩ := hpipe_mut_l l (.head _)
    simp [InternalLink.dataTy, ih (fun q hq => hpipe_mut_l q (.tail _ hq))]

private theorem dagMain_pipe_sym_tys_len {r : RegionVar} {ls_sym_p : List InternalLink}
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_sym_valid : ∀ l ∈ ls_sym_p, (l.dataTy r).isSome = Bool.true) :
    (ls_sym_p.filterMap (InternalLink.dataTy r)).length = ls_sym_p.length := by
  induction ls_sym_p with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨σ, τ, rfl⟩ := hpipe_sym_l l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hpipe_sym_valid (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    simp [InternalLink.dataTy, hdty,
      ih (fun q hq => hpipe_sym_l q (.tail _ hq)) (fun q hq => hpipe_sym_valid q (.tail _ hq))]

private theorem dagMain_rem_pipe_eq {r : RegionVar} (isInner : Bool) {fd : FunDecl}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink} {remPipeLen : Nat}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_valid : ∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true)
    (hpipe_tys_eq : pipeLinks_r.filterMap (InternalLink.dataTy r) = if isInner then fd.remSlotTysFor r else [])
    (hpipe_rem_len : remPipeLen = (if isInner then (fd.remSlotTysFor r).length else 0)) :
    remPipeLen = ls_mut_p.length + ls_sym_p.length := by
  have h1 : (pipeLinks_r.filterMap (InternalLink.dataTy r)).length = remPipeLen := by
    rw [hpipe_tys_eq, hpipe_rem_len]; cases isInner <;> simp
  rw [← h1, hpipe_links_eq, List.filterMap_append, List.length_append,
    dagMain_pipe_mut_tys_len hpipe_mut_l,
    dagMain_pipe_sym_tys_len hpipe_sym_l (fun l hl => hpipe_valid l (hpipe_links_eq ▸ List.mem_append_right _ hl))]

private theorem dagMain_ls_mut_p_len {ls_mut_p : List InternalLink}
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true))) :
    (ls_mut_p.filterMap linkMutSlot?).length = ls_mut_p.length := by
  induction ls_mut_p with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨ℓ, τ, rfl, _⟩ := hpipe_mut_l l (.head _)
    simp [linkMutSlot?, ih (fun q hq => hpipe_mut_l q (.tail _ hq))]

private theorem dagMain_outl_in_projs_only {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {outlInRegs : List RegionVar} :
    ∀ p ∈ outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)),
      ∃ σ τ R, p = .projLoans σ τ R := fun p hp => by
  obtain ⟨rs, _, hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨l, _, hlp⟩ := List.mem_flatMap.mp hp'
  cases l <;> simp [InternalLink.mainProjs] at hlp; subst hlp; exact ⟨_, _, _, rfl⟩

private theorem dagMain_outl_out_projs_only {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {outlOutRegs : List RegionVar} :
    ∀ p ∈ outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)),
      ∃ σ τ, p = .projBorrows σ τ [r] := fun p hp => by
  obtain ⟨rl, _, hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨l, _, hlp⟩ := List.mem_flatMap.mp hp'
  cases l <;> simp [InternalLink.pipeProjs] at hlp; subst hlp; exact ⟨_, _, rfl⟩

private theorem dagMain_outl_in_len_split {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {outlInRegs : List RegionVar} {outlInEdges : List (RegionVar × Nat)}
    (houtl_in_edges : outlInEdges = outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
    (houtl_in_ord : ∀ rs ∈ outlInRegs, InternalLink.mutBeforeSymProjDag (outlLinks (rs, r)) = Bool.true) :
    (outlInEdges.map Prod.snd).sum =
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length +
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).length := by
  rw [houtl_in_edges, List.map_map]; dsimp only [Function.comp_def]; clear houtl_in_edges
  induction outlInRegs with
  | nil => rfl
  | cons rs rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    obtain ⟨lsm, lss, heq_rs, hm_rs, hs_rs⟩ := mutBeforeSymProjDag_split (houtl_in_ord rs (.head _))
    have hfm_m : ((outlLinks (rs, r)).filterMap linkMutSlot?).length = lsm.length := by
      rw [heq_rs, List.filterMap_append]
      have hs0 : lss.filterMap linkMutSlot? = [] := by
        rw [List.filterMap_eq_nil_iff]; intro l hl; obtain ⟨_, _, rfl, _⟩ := hs_rs l hl; rfl
      rw [hs0, List.append_nil]; clear heq_rs hs0 hs_rs ih houtl_in_ord
      induction lsm with
      | nil => rfl
      | cons l ls ihl => obtain ⟨ℓ, τ, rfl, _⟩ := hm_rs l (.head _); simp [linkMutSlot?, ihl fun q hq => hm_rs q (.tail _ hq)]
    have hfm_s : ((outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).length = lss.length := by
      rw [heq_rs, List.flatMap_append]
      have hm0 : lsm.flatMap (InternalLink.mainProjs rs) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro l hl; obtain ⟨_, _, rfl, _⟩ := hm_rs l hl; rfl
      rw [hm0, List.nil_append]; clear heq_rs hm0 hm_rs ih houtl_in_ord
      induction lss with
      | nil => rfl
      | cons l ls ihl => obtain ⟨σ, τ, rfl, _⟩ := hs_rs l (.head _); simp [InternalLink.mainProjs, ihl fun q hq => hs_rs q (.tail _ hq)]
    rw [show (outlLinks (rs, r)).length = lsm.length + lss.length by rw [heq_rs, List.length_append], hfm_m, hfm_s]
    have ih' := ih (fun q hq => houtl_in_ord q (.tail _ hq))
    omega

private theorem dagMain_outl_out_len_split {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {outlOutRegs : List RegionVar} {outlOutTargets : List (RegionVar × Nat)}
    (houtl_out_targets : outlOutTargets = outlOutRegs.map fun rl => (rl, (outlLinks (r, rl)).length))
    (houtl_out_ord : ∀ rl ∈ outlOutRegs, InternalLink.mutBeforeSymProjDag (outlLinks (r, rl)) = Bool.true) :
    (outlOutTargets.map Prod.snd).sum =
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length := by
  rw [houtl_out_targets, List.map_map]; dsimp only [Function.comp_def]; clear houtl_out_targets
  induction outlOutRegs with
  | nil => rfl
  | cons rl rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    obtain ⟨lsm, lss, heq_rl, hm_rl, hs_rl⟩ := mutBeforeSymProjDag_split (houtl_out_ord rl (.head _))
    have hfm_m : ((outlLinks (r, rl)).filterMap linkMutSlot?).length = lsm.length := by
      rw [heq_rl, List.filterMap_append]
      have hs0 : lss.filterMap linkMutSlot? = [] := by
        rw [List.filterMap_eq_nil_iff]; intro l hl; obtain ⟨_, _, rfl, _⟩ := hs_rl l hl; rfl
      rw [hs0, List.append_nil]; clear heq_rl hs0 hs_rl ih houtl_out_ord
      induction lsm with
      | nil => rfl
      | cons l ls ihl => obtain ⟨ℓ, τ, rfl, _⟩ := hm_rl l (.head _); simp [linkMutSlot?, ihl fun q hq => hm_rl q (.tail _ hq)]
    have hfm_s : ((outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length = lss.length := by
      rw [heq_rl, List.flatMap_append]
      have hm0 : lsm.flatMap (InternalLink.pipeProjs r) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro l hl; obtain ⟨_, _, rfl, _⟩ := hm_rl l hl; rfl
      rw [hm0, List.nil_append]; clear heq_rl hm0 hm_rl ih houtl_out_ord
      induction lss with
      | nil => rfl
      | cons l ls ihl => obtain ⟨σ, τ, rfl, _⟩ := hs_rl l (.head _); simp [InternalLink.pipeProjs, ihl fun q hq => hs_rl q (.tail _ hq)]
    rw [show (outlLinks (r, rl)).length = lsm.length + lss.length by rw [heq_rl, List.length_append], hfm_m, hfm_s]
    have ih' := ih (fun q hq => houtl_out_ord q (.tail _ hq))
    omega

private theorem dagMain_regionLoanMut {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts_ret : List RetMutLeaf}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)) :
    regionAbsLoanMutTys main_r =
      (muts_ret.filter (·.ρ == r)).map (fun m => (m.ℓ_ret, m.τ)) ++
      ls_mut_p.filterMap linkMutSlot? ++
      outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?) := by
  have hpipe_loan_tys : (pipeLinks_r.flatMap InternalLink.mainVals).flatMap activeLoanMutTys =
      ls_mut_p.filterMap linkMutSlot? := by
    rw [dagMain_pipe_vals hpipe_links_eq hpipe_mut_l hpipe_sym_l]
    clear hpipe_links_eq hpipe_sym_l hmain_r hA_ext_noLoan hA_mut_out
    induction ls_mut_p with
    | nil => rfl
    | cons l ls ih =>
      obtain ⟨ℓ, τ, rfl, _⟩ := hpipe_mut_l l (.head _)
      simp only [List.filterMap_cons, List.flatMap_cons, activeLoanMutTys, List.singleton_append]
      rw [ih (fun q hq => hpipe_mut_l q (.tail _ hq))]
  have houtl_in_loan_tys :
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap InternalLink.mainVals).flatMap activeLoanMutTys =
      outlInRegs.flatMap (fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?) := by
    clear hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_loan_tys hmain_r hA_ext_noLoan hA_mut_out
    induction outlInRegs with
    | nil => rfl
    | cons rs rest ih =>
      simp only [List.flatMap_cons, List.flatMap_append]
      congr 1
      induction (outlLinks (rs, r)) with
      | nil => rfl
      | cons l ls ihl => cases l <;> simp [InternalLink.mainVals, activeLoanMutTys, linkMutSlot?, ihl]
  have houtl_out_loan_nil :
      ∀ w ∈ outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap InternalLink.pipeVals,
      activeLoanMutTys w = [] := fun w hw => by
    obtain ⟨rl, _, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw'
    cases l <;> simp [InternalLink.pipeVals] at hlw; subst hlw; rfl
  dsimp only [regionAbsLoanMutTys]; rw [hmain_r]; dsimp only [mkDagMainRegionAbs]
  simp only [List.flatMap_append]
  have h2 : A_ext_vals.flatMap activeLoanMutTys = [] := List.flatMap_eq_nil_iff.mpr hA_ext_noLoan
  have h5 : (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap InternalLink.pipeVals).flatMap
      activeLoanMutTys = [] := List.flatMap_eq_nil_iff.mpr houtl_out_loan_nil
  rw [hA_mut_out, h2, List.append_nil, hpipe_loan_tys, houtl_in_loan_tys, h5, List.append_nil]

private theorem dagMain_regionBorrowMut {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts : List InitMutLeaf}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ)) :
    regionAbsBorrowMutTys main_r =
      (muts.filter (·.ρ == r)).map (fun m => (m.ℓ_ext, m.τ)) ++
      outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?) := by
  have hpipe_bor_nil : ∀ w ∈ pipeLinks_r.flatMap InternalLink.mainVals, activeBorrowMutTys w = [] := by
    intro w hw; rw [dagMain_pipe_vals hpipe_links_eq hpipe_mut_l hpipe_sym_l] at hw
    obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hw
    obtain ⟨ℓ, τ, rfl, _⟩ := hpipe_mut_l l hl; cases hlm; rfl
  have houtl_in_bor_nil :
      ∀ w ∈ outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap InternalLink.mainVals,
      activeBorrowMutTys w = [] := fun w hw => by
    obtain ⟨rs, _, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨l, _, hlw⟩ := List.mem_flatMap.mp hw'
    cases l <;> simp [InternalLink.mainVals] at hlw; subst hlw; rfl
  have houtl_out_bor_tys :
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap InternalLink.pipeVals).flatMap activeBorrowMutTys =
      outlOutRegs.flatMap (fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?) := by
    clear hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_bor_nil houtl_in_bor_nil hmain_r hA_out_noBor hA_mut_ext
    induction outlOutRegs with
    | nil => rfl
    | cons rl rest ih =>
      simp only [List.flatMap_cons, List.flatMap_append]
      congr 1
      induction (outlLinks (r, rl)) with
      | nil => rfl
      | cons l ls ihl => cases l <;> simp [InternalLink.pipeVals, activeBorrowMutTys, Val.ty, linkMutSlot?, ihl]
  dsimp only [regionAbsBorrowMutTys]; rw [hmain_r]; dsimp only [mkDagMainRegionAbs]
  simp only [List.flatMap_append]
  have h1 : A_out_ret_vals.flatMap activeBorrowMutTys = [] := List.flatMap_eq_nil_iff.mpr hA_out_noBor
  have h3 : (pipeLinks_r.flatMap InternalLink.mainVals).flatMap activeBorrowMutTys = [] :=
    List.flatMap_eq_nil_iff.mpr hpipe_bor_nil
  have h4 : (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap InternalLink.mainVals).flatMap
      activeBorrowMutTys = [] := List.flatMap_eq_nil_iff.mpr houtl_in_bor_nil
  rw [h1, List.nil_append, hA_mut_ext, h3, h4, List.append_nil, List.append_nil, houtl_out_bor_tys]

private theorem dagMain_numLoans {L : Loan → LLBC.Loan} {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts_ret : List RetMutLeaf} {loansIn : List (LLBC.Loan × Ty)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ)) :
    main_r.numLoansMut = loansIn.length + ls_mut_p.length +
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length := by
  dsimp only [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI]
  rw [← flatMap_activeLoanMutTys_length_dag]; change (regionAbsLoanMutTys main_r).length = _
  rw [dagMain_regionLoanMut hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out,
    List.length_append, List.length_append, dagMain_ls_mut_p_len hpipe_mut_l,
    hloans_mut, List.length_map, List.length_map]

private theorem dagMain_numBorrows {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts : List InitMutLeaf} {borrowsOut : List (LLBC.Loan × Ty)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ)) :
    main_r.numBorrowsMut = borrowsOut.length +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length := by
  dsimp only [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI]
  rw [← flatMap_activeBorrowMutTys_length_dag]; change (regionAbsBorrowMutTys main_r).length = _
  rw [dagMain_regionBorrowMut hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_out_noBor hA_mut_ext,
    List.length_append, hbor_mut, List.length_map, List.length_map]

private theorem dagMain_pipe_sym_projs_len {r : RegionVar}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_valid : ∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true) :
    ((pipeLinks_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projLoansSlotData?).length =
      ls_sym_p.length := by
  have hpipe_sym_valid : ∀ l ∈ ls_sym_p, (l.dataTy r).isSome = Bool.true := fun l hl =>
    hpipe_valid l (hpipe_links_eq ▸ List.mem_append_right _ hl)
  rw [dagMain_pipe_projs hpipe_links_eq hpipe_mut_l hpipe_sym_l]
  clear hpipe_links_eq hpipe_mut_l hpipe_valid
  induction ls_sym_p with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨σ, τ, rfl⟩ := hpipe_sym_l l (.head _)
    obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp (hpipe_sym_valid (.symProj σ τ) (.head _))
    dsimp only [InternalLink.dataTy] at hdty
    simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hdty, List.length_cons]
    exact congrArg Nat.succ (ih (fun q hq => hpipe_sym_l q (.tail _ hq)) (fun q hq => hpipe_sym_valid q (.tail _ hq)))

private theorem dagMain_outl_sym_projs_len {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {outlInRegs : List RegionVar}
    (houtl_in_valid : ∀ rs ∈ outlInRegs, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true) :
    ((outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).filterMap
      AbsProj.projLoansSlotData?).length =
    (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).length := by
  induction outlInRegs with
  | nil => rfl
  | cons rs rest ih =>
    simp only [List.flatMap_cons, List.filterMap_append, List.length_append]
    have hv_rs := houtl_in_valid rs (.head _)
    rw [ih (fun q hq => houtl_in_valid q (.tail _ hq))]; congr 1
    generalize outlLinks (rs, r) = xs at hv_rs
    induction xs with
    | nil => rfl
    | cons l ls ihl =>
      have hvl := hv_rs l (.head _)
      cases l with
      | mutLoan _ _ => exact ihl (fun q hq => hv_rs q (.tail _ hq))
      | symProj σ τ =>
        obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp hvl; dsimp only [InternalLink.dataTy] at hdty
        simp [List.flatMap_cons, InternalLink.mainProjs, AbsProj.projLoansSlotData?, hdty,
          ihl (fun q hq => hv_rs q (.tail _ hq)), Nat.add_comm]

private theorem dagMain_outl_out_sym_projs_len {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {outlOutRegs : List RegionVar}
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true) :
    ((outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).filterMap
      AbsProj.projBorrowsSlotData?).length =
    (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length := by
  induction outlOutRegs with
  | nil => rfl
  | cons rl rest ih =>
    simp only [List.flatMap_cons, List.filterMap_append, List.length_append]
    have hv_rl := houtl_out_valid rl (.head _)
    rw [ih (fun q hq => houtl_out_valid q (.tail _ hq))]; congr 1
    generalize outlLinks (r, rl) = xs at hv_rl
    induction xs with
    | nil => rfl
    | cons l ls ihl =>
      have hvl := hv_rl l (.head _)
      cases l with
      | mutLoan _ _ => exact ihl (fun q hq => hv_rl q (.tail _ hq))
      | symProj σ τ =>
        obtain ⟨dty, hdty⟩ := Option.isSome_iff_exists.mp hvl; dsimp only [InternalLink.dataTy] at hdty
        simp [List.flatMap_cons, InternalLink.pipeProjs, AbsProj.projBorrowsSlotData?, hdty,
          ihl (fun q hq => hv_rl q (.tail _ hq)), Nat.add_comm]

private theorem dagMain_projLoans_len {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {projMutIn : List (Ty × LLBC.Val)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_valid : ∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true)
    (houtl_in_valid : ∀ rs ∈ outlInRegs, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true)
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length) :
    main_r.projLoansData.length = projMutIn.length + ls_sym_p.length +
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).length := by
  dsimp only [RegionAbs.projLoansData]; rw [hmain_r]; dsimp only [mkDagMainRegionAbs]
  simp only [List.filterMap_append, List.length_append]
  have h2 : A_ext_projs.filterMap AbsProj.projLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
  have h5 : (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).filterMap
      AbsProj.projLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl⟩ := dagMain_outl_out_projs_only p hp; rfl
  rw [hret_proj_len, h2, dagMain_pipe_sym_projs_len hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid,
    dagMain_outl_sym_projs_len houtl_in_valid, h5]; simp

private theorem dagMain_projBor_len {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {projMutOut : List (Ty × LLBC.Val)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length) :
    main_r.projBorrowsData.length = projMutOut.length +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length := by
  dsimp only [RegionAbs.projBorrowsData]; rw [hmain_r]; dsimp only [mkDagMainRegionAbs]
  simp only [List.filterMap_append, List.length_append]
  have h1 : A_out_ret_projs.filterMap AbsProj.projBorrowsSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
  have h3 : (pipeLinks_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projBorrowsSlotData? = [] := by
    rw [dagMain_pipe_projs hpipe_links_eq hpipe_mut_l hpipe_sym_l]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp; obtain ⟨_, _, rfl⟩ := hpipe_sym_l l hl; cases hlm; rfl
  have h4 : (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).filterMap
      AbsProj.projBorrowsSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, _, rfl⟩ := dagMain_outl_in_projs_only p hp; rfl
  rw [h1, hext_proj_len, h3, h4, dagMain_outl_out_sym_projs_len houtl_out_valid]; simp

private theorem dagMain_pendLoans_nil {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r]) :
    main_r.pendingProjLoansData = [] := by
  dsimp only [RegionAbs.pendingProjLoansData]; rw [hmain_r]; dsimp only [mkDagMainRegionAbs]
  simp only [List.filterMap_append]
  have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
  have h2 : A_ext_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
  have h3 : (pipeLinks_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.pendingProjLoansSlotData? = [] := by
    rw [dagMain_pipe_projs hpipe_links_eq hpipe_mut_l hpipe_sym_l]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp; obtain ⟨_, _, rfl⟩ := hpipe_sym_l l hl; cases hlm; rfl
  have h4 : (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).filterMap
      AbsProj.pendingProjLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, _, rfl⟩ := dagMain_outl_in_projs_only p hp; rfl
  have h5 : (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).filterMap
      AbsProj.pendingProjLoansSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl⟩ := dagMain_outl_out_projs_only p hp; rfl
  rw [h1, h2, h3, h4, h5]; rfl

private theorem dagMain_pendBor_nil {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r]) :
    main_r.pendingProjBorrowsData = [] := by
  dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hmain_r]; dsimp only [mkDagMainRegionAbs]
  simp only [List.filterMap_append]
  have h1 : A_out_ret_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ret_only p hp; rfl
  have h2 : A_ext_projs.filterMap AbsProj.pendingProjBorrowsSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := hprojs_ext_only p hp; rfl
  have h3 : (pipeLinks_r.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
    rw [dagMain_pipe_projs hpipe_links_eq hpipe_mut_l hpipe_sym_l]
    exact List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp hp; obtain ⟨_, _, rfl⟩ := hpipe_sym_l l hl; cases hlm; rfl
  have h4 : (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).filterMap
      AbsProj.pendingProjBorrowsSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, _, rfl⟩ := dagMain_outl_in_projs_only p hp; rfl
  have h5 : (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).filterMap
      AbsProj.pendingProjBorrowsSlotData? = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl⟩ := dagMain_outl_out_projs_only p hp; rfl
  rw [h1, h2, h3, h4, h5]; rfl

private theorem dagMain_childOut_nil {GF : BundledGFunctors} {ctx₁ : NestedResCtx GF}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hwait_nil : ∀ w ∈ waits, ctx₁.edgeChildTys w id_m = []) :
    main_r.childOutSlotData ctx₁.edgeChildTys = [] := by
  dsimp only [RegionAbs.childOutSlotData]; rw [hmain_r]; dsimp only [mkDagMainRegionAbs]
  rw [List.flatMap_eq_nil_iff]; intro cid hcid; simp [hwait_nil cid hcid]

private theorem dagMain_projs_loans_borrows {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r]) :
    ∀ p ∈ main_r.projs, ∃ σ τ R, p = .projLoans σ τ R ∨ p = .projBorrows σ τ R := fun p hp => by
  rw [hmain_r] at hp; dsimp only [mkDagMainRegionAbs] at hp
  rcases List.mem_append.mp hp with h1234 | h5
  · rcases List.mem_append.mp h1234 with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p h1; exact ⟨σ, τ, [r], .inl rfl⟩
        · obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p h2; exact ⟨σ, τ, [r], .inr rfl⟩
      · rw [dagMain_pipe_projs hpipe_links_eq hpipe_mut_l hpipe_sym_l] at h3
        obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp h3
        obtain ⟨σ, τ, rfl⟩ := hpipe_sym_l l hl; cases hlm; exact ⟨σ, τ, [r], .inl rfl⟩
    · obtain ⟨σ, τ, R, rfl⟩ := dagMain_outl_in_projs_only p h4; exact ⟨σ, τ, R, .inl rfl⟩
  · obtain ⟨σ, τ, rfl⟩ := dagMain_outl_out_projs_only p h5; exact ⟨σ, τ, [r], .inr rfl⟩

private theorem dagMain_hallIn_len {GF : BundledGFunctors} {ctx₁ : NestedResCtx GF}
    {L : Loan → LLBC.Loan} {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts_ret : List RetMutLeaf}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_valid : ∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true)
    (houtl_in_valid : ∀ rs ∈ outlInRegs, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true)
    (hwait_nil : ∀ w ∈ waits, ctx₁.edgeChildTys w id_m = [])
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length) :
    (main_r.allInSlotData ctx₁.edgeChildTys).length =
      loansIn.length + ls_mut_p.length +
        (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length +
        (projMutIn.length + ls_sym_p.length +
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).length) := by
  dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, RegionAbs.loansMutData]
  rw [List.length_append, List.length_append, List.length_append, List.length_map,
    flatMap_activeLoansMutData_length_dag,
    dagMain_pendLoans_nil hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hprojs_ret_only hprojs_ext_only,
    dagMain_childOut_nil hmain_r hwait_nil]
  change main_r.numLoansMut + main_r.projLoansData.length + 0 + 0 = _
  rw [dagMain_numLoans hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out hloans_mut,
    dagMain_projLoans_len hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid houtl_in_valid hprojs_ext_only hret_proj_len]
  omega

private theorem dagMain_hallOut_len {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts : List InitMutLeaf}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut : List (Ty × LLBC.Val)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length) :
    main_r.allOutSlotData.length =
      borrowsOut.length + (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
        (projMutOut.length +
          (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length) := by
  dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, RegionAbs.borrowsMutData]
  rw [List.length_append, List.length_append, List.length_map,
    flatMap_activeBorrowsMutData_length_dag,
    dagMain_pendBor_nil hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hprojs_ret_only hprojs_ext_only,
    List.length_nil, Nat.add_zero]
  change main_r.numBorrowsMut + main_r.projBorrowsData.length = _
  rw [dagMain_numBorrows hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_out_noBor hA_mut_ext hbor_mut,
    dagMain_projBor_len hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l houtl_out_valid hprojs_ret_only hext_proj_len]

private theorem dagMain_numIn {L : Loan → LLBC.Loan} {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts_ret : List RetMutLeaf}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_valid : ∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true)
    (houtl_in_valid : ∀ rs ∈ outlInRegs, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true)
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length) :
    main_r.numInSlots =
      (loansIn.length + ls_mut_p.length +
        (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) +
      (projMutIn.length + ls_sym_p.length +
        (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)).length) := by
  rw [RegionAbs.numInSlots_eq]; change main_r.numLoansMut + main_r.projLoansData.length = _
  rw [dagMain_numLoans hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out hloans_mut,
    dagMain_projLoans_len hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid houtl_in_valid hprojs_ext_only hret_proj_len]

private theorem dagMain_numOut {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {id_m : AbsId} {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs} {muts : List InitMutLeaf}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut : List (Ty × LLBC.Val)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length) :
    main_r.numOutSlots =
      (borrowsOut.length + (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length) +
      (projMutOut.length +
        (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length) := by
  rw [RegionAbs.numOutSlots_eq]; change main_r.numBorrowsMut + main_r.projBorrowsData.length = _
  rw [dagMain_numBorrows hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_out_noBor hA_mut_ext hbor_mut,
    dagMain_projBor_len hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l houtl_out_valid hprojs_ret_only hext_proj_len]

private theorem main_entry_pureShr_arm_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool q_req f_out : FracMap}
    {outlInEdges nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {nestInners : List RegionVar}
    {shrIn shrSymIn shrOut shrSymOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrIn projShrOut : List (Ty × LLBC.Val)}
    {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)} {projShrHeld : IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hdom_req : ∀ ℓ, (q_req ℓ).isSome = Bool.true → main_r.containsLoanShr ℓ = Bool.true)
    (hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (houtl_in_edges : outlInEdges = outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
    (houtl_out_targets : outlOutTargets = outlOutRegs.map fun rl => (rl, (outlLinks (r, rl)).length))
    (hnest_targets : nestOutTargets = nestInners.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
    (hremShr_def : isInner = Bool.true → remAbsShr r =
      iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p)))
    (hid_m : id_m = (lookupRegionAbsId? (absIds.zip regions) r).getD 0)
    (hwaits_eq : waits = (if isInner then [id_p] else []) ++
      (outlInRegs.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0))
    (hnd_waits : waits.Nodup)
    (hcov_edges : ∀ e ∈ edges, e.consId = id_m → e.prodId ∈ waits)
    (hpipe_cons : isInner = Bool.true → ∀ e ∈ edges, e.prodId = id_p → e.consId = id_m)
    (hcons_perm : (ctx₁.consumers id_m).Perm
      ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)))
    (hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [])
    (hnd_cons : ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)).Nodup)
    (hcov_out : ∀ p ∈ edgesExtraOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hcov_shr : ∀ p ∈ edgesExtraShrOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hcls_cov : ∀ w ∈ main_r.vals,
      ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hLS_ext : ∀ e ∈ paramShrs_flat, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r)))) ℓ))
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m) e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hshr_perm_in : shrIn.Perm
      ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymIn))
    (hshr_perm_out : shrOut.Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymOut))
    (hpshr_in : rawShrTokBag (GF := GF) γt shrSymIn ∗ concreteProjShr γt r projShrIn ⊢
      absProjShrInputs γt S_sym A_out_ret_projs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt shrSymOut ∗ concreteProjShr γt r projShrOut)
    (hlinks_shr_in : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      ⊢ absProjShrInputs (GF := GF) γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) ∗
        absProjShrInputs (GF := GF) γt S_sym
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs))) :
    ((⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ main_r.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym main_r.projs -∗
        absPendingProjShrInputs γt ctx₁ main_r.projs -∗
        absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn -∗
        extraShrEval (edgesExtraShrIns edges id_m) ={E}=∗
          ∃ (ls_out : List Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym main_r.projs ∗
            absPendingProjShrOutputs γt E ctx₁ main_r.projs ∗
            absChildOutShrOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) ∗
            extraShrEval (edgesExtraShrOuts edges id_m)) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ∗
      rawShrTokBag γt rawHeld ∗
      projShrHeld ∗
      ⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ ∗
      rawShrTokBag γt shrIn ∗
      concreteProjShr γt r projShrIn ∗
      (if isInner then remAbsShr r else iprop(emp)) ∗
      ([∗list] p ∈ outlInEdges, dagOutlEdgeShr ctx₁ edges regions absIds p.1 r)) ⊢
      |={E}=>
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut ∗
        ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
        ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1) := by
  subst hmain_r
  let main_r := mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
    A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys
  let outlInProjs := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)
  let outlOutProjs := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)
  have hmain_projs_assoc : main_r.projs =
      A_out_ret_projs ++ (A_ext_projs ++ ((pipeLinks_r.flatMap (InternalLink.mainProjs r) ++ outlInProjs) ++ outlOutProjs)) := by
    dsimp only [main_r, mkDagMainRegionAbs, outlInProjs, outlOutProjs]; simp only [List.append_assoc]
  have hpshr_pend : absPendingProjShrInputs (GF := GF) γt ctx₁ main_r.projs = iprop(emp) :=
    absPendingProjShrInputs_nil_dag main_r.projs
      (dagMain_projs_loans_borrows rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hprojs_ret_only hprojs_ext_only)
  iintro ⟨Hshr_pure, Hpool, Hraw, Hpsh, %hpure, Hraw_in, Hpshr_in, Hrem_shr, Houtl_shr⟩
  icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
  icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
  ihave ⟨Hreq, Hrem_shr_pool⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
      shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
  · iapply (shr_pool_in_split_dag hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
    iframe Hpool Hraw_ret
  ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
  · iapply hpshr_in; iframe Hraw_sym Hpshr_in
  ihave ⟨Hpshr_pipe, Hpshr_outl⟩ :
      absProjShrInputs (GF := GF) γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) ∗
      absProjShrInputs (GF := GF) γt S_sym outlInProjs $$ []
  · exact hlinks_shr_in hpure
  ihave Hpshr_abs : absProjShrInputs γt S_sym main_r.projs $$ [Hpshr_abs_ret Hpshr_pipe Hpshr_outl]
  · rw [hmain_projs_assoc]
    iapply (absProjShrInputs_append A_out_ret_projs _).mpr
    isplitl [Hpshr_abs_ret]; · iexact Hpshr_abs_ret
    iapply (absProjShrInputs_append A_ext_projs _).mpr
    isplitl []; · rw [absProjShrInputs_nil_of_projBorrows_dag A_ext_projs hprojs_ext_only]; ipureintro; trivial
    iapply (absProjShrInputs_append _ outlOutProjs).mpr
    isplitl [Hpshr_pipe Hpshr_outl]
    · iapply (absProjShrInputs_append _ outlInProjs).mpr
      rw [dagMain_pipe_projs_eq_sym hpipe_links_eq hpipe_mut_l]; iframe Hpshr_pipe Hpshr_outl
    · rw [absProjShrInputs_nil_of_projBorrows_dag' outlOutProjs (fun p hp => by
        obtain ⟨σ, τ, rfl⟩ := dagMain_outl_out_projs_only p hp; exact ⟨σ, τ, [r], rfl⟩)]
      ipureintro; trivial
  have Hrem_shr' : (if isInner then remAbsShr r else iprop(emp)) ⊢
      (if isInner then ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) := by
    cases hi : isInner
    · exact .rfl
    · rw [hremShr_def hi]
  ihave Hrem_shr_w : (if isInner then ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) $$ [Hrem_shr]
  · iapply Hrem_shr'; iexact Hrem_shr
  have Houtl_shr_map : ([∗list] p ∈ outlInEdges, dagOutlEdgeShr ctx₁ edges regions absIds p.1 r) ⊢
      [∗list] rs ∈ outlInRegs, dagOutlEdgeShr ctx₁ edges regions absIds rs r := by
    rw [houtl_in_edges, BI.BigSepL.bigSepL_map]
  ihave Houtl_shr' : ([∗list] rs ∈ outlInRegs, dagOutlEdgeShr ctx₁ edges regions absIds rs r) $$ [Houtl_shr]
  · iapply Houtl_shr_map; iexact Houtl_shr
  have hmain_id : main_r.absId = id_m := by dsimp only [main_r, mkDagMainRegionAbs]
  have hmain_waits : main_r.waitsOn = waits := by dsimp only [main_r, mkDagMainRegionAbs]
  have hnoPure : main_r.noPureShr = Bool.false := by dsimp only [main_r, mkDagMainRegionAbs]
  ihave ⟨Hch_shr_abs, Hex_shr_in⟩ :
      absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn ∗
      extraShrEval (edgesExtraShrIns edges id_m) $$ [Hrem_shr_w Houtl_shr']
  · rw [hmain_id, hmain_waits]
    iapply (BI.sep_mono absChildOutShrInputs_iff_bigSepL_dag.2 .rfl)
    iapply (dagMainWaitsShr_extract isInner hid_m.symm hwaits_eq hnd_waits hcov_edges hpipe_cons)
    iframe Hrem_shr_w Houtl_shr'
  irevert Hshr_pure; rw [hmain_id, hmain_waits, hnoPure]; iintro Hshr_pure
  imod Hshr_pure $$ %⟨hpure, rfl⟩ %(regionPoolInLs shrs_ret paramShrs_flat r)
    %⟨regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r, fun ℓ hq => by
      have hcon := hdom_req ℓ hq
      dsimp only [RegionAbs.containsLoanShr] at hcon
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
      exact hcls_cov w hw ℓ hcw⟩
    Hreq Hraw Hpsh Hpshr_abs [] Hch_shr_abs Hex_shr_in with
    ⟨%ls_out, %⟨hls_out, hcov_out_f⟩, Hshr_out, Hpso, _Hpend_out, Hch_shr_out, Hex_shr_out⟩
  · rw [hpshr_pend]; ipureintro; trivial
  · ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr_pool Hshr_out]
    · iapply (shr_pool_out_collect_dag hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out_f hreq_disj_ext hout_sum)
      iframe Hrem_shr_pool Hshr_out
    ihave Hpso_ext : absProjShrOutputs γt S_sym A_ext_projs $$ [Hpso]
    · irevert Hpso; rw [hmain_projs_assoc]; iintro Hpso
      icases (absProjShrOutputs_append A_out_ret_projs _).mp $$ Hpso with ⟨_, Hext_l⟩
      icases (absProjShrOutputs_append A_ext_projs _).mp $$ Hext_l with ⟨Hext, _⟩
      iexact Hext
    icases hpshr_out $$ Hpso_ext with ⟨Hraw_sym_out, Hpshr_out'⟩
    icases (dagMainChildOuts_split hcons_perm hcons_nil hnd_cons hcov_out hcov_shr).2
      $$ [$Hch_shr_out $Hex_shr_out] with ⟨Hnest_shr, Houtl_shr_out⟩
    ihave Hnest_shr' : ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) $$ [Hnest_shr]
    · rw [hnest_targets, BI.BigSepL.bigSepL_map]
      iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ ρ_in => iprop(
        ctx₁.remAbsShr id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∗
        extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0)))
        (Ψ := fun _ ρ_in => retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r ρ_in)
        fun {_ _} _ => by dsimp only [retOuterChildEdgeShr]; rw [hid_m])
      iexact Hnest_shr
    ihave Houtl_shr_out' : ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1) $$ [Houtl_shr_out]
    · rw [houtl_out_targets, BI.BigSepL.bigSepL_map]
      iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ rl => iprop(
        ctx₁.remAbsShr id_m ((lookupRegionAbsId? (absIds.zip regions) rl).getD 0) ∗
        extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (absIds.zip regions) rl).getD 0)))
        (Ψ := fun _ rl => dagOutlEdgeShr ctx₁ edges regions absIds r rl)
        fun {_ _} _ => by dsimp only [dagOutlEdgeShr]; rw [hid_m])
      iexact Houtl_shr_out
    imodintro
    isplitl [Hraw_param Hraw_sym_out]
    · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
      iapply (rawShrTokBag_append (γt := γt) _ _).mpr
      iframe Hraw_param Hraw_sym_out
    isplitl [Hpshr_out']; · iexact Hpshr_out'
    isplitl [Hnest_shr']; · iexact Hnest_shr'
    · iexact Houtl_shr_out'

private theorem main_entry_extract_in_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {regions : List RegionVar} {absIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs : List RegionVar}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)}
    {remAbs : RegionVar → List DataVal → IProp GF}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_valid : ∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true)
    (hpipe_tys_eq : pipeLinks_r.filterMap (InternalLink.dataTy r) = if isInner then fd.remSlotTysFor r else [])
    (hpipe_rem_len : remPipeLen = (if isInner then (fd.remSlotTysFor r).length else 0))
    (hpipe_not_inner : isInner = Bool.false → pipeLinks_r = [])
    (houtl_in_edges : outlInEdges = outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
    (houtl_in_flat_ord : InternalLink.mutBeforeSymProjDag (outlInRegs.flatMap fun rs => outlLinks (rs, r)) = Bool.true)
    (houtl_in_ord : ∀ rs ∈ outlInRegs, InternalLink.mutBeforeSymProjDag (outlLinks (rs, r)) = Bool.true)
    (houtl_in_valid : ∀ rs ∈ outlInRegs, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true)
    (houtl_in_tys : (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap (InternalLink.dataTy rs)) =
      fd.outlInDataTysAt r)
    (hinner_eq : isInner = fd.nestedInnerRegionsDag.contains r)
    (hloans_tys : (loansIn.map fun p => eraseTyData p.2) = fd.retTy.directMutDataTysAt r)
    (hpmut_tys : (projMutIn.map fun p => giveBackDataTy [r] p.1) =
      fd.retTy.projMutDataTysAt r ++ (if isInner then fd.retTy.nestedMutInnerDataTysAtDag r else []))
    (hrem_def : isInner = Bool.true → ∀ hvs, remAbs r hvs =
      iprop(remLinksResDag (GF := GF) γt L S_sym r pipeLinks_r hvs ∗
        ctx₁.remAbs id_p id_m [] ∗ extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) []))
    (mainIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
    (hlen_in : mainIns.length = loansIn.length + projMutIn.length +
      (if isInner then remPipeLen else 0) + (outlInEdges.map Prod.snd).sum) :
    (absMutLoanInputsNested (GF := GF) γt id loansIn (mainIns.take loansIn.length) nestedIns ∗
    concreteProjMut γt r projMutIn ((mainIns.drop loansIn.length).take projMutIn.length) ∗
    (if isInner then remAbs r ((mainIns.drop (loansIn.length + projMutIn.length)).take (if isInner then remPipeLen else 0))
      else iprop(emp)) ∗
    concreteChildEdgesIn (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
      r outlInEdges (mainIns.drop (loansIn.length + projMutIn.length + (if isInner then remPipeLen else 0)))) ⊢
      absMutLoanInputsNested (GF := GF) γt id loansIn (mainIns.take loansIn.length) nestedIns ∗
      concreteProjMut γt r projMutIn ((mainIns.drop loansIn.length).take projMutIn.length) ∗
      (∃ nis_pipe nis_outl : List (LLBC.Val × ShrList),
        absMutLoanInputsNested (GF := GF) γt L (ls_mut_p.filterMap linkMutSlot?)
          (((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).take ls_mut_p.length) nis_pipe ∗
        absProjMutInputs γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r))
          (((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).drop ls_mut_p.length) ∗
        absProjShrInputs γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) ∗
        (if isInner then ctx₁.remAbs id_p id_m [] ∗ extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) ∗
        ([∗list] rs ∈ outlInRegs, dagOutlEdgeBase ctx₁ edges regions absIds rs r) ∗
        absMutLoanInputsNested (GF := GF) γt L
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?)
          ((mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).take
            (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) nis_outl ∗
        absProjMutInputs γt S_sym
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs))
          ((mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).drop
            (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) ∗
        absProjShrInputs γt S_sym
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)) ∗
        ⌜List.Forall₂ DataValHasTy mainIns (fd.mainInDataTysDagAt r)⌝) := by
  let nDirect := loansIn.length
  let direct := mainIns.take nDirect
  let pmut_all := (mainIns.drop nDirect).take projMutIn.length
  let rem_pipe := (mainIns.drop (nDirect + projMutIn.length)).take remPipeLen
  let rem_outl := mainIns.drop (nDirect + projMutIn.length + remPipeLen)
  let outlMutSlots := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?
  let outlSymProjs := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)
  let nProjMut := (fd.retTy.projMutDataTysAt r).length
  let nNestedMut := if isInner then (fd.retTy.nestedMutInnerDataTysAtDag r).length else 0
  let nOutlIn := (outlInEdges.map Prod.snd).sum
  have hrem_n_eq : (if isInner then remPipeLen else 0) = remPipeLen := by
    cases isInner <;> simp [hpipe_rem_len]
  have hlen_in' : mainIns.length = nDirect + nProjMut + nNestedMut + remPipeLen + nOutlIn := by
    have hnP_eq : nProjMut + nNestedMut = projMutIn.length := dagMain_hnP_in isInner hpmut_tys
    rw [hlen_in]; simp only [hrem_n_eq]; omega
  have hrem_pipe_len : rem_pipe.length = remPipeLen := by
    dsimp only [rem_pipe]; rw [List.length_take, List.length_drop]; omega
  have hrem_outl_len : rem_outl.length = nOutlIn := by
    dsimp only [rem_outl]; rw [List.length_drop]; omega
  have hpmut_all_len : pmut_all.length = projMutIn.length := by
    dsimp only [pmut_all]; rw [List.length_take, List.length_drop]; omega
  iintro ⟨Hloans_in, Hpmut_in, Hrem, Houtl_in⟩
  icases absMutLoanInputsNested_extract_dataValHasTy $$ Hloans_in with ⟨Hloans_in, %hfa_loans⟩
  icases concreteProjMut_extract_dataValHasTy $$ Hpmut_in with ⟨Hpmut_in, %hfa_pmut⟩
  have Hrem_extract :
      (if isInner then remAbs r ((mainIns.drop (nDirect + projMutIn.length)).take remPipeLen) else iprop(emp)) ⊢
        (∃ nis_pipe : List (LLBC.Val × ShrList),
          absMutLoanInputsNested (GF := GF) γt L (ls_mut_p.filterMap linkMutSlot?) (rem_pipe.take ls_mut_p.length) nis_pipe ∗
          absProjMutInputs γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) (rem_pipe.drop ls_mut_p.length) ∗
          absProjShrInputs γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) ∗
          ⌜List.Forall₂ DataValHasTy rem_pipe (if isInner then fd.remSlotTysFor r else [])⌝) ∗
        (if isInner then ctx₁.remAbs id_p id_m [] ∗ extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) := by
    cases hi : isInner
    · have hpn : pipeLinks_r = [] := hpipe_not_inner hi
      have hpm_nil : ls_mut_p = [] := (List.append_eq_nil_iff.mp (hpn ▸ hpipe_links_eq).symm).1
      have hps_nil : ls_sym_p = [] := (List.append_eq_nil_iff.mp (hpn ▸ hpipe_links_eq).symm).2
      have hr0 : remPipeLen = 0 := by rw [hpipe_rem_len, hi]; rfl
      have hrem_nil : rem_pipe = [] := by dsimp only [rem_pipe]; rw [hr0, List.take_zero]
      simp only [Bool.false_eq_true, ↓reduceIte]
      iintro _; isplitl []
      · iexists []; rw [hpm_nil, hps_nil, hrem_nil, List.filterMap_nil, List.flatMap_nil,
          List.length_nil, List.take_zero, List.drop_zero]
        dsimp only [absMutLoanInputsNested, absProjMutInputs, absProjShrInputs]
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        · ipureintro; exact .nil
      · ipureintro; trivial
    · simp only [↓reduceIte]
      rw [hrem_def hi]
      iintro ⟨Hlinks, Hbase_p⟩
      icases remLinksResDag_extract_dataValHasTy γt L S_sym r hpipe_valid $$ Hlinks with ⟨Hlinks, %hfa_pipe⟩
      have hfa_pipe' : List.Forall₂ DataValHasTy rem_pipe (fd.remSlotTysFor r) := by
        have hp := hpipe_tys_eq; simp only [hi, ite_true] at hp
        rw [← hp]; exact hfa_pipe
      rw [hpipe_links_eq]
      have hpipe_mut_tys_len : (ls_mut_p.filterMap (InternalLink.dataTy r)).length = ls_mut_p.length :=
        dagMain_pipe_mut_tys_len hpipe_mut_l
      have hrem_pipe_eq : remPipeLen = ls_mut_p.length + ls_sym_p.length :=
        dagMain_rem_pipe_eq isInner hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid hpipe_tys_eq hpipe_rem_len
      have hpipe_mut_valid : ∀ l ∈ ls_mut_p, (l.dataTy r).isSome = Bool.true := fun l hl =>
        hpipe_valid l (hpipe_links_eq ▸ List.mem_append_left _ hl)
      have hpipe_sym_valid : ∀ l ∈ ls_sym_p, (l.dataTy r).isSome = Bool.true := fun l hl =>
        hpipe_valid l (hpipe_links_eq ▸ List.mem_append_right _ hl)
      have hm_le : (ls_mut_p.filterMap (InternalLink.dataTy r)).length ≤ rem_pipe.length := by
        rw [hpipe_mut_tys_len, hrem_pipe_len, hrem_pipe_eq]; exact Nat.le_add_right _ _
      icases (remLinksResDag_append γt L S_sym r hpipe_mut_valid hm_le).1 $$ Hlinks with ⟨Hpm_res, Hps_res⟩
      irevert Hpm_res Hps_res; rw [hpipe_mut_tys_len]; iintro Hpm_res Hps_res
      icases remLinksResDag_to_absMutLoanInputsNested (fun l hl =>
          ⟨_, _, (hpipe_mut_l l hl).choose_spec.choose_spec.1⟩) $$ Hpm_res with ⟨%nis_p, Hpm_in⟩
      icases remLinksResDag_to_absProjInputs (fun l hl =>
          ⟨_, _, (hpipe_sym_l l hl).choose_spec.choose_spec⟩) hpipe_sym_valid $$ Hps_res with ⟨Hps_m, Hps_s⟩
      isplitl [Hpm_in Hps_m Hps_s]
      · iexists nis_p; isplitl [Hpm_in]; · iexact Hpm_in
        isplitl [Hps_m]; · iexact Hps_m
        isplitl [Hps_s]; · iexact Hps_s
        · ipureintro; exact hfa_pipe'
      · iexact Hbase_p
  ihave Hrem' :
      (if isInner then remAbs r ((mainIns.drop (nDirect + projMutIn.length)).take remPipeLen) else iprop(emp)) $$ [Hrem]
  · rw [hrem_n_eq]; iexact Hrem
  icases Hrem_extract $$ Hrem' with ⟨⟨%nis_pipe, Hpipe_mut, Hpipe_pmut, Hpipe_pshr, %hfa_pipe⟩, Hbase_pipe⟩
  have houtl_in_len' : rem_outl.length = (outlInRegs.map fun rs => (outlLinks (rs, r)).length).sum := by
    dsimp only [nOutlIn] at hrem_outl_len
    rw [hrem_outl_len, houtl_in_edges, List.map_map]; rfl
  have Houtl_in' : concreteChildEdgesIn (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks) r
        outlInEdges (mainIns.drop (loansIn.length + projMutIn.length + (if isInner then remPipeLen else 0))) ⊢
      ([∗list] rs ∈ outlInRegs, dagOutlEdgeBase ctx₁ edges regions absIds rs r) ∗
      (∃ nis_outl : List (LLBC.Val × ShrList),
        absMutLoanInputsNested (GF := GF) γt L outlMutSlots (rem_outl.take outlMutSlots.length) nis_outl ∗
        absProjMutInputs γt S_sym outlSymProjs (rem_outl.drop outlMutSlots.length) ∗
        absProjShrInputs γt S_sym outlSymProjs ∗
        ⌜List.Forall₂ DataValHasTy rem_outl (fd.outlInDataTysAt r)⌝) := by
    rw [hrem_n_eq, houtl_in_edges]
    change concreteChildEdgesIn (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks) r
      (outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length)) rem_outl ⊢ _
    iintro H
    icases dagOutlEdge_extract outlInRegs rem_outl houtl_in_len' $$ H with ⟨Hbase, Hrem_o⟩
    icases outlInEdges_extract_dataValHasTy outlInRegs rem_outl houtl_in_valid houtl_in_len' $$ Hrem_o
      with ⟨Hrem_o, %hfa_o⟩
    rw [houtl_in_tys] at hfa_o
    icases outlInEdges_extract_rem outlInRegs rem_outl houtl_in_flat_ord houtl_in_ord houtl_in_valid houtl_in_len'
      $$ Hrem_o with ⟨%nis_o, Hom, Hopm, Hops⟩
    isplitl [Hbase]; · iexact Hbase
    · iexists nis_o; isplitl [Hom]; · iexact Hom
      isplitl [Hopm]; · iexact Hopm
      isplitl [Hops]; · iexact Hops
      · ipureintro; exact hfa_o
  icases Houtl_in' $$ Houtl_in with ⟨Hbase_outl, ⟨%nis_outl, Houtl_mut, Houtl_pmut, Houtl_pshr, %hfa_outl⟩⟩
  have hfa_in_all : List.Forall₂ DataValHasTy mainIns (fd.mainInDataTysDagAt r) := by
    dsimp only [FunDecl.mainInDataTysDagAt, Ty.mutBorrowDataTysAt]
    rw [← hinner_eq]
    rw [← hloans_tys] at *
    have hfa_loans' : List.Forall₂ DataValHasTy direct (loansIn.map fun p => eraseTyData p.2) := hfa_loans
    have hfa_pmut' : List.Forall₂ DataValHasTy pmut_all
        (fd.retTy.projMutDataTysAt r ++ if isInner then fd.retTy.nestedMutInnerDataTysAtDag r else []) := by
      rw [← hpmut_tys]; exact hfa_pmut
    have hfa_mid : List.Forall₂ DataValHasTy (pmut_all ++ rem_pipe)
        (fd.retTy.projMutDataTysAt r ++
          (if isInner then fd.retTy.nestedMutInnerDataTysAtDag r ++ fd.remSlotTysFor r else [])) := by
      cases isInner
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hfa_pmut' hfa_pipe ⊢
        have hrem_nil : rem_pipe = [] := List.eq_nil_of_length_eq_zero hfa_pipe.length_eq
        rw [hrem_nil, List.append_nil]
        exact hfa_pmut'
      · simp only [↓reduceIte, ← List.append_assoc] at hfa_pmut' hfa_pipe ⊢
        exact .append hfa_pmut' hfa_pipe
    have hfa_tail := List.Forall₂.append hfa_mid hfa_outl
    have hfa_4 := List.Forall₂.append hfa_loans' hfa_tail
    have hmain_split : mainIns = direct ++ (pmut_all ++ rem_pipe ++ rem_outl) := by
      have hs1 : mainIns.drop nDirect = pmut_all ++ mainIns.drop (nDirect + projMutIn.length) := by
        dsimp only [pmut_all]; rw [← List.drop_drop (i := projMutIn.length), List.take_append_drop]
      have hs2 : mainIns.drop (nDirect + projMutIn.length) = rem_pipe ++ rem_outl := by
        dsimp only [rem_pipe, rem_outl]
        rw [← List.drop_drop (i := remPipeLen), List.take_append_drop]
      have hms := List.take_append_drop nDirect mainIns
      rw [hs1, hs2] at hms
      simpa only [direct, List.append_assoc] using hms.symm
    simpa only [← List.append_assoc, ← hmain_split] using hfa_4
  isplitl [Hloans_in]; · iexact Hloans_in
  isplitl [Hpmut_in]; · iexact Hpmut_in
  iexists nis_pipe, nis_outl
  isplitl [Hpipe_mut]; · iexact Hpipe_mut
  isplitl [Hpipe_pmut]; · iexact Hpipe_pmut
  isplitl [Hpipe_pshr]; · iexact Hpipe_pshr
  isplitl [Hbase_pipe]; · iexact Hbase_pipe
  isplitl [Hbase_outl]; · iexact Hbase_outl
  isplitl [Houtl_mut]; · iexact Houtl_mut
  isplitl [Houtl_pmut]; · iexact Houtl_pmut
  isplitl [Houtl_pshr]; · iexact Houtl_pshr
  · ipureintro; exact hfa_in_all

private theorem main_entry_run_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF} {Ω₁ : State}
    {edges : List (HandoffEdge GF)} {regions : List RegionVar} {absIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    {muts_ret : List RetMutLeaf}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool q_req f_out : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges : List (RegionVar × Nat)}
    {shrIn shrSymIn : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrIn : List (Ty × LLBC.Val)}
    {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF}
    {remAbsShr : RegionVar → IProp GF} {v_back : BackClosure Eff}
    (hdom_req : ∀ ℓ, (q_req ℓ).isSome = Bool.true → main_r.containsLoanShr ℓ = Bool.true)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_valid : ∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true)
    (hpipe_tys_eq : pipeLinks_r.filterMap (InternalLink.dataTy r) = if isInner then fd.remSlotTysFor r else [])
    (hpipe_rem_len : remPipeLen = (if isInner then (fd.remSlotTysFor r).length else 0))
    (hpipe_not_inner : isInner = Bool.false → pipeLinks_r = [])
    (hinner_eq : isInner = fd.nestedInnerRegionsDag.contains r)
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hloans_tys : (loansIn.map fun p => eraseTyData p.2) = fd.retTy.directMutDataTysAt r)
    (hpmut_tys : (projMutIn.map fun p => giveBackDataTy [r] p.1) =
      fd.retTy.projMutDataTysAt r ++ (if isInner then fd.retTy.nestedMutInnerDataTysAtDag r else []))
    (hfind_m : Ω₁.findAbs? id_m = some (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys))
    (hfind_p : isInner = Bool.true →
      ((Ω₁.findAbs? id_p).map (fun A => A.borrowsMutData.length)).getD 0 = ls_mut_p.length)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hret_proj_len : (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length)
    (hpmut_in : ∀ pmut : List DataVal, pmut.length = projMutIn.length →
      concreteProjMut (GF := GF) γt r projMutIn pmut ⊢ absProjMutInputs γt S_sym A_out_ret_projs pmut)
    (hremShr_def : isInner = Bool.true → remAbsShr r =
      iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p)))
    (houtl_in_edges : outlInEdges = outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
    (houtl_in_ord : ∀ rs ∈ outlInRegs, InternalLink.mutBeforeSymProjDag (outlLinks (rs, r)) = Bool.true)
    (houtl_in_valid : ∀ rs ∈ outlInRegs, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true)
    (hid_m : id_m = (lookupRegionAbsId? (absIds.zip regions) r).getD 0)
    (hwaits_eq : waits = (if isInner then [id_p] else []) ++
      (outlInRegs.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0))
    (hnd_waits : waits.Nodup)
    (hwait_nil : ∀ w ∈ waits, ctx₁.edgeChildTys w id_m = [])
    (hcov_edges : ∀ e ∈ edges, e.consId = id_m → e.prodId ∈ waits)
    (hpipe_cons : isInner = Bool.true → ∀ e ∈ edges, e.prodId = id_p → e.consId = id_m)
    (hcls_cov : ∀ w ∈ main_r.vals,
      ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r)))) ℓ))
    (hshr_perm_in : shrIn.Perm
      ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymIn))
    (hpshr_in : rawShrTokBag (GF := GF) γt shrSymIn ∗ concreteProjShr γt r projShrIn ⊢
      absProjShrInputs γt S_sym A_out_ret_projs)
    (mainIns : List DataVal) (nestedIns nis_pipe nis_outl : List (LLBC.Val × ShrList))
    (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF)
    (hlen_in : mainIns.length = loansIn.length + projMutIn.length +
      (if isInner then remPipeLen else 0) + (outlInEdges.map Prod.snd).sum)
    (hfa_in_all : List.Forall₂ DataValHasTy mainIns (fd.mainInDataTysDagAt r)) :
    ((∀ (allIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
        (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF)
        (ls_in : List Loan),
        ⌜allIns.length = (main_r.allInSlotData ctx₁.edgeChildTys).length ∧
          ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back allIns) Ψ -∗
        absMutLoanInputsNested γt L (regionAbsLoanMutTys main_r)
          (allIns.take main_r.numLoansMut) nestedIns -∗
        absProjMutInputs γt S_sym main_r.projs
          ((allIns.drop main_r.numLoansMut).take main_r.projLoansData.length) -∗
        absPendingProjInputs γt ctx₁ main_r.projs
          ((allIns.drop main_r.numInSlots).take main_r.pendingProjLoansData.length) -∗
        absChildOutInputs ctx₁ main_r.absId main_r.waitsOn
          (allIns.drop (main_r.numInSlots + main_r.pendingProjLoansData.length)) -∗
        absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn -∗
        projMutHeld -∗
        resHeld -∗
        extraInsEval ctx₁ main_r.absId (edgesExtraIns edges id_m)
          (appliedTable ++ (main_r.allInSlotData ctx₁.edgeChildTys).zip allIns) -∗
        extraShrEval (edgesExtraShrIns edges id_m) -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym main_r.projs ={E}=∗
          ∃ (allOuts : List DataVal) (ls_out : List Loan),
            ⌜allOuts.length = main_r.allOutSlotData.length + (ctx₁.childTys main_r.absId).length ∧
              ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            Ψ allOuts ∗
            absMutBorrowOutputsNested γt L ctx₁ (regionAbsBorrowMutTys main_r)
              ((allOuts.take main_r.allOutSlotData.length).take main_r.numBorrowsMut) ∗
            absProjMutOutputs γt S_sym main_r.projs
              (((allOuts.take main_r.allOutSlotData.length).take main_r.numOutSlots).drop main_r.numBorrowsMut) ∗
            absPendingProjOutputs γt E ctx₁ (appliedTable ++ (main_r.allInSlotData ctx₁.edgeChildTys).zip allIns)
              main_r.projs ((allOuts.take main_r.allOutSlotData.length).drop main_r.numOutSlots) ∗
            absNestedLoanResiduals ctx₁ (regionAbsLoanMutTys main_r)
              (allIns.take main_r.numLoansMut) nestedIns ∗
            absChildOutOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) (allOuts.drop main_r.allOutSlotData.length) ∗
            absChildOutShrOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym main_r.projs ∗
            extraOutsEval ctx₁ main_r.absId (edgesExtraOuts edges id_m) (allOuts.drop main_r.allOutSlotData.length) ∗
            extraShrEval (edgesExtraShrOuts edges id_m)) ∗
    shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
      (regionPoolInLs shrs_ret paramShrs_flat r) ∗
    rawShrTokBag γt rawHeld ∗
    projShrHeld ∗
    projMutHeld ∗
    resHeld ∗
    LeanDev.ITree.Iris.wpMWith E Φ_panic
      (normalizeBackIn (fd.mainInDataTysDagAt r)
        (fun ins => LeanDev.ITree.ITree.bind (v_back (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r ins))
          fun outs => .ret (permMainDagOut fd Ω₁ id_m r ins outs)) mainIns) Ψ ∗
    absMutLoanInputsNested (GF := GF) γt id loansIn (mainIns.take loansIn.length) nestedIns ∗
    concreteProjMut γt r projMutIn ((mainIns.drop loansIn.length).take projMutIn.length) ∗
    absMutLoanInputsNested (GF := GF) γt L (ls_mut_p.filterMap linkMutSlot?)
      (((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).take ls_mut_p.length) nis_pipe ∗
    absProjMutInputs γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r))
      (((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).drop ls_mut_p.length) ∗
    absProjShrInputs γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) ∗
    (if isInner then ctx₁.remAbs id_p id_m [] ∗ extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [] else iprop(emp)) ∗
    ([∗list] rs ∈ outlInRegs, dagOutlEdgeBase ctx₁ edges regions absIds rs r) ∗
    absMutLoanInputsNested (GF := GF) γt L
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?)
      ((mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).take
        (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) nis_outl ∗
    absProjMutInputs γt S_sym
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs))
      ((mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).drop
        (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) ∗
    absProjShrInputs γt S_sym
      (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)) ∗
    (if isInner then remAbsShr r else iprop(emp)) ∗
    ([∗list] p ∈ outlInEdges, dagOutlEdgeShr ctx₁ edges regions absIds p.1 r) ∗
    rawShrTokBag γt shrIn ∗
    concreteProjShr γt r projShrIn) ⊢
      |={E}=>
      ∃ (outVals : List DataVal) (ls_out : List Loan),
        ⌜outVals.length = main_r.allOutSlotData.length + (ctx₁.childTys main_r.absId).length ∧
          ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out) ∧
          ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = (mainIns.take loansIn.length).length ∧
          (((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).filter fun p =>
            isNestedMutSlot p.2).length = nestedIns.length ∧
          (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take main_r.numLoansMut =
            mainIns.take loansIn.length ++
              ((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).take ls_mut_p.length ++
              (mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).take
                (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length⌝ ∗
        Ψ (permMainDagOut fd Ω₁ id_m r mainIns outVals) ∗
        absMutBorrowOutputsNested γt L ctx₁ (regionAbsBorrowMutTys main_r)
          ((outVals.take main_r.allOutSlotData.length).take main_r.numBorrowsMut) ∗
        absProjMutOutputs γt S_sym main_r.projs
          (((outVals.take main_r.allOutSlotData.length).take main_r.numOutSlots).drop main_r.numBorrowsMut) ∗
        absNestedLoanResiduals ctx₁ (regionAbsLoanMutTys main_r)
          ((permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take main_r.numLoansMut)
          (nestedIns ++ nis_pipe ++ nis_outl) ∗
        absChildOutOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) (outVals.drop main_r.allOutSlotData.length) ∗
        absChildOutShrOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) ∗
        shrTokBag γt L S f_out ls_out ∗
        absProjShrOutputs γt S_sym main_r.projs ∗
        extraOutsEval ctx₁ main_r.absId (edgesExtraOuts edges id_m) (outVals.drop main_r.allOutSlotData.length) ∗
        extraShrEval (edgesExtraShrOuts edges id_m) ∗
        shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
          (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) := by
  subst hmain_r
  let main_r := mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
    A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys
  let nDirect := loansIn.length
  let direct := mainIns.take nDirect
  let pmut_all := (mainIns.drop nDirect).take projMutIn.length
  let rem_pipe := (mainIns.drop (nDirect + projMutIn.length)).take remPipeLen
  let rem_outl := mainIns.drop (nDirect + projMutIn.length + remPipeLen)
  let outlMutSlots := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?
  let outlSymProjs := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)
  let mainIns' := permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns
  let outlInProjs := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)
  let outlOutProjs := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)
  have hmain_projs_assoc : main_r.projs =
      A_out_ret_projs ++ (A_ext_projs ++ ((pipeLinks_r.flatMap (InternalLink.mainProjs r) ++ outlInProjs) ++ outlOutProjs)) := by
    dsimp only [main_r, mkDagMainRegionAbs, outlInProjs, outlOutProjs]; simp only [List.append_assoc]
  have hpshr_pend : absPendingProjShrInputs (GF := GF) γt ctx₁ main_r.projs = iprop(emp) :=
    absPendingProjShrInputs_nil_dag main_r.projs
      (dagMain_projs_loans_borrows (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l
        hprojs_ret_only hprojs_ext_only)
  let nProjMut := (fd.retTy.projMutDataTysAt r).length
  let nNestedMut := if isInner then (fd.retTy.nestedMutInnerDataTysAtDag r).length else 0
  let nOutlIn := (outlInEdges.map Prod.snd).sum
  have hrem_n_eq : (if isInner then remPipeLen else 0) = remPipeLen := by
    cases isInner <;> simp [hpipe_rem_len]
  have hlen_in' : mainIns.length = nDirect + nProjMut + nNestedMut + remPipeLen + nOutlIn := by
    have hnP_eq : nProjMut + nNestedMut = projMutIn.length := dagMain_hnP_in isInner hpmut_tys
    rw [hlen_in]; simp only [hrem_n_eq]; omega
  have hrem_pipe_len : rem_pipe.length = remPipeLen := by
    dsimp only [rem_pipe]; rw [List.length_take, List.length_drop]; omega
  have hrem_outl_len : rem_outl.length = nOutlIn := by
    dsimp only [rem_outl]; rw [List.length_drop]; omega
  have hdirect_len : direct.length = nDirect := by dsimp only [direct]; rw [List.length_take]; omega
  have hpmut_all_len : pmut_all.length = projMutIn.length := by
    dsimp only [pmut_all]; rw [List.length_take, List.length_drop]; omega
  iintro ⟨Hfull, Hpool, Hraw, Hpsh, Hpm, Hres, Hwp_norm, Hloans_in, Hpmut_in, Hpipe_mut, Hpipe_pmut, Hpipe_pshr,
    Hbase_pipe, Hbase_outl, Houtl_mut, Houtl_pmut, Houtl_pshr, Hrem_shr, Houtl_shr, Hraw_in, Hpshr_in⟩
  have hmain_in_len : mainIns.length = (fd.mainInDataTysDagAt r).length := hfa_in_all.length_eq
  irevert Hwp_norm
  rw [normalizeBackIn_take_of_forall2_dag _ (by rw [← hmain_in_len, List.take_length]; exact hfa_in_all),
    ← hmain_in_len, List.take_length]
  dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [LeanDev.ITree.Iris.wpWith_bind_eq]
  iintro Hwp
  have hnLM_eq : ((Ω₁.findAbs? id_m).map (fun A => A.loansMutData.length)).getD nDirect - nDirect =
      ls_mut_p.length + outlMutSlots.length := by
    rw [hfind_m]; dsimp only [Option.map, Option.getD]
    have hlen_lm : main_r.loansMutData.length = nDirect + ls_mut_p.length + outlMutSlots.length := by
      dsimp only [RegionAbs.loansMutData]; rw [flatMap_activeLoansMutData_length_dag]
      exact dagMain_numLoans (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out hloans_mut
    rw [hlen_lm]; omega
  have hnPM_eq : (match (if isInner then some id_p else none) with
      | some id_p => ((Ω₁.findAbs? id_p).map (fun A => A.borrowsMutData.length)).getD 0
      | none => 0) = ls_mut_p.length := by
    cases hi : isInner
    · have hpn : pipeLinks_r = [] := hpipe_not_inner hi
      have hpm_nil : ls_mut_p = [] := (List.append_eq_nil_iff.mp (hpn ▸ hpipe_links_eq).symm).1
      simp [hpm_nil]
    · exact hfind_p hi
  have hperm_in := permMainDagIn_slices fd Ω₁ (if isInner then some id_p else none) id_m r mainIns
    (nDirect := nDirect) (nProjMut := nProjMut) (nNestedMut := nNestedMut)
    (nRemPipe := remPipeLen) (nOutlIn := nOutlIn)
    (nPipeMut := ls_mut_p.length) (nOutlMut := outlMutSlots.length)
    (dagMain_hnD_in hloans_tys) rfl (by dsimp only [nNestedMut]; rw [hinner_eq]) (by rw [hpipe_rem_len, hinner_eq])
    hnPM_eq.symm hnLM_eq
    (by rw [dagMain_rem_pipe_eq isInner hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid hpipe_tys_eq hpipe_rem_len]; exact Nat.le_add_right _ _)
    (by dsimp only [nOutlIn]; rw [dagMain_outl_in_len_split houtl_in_edges houtl_in_ord]; exact Nat.le_add_right _ _) hlen_in'
  have hlen_perm : mainIns'.length = (main_r.allInSlotData ctx₁.edgeChildTys).length := by
    have h1 := hperm_in.1
    dsimp only [nDirect, nProjMut, nNestedMut, nOutlIn, outlMutSlots, outlInProjs] at h1 ⊢
    rw [h1,
      dagMain_hallIn_len (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid houtl_in_valid
        hwait_nil hA_ext_noLoan hA_mut_out hloans_mut hprojs_ret_only hprojs_ext_only hret_proj_len,
      dagMain_rem_pipe_eq isInner hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid hpipe_tys_eq hpipe_rem_len,
      dagMain_outl_in_len_split houtl_in_edges houtl_in_ord,
      ← dagMain_hnP_in isInner hpmut_tys,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hcov_in : ∀ p ∈ edgesExtraIns edges id_m, p.1 ∈ waits := fun p hp => by
    simp only [edgesExtraIns, List.mem_map, List.mem_filter, beq_iff_eq] at hp
    obtain ⟨e, ⟨he, hce⟩, rfl⟩ := hp
    exact hcov_edges e he hce
  have hmain_id : main_r.absId = id_m := by dsimp only [main_r, mkDagMainRegionAbs]
  have hmain_waits : main_r.waitsOn = waits := by dsimp only [main_r, mkDagMainRegionAbs]
  ihave ⟨Hch_abs, Hex_in⟩ :
      absChildOutInputs ctx₁ main_r.absId main_r.waitsOn
        (mainIns'.drop (main_r.numInSlots + main_r.pendingProjLoansData.length)) ∗
      extraInsEval ctx₁ id_m (edgesExtraIns edges id_m)
        (appliedTable ++ (main_r.allInSlotData ctx₁.edgeChildTys).zip mainIns') $$ [Hbase_pipe Hbase_outl]
  · have hdrop_all : mainIns'.drop (main_r.numInSlots + main_r.pendingProjLoansData.length) = [] := by
      rw [dagMain_pendLoans_nil (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hprojs_ret_only hprojs_ext_only,
        List.length_nil, Nat.add_zero]
      apply List.drop_of_length_le
      have h1 := hperm_in.1
      dsimp only [nDirect, nProjMut, nNestedMut, nOutlIn, outlMutSlots, outlInProjs] at h1 ⊢
      rw [h1,
        dagMain_numIn (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid houtl_in_valid
          hA_ext_noLoan hA_mut_out hloans_mut hprojs_ext_only hret_proj_len,
        dagMain_rem_pipe_eq isInner hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid hpipe_tys_eq hpipe_rem_len,
        dagMain_outl_in_len_split houtl_in_edges houtl_in_ord,
        ← dagMain_hnP_in isInner hpmut_tys,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      exact Nat.le_of_eq (by ac_rfl)
    rw [hdrop_all, hmain_id, hmain_waits]
    iapply (BI.sep_mono .rfl (extraInsEval_eq_extraOutsEval_of_childTys_nil _ fun p hp =>
      hwait_nil p.1 (hcov_in p hp)).mpr)
    iapply (dagMainWaitsBase_extract isInner hid_m.symm hwaits_eq hnd_waits hwait_nil hcov_edges hpipe_cons)
    iframe Hbase_pipe Hbase_outl
  ihave Hloans_ret_in : absMutLoanInputsNested γt L
      ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)) direct nestedIns $$ [Hloans_in]
  · dsimp only [direct, nDirect]
    irevert Hloans_in; rw [hloans_mut]; iintro Hloans_in
    iapply (absMutLoanInputsNested_id_map_dag γt L); iexact Hloans_in
  icases absMutLoanInputsNested_lengths_dag $$ Hloans_ret_in with ⟨Hloans_ret_in, %⟨_, hnested_len⟩⟩
  have htake_perm_loans : mainIns'.take main_r.numLoansMut =
      direct ++ rem_pipe.take ls_mut_p.length ++ rem_outl.take outlMutSlots.length := by
    have h2 := hperm_in.2.1
    have hnP_in := dagMain_hnP_in isInner hpmut_tys
    rw [dagMain_numLoans (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out hloans_mut]
    have hp_eq : (mainIns.drop nDirect).take nProjMut ++ (mainIns.drop (nDirect + nProjMut)).take nNestedMut = pmut_all := by
      dsimp only [pmut_all]; rw [← hnP_in, List.take_add, List.drop_drop, Nat.add_comm nDirect nProjMut]
    have hrem_p_eq : (mainIns.drop (nDirect + nProjMut + nNestedMut)).take remPipeLen = rem_pipe := by
      dsimp only [rem_pipe]; rw [← hnP_in, Nat.add_assoc]
    have hrem_o_eq : mainIns.drop (nDirect + nProjMut + nNestedMut + remPipeLen) = rem_outl := by
      dsimp only [rem_outl]; rw [← hnP_in, Nat.add_assoc nDirect nProjMut nNestedMut]
    rw [← hrem_p_eq, ← hrem_o_eq]; exact h2
  have hloans_ret_len : ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = direct.length := by
    rw [hdirect_len]; dsimp only [nDirect]; rw [hloans_mut, List.length_map, List.length_map]
  have hpipe_mut_len : (ls_mut_p.filterMap linkMutSlot?).length = (rem_pipe.take ls_mut_p.length).length := by
    rw [dagMain_ls_mut_p_len hpipe_mut_l, List.length_take, hrem_pipe_len,
      dagMain_rem_pipe_eq isInner hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid hpipe_tys_eq hpipe_rem_len,
      Nat.min_eq_left (Nat.le_add_right _ _)]
  ihave Hloans_all : absMutLoanInputsNested γt L (regionAbsLoanMutTys main_r)
      (mainIns'.take main_r.numLoansMut) (nestedIns ++ nis_pipe ++ nis_outl) $$ [Hloans_ret_in Hpipe_mut Houtl_mut]
  · rw [dagMain_regionLoanMut (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out,
      htake_perm_loans]
    iapply (absMutLoanInputsNested_append_split (by
      rw [List.length_append, List.length_append, hloans_ret_len, hpipe_mut_len]))
    isplitl [Hloans_ret_in Hpipe_mut]
    · iapply (absMutLoanInputsNested_append_split hloans_ret_len)
      iframe Hloans_ret_in Hpipe_mut
    · iexact Houtl_mut
  have hdrop_perm_proj : (mainIns'.drop main_r.numLoansMut).take main_r.projLoansData.length =
      pmut_all ++ (rem_pipe.drop ls_mut_p.length ++ rem_outl.drop outlMutSlots.length) := by
    have h3 := hperm_in.2.2
    have hnP_in := dagMain_hnP_in isInner hpmut_tys
    have hlen_rhs : (pmut_all ++ (rem_pipe.drop ls_mut_p.length ++ rem_outl.drop outlMutSlots.length)).length =
        main_r.projLoansData.length := by
      dsimp only [nOutlIn, outlMutSlots, outlInProjs] at hrem_outl_len ⊢
      rw [dagMain_projLoans_len (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid
          houtl_in_valid hprojs_ext_only hret_proj_len,
        List.length_append, List.length_append, hpmut_all_len,
        List.length_drop, hrem_pipe_len,
        dagMain_rem_pipe_eq isInner hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid hpipe_tys_eq hpipe_rem_len,
        List.length_drop, hrem_outl_len, dagMain_outl_in_len_split houtl_in_edges houtl_in_ord,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, ← Nat.add_assoc]
    have hp_eq : (mainIns.drop nDirect).take nProjMut ++ (mainIns.drop (nDirect + nProjMut)).take nNestedMut = pmut_all := by
      dsimp only [pmut_all]; rw [← hnP_in, List.take_add, List.drop_drop, Nat.add_comm nDirect nProjMut]
    have hrem_p_eq : (mainIns.drop (nDirect + nProjMut + nNestedMut)).take remPipeLen = rem_pipe := by
      dsimp only [rem_pipe]; rw [← hnP_in, Nat.add_assoc]
    have hrem_o_eq : mainIns.drop (nDirect + nProjMut + nNestedMut + remPipeLen) = rem_outl := by
      dsimp only [rem_outl]; rw [← hnP_in, Nat.add_assoc nDirect nProjMut nNestedMut]
    rw [dagMain_numLoans (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out hloans_mut,
      h3, hp_eq, hrem_p_eq, hrem_o_eq]
    simp only [List.append_assoc] at hlen_rhs ⊢
    exact List.take_of_length_le (Nat.le_of_eq hlen_rhs)
  ihave Hpmut_ret_in : absProjMutInputs γt S_sym A_out_ret_projs pmut_all $$ [Hpmut_in]
  · iapply (hpmut_in pmut_all hpmut_all_len); iexact Hpmut_in
  ihave Hpmut_all : absProjMutInputs γt S_sym main_r.projs
      ((mainIns'.drop main_r.numLoansMut).take main_r.projLoansData.length) $$ [Hpmut_ret_in Hpipe_pmut Houtl_pmut]
  · rw [hdrop_perm_proj, hmain_projs_assoc]
    rw [absProjMutInputs_middle_projBorrows_dag A_out_ret_projs A_ext_projs _ _
      (fun p hp => by obtain ⟨σ, τ, rfl⟩ := hprojs_ext_only p hp; exact ⟨σ, τ, [r], rfl⟩)]
    have hskip_end : ∀ qs vs, absProjMutInputs (GF := GF) γt S_sym (qs ++ outlOutProjs) vs =
        absProjMutInputs γt S_sym qs vs := fun qs vs => by
      simpa using absProjMutInputs_middle_projBorrows_dag qs outlOutProjs [] vs
        (fun p hp => by obtain ⟨σ, τ, rfl⟩ := dagMain_outl_out_projs_only p hp; exact ⟨σ, τ, [r], rfl⟩)
    rw [← List.append_assoc, hskip_end]
    have hrem_p_drop_len : (rem_pipe.drop ls_mut_p.length).length =
        ((ls_sym_p.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projLoansSlotData?).length := by
      rw [List.length_drop, hrem_pipe_len,
        dagMain_rem_pipe_eq isInner hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid hpipe_tys_eq hpipe_rem_len,
        ← dagMain_pipe_projs_eq_sym (r := r) hpipe_links_eq hpipe_mut_l,
        dagMain_pipe_sym_projs_len hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid]; omega
    iapply (absProjMutInputs_split_projLoans_dag A_out_ret_projs _
      (A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length
      (pmut_all ++ (rem_pipe.drop ls_mut_p.length ++ rem_outl.drop outlMutSlots.length))
      (fun p hp => by obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p hp; exact ⟨σ, τ, [r], rfl⟩) rfl
      (by rw [hret_proj_len, List.length_append, hpmut_all_len]; exact Nat.le_add_right _ _))
    rw [hret_proj_len, ← hpmut_all_len, List.take_left, List.drop_left]
    isplitl [Hpmut_ret_in]; · iexact Hpmut_ret_in
    · rw [dagMain_pipe_projs_eq_sym (r := r) hpipe_links_eq hpipe_mut_l]
      iapply (absProjMutInputs_split_projLoans_dag (ls_sym_p.flatMap (InternalLink.mainProjs r)) outlInProjs
        ((ls_sym_p.flatMap (InternalLink.mainProjs r)).filterMap AbsProj.projLoansSlotData?).length
        (rem_pipe.drop ls_mut_p.length ++ rem_outl.drop outlMutSlots.length)
        (fun p hp => by
          obtain ⟨l, hl, hlp⟩ := List.mem_flatMap.mp hp
          obtain ⟨σ, τ, rfl⟩ := hpipe_sym_l l hl
          simp [InternalLink.mainProjs] at hlp; subst hlp; exact ⟨σ, τ, [r], rfl⟩)
        rfl (by rw [← hrem_p_drop_len, List.length_append]; exact Nat.le_add_right _ _))
      rw [← hrem_p_drop_len, List.take_left, List.drop_left, hpmut_all_len]
      dsimp only [rem_pipe, rem_outl, nDirect, outlMutSlots]
      iframe Hpipe_pmut Houtl_pmut
  ihave Hpend_all : absPendingProjInputs γt ctx₁ main_r.projs
      ((mainIns'.drop main_r.numInSlots).take main_r.pendingProjLoansData.length) $$ []
  · rw [dagMain_pendLoans_nil (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l hprojs_ret_only hprojs_ext_only,
      List.length_nil, List.take_zero,
      absPendingProjInputs_nil_dag main_r.projs []
        (dagMain_projs_loans_borrows (main_r := main_r) rfl hpipe_links_eq hpipe_mut_l hpipe_sym_l
          hprojs_ret_only hprojs_ext_only)]
    dsimp only [List.isEmpty]; simp only [↓reduceIte]; ipureintro; trivial
  icases (rawShrTokBag_perm (γt := γt) hshr_perm_in).mp $$ Hraw_in with Hraw_in'
  icases (rawShrTokBag_append _ _).mp $$ Hraw_in' with ⟨Hraw_ret, Hraw_sym⟩
  ihave ⟨Hreq, Hrem_shr_pool⟩ : shrTokBag γt L S q_req (regionPoolInLs shrs_ret paramShrs_flat r) ∗
      shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) $$ [Hpool Hraw_ret]
  · iapply (shr_pool_in_split_dag hLS_ret hnd_ret hnd_ext hdisj_ri hreq_le)
    iframe Hpool Hraw_ret
  ihave Hpshr_abs_ret : absProjShrInputs γt S_sym A_out_ret_projs $$ [Hraw_sym Hpshr_in]
  · iapply hpshr_in; iframe Hraw_sym Hpshr_in
  ihave Hpshr_all : absProjShrInputs γt S_sym main_r.projs $$ [Hpshr_abs_ret Hpipe_pshr Houtl_pshr]
  · rw [hmain_projs_assoc]
    iapply (absProjShrInputs_append A_out_ret_projs _).mpr
    isplitl [Hpshr_abs_ret]; · iexact Hpshr_abs_ret
    iapply (absProjShrInputs_append A_ext_projs _).mpr
    isplitl []; · rw [absProjShrInputs_nil_of_projBorrows_dag A_ext_projs hprojs_ext_only]; ipureintro; trivial
    iapply (absProjShrInputs_append _ outlOutProjs).mpr
    isplitl [Hpipe_pshr Houtl_pshr]
    · iapply (absProjShrInputs_append _ outlInProjs).mpr
      rw [dagMain_pipe_projs_eq_sym (r := r) hpipe_links_eq hpipe_mut_l]; iframe Hpipe_pshr Houtl_pshr
    · rw [absProjShrInputs_nil_of_projBorrows_dag' outlOutProjs (fun p hp => by
        obtain ⟨σ, τ, rfl⟩ := dagMain_outl_out_projs_only p hp; exact ⟨σ, τ, [r], rfl⟩)]
      ipureintro; trivial
  have Hrem_shr' : (if isInner then remAbsShr r else iprop(emp)) ⊢
      (if isInner then ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) := by
    cases hi : isInner
    · exact .rfl
    · rw [hremShr_def hi]
  ihave Hrem_shr_w : (if isInner then ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p) else iprop(emp)) $$ [Hrem_shr]
  · iapply Hrem_shr'; iexact Hrem_shr
  have Houtl_shr_map : ([∗list] p ∈ outlInEdges, dagOutlEdgeShr ctx₁ edges regions absIds p.1 r) ⊢
      [∗list] rs ∈ outlInRegs, dagOutlEdgeShr ctx₁ edges regions absIds rs r := by
    rw [houtl_in_edges, BI.BigSepL.bigSepL_map]
  ihave Houtl_shr' : ([∗list] rs ∈ outlInRegs, dagOutlEdgeShr ctx₁ edges regions absIds rs r) $$ [Houtl_shr]
  · iapply Houtl_shr_map; iexact Houtl_shr
  ihave ⟨Hch_shr_abs, Hex_shr_in⟩ :
      absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn ∗
      extraShrEval (edgesExtraShrIns edges id_m) $$ [Hrem_shr_w Houtl_shr']
  · rw [hmain_id, hmain_waits]
    iapply (BI.sep_mono absChildOutShrInputs_iff_bigSepL_dag.2 .rfl)
    iapply (dagMainWaitsShr_extract isInner hid_m.symm hwaits_eq hnd_waits hcov_edges hpipe_cons)
    iframe Hrem_shr_w Houtl_shr'
  irevert Hfull; rw [hmain_id, hmain_waits]; iintro Hfull
  imod Hfull $$ %mainIns' %(nestedIns ++ nis_pipe ++ nis_outl) %Φ_panic
    %(fun outVals => LeanDev.ITree.Iris.wpMWith E Φ_panic (.ret (permMainDagOut fd Ω₁ id_m r mainIns outVals)) Ψ)
    %(regionPoolInLs shrs_ret paramShrs_flat r)
    %⟨hlen_perm, regionPoolInLs_nodup hnd_ret hnd_ext hdisj_ri r,
      fun ℓ hq => by
        have hcon := hdom_req ℓ hq
        dsimp only [RegionAbs.containsLoanShr] at hcon
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
        exact hcls_cov w hw ℓ hcw⟩
    Hwp Hloans_all Hpmut_all Hpend_all Hch_abs Hch_shr_abs Hpm Hres Hex_in Hex_shr_in Hreq Hraw Hpsh Hpshr_all with
    ⟨%outVals, %ls_out, %⟨hallOut_eq, hls_out, hcov_out⟩, Hwp_ret, Hbm, Hpout, _Hpend_out, Hres_out,
      Hch_out, Hch_shr_out, Hshr_out, Hpso, Hex_out, Hex_shr_out⟩
  · irevert Hwp_ret
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro HΨ_fupd
    imod HΨ_fupd with HΨ
    imodintro
    iexists outVals, ls_out
    isplitl []
    · ipureintro; exact ⟨hallOut_eq, hls_out, hcov_out, hloans_ret_len, hnested_len, htake_perm_loans⟩
    isplitl [HΨ]; · iexact HΨ
    isplitl [Hbm]; · iexact Hbm
    isplitl [Hpout]; · iexact Hpout
    isplitl [Hres_out]; · iexact Hres_out
    isplitl [Hch_out]; · iexact Hch_out
    isplitl [Hch_shr_out]; · iexact Hch_shr_out
    isplitl [Hshr_out]; · iexact Hshr_out
    isplitl [Hpso]; · iexact Hpso
    isplitl [Hex_out]; · iexact Hex_out
    isplitl [Hex_shr_out]; · iexact Hex_shr_out
    · iexact Hrem_shr_pool

private theorem main_entry_full_out_children_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_m : AbsId}
    {outlOutRegs : List RegionVar}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)} {nestInners : List RegionVar}
    {outVals mainOuts : List DataVal}
    {outlOutMutSlots : List (LLBC.Loan × Ty)} {outlOutSymProjs : List AbsProj}
    (houtl_m_eq : outlOutMutSlots = outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?)
    (houtl_s_eq : outlOutSymProjs = outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))
    (houtl_out_flat_ord : InternalLink.mutBeforeSymProjDag (outlOutRegs.flatMap fun rl => outlLinks (r, rl)) = Bool.true)
    (houtl_out_ord : ∀ rl ∈ outlOutRegs, InternalLink.mutBeforeSymProjDag (outlLinks (r, rl)) = Bool.true)
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true)
    (hnP_out : ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) = projMutOut.length)
    (hid_m : id_m = (lookupRegionAbsId? (absIds.zip regions) r).getD 0)
    (hnest_targets : nestOutTargets = nestInners.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
    (houtl_out_targets : outlOutTargets = outlOutRegs.map fun rl => (rl, (outlLinks (r, rl)).length))
    (hcons_perm : (ctx₁.consumers id_m).Perm
      ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)))
    (hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [])
    (hnd_cons : ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)).Nodup)
    (hcov_out : ∀ p ∈ edgesExtraOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hcov_shr : ∀ p ∈ edgesExtraShrOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hlen_outVals : outVals.length = borrowsOut.length +
      outlOutMutSlots.length +
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) +
      outlOutSymProjs.length)
    (hperm1 : mainOuts.length = borrowsOut.length +
      (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) +
      (nestOutTargets.map Prod.snd).sum +
      (outlOutMutSlots.length + outlOutSymProjs.length))
    (hperm4 : mainOuts.drop
      (borrowsOut.length +
        (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
          (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) +
        (nestOutTargets.map Prod.snd).sum) =
      (outVals.drop borrowsOut.length).take outlOutMutSlots.length ++
      outVals.drop (borrowsOut.length + outlOutMutSlots.length +
        ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0))) :
    (absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
     absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
     extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ∗
     extraShrEval (edgesExtraShrOuts edges id_m) ∗
     absMutBorrowOutputsNested γt L ctx₁ outlOutMutSlots
       ((outVals.drop borrowsOut.length).take outlOutMutSlots.length) ∗
     absProjMutOutputs γt S_sym outlOutSymProjs
       (outVals.drop (borrowsOut.length + outlOutMutSlots.length + projMutOut.length)) ∗
     absProjShrOutputs γt S_sym outlOutSymProjs) ⊢
    (concreteChildEdgesOut (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
      r nestOutTargets ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
     ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
     concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
      r outlOutTargets (mainOuts.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
     ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1)) := by
  iintro ⟨Hch_out, Hch_shr_out, Hex_out, Hex_shr_out, Hbm_outl, Hpout_outl, Hpso_outl⟩
  icases (dagMainChildOuts_split hcons_perm hcons_nil hnd_cons hcov_out hcov_shr).1
    $$ [$Hch_out $Hex_out] with ⟨Hnest_base, Houtl_base⟩
  icases (dagMainChildOuts_split hcons_perm hcons_nil hnd_cons hcov_out hcov_shr).2
    $$ [$Hch_shr_out $Hex_shr_out] with ⟨Hnest_shr, Houtl_shr_out⟩
  ihave Hnest_out_c : concreteChildEdgesOut (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
      r nestOutTargets ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) $$ [Hnest_base]
  · have hlen_nest_drop : ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum).length =
        (nestOutTargets.map Prod.snd).sum := by
      rw [List.length_take_of_le (by
        have h1 := hperm1; rw [hnP_out] at h1
        rw [List.length_drop]
        rw [h1, Nat.add_assoc (borrowsOut.length + projMutOut.length), Nat.add_sub_cancel_left]
        exact Nat.le_add_right _ _)]
    iapply (concreteChildEdgesOut_of_ignore_cvs_dag
      (base := fun ρ_in => retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds r ρ_in [])
      nestOutTargets _ (fun _ _ _ => rfl) hlen_nest_drop)
    rw [hnest_targets, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ ρ_in => iprop(
      ctx₁.remAbs id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) [] ∗
      extraOutsEval ctx₁ id_m ((edgesExtraOuts edges id_m).filter fun p =>
        p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) []))
      (Ψ := fun _ ρ_in => retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds r ρ_in [])
      fun {_ _} _ => by dsimp only [retOuterChildEdge]; rw [hid_m])
    iexact Hnest_base
  ihave Hnest_shr' : ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) $$ [Hnest_shr]
  · rw [hnest_targets, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ ρ_in => iprop(
      ctx₁.remAbsShr id_m ((lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∗
      extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
        p.1 == (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0)))
      (Ψ := fun _ ρ_in => retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r ρ_in)
      fun {_ _} _ => by dsimp only [retOuterChildEdgeShr]; rw [hid_m])
    iexact Hnest_shr
  let outlMutOut := (outVals.drop borrowsOut.length).take outlOutMutSlots.length
  let outlSymOut := outVals.drop (borrowsOut.length + outlOutMutSlots.length + projMutOut.length)
  ihave Houtl_out_c : concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
      r outlOutTargets (mainOuts.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) $$ [Houtl_base Hbm_outl Hpout_outl Hpso_outl]
  · have hdrop_outl : mainOuts.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum) =
        outlMutOut ++ outlSymOut := by
      have h4 := hperm4
      dsimp only [outlMutOut, outlSymOut]
      rw [Nat.add_assoc (borrowsOut.length + outlOutMutSlots.length), hnP_out] at h4
      exact h4
    have houtl_m_len : outlMutOut.length = outlOutMutSlots.length := by
      dsimp only [outlMutOut]
      rw [List.length_take_of_le (by
        rw [List.length_drop, hlen_outVals]; simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
        exact Nat.le_add_right _ _)]
    have houtl_s_len : outlSymOut.length = outlOutSymProjs.length := by
      dsimp only [outlSymOut]
      rw [List.length_drop, hlen_outVals, ← hnP_out,
        Nat.add_assoc (borrowsOut.length + outlOutMutSlots.length), hnP_out, Nat.add_sub_cancel_left]
    have houtl_sum_len : (outlMutOut ++ outlSymOut).length =
        (outlOutRegs.map fun rl => (outlLinks (r, rl)).length).sum := by
      rw [List.length_append, houtl_m_len, houtl_s_len, houtl_m_eq, houtl_s_eq,
        ← dagMain_outl_out_len_split houtl_out_targets houtl_out_ord, houtl_out_targets, List.map_map]
      rfl
    rw [hdrop_outl, houtl_out_targets]
    iapply (dagOutlEdge_pack outlOutRegs (outlMutOut ++ outlSymOut) houtl_sum_len)
    isplitl [Houtl_base]
    · iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ rl => iprop(
        ctx₁.remAbs id_m ((lookupRegionAbsId? (absIds.zip regions) rl).getD 0) [] ∗
        extraOutsEval ctx₁ id_m ((edgesExtraOuts edges id_m).filter fun p =>
          p.1 == (lookupRegionAbsId? (absIds.zip regions) rl).getD 0) []))
        (Ψ := fun _ rl => dagOutlEdgeBase ctx₁ edges regions absIds r rl)
        fun {_ _} _ => by dsimp only [dagOutlEdgeBase]; rw [hid_m])
      iexact Houtl_base
    · subst houtl_m_eq houtl_s_eq
      iapply (outlOutTargets_pack_rem outlOutRegs outlMutOut outlSymOut
        houtl_out_flat_ord houtl_out_ord houtl_out_valid houtl_m_len houtl_s_len)
      iframe Hbm_outl Hpout_outl Hpso_outl
  ihave Houtl_shr_out' : ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1) $$ [Houtl_shr_out]
  · rw [houtl_out_targets, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ rl => iprop(
      ctx₁.remAbsShr id_m ((lookupRegionAbsId? (absIds.zip regions) rl).getD 0) ∗
      extraShrEval ((edgesExtraShrOuts edges id_m).filter fun p =>
        p.1 == (lookupRegionAbsId? (absIds.zip regions) rl).getD 0)))
      (Ψ := fun _ rl => dagOutlEdgeShr ctx₁ edges regions absIds r rl)
      fun {_ _} _ => by dsimp only [dagOutlEdgeShr]; rw [hid_m])
    iexact Houtl_shr_out
  iframe Hnest_out_c Hnest_shr' Houtl_out_c Houtl_shr_out'

private theorem main_entry_full_out_bm_only_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {ctx₁ : NestedResCtx GF}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    {muts : List InitMutLeaf} {borrowsOut : List (LLBC.Loan × Ty)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {outVals mainOuts : List DataVal}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hL_mut : ∀ m ∈ muts, m.ℓ_pl = L m.ℓ_ext)
    (hresBor_out : ∀ m ∈ muts, ∀ v shr, ctx₁.resBor m.ℓ_ext v shr ⊢ resBor m.ℓ_pl v shr)
    (hmain_child_nil : ctx₁.childTys id_m = [])
    (hallOut_eq : outVals.length = (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
        A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys).allOutSlotData.length +
      (ctx₁.childTys id_m).length)
    (hlen_outVals : outVals.length = borrowsOut.length +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length)
    (hperm21 : mainOuts.take borrowsOut.length = outVals.take borrowsOut.length) :
    absMutBorrowOutputsNested γt L ctx₁ (regionAbsBorrowMutTys main_r)
      ((outVals.take main_r.allOutSlotData.length).take main_r.numBorrowsMut) ⊢
    (concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take borrowsOut.length) ∗
     absMutBorrowOutputsNested γt L ctx₁ (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?)
       ((outVals.drop borrowsOut.length).take (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length)) := by
  let outlOutMutSlots := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?
  have htake_all_o : outVals.take main_r.allOutSlotData.length = outVals := by
    have hle : outVals.length ≤ main_r.allOutSlotData.length := by
      rw [hmain_r, hallOut_eq, hmain_child_nil]; simp
    exact List.take_of_length_le hle
  iintro Hbm
  irevert Hbm
  rw [htake_all_o,
    dagMain_numBorrows hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_out_noBor hA_mut_ext hbor_mut]
  iintro Hbm
  let directOut := outVals.take borrowsOut.length
  let outlMutOut := (outVals.drop borrowsOut.length).take outlOutMutSlots.length
  have hbm_split_eq : outVals.take (borrowsOut.length + outlOutMutSlots.length) = directOut ++ outlMutOut := by
    dsimp only [directOut, outlMutOut]; exact List.take_add
  have hbm_len1 : ((muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ)).length = directOut.length := by
    dsimp only [directOut]
    rw [List.length_take_of_le (by rw [hlen_outVals]; simp only [Nat.add_assoc]; exact Nat.le_add_right _ _),
      hbor_mut, List.length_map, List.length_map]
  irevert Hbm; rw [dagMain_regionBorrowMut hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_out_noBor hA_mut_ext,
    hbm_split_eq]; iintro Hbm
  icases absMutBorrowOutputsNested_append_split hbm_len1 $$ Hbm with ⟨Hbm_dir, Hbm_outl⟩
  ihave Hbm_c : concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take borrowsOut.length) $$ [Hbm_dir]
  · rw [hperm21]
    iapply (concreteAbsMutOutputsDag_of_absMutBorrowOutputsNested (muts := muts.filter (·.ρ == r))
      hbor_mut (fun m hm => (hL_mut m (List.mem_filter.mp hm).1).symm)
      (fun m hm _ => hresBor_out m (List.mem_filter.mp hm).1))
    iexact Hbm_dir
  iframe Hbm_c Hbm_outl

private theorem main_entry_full_out_proj_only_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {S_sym : SymCtx}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    {muts : List InitMutLeaf} {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut : List (Ty × LLBC.Val)}
    {outVals mainOuts : List DataVal}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hchild_nil_eq : outVals.length = main_r.allOutSlotData.length)
    (hnP_out : ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) = projMutOut.length)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hpmut_out : ∀ pout : List DataVal, pout.length = projMutOut.length →
      absProjMutOutputs (GF := GF) γt S_sym A_ext_projs pout ⊢ concreteProjMut γt r projMutOut pout)
    (hlen_outVals : outVals.length = borrowsOut.length +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length)
    (hperm221 : (mainOuts.drop borrowsOut.length).take
        (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
          (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) =
      ((outVals.drop (borrowsOut.length +
        (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length)).take
        ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length) ++
      ((outVals.drop (borrowsOut.length +
        (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
        ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length)).take
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0))) :
    absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym main_r.projs
      (((outVals.take main_r.allOutSlotData.length).take main_r.numOutSlots).drop main_r.numBorrowsMut) ⊢
    (concreteProjMut (hlc := hlc) (GF := GF) γt r projMutOut ((mainOuts.drop borrowsOut.length).take projMutOut.length) ∗
     absProjMutOutputs (hlc := hlc) (GF := GF) γt S_sym (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))
       (outVals.drop (borrowsOut.length + (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length + projMutOut.length))) := by
  let outlOutMutSlots := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?
  let outlInProjs := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)
  let outlOutProjs := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)
  have hmain_projs_assoc : main_r.projs =
      A_out_ret_projs ++ (A_ext_projs ++ ((pipeLinks_r.flatMap (InternalLink.mainProjs r) ++ outlInProjs) ++ outlOutProjs)) := by
    rw [hmain_r]; dsimp only [mkDagMainRegionAbs, outlInProjs, outlOutProjs]; simp only [List.append_assoc]
  have htake_all_o : outVals.take main_r.allOutSlotData.length = outVals :=
    List.take_of_length_le (Nat.le_of_eq hchild_nil_eq)
  have htake_nout_o : outVals.take main_r.numOutSlots = outVals := by
    have hle : outVals.length ≤ main_r.numOutSlots := by
      rw [hlen_outVals,
        dagMain_numOut hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l houtl_out_valid
          hA_out_noBor hA_mut_ext hbor_mut hprojs_ret_only hext_proj_len, ← hnP_out]
      simp only [Nat.add_assoc]; exact Nat.le_refl _
    exact List.take_of_length_le hle
  iintro Hpout
  irevert Hpout
  rw [htake_all_o, htake_nout_o,
    dagMain_numBorrows hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_out_noBor hA_mut_ext hbor_mut]
  let projOut_all := (outVals.drop (borrowsOut.length + outlOutMutSlots.length)).take projMutOut.length
  let outlSymOut := outVals.drop (borrowsOut.length + outlOutMutSlots.length + projMutOut.length)
  have hpout_split_eq : outVals.drop (borrowsOut.length + outlOutMutSlots.length) = projOut_all ++ outlSymOut := by
    dsimp only [projOut_all, outlSymOut]; rw [← List.drop_drop (i := projMutOut.length), List.take_append_drop]
  have hpout_len1 : projOut_all.length = (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length := by
    dsimp only [projOut_all]
    rw [hext_proj_len, List.length_take_of_le (by
      rw [List.length_drop, hlen_outVals, ← hnP_out,
        Nat.add_assoc (borrowsOut.length + outlOutMutSlots.length),
        Nat.add_assoc (borrowsOut.length + outlOutMutSlots.length),
        Nat.add_sub_cancel_left, hnP_out]
      exact Nat.le_add_right _ _)]
  rw [hmain_projs_assoc, hpout_split_eq]
  rw [absProjMutOutputs_append_projLoans_dag A_out_ret_projs _ _ (fun p hp => by
    obtain ⟨σ, τ, rfl⟩ := hprojs_ret_only p hp; exact ⟨σ, τ, [r], rfl⟩)]
  rw [absProjMutOutputs_skip_middle_projLoans_dag A_ext_projs _ outlOutProjs _ (fun p hp => by
    rcases List.mem_append.mp hp with h1 | h2
    · rw [dagMain_pipe_projs (r := r) hpipe_links_eq hpipe_mut_l hpipe_sym_l] at h1
      obtain ⟨l, hl, hlm⟩ := List.mem_filterMap.mp h1
      obtain ⟨σ, τ, rfl⟩ := hpipe_sym_l l hl; cases hlm; exact ⟨σ, τ, [r], rfl⟩
    · exact dagMain_outl_in_projs_only p h2)]
  iintro Hpout
  icases (absProjMutOutputs_append hpout_len1).mp $$ Hpout with ⟨Hpout_ext, Hpout_outl⟩
  ihave Hpout_c : concreteProjMut γt r projMutOut ((mainOuts.drop borrowsOut.length).take projMutOut.length) $$ [Hpout_ext]
  · have hdrop_p : (mainOuts.drop borrowsOut.length).take projMutOut.length = projOut_all := by
      have h3 := hperm221
      dsimp only [projOut_all]
      rw [← List.drop_drop (i := ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length),
        ← List.take_add, hnP_out] at h3
      exact h3
    rw [hdrop_p]
    iapply (hpmut_out projOut_all (by rw [hpout_len1, hext_proj_len]))
    iexact Hpout_ext
  iframe Hpout_c Hpout_outl

private theorem main_entry_full_out_res_shr_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF} {Ω₁ : State}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    {muts_ret : List RetMutLeaf}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool q_req f_out : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat}
    {shrSymOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrOut : List (Ty × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {mainIns : List DataVal} {nestedIns nis_pipe nis_outl : List (LLBC.Val × ShrList)}
    {ls_out : List Loan}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hresLoan_out : ∀ m ∈ muts_ret, ∀ v shr hv₁ hv₂, ctx₁.resLoan m.ℓ_ret v shr hv₁ ⊢ resLoan (L m.ℓ_ret) v shr hv₂)
    (hLS_ext : ∀ e ∈ paramShrs_flat, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m) e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt shrSymOut ∗ concreteProjShr γt r projShrOut)
    (hls_out : ls_out.Nodup) (hcov_out_f : ∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)
    (hloans_ret_len : ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = (mainIns.take loansIn.length).length)
    (hnested_len : (((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).filter fun p =>
      isNestedMutSlot p.2).length = nestedIns.length)
    (htake_perm_loans : (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take
        (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
          A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys).numLoansMut =
      mainIns.take loansIn.length ++
        ((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).take ls_mut_p.length ++
        (mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).take
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) :
    (absNestedLoanResiduals ctx₁ (regionAbsLoanMutTys main_r)
        ((permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take main_r.numLoansMut)
        (nestedIns ++ nis_pipe ++ nis_outl) ∗
     shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) ∗
     shrTokBag γt L S f_out ls_out ∗
     absProjShrOutputs γt S_sym main_r.projs) ⊢
    (absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
        loansIn (mainIns.take loansIn.length) nestedIns ∗
     rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ∗
     rawShrTokBag γt shrSymOut ∗
     concreteProjShr γt r projShrOut ∗
     absProjShrOutputs γt S_sym (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))) := by
  let direct := mainIns.take loansIn.length
  let outlInProjs := outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs)
  let outlOutProjs := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)
  iintro ⟨Hres_out, Hrem_shr_pool, Hshr_out, Hpso⟩
  have htake_perm_loans' : (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take main_r.numLoansMut =
      direct ++ (((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).take ls_mut_p.length ++
        (mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).take
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) := by
    rw [hmain_r, htake_perm_loans, List.append_assoc]
  ihave Hres_c : absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
      loansIn direct nestedIns $$ [Hres_out]
  · irevert Hres_out
    rw [dagMain_regionLoanMut hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_ext_noLoan hA_mut_out,
      List.append_assoc, htake_perm_loans', List.append_assoc]
    iintro Hres_out
    ihave Hres_sub : absNestedLoanResiduals ctx₁ ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
        direct nestedIns $$ [Hres_out]
    · iapply (absNestedLoanResiduals_drop_suffix hloans_ret_len hnested_len); iexact Hres_out
    rw [hloans_mut]
    iapply (absNestedLoanResiduals_pullback_dag (muts_ret := muts_ret)
      (fun m hm => (List.mem_filter.mp hm).1)
      (fun m hm v shr hv => hresLoan_out m hm v shr hv hv))
    iexact Hres_sub
  ihave Hraw_param : rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) $$ [Hrem_shr_pool Hshr_out]
  · iapply (shr_pool_out_collect_dag hLS_ext hnd_ret hnd_ext hdisj_ri hls_out hcov_out_f hreq_disj_ext hout_sum)
    iframe Hrem_shr_pool Hshr_out
  ihave ⟨Hpso_ext, Hpso_outl⟩ : absProjShrOutputs γt S_sym A_ext_projs ∗ absProjShrOutputs γt S_sym outlOutProjs $$ [Hpso]
  · irevert Hpso
    rw [hmain_r]; dsimp only [mkDagMainRegionAbs, outlInProjs, outlOutProjs]
    simp only [List.append_assoc]
    iintro Hpso
    icases (absProjShrOutputs_append A_out_ret_projs _).mp $$ Hpso with ⟨_, Hext_l⟩
    icases (absProjShrOutputs_append A_ext_projs _).mp $$ Hext_l with ⟨Hext, Hrest⟩
    irevert Hrest; rw [← List.append_assoc]; iintro Hrest
    icases (absProjShrOutputs_append _ outlOutProjs).mp $$ Hrest with ⟨_, Houtl_s⟩
    isplitl [Hext]; · iexact Hext
    · iexact Houtl_s
  icases hpshr_out $$ Hpso_ext with ⟨Hraw_sym_out, Hpshr_out'⟩
  iframe Hres_c Hraw_param Hraw_sym_out Hpshr_out' Hpso_outl

private theorem main_entry_full_out_perm_dag {GF : BundledGFunctors}
    {ctx₁ : NestedResCtx GF} {Ω₁ : State}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    {muts : List InitMutLeaf}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges nestOutTargets : List (RegionVar × Nat)}
    {nestInners : List RegionVar}
    {mainIns outVals : List DataVal}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hpipe_rem_len : remPipeLen = (if isInner then (fd.remSlotTysFor r).length else 0))
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true)
    (hinner_eq : isInner = fd.nestedInnerRegionsDag.contains r)
    (hA_out_noBor : ∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = [])
    (hA_mut_ext : A_ext_vals.flatMap activeBorrowMutTys =
      (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ))
    (hloans_tys : (loansIn.map fun p => eraseTyData p.2) = fd.retTy.directMutDataTysAt r)
    (hpmut_tys : (projMutIn.map fun p => giveBackDataTy [r] p.1) =
      fd.retTy.projMutDataTysAt r ++ (if isInner then fd.retTy.nestedMutInnerDataTysAtDag r else []))
    (hbor_mut : borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ))
    (hfind_m : Ω₁.findAbs? id_m = some (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys))
    (hmain_child_nil : ctx₁.childTys id_m = [])
    (hnD_out : borrowsOut.length = ((fd.params.map Prod.snd).flatMap (fun τ => τ.directMutDataTysAt r)).length)
    (hnP_out : ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) = projMutOut.length)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (hext_proj_len : (A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length)
    (hnest_targets : nestOutTargets = nestInners.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
    (hnest_inners_eq : nestInners = fd.nestedInnerRegionsDag.filter (fun ρ_in => (fd.outerRegionsOfInnerDag ρ_in).contains r))
    (hlen_in : mainIns.length = loansIn.length + projMutIn.length +
      (if isInner then remPipeLen else 0) + (outlInEdges.map Prod.snd).sum)
    (hallOut_eq : outVals.length = (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
        A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys).allOutSlotData.length +
      (ctx₁.childTys id_m).length) :
    let nNestOutTarget := (nestOutTargets.map Prod.snd).sum
    let outlOutMutSlots := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?
    let outlOutSymProjs := outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)
    let permed := permMainDagOut fd Ω₁ id_m r mainIns outVals
    outVals.length = borrowsOut.length + outlOutMutSlots.length +
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) +
      outlOutSymProjs.length ∧
    permed.length = borrowsOut.length +
      (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) +
      nNestOutTarget + (outlOutMutSlots.length + outlOutSymProjs.length) ∧
    permed.take borrowsOut.length = outVals.take borrowsOut.length ∧
    (permed.drop borrowsOut.length).take
        (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
          (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) =
      (outVals.drop (borrowsOut.length + outlOutMutSlots.length)).take
        ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length ++
      (outVals.drop (borrowsOut.length + outlOutMutSlots.length +
        ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length)).take
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) ∧
    permed.drop (borrowsOut.length +
        (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
          (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) +
        nNestOutTarget) =
      (outVals.drop borrowsOut.length).take outlOutMutSlots.length ++
      outVals.drop (borrowsOut.length + outlOutMutSlots.length +
        ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) := by
  intro nNestOutTarget outlOutMutSlots outlOutSymProjs permed
  have hrem_n_eq : (if isInner then remPipeLen else 0) = remPipeLen := by
    cases isInner <;> simp [hpipe_rem_len]
  have hlen_in' : mainIns.length = loansIn.length + (fd.retTy.projMutDataTysAt r).length +
      (if isInner then (fd.retTy.nestedMutInnerDataTysAtDag r).length else 0) + remPipeLen +
      (outlInEdges.map Prod.snd).sum := by
    rw [hlen_in, hrem_n_eq, ← dagMain_hnP_in isInner hpmut_tys, ← Nat.add_assoc loansIn.length]
  have hlen_outVals : outVals.length = borrowsOut.length + outlOutMutSlots.length +
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) +
      outlOutSymProjs.length := by
    dsimp only [outlOutMutSlots, outlOutSymProjs]
    rw [hallOut_eq, hmain_child_nil, List.length_nil, Nat.add_zero, ← hmain_r,
      dagMain_hallOut_len hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l houtl_out_valid
        hA_out_noBor hA_mut_ext hbor_mut hprojs_ret_only hprojs_ext_only hext_proj_len,
      ← hnP_out]
    simp only [Nat.add_assoc]
  have hnOM_eq : ((Ω₁.findAbs? id_m).map (fun A => A.borrowsMutData.length)).getD borrowsOut.length - borrowsOut.length =
      outlOutMutSlots.length := by
    rw [hfind_m, ← hmain_r]; dsimp only [Option.map, Option.getD]
    have hlen_bm : main_r.borrowsMutData.length = borrowsOut.length + outlOutMutSlots.length := by
      dsimp only [RegionAbs.borrowsMutData]; rw [flatMap_activeBorrowsMutData_length_dag]
      exact dagMain_numBorrows hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hA_out_noBor hA_mut_ext hbor_mut
    rw [hlen_bm, Nat.add_sub_cancel_left]
  have hchild_vals_len : (outerChildValsForDag fd r mainIns).length = nNestOutTarget := by
    rw [outerChildValsForDag_length fd r mainIns (by
      rw [← dagMain_hnD_in hloans_tys, hlen_in']; simp only [Nat.add_assoc]; exact Nat.le_add_right _ _)]
    dsimp only [nNestOutTarget]; rw [hnest_targets, hnest_inners_eq, List.map_map]; rfl
  have hperm_out := permMainDagOut_slices fd Ω₁ id_m r mainIns outVals
    (nDirectOut := borrowsOut.length)
    (nOutlMutOut := outlOutMutSlots.length)
    (nProjOut := ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length)
    (nNestOut := if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)
    (nOutlSymOut := outlOutSymProjs.length)
    (nNestChild := nNestOutTarget)
    hnD_out rfl (by rw [hinner_eq]) hnOM_eq hchild_vals_len hlen_outVals
  exact ⟨hlen_outVals, hperm_out.1, hperm_out.2.1, hperm_out.2.2.1, hperm_out.2.2.2.2⟩

private theorem main_entry_full_out_pack_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl}
    {outlOutRegs : List RegionVar}
    {paramShrs_flat : List InitShrLeaf}
    {loansIn : List (LLBC.Loan × Ty)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {shrOut shrSymOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {mainIns : List DataVal} {nestedIns : List (LLBC.Val × ShrList)}
    {mainOuts : List DataVal} {Ψ : List DataVal → IProp GF}
    (houtl_out_ord : ∀ rl ∈ outlOutRegs, InternalLink.mutBeforeSymProjDag (outlLinks (r, rl)) = Bool.true)
    (hnP_out : ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) = projMutOut.length)
    (houtl_out_targets : outlOutTargets = outlOutRegs.map fun rl => (rl, (outlLinks (r, rl)).length))
    (hshr_perm_out : shrOut.Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymOut))
    (hperm1 : mainOuts.length = borrowsOut.length +
      (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) +
      (nestOutTargets.map Prod.snd).sum +
      ((outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
        (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length)) :
    (Ψ mainOuts ∗
     concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take borrowsOut.length) ∗
     concreteProjMut γt r projMutOut ((mainOuts.drop borrowsOut.length).take projMutOut.length) ∗
     absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
       loansIn (mainIns.take loansIn.length) nestedIns ∗
     concreteChildEdgesOut (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
       r nestOutTargets ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
     ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
     concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
       r outlOutTargets (mainOuts.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
     ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1) ∗
     rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ∗
     rawShrTokBag γt shrSymOut ∗
     concreteProjShr γt r projShrOut) ⊢
      ∃ mainOuts' : List DataVal,
        ⌜mainOuts'.length = borrowsOut.length + projMutOut.length +
          (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum⌝ ∗
        Ψ mainOuts' ∗
        concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts'.take borrowsOut.length) ∗
        concreteProjMut γt r projMutOut ((mainOuts'.drop borrowsOut.length).take projMutOut.length) ∗
        absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
          loansIn (mainIns.take loansIn.length) nestedIns ∗
        concreteChildEdgesOut (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
          r nestOutTargets
          ((mainOuts'.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
        ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
        concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
          r outlOutTargets
          (mainOuts'.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
        ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1) ∗
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut := by
  iintro ⟨HΨ, Hbm_c, Hpout_c, Hres_c, Hnest_out_c, Hnest_shr', Houtl_out_c, Houtl_shr_out',
    Hraw_param, Hraw_sym_out, Hpshr_out'⟩
  iexists mainOuts
  isplitl []
  · ipureintro
    have h1 := hperm1
    rw [hnP_out] at h1
    rw [h1, dagMain_outl_out_len_split houtl_out_targets houtl_out_ord]
  isplitl [HΨ]; · iexact HΨ
  isplitl [Hbm_c]; · iexact Hbm_c
  isplitl [Hpout_c]; · iexact Hpout_c
  isplitl [Hres_c]; · iexact Hres_c
  isplitl [Hnest_out_c]; · iexact Hnest_out_c
  isplitl [Hnest_shr']; · iexact Hnest_shr'
  isplitl [Houtl_out_c]; · iexact Houtl_out_c
  isplitl [Houtl_shr_out']; · iexact Houtl_shr_out'
  isplitl [Hraw_param Hraw_sym_out]
  · iapply (rawShrTokBag_perm (γt := γt) hshr_perm_out.symm)
    iapply (rawShrTokBag_append (γt := γt) _ _).mpr
    iframe Hraw_param Hraw_sym_out
  · iexact Hpshr_out'

private theorem main_entry_full_out_tail_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF}
    {edges : List (HandoffEdge GF)} {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_m : AbsId}
    {outlOutRegs : List RegionVar}
    {paramShrs_flat : List InitShrLeaf}
    {loansIn : List (LLBC.Loan × Ty)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {nestOutTargets outlOutTargets : List (RegionVar × Nat)} {nestInners : List RegionVar}
    {shrOut shrSymOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {mainIns outVals mainOuts : List DataVal} {nestedIns : List (LLBC.Val × ShrList)}
    {Ψ : List DataVal → IProp GF}
    (houtl_out_flat_ord : InternalLink.mutBeforeSymProjDag (outlOutRegs.flatMap fun rl => outlLinks (r, rl)) = Bool.true)
    (houtl_out_ord : ∀ rl ∈ outlOutRegs, InternalLink.mutBeforeSymProjDag (outlLinks (r, rl)) = Bool.true)
    (houtl_out_valid : ∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true)
    (hnP_out : ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) = projMutOut.length)
    (hid_m : id_m = (lookupRegionAbsId? (absIds.zip regions) r).getD 0)
    (hnest_targets : nestOutTargets = nestInners.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
    (houtl_out_targets : outlOutTargets = outlOutRegs.map fun rl => (rl, (outlLinks (r, rl)).length))
    (hcons_perm : (ctx₁.consumers id_m).Perm
      ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)))
    (hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [])
    (hnd_cons : ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)).Nodup)
    (hcov_out : ∀ p ∈ edgesExtraOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hcov_shr : ∀ p ∈ edgesExtraShrOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hshr_perm_out : shrOut.Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymOut))
    (hlen_outVals : outVals.length = borrowsOut.length +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
      ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
      (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) +
      (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length)
    (hperm1 : mainOuts.length = borrowsOut.length +
      (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) +
      (nestOutTargets.map Prod.snd).sum +
      ((outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
        (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r)).length))
    (hperm4 : mainOuts.drop
      (borrowsOut.length +
        (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
          (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0)) +
        (nestOutTargets.map Prod.snd).sum) =
      (outVals.drop borrowsOut.length).take
        (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length ++
      outVals.drop (borrowsOut.length +
        (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length +
        ((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0))) :
    (Ψ mainOuts ∗
     concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take borrowsOut.length) ∗
     concreteProjMut γt r projMutOut ((mainOuts.drop borrowsOut.length).take projMutOut.length) ∗
     absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
       loansIn (mainIns.take loansIn.length) nestedIns ∗
     rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ∗
     rawShrTokBag γt shrSymOut ∗
     concreteProjShr γt r projShrOut ∗
     absChildOutOutputs ctx₁ id_m (ctx₁.consumers id_m) [] ∗
     absChildOutShrOutputs ctx₁ id_m (ctx₁.consumers id_m) ∗
     extraOutsEval ctx₁ id_m (edgesExtraOuts edges id_m) [] ∗
     extraShrEval (edgesExtraShrOuts edges id_m) ∗
     absMutBorrowOutputsNested γt L ctx₁ (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?)
       ((outVals.drop borrowsOut.length).take (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length) ∗
     absProjMutOutputs γt S_sym (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))
       (outVals.drop (borrowsOut.length + (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length + projMutOut.length)) ∗
     absProjShrOutputs γt S_sym (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))) ⊢
      ∃ mainOuts' : List DataVal,
        ⌜mainOuts'.length = borrowsOut.length + projMutOut.length +
          (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum⌝ ∗
        Ψ mainOuts' ∗
        concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts'.take borrowsOut.length) ∗
        concreteProjMut γt r projMutOut ((mainOuts'.drop borrowsOut.length).take projMutOut.length) ∗
        absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
          loansIn (mainIns.take loansIn.length) nestedIns ∗
        concreteChildEdgesOut (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
          r nestOutTargets
          ((mainOuts'.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
        ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
        concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
          r outlOutTargets
          (mainOuts'.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
        ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1) ∗
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut := by
  let nNestOutTarget := (nestOutTargets.map Prod.snd).sum
  iintro ⟨HΨ, Hbm_c, Hpout_c, Hres_c, Hraw_param, Hraw_sym_out, Hpshr_out',
    Hch_out, Hch_shr_out, Hex_out, Hex_shr_out, Hbm_outl, Hpout_outl, Hpso_outl⟩
  ihave ⟨Hnest_out_c, Hnest_shr', Houtl_out_c, Houtl_shr_out'⟩ :
      concreteChildEdgesOut (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
        r nestOutTargets ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take nNestOutTarget) ∗
      ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
      concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
        r outlOutTargets (mainOuts.drop (borrowsOut.length + projMutOut.length + nNestOutTarget)) ∗
      ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1)
      $$ [Hch_out Hch_shr_out Hex_out Hex_shr_out Hbm_outl Hpout_outl Hpso_outl]
  · iapply (main_entry_full_out_children_dag rfl rfl houtl_out_flat_ord houtl_out_ord houtl_out_valid
      hnP_out hid_m hnest_targets houtl_out_targets hcons_perm hcons_nil hnd_cons hcov_out hcov_shr
      hlen_outVals hperm1 hperm4)
    iframe Hch_out Hch_shr_out Hex_out Hex_shr_out Hbm_outl Hpout_outl Hpso_outl
  iapply (main_entry_full_out_pack_dag houtl_out_ord hnP_out houtl_out_targets hshr_perm_out hperm1)
  iframe HΨ Hbm_c Hpout_c Hres_c Hnest_out_c Hnest_shr' Houtl_out_c Houtl_shr_out'
    Hraw_param Hraw_sym_out Hpshr_out'

private theorem main_entry_full_out_res_inst_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ctx₁ : NestedResCtx GF} {Ω₁ : State}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    {muts_ret : List RetMutLeaf}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool q_req f_out : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn : List (Ty × LLBC.Val)}
    {remPipeLen : Nat}
    {shrSymOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {projShrOut : List (Ty × LLBC.Val)}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {mainIns : List DataVal} {nestedIns nis_pipe nis_outl : List (LLBC.Val × ShrList)}
    {ls_out : List Loan}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none)
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hA_ext_noLoan : ∀ w ∈ A_ext_vals, activeLoanMutTys w = [])
    (hA_mut_out : A_out_ret_vals.flatMap activeLoanMutTys =
      (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ))
    (hloans_mut : loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ))
    (hresLoan_out : ∀ m ∈ muts_ret, ∀ v shr hv₁ hv₂, ctx₁.resLoan m.ℓ_ret v shr hv₁ ⊢ resLoan (L m.ℓ_ret) v shr hv₂)
    (hLS_ext : ∀ e ∈ paramShrs_flat, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m) e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt shrSymOut ∗ concreteProjShr γt r projShrOut)
    (hls_out : ls_out.Nodup) (hcov_out_f : ∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)
    (hloans_ret_len : ((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).length = (mainIns.take loansIn.length).length)
    (hnested_len : (((muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)).filter fun p =>
      isNestedMutSlot p.2).length = nestedIns.length)
    (htake_perm_loans : (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take
        (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
          A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys).numLoansMut =
      mainIns.take loansIn.length ++
        ((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).take ls_mut_p.length ++
        (mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).take
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length) :
    (absNestedLoanResiduals ctx₁ (regionAbsLoanMutTys main_r)
        ((permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take main_r.numLoansMut)
        (nestedIns ++ nis_pipe ++ nis_outl) ∗
     shrTokBag γt L S (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r)))).sub q_req) (regionPoolInLs shrs_ret paramShrs_flat r) ∗
     shrTokBag γt L S f_out ls_out ∗
     absProjShrOutputs γt S_sym main_r.projs) ⊢
    (absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
        loansIn (mainIns.take loansIn.length) nestedIns ∗
     rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ∗
     rawShrTokBag γt shrSymOut ∗
     concreteProjShr γt r projShrOut ∗
     absProjShrOutputs γt S_sym (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))) :=
  main_entry_full_out_res_shr_dag hmain_r hreq_disj_ext hpipe_links_eq hpipe_mut_l hpipe_sym_l
    hA_ext_noLoan hA_mut_out hloans_mut hresLoan_out hLS_ext hnd_ret hnd_ext hdisj_ri hout_sum
    hpshr_out hls_out hcov_out_f hloans_ret_len hnested_len htake_perm_loans

private theorem main_entry_pureShr_wrap_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx₁ : NestedResCtx GF}
    {remAbsShr : RegionVar → IProp GF}
    {edges : List (HandoffEdge GF)} {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool q_req f_out : FracMap}
    {projShrIn : List (Ty × LLBC.Val)}
    {projShrOut : List (Ty × LLBC.Val)}
    {outlInEdges nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {nestInners : List RegionVar}
    {shrIn shrSymIn shrOut shrSymOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)} {projShrHeld : IProp GF}
    (hpipe_links_eq : pipeLinks_r = ls_mut_p ++ ls_sym_p)
    (hpipe_mut_l : ∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
      (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true)))
    (hpipe_sym_l : ∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ)
    (hdom_req : ∀ ℓ, (q_req ℓ).isSome = Bool.true → main_r.containsLoanShr ℓ = Bool.true)
    (hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none)
    (hprojs_ret_only : ∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r])
    (hprojs_ext_only : ∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r])
    (houtl_in_edges : outlInEdges = outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length))
    (houtl_out_targets : outlOutTargets = outlOutRegs.map fun rl => (rl, (outlLinks (r, rl)).length))
    (hnest_targets : nestOutTargets = nestInners.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length))
    (hremShr_def : isInner = Bool.true → remAbsShr r =
      iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p)))
    (hid_m : id_m = (lookupRegionAbsId? (absIds.zip regions) r).getD 0)
    (hwaits_eq : waits = (if isInner then [id_p] else []) ++
      (outlInRegs.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0))
    (hnd_waits : waits.Nodup)
    (hcov_edges : ∀ e ∈ edges, e.consId = id_m → e.prodId ∈ waits)
    (hpipe_cons : isInner = Bool.true → ∀ e ∈ edges, e.prodId = id_p → e.consId = id_m)
    (hcons_perm : (ctx₁.consumers id_m).Perm
      ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)))
    (hcons_nil : ∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = [])
    (hnd_cons : ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
       (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)).Nodup)
    (hcov_out : ∀ p ∈ edgesExtraOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hcov_shr : ∀ p ∈ edgesExtraShrOuts edges id_m,
      p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
      p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))
    (hcls_cov : ∀ w ∈ main_r.vals,
      ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r)
    (hLS_ret : ∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv))
    (hLS_ext : ∀ e ∈ paramShrs_flat, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv))
    (hnd_ret : (shrs_ret.map RetShrLeaf.ℓ_ret).Nodup)
    (hnd_ext : (paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup)
    (hdisj_ri : ∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext)
    (hreq_le : ∀ ℓ, optQpLe (q_req ℓ)
      (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
        (retShrFold (shrs_ret.filter (·.ρ == r)))) ℓ))
    (hout_sum : ∀ e ∈ paramShrs_flat, e.ρ = r →
      optQpAdd ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m) e.ℓ_ext) (f_out e.ℓ_ext) =
        some e.q.toShrFrac)
    (hshr_perm_in : shrIn.Perm
      ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymIn))
    (hshr_perm_out : shrOut.Perm
      ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymOut))
    (hpshr_in : rawShrTokBag (GF := GF) γt shrSymIn ∗ concreteProjShr γt r projShrIn ⊢
      absProjShrInputs γt S_sym A_out_ret_projs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt shrSymOut ∗ concreteProjShr γt r projShrOut)
    (hlinks_shr_in : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      ⊢ absProjShrInputs (GF := GF) γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) ∗
        absProjShrInputs (GF := GF) γt S_sym
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs))) :
    ((⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ main_r.noPureShr = Bool.false⌝ -∗
      ∀ (ls_in : List Loan),
        ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
        shrTokBag γt L S q_req ls_in -∗
        rawShrTokBag γt rawHeld -∗
        projShrHeld -∗
        absProjShrInputs γt S_sym main_r.projs -∗
        absPendingProjShrInputs γt ctx₁ main_r.projs -∗
        absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn -∗
        extraShrEval (edgesExtraShrIns edges id_m) ={E}=∗
          ∃ (ls_out : List Loan),
            ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
            shrTokBag γt L S f_out ls_out ∗
            absProjShrOutputs γt S_sym main_r.projs ∗
            absPendingProjShrOutputs γt E ctx₁ main_r.projs ∗
            absChildOutShrOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) ∗
            extraShrEval (edgesExtraShrOuts edges id_m)) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ∗
      rawShrTokBag γt rawHeld ∗
      projShrHeld) ⊢
    (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ -∗
      rawShrTokBag γt shrIn -∗
      concreteProjShr γt r projShrIn -∗
      (if isInner then remAbsShr r else iprop(emp)) -∗
      ([∗list] p ∈ outlInEdges, dagOutlEdgeShr ctx₁ edges regions absIds p.1 r) ={E}=∗
        rawShrTokBag γt shrOut ∗
        concreteProjShr γt r projShrOut ∗
        ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
        ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1)) := by
  iintro ⟨Hshr_pure, Hpool, Hraw, Hpsh⟩
  iintro %hpure Hraw_in Hpshr_in Hrem_shr Houtl_shr
  iapply (main_entry_pureShr_arm_dag hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hdom_req hreq_disj_ext
    hprojs_ret_only hprojs_ext_only houtl_in_edges houtl_out_targets hnest_targets hremShr_def hid_m
    hwaits_eq hnd_waits hcov_edges hpipe_cons hcons_perm hcons_nil hnd_cons hcov_out hcov_shr
    hcls_cov hLS_ret hLS_ext hnd_ret hnd_ext hdisj_ri hreq_le hout_sum hshr_perm_in
    hshr_perm_out hpshr_in hpshr_out hlinks_shr_in)
  iframe Hshr_pure Hpool Hraw Hpsh Hraw_in Hpshr_in Hrem_shr Houtl_shr
  ipureintro; exact hpure

private theorem main_entry_combine_dag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₁ : SemEnv Eff}
    {ctx₁ : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {edges : List (HandoffEdge GF)} {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool q_req f_out : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {Ω₁ : State}
    (hdisj_A_shr : ∀ w ∈ main_r.vals,
      ∀ e ∈ paramShrs_flat, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false)
    (hshr_wrap : ∀ (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)) (projShrHeld : IProp GF),
      (∀ ℓ, (q_req ℓ).isSome = Bool.true → main_r.containsLoanShr ℓ = Bool.true) →
      (∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none) →
      ((⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true ∧ main_r.noPureShr = Bool.false⌝ -∗
        ∀ (ls_in : List Loan),
          ⌜ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
          shrTokBag γt L S q_req ls_in -∗
          rawShrTokBag γt rawHeld -∗
          projShrHeld -∗
          absProjShrInputs γt S_sym main_r.projs -∗
          absPendingProjShrInputs γt ctx₁ main_r.projs -∗
          absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn -∗
          extraShrEval (edgesExtraShrIns edges id_m) ={E}=∗
            ∃ (ls_out : List Loan),
              ⌜ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              shrTokBag γt L S f_out ls_out ∗
              absProjShrOutputs γt S_sym main_r.projs ∗
              absPendingProjShrOutputs γt E ctx₁ main_r.projs ∗
              absChildOutShrOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) ∗
              extraShrEval (edgesExtraShrOuts edges id_m)) ∗
        shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
          (regionPoolInLs shrs_ret paramShrs_flat r) ∗
        rawShrTokBag γt rawHeld ∗
        projShrHeld) ⊢
      (⌜LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true⌝ -∗
        rawShrTokBag γt shrIn -∗
        concreteProjShr γt r projShrIn -∗
        (if isInner then remAbsShr r else iprop(emp)) -∗
        ([∗list] p ∈ outlInEdges, dagOutlEdgeShr ctx₁ edges regions absIds p.1 r) ={E}=∗
          rawShrTokBag γt shrOut ∗
          concreteProjShr γt r projShrOut ∗
          ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
          ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1)))
    (hfull_wrap : ∀ (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
        (appliedTable : List ((SlotKey × DataTy) × DataVal))
        (projShrHeld projMutHeld resHeld : IProp GF) (v_back : BackClosure Eff),
      (∀ ℓ, (q_req ℓ).isSome = Bool.true → main_r.containsLoanShr ℓ = Bool.true) →
      (∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none) →
      ((∀ (allIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
          (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF)
          (ls_in : List Loan),
          ⌜allIns.length = (main_r.allInSlotData ctx₁.edgeChildTys).length ∧
            ls_in.Nodup ∧ (∀ ℓ, (q_req ℓ).isSome = Bool.true → ℓ ∈ ls_in)⌝ -∗
          LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back allIns) Ψ -∗
          absMutLoanInputsNested γt L (regionAbsLoanMutTys main_r)
            (allIns.take main_r.numLoansMut) nestedIns -∗
          absProjMutInputs γt S_sym main_r.projs
            ((allIns.drop main_r.numLoansMut).take main_r.projLoansData.length) -∗
          absPendingProjInputs γt ctx₁ main_r.projs
            ((allIns.drop main_r.numInSlots).take main_r.pendingProjLoansData.length) -∗
          absChildOutInputs ctx₁ main_r.absId main_r.waitsOn
            (allIns.drop (main_r.numInSlots + main_r.pendingProjLoansData.length)) -∗
          absChildOutShrInputs ctx₁ main_r.absId main_r.waitsOn -∗
          projMutHeld -∗
          resHeld -∗
          extraInsEval ctx₁ main_r.absId (edgesExtraIns edges id_m)
            (appliedTable ++ (main_r.allInSlotData ctx₁.edgeChildTys).zip allIns) -∗
          extraShrEval (edgesExtraShrIns edges id_m) -∗
          shrTokBag γt L S q_req ls_in -∗
          rawShrTokBag γt rawHeld -∗
          projShrHeld -∗
          absProjShrInputs γt S_sym main_r.projs ={E}=∗
            ∃ (allOuts : List DataVal) (ls_out : List Loan),
              ⌜allOuts.length = main_r.allOutSlotData.length + (ctx₁.childTys main_r.absId).length ∧
                ls_out.Nodup ∧ (∀ ℓ, (f_out ℓ).isSome = Bool.true → ℓ ∈ ls_out)⌝ ∗
              Ψ allOuts ∗
              absMutBorrowOutputsNested γt L ctx₁ (regionAbsBorrowMutTys main_r)
                ((allOuts.take main_r.allOutSlotData.length).take main_r.numBorrowsMut) ∗
              absProjMutOutputs γt S_sym main_r.projs
                (((allOuts.take main_r.allOutSlotData.length).take main_r.numOutSlots).drop main_r.numBorrowsMut) ∗
              absPendingProjOutputs γt E ctx₁ (appliedTable ++ (main_r.allInSlotData ctx₁.edgeChildTys).zip allIns)
                main_r.projs ((allOuts.take main_r.allOutSlotData.length).drop main_r.numOutSlots) ∗
              absNestedLoanResiduals ctx₁ (regionAbsLoanMutTys main_r)
                (allIns.take main_r.numLoansMut) nestedIns ∗
              absChildOutOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) (allOuts.drop main_r.allOutSlotData.length) ∗
              absChildOutShrOutputs ctx₁ main_r.absId (ctx₁.consumers main_r.absId) ∗
              shrTokBag γt L S f_out ls_out ∗
              absProjShrOutputs γt S_sym main_r.projs ∗
              extraOutsEval ctx₁ main_r.absId (edgesExtraOuts edges id_m) (allOuts.drop main_r.allOutSlotData.length) ∗
              extraShrEval (edgesExtraShrOuts edges id_m)) ∗
        shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
          (regionPoolInLs shrs_ret paramShrs_flat r) ∗
        rawShrTokBag γt rawHeld ∗
        projShrHeld ∗
        projMutHeld ∗
        resHeld) ⊢
      (∀ (mainIns : List DataVal) (nestedIns : List (LLBC.Val × ShrList))
          (Φ_panic : IProp GF) (Ψ : List DataVal → IProp GF),
        ⌜mainIns.length = loansIn.length + projMutIn.length +
          (if isInner then remPipeLen else 0) + (outlInEdges.map Prod.snd).sum⌝ -∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic
          (normalizeBackIn (fd.mainInDataTysDagAt r) (fun ins =>
            LeanDev.ITree.ITree.bind
              (v_back (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r ins))
              fun outs => .ret (permMainDagOut fd Ω₁ id_m r ins outs)) mainIns) Ψ -∗
        absMutLoanInputsNested γt id loansIn (mainIns.take loansIn.length) nestedIns -∗
        concreteProjMut γt r projMutIn ((mainIns.drop loansIn.length).take projMutIn.length) -∗
        (if isInner then remAbs r ((mainIns.drop (loansIn.length + projMutIn.length)).take
          (if isInner then remPipeLen else 0)) else iprop(emp)) -∗
        (if isInner then remAbsShr r else iprop(emp)) -∗
        concreteChildEdgesIn (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks) r outlInEdges
          (mainIns.drop (loansIn.length + projMutIn.length + (if isInner then remPipeLen else 0))) -∗
        ([∗list] p ∈ outlInEdges, dagOutlEdgeShr ctx₁ edges regions absIds p.1 r) -∗
        rawShrTokBag γt shrIn -∗
        concreteProjShr γt r projShrIn ={E}=∗
          ∃ mainOuts : List DataVal,
            ⌜mainOuts.length = borrowsOut.length + projMutOut.length +
              (nestOutTargets.map Prod.snd).sum + (outlOutTargets.map Prod.snd).sum⌝ ∗
            Ψ mainOuts ∗
            concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take borrowsOut.length) ∗
            concreteProjMut γt r projMutOut ((mainOuts.drop borrowsOut.length).take projMutOut.length) ∗
            absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
              loansIn (mainIns.take loansIn.length) nestedIns ∗
            concreteChildEdgesOut (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds) r nestOutTargets
              ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take (nestOutTargets.map Prod.snd).sum) ∗
            ([∗list] p ∈ nestOutTargets, retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds r p.1) ∗
            concreteChildEdgesOut (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks) r outlOutTargets
              (mainOuts.drop (borrowsOut.length + projMutOut.length + (nestOutTargets.map Prod.snd).sum)) ∗
            ([∗list] p ∈ outlOutTargets, dagOutlEdgeShr ctx₁ edges regions absIds r p.1) ∗
            rawShrTokBag γt shrOut ∗
            concreteProjShr γt r projShrOut)) :
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out main_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs
          (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
          (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
          remAbsShr
          (retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds)
          (dagOutlEdgeShr ctx₁ edges regions absIds)
          r isInner
          loansIn projMutIn projShrIn remPipeLen outlInEdges
          borrowsOut projMutOut projShrOut nestOutTargets outlOutTargets
          shrIn shrOut
          (normalizeBackIn (fd.mainInDataTysDagAt r) (fun ins =>
            LeanDev.ITree.ITree.bind
              (v_back (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r ins))
              fun outs => .ret (permMainDagOut fd Ω₁ id_m r ins outs)))
          (LeanDev.ITree.Iris.pureShrM GF Eff) := by
  iintro ⟨Hentry, Hpool⟩
  icases ownAbsEntryNested_extract_qreq_dom_dag $$ Hentry with ⟨Hentry, %hdom_req_m⟩
  have hreq_disj_ext : ∀ e ∈ paramShrs_flat, e.ρ = r → q_req e.ℓ_ext = none := fun e he her => by
    cases hq : q_req e.ℓ_ext with
    | none => rfl
    | some q =>
      exfalso
      have hcon := hdom_req_m e.ℓ_ext (by simp [hq])
      dsimp only [RegionAbs.containsLoanShr] at hcon
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hcon
      rw [hdisj_A_shr w hw e he her] at hcw; cases hcw
  dsimp only [OwnAbsEntryNested]
  icases Hentry with ⟨_, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %⟨hback, _hdom_out, _hct_table, _⟩, Hraw, Hpsh, Hpm, Hres, Hinterp⟩
  dsimp only [InterpAbsNested]
  icases Hinterp with ⟨_, Hinterp⟩
  have hback' : ρ₁.getBack id_m = some v_back := by
    rw [hmain_r] at hback; exact hback
  iexists v_back
  isplitl []
  · ipureintro; exact hback'
  dsimp only [ConcreteAbsInterpDagMainG]
  isplit
  · icases BI.and_elim_l $$ Hinterp with Hshr_pure
    iapply (hshr_wrap rawHeld projShrHeld hdom_req_m hreq_disj_ext)
    iframe Hshr_pure Hpool Hraw Hpsh
  · icases BI.and_elim_r $$ Hinterp with Hfull
    iapply (hfull_wrap rawHeld appliedTable projShrHeld projMutHeld resHeld v_back hdom_req_m hreq_disj_ext)
    iframe Hfull Hpool Hraw Hpsh Hpm Hres

/-- General-DAG `main_entry_to_ConcreteAbsInterpDagMainG`: bridges `OwnAbsEntryNested` for `main_r`
    onto `ConcreteAbsInterpDagMainG`. -/
theorem main_entry_to_ConcreteAbsInterpDagMainG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ₁ : SemEnv Eff} {ctx₁ : NestedResCtx GF} {Ω₁ : State}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {edges : List (HandoffEdge GF)} {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outlLinks : RegionVar × RegionVar → List InternalLink}
    {r : RegionVar} {isInner : Bool} {fd : FunDecl} {id_p id_m : AbsId}
    {pipeLinks_r ls_mut_p ls_sym_p : List InternalLink}
    {outlInRegs outlOutRegs : List RegionVar}
    {A_out_ret_vals : List Val} {A_out_ret_projs : List AbsProj}
    {A_ext_vals : List Val} {A_ext_projs : List AbsProj}
    {waits : List AbsId} {mainEdgeOutTys : List (AbsId × List DataTy)}
    {main_r : RegionAbs}
    {muts_ret : List RetMutLeaf} {muts : List InitMutLeaf}
    {shrs_ret : List RetShrLeaf} {paramShrs_flat : List InitShrLeaf}
    {fracsAbsReq : AbsId → FracMap} {f_pool q_req f_out : FracMap}
    {loansIn : List (LLBC.Loan × Ty)} {projMutIn projShrIn : List (Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × Ty)} {projMutOut projShrOut : List (Ty × LLBC.Val)}
    {remPipeLen : Nat} {outlInEdges nestOutTargets outlOutTargets : List (RegionVar × Nat)}
    {nestInners : List RegionVar}
    {shrIn shrSymIn shrOut shrSymOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (hmain_r : main_r = mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
      A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys)
    (hpipe :
      (pipeLinks_r = ls_mut_p ++ ls_sym_p) ∧
      (∀ l ∈ ls_mut_p, ∃ ℓ τ, l = .mutLoan ℓ τ ∧
        (τ.hasBorrows = Bool.false ∨ (τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true))) ∧
      (∀ l ∈ ls_sym_p, ∃ σ τ, l = .symProj σ τ) ∧
      (∀ l ∈ pipeLinks_r, (l.dataTy r).isSome = Bool.true) ∧
      (pipeLinks_r.filterMap (InternalLink.dataTy r) = if isInner then fd.remSlotTysFor r else []) ∧
      (remPipeLen = (if isInner then (fd.remSlotTysFor r).length else 0)) ∧
      (isInner = Bool.false → pipeLinks_r = []))
    (houtl :
      (outlInEdges = outlInRegs.map fun rs => (rs, (outlLinks (rs, r)).length)) ∧
      (InternalLink.mutBeforeSymProjDag (outlInRegs.flatMap fun rs => outlLinks (rs, r)) = Bool.true) ∧
      (∀ rs ∈ outlInRegs, InternalLink.mutBeforeSymProjDag (outlLinks (rs, r)) = Bool.true) ∧
      (∀ rs ∈ outlInRegs, ∀ l ∈ outlLinks (rs, r), (l.dataTy rs).isSome = Bool.true) ∧
      ((outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap (InternalLink.dataTy rs)) =
        fd.outlInDataTysAt r) ∧
      (outlOutTargets = outlOutRegs.map fun rl => (rl, (outlLinks (r, rl)).length)) ∧
      (InternalLink.mutBeforeSymProjDag (outlOutRegs.flatMap fun rl => outlLinks (r, rl)) = Bool.true) ∧
      (∀ rl ∈ outlOutRegs, InternalLink.mutBeforeSymProjDag (outlLinks (r, rl)) = Bool.true) ∧
      (∀ rl ∈ outlOutRegs, ∀ l ∈ outlLinks (r, rl), (l.dataTy r).isSome = Bool.true) ∧
      (nestOutTargets = nestInners.map fun ρ_in => (ρ_in, (fd.dagOuterEdgeDataTysAt r ρ_in).length)) ∧
      (nestInners = fd.nestedInnerRegionsDag.filter (fun ρ_in => (fd.outerRegionsOfInnerDag ρ_in).contains r)) ∧
      (isInner = fd.nestedInnerRegionsDag.contains r))
    (hmut_slots :
      (∀ w ∈ waits, ctx₁.edgeChildTys w id_m = []) ∧
      (ctx₁.childTys id_m = []) ∧
      (∀ w ∈ A_out_ret_vals, activeBorrowMutTys w = []) ∧
      (∀ w ∈ A_ext_vals, activeLoanMutTys w = []) ∧
      (loansIn = (muts_ret.filter (·.ρ == r)).map fun m => (L m.ℓ_ret, m.τ)) ∧
      (A_out_ret_vals.flatMap activeLoanMutTys =
        (muts_ret.filter (·.ρ == r)).map fun m => (m.ℓ_ret, m.τ)) ∧
      (borrowsOut = (muts.filter (·.ρ == r)).map fun m => (m.ℓ_pl, m.τ)) ∧
      (A_ext_vals.flatMap activeBorrowMutTys =
        (muts.filter (·.ρ == r)).map fun m => (m.ℓ_ext, m.τ)) ∧
      (∀ m ∈ muts, m.ℓ_pl = L m.ℓ_ext) ∧
      (∀ p ∈ A_out_ret_projs, ∃ σ τ, p = .projLoans σ τ [r]) ∧
      (∀ p ∈ A_ext_projs, ∃ σ τ, p = .projBorrows σ τ [r]) ∧
      ((A_out_ret_projs.filterMap AbsProj.projLoansSlotData?).length = projMutIn.length) ∧
      ((A_ext_projs.filterMap AbsProj.projBorrowsSlotData?).length = projMutOut.length) ∧
      ((loansIn.map fun p => eraseTyData p.2) = fd.retTy.directMutDataTysAt r) ∧
      ((projMutIn.map fun p => giveBackDataTy [r] p.1) =
        fd.retTy.projMutDataTysAt r ++ (if isInner then fd.retTy.nestedMutInnerDataTysAtDag r else [])) ∧
      (borrowsOut.length = ((fd.params.map Prod.snd).flatMap (fun τ => τ.directMutDataTysAt r)).length) ∧
      (((fd.params.map Prod.snd).flatMap (fun τ => τ.projMutDataTysAt r)).length +
        (if isInner then ((fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag r)).length else 0) = projMutOut.length))
    (hrem_dag :
      (isInner = Bool.true → ∀ hvs, remAbs r hvs =
        iprop(remLinksResDag (GF := GF) γt L S_sym r pipeLinks_r hvs ∗
          ctx₁.remAbs id_p id_m [] ∗ extraOutsEval ctx₁ id_p (edgesExtraOuts edges id_p) [])) ∧
      (isInner = Bool.true → remAbsShr r =
        iprop(ctx₁.remAbsShr id_p id_m ∗ extraShrEval (edgesExtraShrOuts edges id_p))) ∧
      (Ω₁.findAbs? id_m = some main_r) ∧
      (isInner = Bool.true →
        ((Ω₁.findAbs? id_p).map (fun A => A.borrowsMutData.length)).getD 0 = ls_mut_p.length) ∧
      (id_m = (lookupRegionAbsId? (absIds.zip regions) r).getD 0) ∧
      (waits = (if isInner then [id_p] else []) ++
        (outlInRegs.map fun rs => (lookupRegionAbsId? (absIds.zip regions) rs).getD 0)) ∧
      (waits.Nodup) ∧
      (∀ e ∈ edges, e.consId = id_m → e.prodId ∈ waits) ∧
      (isInner = Bool.true → ∀ e ∈ edges, e.prodId = id_p → e.consId = id_m) ∧
      ((ctx₁.consumers id_m).Perm
        ((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
         (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0))) ∧
      (∀ cid ∈ ctx₁.consumers id_m, ctx₁.edgeChildTys id_m cid = []) ∧
      (((nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ++
         (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)).Nodup) ∧
      (∀ p ∈ edgesExtraOuts edges id_m,
        p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
        p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)) ∧
      (∀ p ∈ edgesExtraShrOuts edges id_m,
        p.1 ∈ (nestInners.map fun ρ_in => (lookupRegionAbsId? (pipeIds.zip nestedInner) ρ_in).getD 0) ∨
        p.1 ∈ (outlOutRegs.map fun r_long => (lookupRegionAbsId? (absIds.zip regions) r_long).getD 0)))
    (hshr_pure :
      (∀ w ∈ main_r.vals,
        ∀ ℓ, w.containsLoanShr ℓ = Bool.true → ℓ ∈ regionPoolInLs shrs_ret paramShrs_flat r) ∧
      (∀ w ∈ main_r.vals,
        ∀ e ∈ paramShrs_flat, e.ρ = r → w.containsLoanShr e.ℓ_ext = Bool.false) ∧
      (∀ e ∈ shrs_ret, e.ℓ_pl = L e.ℓ_ret ∧ S e.ℓ_ret = some (e.u_pl, e.hv)) ∧
      (∀ e ∈ paramShrs_flat, L e.ℓ_ext = e.ℓ_pl ∧ S e.ℓ_ext = some (e.u_pl, e.hv)) ∧
      ((shrs_ret.map RetShrLeaf.ℓ_ret).Nodup) ∧
      ((paramShrs_flat.map InitShrLeaf.ℓ_ext).Nodup) ∧
      (∀ e_r ∈ shrs_ret, ∀ e_i ∈ paramShrs_flat, e_r.ℓ_ret ≠ e_i.ℓ_ext) ∧
      (∀ ℓ, optQpLe (q_req ℓ)
        (((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m).add
          (retShrFold (shrs_ret.filter (·.ρ == r)))) ℓ)) ∧
      (∀ e ∈ paramShrs_flat, e.ρ = r →
        optQpAdd ((regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m) e.ℓ_ext) (f_out e.ℓ_ext) =
          some e.q.toShrFrac) ∧
      (shrIn.Perm
        ((shrs_ret.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymIn)) ∧
      (shrOut.Perm
        ((paramShrs_flat.filter (·.ρ == r)).map (fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ++ shrSymOut)))
    (hresBor_out : ∀ m ∈ muts, ∀ v shr, ctx₁.resBor m.ℓ_ext v shr ⊢ resBor m.ℓ_pl v shr)
    (hresLoan_out : ∀ m ∈ muts_ret, ∀ v shr hv₁ hv₂, ctx₁.resLoan m.ℓ_ret v shr hv₁ ⊢ resLoan (L m.ℓ_ret) v shr hv₂)
    (hpmut_in : ∀ pmut : List DataVal, pmut.length = projMutIn.length →
      concreteProjMut (GF := GF) γt r projMutIn pmut ⊢ absProjMutInputs γt S_sym A_out_ret_projs pmut)
    (hpmut_out : ∀ pout : List DataVal, pout.length = projMutOut.length →
      absProjMutOutputs (GF := GF) γt S_sym A_ext_projs pout ⊢ concreteProjMut γt r projMutOut pout)
    (hpshr_in : rawShrTokBag (GF := GF) γt shrSymIn ∗ concreteProjShr γt r projShrIn ⊢
      absProjShrInputs γt S_sym A_out_ret_projs)
    (hpshr_out : absProjShrOutputs (GF := GF) γt S_sym A_ext_projs ⊢
      rawShrTokBag γt shrSymOut ∗ concreteProjShr γt r projShrOut)
    (hlinks_shr_in : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true →
      ⊢ absProjShrInputs (GF := GF) γt S_sym (ls_sym_p.flatMap (InternalLink.mainProjs r)) ∗
        absProjShrInputs (GF := GF) γt S_sym
          (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).flatMap (InternalLink.mainProjs rs))) :
    OwnAbsEntryNested (GF := GF) γt E L S S_sym ρ₁ ctx₁ q_req f_out main_r
        (edgesExtraOuts edges id_m) (edgesExtraIns edges id_m)
        (edgesExtraShrOuts edges id_m) (edgesExtraShrIns edges id_m) ∗
      shrTokBag γt L S (regionPoolInFrac shrs_ret paramShrs_flat fracsAbsReq f_pool r id_m)
        (regionPoolInLs shrs_ret paramShrs_flat r) ⊢
      ∃ v_back : BackClosure Eff, ⌜ρ₁.getBack id_m = some v_back⌝ ∗
        ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs
          (retOuterChildEdge ctx₁ edges regions nestedInner absIds pipeIds)
          (dagOutlEdge γt L S_sym ctx₁ edges regions absIds outlLinks)
          remAbsShr
          (retOuterChildEdgeShr ctx₁ edges regions nestedInner absIds pipeIds)
          (dagOutlEdgeShr ctx₁ edges regions absIds)
          r isInner
          loansIn projMutIn projShrIn remPipeLen outlInEdges
          borrowsOut projMutOut projShrOut nestOutTargets outlOutTargets
          shrIn shrOut
          (normalizeBackIn (fd.mainInDataTysDagAt r) (fun ins =>
            LeanDev.ITree.ITree.bind
              (v_back (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r ins))
              fun outs => .ret (permMainDagOut fd Ω₁ id_m r ins outs)))
          (LeanDev.ITree.Iris.pureShrM GF Eff) := by
  obtain ⟨hpipe_links_eq, hpipe_mut_l, hpipe_sym_l, hpipe_valid, hpipe_tys_eq, hpipe_rem_len, hpipe_not_inner⟩ := hpipe
  obtain ⟨houtl_in_edges, houtl_in_flat_ord, houtl_in_ord, houtl_in_valid, _houtl_in_tys,
    houtl_out_targets, houtl_out_flat_ord, houtl_out_ord, houtl_out_valid,
    hnest_targets, hnest_inners_eq, hinner_eq⟩ := houtl
  obtain ⟨hwait_nil, hmain_child_nil, hA_out_noBor, hA_ext_noLoan, hloans_mut, hA_mut_out,
    hbor_mut, hA_mut_ext, hL_mut, hprojs_ret_only, hprojs_ext_only, hret_proj_len, hext_proj_len,
    hloans_tys, hpmut_tys, hnD_out, hnP_out⟩ := hmut_slots
  obtain ⟨hrem_def, hremShr_def, hfind_m, hfind_p, hid_m, hwaits_eq, hnd_waits, hcov_edges,
    hpipe_cons, hcons_perm, hcons_nil, hnd_cons, hcov_out, hcov_shr⟩ := hrem_dag
  obtain ⟨hcls_cov, hdisj_A_shr, hLS_ret, hLS_ext, hnd_ret, hnd_ext, hdisj_ri, hreq_le, hout_sum,
    hshr_perm_in, hshr_perm_out⟩ := hshr_pure
  exact main_entry_combine_dag hmain_r hdisj_A_shr
    (fun rawHeld projShrHeld hdom_req hreq_disj_ext =>
      main_entry_pureShr_wrap_dag hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l
        hdom_req hreq_disj_ext hprojs_ret_only hprojs_ext_only houtl_in_edges houtl_out_targets
        hnest_targets hremShr_def hid_m hwaits_eq hnd_waits hcov_edges hpipe_cons hcons_perm
        hcons_nil hnd_cons hcov_out hcov_shr hcls_cov hLS_ret hLS_ext hnd_ret hnd_ext hdisj_ri
        hreq_le hout_sum hshr_perm_in hshr_perm_out hpshr_in hpshr_out hlinks_shr_in
        (rawHeld := rawHeld) (projShrHeld := projShrHeld) (E := E))
    (fun rawHeld appliedTable projShrHeld projMutHeld resHeld v_back hdom_req hreq_disj_ext => by
      iintro ⟨Hfull, Hpool, Hraw, Hpsh, Hpm, Hres⟩
      iintro %mainIns %nestedIns %Φ_panic %Ψ %hlen_in Hwp_norm Hloans_in Hpmut_in Hrem Hrem_shr Houtl_in Houtl_shr Hraw_in Hpshr_in
      icases (main_entry_extract_in_dag hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid
          hpipe_tys_eq hpipe_rem_len hpipe_not_inner houtl_in_edges houtl_in_flat_ord houtl_in_ord
          houtl_in_valid _houtl_in_tys hinner_eq hloans_tys hpmut_tys hrem_def mainIns nestedIns hlen_in)
        $$ [Hloans_in Hpmut_in Hrem Houtl_in] with
        ⟨Hloans_in', Hpmut_in', %nis_pipe, %nis_outl, Hpipe_mut, Hpipe_pmut, Hpipe_pshr, Hbase_pipe, Hbase_outl,
          Houtl_mut, Houtl_pmut, Houtl_pshr, %hfa_in_all⟩
      · iframe Hloans_in Hpmut_in Hrem Houtl_in
      imod (main_entry_run_dag (E := E) (f_out := f_out)
          (rawHeld := rawHeld) (appliedTable := appliedTable)
          (projShrHeld := projShrHeld) (projMutHeld := projMutHeld) (resHeld := resHeld) (v_back := v_back)
          hmain_r hdom_req hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_valid
          hpipe_tys_eq hpipe_rem_len hpipe_not_inner hinner_eq hloans_mut hA_ext_noLoan hA_mut_out
          hloans_tys hpmut_tys (hmain_r ▸ hfind_m) hfind_p hprojs_ret_only hprojs_ext_only
          hret_proj_len hpmut_in hremShr_def houtl_in_edges houtl_in_ord houtl_in_valid
          hid_m hwaits_eq hnd_waits hwait_nil hcov_edges hpipe_cons hcls_cov hLS_ret hnd_ret hnd_ext
          hdisj_ri hreq_le hshr_perm_in hpshr_in mainIns nestedIns nis_pipe nis_outl Φ_panic Ψ hlen_in hfa_in_all)
        $$ [Hfull Hpool Hraw Hpsh Hpm Hres Hwp_norm Hloans_in' Hpmut_in'
          Hpipe_mut Hpipe_pmut Hpipe_pshr Hbase_pipe Hbase_outl Houtl_mut Houtl_pmut
          Houtl_pshr Hrem_shr Houtl_shr Hraw_in Hpshr_in] with
        ⟨%outVals, %ls_out, %⟨hallOut_eq, hls_out, hcov_out_f, hloans_ret_len, hnested_len, htake_perm_loans⟩,
          HΨ, Hbm, Hpout, Hres_out, Hch_out, Hch_shr_out, Hshr_out, Hpso, Hex_out, Hex_shr_out, Hrem_shr_pool⟩
      · iframe Hfull Hpool Hraw Hpsh Hpm Hres Hwp_norm Hloans_in' Hpmut_in'
          Hpipe_mut Hpipe_pmut Hpipe_pshr Hbase_pipe Hbase_outl Houtl_mut Houtl_pmut
          Houtl_pshr Hrem_shr Houtl_shr Hraw_in Hpshr_in
      · imodintro
        have hallOut_eq' : outVals.length = (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
            A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys).allOutSlotData.length +
          (ctx₁.childTys id_m).length := by rw [hmain_r] at hallOut_eq; exact hallOut_eq
        have htake_perm_loans' : (permMainDagIn fd Ω₁ (if isInner then some id_p else none) id_m r mainIns).take
            (mkDagMainRegionAbs outlLinks r id_m pipeLinks_r outlInRegs outlOutRegs
              A_out_ret_vals A_out_ret_projs A_ext_vals A_ext_projs waits mainEdgeOutTys).numLoansMut =
          mainIns.take loansIn.length ++
            ((mainIns.drop (loansIn.length + projMutIn.length)).take remPipeLen).take ls_mut_p.length ++
            (mainIns.drop (loansIn.length + projMutIn.length + remPipeLen)).take
              (outlInRegs.flatMap fun rs => (outlLinks (rs, r)).filterMap linkMutSlot?).length := by
          rw [hmain_r] at htake_perm_loans; exact htake_perm_loans
        obtain ⟨hlen_outVals, hperm1, hperm21, hperm221, hperm4⟩ :=
          main_entry_full_out_perm_dag hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l hpipe_rem_len
            houtl_out_valid hinner_eq hA_out_noBor hA_mut_ext hloans_tys hpmut_tys hbor_mut
            (hmain_r ▸ hfind_m) hmain_child_nil hnD_out hnP_out hprojs_ret_only hprojs_ext_only
            hext_proj_len hnest_targets hnest_inners_eq hlen_in hallOut_eq'
        have hmain_id : main_r.absId = id_m := by rw [hmain_r]; rfl
        have hdrop_all_o : outVals.drop main_r.allOutSlotData.length = [] := by
          apply List.drop_of_length_le; rw [hmain_r, hallOut_eq', hmain_child_nil]; simp
        have hchild_nil_eq : outVals.length = main_r.allOutSlotData.length := by
          rw [hmain_r, hallOut_eq', hmain_child_nil]; simp
        have h1a := main_entry_full_out_bm_only_dag (γt := γt)
          (mainOuts := permMainDagOut fd Ω₁ id_m r mainIns outVals)
          hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l
          hA_out_noBor hA_mut_ext hbor_mut hL_mut hresBor_out hmain_child_nil hallOut_eq' hlen_outVals hperm21
        have h1b := main_entry_full_out_proj_only_dag (γt := γt)
          (mainOuts := permMainDagOut fd Ω₁ id_m r mainIns outVals)
          hmain_r hpipe_links_eq hpipe_mut_l hpipe_sym_l
          houtl_out_valid hA_out_noBor hA_mut_ext hbor_mut hchild_nil_eq hnP_out hprojs_ret_only
          hext_proj_len hpmut_out hlen_outVals hperm221
        have h2 := main_entry_full_out_res_inst_dag (γt := γt) (resBor := resBor)
          (nis_pipe := nis_pipe) (nis_outl := nis_outl)
          hmain_r hreq_disj_ext hpipe_links_eq hpipe_mut_l hpipe_sym_l
          hA_ext_noLoan hA_mut_out hloans_mut hresLoan_out hLS_ext hnd_ret hnd_ext hdisj_ri hout_sum
          hpshr_out hls_out hcov_out_f hloans_ret_len hnested_len htake_perm_loans'
        have h3 := main_entry_full_out_tail_dag (hlc := hlc) (γt := γt) (L := L) (S_sym := S_sym)
          (loansIn := loansIn) (projShrOut := projShrOut)
          (resBor := resBor) (resLoan := resLoan) (mainIns := mainIns) (nestedIns := nestedIns) (Ψ := Ψ)
          (mainOuts := permMainDagOut fd Ω₁ id_m r mainIns outVals)
          houtl_out_flat_ord houtl_out_ord houtl_out_valid
          hnP_out hid_m hnest_targets houtl_out_targets hcons_perm hcons_nil hnd_cons hcov_out hcov_shr
          hshr_perm_out hlen_outVals hperm1 hperm4
        rw [hdrop_all_o, hmain_id]
        ihave ⟨Hbm_c, Hbm_outl⟩ :
            concreteAbsMutOutputsDag γt resBor borrowsOut ((permMainDagOut fd Ω₁ id_m r mainIns outVals).take borrowsOut.length) ∗
            absMutBorrowOutputsNested γt L ctx₁ (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?)
              ((outVals.drop borrowsOut.length).take (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length)
            $$ [Hbm]
        · iapply h1a; iexact Hbm
        ihave ⟨Hpout_c, Hpout_outl⟩ :
            concreteProjMut γt r projMutOut (((permMainDagOut fd Ω₁ id_m r mainIns outVals).drop borrowsOut.length).take projMutOut.length) ∗
            absProjMutOutputs γt S_sym (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))
              (outVals.drop (borrowsOut.length + (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).filterMap linkMutSlot?).length + projMutOut.length))
            $$ [Hpout]
        · iapply h1b; iexact Hpout
        ihave ⟨Hres_c, Hraw_param, Hraw_sym_out, Hpshr_out', Hpso_outl⟩ :
            absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
              loansIn (mainIns.take loansIn.length) nestedIns ∗
            rawShrTokBag γt ((paramShrs_flat.filter (·.ρ == r)).map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ∗
            rawShrTokBag γt shrSymOut ∗
            concreteProjShr γt r projShrOut ∗
            absProjShrOutputs γt S_sym (outlOutRegs.flatMap fun rl => (outlLinks (r, rl)).flatMap (InternalLink.pipeProjs r))
            $$ [Hres_out Hrem_shr_pool Hshr_out Hpso]
        · iapply h2; iframe Hres_out Hrem_shr_pool Hshr_out Hpso
        iapply h3
        iframe HΨ Hbm_c Hpout_c Hres_c Hraw_param Hraw_sym_out Hpshr_out'
          Hch_out Hch_shr_out Hex_out Hex_shr_out Hbm_outl Hpout_outl Hpso_outl)


end DagMainExtract

end LeanDev.LLBCSharp.IrisWP
