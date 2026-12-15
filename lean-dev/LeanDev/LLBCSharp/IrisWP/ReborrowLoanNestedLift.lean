import LeanDev.LLBCSharp.IrisWP.ReborrowNestedLift
import LeanDev.LLBCSharp.IrisWP.StateRelReborrowLoan

/-!
# Stage 1b Nested Lifting of Shared-Loan Reborrowing (`ReborrowLoanNestedLift`)

Companion module lifting `rblg_abs_node`, `rblg_node_update`, and
`StateRelITree.reborrowSharedLoan` soundness directly onto `OwnStateNestedBaseFrameAt`
and `NestedReorgBaseWF`:
1. `rblg_abs_node_nested`
2. `rblg_node_update_nested`
3. `stateRel_reborrowLoan_nested_sound`
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: Nested Abstraction-Node Update (`rblg_abs_node_nested` & `rblg_node_update_nested`) -/

private theorem val_containsTopBorrowShrRes_of_update {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (heq : w.containsTopBorrowShrRes ℓ = u.containsTopBorrowShrRes ℓ) :
    v_r'.containsTopBorrowShrRes ℓ = v_r.containsTopBorrowShrRes ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | loanShr _ z =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', _, rfl⟩; rfl
  | left z _ ih | right z _ ih | borrowMut _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsTopBorrowShrRes] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsTopBorrowShrRes, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsTopBorrowShrRes, ih₁ hvl hup]

section NestedLoanNodeUpdate

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem rblg_abs_node_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {ctx : NestedResCtx GF} {FR FO : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {ℓ₀ ℓ₁ : Loan} (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀)
    (hSℓ : S ℓ₁ = S ℓ₀) {Ω Ω' Ω_s : State} {h : Hole} {v v_k v_f : Val} {a₀ : PL.Addr}
    {u_s : LLBC.Val} {hv_s : DataVal}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hm_k : ValMatchesLLBCShr L S ρ.vars v_k u_s hv_s S_sym)
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some (.loanShr ℓ₀ v))
    (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω'.containsLoanShr ℓ₀) (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₁v : ℓ₁ ∉ v.allLoansShr)
    (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd) (hℓ₁sp : ℓ₁ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hmoved : ∀ ℓ ∈ v_k.allLoansShr, ¬ Ω'.containsLoanShr ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx FR FO Ω.abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      ∃ FR', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ B ∈ Ω'.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₁ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
                FR' B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR' B.absId ℓ₁ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B₀.absId ℓ' else none) v_k)))))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR' FO Ω'.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  subst hΩ'; subst hBid
  obtain ⟨hlm_v, hbm_v, -, -, hlm_f, hbm_f, -, -, -⟩ := SharedReborrowVal.noMut hpart
  have hty := (SharedReborrowVal.ty_eq hpart).2
  obtain ⟨-, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hk_v : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hk_loans
  have hf_v : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hf_loans
  have hdisj := srv_loans_disjoint hpart hnd_v hnd_sp hdisj_sp
  have hcover := srv_loans_cover hpart
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₁ v_f)
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by simp [activeLoanMutTys, hlm_v, hlm_f]))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by simp [activeBorrowMutTys, hbm_v, hbm_f])
        (by simp [Val.ty, hty]))
  have hbshr : ∀ ℓ, B'.containsTopBorrowShrRes ℓ = B.containsTopBorrowShrRes ℓ := fun ℓ =>
    list_set_any_eq _ hidx (val_containsTopBorrowShrRes_of_update hvl hvu rfl)
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hB'₁ : B'.containsLoanShr ℓ₁ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr])⟩
  have hB₀ : B.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr])⟩
  have hkeep : ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ → ℓ ∉ v_k.allLoansShr →
      B'.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h0 hk
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    by_cases hji : j = idx
    · subst hji
      rw [hidx] at hj; cases hj
      refine List.any_eq_true.mpr ⟨v_r', hmem_set, ?_⟩
      cases hw : (Val.loanShr ℓ₀ v).containsLoanShr ℓ with
      | false => exact val_containsLoanShr_update_keep hvl hvu hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h0
        · rcases hcover ℓ hw with hk' | hf'
          · exact absurd (Val.mem_allLoansShr_iff.mpr hk') hk
          · exact rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr, hf'])
    · refine List.any_eq_true.mpr ⟨z, List.mem_of_getElem? (i := j) ?_, hzc⟩
      simp only [B', List.getElem?_set_ne (Ne.symm hji)]; exact hj
  have hsub' : ∀ ℓ, B'.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ → ℓ ∉ splits.map Prod.snd →
      B.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h1 hns
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
    · exact List.any_eq_true.mpr ⟨z, hz, hzc⟩
    · rw [hz_eq] at hzc
      refine List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, ?_⟩
      cases hw : (Val.loanShr ℓ₁ v_f).containsLoanShr ℓ with
      | false =>
        have hback : v_r'.update (holeToValHole h) (.loanShr ℓ₀ v) = some v_r := by
          rw [Val.update_idem hvu]; exact Val.update_self_of_lookup hvl
        exact val_containsLoanShr_update_keep hlk'' hback hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h1
        · exact rbl_val_cls_of_lookup hvl (by
            simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp ((hf_v ℓ hw).resolve_right hns)])
  have hB'mem : B' ∈ (Ω.updateAbsVals B.absId (B.vals.set idx v_r')).abs := by
    simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B']⟩
  have hk_notB' : ∀ ℓ ∈ v_k.allLoansShr, B'.containsLoanShr ℓ = Bool.false := fun ℓ hk => by
    cases hc : B'.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd (.inr ⟨B', hB'mem, hc⟩) (hmoved ℓ hk)
  obtain ⟨hskf, hskk⟩ := SharedReborrowVal.shrSkel hpart hnd_sp hdisj_sp
  have hnb_k := (SharedReborrowVal.noBorrowMutVal hpart).2.1
  have hk_nd : v_k.allLoansShr.Nodup := (srv_images_nodup hpart hnd_v hnd_sp hdisj_sp).1
  have hℓ₀k : ℓ₀ ∉ v_k.allLoansShr := fun hm => (hk_v ℓ₀ (Val.mem_allLoansShr_iff.mp hm)).elim hℓ₀v hℓ₀sp
  have hℓ₁k : ℓ₁ ∉ v_k.allLoansShr := fun hm => (hk_v ℓ₁ (Val.mem_allLoansShr_iff.mp hm)).elim hℓ₁v hℓ₁sp
  have hrel_nodes : ∀ ℓ p, valShrNodes v_k ℓ p → NestedShrTriple B.vals ℓ₀ p (splitRen splits ℓ) :=
    fun ℓ p hn =>
    ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ (.inl ⟨rfl, hskk.1 ℓ p hn⟩)⟩
  iintro ⟨#Haddr, Habs⟩
  icases (OwnAbsListNested.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntryNested.extract_dom $$ HB with ⟨HB, %⟨hdomq, _⟩⟩
  icases OwnAbsEntryNested.extract_static $$ HB with ⟨HB, %hstatB⟩
  icases OwnAbsEntryNested.addrAgree $$ HB with ⟨#Hag, HB⟩
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L) (S := S) (R := NestedShrTriple B.vals)
      hS₀) $$ [Hag Haddr]
  · iframe Hag Haddr
  ihave #HN := (NodesAddrAgree.transfer (GF := GF) (L := L) (L' := L) (a := a₀) (u := u_s)
      (N := fun ℓ p => NestedShrTriple B.vals ℓ₀ p ℓ) (N' := valShrNodes v_k)
      fun ℓ' p h => ⟨splitRen splits ℓ', hrel_nodes ℓ' p h, (rblg_L_origSplit hLs ℓ').symm⟩) $$ HN0
  have hq₁ : FR B.absId ℓ₁ = none := by
    cases hq : FR B.absId ℓ₁ with
    | none => rfl
    | some _ =>
      exact absurd (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr (hdomq ℓ₁ (by simp [hq]))⟩) hfr₁
  let M_map : FracMap := fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B.absId ℓ' else none
  let qr' : FracMap := fun ℓ => if ℓ = ℓ₁ then optQpAdd (FR B.absId ℓ₀) (nfracToOpt (embedLoans M_map v_k))
    else if ℓ = ℓ₀ ∨ ℓ ∈ v_k.allLoansShr then none else FR B.absId ℓ
  have hlshr' : ∀ ℓ, (qr' ℓ).isSome = Bool.true → B'.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h1 : ℓ = ℓ₁
    · subst h1; exact hB'₁
    · by_cases h0k : ℓ = ℓ₀ ∨ ℓ ∈ v_k.allLoansShr
      · simp [qr', h1, h0k] at hs
      · simp only [qr', h1, h0k, ↓reduceIte] at hs
        exact hkeep ℓ (hdomq ℓ hs) (fun h => h0k (.inl h)) (fun h => h0k (.inr h))
  ihave Hconv := rblg_abs_conv (GF := GF) (γt := γt) (E := M) (ρ := ρ.vars) hne hLℓ hSℓ hS₀ hnb_k hm_k hk_nd hℓ₀k hℓ₁k
    (g := FR B.absId) (g' := qr') (M := M_map) (fun ℓ => rfl) (by simp [qr'])
    (by simp [qr', Ne.symm hne]) hq₁ (fun ℓ hk => by
      have h1 : ℓ ≠ ℓ₁ := fun he => hℓ₁k (he ▸ hk)
      simp [qr', h1, hk])
    (fun ℓ h0 h1 hk => by simp [qr', h0, h1, hk]) $$ [Haddr HN]
  · iframe Haddr HN
  have hvr_ne1 : ∀ ℓ, v_r.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    subst he
    exact hfr₁ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
      (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
  have hvf_ne1 : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    subst he; exact (hf_v ℓ hc).elim hℓ₁v hℓ₁sp
  have hvr_nsp : ∀ ℓ, v_r.containsLoanShr ℓ = Bool.true → ℓ ∉ splits.map Prod.snd := fun ℓ hc hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact hfr_sp p hp (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
      (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
  have hren : ShrSkelLeR (fun x => if x = ℓ₁ then ℓ₀ else splitRen splits x) v_r' v_r := by
    refine ShrSkelLeR.of_update (fun ℓ hc => by
        simp [hvr_ne1 ℓ hc, origSplit_eq_self_of_not_mem (hvr_nsp ℓ hc)]) hvl hvu
      ⟨fun ℓ p hn => ?_, fun ℓs p ℓ hT => ?_⟩
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · simp only [↓reduceIte]; exact .inl ⟨rfl, rfl⟩
      · simp only [hvf_ne1 ℓ (valShrNodes_containsLoanShr hn), ↓reduceIte]
        exact .inr (hskf.1 ℓ p hn)
    · rcases hT with ⟨rfl, hn⟩ | hT
      · simp only [↓reduceIte, hvf_ne1 ℓ (valShrNodes_containsLoanShr hn)]
        exact .inl ⟨rfl, hskf.1 ℓ p hn⟩
      · obtain ⟨h1, h2⟩ := valShrTriples_containsLoanShr hT
        simp only [hvf_ne1 ℓs h1, hvf_ne1 ℓ h2, ↓reduceIte]
        exact .inr (hskf.2 ℓs p ℓ hT)
  have hLr : ∀ x, L (if x = ℓ₁ then ℓ₀ else splitRen splits x) = L x := fun x => by
    by_cases hx : x = ℓ₁
    · simp [hx, hLℓ]
    · simp only [hx, ↓reduceIte]; exact rblg_L_origSplit hLs x
  have hSr : ∀ x, S (if x = ℓ₁ then ℓ₀ else splitRen splits x) = S x := fun x => by
    by_cases hx : x = ℓ₁
    · simp [hx, hSℓ]
    · simp only [hx, ↓reduceIte]; exact rblg_L_origSplit hSs x
  ihave HB' := (OwnAbsEntryNested.precompose_req (A := B) (A' := B') (q_req' := qr') rfl hmut hbor hbshr hlshr'
    rfl rfl
    (htrip := fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
      · exact ⟨ℓs, ℓ, ⟨z, hz, hT⟩, rfl, rfl, rfl⟩
      · rw [hz_eq] at hT
        exact ⟨_, _, ⟨v_r, List.mem_of_getElem? hidx, hren.2 ℓs p ℓ hT⟩,
          (hLr ℓs).symm, (hLr ℓ).symm, (hSr ℓs).symm⟩)
    (hstatic := fun hs => by
      refine ⟨staticWF_set_loanShr_of_srv hidx hvl hvu (fun hp => by
          have ⟨ho, _, hf⟩ := hpart.isStaticShrPayload_of_isStaticShrPayload hp
          exact ⟨fun h => (ho h).2, hf⟩) (hstatB hs).1, fun hq ℓ => ?_⟩
      have hMr : embedLoans M_map v_k = 0 :=
        embedLoans_eq_zero fun ℓ' _ => by
          dsimp only [M_map]
          split
          · exact hq ℓ'
          · rfl
      dsimp only [qr']
      split
      · simp [hq ℓ₀, hMr, optQpAdd]
      · split
        · rfl
        · exact hq ℓ))
    $$ Hconv HB
  iexists (fun a => if a == B.absId then qr' else FR a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC]
    · intro C hC ℓ hcl
      simp only [State.updateAbsVals, List.mem_map] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      by_cases hCB : C₀.absId = B.absId
      · have hC₀B : C₀ = B := abs_eq_of_nodup_absId hnd hC₀ hB hCB
        subst hC₀B
        simp only [beq_self_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, ?_⟩
        by_cases h1 : ℓ = ℓ₁
        · subst h1; exact .inr ⟨rfl, hB₀, hdomq, by simp [qr', M_map]⟩
        · have h0 : ℓ ≠ ℓ₀ := by
            rintro rfl
            exact hno₀ (.inr ⟨B', hB'mem, hcl⟩)
          have hk : ℓ ∉ v_k.allLoansShr := fun hk => by rw [hk_notB' ℓ hk] at hcl; cases hcl
          refine .inl ⟨h1, ?_, by simp [qr', h0, h1, hk]⟩
          by_cases hs : ℓ ∈ splits.map Prod.snd
          · exact .inr hs
          · exact .inl (hsub' ℓ hcl h1 hs)
      · simp only [beq_false_of_ne hCB, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, .inl ⟨fun he => ?_, .inl hcl, rfl⟩⟩
        exact hfr₁ (he ▸ .inr ⟨C₀, hC₀, RegionAbs.containsLoan_of_containsLoanShr hcl⟩)
  isplitl []
  · iapply (TriplesAddrAgree.mono (R := NestedShrTriple B.vals) fun ℓs p ℓ hT =>
      ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ hT⟩) $$ Hag
  · simp only [State.updateAbsVals]
    iapply (OwnAbsListNested.updateAbsVals (vals' := B.vals.set idx v_r') hnd hB).2
    isplitl [HB']; · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
    iapply (OwnAbsListNested.congr_fracs (fun C hC => ?_) fun _ _ => rfl) $$ Hrest
    have hne_C : C.absId ≠ B.absId := by simpa using (List.mem_filter.mp hC).2
    simp [hne_C]

theorem rblg_node_update_nested {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {FR FO : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {ℓ₀ ℓ₁ : Loan}
    (hne : ℓ₁ ≠ ℓ₀) (hLℓ : L ℓ₁ = L ℓ₀) (hSℓ : S ℓ₁ = S ℓ₀)
    {Ω Ω₁ Ω_s : State} {h : Hole} {v v_k v_f : Val} {u_s : LLBC.Val} {hv_s : DataVal} {a₀ : PL.Addr}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hbound : SrvBound ρ.vars v_f hv_s) (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hm_k : ValMatchesLLBCShr L S ρ.vars v_k u_s hv_s S_sym)
    (hlook : Ω.lookup h = some (.loanShr ℓ₀ v)) (hupd : Ω.update h (.loanShr ℓ₁ v_f) = some Ω₁)
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hfr₁ : ¬ Ω.containsLoan ℓ₁)
    (hno₀ : ¬ Ω₁.containsLoanShr ℓ₀) (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₁v : ℓ₁ ∉ v.allLoansShr)
    (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd) (hℓ₁sp : ℓ₁ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hu : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω) (Gk : FracMap)
    (hGk_sp : ∀ ℓ, ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd → Gk ℓ = none)
    (hGk_e : ∀ ℓ ∈ v_k.allLoansShr, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
      (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) → foldEnvFrac Ω.env LE ℓ = Gk ℓ) :
    (L ℓ₀ ↦addr a₀) ∗
      ([∗map] id ↦ w ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE LE id w) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx FR FO Ω.abs extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf -∗
    LLBC.Iris.LUpd γt M iprop(
      ∃ LE₁ FR₁, ⌜Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ ℓ, (∃ id w, Ω₁ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
            (ℓ ≠ ℓ₁ ∧ ℓ ∉ splits.map Prod.snd ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE ℓ) ∨
            (ℓ = ℓ₁ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ₀ = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ₁ =
                optQpAdd (foldEnvFrac Ω.env LE ℓ₀) (nfracToOpt (embedLoans Gk v_k))) ∨
            (ℓ ∈ splits.map Prod.snd ∧
              (∃ id w, Ω id = some w ∧ w.containsLoanShr (splitRen splits ℓ) = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))) ∧
          (∀ B ∈ Ω₁.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₁ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
                FR₁ B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₁ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR₁ B.absId ℓ₁ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_k.allLoansShr then FR B₀.absId ℓ' else none) v_k))))) ∧
          (h.insideAbs = Bool.false → ∃ id_r v_r' vh, Ω₁ id_r = some v_r' ∧
            v_r'.lookup vh = some (.loanShr ℓ₁ v_f) ∧ FR₁ = FR ∧
            ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true →
              LE₁ id_r ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        ([∗map] id ↦ w ∈ Ω₁.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap FE LE₁ id w) ∗
        OwnAbsListNested γt M L S S_sym ρ ctx FR₁ FO Ω₁.abs extraOutsOf extraInOf
          extraShrOutsOf extraShrInOf) := by
  have huniq : h.UniqueAbsIn Ω := State.AllUniqueAbs.uniqueAbsIn hnd h
  obtain ⟨hsp_char, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hf_v : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hf_loans
  have hk_v : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd :=
    hk_loans
  have hdisj := srv_loans_disjoint hpart hnd_v hnd_sp hdisj_sp
  have hfr : ∀ ℓ, Ω.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfr₁ (he ▸ h)
  have hfr_sp' : ∀ ℓ, ℓ ∈ splits.map Prod.snd → ¬ Ω.containsLoan ℓ := fun ℓ hm hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hfr_sp p hp hc
  have hsrc : ∀ ℓ, ℓ ∈ splits.map Prod.snd → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    rw [show splitRen splits p.2 = p.1 from origSplit_eq_of_mem hnd_sp hp]; exact (hsp_char p hp).1
  have hren_v : ∀ ℓ, ℓ ∈ v.allLoansShr → splitRen splits ℓ = ℓ := fun ℓ hm =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
  have hvf₁ : v_f.containsLoanShr ℓ₁ = Bool.false := by
    cases hc : v_f.containsLoanShr ℓ₁
    · rfl
    · exact False.elim ((hf_v ℓ₁ hc).elim hℓ₁v hℓ₁sp)
  have hpos : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hz_vf : ∀ ℓ, ℓ ≠ ℓ₁ → v_f.containsLoanShr ℓ = Bool.false → (Val.loanShr ℓ₁ v_f).countLoanShr ℓ = 0 :=
    fun ℓ hne1 hnf => by
      have : ¬ 1 ≤ v_f.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
      simp only [Val.countLoanShr, beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hmoved : ∀ ℓ ∈ v.allLoansShr, v_f.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnf => rblg_zero_of_update (hu ℓ) hlook hupd huniq (hpos ℓ hm)
      (hz_vf ℓ (fun he => hℓ₁v (he ▸ hm)) hnf)
  have hmoved_sp : ∀ ℓ ∈ splits.map Prod.snd, v_f.containsLoanShr ℓ = Bool.false →
      ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm hnf => by
    have hz : IsZeroOf (Val.countLoanShr ℓ) Ω := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfr_sp' ℓ hm (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hz hlook
      hupd huniq ?_)
    rw [hz_vf ℓ (fun he => hℓ₁sp (he ▸ hm)) hnf]; exact Nat.zero_le _
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id_r, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ₁
    have hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => (hu ℓ).1 id_r v_r hget
    obtain ⟨-, hcnt'⟩ := rblg_node_counts hvl hcnt
    obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₁ v_f)
    rw [hvu] at hupd''; cases hupd''
    have hr_cont : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → v_r.containsLoanShr ℓ = Bool.true := fun ℓ hℓ =>
      rbl_val_cls_of_lookup hvl (by
        rcases hℓ with rfl | hm
        · simp [Val.containsLoanShr]
        · simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])
    have hother : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → ∀ id w, id ≠ id_r → Ω id = some w →
        w.containsLoanShr ℓ = Bool.false := fun ℓ hℓ id w hne' hg => by
      have h1 : 1 ≤ v_r.countLoanShr ℓ := (Val.containsLoanShr_iff_countLoanShr_pos).mp (hr_cont ℓ hℓ)
      have h2 := (hu ℓ).2.1 id_r id v_r w (Ne.symm hne') hget hg h1
      cases hc : w.containsLoanShr ℓ
      · rfl
      · have := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc; omega
    have hfresh_cls : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) → ∀ id w, Ω id = some w →
        w.containsLoanShr ℓ = Bool.false := fun ℓ hℓ id w hg => by
      cases hc : w.containsLoanShr ℓ
      · rfl
      · have hcl : Ω.containsLoan ℓ := .inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩
        rcases hℓ with rfl | hm
        · exact absurd rfl (hfr ℓ hcl)
        · exact absurd hcl (hfr_sp' ℓ hm)
    iintro ⟨#Haddr, Henv, Habs⟩
    icases (rblg_env_loanFrac_dom (GF := GF) (env := Ω.env)) $$ Henv with ⟨Henv, %hdom⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    ihave Hres := (rblg_entry_node (GF := GF) (γt := γt) (E := M) hLℓ hSℓ hLs hSs hpart hnd_v hnd_sp hdisj_sp hbound hS₀
      hvl hvu hcnt (LE id_r) (fun _ _ => rfl)) $$ Hid
    unfold LLBC.Iris.LUpd
    iintro Hth
    imod Hres $$ Hth with ⟨Hth, Hres⟩
    icases Hres with ⟨%q, %c, %fl', %a₀', ⟨%hLE₀, %hfl', %hc, %hc_o⟩, _, #Hag, Hid'⟩
    let new : FracMap := FracMap.add (FracMap.add (FracMap.single ℓ₁
      (q.addNFrac (embedLoans (movedOnly v_f splits (LE id_r)) v_k)).toShrFrac) fl') c
    ihave Henv₁ : [∗map] id ↦ w ∈ (Ω.set id_r v_r').env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE
        (fun id' => if id' == id_r then new else LE id') id w $$ [Hid' Hrest]
    · dsimp only [State.set]
      iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
      isplitl [Hid']; · iexact Hid'
      iapply (BI.BigSepM.bigSepM_mono fun {id' w''} hdel => ?_) $$ Hrest
      rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
      · cases hdel
      · rename_i hne_id
        have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
        exact OwnIdEntry.congr_frac rfl (by simp [beq_false_of_ne hne'])
    have hset := foldEnvFrac_set_of_some LE new (w := v_r') hget
    simp only at hset
    have hdel := foldEnvFrac_delete LE hget
    have hR : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr ∨ ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) →
        foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ = none := fun ℓ hℓ =>
      foldEnvFrac_eq_none_of_forall fun id w hg => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg; split at hg
        · cases hg
        · rename_i hne_id
          have hne' : id ≠ id_r := fun he => hne_id (by subst he; rfl)
          have hd := hdom id w hg ℓ
          have hwc : w.containsLoanShr ℓ = Bool.false := by
            rcases hℓ with h0 | hm | h1 | hs
            · exact hother ℓ (.inl h0) id w hne' hg
            · exact hother ℓ (.inr hm) id w hne' hg
            · exact hfresh_cls ℓ (.inl h1) id w hg
            · exact hfresh_cls ℓ (.inr hs) id w hg
          rw [hwc] at hd
          cases hl : LE id ℓ
          · rfl
          · rw [hl] at hd; cases hd
    have hLEr_fresh : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) → LE id_r ℓ = none := fun ℓ hℓ => by
      have hd := hdom id_r v_r hget ℓ
      rw [hfresh_cls ℓ hℓ id_r v_r hget] at hd
      cases hl : LE id_r ℓ
      · rfl
      · rw [hl] at hd; cases hd
    have hc_none : ∀ ℓ, (ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) → c ℓ = none := fun ℓ hℓ => by
      rcases hℓ with hm | hs
      · cases hcl : c ℓ with
        | none => rfl
        | some _ => exact absurd (hc ℓ (by simp [hcl])) (hcnt' ℓ (.inr hm))
      · have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀sp (he ▸ hs)
        have hnv : ℓ ∉ v.allLoansShr := fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
        rw [← hc_o ℓ h0 hnv]; exact hLEr_fresh ℓ (.inr hs)
    have hfoldv : ∀ ℓ ∈ v.allLoansShr, foldEnvFrac Ω.env LE ℓ = LE id_r ℓ := fun ℓ hm => by
      rw [hdel, FracMap.add_apply, hR ℓ (.inr (.inl hm)), optQpAdd_none_right]
    have hD : embedLoans (movedOnly v_f splits (LE id_r)) v_k = embedLoans Gk v_k :=
      embedLoans_congr fun ℓ hk => by
        by_cases hsp : ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
        · rw [hGk_sp ℓ hsp]
          have hc' : v_f.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.fst ∨
              ℓ ∈ splits.map Prod.snd := .inr hsp
          simp only [movedOnly, hc', ↓reduceIte]
        · have hf : ℓ ∉ splits.map Prod.fst := fun h' => hsp (.inl h')
          have hs : ℓ ∉ splits.map Prod.snd := fun h' => hsp (.inr h')
          have hm : ℓ ∈ v.allLoansShr := (hk_v ℓ hk).resolve_right hs
          simp only [movedOnly, hdisj ℓ hk, hf, hs, Bool.false_eq_true, _root_.or_false, ↓reduceIte]
          rw [← hGk_e ℓ (Val.mem_allLoansShr_iff.mpr hk) hf hs ⟨id_r, v_r, hget, hr_cont ℓ (.inr hm)⟩,
            hfoldv ℓ hm]
    have hfold₁ : ∀ ℓ, foldEnvFrac (Ω.set id_r v_r').env (fun id' => if id' == id_r then new else LE id') ℓ =
        optQpAdd (new ℓ) (foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ) :=
      fun ℓ => by dsimp only [State.set]; rw [hset]; rfl
    have hnew_vf : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → new ℓ = LE id_r (splitRen splits ℓ) := fun ℓ hcf => by
      have h1 : ℓ ≠ ℓ₁ := fun he => by rw [he, hvf₁] at hcf; cases hcf
      simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h1, ↓reduceIte, optQpAdd_none_left,
        hfl', hcf, hc_none ℓ (hf_v ℓ hcf), optQpAdd_none_right]
    have hsv : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hcf =>
      (hf_v ℓ hcf).elim (fun hm => (hren_v ℓ hm).symm ▸ hm) (hsrc ℓ)
    imodintro
    iframe Hth
    iexists (fun id' => if id' == id_r then new else LE id'), FR
    isplitl []
    · ipureintro
      refine ⟨rfl, fun ℓ ⟨id, w, hg, hcw⟩ => ?_, fun B hB ℓ hcl => ?_, fun _ => ?_⟩
      · have hcl₁ : (Ω.set id_r v_r').containsLoanShr ℓ := .inl ⟨id, w, hg, hcw⟩
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hno₀ (he ▸ hcl₁)
        have hsrc_id : (id = id_r ∧ w = v_r') ∨ (id ≠ id_r ∧ Ω id = some w) := by
          by_cases hid : id = id_r
          · subst hid; rw [State.set_self] at hg; cases hg; exact .inl ⟨rfl, rfl⟩
          · rw [State.set_ne Ω v_r' hid] at hg; exact .inr ⟨hid, hg⟩
        by_cases h1 : ℓ = ℓ₁
        · subst h1
          refine .inr (.inl ⟨rfl, ⟨id_r, v_r, hget, hr_cont ℓ₀ (.inl rfl)⟩, ?_⟩)
          rw [hfold₁, hR ℓ (.inr (.inr (.inl rfl))), hdel, FracMap.add_apply, hR ℓ₀ (.inl rfl), hLE₀]
          simp only [new, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte, hfl', hvf₁,
            Bool.false_eq_true, optQpAdd_none_right, ← hc_o ℓ hne hℓ₁v, hLEr_fresh ℓ (.inl rfl), hD]
          exact rblg_some_addNFrac q _
        · by_cases hs : ℓ ∈ splits.map Prod.snd
          · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
            · have hvf : v_f.containsLoanShr ℓ = Bool.true := by
                rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact hw.resolve_left h1
                · rw [hfresh_cls ℓ (.inr hs) id v_r hget] at hw; cases hw
              refine .inr (.inr ⟨hs, ⟨id, v_r, hget, hr_cont _ (.inr (hsrc ℓ hs))⟩, ?_⟩)
              rw [hfold₁, hR ℓ (.inr (.inr (.inr hs))), optQpAdd_none_right, hnew_vf ℓ hvf,
                hfoldv _ (hsrc ℓ hs)]
            · rw [hfresh_cls ℓ (.inr hs) id w hg'] at hcw; cases hcw
          · refine .inl ⟨h1, hs, ?_, ?_⟩
            · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
              · rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact ⟨id, v_r, hget, hr_cont ℓ (.inr ((hf_v ℓ (hw.resolve_left h1)).resolve_right hs))⟩
                · exact ⟨id, v_r, hget, hw⟩
              · exact ⟨id, w, hg', hcw⟩
            · rw [hfold₁, hdel, FracMap.add_apply]
              congr 1
              cases hvf : v_f.containsLoanShr ℓ
              · have hnv : ℓ ∉ v.allLoansShr := fun hm => hmoved ℓ hm hvf hcl₁
                simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h1, ↓reduceIte,
                  optQpAdd_none_left, hfl', hvf, Bool.false_eq_true]
                exact (hc_o ℓ hℓ0 hnv).symm
              · rw [hnew_vf ℓ hvf, hren_v ℓ ((hf_v ℓ hvf).resolve_right hs)]
      · exact ⟨B, hB, rfl, .inl ⟨fun he => hfr ℓ (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hcl⟩) he,
          .inl hcl, rfl⟩⟩
      · refine ⟨id_r, v_r', holeToValHole h, State.set_self Ω id_r v_r', hlk'', rfl, fun ℓ hcf => ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hnew_vf ℓ hcf, hfoldv _ (hsv ℓ hcf)]
    isplitl []; · iexact Hag
    isplitl [Henv₁]; · iexact Henv₁
    · dsimp only [State.set]; iexact Habs
  | true =>
    have hmk : ∀ ℓ ∈ v_k.allLoansShr, ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm => by
      have hkc := Val.mem_allLoansShr_iff.mp hm
      rcases hk_v ℓ hkc with hv' | hs
      · exact hmoved ℓ hv' (hdisj ℓ hkc)
      · exact hmoved_sp ℓ hs (hdisj ℓ hkc)
    iintro ⟨#Haddr, Henv, Habs⟩
    icases (rblg_abs_node_nested (γt := γt) (M := M) (ρ := ρ) (ctx := ctx) (FR := FR) (FO := FO)
      (extraOutsOf := extraOutsOf) (extraInOf := extraInOf) hne hLℓ hSℓ
      hpart hnd_v hnd_sp hdisj_sp hLs hSs hS₀ hm_k hia hlook hupd hnd hfr₁ hno₀ hℓ₀v hℓ₁v hℓ₀sp hℓ₁sp hfr_sp
      hmk) $$ [Haddr Habs] with ⟨%FR₁, ⟨%henv, %hids, %hNA⟩, #Hag, Habs₁⟩
    · isplitl []; · iexact Haddr
      iexact Habs
    iapply LLBC.Iris.LUpd_intro
    iexists LE, FR₁
    isplitl []
    · ipureintro
      refine ⟨hids, fun ℓ ⟨id, w, hg, hc⟩ => ?_, hNA, fun h' => by cases h'⟩
      have hg' : Ω id = some w := by
        change Iris.Std.PartialMap.get? (M := StateF) Ω₁.env id = some w at hg
        rw [henv] at hg; exact hg
      have hcl : Ω.containsLoan ℓ := .inl ⟨id, w, hg', Val.containsLoan_of_containsLoanShr hc⟩
      exact .inl ⟨fun he => hfr ℓ hcl he, fun hs => hfr_sp' ℓ hs hcl, ⟨id, w, hg', hc⟩, by rw [henv]⟩
    isplitl []; · iexact Hag
    rw [henv]; iframe Henv Habs₁

end NestedLoanNodeUpdate

/-! ## Section 2: `stateRel_reborrowLoan_nested_sound` -/

section MainNestedLoan

variable {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
  [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem stateRel_reborrowLoan_nested_sound {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {ctx : NestedResCtx GF}
    {Ω_l Ω₁ Ω₂ Ω₃ : State} {ρ : SemEnv Eff} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁) (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (he : HoleOrValITree Ω_l h_loan v f_v)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l) (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hnoStaticReg : regions.contains staticRegion = Bool.false) {S_sym_ext : SymCtx} :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (bindValSymsITree v_fresh f_v (fun ρ => k_r (ρ.setBack absId (fun _ => LeanDev.ITree.ITree.ret []))) ρ) Φ -∗
      LLBC.Iris.LUpd γt M iprop(∃ ρ', ⌜NestedReorgBaseWF (Ω₃.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep], projs := [] }) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) (Ω₃.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep], projs := [] }) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ) := by
  let A_new : RegionAbs :=
    { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep], projs := [] }
  let ctx' : NestedResCtx GF := rbFreshCtx ctx absId
  have hrel := StateRelITree.reborrowSharedLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) (regions := regions)
    hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq hfreshSplits
    hneSplits hnodupSplits hrewSplits hnoStaticReg
  have hfind_v := State.findSharedLoanVal?_of_lookup_loanShr (hwf.uniqueLoanShr ℓ₀) hlook
    (hwf.wf.allUniqueAbs.uniqueAbsIn h_loan)
  have hcs₀ : Ω_l.containsLoanShr ℓ₀ := rb_cls_of_find hfind_v
  have hfr : ∀ ℓ, Ω_l.containsLoan ℓ → ℓ ≠ ℓ₁ := fun ℓ h he => hfreshLoan (he ▸ h)
  have hne : ℓ₁ ≠ ℓ₀ := fun he => hfr ℓ₀ (State.containsLoan_of_containsLoanShr hcs₀) he.symm
  have hfr_sp : ∀ p ∈ splits, ¬ Ω_l.containsLoan p.2 := hfreshSplits
  have hfr_sp' : ∀ ℓ, ℓ ∈ splits.map Prod.snd → ¬ Ω_l.containsLoan ℓ := fun ℓ hm hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hfr_sp p hp hc
  have hno₁ : v.containsBorrowShrRes ℓ₁ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₁
    · rfl
    · exact absurd rfl (hfr ℓ₁ (containsLoan_of_findSharedLoanVal? hfind_v
        (.inr (rb_containsLoan_of_cbr hc))))
  have hno_sp : ∀ ℓ ∈ splits.map Prod.snd, v.containsBorrowShrRes ℓ = Bool.false := fun ℓ hm => by
    cases hc : v.containsBorrowShrRes ℓ
    · rfl
    · exact absurd (containsLoan_of_findSharedLoanVal? hfind_v (.inr (rb_containsLoan_of_cbr hc))) (hfr_sp' ℓ hm)
  have hns_v : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
    hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfind_v hc)
  obtain ⟨hgk_b, hgf_b, hgk_lm, -, -, -, -, -, -, -, -, -, -, -⟩ := srv_general_props hpart
  obtain ⟨hv_lmt, hv_bmt, hk_lmt, hk_bmt, -, -, -, -, hv_mut⟩ := SharedReborrowVal.noMut hpart
  obtain ⟨hsp_char, hk_v, hf_v, hsub_fst⟩ := srv_loansShr_characterization hpart
  have hv_cls : ∀ ℓ ∈ v.allLoansShr, Ω_l.containsLoanShr ℓ := fun ℓ hm =>
    rblg_cls_of_lookup hlook (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])
  have hv_ne₁ : ∀ ℓ ∈ v.allLoansShr, ℓ ≠ ℓ₁ := fun ℓ hm =>
    hfr ℓ (State.containsLoan_of_containsLoanShr (hv_cls ℓ hm))
  have hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr := fun p hp hm =>
    hfr_sp p hp (State.containsLoan_of_containsLoanShr (hv_cls p.2 hm))
  have hdisj := srv_loans_disjoint hpart hnodupInner hnodupSplits hdisj_sp
  obtain ⟨hnd_k, hnd_f⟩ := srv_images_nodup hpart hnodupInner hnodupSplits hdisj_sp
  have hℓ₁v : ℓ₁ ∉ v.allLoansShr := fun hm => hv_ne₁ ℓ₁ hm rfl
  have hℓ₀v : ℓ₀ ∉ v.allLoansShr := fun hm => by
    have h1 := rblg_cnt_le_one (hwf.uniqueLoanShr ℓ₀) hlook huniq
    have h2 := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr, beq_self_eq_true, ↓reduceIte] at h1
    omega
  have hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd := fun hm =>
    hfr_sp' ℓ₀ hm (State.containsLoan_of_containsLoanShr hcs₀)
  have hℓ₁sp : ℓ₁ ∉ splits.map Prod.snd := fun hm => by
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm; exact hneSplits p hp hpe
  have hfst_v : ∀ ℓ ∈ splits.map Prod.fst, ℓ ∈ v.allLoansShr := fun ℓ hm => hsub_fst.subset hm
  have hnd_fst : (splits.map Prod.fst).Nodup := hsub_fst.nodup hnodupInner
  have hP_fst : (((ℓ₀, ℓ₁) :: splits).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons]; exact ⟨fun hm => hℓ₀v (hfst_v ℓ₀ hm), hnd_fst⟩
  have hP_snd : (((ℓ₀, ℓ₁) :: splits).map Prod.snd).Nodup := by
    simp only [List.map_cons, List.nodup_cons]; exact ⟨hℓ₁sp, hnodupSplits⟩
  have hP_disj : ∀ p₁ ∈ (ℓ₀, ℓ₁) :: splits, ∀ p₂ ∈ (ℓ₀, ℓ₁) :: splits, p₁.2 ≠ p₂.1 := by
    intro p₁ h₁ p₂ h₂ he
    have hfresh₁ : ¬ Ω_l.containsLoan p₁.2 := by
      rcases List.mem_cons.mp h₁ with rfl | h₁
      · exact hfreshLoan
      · exact hfr_sp p₁ h₁
    have hin₂ : Ω_l.containsLoan p₂.1 := by
      rcases List.mem_cons.mp h₂ with rfl | h₂
      · exact State.containsLoan_of_containsLoanShr hcs₀
      · exact State.containsLoan_of_containsLoanShr (hv_cls _ (hfst_v _ (List.mem_map_of_mem h₂)))
    exact hfresh₁ (he ▸ hin₂)
  iintro Hfr Hwp
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %edges,
      %hpin, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hprojs_dom, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
        %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩,
      Henv, Habs, Hpool, Hsb⟩
  obtain ⟨p₀, hp₀⟩ := optFracIsPos_iff.mp (hpool_res ℓ₀ hcs₀)
  have htot₀ : (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_l.env fracsEnv)
      (foldAbsFrac Ω_l.abs fracsOut)) ℓ₀).isSome = Bool.true := by
    rw [FracMap.add_apply, hp₀]
    cases FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ₀ <;> rfl
  obtain ⟨⟨u_pl, hv_s⟩, hS₀⟩ := Option.isSome_iff_exists.mp (hS ℓ₀ htot₀)
  have hqt₀ : qTargets ℓ₀ = none := by
    cases hq : qTargets ℓ₀ with
    | none => rfl
    | some q => exact absurd hcs₀ (hqt ℓ₀ q hq).2.1
  obtain ⟨w_s, hfw, hev_w⟩ := hagree ℓ₀ u_pl hv_s hqt₀ hS₀
  have hev_v : EvalValData Ω_l ρ.vars v (some hv_s) := by rw [hfind_v] at hfw; cases hfw; exact hev_w
  obtain ⟨u₁, hv₁, hS₁, hns_u, hm_v⟩ := hval ℓ₀ v hfind_v
  have hS₁' := hS₁.symm.trans hS₀
  simp only [Option.some.injEq, Prod.mk.injEq] at hS₁'
  obtain ⟨e1, e2⟩ := hS₁'
  subst u₁; subst hv₁
  have hnoself : v.containsBorrowShrRes ℓ₀ = Bool.false := by
    cases hc : v.containsBorrowShrRes ℓ₀
    · rfl
    · exact (rb_evalVal_noSelf hfind_v hc hev_v hc).elim
  have hvf₀ : v_fresh.containsBorrowShrRes ℓ₀ = Bool.false := by rw [hgf_b]; exact hnoself
  icases (freshSharedBorrow_eval_eq_ret hlook he hev_v hS₀) $$ Henv with
    ⟨Henv, %hf_ret⟩
  let clo : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret []
  let ρ' : SemEnv Eff := (SemEnv.bindValSyms v_fresh hv_s ρ).setBack absId clo
  have hfresh_vf := rb_srv_fresh_syms hpart
  have hρ_sym : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun σ hnf => by
    change (bindValSymsData v_fresh hv_s ρ.vars).lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)
    refine lookup?_bindValSymsData_of_ne _ _ _ fun σ' hσ' heq => hnf ?_
    cases heq; exact hfresh_vf σ (rb_mem_allSyms_iff.mp hσ')
  have hbound : SrvBound ρ'.vars v_fresh hv_s := srv_bound_bind hpart hev_v ρ.vars
  have hwp_eq : bindValSymsITree v_fresh f_v
      (fun ρ => k_r (ρ.setBack absId (fun _ => LeanDev.ITree.ITree.ret []))) ρ = k_r ρ' :=
    bindValSymsITree_eq_semEnv hf_ret (rb_srv_valLiveAgree_fresh hpart hev_v)
  ihave Hwp' : LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ $$ [Hwp]
  · rw [← hwp_eq]; iexact Hwp
  have hfreshP : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd) → ¬ Ω_l.containsLoan ℓ := fun ℓ hℓ => by
    rcases hℓ with rfl | hm
    · exact hfreshLoan
    · exact hfr_sp' ℓ hm
  icases (rblg_env_frac_none_all (GF := GF) (P := fun ℓ => ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd)
      (fun id w ℓ hg hP => by
        cases hc : w.containsBorrowShrRes ℓ
        · rfl
        · exact absurd (.inl ⟨id, w, hg, rb_containsLoan_of_cbr hc⟩) (hfreshP ℓ hP))) $$ Henv with
    ⟨Henv, %hTe⟩
  icases (rblg_abs_frac_none_all_nested (GF := GF) (M := M) (P := fun ℓ => ℓ = ℓ₁ ∨ ℓ ∈ splits.map Prod.snd)
      (fun B hB ℓ hP => by
        cases hc : B.containsBorrowShrRes ℓ
        · rfl
        · exact absurd (.inr ⟨B, hB, regionAbs_containsLoan_of_containsBorrowShrRes hc⟩) (hfreshP ℓ hP)))
    $$ Habs with ⟨Habs, %hTa⟩
  have hT_none : ∀ p ∈ (ℓ₀, ℓ₁) :: splits,
      FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) p.2 = none := fun p hp => by
    have hP : p.2 = ℓ₁ ∨ p.2 ∈ splits.map Prod.snd := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl rfl
      · exact .inr (List.mem_map_of_mem hp)
    rw [FracMap.add_apply, hTe p.2 hP, hTa p.2 hP]; rfl
  let L' : Loan → LLBC.Loan := fun ℓ => L (origLoan ℓ₀ ℓ₁ splits ℓ)
  let S' : ShrCtx := fun ℓ => S (origLoan ℓ₀ ℓ₁ splits ℓ)
  have horig_nf : ∀ ℓ, Ω_l.containsLoan ℓ → origLoan ℓ₀ ℓ₁ splits ℓ = ℓ := fun ℓ hc =>
    origLoan_eq_self_of_not_fresh hfreshLoan hfreshSplits (fun hf => hf hc)
  have hL'_ne : ∀ ℓ, Ω_l.containsLoan ℓ → L' ℓ = L ℓ := fun ℓ hc => by simp only [L', horig_nf ℓ hc]
  have hS'_ne : ∀ ℓ, Ω_l.containsLoan ℓ → S' ℓ = S ℓ := fun ℓ hc => by simp only [S', horig_nf ℓ hc]
  have hcl₀ : Ω_l.containsLoan ℓ₀ := State.containsLoan_of_containsLoanShr hcs₀
  have horig₁ : origLoan ℓ₀ ℓ₁ splits ℓ₁ = ℓ₀ := by simp [origLoan]
  have horig₀ : origLoan ℓ₀ ℓ₁ splits ℓ₀ = ℓ₀ := horig_nf ℓ₀ hcl₀
  have hL'₁ : L' ℓ₁ = L' ℓ₀ := by simp only [L', horig₁, horig₀]
  have hS'₁ : S' ℓ₁ = S' ℓ₀ := by simp only [S', horig₁, horig₀]
  have hS'₀ : S' ℓ₀ = some (u_pl, hv_s) := by simp only [S', horig₀]; exact hS₀
  have horig_sp : ∀ p ∈ splits, origLoan ℓ₀ ℓ₁ splits p.2 = p.1 ∧ origLoan ℓ₀ ℓ₁ splits p.1 = p.1 := by
    rintro ⟨a, r⟩ hp
    obtain ⟨h1, h2, -⟩ := origLoan_splits_mem hnodupSplits hfreshLoan hfreshSplits hneSplits hp
      (fun hf => hf (State.containsLoan_of_containsLoanShr (hv_cls _ (hsp_char _ hp).1)))
    exact ⟨h1, h2⟩
  have hL'sp : ∀ p ∈ splits, L' p.2 = L' p.1 := fun p hp => by
    simp only [L', (horig_sp p hp).1, (horig_sp p hp).2]
  have hS'sp : ∀ p ∈ splits, S' p.2 = S' p.1 := fun p hp => by
    simp only [S', (horig_sp p hp).1, (horig_sp p hp).2]
  have horig_other : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd → origLoan ℓ₀ ℓ₁ splits ℓ = ℓ := fun ℓ hℓ => by
    simp only [List.map_cons, List.mem_cons, not_or] at hℓ
    simp only [origLoan, beq_false_of_ne hℓ.1, Bool.false_eq_true, ↓reduceIte]
    exact origSplit_eq_self_of_not_mem hℓ.2
  have hidρ : ∀ id, ρ'.vars.lookup? (identKey id) = ρ.vars.lookup? (identKey id) := fun id =>
    lookup?_bindValSymsData_identKey v_fresh hv_s ρ.vars id
  have hback : ∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
    have hne' : B.absId ≠ absId := fun h => hfreshAbs ⟨B, hB, h⟩
    simp only [ρ', SemEnv.getBack_setBack, hne', ↓reduceIte, getBack_bindValSyms]
  have hne_abs_waits : ∀ B ∈ Ω_l.abs, B.absId ≠ absId ∧ absId ∉ B.waitsOn := fun B hB =>
    ⟨fun h => hfreshAbs ⟨B, hB, h⟩, fun h => by
      obtain ⟨C, hC, hCid⟩ := hwf.waitsOnWF.targets_exist B hB absId h
      exact hfreshAbs ⟨C, hC, hCid⟩⟩
  ihave Henv' : ([∗map] id ↦ w ∈ Ω_l.env, OwnIdEntry (GF := GF) γt L' S' S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id w)
    $$ [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_l.env) fun {id w} hget =>
      (OwnIdEntry.congr_env (fun _ => hidρ id)
        fun σ hc => (hρ_sym σ fun hf => hf (.inl ⟨id, w, hget, hc⟩)).symm).trans
      ((OwnIdEntry.congr_loanMap fun ℓ hc => hL'_ne ℓ (.inl ⟨id, w, hget, hc⟩)).trans
      (OwnIdEntry.congr_shrCtx fun ℓ hc => hS'_ne ℓ (.inl ⟨id, w, hget, hc⟩)))) $$ Henv
  ihave Habs' : OwnAbsListNested (GF := GF) γt M L' S' S_sym ρ' ctx' fracsReq fracsOut Ω_l.abs
      (edgesExtraOuts edges) (edgesExtraIns edges) (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · iapply ((OwnAbsListNested.congr_ctx_fresh hne_abs_waits).trans
      ((OwnAbsListNested.congr_env hback).trans ((OwnAbsListNested.congr_loanMap fun B hB ℓ hc =>
      hL'_ne ℓ (.inr ⟨B, hB, hc⟩)).trans (OwnAbsListNested.congr_shrCtx fun B hB ℓ hc =>
      hS'_ne ℓ (.inr ⟨B, hB, hc⟩))))) $$ Habs
  have hmem₀ : ℓ₀ ∈ ls_pool := hcov ℓ₀ (by rw [hp₀]; rfl)
  icases (shrTokBag_extract_single γt L S hp₀ hmem₀ hls).1 $$ Hpool with ⟨Htok₀, Hpool⟩
  ihave Htok₀' : (∃ (a_pl : PL.Addr) (u' : LLBC.Val) (hv' : DataVal), ⌜S ℓ₀ = some (u', hv')⌝ ∗
      shrLoanTokFrac γt (L ℓ₀) p₀.toShrFrac u' ∗ (L ℓ₀ ↦addr a_pl)) $$ [Htok₀]
  · dsimp only [optShrTok]; iexact Htok₀
  icases Htok₀' with ⟨%a₀, %u', %hv', %hS', Hshr₀, #Haddr₀⟩
  ihave Hpool := (shrTokBag_extract_single γt L S hp₀ hmem₀ hls).2 $$ [Hshr₀ Hpool]
  · isplitl [Hshr₀]
    · dsimp only [optShrTok]; iexists a₀, u', hv'; iframe Hshr₀ Haddr₀; ipureintro; exact hS'
    · iexact Hpool
  ihave #Haddr₀' : L' ℓ₀ ↦addr a₀ $$ []
  · rw [hL'_ne ℓ₀ hcl₀]; iexact Haddr₀
  let ftot : FracMap := FracMap.add f_pool
    (FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut))
  let Gkm : FracMap := fun ℓ =>
    if ℓ ∈ v_keep.allLoansShr ∧ ℓ ∉ splits.map Prod.fst ∧ ℓ ∉ splits.map Prod.snd then ftot ℓ else none
  have hGkm_sp : ∀ ℓ, ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd → Gkm ℓ = none := fun ℓ h => by
    simp only [Gkm, ite_eq_right_iff]; rintro ⟨-, h1, h2⟩; rcases h with h | h <;> contradiction
  have hGkm_e : ∀ ℓ ∈ v_keep.allLoansShr, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
      (∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
      foldEnvFrac Ω_l.env loanFracsEnv ℓ = Gkm ℓ := fun ℓ hm hf hs hex => by
    simp only [Gkm, hm, hf, hs, not_false_eq_true, _root_.and_self, ↓reduceIte]; exact (hshr_e ℓ hex).symm
  have hv_bor_cl : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω_l.containsLoan ℓ := fun ℓ hc =>
    containsLoan_of_findSharedLoanVal? hfind_v (.inr (rb_containsLoan_of_cbr hc))
  obtain ⟨hmk, hmf, hsubk, hsubf⟩ := srv_valMatches_both (L' := L') (S' := S') (ρ' := ρ'.vars) hpart
    (fun ℓ hc => ⟨hL'_ne ℓ (hv_bor_cl ℓ hc), hS'_ne ℓ (hv_bor_cl ℓ hc)⟩)
    (fun ℓ hm => hS'_ne ℓ (State.containsLoan_of_containsLoanShr (hv_cls ℓ hm)))
    (fun p hp => by simp only [S', (horig_sp p hp).1])
    (fun σ hc => hρ_sym σ (hns_v σ hc)) hm_v hbound
  icases (rblg_abs_req_dom_nested (GF := GF) (M := M)) $$ Habs' with ⟨Habs', %hreqdom⟩
  ihave Hres := (rblg_node_update_nested (GF := GF) (M := M) (ctx := ctx') (uMap := uMap) (bMap := bMap)
      (FE := fracsEnv) (LE := loanFracsEnv) (FR := fracsReq) (FO := fracsOut)
      (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      hne hL'₁ hS'₁ hpart hnodupInner hnodupSplits hdisj_sp hL'sp hS'sp hbound hS'₀ hmk hlook hupd hnd
      hfreshLoan hnoLoanShr hℓ₀v hℓ₁v hℓ₀sp hℓ₁sp hfr_sp hwf.uniqueLoanShr Gkm hGkm_sp hGkm_e) $$
      [Haddr₀' Henv' Habs']
  · isplitl []; · iexact Haddr₀'
    isplitl [Henv']; · iexact Henv'
    iexact Habs'
  unfold LLBC.Iris.LUpd
  iintro Hth
  imod Hres $$ Hth with ⟨Hth, Hres⟩
  icases Hres with ⟨%LE₁, %FR₁, ⟨%hids₁, %hNE, %hNA, %hXenv⟩, #Hag, Henv₁, Habs₁⟩
  have hnd₁ : (Ω₁.abs.map RegionAbs.absId).Nodup := by rw [hids₁]; exact hnd
  icases (rb_rewrite_steps_nested (GF := GF) (M := M) (uMap := uMap) (bMap := bMap) (ctx := ctx')
      (LE := LE₁) (FR := FR₁) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      hne hL'₁ hS'₁ hrew fracsEnv fracsOut hnd₁) $$ [Henv₁ Habs₁] with
    ⟨%FE₂, %FO₂, ⟨%hids₂, %hacct₁⟩, Henv₂, Habs₂⟩
  · isplitl [Henv₁]
    · iexact Henv₁
    · iexact Habs₁
  rw [rb_update_foldEnv hlook hupd fracsEnv, rb_foldAbs_of_ids hids₁] at hacct₁
  have hnd₂ : (Ω₂.abs.map RegionAbs.absId).Nodup := by rw [hids₂]; exact hnd₁
  icases (rb_rewrite_list_steps_nested (GF := GF) (M := M) (uMap := uMap) (bMap := bMap) (ctx := ctx')
      (LE := LE₁) (FR := FR₁) (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
      hrewSplits
      (fun p hp => ⟨hP_disj p (List.mem_cons_of_mem _ hp) p (List.mem_cons_of_mem _ hp), hL'sp p hp, hS'sp p hp⟩)
      FE₂ FO₂ hnd₂) $$ [Henv₂ Habs₂] with ⟨%FE₃, %FO₃, ⟨%hids₃, %hLEf, %hacct₂⟩, Henv₃, Habs₃⟩
  · isplitl [Henv₂]
    · iexact Henv₂
    · iexact Habs₂
  have hacct := rbAcctList.cons hacct₁ hacct₂
  have hnd₃ : (Ω₃.abs.map RegionAbs.absId).Nodup := by rw [hids₃]; exact hnd₂
  have hp₀_half : p₀.toShrFrac.half = p₀.half.toShrFrac := Subtype.ext rfl
  let c : Loan → Bool := fun _ => Bool.false
  let fA : FracMap := FracMap.empty
  have hc_snd : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, c p.2 = Bool.false := fun _ _ => rfl
  have hp_fst : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, (f_pool p.1).isSome = Bool.true := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hp₀]; rfl
    · exact (hpool_res p.1 (hv_cls _ (hfst_v _ (List.mem_map_of_mem hp)))).isSome
  have hLP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, L' p.2 = L' p.1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hL'₁
    · exact hL'sp p hp
  have hSP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, S' p.2 = S' p.1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hS'₁
    · exact hS'sp p hp
  icases (rblg_pool_prep (GF := GF) (γt := γt) (L' := L') (S' := S') (fA := fA) (pairs := (ℓ₀, ℓ₁) :: splits) (c := c)
      hls hcov hP_fst hP_snd hP_disj hp_fst hc_snd (fun ℓ h => by simp only [L', horig_other ℓ h]) hLP
      (fun ℓ h => by simp only [S', horig_other ℓ h]) hSP (fun _ => rfl)) $$ Hpool with
    ⟨⟨%ls₃, ⟨%hls₃, %hcov₃⟩, Hpool₃⟩, HfA⟩
  let pool₃ : FracMap := splitPoolMap c ((ℓ₀, ℓ₁) :: splits) f_pool
  let T₃ : FracMap := FracMap.add (foldEnvFrac Ω₃.env FE₃) (foldAbsFrac Ω₃.abs FO₃)
  obtain ⟨r, hr⟩ : ∃ r, optQpAdd (some p₀.toShrFrac.half) (T₃ ℓ₀) = some r := by
    cases T₃ ℓ₀ with
    | none => exact ⟨_, rfl⟩
    | some _ => exact ⟨_, rfl⟩
  let Gk : FracMap := fun ℓ =>
    if ℓ ∈ v_keep.allLoansShr then optQpAdd (pool₃ ℓ) (optQpAdd (T₃ ℓ) (fA ℓ)) else none
  let D : NFrac := embedLoans Gk v_keep
  have hst₁₂ : RbStRen ℓ₀ ℓ₁ Ω₁ Ω₂ := RbStRen.of_rewrite hrew hnd₁
  have hst : RblgStRen ℓ₀ ℓ₁ ((ℓ₀, ℓ₁) :: splits) v v_fresh Ω_l Ω₃ :=
    ((RblgStRen.of_step (.node (rb_valRewrites_refl _ _)) hlook hupd hnd).trans_rbStRen hP_disj
      List.mem_cons_self hst₁₂).trans_rewriteList hP_disj (fun p hp => List.mem_cons_of_mem _ hp) hrewSplits hnd₂
  have hne_abs : ∀ B ∈ Ω₃.abs, B.absId ≠ absId := fun B hB he => by
    have hm : B.absId ∈ Ω₃.abs.map RegionAbs.absId := List.mem_map_of_mem hB
    rw [hids₃, hids₂, hids₁] at hm
    obtain ⟨B₀, hB₀, hB₀id⟩ := List.mem_map.mp hm
    exact hfreshAbs ⟨B₀, hB₀, hB₀id.trans he⟩
  let FO'' : AbsId → FracMap := fun a =>
    if a == absId then FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA else FO₃ a
  have hfold := rb_core_fold (Ω₂ := Ω₃) (A := A_new) (FE' := FE₃) (FO' := FO₃) (FO'' := FO'') (pool₃ := pool₃)
    (fNew := FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA) (fun B hB => by simp [FO'', hne_abs B hB])
    (by simp [FO'', A_new])
  obtain ⟨htot, htot₁, htot₀, htot_sp⟩ := rblg_total (f_pool := f_pool) (pool₃ := pool₃) (fA := fA)
    (T := FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut)) (T' := T₃)
    (p₀ := p₀.toShrFrac) (c := c) hP_fst hP_snd hP_disj hp₀ rfl hc_snd (fun _ => rfl) rfl hacct hT_none hr
  have hsingle_ne : ∀ (x : ShrFrac) ℓ, ℓ ≠ ℓ₁ → FracMap.single ℓ₁ x ℓ = none := fun x ℓ h => by
    simp [FracMap.single, h]
  have hnt : ∀ ℓ, ℓ ≠ ℓ₁ → FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO'')) ℓ = optQpAdd (pool₃ ℓ) (optQpAdd (T₃ ℓ) (fA ℓ)) := fun ℓ h1 => by
    rw [hfold ℓ]; simp only [FracMap.add_apply, hsingle_ne _ ℓ h1, optQpAdd_none_left]; rfl
  have htot' : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
        (foldAbsFrac (Ω₃.pushAbs A_new).abs FO'')) ℓ = ftot ℓ := fun ℓ h0 h1 => by
    have hne1 : ℓ ≠ ℓ₁ := fun e => h1 (e ▸ List.mem_cons_self)
    have := htot ℓ h0 h1
    rw [hfold ℓ]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ hne1] at this ⊢; exact this
  have htot₁' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO'')) ℓ₁ = optQpAdd (ftot ℓ₀) (nfracToOpt D) := by
    rw [hfold ℓ₁]
    simp only [T₃, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte] at htot₁ ⊢
    rw [rblg_total_addN, htot₁]; rfl
  have htot₀' : FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO'')) ℓ₀ = some r := by
    have := htot₀
    rw [hfold ℓ₀]
    simp only [FracMap.add_apply, hsingle_ne _ ℓ₀ hne.symm] at this ⊢; exact this
  have hsp_ne₁ : ∀ p ∈ splits, p.1 ≠ ℓ₁ ∧ p.2 ≠ ℓ₁ := fun p hp =>
    ⟨fun e => hv_ne₁ p.1 (hfst_v _ (List.mem_map_of_mem hp)) e, hneSplits p hp⟩
  have htot_sp' : ∀ p ∈ splits, optQpAdd (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO'')) p.1)
      (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
        (foldAbsFrac (Ω₃.pushAbs A_new).abs FO'')) p.2) = ftot p.1 := fun p hp => by
    have := htot_sp p hp
    rw [hfold p.1, hfold p.2]
    simp only [FracMap.add_apply, hsingle_ne _ p.1 (hsp_ne₁ p hp).1, hsingle_ne _ p.2 (hsp_ne₁ p hp).2]
      at this ⊢
    exact this
  have hGk_nt : ∀ ℓ ∈ v_keep.allLoansShr, Gk ℓ = FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃)
      (foldAbsFrac (Ω₃.pushAbs A_new).abs FO'')) ℓ := fun ℓ hm => by
    have hne1 : ℓ ≠ ℓ₁ := fun he => by
      rcases hk_v ℓ (Val.mem_allLoansShr_iff.mp hm) with h | h
      · exact hv_ne₁ ℓ h he
      · exact hℓ₁sp (he ▸ h)
    rw [hnt ℓ hne1]; simp only [Gk, hm, ↓reduceIte]
  have hprojs_id₁ : Ω₁.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)) :=
    rb_abs_map_id_projs_of_update hupd
  have hprojs_id₂ : Ω₂.abs.map (fun A => (A.absId, A.projs)) = Ω₁.abs.map (fun A => (A.absId, A.projs)) :=
    rb_abs_map_id_projs_of_rewrite hrew
  have hprojs_id₃ : Ω₃.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)) :=
    (rb_abs_map_id_projs_of_rewriteList hrewSplits).trans (hprojs_id₂.trans hprojs_id₁)
  have hwaits_id₁ : Ω₁.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) :=
    rb_abs_map_id_waits_of_update hupd
  have hwaits_id₂ : Ω₂.abs.map (fun A => (A.absId, A.waitsOn)) = Ω₁.abs.map (fun A => (A.absId, A.waitsOn)) :=
    rb_abs_map_id_waits_of_rewrite hrew
  have hwaits_id₃ : Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) = Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) :=
    (rb_abs_map_id_waits_of_rewriteList hrewSplits).trans (hwaits_id₂.trans hwaits_id₁)
  have hchild_id₃ : Ω₃.abs.map (fun A => (A.absId, A.edgeOutTys)) =
      Ω_l.abs.map (fun A => (A.absId, A.edgeOutTys)) :=
    (rb_abs_map_id_child_of_rewriteList hrewSplits).trans
      ((rb_abs_map_id_child_of_rewrite hrew).trans (rb_abs_map_id_child_of_update hupd))
  have hwf' := rblg_nested_wf (regions := regions) hwf hrel hst hpart hlook hev_v hbound hρ_sym
    hprojs_id₃ hwaits_id₃
  have hperm_upd : (valAllSymBs (.loanShr ℓ₁ v_fresh)).Perm (valAllSymBs (.loanShr ℓ₀ v)) := by
    simp [valAllSymBs, (srv_valAllSymBs_nil hpart).1, (srv_valAllSymBs_nil hpart).2.2]
  have hperm_sb₁ : (stateValSymBs Ω₁).Perm (stateValSymBs Ω_l) :=
    rb_stateValSymBs_perm_of_update hwf.wf.allUniqueAbs hlook hupd hperm_upd
  have hperm_sb₂ : (stateValSymBs Ω₂).Perm (stateValSymBs Ω₁) :=
    rb_stateValSymBs_perm_of_rewrite hrew hnd₁
  have hperm_sb₃ : (stateValSymBs Ω₃).Perm (stateValSymBs Ω₂) :=
    rb_stateValSymBs_perm_of_rewriteList hrewSplits hnd₂
  have hsb_push : stateValSymBs (Ω₃.pushAbs A_new) = stateValSymBs Ω₃ := by
    simp [A_new, stateValSymBs, State.pushAbs, valAllSymBs, (srv_valAllSymBs_nil hpart).2.1]
  have hperm_sb : (stateValSymBs (Ω₃.pushAbs A_new)).Perm (stateValSymBs Ω_l) := by
    rw [hsb_push]; exact hperm_sb₃.trans (hperm_sb₂.trans hperm_sb₁)
  have hu₃ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₃ := fun ℓ => rb_atMostOne_of_pushAbs (hwf'.uniqueLoanShr ℓ)
  have hrbv : RbvStRen ((ℓ₀, ℓ₁) :: splits) Ω₁ Ω₃ :=
    ((RbvStRen.refl _ Ω₁).trans_rbStRen hP_disj List.mem_cons_self hst₁₂).trans_rewriteList hP_disj
      (fun p hp => List.mem_cons_of_mem _ hp) hrewSplits hnd₂
  have hsp_disj : ∀ p₁ ∈ splits, ∀ p₂ ∈ splits, p₁.2 ≠ p₂.1 := fun p₁ h₁ p₂ h₂ =>
    hP_disj p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)
  let X : FracMap := swapMap splits Gk
  have hX_pair : ∀ p ∈ splits, X p.1 = Gk p.2 ∧ X p.2 = Gk p.1 := fun p hp =>
    swapMap_pair hnd_fst hnodupSplits hsp_disj hp
  let Gks : FracMap := fun ℓ => if ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd then Gk ℓ else none
  have hembX : embedLoans X v_fresh = embedLoans Gks v_keep := by
    refine embedLoans_eq_of_splits hpart hnodupInner (fun ℓ hm hf => ⟨?_, ?_⟩) (fun p hp => ?_)
    · have hs : ℓ ∉ splits.map Prod.snd := fun hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
      exact swapMap_none hf hs
    · have hs : ℓ ∉ splits.map Prod.snd := fun hs => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
      simp only [Gks, hf, hs, _root_.or_self, ↓reduceIte]
    · have h1 : p.1 ∈ splits.map Prod.fst := List.mem_map_of_mem hp
      have h2 : p.2 ∈ splits.map Prod.snd := List.mem_map_of_mem hp
      simp only [Gks, h1, h2, _root_.true_or, _root_.or_true, ↓reduceIte]
      exact hX_pair p hp
  have hD_split : D = embedLoans Gkm v_keep + embedLoans Gks v_keep := by
    rw [← embedLoans_add]
    refine embedLoans_congr fun ℓ hk => ?_
    have hm := Val.mem_allLoansShr_iff.mpr hk
    rw [FracMap.add_apply]
    by_cases hsp : ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
    · rw [hGkm_sp ℓ hsp]; simp only [Gks, hsp, ↓reduceIte, optQpAdd_none_left]
    · have hf : ℓ ∉ splits.map Prod.fst := fun h' => hsp (.inl h')
      have hs : ℓ ∉ splits.map Prod.snd := fun h' => hsp (.inr h')
      have hv' : ℓ ∈ v.allLoansShr := (hk_v ℓ hk).resolve_right hs
      have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
      have h1 : ℓ ≠ ℓ₁ := hv_ne₁ ℓ hv'
      simp only [Gks, hf, hs, _root_.or_self, ↓reduceIte, optQpAdd_none_right, Gkm, hm, not_false_eq_true, _root_.and_self]
      rw [hGk_nt ℓ hm]
      exact htot' ℓ (by simp [h0, hf]) (by simp [h1, hs])
  have hLEf' : foldEnvFrac Ω₃.env LE₁ = foldEnvFrac Ω₁.env LE₁ := hLEf.trans (rb_rewrite_foldEnv hrew LE₁)
  have hpos_node : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hmovedv : ∀ ℓ ∈ v.allLoansShr, v_fresh.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnf => rblg_zero_of_update (hwf.uniqueLoanShr ℓ) hlook hupd huniq (hpos_node ℓ hm) (by
      have hne1 : ℓ ≠ ℓ₁ := hv_ne₁ ℓ hm
      have : ¬ 1 ≤ v_fresh.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
      simp only [Val.countLoanShr, beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hpool3_pos : ∀ p ∈ splits, optFracIsPos (pool₃ p.1) ∧ optFracIsPos (pool₃ p.2) := fun p hp => by
    have hpm := List.mem_cons_of_mem (ℓ₀, ℓ₁) hp
    have hmp := splitPairsOnly_mem_pair
      (f := fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) hP_fst hP_snd hP_disj hpm
    have hpos1 : optFracIsPos (f_pool p.1) := hpool_res p.1 (hv_cls _ (hfst_v _ (List.mem_map_of_mem hp)))
    have hpos0 : optFracIsPos ((fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) p.1) := by
      simp only; split
      · exact optFracIsPos_map_half hpos1
      · exact hpos1
    refine ⟨?_, ?_⟩
    · show optFracIsPos (splitPairsOnly _ _ p.1); rw [hmp.1]; exact optFracIsPos_map_half hpos0
    · show optFracIsPos (splitPairsOnly _ _ p.2); rw [hmp.2]; exact optFracIsPos_map_half hpos0
  have hNT_pos : ∀ p ∈ splits, (∃ q : PosFrac, optQpLe (some q.toShrFrac) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) p.1)) ∧
      (∃ q : PosFrac, optQpLe (some q.toShrFrac) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) p.2)) := fun p hp => by
    obtain ⟨h1, h2⟩ := hpool3_pos p hp
    obtain ⟨q1, hq1⟩ := optFracIsPos_iff.mp h1
    obtain ⟨q2, hq2⟩ := optFracIsPos_iff.mp h2
    refine ⟨⟨q1, ?_⟩, ⟨q2, ?_⟩⟩
    · rw [hnt p.1 (hsp_ne₁ p hp).1, ← hq1]; exact optQpLe_add_left _ _
    · rw [hnt p.2 (hsp_ne₁ p hp).2, ← hq2]; exact optQpLe_add_left _ _
  obtain ⟨-, hskel_k⟩ := SharedReborrowVal.shrSkel hpart hnodupSplits hdisj_sp
  ihave #HagK : TriplesAddrAgree (GF := GF) L' S' (valShrTriples (.loanShr ℓ₀ v_keep)) $$ [Hag]
  · iapply (TriplesAddrAgree.transfer (L := L') (L' := L') (S := S') (S' := S')
      (R := valShrTriples (.loanShr ℓ₀ v)) fun ℓs p ℓ hT => ?_) $$ Hag
    rcases hT with ⟨rfl, hn⟩ | hT
    · exact ⟨ℓs, splitRen splits ℓ, .inl ⟨rfl, hskel_k.1 ℓ p hn⟩, rfl, (rblg_L_origSplit hL'sp ℓ).symm, rfl⟩
    · exact ⟨splitRen splits ℓs, splitRen splits ℓ, .inr (hskel_k.2 ℓs p ℓ hT),
        (rblg_L_origSplit hL'sp ℓs).symm, (rblg_L_origSplit hL'sp ℓ).symm, (rblg_L_origSplit hS'sp ℓs).symm⟩
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L') (S := S')
      (R := valShrTriples (.loanShr ℓ₀ v_keep)) hS'₀) $$ [HagK Haddr₀']
  · iframe HagK Haddr₀'
  ihave #HNk := (NodesAddrAgree.transfer (GF := GF) (L := L') (L' := L') (a := a₀) (u := u_pl)
      (N := fun ℓ p => valShrTriples (.loanShr ℓ₀ v_keep) ℓ₀ p ℓ) (N' := valShrNodes v_keep)
      fun ℓ' p h => ⟨ℓ', .inl ⟨rfl, h⟩, rfl⟩) $$ HN0
  ihave #Haddr₁ : L' ℓ₁ ↦addr a₀ $$ []
  · rw [hL'₁]; iexact Haddr₀'
  have hmoved_sp : ∀ ℓ ∈ splits.map Prod.snd, v_fresh.containsLoanShr ℓ = Bool.false →
      ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm hnf => by
    have hz : IsZeroOf (Val.countLoanShr ℓ) Ω_l := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfr_sp' ℓ hm (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hz hlook
      hupd huniq ?_)
    have hne1 : ℓ ≠ ℓ₁ := fun he => hℓ₁sp (he ▸ hm)
    have : ¬ 1 ≤ v_fresh.countLoanShr ℓ := fun h1 => by
      rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnf; cases hnf
    simp only [Val.countLoanShr, beq_false_of_ne hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hren_v : ∀ ℓ, ℓ ∈ v.allLoansShr → splitRen splits ℓ = ℓ := fun ℓ hm =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp q hq hm
  have hsplit_side : ∀ p ∈ splits, (v_keep.containsLoanShr p.1 = Bool.true ∧ v_fresh.containsLoanShr p.2 = Bool.true)
      ∨ (v_keep.containsLoanShr p.2 = Bool.true ∧ v_fresh.containsLoanShr p.1 = Bool.true) :=
    fun p hp => (hsp_char p hp).2
  ihave Hst2 : ∃ (LE₃ : Ident → FracMap) (FR₃ : AbsId → FracMap),
      ⌜(∀ ℓ, (∃ id w, Ω₃ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
          foldEnvFrac Ω₃.env LE₃ ℓ = (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ) ∧
       (∀ B ∈ Ω₃.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → optQpLe (FR₃ B.absId ℓ) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ))⌝ ∗
      ([∗map] id ↦ w ∈ Ω₃.env, OwnIdEntry (GF := GF) γt L' S' S_sym ρ'.vars uMap bMap FE₃ LE₃ id w) ∗
      OwnAbsListNested (GF := GF) γt M L' S' S_sym ρ' ctx' FR₃ FO₃ Ω₃.abs
        (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Henv₃ Habs₃]
  · cases hia : h_loan.insideAbs with
    | false =>
      obtain ⟨id_r, v_r', vh, hget₁, hlk₁, hFR₁, hLE₁x⟩ := hXenv hia
      obtain ⟨v_r₃, hget₃, hvr⟩ := hrbv.env_fwd hget₁
      obtain ⟨w₃', hlk₃, hw₃⟩ := rblg_vr_lookup hvr hlk₁
      obtain ⟨w₃, rfl, hvf₃⟩ : ∃ w₃, w₃' = .loanShr ℓ₁ w₃ ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) v_fresh w₃ := by
        cases hw₃; exact ⟨_, rfl, by assumption⟩
      have hcw₃ : ∀ ℓ, w₃.containsLoanShr ℓ = v_fresh.containsLoanShr ℓ := (rb_valRewrites_props hvf₃).2.1
      have hnd_w₃ : w₃.allLoansShr.Nodup := by rw [rblg_vr_allLoansShr hvf₃]; exact hnd_f
      obtain ⟨id₀, v_r, v_r'', _, hget, hvl, -, -⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
      have hexv : ∀ ℓ ∈ v.allLoansShr, ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true := fun ℓ hm =>
        ⟨id₀, v_r, hget, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])⟩
      have hsrc_v : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hc => by
        rcases hf_v ℓ hc with hm | hs
        · rw [hren_v ℓ hm]; exact hm
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq]
          exact (hsp_char q hq).1
      have hLE₁f : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → LE₁ id_r ℓ = ftot (splitRen splits ℓ) :=
        fun ℓ hc => (hLE₁x ℓ hc).trans (hshr_e _ (hexv _ (hsrc_v ℓ hc))).symm
      have hGk_some : ∀ ℓ x, Gk ℓ = some x → ℓ ∈ v_keep.allLoansShr := fun ℓ x h => by
        simp only [Gk] at h; split at h
        · assumption
        · cases h
      have hXlt : ∀ ℓ ∈ w₃.allLoansShr, ∀ x, X ℓ = some x →
          ∃ g, LE₁ id_r ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val := fun ℓ hm x hx => by
        have hcf : v_fresh.containsLoanShr ℓ = Bool.true := by
          rw [← hcw₃]; exact Val.mem_allLoansShr_iff.mp hm
        rw [hLE₁f ℓ hcf]
        by_cases hs : ℓ ∈ splits.map Prod.snd
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq]
          rw [(hX_pair q hq).2] at hx
          have hk := hGk_some _ _ hx
          rw [hGk_nt _ hk] at hx
          obtain ⟨qq, hqq⟩ := (hNT_pos q hq).2
          exact rblg_strict (htot_sp' q hq) hqq x hx
        · by_cases hf : ℓ ∈ splits.map Prod.fst
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
            rw [show splitRen splits q.1 = q.1 from origSplit_eq_self_of_not_mem hs]
            rw [(hX_pair q hq).1] at hx
            have hk := hGk_some _ _ hx
            rw [hGk_nt _ hk] at hx
            obtain ⟨qq, hqq⟩ := (hNT_pos q hq).1
            exact rblg_strict ((optQpAdd_comm _ _).trans (htot_sp' q hq)) hqq x hx
          · have : X ℓ = none := swapMap_none hf hs
            rw [this] at hx; cases hx
      icases (rblg_stage2_env (GF := GF) (Ω := Ω₃) hget₃ hlk₃ hu₃ hnd_w₃ X hXlt) $$ Henv₃ with
        ⟨%LE₃, ⟨%hf₁, %hfw, %hfo⟩, Henv₃'⟩
      iexists LE₃, FR₁
      isplitl []
      · ipureintro
        refine ⟨fun ℓ ⟨id, w, hg, hc⟩ => ?_, fun B hB ℓ hc => ?_⟩
        · obtain ⟨w₁, hg₁, hr₁⟩ := hrbv.env_bwd hg
          have hc₁ : w₁.containsLoanShr ℓ = Bool.true := by rw [← (rb_valRewrites_props hr₁).2.1 ℓ]; exact hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inl ⟨id, w₁, hg₁, hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          rcases hNE ℓ ⟨id, w₁, hg₁, hc₁⟩ with ⟨hℓ1, hns, hexl, hfe⟩ | ⟨rfl, hexl, hfe⟩ | ⟨hs, hexl, hfe⟩
          · have hft : foldEnvFrac Ω_l.env loanFracsEnv ℓ = ftot ℓ := (hshr_e ℓ hexl).symm
            cases hw : w₃.containsLoanShr ℓ
            · have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hmovedv ℓ (hfst_v ℓ hf)
                (by rw [← hcw₃]; exact hw) hcl₁
              rw [hfo ℓ hℓ1 hw, hLEf', hfe, hft]
              exact (htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])).symm
            · rw [hfw ℓ hw, hLEf', hfe, hft]
              by_cases hf : ℓ ∈ splits.map Prod.fst
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
                have hcf : v_fresh.containsLoanShr q.1 = Bool.true := by rw [← hcw₃]; exact hw
                have hk2 : q.2 ∈ v_keep.allLoansShr := by
                  rcases hsplit_side q hq with ⟨hk1, -⟩ | ⟨hk2, -⟩
                  · rw [hdisj q.1 hk1] at hcf; cases hcf
                  · exact Val.mem_allLoansShr_iff.mpr hk2
                rw [(hX_pair q hq).1, hGk_nt _ hk2]
                exact rblg_sub_eq (htot_sp' q hq)
              · rw [show X ℓ = none from swapMap_none hf hns, optToNFrac_none]
                have : nfracToOpt (NFrac.sub (optToNFrac (ftot ℓ)) 0) = ftot ℓ := by
                  have h' := optQpSub_none_right (ftot ℓ); simp only [optQpSub, optToNFrac_none] at h'; exact h'
                rw [this]; exact (htot' ℓ (by simp [hℓ0, hf]) (by simp [hℓ1, hns])).symm
          · rw [hf₁, hLEf', hfe, htot₁', hD_split, rblg_vr_embedLoans X hvf₃, hembX,
              show foldEnvFrac Ω_l.env loanFracsEnv ℓ₀ = ftot ℓ₀ from (hshr_e ℓ₀ hexl).symm]
            apply optToNFrac_inj
            simp only [optToNFrac_add, optToNFrac_nfracToOpt, NFrac.add_assoc]
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
            have hcf : v_fresh.containsLoanShr q.2 = Bool.true := by
              cases hcf' : v_fresh.containsLoanShr q.2
              · exact absurd hcl₁ (hmoved_sp q.2 hs hcf')
              · rfl
            have hk1 : q.1 ∈ v_keep.allLoansShr := by
              rcases hsplit_side q hq with ⟨hk1, -⟩ | ⟨hk2, -⟩
              · exact Val.mem_allLoansShr_iff.mpr hk1
              · rw [hdisj q.2 hk2] at hcf; cases hcf
            have hren : splitRen splits q.2 = q.1 := origSplit_eq_of_mem hnodupSplits hq
            rw [hren] at hfe hexl
            rw [hfw q.2 (by rw [hcw₃]; exact hcf), hLEf', hfe,
              show foldEnvFrac Ω_l.env loanFracsEnv q.1 = ftot q.1 from (hshr_e q.1 hexl).symm,
              (hX_pair q hq).2, hGk_nt _ hk1]
            exact rblg_sub_eq ((optQpAdd_comm _ _).trans (htot_sp' q hq))
        · obtain ⟨B₁, hB₁, hid₁, hvals⟩ := rbv_forall₂_mem_right hrbv.abs B hB
          have hc₁ : B₁.containsLoanShr ℓ = Bool.true :=
            (rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ)
              (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ) hvals).symm.trans hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inr ⟨B₁, hB₁, hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          rw [← hid₁]
          obtain ⟨B₀, hB₀, hid₀, hcase⟩ := hNA B₁ hB₁ ℓ hc₁
          rcases hcase with ⟨hℓ1, hcs, hfr₀⟩ | ⟨rfl, hc₀, -, -⟩
          · rw [hfr₀]
            rcases hcs with hc₀ | hs
            · have hns : ℓ ∉ splits.map Prod.snd := fun hs =>
                hfr_sp' ℓ hs (.inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr hc₀⟩)
              have hnf : ℓ ∉ splits.map Prod.fst := fun hf => by
                rw [rblg_env_hole_no_abs hia hlook huniq (hwf.uniqueLoanShr ℓ) (hpos_node ℓ (hfst_v ℓ hf)) B₀
                  hB₀] at hc₀
                cases hc₀
              rw [htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])]
              exact hshr_a ℓ B₀ hB₀ hc₀
            · have : fracsReq B₀.absId ℓ = none := by
                cases hq : fracsReq B₀.absId ℓ with
                | none => rfl
                | some _ =>
                  exact absurd (.inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr
                    (hreqdom B₀ hB₀ ℓ (by simp [hq]))⟩) (hfr_sp' ℓ hs)
              rw [this]; trivial
          · exfalso
            have := rblg_env_hole_no_abs hia hlook huniq (hwf.uniqueLoanShr ℓ₀) (by simp [Val.countLoanShr]) B₀ hB₀
            rw [this] at hc₀; cases hc₀
      isplitl [Henv₃']; · iexact Henv₃'
      · iexact Habs₃
    | true =>
      obtain ⟨bid, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ₁⟩ :=
        abs_lookup_update_of_insideAbs_true hia hlook hupd
      have hB : B ∈ Ω_l.abs := List.mem_of_find?_eq_some hfind
      have hBid : B.absId = bid := by simpa using List.find?_some hfind
      obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h_loan) hvl (.loanShr ℓ₁ v_fresh)
      rw [hvu] at hupd''; cases hupd''
      let B₁ : RegionAbs := { B with vals := B.vals.set idx v_r' }
      have hB₁ : B₁ ∈ Ω₁.abs := by
        rw [hΩ₁]; simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B₁, hBid]⟩
      have hmem_set : v_r' ∈ B₁.vals := List.mem_of_getElem? (i := idx) (by
        simp [B₁, (List.getElem?_eq_some_iff.mp hidx).1])
      have hB₁c : ∀ ℓ, (Val.loanShr ℓ₁ v_fresh).containsLoanShr ℓ = Bool.true →
          B₁.containsLoanShr ℓ = Bool.true := fun ℓ hc =>
        List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' hc⟩
      obtain ⟨B₃, hB₃, hid₃, hvals₃⟩ := rbv_forall₂_mem_left hrbv.abs B₁ hB₁
      have hB₃c : ∀ ℓ, B₃.containsLoanShr ℓ = B₁.containsLoanShr ℓ := fun ℓ =>
        rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ) (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ)
          hvals₃
      obtain ⟨B₀, hB₀, hid₀, hcase₀⟩ := hNA B₁ hB₁ ℓ₁ (hB₁c ℓ₁ (by simp [Val.containsLoanShr]))
      have hB₀B : B₀ = B := abs_eq_of_nodup_absId hnd hB₀ hB (by rw [hid₀])
      subst hB₀B
      obtain ⟨-, hc₀, hdom₀, hFR₁ℓ₁⟩ := hcase₀.resolve_left (fun h => h.1 rfl)
      let orient : Loan × Loan → Loan × Loan := fun p =>
        if v_keep.containsLoanShr p.1 = Bool.true then (p.1, p.2) else (p.2, p.1)
      have horient : ∀ p, orient p = (p.1, p.2) ∨ orient p = (p.2, p.1) := fun p => by
        simp only [orient]; split
        · exact .inl rfl
        · exact .inr rfl
      obtain ⟨hxs_nd₁, hxs_nd₂⟩ := rblg_orient_nodup orient horient hnd_fst hnodupSplits hsp_disj
      have horient_kf : ∀ p ∈ splits, v_keep.containsLoanShr (orient p).1 = Bool.true ∧
          v_fresh.containsLoanShr (orient p).2 = Bool.true := fun p hp => by
        simp only [orient]
        rcases hsplit_side p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨?_, ?_⟩ <;> simp [h1, h2]
        · have : v_keep.containsLoanShr p.1 = Bool.false := by
            cases hk : v_keep.containsLoanShr p.1
            · rfl
            · rw [hdisj p.1 hk] at h2; cases h2
          refine ⟨?_, ?_⟩ <;> simp [this, h1, h2]
      have hren1 : ∀ p ∈ splits, splitRen splits p.1 = p.1 := fun p hp =>
        origSplit_eq_self_of_not_mem fun hs => by
          obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hs; exact hsp_disj q hq p hp hqe
      have hren2 : ∀ p ∈ splits, splitRen splits p.2 = p.1 := fun p hp => origSplit_eq_of_mem hnodupSplits hp
      have horient_src : ∀ p ∈ splits, splitRen splits (orient p).1 = p.1 ∧ splitRen splits (orient p).2 = p.1 :=
        fun p hp => by
          rcases horient p with h | h <;> rw [h]
          · exact ⟨hren1 p hp, hren2 p hp⟩
          · exact ⟨hren2 p hp, hren1 p hp⟩
      have horient_swap : ∀ p ∈ splits, ∀ G : FracMap, swapMap splits G (orient p).1 = G (orient p).2 :=
        fun p hp G => by
          rcases horient p with h | h <;> rw [h]
          · exact (swapMap_pair hnd_fst hnodupSplits hsp_disj hp).1
          · exact (swapMap_pair hnd_fst hnodupSplits hsp_disj hp).2
      have hkf_ne : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ∉ v_keep.allLoansShr := fun ℓ hf hm => by
        rw [hdisj ℓ (Val.mem_allLoansShr_iff.mp hm)] at hf; cases hf
      have hname_ne₁ : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) → ℓ ≠ ℓ₁ := fun ℓ hn he => by
        subst he
        rcases hn with hf | hs
        · exact hv_ne₁ _ (hfst_v _ hf) rfl
        · exact hℓ₁sp hs
      have hxs_A : ∀ q ∈ splits.map orient, q.1 ∈ v_keep.allLoansShr := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact Val.mem_allLoansShr_iff.mpr (horient_kf p hp).1
      have hxs_X : ∀ q ∈ splits.map orient, q.2 ∉ v_keep.allLoansShr ∧ q.2 ≠ ℓ₁ := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        refine ⟨hkf_ne _ (horient_kf p hp).2, hname_ne₁ _ ?_⟩
        rcases horient p with h | h <;> rw [h]
        · exact .inr (List.mem_map_of_mem hp)
        · exact .inl (List.mem_map_of_mem hp)
      have hxs_LS : ∀ q ∈ splits.map orient, L' q.2 = L' q.1 ∧ S' q.2 = S' q.1 := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        rcases horient p with h | h <;> rw [h]
        · exact ⟨hL'sp p hp, hS'sp p hp⟩
        · exact ⟨(hL'sp p hp).symm, (hS'sp p hp).symm⟩
      have hname_k : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) →
          ℓ ∈ v_keep.allLoansShr → ℓ ∈ (splits.map orient).map Prod.fst := fun ℓ hn hk => by
        have key : ∀ p ∈ splits, (ℓ = p.1 ∨ ℓ = p.2) → ℓ ∈ (splits.map orient).map Prod.fst := fun p hp he => by
          refine List.mem_map.mpr ⟨orient p, List.mem_map_of_mem hp, ?_⟩
          have hkk := (horient_kf p hp).1; have hff := (horient_kf p hp).2
          rcases horient p with h | h <;> rw [h] at hkk hff ⊢ <;> rcases he with rfl | rfl
          · rfl
          · exact absurd hk (hkf_ne _ hff)
          · exact absurd hk (hkf_ne _ hff)
          · rfl
        rcases hn with hf | hs
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact key p hp (.inl rfl)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact key p hp (.inr rfl)
      have hname_f : ∀ ℓ, (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) →
          ℓ ∉ v_keep.allLoansShr → ℓ ∈ (splits.map orient).map Prod.snd := fun ℓ hn hk => by
        have key : ∀ p ∈ splits, (ℓ = p.1 ∨ ℓ = p.2) → ℓ ∈ (splits.map orient).map Prod.snd := fun p hp he => by
          refine List.mem_map.mpr ⟨orient p, List.mem_map_of_mem hp, ?_⟩
          have hkk := (horient_kf p hp).1
          rcases horient p with h | h <;> rw [h] at hkk ⊢ <;> rcases he with rfl | rfl
          · exact absurd (Val.mem_allLoansShr_iff.mpr hkk) hk
          · rfl
          · rfl
          · exact absurd (Val.mem_allLoansShr_iff.mpr hkk) hk
        rcases hn with hf | hs
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact key p hp (.inl rfl)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact key p hp (.inr rfl)
      have hB₁id : B₁.absId = B₀.absId := rfl
      have hFR_le : ∀ ℓ, optQpLe (fracsReq B₀.absId ℓ) (ftot ℓ) := fun ℓ => by
        cases hq : fracsReq B₀.absId ℓ with
        | none => trivial
        | some _ => rw [← hq]; exact hshr_a ℓ B₀ hB₀ (hdom₀ ℓ (by simp [hq]))
      have hFR_snd : ∀ ℓ ∈ splits.map Prod.snd, fracsReq B₀.absId ℓ = none := fun ℓ hs => by
        cases hq : fracsReq B₀.absId ℓ with
        | none => rfl
        | some _ => exact absurd (.inr ⟨B₀, hB₀, RegionAbs.containsLoan_of_containsLoanShr
            (hdom₀ ℓ (by simp [hq]))⟩) (hfr_sp' ℓ hs)
      have hFR₁_f : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → FR₁ B₁.absId ℓ = fracsReq B₀.absId ℓ := fun ℓ hf => by
        have hcB : B₁.containsLoanShr ℓ = Bool.true := hB₁c ℓ (by simp [Val.containsLoanShr, hf])
        obtain ⟨B₀', hB₀', hid', hcase'⟩ := hNA B₁ hB₁ ℓ hcB
        have hne1 : ℓ ≠ ℓ₁ := fun he => by
          rcases hf_v ℓ hf with h | h
          · exact hv_ne₁ ℓ h he
          · exact hℓ₁sp (he ▸ h)
        have hB' : B₀' = B₀ := abs_eq_of_nodup_absId hnd hB₀' hB₀ (by rw [hid'])
        subst hB'
        rcases hcase' with ⟨-, -, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h hne1
      let M_map : FracMap := fun ℓ' => if ℓ' ∈ v_keep.allLoansShr then fracsReq B₀.absId ℓ' else none
      let K : FracMap := fun ℓ =>
        if ℓ ∈ v_keep.allLoansShr ∧ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd)
        then optQpSub (fracsReq B₀.absId (splitRen splits ℓ)) (swapMap splits (FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ) else M_map ℓ
      let gnew : FracMap := fun ℓ =>
        if ℓ = ℓ₁ then optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans K v_keep))
        else if (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_keep.allLoansShr then
          optQpSub (fracsReq B₀.absId (splitRen splits ℓ))
            (optQpSub (fracsReq B₀.absId (splitRen splits ℓ)) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ))
        else FR₁ B₃.absId ℓ
      have hname_of : ∀ p ∈ splits, ((orient p).1 ∈ splits.map Prod.fst ∨ (orient p).1 ∈ splits.map Prod.snd) ∧
          ((orient p).2 ∈ splits.map Prod.fst ∨ (orient p).2 ∈ splits.map Prod.snd) := fun p hp => by
        rcases horient p with h | h <;> rw [h]
        · exact ⟨.inl (List.mem_map_of_mem hp), .inr (List.mem_map_of_mem hp)⟩
        · exact ⟨.inr (List.mem_map_of_mem hp), .inl (List.mem_map_of_mem hp)⟩
      have hsum_p : ∀ p ∈ splits, optQpLe (fracsReq B₀.absId p.1)
          (optQpAdd ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2)) := fun p hp => by
        have h' : optQpAdd ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2) = ftot p.1 := by
          rcases horient p with h | h <;> rw [h]
          · exact htot_sp' p hp
          · exact (optQpAdd_comm _ _).trans (htot_sp' p hp)
        rw [h']; exact hFR_le p.1
      have hK : ∀ ℓ, ℓ ∉ (splits.map orient).map Prod.fst → M_map ℓ = K ℓ := fun ℓ hn => by
        have hnot : ¬ (ℓ ∈ v_keep.allLoansShr ∧ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd)) :=
          fun h' => hn (hname_k ℓ h'.2 h'.1)
        simp only [K]
        split
        · next h' => exact absurd h' hnot
        · rfl
      have hbal : ∀ q ∈ splits.map orient,
          optQpAdd (K q.1) (gnew q.2) = optQpAdd (M_map q.1) (FR₁ B₃.absId q.2) := fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have hkm : (orient p).1 ∈ v_keep.allLoansShr := Val.mem_allLoansShr_iff.mpr (horient_kf p hp).1
        have hfm : (orient p).2 ∉ v_keep.allLoansShr := hkf_ne _ (horient_kf p hp).2
        have hne2 : (orient p).2 ≠ ℓ₁ := hname_ne₁ _ (hname_of p hp).2
        have hK1 : K (orient p).1 = optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2) := by
          simp only [K, hkm, (hname_of p hp).1, _root_.and_self, ↓reduceIte, (horient_src p hp).1,
            horient_swap p hp]
        have hg2 : gnew (orient p).2 =
            optQpSub (fracsReq B₀.absId p.1) (optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2)) := by
          simp only [gnew, hne2, (hname_of p hp).2, hfm, not_false_eq_true, _root_.and_self, ↓reduceIte,
            (horient_src p hp).2]
        have hM1 : M_map (orient p).1 = fracsReq B₀.absId (orient p).1 := by simp only [M_map, hkm, ↓reduceIte]
        have hF2 : FR₁ B₃.absId (orient p).2 = fracsReq B₀.absId (orient p).2 := by
          rw [← hid₃]; exact hFR₁_f _ (horient_kf p hp).2
        rw [hK1, hg2, (rblg_min_split _ _ _ (hsum_p p hp)).2.2, hM1, hF2]
        have hsnd : fracsReq B₀.absId p.2 = none := hFR_snd p.2 (List.mem_map_of_mem hp)
        rcases horient p with h | h <;> simp only [h, hsnd, optQpAdd_none_left, optQpAdd_none_right]
      have hg'₁ : FR₁ B₃.absId ℓ₁ = optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans M_map v_keep)) := by
        rw [← hid₃]; exact hFR₁ℓ₁
      have hg₁ : gnew ℓ₁ = optQpAdd (fracsReq B₀.absId ℓ₀) (nfracToOpt (embedLoans K v_keep)) := by
        simp only [gnew, ↓reduceIte]
      have hgo : ∀ ℓ, ℓ ≠ ℓ₁ → ℓ ∉ (splits.map orient).map Prod.snd → FR₁ B₃.absId ℓ = gnew ℓ :=
        fun ℓ h1 h2 => by
          have hnot : ¬ ((ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_keep.allLoansShr) :=
            fun h' => h2 (hname_f ℓ h'.1 h'.2)
          simp only [gnew, h1, ↓reduceIte]
          split
          · next h' => exact absurd h' hnot
          · rfl
      have hdom : ∀ ℓ, (ℓ = ℓ₁ ∨ ℓ ∈ (splits.map orient).map Prod.snd) → (gnew ℓ).isSome = Bool.true →
          B₃.containsLoanShr ℓ = Bool.true := fun ℓ hℓ _ => by
        rw [hB₃c]
        rcases hℓ with rfl | hs
        · exact hB₁c _ (by simp [Val.containsLoanShr])
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact hB₁c _ (by simp [Val.containsLoanShr, (horient_kf p hp).2])
      have hℓ₁k : ℓ₁ ∉ v_keep.allLoansShr := fun hm => by
        rcases hk_v ℓ₁ (Val.mem_allLoansShr_iff.mp hm) with h | h
        · exact hℓ₁v h
        · exact hℓ₁sp h
      have hK_or : ∀ p ∈ splits, K (orient p).1 = optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2) :=
        fun p hp => by
          simp only [K, Val.mem_allLoansShr_iff.mpr (horient_kf p hp).1, (hname_of p hp).1, _root_.and_self,
            ↓reduceIte, (horient_src p hp).1, horient_swap p hp]
      have hg_or : ∀ p ∈ splits, gnew (orient p).2 =
          optQpSub (fracsReq B₀.absId p.1) (optQpSub (fracsReq B₀.absId p.1) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) (orient p).2)) :=
        fun p hp => by
          simp only [gnew, hname_ne₁ _ (hname_of p hp).2, (hname_of p hp).2, hkf_ne _ (horient_kf p hp).2,
            not_false_eq_true, _root_.and_self, ↓reduceIte, (horient_src p hp).2]
      have hB₀v : ∀ ℓ ∈ v.allLoansShr, B₀.containsLoanShr ℓ = Bool.true := fun ℓ hm =>
        List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
          rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hm])⟩
      ihave Habs₄ := (rblg_stage2_abs_nested (GF := GF) (M := M) (ρ := ρ') (ctx := ctx')
          (FR := FR₁) (FO := FO₃)
          (extraOutsOf := edgesExtraOuts edges) (extraInOf := edgesExtraIns edges)
          hnd₃ hB₃ (hS'₁.trans hS'₀) (SharedReborrowVal.noBorrowMutVal hpart).2.1 hmk hnd_k hℓ₁k
          (splits.map orient) hxs_A hxs_X hxs_nd₁ hxs_nd₂ hxs_LS (Y := fracsReq B₀.absId ℓ₀) hK hbal hg₁ hg'₁
          hgo hdom) $$ [Habs₃]
      · isplitl []; · iexact Haddr₁
        isplitl []; · iexact HNk
        iexact Habs₃
      iexists LE₁, (fun a => if a == B₃.absId then gnew else FR₁ a)
      isplitl []
      · ipureintro
        refine ⟨fun ℓ ⟨id, w, hg, hc⟩ => ?_, fun B' hB' ℓ hc => ?_⟩
        · obtain ⟨w₁, hg₁, hr₁⟩ := hrbv.env_bwd hg
          have hc₁ : w₁.containsLoanShr ℓ = Bool.true := by rw [← (rb_valRewrites_props hr₁).2.1 ℓ]; exact hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inl ⟨id, w₁, hg₁, hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          have hnoenv : ∀ ℓ', 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ' →
              ¬ ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ' = Bool.true := fun ℓ' hpos ⟨id', w', hg', hc'⟩ => by
            rw [rblg_abs_hole_no_env hia hlook huniq (hwf.uniqueLoanShr ℓ') hpos id' w' hg'] at hc'; cases hc'
          rcases hNE ℓ ⟨id, w₁, hg₁, hc₁⟩ with ⟨hℓ1, hns, hexl, hfe⟩ | ⟨-, hexl, -⟩ | ⟨hs, hexl, -⟩
          · have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hnoenv ℓ (hpos_node ℓ (hfst_v ℓ hf)) hexl
            rw [hLEf', hfe, show foldEnvFrac Ω_l.env loanFracsEnv ℓ = ftot ℓ from (hshr_e ℓ hexl).symm]
            exact (htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])).symm
          · exact absurd hexl (hnoenv ℓ₀ (by simp [Val.countLoanShr]))
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
            rw [show splitRen splits q.2 = q.1 from origSplit_eq_of_mem hnodupSplits hq] at hexl
            exact absurd hexl (hnoenv q.1 (hpos_node q.1 (hsp_char q hq).1))
        · obtain ⟨B₁', hB₁', hid₁', hvals'⟩ := rbv_forall₂_mem_right hrbv.abs B' hB'
          have hc₁ : B₁'.containsLoanShr ℓ = Bool.true :=
            (rbv_forall₂_any_eq (P := fun w => w.containsLoanShr ℓ)
              (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ) hvals').symm.trans hc
          have hcl₁ : Ω₁.containsLoanShr ℓ := .inr ⟨B₁', hB₁', hc₁⟩
          have hℓ0 : ℓ ≠ ℓ₀ := fun he => hnoLoanShr (he ▸ hcl₁)
          obtain ⟨B₀', hB₀', hid₀', hcase⟩ := hNA B₁' hB₁' ℓ hc₁
          have hnk : ℓ ∉ v_keep.allLoansShr := fun hk => by
            have hnf : v_fresh.containsLoanShr ℓ = Bool.false := by
              cases h' : v_fresh.containsLoanShr ℓ
              · rfl
              · exact absurd hk (hkf_ne ℓ h')
            rcases hk_v ℓ (Val.mem_allLoansShr_iff.mp hk) with hv' | hs
            · exact hmovedv ℓ hv' hnf hcl₁
            · exact hmoved_sp ℓ hs hnf hcl₁
          have hother : ℓ ≠ ℓ₁ → ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
              optQpLe (FR₁ B'.absId ℓ) ((FracMap.add pool₃ (FracMap.add (foldEnvFrac (Ω₃.pushAbs A_new).env FE₃) (foldAbsFrac (Ω₃.pushAbs A_new).abs FO''))) ℓ) := fun hℓ1 hnf hns => by
            rw [← hid₁']
            rcases hcase with ⟨-, hcs, hfr₀⟩ | ⟨h1, -⟩
            · rw [hfr₀, htot' ℓ (by simp [hℓ0, hnf]) (by simp [hℓ1, hns])]
              exact hshr_a ℓ B₀' hB₀' (hcs.resolve_right hns)
            · exact absurd h1 hℓ1
          by_cases hBB : B'.absId = B₃.absId
          · simp only [hBB, beq_self_eq_true, ↓reduceIte]
            by_cases h1 : ℓ = ℓ₁
            · rw [h1, hg₁, htot₁']
              refine optQpLe_trans (rblg_optQpLe_add_right (hFR_le ℓ₀))
                (rblg_optQpLe_addN (embedLoans_mono (F := K) (G := Gk) fun ℓ' hk' => ?_))
              have hkm : ℓ' ∈ v_keep.allLoansShr := Val.mem_allLoansShr_iff.mpr hk'
              rw [hGk_nt ℓ' hkm]
              by_cases hn : ℓ' ∈ splits.map Prod.fst ∨ ℓ' ∈ splits.map Prod.snd
              · obtain ⟨q, hq, hq1⟩ := List.mem_map.mp (hname_k ℓ' hn hkm)
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                subst hq1
                rw [hK_or p hp]; exact (rblg_min_split _ _ _ (hsum_p p hp)).1
              · have hf : ℓ' ∉ splits.map Prod.fst := fun h' => hn (.inl h')
                have hs : ℓ' ∉ splits.map Prod.snd := fun h' => hn (.inr h')
                have hv' : ℓ' ∈ v.allLoansShr := (hk_v ℓ' hk').resolve_right hs
                have h0 : ℓ' ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
                have h1' : ℓ' ≠ ℓ₁ := hv_ne₁ ℓ' hv'
                have hKM : K ℓ' = fracsReq B₀.absId ℓ' := by
                  simp only [K, M_map, hkm, hf, hs, _root_.or_self, _root_.and_false, ↓reduceIte]
                rw [hKM, htot' ℓ' (by simp [h0, hf]) (by simp [h1', hs])]
                exact hFR_le ℓ'
            · by_cases hX : (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) ∧ ℓ ∉ v_keep.allLoansShr
              · obtain ⟨q, hq, hq2⟩ := List.mem_map.mp (hname_f ℓ hX.1 hX.2)
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
                subst hq2
                rw [hg_or p hp]; exact (rblg_min_split _ _ _ (hsum_p p hp)).2.1
              · have hn : ¬ (ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd) := fun h' => hX ⟨h', hnk⟩
                rw [← hgo ℓ h1 (fun h' => hn (rblg_orient_names orient horient (.inr h'))), ← hBB]
                exact hother h1 (fun h' => hn (.inl h')) (fun h' => hn (.inr h'))
          · simp only [beq_false_of_ne hBB, Bool.false_eq_true, ↓reduceIte]
            have hsame : ∀ ℓ', B₀'.containsLoanShr ℓ' = Bool.true → B₀.containsLoanShr ℓ' = Bool.true → False :=
              fun ℓ' c₁ c₂ => hBB (by
                rw [← hid₁', ← hid₀', rblg_abs_same (hwf.uniqueLoanShr ℓ') hB₀' hB₀ c₁ c₂]; exact hid₃)
            by_cases h1 : ℓ = ℓ₁
            · rcases hcase with ⟨h1', -⟩ | ⟨-, hc₀', -, -⟩
              · exact absurd h1 h1'
              · exact (hsame ℓ₀ hc₀' hc₀).elim
            · by_cases hf : ℓ ∈ splits.map Prod.fst
              · rcases hcase with ⟨-, hcs, -⟩ | ⟨h1', -⟩
                · have hns : ℓ ∉ splits.map Prod.snd := fun hs => by
                    obtain ⟨q₁, hq₁, he₁⟩ := List.mem_map.mp hf
                    obtain ⟨q₂, hq₂, he₂⟩ := List.mem_map.mp hs
                    exact hsp_disj q₂ hq₂ q₁ hq₁ (he₂.trans he₁.symm)
                  exact (hsame ℓ (hcs.resolve_right hns) (hB₀v ℓ (hfst_v ℓ hf))).elim
                · exact absurd h1' h1
              · by_cases hs : ℓ ∈ splits.map Prod.snd
                · rw [← hid₁']
                  rcases hcase with ⟨-, -, hfr₀⟩ | ⟨h1', -⟩
                  · have hnone : fracsReq B₀'.absId ℓ = none := by
                      cases hq : fracsReq B₀'.absId ℓ with
                      | none => rfl
                      | some _ =>
                        exact absurd (.inr ⟨B₀', hB₀', RegionAbs.containsLoan_of_containsLoanShr
                          (hreqdom B₀' hB₀' ℓ (by simp [hq]))⟩) (hfr_sp' ℓ hs)
                    rw [hfr₀, hnone]; trivial
                  · exact absurd h1' h1
                · exact hother h1 hf hs
      isplitl [Henv₃]; · iexact Henv₃
      · iexact Habs₄
  icases Hst2 with ⟨%LE₃, %FR₃, ⟨%hE3, %hA3⟩, Henv₄, Habs₄⟩
  have hcovA : ∀ ℓ, (fA ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ h => by
    simp [fA] at h
  have hcbrA : ∀ ℓ, (FracMap.add (FracMap.single ℓ₁ (r.addN D)) fA ℓ).isSome =
      RegionAbs.containsTopBorrowShrRes ℓ A_new := fun ℓ => by
    rw [FracMap.isSome_add]
    by_cases h1 : ℓ = ℓ₁
    · rw [h1]; simp [A_new, RegionAbs.containsTopBorrowShrRes, Val.containsTopBorrowShrRes]
    · simp [A_new, RegionAbs.containsTopBorrowShrRes, Val.containsTopBorrowShrRes, fA,
        beq_false_of_ne h1, beq_false_of_ne (Ne.symm h1)]
  have hmutA : regionAbsLoanMutTys A_new = [] := by
    simp [A_new, regionAbsLoanMutTys, activeLoanMutTys, hk_lmt]
  have hborA : regionAbsBorrowMutTys A_new = [] := by
    simp [A_new, regionAbsBorrowMutTys, activeBorrowMutTys, hk_bmt]
  have hGk_dom : ∀ ℓ, (Gk ℓ).isSome = Bool.true → ℓ ∈ v_keep.allLoansShr := fun ℓ h => by
    simp only [Gk] at h; split at h
    · assumption
    · simp at h
  have hℓ₀k : ℓ₀ ∉ v_keep.allLoansShr := fun hm => by
    rcases hk_v ℓ₀ (Val.mem_allLoansShr_iff.mp hm) with h | h
    · exact hℓ₀v h
    · exact hℓ₀sp h
  have hcons_new : ctx'.consumers absId = [] := by simp [ctx']
  ihave HA := (rblg_newAbs_entry_nested (GF := GF) (M := M) (ρ := ρ') (L := L') (S := S')
      (ctx := ctx') (absId := absId) (regions := regions) (τ := v_fresh.ty) (r := r) (Gk := Gk) (fA := fA)
      (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (v_k := v_keep)
      hL'₁ hS'₁ hS'₀ (by simp [ρ', clo]) hls hcovA
      (SharedReborrowVal.noBorrowMutVal hpart).2.1 hmk hnd_k hℓ₀k hGk_dom hcbrA hmutA hborA
      hcons_new hnoStaticReg) $$ [HagK HfA]
  · isplitl []; · iexact HagK
    iexact HfA
  let FR'' : AbsId → FracMap := fun a => if a == absId then FracMap.add (FracMap.single ℓ₀ r) Gk else FR₃ a
  have hu₁ : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω₁ := fun ℓ =>
    hrbv.atMostOne_bwd (fun x y hr => (rb_valRewrites_props hr).2.2.2.2.2.1 ℓ) (hu₃ ℓ)
  have hcls₃₀ : ¬ Ω₃.containsLoanShr ℓ₀ := fun h => hnoLoanShr
    ((hrbv.contains_iff (P := fun w => w.containsLoanShr ℓ₀) (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ₀)).mp h)
  have hf3₀ : Ω₃.findSharedLoanVal? ℓ₀ = none := by
    cases hf : Ω₃.findSharedLoanVal? ℓ₀ with
    | none => rfl
    | some w => exact absurd (rb_cls_of_find hf) hcls₃₀
  have fo₀ : (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ₀ = some v_keep :=
    rb_find_pushAbs_some hf3₀ (by simp only [A_new, List.findSome?_cons, Val.findSharedLoan?, beq_self_eq_true, ↓reduceIte])
  have hk_none : ∀ ℓ, ℓ ∉ v.allLoansShr → ℓ ∉ splits.map Prod.snd → v_keep.containsLoanShr ℓ = Bool.false :=
    fun ℓ hnv hns => by
      cases hc : v_keep.containsLoanShr ℓ
      · rfl
      · exact absurd (hk_v ℓ hc) (fun h => h.elim hnv hns)
  have hf1₁ : Ω₁.findSharedLoanVal? ℓ₁ = some v_fresh :=
    State.findSharedLoanVal?_of_lookup_loanShr (hu₁ ℓ₁) (State.lookup_of_update hupd)
      (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
  obtain ⟨w₁f, hf3₁, hvr₁⟩ : ∃ w, Ω₃.findSharedLoanVal? ℓ₁ = some w ∧
      ValRewrites ((ℓ₀, ℓ₁) :: splits) v_fresh w := by
    have hrel₁ := hrbv.findSharedLoanVal? (hu₁ ℓ₁)
    rw [hf1₁] at hrel₁
    cases hf : Ω₃.findSharedLoanVal? ℓ₁ with
    | none => rw [hf] at hrel₁; exact hrel₁.elim
    | some w => rw [hf] at hrel₁; exact ⟨w, rfl, hrel₁⟩
  have fo₁ : (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ₁ = some w₁f := by
    rw [rb_find_pushAbs_none (by simp [A_new, Val.findSharedLoan?, beq_false_of_ne (Ne.symm hne),
      rb_findSharedLoan?_none (hk_none ℓ₁ hℓ₁v hℓ₁sp)])]
    exact hf3₁
  have hPf : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ∉ splits.map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst :=
    fun ℓ h0 hf => by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨h0, hf⟩
  have hPs : ∀ ℓ, ℓ ≠ ℓ₁ → ℓ ∉ splits.map Prod.snd → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd :=
    fun ℓ h1 hs => by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨h1, hs⟩
  have hPf' : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ≠ ℓ₀ ∧ ℓ ∉ splits.map Prod.fst :=
    fun ℓ h => by simp only [List.map_cons, List.mem_cons, not_or] at h; exact h
  have hPs' : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd → ℓ ≠ ℓ₁ ∧ ℓ ∉ splits.map Prod.snd :=
    fun ℓ h => by simp only [List.map_cons, List.mem_cons, not_or] at h; exact h
  have fo_o : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      ℓ ∉ v.allLoansShr →
      rblgOptRel ℓ₀ ℓ₁ ((ℓ₀, ℓ₁) :: splits) v v_fresh (Ω_l.findSharedLoanVal? ℓ)
        ((Ω₃.pushAbs A_new).findSharedLoanVal? ℓ) := fun ℓ hf hs hnv => by
    obtain ⟨h0, -⟩ := hPf' ℓ hf
    obtain ⟨h1, hns⟩ := hPs' ℓ hs
    rw [rb_find_pushAbs_none (by simp [A_new, Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0),
      rb_findSharedLoan?_none (hk_none ℓ hnv hns)])]
    exact RblgStRen.findSharedLoanVal? hpart hst hf hs h0 h1 hnv hns (hwf.uniqueLoanShr ℓ)
  have hcls₃_k : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ¬ Ω₃.containsLoanShr ℓ := fun ℓ hk h => by
    have h1 := (hrbv.contains_iff (P := fun w => w.containsLoanShr ℓ)
      (fun x y hr => (rb_valRewrites_props hr).2.1 ℓ)).mp h
    have hnf : v_fresh.containsLoanShr ℓ = Bool.false := hdisj ℓ hk
    rcases hk_v ℓ hk with hv' | hs
    · exact hmovedv ℓ hv' hnf h1
    · exact hmoved_sp ℓ hs hnf h1
  have hk_ne₀ : ∀ ℓ, v_keep.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ := fun ℓ hk he =>
    hℓ₀k (he ▸ Val.mem_allLoansShr_iff.mpr hk)
  have fo_k : ∀ ℓ w_k, v_keep.findSharedLoan? ℓ = some w_k →
      (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ = some w_k := fun ℓ w_k hf => by
    have hk := val_containsLoanShr_of_findSharedLoan? hf
    have hn3 : Ω₃.findSharedLoanVal? ℓ = none := by
      cases h3 : Ω₃.findSharedLoanVal? ℓ with
      | none => rfl
      | some _ => exact absurd (rb_cls_of_find h3) (hcls₃_k ℓ hk)
    exact rb_find_pushAbs_some hn3 (by
      simp only [A_new, List.findSome?_cons, Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hk_ne₀ ℓ hk)),
        Bool.false_eq_true, ↓reduceIte, hf])
  have hf_ne₁ : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₁ := fun ℓ hc he => by
    rcases hf_v ℓ hc with h | h
    · exact hv_ne₁ ℓ h he
    · exact hℓ₁sp (he ▸ h)
  have hf_ne₀ : ∀ ℓ, v_fresh.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ := fun ℓ hc he => by
    rcases hf_v ℓ hc with h | h
    · exact hℓ₀v (he ▸ h)
    · exact hℓ₀sp (he ▸ h)
  have fo_f : ∀ ℓ w_f, v_fresh.findSharedLoan? ℓ = some w_f →
      ∃ w₃, (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ = some w₃ ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) w_f w₃ :=
    fun ℓ w_f hf => by
      have hc := val_containsLoanShr_of_findSharedLoan? hf
      have hf1 : Ω₁.findSharedLoanVal? ℓ = some w_f :=
        State.findSharedLoanVal?_of_lookup (hu₁ ℓ) (State.lookup_of_update hupd)
          (State.AllUniqueAbs.uniqueAbsIn hnd₁ h_loan)
          (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hf_ne₁ ℓ hc)), hf])
      have hrel₁ := hrbv.findSharedLoanVal? (hu₁ ℓ)
      rw [hf1] at hrel₁
      have hkn : v_keep.containsLoanShr ℓ = Bool.false := by
        cases hk : v_keep.containsLoanShr ℓ
        · rfl
        · rw [hdisj ℓ hk] at hc; cases hc
      rw [rb_find_pushAbs_none (by simp [A_new, Val.findSharedLoan?, beq_false_of_ne (Ne.symm (hf_ne₀ ℓ hc)),
        rb_findSharedLoan?_none hkn])]
      cases h3 : Ω₃.findSharedLoanVal? ℓ with
      | none => rw [h3] at hrel₁; exact hrel₁.elim
      | some w => rw [h3] at hrel₁; exact ⟨w, rfl, hrel₁⟩
  have hcls_bwd : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      (Ω₃.pushAbs A_new).containsLoanShr ℓ → Ω_l.containsLoanShr ℓ := fun ℓ hf hs h => by
    obtain ⟨h0, -⟩ := hPf' ℓ hf
    obtain ⟨h1, hns⟩ := hPs' ℓ hs
    by_cases hv : ℓ ∈ v.allLoansShr
    · exact hv_cls ℓ hv
    · rcases (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsLoanShr ℓ)).mp h with h' | h'
      · exact (hst.contains_iff (P := fun w => w.containsLoanShr ℓ)
          (fun x y hr => (RblgRen.props hpart hr).1 ℓ hf hs h0 h1 hv hns)).mp h'
      · simp [A_new, Val.containsLoanShr, beq_false_of_ne h0, hk_none ℓ hv hns] at h'
  have hclm : ∀ ℓ, (Ω₃.pushAbs A_new).containsLoanMut ℓ → Ω_l.containsLoanMut ℓ := fun ℓ h => by
    rcases (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsLoanMut ℓ)).mp h with h' | h'
    · exact (hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
        (fun x y hr => (RblgRen.props hpart hr).2.1 ℓ)).mp h'
    · simp [A_new, Val.containsLoanMut, hgk_lm ℓ, (hv_mut ℓ).1] at h'
  have hcbr : ∀ ℓ, ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.fst → ℓ ∉ ((ℓ₀, ℓ₁) :: splits).map Prod.snd →
      Ω_l.containsBorrowShrRes ℓ → (Ω₃.pushAbs A_new).containsBorrowShrRes ℓ := fun ℓ hf hs h =>
    (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsBorrowShrRes ℓ)).mpr
      (.inl ((hst.contains_iff (P := fun w => w.containsBorrowShrRes ℓ)
        (fun x y hr => (RblgRen.props hpart hr).2.2.1 ℓ hf hs)).mpr h))
  have hcl : ∀ ℓ, ¬ Ω_l.containsLoanShr ℓ → Ω_l.containsLoan ℓ → (Ω₃.pushAbs A_new).containsLoan ℓ :=
    fun ℓ hns' h => by
      have hnv : ℓ ∉ v.allLoansShr := fun hv => hns' (hv_cls ℓ hv)
      have h0 : ℓ ≠ ℓ₀ := fun he => hns' (he ▸ hcs₀)
      have h1 : ℓ ≠ ℓ₁ := hfr ℓ h
      have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs h
      have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hnv (hfst_v ℓ hf)
      rcases (State.containsLoan_iff_five Ω_l ℓ).mp h with hls' | hcbr' | hcm' | hbm' | ⟨A, hA, hkp⟩
      · exact absurd hls' hns'
      · exact (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inl (hcbr ℓ (hPf ℓ h0 hnf) (hPs ℓ h1 hns) hcbr')))
      · refine (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inr (.inl ?_)))
        exact (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsLoanMut ℓ)).mpr
          (.inl ((hst.contains_iff (P := fun w => w.containsLoanMut ℓ)
            (fun x y hr => (RblgRen.props hpart hr).2.1 ℓ)).mpr hcm'))
      · refine (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inr (.inr (.inl ?_))))
        exact (rb_pushAbs_contains (Ω := Ω₃) (A := A_new) (P := fun w => w.containsBorrowMut ℓ)).mpr
          (.inl ((hst.contains_iff (P := fun w => w.containsBorrowMut ℓ)
            (fun x y hr => (RblgRen.props hpart hr).2.2.2.1 ℓ)).mpr hbm'))
      · refine (State.containsLoan_iff_five _ ℓ).mpr (.inr (.inr (.inr (.inr ?_))))
        have hm : (A.absId, A.projs) ∈ Ω_l.abs.map (fun A => (A.absId, A.projs)) :=
          List.mem_map_of_mem hA
        rw [← hprojs_id₃] at hm
        obtain ⟨A', hA', heq⟩ := List.mem_map.mp hm
        refine ⟨A', ?_, ?_⟩
        · simp [State.pushAbs, hA']
        · have hp_eq : A'.projs = A.projs := (Prod.mk.inj heq).2
          simpa [RegionAbs.containsProjsLoan, hp_eq] using hkp
  have hc_fst : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, Ω_l.containsLoanShr p.1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hcs₀
    · exact hv_cls _ (hfst_v _ (List.mem_map_of_mem hp'))
  have hpos_fst : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, optFracIsPos (f_pool p.1) := fun p hp =>
    hpool_res p.1 (hc_fst p hp)
  have hpoolP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, optFracIsPos (pool₃ p.1) ∧ optFracIsPos (pool₃ p.2) := fun p hp => by
    have hmp := splitPairsOnly_mem_pair
      (f := fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) hP_fst hP_snd hP_disj hp
    have hpos0 : optFracIsPos ((fun ℓ => if c ℓ = Bool.true then (f_pool ℓ).map ShrFrac.half else f_pool ℓ) p.1) := by
      simp only; split
      · exact optFracIsPos_map_half (hpos_fst p hp)
      · exact hpos_fst p hp
    refine ⟨?_, ?_⟩
    · show optFracIsPos (splitPairsOnly _ _ p.1); rw [hmp.1]; exact optFracIsPos_map_half hpos0
    · show optFracIsPos (splitPairsOnly _ _ p.2); rw [hmp.2]; exact optFracIsPos_map_half hpos0
  have hft_some : ∀ ℓ, Ω_l.containsLoanShr ℓ → (ftot ℓ).isSome = Bool.true := fun ℓ hc => by
    obtain ⟨q, hq⟩ := optFracIsPos_iff.mp (hpool_res ℓ hc)
    show (FracMap.add f_pool _ ℓ).isSome = Bool.true
    rw [FracMap.add_apply, hq]
    cases FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) ℓ <;> rfl
  have hLSP : ∀ p ∈ (ℓ₀, ℓ₁) :: splits, L' p.2 = L' p.1 ∧ S' p.2 = S' p.1 := fun p hp => ⟨hLP p hp, hSP p hp⟩
  have hfl_v : ∀ ℓ' w', ℓ' ∈ v.allLoansShr → v.findSharedLoan? ℓ' = some w' →
      Ω_l.findSharedLoanVal? ℓ' = some w' := fun ℓ' w' hv' hw' => by
    have h0 : ℓ' ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hv')
    exact State.findSharedLoanVal?_of_lookup (hwf.uniqueLoanShr ℓ') hlook huniq
      (by simp [Val.findSharedLoan?, beq_false_of_ne (Ne.symm h0), hw'])
  have hfind_tr : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv? : Option DataVal},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ (ℓ₀, ℓ₁) :: splits) → Ω_l.findSharedLoanVal? ℓ_s = some w →
      EvalValData Ω_l ρ.vars w hv? →
      ∃ w_d, (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ_d = some w_d ∧
        (RblgRen ℓ₀ ℓ₁ ((ℓ₀, ℓ₁) :: splits) v v_fresh w w_d ∨
         ∃ w_k w_f sp, SharedReborrowVal Ω_l w w_k w_f sp ∧
           (ValRewrites ((ℓ₀, ℓ₁) :: splits) w_k w_d ∨
            (∃ hv, hv? = some hv ∧ SrvBound ρ'.vars w_f hv ∧ ValRewrites ((ℓ₀, ℓ₁) :: splits) w_f w_d))) := by
    intro ℓ_s ℓ_d w hv? hor hf hev
    rcases hor with heq | hp
    · rw [← heq] at hf
      by_cases h0 : ℓ_d = ℓ₀
      · rw [h0] at hf ⊢
        have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
        subst hwv
        exact ⟨v_keep, fo₀, .inr ⟨v_keep, v_fresh, splits, hpart, .inl (rb_valRewrites_refl _ _)⟩⟩
      · by_cases hv : ℓ_d ∈ v.allLoansShr
        · obtain ⟨w', hw'⟩ := rblg_find_of_cls (Val.mem_allLoansShr_iff.mp hv)
          have hww : w = w' := Option.some.inj (hf.symm.trans (hfl_v ℓ_d w' hv hw'))
          subst hww
          obtain ⟨w_k, w_f, sp, hv_w, hsrv, hev_w', hb_f, hcase⟩ :=
            SharedReborrowVal.eval_bound_sub hpart hnodupInner hnodupSplits hdisj_sp hev_v hbound hw'
          rcases hcase with ⟨hk, -⟩ | ⟨hfr', -⟩ | ⟨ℓ_r, -, hk, -, -, -⟩ | ⟨ℓ_r, -, hfr', -, -, -⟩
          · exact ⟨w_k, fo_k ℓ_d w_k hk, .inr ⟨w_k, w_f, sp, hsrv, .inl (rb_valRewrites_refl _ _)⟩⟩
          · obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ_d w_f hfr'
            exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inr ⟨hv_w, EvalValData.det hev hev_w', hb_f, hvr⟩⟩⟩
          · exact ⟨w_k, fo_k ℓ_d w_k hk, .inr ⟨w_k, w_f, sp, hsrv, .inl (rb_valRewrites_refl _ _)⟩⟩
          · obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ_d w_f hfr'
            exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inr ⟨hv_w, EvalValData.det hev hev_w', hb_f, hvr⟩⟩⟩
        · have hcl' := containsLoan_of_findSharedLoanVal? hf (.inl rfl)
          have h1 : ℓ_d ≠ ℓ₁ := hfr ℓ_d hcl'
          have hns : ℓ_d ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ_d hs hcl'
          have hnf : ℓ_d ∉ splits.map Prod.fst := fun hf' => hv (hfst_v ℓ_d hf')
          have hrelf := fo_o ℓ_d (hPf ℓ_d h0 hnf) (hPs ℓ_d h1 hns) hv
          rw [hf] at hrelf
          cases hfo : (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ_d with
          | none => rw [hfo] at hrelf; exact hrelf.elim
          | some w' => rw [hfo] at hrelf; exact ⟨w', rfl, .inl hrelf⟩
    · rcases List.mem_cons.mp hp with hp0 | hps
      · simp only [Prod.mk.injEq] at hp0
        rw [hp0.1] at hf; rw [hp0.2]
        have hwv : w = v := Option.some.inj (hf.symm.trans hfind_v)
        subst hwv
        exact ⟨w₁f, fo₁, .inr ⟨v_keep, v_fresh, splits, hpart,
          .inr ⟨hv_s, EvalValData.det hev hev_v, hbound, hvr₁⟩⟩⟩
      · have hvs : ℓ_s ∈ v.allLoansShr := hfst_v ℓ_s (List.mem_map_of_mem hps)
        obtain ⟨w', hw'⟩ := rblg_find_of_cls (Val.mem_allLoansShr_iff.mp hvs)
        have hww : w = w' := Option.some.inj (hf.symm.trans (hfl_v ℓ_s w' hvs hw'))
        subst hww
        obtain ⟨w_k, w_f, sp, hv_w, hsrv, hev_w', hb_f, hcase⟩ :=
          SharedReborrowVal.eval_bound_split hpart hnodupInner hnodupSplits hdisj_sp hev_v hbound hps hw'
        rcases hcase with ⟨-, hfr'⟩ | ⟨-, hk⟩
        · obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ_d w_f hfr'
          exact ⟨w₃, hfo, .inr ⟨w_k, w_f, sp, hsrv, .inr ⟨hv_w, EvalValData.det hev hev_w', hb_f, hvr⟩⟩⟩
        · exact ⟨w_k, fo_k ℓ_d w_k hk, .inr ⟨w_k, w_f, sp, hsrv, .inl (rb_valRewrites_refl _ _)⟩⟩
  have hagree_tr : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv : DataVal},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ (ℓ₀, ℓ₁) :: splits) → Ω_l.findSharedLoanVal? ℓ_s = some w →
      EvalValData Ω_l ρ.vars w (some hv) →
      ∃ w_d, (Ω₃.pushAbs A_new).findSharedLoanVal? ℓ_d = some w_d ∧ EvalValData (Ω₃.pushAbs A_new) ρ'.vars w_d (some hv) := by
    intro ℓ_s ℓ_d w hv hor hfw' hew
    have hns_w : ∀ σ, w.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ := fun σ hc hf =>
      hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfw' hc)
    obtain ⟨w_d, hfd, hcase⟩ := hfind_tr hor hfw' hew
    refine ⟨w_d, hfd, ?_⟩
    have ht := rblg_evalVal_transport hpart hev_v hbound hfind_tr hρ_sym hns_w hew
    rcases hcase with hr | ⟨w_k, w_f, sp, hsrv, hr | ⟨hv', hhv, hb, hr⟩⟩
    · exact ht.1 w_d hr
    · exact (ht.2 w_k w_f sp hsrv).1 w_d hr
    · cases hhv; exact (ht.2 w_k w_f sp hsrv).2 _ rfl hb w_d hr
  have hedges' : HandoffEdgesWF (Ω₃.pushAbs A_new) edges :=
    HandoffEdgesWF.of_rblg_pushAbs hedges hwaits_id₃
  have hexOuts_new : edgesExtraOuts edges absId = [] := edgesExtraOuts_fresh_absId hedges hfreshAbs
  have hexIns_new : edgesExtraIns edges absId = [] := edgesExtraIns_fresh_absId hedges hfreshAbs
  have hexShrOuts_new : edgesExtraShrOuts edges absId = [] := edgesExtraShrOuts_fresh_absId hedges hfreshAbs
  have hexShrIns_new : edgesExtraShrIns edges absId = [] := edgesExtraShrIns_fresh_absId hedges hfreshAbs
  imodintro
  isplitl [Hth]; · iexact Hth
  iexists ρ'
  isplitl []
  · ipureintro; exact hwf'
  isplitr [Hwp']
  · dsimp only [OwnStateNestedBaseFrameAt, OwnStateNested]
    iexists L', S', S_sym, uMap, FE₃, LE₃, FR'', FO'', pool₃, ls₃
    isplitl []
    · ipureintro
      refine extSymCtxPin_reborrow hpin hpart hfind_v hupd (.inl rfl) hrbv hprojs_id₃ rfl ?_
      intro w hw σ hpb hnv
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hw
      rcases hw with rfl | rfl
      · rfl
      · have hcon : Ω_l.containsSym σ := let ⟨B, hB, τ, R, hp⟩ := hpb; .inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩
        have hv_f : v.containsSym σ = Bool.false :=
          Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_findSharedLoanVal? hfind_v hc)
        simpa [Val.containsSym] using (srv_containsSym_false hpart hcon hv_f).1
    iexists edges
    isplitl []
    · ipureintro
      refine ⟨⟨?_, hperm_sb.nodup_iff.mpr hsb_nd, fun σ hσ => hsb_dom σ (hperm_sb.mem_iff.mp hσ), ?_, hls₃, hcov₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hedges'⟩
      · dsimp only [State.pushAbs]
        rw [List.map_append, List.map_singleton, List.nodup_append, hids₃, hids₂, hids₁]
        refine ⟨hnd, by simp, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
        exact hfreshAbs ⟨B, hB, heq⟩
      · intro A hA p hp hnp
        dsimp only [State.pushAbs] at hA
        rcases List.mem_append.mp hA with hA | hA
        · have hm : (A.absId, A.projs) ∈ Ω_l.abs.map (fun A => (A.absId, A.projs)) := by
            rw [← hprojs_id₃]; exact List.mem_map_of_mem hA
          obtain ⟨A₀, hA₀, heq⟩ := List.mem_map.mp hm
          have hp0 : p ∈ A₀.projs := (Prod.mk.inj heq).2 ▸ hp
          exact hprojs_dom A₀ hA₀ p hp0 hnp
        · rw [List.mem_singleton] at hA; subst hA; cases hp
      · intro ℓ h
        by_cases hfs : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hfs; exact (hpoolP p hp).1
        · by_cases hsn : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.snd
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn; exact (hpoolP p hp).2
          · exact splitPoolMap_isPos hpos_fst (hpool_res ℓ (hcls_bwd ℓ hfs hsn h))
      · intro ℓ hex
        obtain ⟨id, w, hg, hc⟩ := hex
        exact (hE3 ℓ ⟨id, w, hg, hc⟩).symm
      · intro ℓ B hB hc
        dsimp only [State.pushAbs] at hB
        rcases List.mem_append.mp hB with hB | hB
        · simp only [FR'', beq_false_of_ne (hne_abs B hB), Bool.false_eq_true, ↓reduceIte]
          exact hA3 B hB ℓ hc
        · rw [List.mem_singleton] at hB; subst B
          by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            have hGk₀ : Gk ℓ₀ = none := by simp only [Gk, hℓ₀k, ↓reduceIte]
            rw [htot₀']
            simp only [FR'', beq_self_eq_true, ↓reduceIte, FracMap.add_apply, FracMap.single_apply, hGk₀,
              optQpAdd_none_right]
            exact optQpLe_refl _
          · have hkc : v_keep.containsLoanShr ℓ = Bool.true := by
              simpa [A_new, RegionAbs.containsLoanShr, Val.containsLoanShr, beq_false_of_ne hℓ0] using hc
            have hm := Val.mem_allLoansShr_iff.mpr hkc
            rw [← hGk_nt ℓ hm]
            simp only [FR'', ↓reduceIte, FracMap.add_apply, FracMap.single_apply, beq_iff_eq,
              hℓ0, optQpAdd_none_left]
            exact optQpLe_refl _
      · intro ℓ q hq
        obtain ⟨hcb, hncs, hft⟩ := hqt ℓ q hq
        have hcl' := containsLoan_of_containsBorrowShrRes_state hcb
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl'
        have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hncs (hv_cls ℓ (hfst_v ℓ hf))
        have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs hcl'
        exact ⟨hcbr ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) hcb,
          fun h => hncs (hcls_bwd ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) h),
          (htot' ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns)).trans hft⟩
      · intro ℓ hs
        by_cases hsn : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.snd
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn
          rw [hSP p hp, hS'_ne p.1 (State.containsLoan_of_containsLoanShr (hc_fst p hp))]
          exact hS p.1 (hft_some p.1 (hc_fst p hp))
        · rw [show S' ℓ = S ℓ by simp only [S', horig_other ℓ hsn]]
          by_cases hfs : ℓ ∈ ((ℓ₀, ℓ₁) :: splits).map Prod.fst
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hfs
            exact hS p.1 (hft_some p.1 (hc_fst p hp))
          · exact hS ℓ (by have h' := hs; rw [htot' ℓ hfs hsn] at h'; exact h')
      · intro ℓ v_shr hf
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [fo₁] at hf
          have hvv : v_shr = w₁f := (Option.some.inj hf).symm
          subst v_shr
          exact ⟨u_pl, hv_s, by rw [hS'₁, hS'₀], hns_u, ValMatchesLLBCShr.of_valRewrites hLSP hvr₁ hmf⟩
        · by_cases hℓ0 : ℓ = ℓ₀
          · subst ℓ
            rw [fo₀] at hf
            have hvv : v_shr = v_keep := (Option.some.inj hf).symm
            subst v_shr
            exact ⟨u_pl, hv_s, hS'₀, hns_u, hmk⟩
          · cases hkc : v_keep.containsLoanShr ℓ
            · cases hfc : v_fresh.containsLoanShr ℓ
              · have hnv : ℓ ∉ v.allLoansShr := fun hv => by
                  rcases srv_loans_cover hpart ℓ (Val.mem_allLoansShr_iff.mp hv) with h' | h'
                  · rw [hkc] at h'; cases h'
                  · rw [hfc] at h'; cases h'
                have hns : ℓ ∉ splits.map Prod.snd := fun hs => by
                  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
                  rcases hsplit_side p hp with ⟨-, h'⟩ | ⟨h', -⟩
                  · rw [hfc] at h'; cases h'
                  · rw [hkc] at h'; cases h'
                have hnf : ℓ ∉ splits.map Prod.fst := fun hf' => hnv (hfst_v ℓ hf')
                have hrelf := fo_o ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) hnv
                rw [hf] at hrelf
                cases hfl : Ω_l.findSharedLoanVal? ℓ with
                | none => rw [hfl] at hrelf; exact hrelf.elim
                | some w =>
                  rw [hfl] at hrelf
                  obtain ⟨u, hv', hSℓ, hnsu, hmw⟩ := hval ℓ w hfl
                  have hcl₀ : Ω_l.containsLoan ℓ := containsLoan_of_findSharedLoanVal? hfl (.inl rfl)
                  refine ⟨u, hv', by rw [hS'_ne ℓ hcl₀]; exact hSℓ, hnsu, ?_⟩
                  have hm1 : ValMatchesLLBCShr L' S' ρ'.vars w u hv' S_sym :=
                    ValMatchesLLBCShr.congr_env (fun σ hc => (hρ_sym σ (not_freshSym_of_findSharedLoanVal? hfl hc)).symm)
                      (ValMatchesLLBCShr.congr_shrCtx (fun ℓ' hc =>
                        (hS'_ne ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc))).symm)
                      (ValMatchesLLBCShr.congr_loanMap (fun ℓ' hc =>
                        (hL'_ne ℓ' (containsLoan_of_findSharedLoanVal? hfl (.inr hc))).symm) hmw))
                  exact RblgRen.valMatchesLLBC hpart hLSP hS'sp hS'₁ hS'₀ hbound hrelf hm1
              · obtain ⟨w, hw⟩ := rblg_find_of_cls hfc
                obtain ⟨w₃, hfo, hvr⟩ := fo_f ℓ w hw
                rw [hfo] at hf; cases hf
                obtain ⟨u, hv', hSℓ, hnsu, hmw⟩ := hsubf ℓ w hw
                exact ⟨u, hv', hSℓ, hnsu, ValMatchesLLBCShr.of_valRewrites hLSP hvr hmw⟩
            · obtain ⟨w, hw⟩ := rblg_find_of_cls hkc
              rw [fo_k ℓ w hw] at hf; cases hf
              exact hsubk ℓ _ hw
      · intro ℓ u hv hq hSℓ
        by_cases hℓ1 : ℓ = ℓ₁
        · subst ℓ
          rw [hS'₁, hS'₀] at hSℓ
          simp only [Option.some.injEq, Prod.mk.injEq] at hSℓ
          obtain ⟨-, rfl⟩ := hSℓ
          exact hagree_tr (ℓ_s := ℓ₀) (ℓ_d := ℓ₁) (.inr List.mem_cons_self) hfind_v hev_v
        · by_cases hsn : ℓ ∈ splits.map Prod.snd
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsn
            have hcs1 := hc_fst p (List.mem_cons_of_mem _ hp)
            rw [hS'sp p hp, hS'_ne p.1 (State.containsLoan_of_containsLoanShr hcs1)] at hSℓ
            have hq1 : qTargets p.1 = none := by
              cases hq' : qTargets p.1 with
              | none => rfl
              | some q => exact absurd hcs1 (hqt p.1 q hq').2.1
            obtain ⟨w, hfw', hew⟩ := hagree p.1 u hv hq1 hSℓ
            exact hagree_tr (ℓ_s := p.1) (ℓ_d := p.2) (.inr (List.mem_cons_of_mem _ hp)) hfw' hew
          · rw [show S' ℓ = S ℓ by simp only [S', horig_other ℓ (hPs ℓ hℓ1 hsn)]] at hSℓ
            obtain ⟨w, hfw', hew⟩ := hagree ℓ u hv hq hSℓ
            exact hagree_tr (.inl rfl) hfw' hew
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl₀, hncs, hncm, hLeq⟩ := hL_ext ℓ ℓ_pl hLe
        have hℓ0 : ℓ ≠ ℓ₀ := fun he => hncs (he ▸ hcs₀)
        have hℓ1 : ℓ ≠ ℓ₁ := hfr ℓ hcl₀
        have hnf : ℓ ∉ splits.map Prod.fst := fun hf => hncs (hv_cls ℓ (hfst_v ℓ hf))
        have hns : ℓ ∉ splits.map Prod.snd := fun hs => hfr_sp' ℓ hs hcl₀
        exact ⟨hcl ℓ hncs hcl₀, fun h => hncs (hcls_bwd ℓ (hPf ℓ hℓ0 hnf) (hPs ℓ hℓ1 hns) h),
          fun h => hncm (hclm ℓ h), by rw [hL'_ne ℓ hcl₀]; exact hLeq⟩
      · intro ℓ us hSe
        obtain ⟨hqs, hSeq⟩ := hS_ext ℓ us hSe
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hqs
        have hcl' : Ω_l.containsLoan ℓ := containsLoan_of_containsBorrowShrRes_state (hqt ℓ q hq).1
        exact ⟨hqs, by rw [hS'_ne ℓ hcl']; exact hSeq⟩
      · intro P hP
        dsimp only [State.pushAbs] at hP
        rcases List.mem_append.mp hP with hP | hP
        · have hne : P.absId ≠ absId := hne_abs P hP
          have hm : (P.absId, P.edgeOutTys) ∈ Ω_l.abs.map (fun A => (A.absId, A.edgeOutTys)) := by
            rw [← hchild_id₃]; exact List.mem_map_of_mem hP
          obtain ⟨P₀, hP₀, heq⟩ := List.mem_map.mp hm
          obtain ⟨hid, hed⟩ := Prod.mk.inj heq
          obtain ⟨hnd_c, hiff_c, hct_c, hcon_c⟩ := hdag P₀ hP₀
          refine ⟨by simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rw [← hid]; exact hnd_c,
            fun cid => ?_,
            fun cid => by
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              rw [← hid, hct_c cid]
              simp [RegionAbs.edgeOutTysFor, hed],
            by
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              rw [← hid, hcon_c]
              simp [RegionAbs.consumers, hed]⟩
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          rw [← hid, hiff_c cid]
          constructor
          · rintro ⟨C₀, hC₀, rfl, hwait₀⟩
            have hmC : (C₀.absId, C₀.waitsOn) ∈ Ω₃.abs.map (fun A => (A.absId, A.waitsOn)) := by
              rw [hwaits_id₃]; exact List.mem_map_of_mem hC₀
            obtain ⟨C, hC, heqC⟩ := List.mem_map.mp hmC
            exact ⟨C, by simp [State.pushAbs, hC], (Prod.mk.inj heqC).1,
              by rw [(Prod.mk.inj heqC).2]; exact hwait₀⟩
          · rintro ⟨C, hC, rfl, hwait⟩
            simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
            rcases hC with hC | rfl
            · have hmC : (C.absId, C.waitsOn) ∈ Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) := by
                rw [← hwaits_id₃]; exact List.mem_map_of_mem hC
              obtain ⟨C₀, hC₀, heqC⟩ := List.mem_map.mp hmC
              exact ⟨C₀, hC₀, (Prod.mk.inj heqC).1,
                by rw [(Prod.mk.inj heqC).2]; exact hwait⟩
            · dsimp only [A_new] at hwait; cases hwait
        · rw [List.mem_singleton] at hP; subst P
          refine ⟨by dsimp only [ctx', A_new]; simp,
            fun cid => ⟨fun hc => by dsimp only [ctx', A_new] at hc; simp at hc, ?_⟩,
            fun cid => by dsimp only [ctx', A_new]; simp [RegionAbs.edgeOutTysFor],
            by dsimp only [ctx', A_new]; simp [RegionAbs.consumers]⟩
          rintro ⟨C, hC, _, hwait⟩
          simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hC
          rcases hC with hC | rfl
          · have hmC : (C.absId, C.waitsOn) ∈ Ω_l.abs.map (fun A => (A.absId, A.waitsOn)) := by
              rw [← hwaits_id₃]; exact List.mem_map_of_mem hC
            obtain ⟨C₀, hC₀, heqC⟩ := List.mem_map.mp hmC
            have hwait₀ : absId ∈ C₀.waitsOn := by rw [(Prod.mk.inj heqC).2]; exact hwait
            obtain ⟨X, hX, hXid⟩ := hwf.waitsOnWF.targets_exist C₀ hC₀ absId hwait₀
            exact False.elim (hfreshAbs ⟨X, hX, hXid⟩)
          · dsimp only [A_new] at hwait; cases hwait
    isplitl [Henv₄]
    · dsimp only [State.pushAbs]; iexact Henv₄
    isplitl [Habs₄ HA]
    · dsimp only [State.pushAbs]
      iapply (OwnAbsListNested.pushAbs Ω₃.abs A_new (edgesExtraOuts edges) (edgesExtraIns edges)
        (edgesExtraShrOuts edges) (edgesExtraShrIns edges)).mpr
      isplitl [Habs₄]
      · iapply (OwnAbsListNested.congr_fracs (fun B hB => by simp [FR'', hne_abs B hB])
          (fun B hB => by simp [FO'', hne_abs B hB])) $$ Habs₄
      · simp only [FR'', FO'', A_new, beq_self_eq_true, ↓reduceIte]
        rw [hexOuts_new, hexIns_new, hexShrOuts_new, hexShrIns_new]
        iexact HA
    isplitl [Hpool₃]
    · iexact Hpool₃
    · iapply (symRawShrBagOf_perm hperm_sb).mpr; iexact Hsb
  · iexact Hwp'

end MainNestedLoan

end LeanDev.LLBCSharp.IrisWP
