import LeanDev.LLBCSharp.IrisWP.StateRelReborrowLoan
import LeanDev.LLBCSharp.IrisWP.ReborrowPayloadKeep

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

section NodeKeep

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem shrTokBag_split_at {γt : LLBC.ThreadId} (L : Loan → LLBC.Loan) (S : ShrCtx) (ℓ₀ : Loan) (f : FracMap)
    {ls : List Loan} (hmem : ℓ₀ ∈ ls) (hnd : ls.Nodup) :
    shrTokBag (GF := GF) γt L S f ls ⊣⊢
      optShrTok γt L S ℓ₀ (f ℓ₀) ∗ shrTokBag γt L S (fun ℓ => if ℓ == ℓ₀ then none else f ℓ) ls := by
  let f_no0 : FracMap := fun ℓ => if ℓ == ℓ₀ then none else f ℓ
  change shrTokBag γt L S f ls ⊣⊢ optShrTok γt L S ℓ₀ (f ℓ₀) ∗ shrTokBag γt L S f_no0 ls
  cases hf : f ℓ₀ with
  | none =>
    have heq : f = f_no0 := funext fun ℓ => by
      by_cases h0 : ℓ = ℓ₀
      · subst h0; simp [f_no0, hf]
      · simp [f_no0, beq_iff_eq, h0]
    rw [heq]
    dsimp only [optShrTok]
    exact BI.emp_sep.symm
  | some q =>
    have heq : f = FracMap.add (FracMap.single ℓ₀ q) f_no0 := funext fun ℓ => by
      rw [FracMap.add_apply]
      by_cases h0 : ℓ = ℓ₀
      · subst h0; simp [f_no0, hf, FracMap.single_apply, optQpAdd_none_right]
      · simp [f_no0, FracMap.single_apply, beq_iff_eq, h0, optQpAdd_none_left]
    rw [heq]
    refine (shrTokBag_add γt L S _ f_no0 ls).trans ⟨?_, ?_⟩
    · exact BI.sep_mono_left (shrTokBag_single hmem hnd).1
    · exact BI.sep_mono_left (shrTokBag_single hmem hnd).2

/-- Same-name requirement conversion (template `rblg_abs_conv`). -/
theorem rblb_abs_conv {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {ℓ₀ : Loan}
    {a₀ : PL.Addr} {u_s : LLBC.Val} {hv_s : DataVal} (hS₀ : S ℓ₀ = some (u_s, hv_s)) {v_f : Val}
    (hnb : valNoBorrowMutNode v_f = Bool.true) (hm : ValMatchesLLBCShr L S ρ v_f u_s hv_s S_sym)
    (hnd : v_f.allLoansShr.Nodup) (hℓ₀f : ℓ₀ ∉ v_f.allLoansShr)
    {g g' M : FracMap}
    (hM : ∀ ℓ, M ℓ = if ℓ ∈ v_f.allLoansShr then g ℓ else none)
    (hg'₀ : g' ℓ₀ = optQpAdd (g ℓ₀) (nfracToOpt (embedLoans M v_f)))
    (hg'f : ∀ ℓ ∈ v_f.allLoansShr, g' ℓ = none)
    (hg'o : ∀ ℓ, ℓ ≠ ℓ₀ → ℓ ∉ v_f.allLoansShr → g' ℓ = g ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ NodesAddrAgree L a₀ u_s (valShrNodes v_f) ⊢@{IProp GF}
      ∀ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g' ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ -∗
        shrTokBag γt L S g' ls' ={E}=∗
          ∃ ls, ⌜ls.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls⌝ ∗ shrTokBag γt L S g ls := by
  iintro ⟨#Haddr, #HN⟩ %ls' ⟨%hnd', %hdom'⟩ Hbag
  let ls₀ : List Loan := if ℓ₀ ∈ ls' then ls' else ℓ₀ :: ls'
  have hnd₀ : ls₀.Nodup := by
    by_cases hm₀ : ℓ₀ ∈ ls'
    · simpa [ls₀, hm₀] using hnd'
    · simp [ls₀, hm₀, List.nodup_cons, hnd']
  have hmem₀ : ℓ₀ ∈ ls₀ := by
    by_cases hm₀ : ℓ₀ ∈ ls' <;> simp [ls₀, hm₀]
  have hdom₀ : ∀ ℓ, (g' ℓ).isSome = Bool.true → ℓ ∈ ls₀ := fun ℓ hs => by
    by_cases hm₀ : ℓ₀ ∈ ls'
    · simp only [ls₀, hm₀, ↓reduceIte]; exact hdom' ℓ hs
    · simp only [ls₀, hm₀, ↓reduceIte]; exact List.mem_cons_of_mem _ (hdom' ℓ hs)
  ihave Hbag₀ := (shrTokBag_relist (L := L) (S := S) hnd' hnd₀ hdom' hdom₀).mp $$ Hbag
  icases (shrTokBag_split_at (γt := γt) L S ℓ₀ g' hmem₀ hnd₀).mp $$ Hbag₀ with ⟨Htok0, Hbag_no0⟩
  icases optShrTok_cells_equiv γt L S ℓ₀ a₀ u_s hv_s (g' ℓ₀) $$ Haddr %hS₀ with ⟨Hto_cells, _⟩
  ihave Hcells := Hto_cells $$ Htok0
  have hD_eq : optToNFrac (g' ℓ₀) = optToNFrac (g ℓ₀) + embedLoans M v_f := by
    rw [hg'₀, optToNFrac_add, optToNFrac_nfracToOpt]
  ihave Hcells' : shrValCellsN (GF := GF) γt (optToNFrac (g ℓ₀) + embedLoans M v_f) a₀ u_s $$ [Hcells]
  · rw [← hD_eq]; iexact Hcells
  icases (shrValCellsN_add γt (optToNFrac (g ℓ₀)) (embedLoans M v_f) a₀ u_s).mp $$ Hcells' with ⟨Hc0, HcM⟩
  icases optShrTok_cells_equiv γt L S ℓ₀ a₀ u_s hv_s (g ℓ₀) $$ Haddr %hS₀ with ⟨_, Hfrom_cells⟩
  ihave Htok_g0 := Hfrom_cells $$ Hc0
  ihave Hsep := (shrValCellsN_embedLoans_equiv (γt := γt) (L := L) (S := S) (ρ := ρ) M v_f hnb hm) $$ HN
  icases Hsep with ⟨Hto_bag, _⟩
  ihave Hbig := Hto_bag $$ HcM
  ihave HbagM : shrTokBag (GF := GF) γt L S M v_f.allLoansShr $$ [Hbig]
  · iapply (shrTokBag_eq_bigSepL (γt := γt) (L := L) (S := S) M v_f.allLoansShr).mpr; iexact Hbig
  let g_rest : FracMap := fun ℓ => if ℓ ∈ v_f.allLoansShr then none else g ℓ
  have hrest₀ : g_rest ℓ₀ = g ℓ₀ := by simp [g_rest, hℓ₀f]
  have hno0_eq : (fun ℓ => if ℓ == ℓ₀ then none else g' ℓ) =
      (fun ℓ => if ℓ == ℓ₀ then none else g_rest ℓ) := funext fun ℓ => by
    by_cases h0 : ℓ = ℓ₀
    · subst h0; simp
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, g_rest]
      by_cases hf : ℓ ∈ v_f.allLoansShr
      · simp [hf, hg'f ℓ hf]
      · simp [hf, hg'o ℓ h0 hf]
  ihave Hbag_rest : shrTokBag (GF := GF) γt L S g_rest ls₀ $$ [Htok_g0 Hbag_no0]
  · iapply (shrTokBag_split_at (γt := γt) L S ℓ₀ g_rest hmem₀ hnd₀).mpr
    rw [hrest₀, hno0_eq]; iframe Htok_g0 Hbag_no0
  have hcov_rest : ∀ ℓ, (g_rest ℓ).isSome = Bool.true → ℓ ∈ ls₀ := fun ℓ hs => by
    by_cases h0 : ℓ = ℓ₀
    · subst h0; exact hmem₀
    · by_cases hf : ℓ ∈ v_f.allLoansShr
      · simp [g_rest, hf] at hs
      · exact hdom₀ ℓ (by rw [hg'o ℓ h0 hf]; simpa [g_rest, hf] using hs)
  have hcov_M : ∀ ℓ, (M ℓ).isSome = Bool.true → ℓ ∈ v_f.allLoansShr := fun ℓ hs => by
    rw [hM ℓ] at hs; split at hs
    · assumption
    · simp at hs
  have hadd_g : FracMap.add g_rest M = g := funext fun ℓ => by
    rw [FracMap.add_apply, hM ℓ]
    by_cases hf : ℓ ∈ v_f.allLoansShr <;> simp [g_rest, hf, optQpAdd_none_left, optQpAdd_none_right]
  ihave Hbag' := (rblg_bag_combine hnd₀ hnd hcov_rest hcov_M) $$ [Hbag_rest HbagM]
  · iframe Hbag_rest HbagM
  icases Hbag' with ⟨%ls, %hndls, Hcomb⟩
  imodintro; iexists ls
  isplitl []
  · ipureintro; rw [hadd_g] at hndls; exact hndls
  · rw [← hadd_g]; iexact Hcomb

/-- Abstraction node `loan^s ℓ₀ v ↦ loan^s ℓ₀ v_k` (template `rblg_abs_node`). -/
theorem rblb_abs_node {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {FR FO : AbsId → FracMap} {ℓ₀ : Loan}
    {Ω Ω' Ω_s : State} {h : Hole} {v v_k v_f : Val} {a₀ : PL.Addr}
    {u_s : LLBC.Val} {hv_s : DataVal} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hm_f : ValMatchesLLBCShr L S ρ.vars v_f u_s hv_s S_sym)
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some (.loanShr ℓ₀ v))
    (hupd : Ω.update h (.loanShr ℓ₀ v_k) = some Ω')
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup) (hℓ₀v : ℓ₀ ∉ v.allLoansShr)
    (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hmoved : ∀ ℓ ∈ v_f.allLoansShr, ¬ Ω'.containsLoanShr ℓ) :
    (L ℓ₀ ↦addr a₀) ∗ OwnAbsList (GF := GF) γt E L S S_sym ρ FR FO Ω.abs ⊢
      ∃ FR', ⌜Ω'.env = Ω.env ∧ Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ B ∈ Ω'.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₀ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
                FR' B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₀ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR' B.absId ℓ₀ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR B₀.absId ℓ' else none) v_f)))))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        OwnAbsList γt E L S S_sym ρ FR' FO Ω'.abs := by
  obtain ⟨absId, idx, B, v_r, v_r', _, hfind, hidx, _, hvl, hvu, hΩ'⟩ :=
    abs_lookup_update_of_insideAbs_true hia hlook hupd
  subst hΩ'
  have hB : B ∈ Ω.abs := List.mem_of_find?_eq_some hfind
  have hBid : B.absId = absId := by simpa using List.find?_some hfind
  have hlm_v := (SharedReborrowVal.noMut hpart).1
  have hbm_v := (SharedReborrowVal.noMut hpart).2.1
  have hlm_k := (SharedReborrowVal.noMut hpart).2.2.1
  have hbm_k := (SharedReborrowVal.noMut hpart).2.2.2.1
  have hty := (SharedReborrowVal.ty_eq hpart).1
  obtain ⟨_, hk_loans, hf_loans, -⟩ := srv_loansShr_characterization hpart
  have hcover := srv_loans_cover hpart
  obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₀ v_k)
  rw [hvu] at hupd''; cases hupd''
  let B' : RegionAbs := { B with vals := B.vals.set idx v_r' }
  have hmut : regionAbsLoanMutTys B' = regionAbsLoanMutTys B :=
    list_set_flatMap_eq activeLoanMutTys hidx
      (rb_val_activeLoanMutTys_of_update hvl hvu (by simp [activeLoanMutTys, hlm_v, hlm_k]))
  have hbor : regionAbsBorrowMutTys B' = regionAbsBorrowMutTys B :=
    list_set_flatMap_eq activeBorrowMutTys hidx
      (rb_val_activeBorrowMutTys_of_update hvl hvu (by simp [activeBorrowMutTys, hbm_v, hbm_k])
        (by simp [Val.ty, hty]))
  have hbshr : ∀ ℓ, B'.containsBorrowShrRes ℓ = B.containsBorrowShrRes ℓ := fun ℓ =>
    list_set_any_eq _ hidx (val_containsBorrowShrRes_of_update hvl hvu
      (by simp [Val.containsBorrowShrRes, (SharedReborrowVal.borrows hpart ℓ).1]))
  have hmem_set : v_r' ∈ B'.vals := List.mem_of_getElem? (i := idx) (by
    simp [B', (List.getElem?_eq_some_iff.mp hidx).1])
  have hB'₀ : B'.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r', hmem_set, rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr])⟩
  have hB₀ : B.containsLoanShr ℓ₀ = Bool.true :=
    List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr])⟩
  have hkeep : ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ → ℓ ∉ v_f.allLoansShr →
      B'.containsLoanShr ℓ = Bool.true := by
    intro ℓ hc h0 hf
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    by_cases hji : j = idx
    · subst hji; rw [hidx] at hj; cases hj
      refine List.any_eq_true.mpr ⟨v_r', hmem_set, ?_⟩
      cases hw : (Val.loanShr ℓ₀ v).containsLoanShr ℓ with
      | false => exact val_containsLoanShr_update_keep hvl hvu hzc hw
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h0
        · rcases hcover ℓ hw with hk' | hf'
          · exact rbl_val_cls_of_lookup hlk'' (by simp [Val.containsLoanShr, hk'])
          · exact absurd (Val.mem_allLoansShr_iff.mpr hf') hf
    · refine List.any_eq_true.mpr ⟨z, List.mem_of_getElem? (i := j) ?_, hzc⟩
      simp only [B', List.getElem?_set_ne (Ne.symm hji)]; exact hj
  have hsub' : ∀ ℓ, B'.containsLoanShr ℓ = Bool.true → ℓ ≠ ℓ₀ →
      B.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd := by
    intro ℓ hc h0
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
    · exact .inl (List.any_eq_true.mpr ⟨z, hz, hzc⟩)
    · rw [hz_eq] at hzc
      cases hw : (Val.loanShr ℓ₀ v_k).containsLoanShr ℓ with
      | false =>
        have hback : v_r'.update (holeToValHole h) (.loanShr ℓ₀ v) = some v_r := by
          rw [Val.update_idem hvu]; exact Val.update_self_of_lookup hvl
        exact .inl (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
          val_containsLoanShr_update_keep hlk'' hback hzc hw⟩)
      | true =>
        simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with rfl | hw
        · exact absurd rfl h0
        · rcases hk_loans ℓ hw with hv' | hsp'
          · exact .inl (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx,
              rbl_val_cls_of_lookup hvl (by simp [Val.containsLoanShr, Val.mem_allLoansShr_iff.mp hv'])⟩)
          · exact .inr hsp'
  have hB'mem : B' ∈ (Ω.updateAbsVals absId (B.vals.set idx v_r')).abs := by
    simp only [State.updateAbsVals, List.mem_map]; exact ⟨B, hB, by simp [B', hBid]⟩
  have hf_notB' : ∀ ℓ ∈ v_f.allLoansShr, B'.containsLoanShr ℓ = Bool.false := fun ℓ hf => by
    cases hc : B'.containsLoanShr ℓ with
    | false => rfl
    | true => exact absurd (.inr ⟨B', hB'mem, hc⟩) (hmoved ℓ hf)
  obtain ⟨hskf, hskk⟩ := SharedReborrowVal.shrSkel hpart hnd_sp hdisj_sp
  have hnb_f := (SharedReborrowVal.noBorrowMutVal hpart).2.2
  have hf_nd : v_f.allLoansShr.Nodup := (srv_images_nodup hpart hnd_v hnd_sp hdisj_sp).2
  have hℓ₀f : ℓ₀ ∉ v_f.allLoansShr := fun hm =>
    (hf_loans ℓ₀ (Val.mem_allLoansShr_iff.mp hm)).elim hℓ₀v hℓ₀sp
  have hrel_nodes : ∀ ℓ p, valShrNodes v_f ℓ p → NestedShrTriple B.vals ℓ₀ p (splitRen splits ℓ) := fun ℓ p hn =>
    ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ (.inl ⟨rfl, hskf.1 ℓ p hn⟩)⟩
  iintro ⟨#Haddr, Habs⟩
  icases (rblg_abs_req_dom (GF := GF)) $$ Habs with ⟨Habs, %hdom_all⟩
  icases (OwnAbsList.focus_abs hnd hB).1 $$ Habs with ⟨HB, Hrest⟩
  icases OwnAbsEntry.extract_dom $$ HB with ⟨HB, %⟨hdomq, _⟩⟩
  icases OwnAbsEntry.addrAgree $$ HB with ⟨#Hag, HB⟩
  ihave #HN0 := (TriplesAddrAgree.at_root (GF := GF) (L := L) (S := S) (R := NestedShrTriple B.vals)
      hS₀) $$ [Hag Haddr]
  · iframe Hag Haddr
  ihave #HN := (NodesAddrAgree.transfer (GF := GF) (L := L) (L' := L) (a := a₀) (u := u_s)
      (N := fun ℓ p => NestedShrTriple B.vals ℓ₀ p ℓ) (N' := valShrNodes v_f)
      fun ℓ' p hn => ⟨splitRen splits ℓ', hrel_nodes ℓ' p hn, (rblg_L_origSplit hLs ℓ').symm⟩) $$ HN0
  let M : FracMap := fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR B.absId ℓ' else none
  let qr' : FracMap := fun ℓ => if ℓ = ℓ₀ then optQpAdd (FR B.absId ℓ₀) (nfracToOpt (embedLoans M v_f))
    else if ℓ ∈ v_f.allLoansShr then none else FR B.absId ℓ
  have hlshr' : ∀ ℓ, (qr' ℓ).isSome = Bool.true → B'.containsLoanShr ℓ = Bool.true := fun ℓ hs => by
    by_cases h0 : ℓ = ℓ₀
    · subst h0; exact hB'₀
    · by_cases hf : ℓ ∈ v_f.allLoansShr
      · simp [qr', h0, hf] at hs
      · simp only [qr', h0, hf, ↓reduceIte] at hs; exact hkeep ℓ (hdomq ℓ hs) h0 hf
  ihave Hconv := rblb_abs_conv (GF := GF) (γt := γt) (E := E) (ρ := ρ.vars) hS₀ hnb_f hm_f hf_nd hℓ₀f
    (g := FR B.absId) (g' := qr') (M := M) (fun ℓ => rfl) (by simp [qr'])
    (fun ℓ hf => by have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀f (he ▸ hf); simp [qr', h0, hf])
    (fun ℓ h0 hf => by simp [qr', h0, hf]) $$ [Haddr HN]
  · iframe Haddr HN
  have hvr_sp : ∀ ℓ, v_r.containsLoanShr ℓ = Bool.true → splitRen splits ℓ = ℓ := fun ℓ hc =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact hfr_sp p hp (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr
        (List.any_eq_true.mpr ⟨v_r, List.mem_of_getElem? hidx, hc⟩)⟩)
  have hren0 : splitRen splits ℓ₀ = ℓ₀ := origSplit_eq_self_of_not_mem hℓ₀sp
  have hren : ShrSkelLeR (splitRen splits) v_r' v_r := by
    refine ShrSkelLeR.of_update hvr_sp hvl hvu ⟨fun ℓ p hn => ?_, fun ℓs p ℓ hT => ?_⟩
    · rcases hn with ⟨rfl, rfl⟩ | hn
      · rw [hren0]; exact .inl ⟨rfl, rfl⟩
      · exact .inr (hskk.1 ℓ p hn)
    · rcases hT with ⟨rfl, hn⟩ | hT
      · rw [hren0]; exact .inl ⟨rfl, hskk.1 ℓ p hn⟩
      · exact .inr (hskk.2 ℓs p ℓ hT)
  have hLr : ∀ x, L (splitRen splits x) = L x := rblg_L_origSplit hLs
  have hSr : ∀ x, S (splitRen splits x) = S x := rblg_L_origSplit hSs
  ihave HB' := (OwnAbsEntry.precompose_req (A := B) (A' := B') (q_req' := qr') rfl hmut hbor hbshr hlshr'
    (htrip := fun ℓs p ℓ ⟨z, hz, hT⟩ => by
      rcases List.mem_or_eq_of_mem_set hz with hz | hz_eq
      · exact ⟨ℓs, ℓ, ⟨z, hz, hT⟩, rfl, rfl, rfl⟩
      · rw [hz_eq] at hT
        exact ⟨_, _, ⟨v_r, List.mem_of_getElem? hidx, hren.2 ℓs p ℓ hT⟩,
          (hLr ℓs).symm, (hLr ℓ).symm, (hSr ℓs).symm⟩))
    $$ Hconv HB
  iexists (fun a => if a == B.absId then qr' else FR a)
  isplitl []
  · ipureintro
    refine ⟨rfl, ?_, ?_⟩
    · simp only [State.updateAbsVals, List.map_map]
      refine List.map_congr_left fun C _ => ?_
      by_cases hC : C.absId = B.absId <;> simp [hC, ← hBid]
    · intro C hC ℓ hcl
      simp only [State.updateAbsVals, List.mem_map] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      by_cases hCB : C₀.absId = B.absId
      · have hC₀B : C₀ = B := abs_eq_of_nodup_absId hnd hC₀ hB hCB
        subst hC₀B
        simp only [hBid, beq_self_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, hBid, ?_⟩
        by_cases h0 : ℓ = ℓ₀
        · subst h0; exact .inr ⟨rfl, hB₀, hdomq, by simp [qr', M]⟩
        · have hf : ℓ ∉ v_f.allLoansShr := fun hf => by
            rw [← hBid] at hcl; rw [hf_notB' ℓ hf] at hcl; cases hcl
          exact .inl ⟨h0, hsub' ℓ (by rw [← hBid] at hcl; exact hcl) h0, by simp [qr', h0, hf]⟩
      · have hne' : C₀.absId ≠ B.absId := hCB
        have hne_id : C₀.absId ≠ absId := fun he => hne' (he.trans hBid.symm)
        simp only [beq_false_of_ne hne', beq_false_of_ne hne_id, Bool.false_eq_true, ↓reduceIte] at hcl ⊢
        refine ⟨C₀, hC₀, rfl, ?_⟩
        by_cases h0 : ℓ = ℓ₀
        · subst h0
          have hC₀_mem : C₀ ∈ (Ω.updateAbsVals absId (B.vals.set idx v_r')).abs := by
            simp only [State.updateAbsVals, List.mem_map]
            exact ⟨C₀, hC₀, by simp [beq_false_of_ne hne_id]⟩
          have hzero : embedLoans (fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR C₀.absId ℓ' else none) v_f = 0 :=
            embedLoans_eq_zero fun ℓ' hc' => by
              have hf' : ℓ' ∈ v_f.allLoansShr := Val.mem_allLoansShr_iff.mpr hc'
              simp only [hf', ↓reduceIte]
              cases hfr : FR C₀.absId ℓ' with
              | none => rfl
              | some _ =>
                have hcc := hdom_all C₀ hC₀ ℓ' (by simp [hfr])
                exact absurd (.inr ⟨C₀, hC₀_mem, hcc⟩) (hmoved ℓ' hf')
          exact .inr ⟨rfl, hcl, hdom_all C₀ hC₀, by rw [hzero]; simp [nfracToOpt, optQpAdd_none_right]⟩
        · exact .inl ⟨h0, .inl hcl, rfl⟩
  · isplitl []
    · iapply (TriplesAddrAgree.mono (R := NestedShrTriple B.vals) (R' := valShrTriples (.loanShr ℓ₀ v))
        fun _ _ _ ht => ⟨v_r, List.mem_of_getElem? hidx, valShrTriples_of_lookup hvl _ _ _ ht⟩)
      iexact Hag
    · rw [← hBid]; dsimp only [State.updateAbsVals]
      iapply (OwnAbsList.updateAbsVals hnd hB).mpr
      isplitl [HB']
      · simp only [beq_self_eq_true, ↓reduceIte]; iexact HB'
      · iapply (OwnAbsList.congr_fracs (fracsReq := FR)
          (fracsReq' := fun a => if a == B.absId then qr' else FR a)
          (fun C hC => by simp [beq_false_of_ne (bne_iff_ne.mp (List.mem_filter.mp hC).2)])
          (fun _ _ => rfl))
        iexact Hrest

/-- Environment-entry node `loan^s ℓ₀ v ↦ loan^s ℓ₀ v_k` (template `rblg_entry_node`, with `srvKeep`). -/
theorem rblb_entry_node {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {id : Ident} {v_r v_r' v v_k v_f : Val} {vh : ValHole} {ℓ₀ : Loan}
    {Ω_s : State} {splits : List (Loan × Loan)} {u_s : LLBC.Val} {hv_s : DataVal}
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hS₀ : S ℓ₀ = some (u_s, hv_s))
    (hlook : v_r.lookup vh = some (.loanShr ℓ₀ v)) (hupd : v_r.update vh (.loanShr ℓ₀ v_k) = some v_r')
    (hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1) (G : FracMap) (hG : ∀ ℓ ∈ v.allLoansShr, LE id ℓ = G ℓ) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap FE LE id v_r -∗
      LLBC.Iris.LUpd γt E iprop(
        ∃ (q : PosFrac) (c fl' : FracMap) (a₀ : PL.Addr),
          ⌜LE id ℓ₀ = some q.toShrFrac ∧
           (∀ ℓ, fl' ℓ = if v_k.containsLoanShr ℓ = Bool.true then G (splitRen splits ℓ) else none) ∧
           (∀ ℓ, (c ℓ).isSome = Bool.true → (Val.loanShr ℓ₀ v).countLoanShr ℓ < v_r.countLoanShr ℓ) ∧
           (∀ ℓ, ℓ ≠ ℓ₀ → ℓ ∉ v.allLoansShr → LE id ℓ = c ℓ)⌝ ∗
          (L ℓ₀ ↦addr a₀) ∗ TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
          OwnIdEntry γt L S S_sym ρ uMap bMap FE
            (fun id' => if id' == id then FracMap.add (FracMap.add (FracMap.single ℓ₀
              (q.addNFrac (embedLoans (movedOnly v_k splits G) v_f)).toShrFrac) fl') c else LE id') id v_r') := by
  obtain ⟨hℓ₀v, hcnt'⟩ := rblg_node_counts hlook hcnt
  iintro Hid
  icases (OwnIdEntry_equiv id v_r).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%hvar, %hno, %hr⟩, Hpt, Hv⟩
  have hbot : v_r'.isBot = v_r.isBot := val_isBot_eq_of_update hlook hupd rfl
  have hno' : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r' = Bool.true := fun hn => by
    have := valHasNoBorrowMutAndLoans_of_lookup (hno hn) hlook
    simp [valHasNoBorrowMutAndLoans] at this
  cases hshr : vh.insideSharedValue
  · icases (OwnValLoanFrac.lookup_update_acc hlook hshr) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, %hctx⟩, Hu, Hclose⟩
    dsimp only [OwnValLoanFrac]
    icases Hu with ⟨%q_keep, %q_out, %a, %v_in, %fl_in, %h, #Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    have hu_eq : hu = hv_s := by
      have := hSu.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hu
    icases (persistent_entails_right (OwnShrPayload.addrAgree (GF := GF) v)) $$ Hpay with
      ⟨⟨#HN, #HT⟩, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.isLLBC (GF := GF))) $$ Hpay with ⟨%hllbc, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.fl_dom (GF := GF) v)) $$ Hpay with ⟨%hdom, Hpay⟩
    have hctx_none : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → fl_ctx ℓ = none := fun ℓ hℓ => by
      cases hc : fl_ctx ℓ with
      | none => rfl
      | some _ => exact absurd (hctx ℓ (by simp [hc])) (hcnt' ℓ hℓ)
    have hfl_none : ∀ ℓ, ℓ ∉ v.allLoansShr → fl_in ℓ = none := fun ℓ hℓ => by
      cases hc : fl_in ℓ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hc]))) hℓ
    have hLE : ∀ ℓ, LE id ℓ = optQpAdd (optQpAdd (FracMap.single ℓ₀ q_out.toShrFrac ℓ) (fl_in ℓ)) (fl_ctx ℓ) :=
      fun ℓ => by rw [hfl, hflu]; rfl
    have hG' : ∀ ℓ ∈ v.allLoansShr, fl_in ℓ = G ℓ := fun ℓ hm => by
      have hne0 : ℓ ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hm)
      rw [← hG ℓ hm, hLE ℓ, hctx_none ℓ (.inr hm)]
      simp [FracMap.single, hne0]
    icases (OwnShrPayload.srvKeep (GF := GF) hpart hnd_v hnd_sp hdisj_sp hLs hSs G hG') $$ Hpay with
      ⟨%q', %fl', %u', ⟨%hqD, %hfl', %hstrip, %hsz, %hllbc'⟩, Hpay'⟩
    let D : NFrac := embedLoans (movedOnly v_k splits G) v_f
    have hq1 : (1 : PosFrac) = q' + q_out.addNFrac D := by
      apply Subtype.ext
      rw [hq]
      show q_keep.val + q_out.val = q'.val + (q_out.val + D)
      rw [hqD, NFrac.add_assoc, NFrac.add_comm D q_out.val]
    have hllbc_in : v_in.isLLBC = Bool.true := hllbc
    ihave Hw : OwnValLoanFrac (GF := GF) γt L S ρ fb_u
        (FracMap.add (FracMap.single ℓ₀ (q_out.addNFrac D).toShrFrac) fl')
        (.loanShr ℓ₀ v_k) (.loanShr (L ℓ₀) u') hv_s S_sym $$ [Haddr Hpay']
    · dsimp only [OwnValLoanFrac]
      iexists q', q_out.addNFrac D, a, u', fl'
      isplitl []
      · ipureintro; exact ⟨hq1, rfl, by rw [hstrip]; exact hSu, rfl⟩
      isplitl [Haddr]
      · iexact Haddr
      · iexact Hpay'
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₀ v_k) %(.loanShr (L ℓ₀) u') %hv_s %fb_u
      %(FracMap.add (FracMap.single ℓ₀ (q_out.addNFrac D).toShrFrac) fl') %v_r'
      %⟨hupd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %hv', ⟨%hvl', %hhl'⟩, Hv'⟩
    have hhe : hv' = hv := by
      rw [dataValUpdate?_self hv vh hhl] at hhl'; exact (Option.some.inj hhl').symm
    subst hhe
    rw [hul] at hvl
    ihave Hpt' : LLBC.Iris.LUpd γt E (optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id) v_llbc') $$ [Hpt]
    · cases idRtLoc? uMap bMap id with
      | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
      | some loc =>
        dsimp only [optPointsToLoc]
        iapply (LLBC.Iris.ghost_update_inside_loanShr hvl hvl' (hllbc' hllbc_in) hsz) $$ Hpt
    unfold LLBC.Iris.LUpd
    iintro Hth
    imod Hpt' $$ Hth with ⟨Hth, Hpt'⟩
    imodintro
    iframe Hth
    iexists q_out, fl_ctx, fl', a
    isplitl []
    · ipureintro
      refine ⟨?_, hfl', hctx, fun ℓ h0 hm => ?_⟩
      · rw [hLE ℓ₀, hfl_none ℓ₀ hℓ₀v, hctx_none ℓ₀ (.inl rfl)]; simp [FracMap.single]
      · rw [hLE ℓ, hfl_none ℓ hm]; simp [FracMap.single, h0]
    isplitl []; · iexact Haddr
    isplitl []
    · iapply (TriplesAddrAgree.union (R := valShrTriples (.loanShr ℓ₀ v))
        (R₁ := fun ℓs p ℓ => ℓs = ℓ₀ ∧ valShrNodes v ℓ p) (R₂ := valShrTriples v) (fun _ _ _ h => h))
      isplitl []
      · iapply (TriplesAddrAgree.of_node hSu); iframe Haddr HN
      · iexact HT
    · iapply (OwnIdEntry_equiv id v_r').mpr
      iexists v_llbc', hv'
      isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
      iframe Hpt'; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfb]; iexact Hv'
  · icases (OwnValLoanFrac.lookup_shr_acc hshr hlook) $$ Hv with
      ⟨%u_llbc, %hu, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl, %hhl, %hfb, %hfl, %hctx⟩, Hu, Hclose⟩
    dsimp only [OwnShrPayload]
    icases Hu with ⟨%q_keep, %q_out, %v_in, %fl_in, %h, #Haddr, Hpay⟩
    obtain ⟨hq, hul, hSu, hflu⟩ := h
    have hu_eq : hu = hv_s := by
      have := hSu.symm.trans hS₀
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact this.2
    subst hu
    icases (persistent_entails_right (OwnShrPayload.addrAgree (GF := GF) v)) $$ Hpay with
      ⟨⟨#HN, #HT⟩, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.isLLBC (GF := GF))) $$ Hpay with ⟨%hllbc, Hpay⟩
    icases (persistent_entails_right (OwnShrPayload.fl_dom (GF := GF) v)) $$ Hpay with ⟨%hdom, Hpay⟩
    have hctx_none : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr) → fl_ctx ℓ = none := fun ℓ hℓ => by
      cases hc : fl_ctx ℓ with
      | none => rfl
      | some _ => exact absurd (hctx ℓ (by simp [hc])) (hcnt' ℓ hℓ)
    have hfl_none : ∀ ℓ, ℓ ∉ v.allLoansShr → fl_in ℓ = none := fun ℓ hℓ => by
      cases hc : fl_in ℓ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hc]))) hℓ
    have hLE : ∀ ℓ, LE id ℓ = optQpAdd (optQpAdd (FracMap.single ℓ₀ q_out.toShrFrac ℓ) (fl_in ℓ)) (fl_ctx ℓ) :=
      fun ℓ => by rw [hfl, hflu]; rfl
    have hG' : ∀ ℓ ∈ v.allLoansShr, fl_in ℓ = G ℓ := fun ℓ hm => by
      have hne0 : ℓ ≠ ℓ₀ := fun he => hℓ₀v (he ▸ hm)
      rw [← hG ℓ hm, hLE ℓ, hctx_none ℓ (.inr hm)]
      simp [FracMap.single, hne0]
    icases (OwnShrPayload.srvKeep (GF := GF) hpart hnd_v hnd_sp hdisj_sp hLs hSs G hG') $$ Hpay with
      ⟨%q', %fl', %u', ⟨%hqD, %hfl', %hstrip, %hsz, %hllbc'⟩, Hpay'⟩
    let D : NFrac := embedLoans (movedOnly v_k splits G) v_f
    have hqu : q_u = q' + q_out.addNFrac D := by
      apply Subtype.ext
      rw [hq]
      show q_keep.val + q_out.val = q'.val + (q_out.val + D)
      rw [hqD, NFrac.add_assoc, NFrac.add_comm D q_out.val]
    have hllbc_in : v_in.isLLBC = Bool.true := hllbc
    ihave Hw : OwnShrPayload (GF := GF) γt L S ρ q_u a_u fb_u
        (FracMap.add (FracMap.single ℓ₀ (q_out.addNFrac D).toShrFrac) fl')
        (.loanShr ℓ₀ v_k) (.loanShr (L ℓ₀) u') hv_s S_sym $$ [Haddr Hpay']
    · dsimp only [OwnShrPayload]
      iexists q', q_out.addNFrac D, u', fl'
      isplitl []
      · ipureintro; exact ⟨hqu, rfl, by rw [hstrip]; exact hSu, rfl⟩
      isplitl [Haddr]
      · iexact Haddr
      · iexact Hpay'
    have hsz' : (LLBC.Val.loanShr (L ℓ₀) u').sizeof = u_llbc.sizeof := by
      rw [hul]; simp only [LLBC.Val.sizeof, hsz]
    have hstrip' : (LLBC.Val.loanShr (L ℓ₀) u').stripShrLoans = u_llbc.stripShrLoans := by
      rw [hul]; simp only [LLBC.Val.stripShrLoans, hstrip]
    icases Hclose $$ %L %S %ρ %(.loanShr ℓ₀ v_k) %(.loanShr (L ℓ₀) u') %fb_u
      %(FracMap.add (FracMap.single ℓ₀ (q_out.addNFrac D).toShrFrac) fl') %v_r'
      %⟨hupd, hsz', hstrip', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ Hw with ⟨%v_llbc', %h', Hv'⟩
    obtain ⟨hvl', -, -⟩ := h'
    rw [hul] at hvl
    ihave Hpt' : LLBC.Iris.LUpd γt E (optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id) v_llbc') $$ [Hpt]
    · cases idRtLoc? uMap bMap id with
      | none => dsimp only [optPointsToLoc]; iapply LLBC.Iris.LUpd_intro; ipureintro; trivial
      | some loc =>
        dsimp only [optPointsToLoc]
        iapply (LLBC.Iris.ghost_update_inside_loanShr hvl hvl' (hllbc' hllbc_in) hsz) $$ Hpt
    unfold LLBC.Iris.LUpd
    iintro Hth
    imod Hpt' $$ Hth with ⟨Hth, Hpt'⟩
    imodintro
    iframe Hth
    iexists q_out, fl_ctx, fl', a_u
    isplitl []
    · ipureintro
      refine ⟨?_, hfl', hctx, fun ℓ h0 hm => ?_⟩
      · rw [hLE ℓ₀, hfl_none ℓ₀ hℓ₀v, hctx_none ℓ₀ (.inl rfl)]; simp [FracMap.single]
      · rw [hLE ℓ, hfl_none ℓ hm]; simp [FracMap.single, h0]
    isplitl []; · iexact Haddr
    isplitl []
    · iapply (TriplesAddrAgree.union (R := valShrTriples (.loanShr ℓ₀ v))
        (R₁ := fun ℓs p ℓ => ℓs = ℓ₀ ∧ valShrNodes v ℓ p) (R₂ := valShrTriples v) (fun _ _ _ h => h))
      isplitl []
      · iapply (TriplesAddrAgree.of_node hSu); iframe Haddr HN
      · iexact HT
    · iapply (OwnIdEntry_equiv id v_r').mpr
      iexists v_llbc', hv
      isplitl []; · ipureintro; exact ⟨hvar, hno', fun hb => hr (hbot ▸ hb)⟩
      iframe Hpt'; simp only [beq_self_eq_true, ↓reduceIte]; rw [hfb]; iexact Hv'

/-- Stage 1 of Wave 3B (template `rblg_node_update`). `Gf` = requirements of the fully-moved `v_f` loans. -/
theorem rblb_node_update {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {FE LE : Ident → FracMap} {FR FO : AbsId → FracMap} {ℓ₀ : Loan}
    {Ω Ω₁ Ω_s : State} {h : Hole} {v v_k v_f : Val} {u_s : LLBC.Val} {hv_s : DataVal} {a₀ : PL.Addr}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω_s v v_k v_f splits) (hnd_v : v.allLoansShr.Nodup)
    (hnd_sp : (splits.map Prod.snd).Nodup) (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (hS₀ : S ℓ₀ = some (u_s, hv_s)) (hm_f : ValMatchesLLBCShr L S ρ.vars v_f u_s hv_s S_sym)
    (hlook : Ω.lookup h = some (.loanShr ℓ₀ v)) (hupd : Ω.update h (.loanShr ℓ₀ v_k) = some Ω₁)
    (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hℓ₀v : ℓ₀ ∉ v.allLoansShr) (hℓ₀sp : ℓ₀ ∉ splits.map Prod.snd)
    (hfr_sp : ∀ p ∈ splits, ¬ Ω.containsLoan p.2)
    (hu : ∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Ω) (Gf : FracMap)
    (hGf_sp : ∀ ℓ, ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd → Gf ℓ = none)
    (hGf_e : ∀ ℓ ∈ v_f.allLoansShr, ℓ ∉ splits.map Prod.fst → ℓ ∉ splits.map Prod.snd →
      (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) → foldEnvFrac Ω.env LE ℓ = Gf ℓ) :
    (L ℓ₀ ↦addr a₀) ∗
      ([∗map] id ↦ w ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap FE LE id w) ∗
      OwnAbsList γt E L S S_sym ρ FR FO Ω.abs -∗
    LLBC.Iris.LUpd γt E iprop(
      ∃ LE₁ FR₁, ⌜Ω₁.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId ∧
          (∀ ℓ, (∃ id w, Ω₁ id = some w ∧ w.containsLoanShr ℓ = Bool.true) →
            (ℓ ≠ ℓ₀ ∧ ℓ ∉ splits.map Prod.snd ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE ℓ) ∨
            (ℓ = ℓ₀ ∧ (∃ id w, Ω id = some w ∧ w.containsLoanShr ℓ₀ = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ₀ =
                optQpAdd (foldEnvFrac Ω.env LE ℓ₀) (nfracToOpt (embedLoans Gf v_f))) ∨
            (ℓ ∈ splits.map Prod.snd ∧
              (∃ id w, Ω id = some w ∧ w.containsLoanShr (splitRen splits ℓ) = Bool.true) ∧
              foldEnvFrac Ω₁.env LE₁ ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))) ∧
          (∀ B ∈ Ω₁.abs, ∀ ℓ, B.containsLoanShr ℓ = Bool.true → ∃ B₀ ∈ Ω.abs, B₀.absId = B.absId ∧
            ((ℓ ≠ ℓ₀ ∧ (B₀.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.snd) ∧
                FR₁ B.absId ℓ = FR B₀.absId ℓ) ∨
             (ℓ = ℓ₀ ∧ B₀.containsLoanShr ℓ₀ = Bool.true ∧
               (∀ ℓ', (FR B₀.absId ℓ').isSome = Bool.true → B₀.containsLoanShr ℓ' = Bool.true) ∧
               FR₁ B.absId ℓ₀ = optQpAdd (FR B₀.absId ℓ₀) (nfracToOpt (embedLoans
                 (fun ℓ' => if ℓ' ∈ v_f.allLoansShr then FR B₀.absId ℓ' else none) v_f))))) ∧
          (h.insideAbs = Bool.false → ∃ id_r v_r' vh, Ω₁ id_r = some v_r' ∧
            v_r'.lookup vh = some (.loanShr ℓ₀ v_k) ∧ FR₁ = FR ∧
            ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true →
              LE₁ id_r ℓ = foldEnvFrac Ω.env LE (splitRen splits ℓ))⌝ ∗
        TriplesAddrAgree L S (valShrTriples (.loanShr ℓ₀ v)) ∗
        ([∗map] id ↦ w ∈ Ω₁.env, OwnIdEntry γt L S S_sym ρ.vars uMap bMap FE LE₁ id w) ∗
        OwnAbsList γt E L S S_sym ρ FR₁ FO Ω₁.abs) := by
  have huniq : h.UniqueAbsIn Ω := State.AllUniqueAbs.uniqueAbsIn hnd h
  obtain ⟨hsp_char, hk_v, hf_v, -⟩ := srv_loansShr_characterization hpart
  have hdisj := srv_loans_disjoint hpart hnd_v hnd_sp hdisj_sp
  have hdisj' : ∀ ℓ, v_f.containsLoanShr ℓ = Bool.true → v_k.containsLoanShr ℓ = Bool.false := fun ℓ hf => by
    cases hk : v_k.containsLoanShr ℓ
    · rfl
    · exact absurd hf (by rw [hdisj ℓ hk]; simp)
  have hfr_sp' : ∀ ℓ, ℓ ∈ splits.map Prod.snd → ¬ Ω.containsLoan ℓ := fun ℓ hm hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hfr_sp p hp hc
  have hsrc : ∀ ℓ, ℓ ∈ splits.map Prod.snd → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    rw [show splitRen splits p.2 = p.1 from origSplit_eq_of_mem hnd_sp hp]; exact (hsp_char p hp).1
  have hren_v : ∀ ℓ, ℓ ∈ v.allLoansShr → splitRen splits ℓ = ℓ := fun ℓ hm =>
    origSplit_eq_self_of_not_mem fun hs => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
  have hvk₀ : v_k.containsLoanShr ℓ₀ = Bool.false := by
    cases hc : v_k.containsLoanShr ℓ₀
    · rfl
    · exact False.elim ((hk_v ℓ₀ hc).elim hℓ₀v hℓ₀sp)
  have hpos : ∀ ℓ ∈ v.allLoansShr, 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ := fun ℓ hm => by
    have := (Val.containsLoanShr_iff_countLoanShr_pos).mp (Val.mem_allLoansShr_iff.mp hm)
    simp only [Val.countLoanShr]; split <;> omega
  have hz_vk : ∀ ℓ, ℓ ≠ ℓ₀ → v_k.containsLoanShr ℓ = Bool.false → (Val.loanShr ℓ₀ v_k).countLoanShr ℓ = 0 :=
    fun ℓ hne0 hnk => by
      have : ¬ 1 ≤ v_k.countLoanShr ℓ := fun h1 => by
        rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr h1] at hnk; cases hnk
      simp only [Val.countLoanShr, beq_false_of_ne hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hmoved : ∀ ℓ ∈ v.allLoansShr, v_k.containsLoanShr ℓ = Bool.false → ¬ Ω₁.containsLoanShr ℓ :=
    fun ℓ hm hnk => rblg_zero_of_update (hu ℓ) hlook hupd huniq (hpos ℓ hm)
      (hz_vk ℓ (fun he => hℓ₀v (he ▸ hm)) hnk)
  have hmoved_sp : ∀ ℓ ∈ splits.map Prod.snd, v_k.containsLoanShr ℓ = Bool.false →
      ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm hnk => by
    have hz : IsZeroOf (Val.countLoanShr ℓ) Ω := isZeroOf_countLoanShr_iff.mpr fun hc =>
      hfr_sp' ℓ hm (State.containsLoan_of_containsLoanShr hc)
    refine isZeroOf_countLoanShr_iff.mp (IsZeroOf.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hz hlook
      hupd huniq ?_)
    rw [hz_vk ℓ (fun he => hℓ₀sp (he ▸ hm)) hnk]; exact Nat.zero_le _
  cases hia : h.insideAbs with
  | false =>
    obtain ⟨id_r, v_r, v_r', _, hget, hvl, hvu, hΩ₁⟩ := id_lookup_update_of_insideAbs_false hia hlook hupd
    subst hΩ₁
    have hcnt : ∀ ℓ, v_r.countLoanShr ℓ ≤ 1 := fun ℓ => (hu ℓ).1 id_r v_r hget
    obtain ⟨-, hcnt'⟩ := rblg_node_counts hvl hcnt
    obtain ⟨v_r'', hupd'', hlk''⟩ := Val.update_lookup_self v_r (holeToValHole h) hvl (.loanShr ℓ₀ v_k)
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
    have hfresh_cls : ∀ ℓ ∈ splits.map Prod.snd, ∀ id w, Ω id = some w →
        w.containsLoanShr ℓ = Bool.false := fun ℓ hm id w hg => by
      cases hc : w.containsLoanShr ℓ
      · rfl
      · exact absurd (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩) (hfr_sp' ℓ hm)
    iintro ⟨#Haddr, Henv, Habs⟩
    icases (rblg_env_loanFrac_dom (GF := GF) (env := Ω.env)) $$ Henv with ⟨Henv, %hdom⟩
    icases (BI.BigSepM.bigSepM_delete (M := StateF) hget).1 $$ Henv with ⟨Hid, Hrest⟩
    ihave Hres := (rblb_entry_node (GF := GF) (γt := γt) (E := E) hLs hSs hpart hnd_v hnd_sp hdisj_sp hS₀
      hvl hvu hcnt (LE id_r) (fun _ _ => rfl)) $$ Hid
    unfold LLBC.Iris.LUpd
    iintro Hth
    imod Hres $$ Hth with ⟨Hth, Hres⟩
    icases Hres with ⟨%q, %c, %fl', %a₀', ⟨%hLE₀, %hfl', %hc, %hc_o⟩, _, #Hag, Hid'⟩
    let new : FracMap := FracMap.add (FracMap.add (FracMap.single ℓ₀
      (q.addNFrac (embedLoans (movedOnly v_k splits (LE id_r)) v_f)).toShrFrac) fl') c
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
    have hR : ∀ ℓ, (ℓ = ℓ₀ ∨ ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) →
        foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ = none := fun ℓ hℓ =>
      foldEnvFrac_eq_none_of_forall fun id w hg => by
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg; split at hg
        · cases hg
        · rename_i hne_id
          have hne' : id ≠ id_r := fun he => hne_id (by subst he; rfl)
          have hd := hdom id w hg ℓ
          have hwc : w.containsLoanShr ℓ = Bool.false := by
            rcases hℓ with h0 | hm | hs
            · exact hother ℓ (.inl h0) id w hne' hg
            · exact hother ℓ (.inr hm) id w hne' hg
            · exact hfresh_cls ℓ hs id w hg
          rw [hwc] at hd
          cases hl : LE id ℓ
          · rfl
          · rw [hl] at hd; cases hd
    have hLEr_fresh : ∀ ℓ ∈ splits.map Prod.snd, LE id_r ℓ = none := fun ℓ hm => by
      have hd := hdom id_r v_r hget ℓ
      rw [hfresh_cls ℓ hm id_r v_r hget] at hd
      cases hl : LE id_r ℓ
      · rfl
      · rw [hl] at hd; cases hd
    have hc_0 : c ℓ₀ = none := by
      cases hcl : c ℓ₀ with
      | none => rfl
      | some _ => exact absurd (hc ℓ₀ (by simp [hcl])) (hcnt' ℓ₀ (.inl rfl))
    have hc_none : ∀ ℓ, (ℓ ∈ v.allLoansShr ∨ ℓ ∈ splits.map Prod.snd) → c ℓ = none := fun ℓ hℓ => by
      rcases hℓ with hm | hs
      · cases hcl : c ℓ with
        | none => rfl
        | some _ => exact absurd (hc ℓ (by simp [hcl])) (hcnt' ℓ (.inr hm))
      · have h0 : ℓ ≠ ℓ₀ := fun he => hℓ₀sp (he ▸ hs)
        have hnv : ℓ ∉ v.allLoansShr := fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact hdisj_sp p hp hm
        rw [← hc_o ℓ h0 hnv]; exact hLEr_fresh ℓ hs
    have hfoldv : ∀ ℓ ∈ v.allLoansShr, foldEnvFrac Ω.env LE ℓ = LE id_r ℓ := fun ℓ hm => by
      rw [hdel, FracMap.add_apply, hR ℓ (.inr (.inl hm)), optQpAdd_none_right]
    have hD : embedLoans (movedOnly v_k splits (LE id_r)) v_f = embedLoans Gf v_f :=
      embedLoans_congr fun ℓ hf => by
        by_cases hsp : ℓ ∈ splits.map Prod.fst ∨ ℓ ∈ splits.map Prod.snd
        · rw [hGf_sp ℓ hsp]
          have hc' : v_k.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ splits.map Prod.fst ∨
              ℓ ∈ splits.map Prod.snd := .inr hsp
          simp only [movedOnly, hc', ↓reduceIte]
        · have hf1 : ℓ ∉ splits.map Prod.fst := fun h' => hsp (.inl h')
          have hs1 : ℓ ∉ splits.map Prod.snd := fun h' => hsp (.inr h')
          have hm : ℓ ∈ v.allLoansShr := (hf_v ℓ hf).resolve_right hs1
          simp only [movedOnly, hdisj' ℓ hf, hf1, hs1, Bool.false_eq_true, _root_.or_false, ↓reduceIte]
          rw [← hGf_e ℓ (Val.mem_allLoansShr_iff.mpr hf) hf1 hs1 ⟨id_r, v_r, hget, hr_cont ℓ (.inr hm)⟩,
            hfoldv ℓ hm]
    have hfold₁ : ∀ ℓ, foldEnvFrac (Ω.set id_r v_r').env (fun id' => if id' == id_r then new else LE id') ℓ =
        optQpAdd (new ℓ) (foldEnvFrac (Iris.Std.PartialMap.delete (M := StateF) Ω.env id_r) LE ℓ) :=
      fun ℓ => by dsimp only [State.set]; rw [hset]; rfl
    have hnew_vk : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → new ℓ = LE id_r (splitRen splits ℓ) := fun ℓ hck => by
      have h0 : ℓ ≠ ℓ₀ := fun he => by rw [he, hvk₀] at hck; cases hck
      simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h0, ↓reduceIte, optQpAdd_none_left,
        hfl', hck, hc_none ℓ (hk_v ℓ hck), optQpAdd_none_right]
    have hsk : ∀ ℓ, v_k.containsLoanShr ℓ = Bool.true → splitRen splits ℓ ∈ v.allLoansShr := fun ℓ hck =>
      (hk_v ℓ hck).elim (fun hm => (hren_v ℓ hm).symm ▸ hm) (hsrc ℓ)
    imodintro
    iframe Hth
    iexists (fun id' => if id' == id_r then new else LE id'), FR
    isplitl []
    · ipureintro
      refine ⟨rfl, fun ℓ ⟨id, w, hg, hcw⟩ => ?_, fun B hB ℓ hcl => ?_, fun _ => ?_⟩
      · have hcl₁ : (Ω.set id_r v_r').containsLoanShr ℓ := .inl ⟨id, w, hg, hcw⟩
        have hsrc_id : (id = id_r ∧ w = v_r') ∨ (id ≠ id_r ∧ Ω id = some w) := by
          by_cases hid : id = id_r
          · subst hid; rw [State.set_self] at hg; cases hg; exact .inl ⟨rfl, rfl⟩
          · rw [State.set_ne Ω v_r' hid] at hg; exact .inr ⟨hid, hg⟩
        by_cases h0 : ℓ = ℓ₀
        · subst h0
          refine .inr (.inl ⟨rfl, ⟨id_r, v_r, hget, hr_cont ℓ (.inl rfl)⟩, ?_⟩)
          rw [hfold₁, hR ℓ (.inl rfl), hdel, FracMap.add_apply, hR ℓ (.inl rfl), hLE₀]
          simp only [new, FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte, hfl', hvk₀,
            Bool.false_eq_true, hc_0, optQpAdd_none_right, hD]
          exact rblg_some_addNFrac q _
        · by_cases hs : ℓ ∈ splits.map Prod.snd
          · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
            · have hvk : v_k.containsLoanShr ℓ = Bool.true := by
                rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact hw.resolve_left h0
                · rw [hfresh_cls ℓ hs id v_r hget] at hw; cases hw
              refine .inr (.inr ⟨hs, ⟨id, v_r, hget, hr_cont _ (.inr (hsrc ℓ hs))⟩, ?_⟩)
              rw [hfold₁, hR ℓ (.inr (.inr hs)), optQpAdd_none_right, hnew_vk ℓ hvk,
                hfoldv _ (hsrc ℓ hs)]
            · rw [hfresh_cls ℓ hs id w hg'] at hcw; cases hcw
          · refine .inl ⟨h0, hs, ?_, ?_⟩
            · rcases hsrc_id with ⟨rfl, rfl⟩ | ⟨_, hg'⟩
              · rcases rblg_cls_of_update hvl hvu hcw with hw | hw
                · simp only [Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hw
                  exact ⟨id, v_r, hget, hr_cont ℓ (.inr ((hk_v ℓ (hw.resolve_left h0)).resolve_right hs))⟩
                · exact ⟨id, v_r, hget, hw⟩
              · exact ⟨id, w, hg', hcw⟩
            · rw [hfold₁, hdel, FracMap.add_apply]
              congr 1
              cases hvk : v_k.containsLoanShr ℓ
              · have hnv : ℓ ∉ v.allLoansShr := fun hm => hmoved ℓ hm hvk hcl₁
                simp only [new, FracMap.add_apply, FracMap.single_apply, beq_iff_eq, h0, ↓reduceIte,
                  optQpAdd_none_left, hfl', hvk, Bool.false_eq_true]
                exact (hc_o ℓ h0 hnv).symm
              · rw [hnew_vk ℓ hvk, hren_v ℓ ((hk_v ℓ hvk).resolve_right hs)]
      · have hno0 : B.containsLoanShr ℓ₀ = Bool.false :=
          rblg_env_hole_no_abs hia hlook huniq (hu ℓ₀) (by simp [Val.countLoanShr]) B hB
        exact ⟨B, hB, rfl, .inl ⟨(fun he => by rw [he, hno0] at hcl; cases hcl), .inl hcl, rfl⟩⟩
      · refine ⟨id_r, v_r', holeToValHole h, State.set_self Ω id_r v_r', hlk'', rfl, fun ℓ hck => ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hnew_vk ℓ hck, hfoldv _ (hsk ℓ hck)]
    isplitl []; · iexact Hag
    isplitl [Henv₁]; · iexact Henv₁
    · dsimp only [State.set]; iexact Habs
  | true =>
    have hmf : ∀ ℓ ∈ v_f.allLoansShr, ¬ Ω₁.containsLoanShr ℓ := fun ℓ hm => by
      have hfc := Val.mem_allLoansShr_iff.mp hm
      rcases hf_v ℓ hfc with hv' | hs
      · exact hmoved ℓ hv' (hdisj' ℓ hfc)
      · exact hmoved_sp ℓ hs (hdisj' ℓ hfc)
    iintro ⟨#Haddr, Henv, Habs⟩
    icases (rblb_abs_node (γt := γt) (E := E) (ρ := ρ) (FR := FR) (FO := FO)
      hpart hnd_v hnd_sp hdisj_sp hLs hSs hS₀ hm_f hia hlook hupd hnd hℓ₀v hℓ₀sp hfr_sp
      hmf) $$ [Haddr Habs] with ⟨%FR₁, ⟨%henv, %hids, %hNA⟩, #Hag, Habs₁⟩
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
      have hno0 : w.containsLoanShr ℓ₀ = Bool.false :=
        rblg_abs_hole_no_env hia hlook huniq (hu ℓ₀) (by simp [Val.countLoanShr]) id w hg'
      have h0 : ℓ ≠ ℓ₀ := fun he => by rw [he, hno0] at hc; cases hc
      have hcl : Ω.containsLoan ℓ := .inl ⟨id, w, hg', Val.containsLoan_of_containsLoanShr hc⟩
      exact .inl ⟨h0, fun hs => hfr_sp' ℓ hs hcl, ⟨id, w, hg', hc⟩, by rw [henv]⟩
    isplitl []; · iexact Hag
    rw [henv]; iframe Henv Habs₁

end NodeKeep

end LeanDev.LLBCSharp.IrisWP
