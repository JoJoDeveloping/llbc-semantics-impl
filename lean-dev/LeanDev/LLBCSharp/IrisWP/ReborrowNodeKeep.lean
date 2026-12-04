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


end NodeKeep

end LeanDev.LLBCSharp.IrisWP
