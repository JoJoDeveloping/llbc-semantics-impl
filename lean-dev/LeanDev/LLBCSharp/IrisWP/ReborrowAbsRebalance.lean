import LeanDev.LLBCSharp.IrisWP.SharedReborrowBase

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

section AbsRebalance

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem optShrTok_relabel {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ_a ℓ_b : Loan}
    (hL : L ℓ_b = L ℓ_a) (hS : S ℓ_b = S ℓ_a) (q : Option ShrFrac) :
    optShrTok (GF := GF) γt L S ℓ_b q ⊣⊢ optShrTok γt L S ℓ_a q := by
  cases q with
  | none => exact .rfl
  | some q' => simp only [optShrTok, hL, hS]; exact .rfl

private theorem rblg_rebalance_one {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ℓ_A ℓ_X : Loan}
    (hL : L ℓ_X = L ℓ_A) (hS : S ℓ_X = S ℓ_A) {a₁ b₁ a₂ b₂ : Option ShrFrac}
    (hadd : optQpAdd a₁ b₁ = optQpAdd a₂ b₂) :
    optShrTok (GF := GF) γt L S ℓ_A a₁ ∗ optShrTok (GF := GF) γt L S ℓ_X b₁ ⊢
      optShrTok (GF := GF) γt L S ℓ_A a₂ ∗ optShrTok (GF := GF) γt L S ℓ_X b₂ := by
  iintro ⟨Ha, Hb⟩
  ihave Hb' := (optShrTok_relabel hL hS b₁).1 $$ Hb
  ihave Hm := (optShrTok_split γt L S ℓ_A a₁ b₁).2 $$ [Ha Hb']
  · iframe Ha Hb'
  rw [hadd]
  icases (optShrTok_split γt L S ℓ_A a₂ b₂).1 $$ Hm with ⟨Ha', Hb''⟩
  isplitl [Ha']; · iexact Ha'
  · iapply (optShrTok_relabel hL hS b₂).2 $$ Hb''

private theorem rblg_rebalance_pairs {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    (xs : List (Loan × Loan))
    (hnd₁ : (xs.map Prod.fst).Nodup) (hnd₂ : (xs.map Prod.snd).Nodup)
    (hLS : ∀ p ∈ xs, L p.2 = L p.1 ∧ S p.2 = S p.1) :
    ∀ {K K' g g' : FracMap} {lsK lsG : List Loan},
      lsK.Nodup → (∀ ℓ, (K ℓ).isSome = Bool.true → ℓ ∈ lsK) →
      lsG.Nodup → (∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ lsG) →
      (∀ ℓ, ℓ ∉ xs.map Prod.fst → K' ℓ = K ℓ) →
      (∀ ℓ, ℓ ∉ xs.map Prod.snd → g' ℓ = g ℓ) →
      (∀ p ∈ xs, optQpAdd (K p.1) (g p.2) = optQpAdd (K' p.1) (g' p.2)) →
      shrTokBag (GF := GF) γt L S K lsK ∗ shrTokBag (GF := GF) γt L S g lsG ⊢
        (∃ lsK', ⌜lsK'.Nodup ∧ ∀ ℓ, (K' ℓ).isSome = Bool.true → ℓ ∈ lsK'⌝ ∗
          shrTokBag γt L S K' lsK') ∗
        (∃ lsG', ⌜lsG'.Nodup ∧ ∀ ℓ, (g' ℓ).isSome = Bool.true → ℓ ∈ lsG'⌝ ∗
          shrTokBag γt L S g' lsG') := by
  induction xs with
  | nil =>
    intro K K' g g' lsK lsG hndK hcovK hndG hcovG hK hg hbal
    have heqK : K' = K := funext fun ℓ => hK ℓ (by simp)
    have heqG : g' = g := funext fun ℓ => hg ℓ (by simp)
    subst heqK; subst heqG
    iintro ⟨HK, HG⟩
    isplitl [HK]
    · iexists lsK; isplitl []; · ipureintro; exact ⟨hndK, hcovK⟩
      · iexact HK
    · iexists lsG; isplitl []; · ipureintro; exact ⟨hndG, hcovG⟩
      · iexact HG
  | cons p rest ih =>
    rcases p with ⟨ℓ_A, ℓ_X⟩
    simp only [List.map_cons, List.nodup_cons] at hnd₁ hnd₂
    have hLS_rest := fun q hq => hLS q (List.mem_cons_of_mem _ hq)
    intro K K' g g' lsK lsG hndK hcovK hndG hcovG hK hg hbal
    let K_no : FracMap := fun ℓ => if ℓ == ℓ_A then none else K ℓ
    let g_no : FracMap := fun ℓ => if ℓ == ℓ_X then none else g ℓ
    let K_tgt : FracMap := fun ℓ => if ℓ == ℓ_A then none else K' ℓ
    let g_tgt : FracMap := fun ℓ => if ℓ == ℓ_X then none else g' ℓ
    have hcovK_no : ∀ ℓ, (K_no ℓ).isSome = Bool.true → ℓ ∈ lsK := fun ℓ hs => by
      refine hcovK ℓ ?_; dsimp only [K_no] at hs; split at hs <;> simp_all
    have hcovG_no : ∀ ℓ, (g_no ℓ).isSome = Bool.true → ℓ ∈ lsG := fun ℓ hs => by
      refine hcovG ℓ ?_; dsimp only [g_no] at hs; split at hs <;> simp_all
    have hK_no : ∀ ℓ, ℓ ∉ rest.map Prod.fst → K_tgt ℓ = K_no ℓ := fun ℓ hn => by
      by_cases he : ℓ = ℓ_A
      · subst he; simp [K_tgt, K_no]
      · simp [K_tgt, K_no, he, hK ℓ (by simp [List.mem_cons, he, hn])]
    have hg_no : ∀ ℓ, ℓ ∉ rest.map Prod.snd → g_tgt ℓ = g_no ℓ := fun ℓ hn => by
      by_cases he : ℓ = ℓ_X
      · subst he; simp [g_tgt, g_no]
      · simp [g_tgt, g_no, he, hg ℓ (by simp [List.mem_cons, he, hn])]
    have hbal_rest : ∀ q ∈ rest, optQpAdd (K_no q.1) (g_no q.2) = optQpAdd (K_tgt q.1) (g_tgt q.2) :=
      fun q hq => by
        have h1 : q.1 ≠ ℓ_A := fun e => hnd₁.1 (e ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
        have h2 : q.2 ≠ ℓ_X := fun e => hnd₂.1 (e ▸ List.mem_map.mpr ⟨_, hq, rfl⟩)
        simp only [K_no, g_no, K_tgt, g_tgt, beq_false_of_ne h1, beq_false_of_ne h2,
          Bool.false_eq_true, ↓reduceIte]
        exact hbal q (List.mem_cons_of_mem _ hq)
    iintro ⟨HK, HG⟩
    icases (shrTokBag_extract_opt γt L S ℓ_A hndK hcovK) $$ HK with ⟨HA, HK_no⟩
    icases (shrTokBag_extract_opt γt L S ℓ_X hndG hcovG) $$ HG with ⟨HX, HG_no⟩
    have hLS₀ := hLS (ℓ_A, ℓ_X) List.mem_cons_self
    icases (rblg_rebalance_one hLS₀.1 hLS₀.2 (hbal _ List.mem_cons_self)) $$ [HA HX] with ⟨HA', HX'⟩
    · iframe HA HX
    icases (ih hnd₁.2 hnd₂.2 hLS_rest hndK hcovK_no hndG hcovG_no hK_no hg_no hbal_rest) $$ [HK_no HG_no] with
      ⟨⟨%lsK₁, ⟨%hndK₁, %hcovK₁⟩, HK₁⟩, ⟨%lsG₁, ⟨%hndG₁, %hcovG₁⟩, HG₁⟩⟩
    · isplitl [HK_no]
      · rw [show K_no = fun ℓ' => if ℓ' == ℓ_A then none else K ℓ' from rfl]; iexact HK_no
      · rw [show g_no = fun ℓ' => if ℓ' == ℓ_X then none else g ℓ' from rfl]; iexact HG_no
    isplitl [HA' HK₁]
    · iexists (if ℓ_A ∈ lsK₁ then lsK₁ else ℓ_A :: lsK₁)
      iapply (shrTokBag_deposit_opt γt L S (f := K') ℓ_A hndK₁ fun ℓ hne hs =>
        hcovK₁ ℓ (by simpa [K_tgt, hne] using hs))
      rw [show (fun ℓ' => if ℓ' == ℓ_A then none else K' ℓ') = K_tgt from rfl]
      iframe HA' HK₁
    · iexists (if ℓ_X ∈ lsG₁ then lsG₁ else ℓ_X :: lsG₁)
      iapply (shrTokBag_deposit_opt γt L S (f := g') ℓ_X hndG₁ fun ℓ hne hs =>
        hcovG₁ ℓ (by simpa [g_tgt, hne] using hs))
      rw [show (fun ℓ' => if ℓ' == ℓ_X then none else g' ℓ') = g_tgt from rfl]
      iframe HX' HG₁

theorem rblg_abs_rebalance {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {ℓ₁ : Loan} {a₁ : PL.Addr} {u_s : LLBC.Val} {hv_s : DataVal} (hS₁ : S ℓ₁ = some (u_s, hv_s)) {v_k : Val}
    (hnb : valNoBorrowMutNode v_k = Bool.true) (hm : ValMatchesLLBCShr L S ρ v_k u_s hv_s S_sym)
    (hnd : v_k.allLoansShr.Nodup) (hℓ₁k : ℓ₁ ∉ v_k.allLoansShr)
    (xs : List (Loan × Loan))
    (hxs_A : ∀ p ∈ xs, p.1 ∈ v_k.allLoansShr) (hxs_X : ∀ p ∈ xs, p.2 ∉ v_k.allLoansShr ∧ p.2 ≠ ℓ₁)
    (hxs_nd₁ : (xs.map Prod.fst).Nodup) (hxs_nd₂ : (xs.map Prod.snd).Nodup)
    (hxs_LS : ∀ p ∈ xs, L p.2 = L p.1 ∧ S p.2 = S p.1)
    {Y : Option ShrFrac} {K K' g g' : FracMap}
    (hK : ∀ ℓ, ℓ ∉ xs.map Prod.fst → K' ℓ = K ℓ)
    (hbal : ∀ p ∈ xs, optQpAdd (K p.1) (g p.2) = optQpAdd (K' p.1) (g' p.2))
    (hg₁ : g ℓ₁ = optQpAdd Y (nfracToOpt (embedLoans K v_k)))
    (hg'₁ : g' ℓ₁ = optQpAdd Y (nfracToOpt (embedLoans K' v_k)))
    (hgo : ∀ ℓ, ℓ ≠ ℓ₁ → ℓ ∉ xs.map Prod.snd → g' ℓ = g ℓ) :
    (L ℓ₁ ↦addr a₁) ∗ NodesAddrAgree L a₁ u_s (valShrNodes v_k) ⊢@{IProp GF}
      ∀ ls, ⌜ls.Nodup ∧ ∀ ℓ, (g ℓ).isSome = Bool.true → ℓ ∈ ls⌝ -∗
        shrTokBag γt L S g ls ={E}=∗
          ∃ ls', ⌜ls'.Nodup ∧ ∀ ℓ, (g' ℓ).isSome = Bool.true → ℓ ∈ ls'⌝ ∗ shrTokBag γt L S g' ls' := by
  let K₀ : FracMap := fun ℓ => if ℓ ∈ v_k.allLoansShr then K ℓ else none
  let K₀' : FracMap := fun ℓ => if ℓ ∈ v_k.allLoansShr then K' ℓ else none
  have hembK : embedLoans K v_k = embedLoans K₀ v_k :=
    embedLoans_congr fun ℓ hc => by simp [K₀, Val.mem_allLoansShr_iff.mpr hc]
  have hembK' : embedLoans K' v_k = embedLoans K₀' v_k :=
    embedLoans_congr fun ℓ hc => by simp [K₀', Val.mem_allLoansShr_iff.mpr hc]
  have hcovK : ∀ ℓ, (K₀ ℓ).isSome = Bool.true → ℓ ∈ v_k.allLoansShr := fun ℓ hs => by
    dsimp only [K₀] at hs; split at hs <;> simp_all
  have hcovK' : ∀ ℓ, (K₀' ℓ).isSome = Bool.true → ℓ ∈ v_k.allLoansShr := fun ℓ hs => by
    dsimp only [K₀'] at hs; split at hs <;> simp_all
  let g_rest : FracMap := fun ℓ => if ℓ == ℓ₁ then none else g ℓ
  let g'_rest : FracMap := fun ℓ => if ℓ == ℓ₁ then none else g' ℓ
  iintro ⟨#Haddr, #HN⟩ %ls ⟨%hls, %hcov⟩ Hbag
  icases (shrTokBag_extract_opt γt L S ℓ₁ hls hcov) $$ Hbag with ⟨Htok₁, Hrest⟩
  icases optShrTok_cells_equiv (GF := GF) γt L S ℓ₁ a₁ u_s hv_s (g ℓ₁) $$ Haddr %hS₁ with ⟨Hc₁, _⟩
  ihave Hc := Hc₁ $$ Htok₁
  rw [hg₁, optToNFrac_add, optToNFrac_nfracToOpt, hembK]
  icases (shrValCellsN_add (GF := GF) γt (optToNFrac Y) (embedLoans K₀ v_k) a₁ u_s).mp $$ Hc with ⟨HcY, HcK⟩
  icases (shrValCellsN_embedLoans_equiv (GF := GF) (γt := γt) K₀ v_k hnb hm) $$ HN with ⟨Hmp, _⟩
  ihave HL := Hmp $$ HcK
  ihave HbagK := (shrTokBag_eq_bigSepL (GF := GF) (γt := γt) (L := L) (S := S) K₀ v_k.allLoansShr).mpr $$ HL
  have hcov_rest : ∀ ℓ, (g_rest ℓ).isSome = Bool.true → ℓ ∈ ls := fun ℓ hs => by
    refine hcov ℓ ?_; dsimp only [g_rest] at hs; split at hs <;> simp_all
  have hK₀ : ∀ ℓ, ℓ ∉ xs.map Prod.fst → K₀' ℓ = K₀ ℓ := fun ℓ hn => by
    by_cases hm : ℓ ∈ v_k.allLoansShr <;> simp [K₀, K₀', hm, hK ℓ hn]
  have hg_rest : ∀ ℓ, ℓ ∉ xs.map Prod.snd → g'_rest ℓ = g_rest ℓ := fun ℓ hn => by
    by_cases h1 : ℓ = ℓ₁
    · subst h1; simp [g_rest, g'_rest]
    · simp [g_rest, g'_rest, h1, hgo ℓ h1 hn]
  have hbal_rest : ∀ p ∈ xs, optQpAdd (K₀ p.1) (g_rest p.2) = optQpAdd (K₀' p.1) (g'_rest p.2) :=
    fun p hp => by
      simp only [K₀, K₀', hxs_A p hp, ↓reduceIte, g_rest, g'_rest, beq_false_of_ne (hxs_X p hp).2,
        Bool.false_eq_true]
      exact hbal p hp
  icases (rblg_rebalance_pairs xs hxs_nd₁ hxs_nd₂ hxs_LS hnd hcovK hls hcov_rest hK₀ hg_rest hbal_rest) $$
      [HbagK Hrest] with
    ⟨⟨%lsK', ⟨%hndK', %hcovK_sub⟩, HbagK'⟩, ⟨%lsG', ⟨%hndG', %hcovG_sub⟩, Hrest'⟩⟩
  · isplitl [HbagK]
    · iexact HbagK
    · rw [show g_rest = fun ℓ' => if ℓ' == ℓ₁ then none else g ℓ' from rfl]; iexact Hrest
  ihave HbagK_re := (shrTokBag_relist (GF := GF) hndK' hnd hcovK_sub hcovK').1 $$ HbagK'
  ihave HL' := (shrTokBag_eq_bigSepL (GF := GF) (γt := γt) (L := L) (S := S) K₀' v_k.allLoansShr).mp $$ HbagK_re
  icases (shrValCellsN_embedLoans_equiv (GF := GF) (γt := γt) K₀' v_k hnb hm) $$ HN with ⟨_, Hmpr⟩
  ihave HcK' := Hmpr $$ HL'
  ihave Hc' := (shrValCellsN_add (GF := GF) γt (optToNFrac Y) (embedLoans K₀' v_k) a₁ u_s).mpr $$ [HcY HcK']
  · iframe HcY HcK'
  rw [← hembK', ← optToNFrac_nfracToOpt (embedLoans K' v_k), ← optToNFrac_add, ← hg'₁]
  icases optShrTok_cells_equiv (GF := GF) γt L S ℓ₁ a₁ u_s hv_s (g' ℓ₁) $$ Haddr %hS₁ with ⟨_, Hmk₁⟩
  ihave Htok₁' := Hmk₁ $$ Hc'
  imodintro
  iexists (if ℓ₁ ∈ lsG' then lsG' else ℓ₁ :: lsG')
  iapply (shrTokBag_deposit_opt γt L S (f := g') ℓ₁ hndG' fun ℓ hne hs =>
    hcovG_sub ℓ (by simpa [g'_rest, hne] using hs))
  rw [show (fun ℓ' => if ℓ' == ℓ₁ then none else g' ℓ') = g'_rest from rfl]
  iframe Htok₁' Hrest'

end AbsRebalance

end LeanDev.LLBCSharp.IrisWP
