import LeanDev.LLBCSharp.IrisWP.ReborrowPayload

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

section ShiftIssued

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem posFrac_lt_of_step_eq {q q_c : PosFrac} {δ : LLBC.ValStep} {D_c : NFrac}
    (heq : (q.step δ).val = q_c.val + D_c) :
    ∀ p, ((NFrac.embedStep δ D_c).fn p).val < (q.val.fn p).val := by
  intro p
  cases p with
  | nil =>
    have hq := q.property []
    simpa [NFrac.embedStep] using hq
  | cons δ' rest =>
    by_cases hδ : δ' = δ
    · subst hδ
      have hfn := congrArg (fun (f : NFrac) => (f.fn rest).val) heq
      have hqc := q_c.property rest
      simp only [NFrac.add_fn, Qnn.add_val] at hfn
      have hd : ((NFrac.embedStep δ' D_c).fn (δ' :: rest)).val = (D_c.fn rest).val := by
        simp [NFrac.embedStep]
      have hs : (q.val.fn (δ' :: rest)).val = ((q.step δ').val.fn rest).val := rfl
      grind
    · have hq := q.property (δ' :: rest)
      have hd : ((NFrac.embedStep δ D_c).fn (δ' :: rest)).val = 0 := by
        simp [NFrac.embedStep, hδ]
      grind

private theorem posFrac_lt_of_pair_eq {q q₀ q₁ : PosFrac} {D₀ D₁ : NFrac}
    (h0 : (q.step .fst).val = q₀.val + D₀) (h1 : (q.step .snd).val = q₁.val + D₁) :
    ∀ p, (((NFrac.embedStep .fst D₀ + NFrac.embedStep .snd D₁).fn p)).val < (q.val.fn p).val := by
  intro p
  cases p with
  | nil =>
    have hq := q.property []
    have hd : (((NFrac.embedStep .fst D₀ + NFrac.embedStep .snd D₁).fn [])).val = 0 := by
      simp [NFrac.add_fn, NFrac.embedStep]
    grind
  | cons δ rest =>
    cases δ with
    | fst =>
      have hfn := congrArg (fun (f : NFrac) => (f.fn rest).val) h0
      have hq₀ := q₀.property rest
      simp only [NFrac.add_fn, Qnn.add_val] at hfn ⊢
      have h1' : ((NFrac.embedStep .fst D₀).fn (.fst :: rest)).val = (D₀.fn rest).val := by
        simp [NFrac.embedStep]
      have h2' : ((NFrac.embedStep .snd D₁).fn (.fst :: rest)).val = 0 := by
        simp [NFrac.embedStep]
      have hs : (q.val.fn (.fst :: rest)).val = ((q.step .fst).val.fn rest).val := rfl
      grind
    | snd =>
      have hfn := congrArg (fun (f : NFrac) => (f.fn rest).val) h1
      have hq₁ := q₁.property rest
      simp only [NFrac.add_fn, Qnn.add_val] at hfn ⊢
      have h1' : ((NFrac.embedStep .fst D₀).fn (.snd :: rest)).val = 0 := by
        simp [NFrac.embedStep]
      have h2' : ((NFrac.embedStep .snd D₁).fn (.snd :: rest)).val = (D₁.fn rest).val := by
        simp [NFrac.embedStep]
      have hs : (q.val.fn (.snd :: rest)).val = ((q.step .snd).val.fn rest).val := rfl
      grind
    | left =>
      have hq := q.property (.left :: rest)
      have hd : (((NFrac.embedStep .fst D₀ + NFrac.embedStep .snd D₁).fn (.left :: rest))).val = 0 := by
        simp [NFrac.add_fn, NFrac.embedStep]
      grind
    | right =>
      have hq := q.property (.right :: rest)
      have hd : (((NFrac.embedStep .fst D₀ + NFrac.embedStep .snd D₁).fn (.right :: rest))).val = 0 := by
        simp [NFrac.add_fn, NFrac.embedStep]
      grind
    | borrowMut =>
      have hq := q.property (.borrowMut :: rest)
      have hd : (((NFrac.embedStep .fst D₀ + NFrac.embedStep .snd D₁).fn (.borrowMut :: rest))).val = 0 := by
        simp [NFrac.add_fn, NFrac.embedStep]
      grind
    | loanShr =>
      have hq := q.property (.loanShr :: rest)
      have hd : (((NFrac.embedStep .fst D₀ + NFrac.embedStep .snd D₁).fn (.loanShr :: rest))).val = 0 := by
        simp [NFrac.add_fn, NFrac.embedStep]
      grind
    | loc =>
      have hq := q.property (.loc :: rest)
      have hd : (((NFrac.embedStep .fst D₀ + NFrac.embedStep .snd D₁).fn (.loc :: rest))).val = 0 := by
        simp [NFrac.add_fn, NFrac.embedStep]
      grind

private theorem posFrac_subOf_here_zero {q : PosFrac} {D : NFrac}
    (hlt : ∀ p, (D.fn p).val < (q.val.fn p).val) (hd : (D.fn []).val = 0) :
    (q.subOf D hlt).here = q.here := by
  apply Subtype.ext
  have hadd := congrArg (fun (f : NFrac) => (f.fn []).val) (PosFrac.subOf_add q D hlt)
  simp only [NFrac.add_fn, Qnn.add_val, hd] at hadd
  change ((q.subOf D hlt).val.fn []).val = (q.val.fn []).val
  grind

private theorem posFrac_subOf_step_eq {q q_c : PosFrac} {δ : LLBC.ValStep} {D D_c : NFrac}
    (hlt : ∀ p, (D.fn p).val < (q.val.fn p).val)
    (hd : D.step δ = D_c) (heq : (q.step δ).val = q_c.val + D_c) :
    (q.subOf D hlt).step δ = q_c := by
  apply Subtype.ext; ext p
  have h1 := congrArg (fun (f : NFrac) => (f.fn p).val)
    (PosFrac.subOf_add (q.step δ) (D.step δ) (fun p => hlt (δ :: p)))
  have h2 := congrArg (fun (f : NFrac) => (f.fn p).val) heq
  have h3 := congrArg (fun (f : NFrac) => (f.fn p).val) hd
  rw [PosFrac.subOf_step]
  simp only [NFrac.add_fn, Qnn.add_val] at h1 h2
  change (((q.step δ).subOf (D.step δ) _).val.fn p).val = (q_c.val.fn p).val
  grind

theorem OwnShrPayload.shiftIssued {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv}
    {S_sym : SymCtx} (G X : FracMap) :
    ∀ (w : Val) {q : PosFrac} {a : PL.Addr} {fb fl : FracMap} {u : LLBC.Val} {hv : DataVal},
      w.allLoansShr.Nodup →
      (∀ ℓ ∈ w.allLoansShr, fl ℓ = G ℓ) →
      (∀ ℓ ∈ w.allLoansShr, ∀ x, X ℓ = some x →
        ∃ g, G ℓ = some g ∧ ∀ p, (x.val.fn p).val < (g.val.fn p).val) →
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl w u hv S_sym ⊢
        ∃ (q' : PosFrac) (fl' : FracMap),
          ⌜q.val = q'.val + embedLoans X w ∧
           (∀ ℓ, fl' ℓ = if w.containsLoanShr ℓ = Bool.true
              then nfracToOpt (NFrac.sub (optToNFrac (G ℓ)) (optToNFrac (X ℓ))) else none)⌝ ∗
          OwnShrPayload γt L S ρ q' a fb fl' w u hv S_sym := by
  intro w
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    intro q a fb fl u hv _ _ _
    iintro H
    ihave %hdom := OwnShrPayload.fl_dom _ $$ H
    iexists q, fl
    iframe H
    ipureintro
    refine ⟨?_, fun ℓ => ?_⟩
    · simp [embedLoans]
    · simp only [Val.containsLoanShr, Bool.false_eq_true, ↓reduceIte]
      cases hfl : fl ℓ with
      | none => rfl
      | some _ => have := hdom ℓ (by simp [hfl]); simp [Val.containsLoanShr] at this
  | left w₀ τ ih =>
    intro q a fb fl u hv hnd hG hX
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases (ih hnd hG hX) $$ Hsub with ⟨%q_c, %fl', ⟨%heq_c, %hfl'⟩, Hsub'⟩
    have hlt := posFrac_lt_of_step_eq heq_c
    let D := NFrac.embedStep .left (embedLoans X w₀)
    let q' := q.subOf D hlt
    have hhere : q'.here = q.here := posFrac_subOf_here_zero hlt (by simp [NFrac.embedStep])
    have hstep : q'.step .left = q_c := posFrac_subOf_step_eq hlt (by ext p; rfl) heq_c
    iexists q', fl'
    isplitl []
    · ipureintro
      exact ⟨(PosFrac.subOf_add q D hlt).symm, hfl'⟩
    · iexists u₀, τ₁', h₀
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      rw [hhere, hstep]; iframe Htag Hsub' Hpad
  | right w₀ τ ih =>
    intro q a fb fl u hv hnd hG hX
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    icases (ih hnd hG hX) $$ Hsub with ⟨%q_c, %fl', ⟨%heq_c, %hfl'⟩, Hsub'⟩
    have hlt := posFrac_lt_of_step_eq heq_c
    let D := NFrac.embedStep .right (embedLoans X w₀)
    let q' := q.subOf D hlt
    have hhere : q'.here = q.here := posFrac_subOf_here_zero hlt (by simp [NFrac.embedStep])
    have hstep : q'.step .right = q_c := posFrac_subOf_step_eq hlt (by ext p; rfl) heq_c
    iexists q', fl'
    isplitl []
    · ipureintro
      exact ⟨(PosFrac.subOf_add q D hlt).symm, hfl'⟩
    · iexists u₀, τ₀', h₀
      isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
      rw [hhere, hstep]; iframe Htag Hsub' Hpad
  | borrowMut ℓ_m w₀ ih =>
    intro q a fb fl u hv hnd hG hX
    dsimp only [OwnShrPayload]
    iintro ⟨%a', %v_in, %heq, #Haddr, Hptr, Hsub⟩
    subst heq
    icases (ih hnd hG hX) $$ Hsub with ⟨%q_c, %fl', ⟨%heq_c, %hfl'⟩, Hsub'⟩
    have hlt := posFrac_lt_of_step_eq heq_c
    let D := NFrac.embedStep .borrowMut (embedLoans X w₀)
    let q' := q.subOf D hlt
    have hhere : q'.here = q.here := posFrac_subOf_here_zero hlt (by simp [NFrac.embedStep])
    have hstep : q'.step .borrowMut = q_c := posFrac_subOf_step_eq hlt (by ext p; rfl) heq_c
    iexists q', fl'
    isplitl []
    · ipureintro
      exact ⟨(PosFrac.subOf_add q D hlt).symm, hfl'⟩
    · iexists a', v_in
      isplitl []; · ipureintro; rfl
      iframe Haddr
      rw [hhere, hstep]; iframe Hptr Hsub'
  | pair w₀ w₁ ih₀ ih₁ =>
    intro q a fb fl u hv hnd hG hX
    simp only [Val.allLoansShr, List.nodup_append] at hnd
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    ihave %hdom₀ := OwnShrPayload.fl_dom w₀ $$ H₀
    ihave %hdom₁ := OwnShrPayload.fl_dom w₁ $$ H₁
    have hfl₁_none : ∀ ℓ ∈ w₀.allLoansShr, fl₁ ℓ = none := fun ℓ hm => by
      cases hf : fl₁ ℓ with
      | none => rfl
      | some _ =>
        have hc1 := Val.mem_allLoansShr_iff.mpr (hdom₁ ℓ (by simp [hf]))
        exact absurd rfl (hnd.2.2 ℓ hm ℓ hc1)
    have hfl₀_none : ∀ ℓ ∈ w₁.allLoansShr, fl₀ ℓ = none := fun ℓ hm => by
      cases hf : fl₀ ℓ with
      | none => rfl
      | some _ =>
        have hc0 := Val.mem_allLoansShr_iff.mpr (hdom₀ ℓ (by simp [hf]))
        exact absurd rfl (hnd.2.2 ℓ hc0 ℓ hm)
    have hG₀ : ∀ ℓ ∈ w₀.allLoansShr, fl₀ ℓ = G ℓ := fun ℓ hm => by
      have hg := hG ℓ (List.mem_append_left _ hm)
      rw [FracMap.add_apply, hfl₁_none ℓ hm, optQpAdd_none_right] at hg; exact hg
    have hG₁ : ∀ ℓ ∈ w₁.allLoansShr, fl₁ ℓ = G ℓ := fun ℓ hm => by
      have hg := hG ℓ (List.mem_append_right _ hm)
      rw [FracMap.add_apply, hfl₀_none ℓ hm, optQpAdd_none_left] at hg; exact hg
    have hX₀ := fun ℓ hm => hX ℓ (List.mem_append_left _ hm)
    have hX₁ := fun ℓ hm => hX ℓ (List.mem_append_right _ hm)
    icases (ih₀ hnd.1 hG₀ hX₀) $$ H₀ with ⟨%q₀, %fl₀', ⟨%heq₀, %hfl₀'⟩, H₀'⟩
    icases (ih₁ hnd.2.1 hG₁ hX₁) $$ H₁ with ⟨%q₁, %fl₁', ⟨%heq₁, %hfl₁'⟩, H₁'⟩
    have hlt := posFrac_lt_of_pair_eq heq₀ heq₁
    let D := NFrac.embedStep .fst (embedLoans X w₀) + NFrac.embedStep .snd (embedLoans X w₁)
    let q' := q.subOf D hlt
    have hstep0 : q'.step .fst = q₀ := posFrac_subOf_step_eq hlt (by
      ext p; simp [NFrac.step, NFrac.add_fn, NFrac.embedStep]) heq₀
    have hstep1 : q'.step .snd = q₁ := posFrac_subOf_step_eq hlt (by
      ext p; simp [NFrac.step, NFrac.add_fn, NFrac.embedStep]) heq₁
    iexists q', FracMap.add fl₀' fl₁'
    isplitl []
    · ipureintro
      refine ⟨(PosFrac.subOf_add q D hlt).symm, fun ℓ => ?_⟩
      rw [FracMap.add_apply, hfl₀' ℓ, hfl₁' ℓ]
      simp only [Val.containsLoanShr, Bool.or_eq_true]
      cases hc0 : w₀.containsLoanShr ℓ <;> cases hc1 : w₁.containsLoanShr ℓ
      · rfl
      · simp [optQpAdd_none_left]
      · simp [optQpAdd_none_right]
      · exact False.elim (hnd.2.2 ℓ (Val.mem_allLoansShr_iff.mpr hc0) ℓ (Val.mem_allLoansShr_iff.mpr hc1) rfl)
    · iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀', fl₁'
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      rw [hstep0, hstep1]; iframe H₀' H₁'
  | loanShr ℓ₀ w₀ ih =>
    intro q a fb fl u hv hnd hG hX
    simp only [Val.allLoansShr, List.nodup_cons] at hnd
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
    rcases hp with ⟨hq, rfl, hS, rfl⟩
    ihave %hdom := OwnShrPayload.fl_dom w₀ $$ Hsub
    have hfl_in₀ : fl_in ℓ₀ = none := by
      cases hf : fl_in ℓ₀ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ₀ (by simp [hf]))) hnd.1
    have hG0 : G ℓ₀ = some q_o.toShrFrac := by
      have hg := hG ℓ₀ List.mem_cons_self
      rw [FracMap.add_apply, hfl_in₀, optQpAdd_none_right, FracMap.single_apply, beq_self_eq_true] at hg
      exact hg.symm
    have hG_in : ∀ ℓ ∈ w₀.allLoansShr, fl_in ℓ = G ℓ := fun ℓ hm => by
      have hne : ℓ ≠ ℓ₀ := fun e => hnd.1 (e ▸ hm)
      have hg := hG ℓ (List.mem_cons_of_mem _ hm)
      rw [FracMap.add_apply, FracMap.single_apply, beq_false_of_ne hne] at hg
      simpa [optQpAdd_none_left] using hg
    icases (ih hnd.2 hG_in (fun ℓ hm => hX ℓ (List.mem_cons_of_mem _ hm))) $$ Hsub with
      ⟨%q_k', %fl_in', ⟨%heq_k, %hfl_in'⟩, Hsub'⟩
    have ⟨q_o', hqo_eq, hqo_sub⟩ : ∃ q_o' : PosFrac,
        q_o.val = q_o'.val + optToNFrac (X ℓ₀) ∧
        some q_o'.toShrFrac = nfracToOpt (NFrac.sub (optToNFrac (G ℓ₀)) (optToNFrac (X ℓ₀))) := by
      have hn : ∀ qp : PosFrac, some qp.toShrFrac = nfracToOpt qp.val := fun qp => by
        dsimp only [nfracToOpt]
        by_cases h : ∃ p, 0 < (qp.val.fn p).val
        · simp only [h, ↓reduceDIte]; rfl
        · exact absurd ⟨[], qp.property []⟩ h
      cases hX0 : X ℓ₀ with
      | none =>
        refine ⟨q_o, by simp, ?_⟩
        rw [hG0]; simpa [optToNFrac, NFrac.sub_zero] using hn q_o
      | some x =>
        obtain ⟨g, hg, hlt⟩ := hX ℓ₀ List.mem_cons_self x hX0
        rw [hG0] at hg; cases hg
        let q_o' := q_o.subOf x.val hlt
        refine ⟨q_o', (PosFrac.subOf_add q_o x.val hlt).symm, ?_⟩
        rw [hG0]; exact hn q_o'
    let q' := q_k' + q_o'
    let fl' := FracMap.add (FracMap.single ℓ₀ q_o'.toShrFrac) fl_in'
    iexists q', fl'
    isplitl []
    · ipureintro
      refine ⟨?_, fun ℓ => ?_⟩
      · subst hq
        rw [show (q_k + q_o).val = q_k.val + q_o.val from rfl,
          show q'.val = q_k'.val + q_o'.val from rfl, heq_k, hqo_eq]
        dsimp only [embedLoans]; ext p
        simp only [NFrac.add_fn, Qnn.add_val]; grind
      · rw [show fl' ℓ = optQpAdd (FracMap.single ℓ₀ q_o'.toShrFrac ℓ) (fl_in' ℓ) from FracMap.add_apply _ _ ℓ]
        rw [hfl_in' ℓ]
        by_cases he : ℓ = ℓ₀
        · subst he
          have hc0 : w₀.containsLoanShr ℓ = Bool.false := by
            cases hc : w₀.containsLoanShr ℓ with
            | false => rfl
            | true => exact absurd (Val.mem_allLoansShr_iff.mpr hc) hnd.1
          simp [Val.containsLoanShr, hc0, hqo_sub]
        · simp [Val.containsLoanShr, beq_false_of_ne he]
    · iexists q_k', q_o', v_in, fl_in'
      iframe Haddr Hsub'
      ipureintro; exact ⟨rfl, rfl, hS, rfl⟩

end ShiftIssued

end LeanDev.LLBCSharp.IrisWP
