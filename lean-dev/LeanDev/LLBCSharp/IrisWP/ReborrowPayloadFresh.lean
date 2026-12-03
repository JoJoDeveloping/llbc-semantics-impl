import LeanDev.LLBCSharp.IrisWP.ReborrowPayload

namespace LeanDev.LLBCSharp.IrisWP

open Iris Iris.BI
open LeanDev.LLBCSharp

section SrvFresh

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem movedOnly_congr_at {v₁ v₂ : Val} {sp₁ sp₂ : List (Loan × Loan)} {G : FracMap} {ℓ : Loan}
    (h : (v₁.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ sp₁.map Prod.fst ∨ ℓ ∈ sp₁.map Prod.snd) ↔
         (v₂.containsLoanShr ℓ = Bool.true ∨ ℓ ∈ sp₂.map Prod.fst ∨ ℓ ∈ sp₂.map Prod.snd)) :
    movedOnly v₁ sp₁ G ℓ = movedOnly v₂ sp₂ G ℓ := by
  dsimp only [movedOnly]
  split <;> split
  · rfl
  · next h1 h2 => exact False.elim (h2 (h.mp h1))
  · next h1 h2 => exact False.elim (h1 (h.mpr h2))
  · rfl

private theorem posFrac_lt_of_step_eq {q q_c : PosFrac} {δ : LLBC.ValStep} {D_c : NFrac}
    (heq : (q.step δ).val = q_c.val + D_c) :
    ∀ p, ((NFrac.embedStep δ D_c).fn p).val < (q.val.fn p).val := by
  intro p
  cases p with
  | nil => simpa [NFrac.embedStep] using q.property []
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

theorem OwnShrPayload.srvFresh {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {Ω : State}
    {S_sym : SymCtx} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hnd : v.allLoansShr.Nodup) (hnd_sp : (splits.map Prod.snd).Nodup)
    (hdisj_sp : ∀ p ∈ splits, p.2 ∉ v.allLoansShr)
    (hLs : ∀ p ∈ splits, L p.2 = L p.1) (hSs : ∀ p ∈ splits, S p.2 = S p.1)
    (G : FracMap) :
    ∀ {q : PosFrac} {a : PL.Addr} {fb fl : FracMap} {u : LLBC.Val} {hv : DataVal},
      SrvBound ρ v_f hv →
      (∀ ℓ ∈ v.allLoansShr, fl ℓ = G ℓ) →
      OwnShrPayload (GF := GF) γt L S ρ q a fb fl v u hv S_sym ⊢
        ∃ (q' : PosFrac) (fl' : FracMap) (u' : LLBC.Val),
          ⌜q.val = q'.val + embedLoans (movedOnly v_f splits G) v_k ∧
           (∀ ℓ, fl' ℓ = if v_f.containsLoanShr ℓ = Bool.true then G (splitRen splits ℓ) else none) ∧
           u'.stripShrLoans = u.stripShrLoans ∧ u'.sizeof = u.sizeof ∧
           (u.isLLBC = Bool.true → u'.isLLBC = Bool.true)⌝ ∗
          OwnShrPayload γt L S ρ q' a fb fl' v_f u' hv S_sym := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ =>
    intro q a fb fl u hv _ _
    iintro H
    ihave %hdom := OwnShrPayload.fl_dom _ $$ H
    iexists q, fl, u
    iframe H
    ipureintro
    refine ⟨by simp [embedLoans], fun ℓ => ?_, rfl, rfl, id⟩
    simp only [Val.containsLoanShr, Bool.false_eq_true, ↓reduceIte]
    cases hfl : fl ℓ with
    | none => rfl
    | some _ => have := hdom ℓ (by simp [hfl]); simp [Val.containsLoanShr] at this
  | @sym w σ τ hplain _ _ hty =>
    intro q a fb fl u hv hb _
    cases hb with
    | sym hl =>
      iintro H
      icases (ownShrPayload_plain_cells (hasPlainTy_of_isPlainVal hplain)) $$ H with ⟨%⟨hpt, hfb, hfl⟩, Hc⟩
      rw [hty] at hpt
      have hemb : embedLoans (movedOnly (.sym σ τ) [] G) w = 0 :=
        embedLoans_eq_zero fun ℓ hc => by
          have := Val.containsLoan_of_containsLoanShr hc
          rw [(rb_plain_props hplain).2 ℓ] at this; cases this
      iexists q, fl, u
      isplitl []
      · ipureintro
        exact ⟨by rw [hemb, NFrac.add_zero], fun ℓ => by simp [Val.containsLoanShr, hfl], rfl, rfl, id⟩
      · dsimp only [OwnShrPayload]
        isplitl []; · ipureintro; exact ⟨hl, hpt, hpt.sizeof_eq, hfb, hfl⟩
        · iexact Hc
  | @left w_s w_k w_f τ sp _ ih =>
    intro q a fb fl u hv hb hG
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₁', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hb with
    | left _ hb₀ =>
      icases (ih hnd hnd_sp hdisj_sp hLs hSs hb₀ hG) $$ Hsub with
        ⟨%q_c, %fl', %u₀', ⟨%heq_c, %hfl', %hstr, %hsiz, %hllbc⟩, Hsub'⟩
      have hmo : movedOnly (.left w_f τ) sp G = movedOnly w_f sp G := rfl
      rw [← hmo] at heq_c
      have hlt := posFrac_lt_of_step_eq heq_c
      let D := NFrac.embedStep .left (embedLoans (movedOnly (.left w_f τ) sp G) w_k)
      let q' := q.subOf D hlt
      have hhere : q'.here = q.here := posFrac_subOf_here_zero hlt (by simp [NFrac.embedStep])
      have hstep : q'.step .left = q_c := posFrac_subOf_step_eq hlt (by ext p; rfl) heq_c
      iexists q', fl', .left u₀' τ₁'
      isplitl []
      · ipureintro
        refine ⟨(PosFrac.subOf_add q D hlt).symm, hfl', ?_, ?_, fun h => ?_⟩
        · simp [LLBC.Val.stripShrLoans, hstr]
        · simp [LLBC.Val.sizeof, hsiz]
        · simpa [LLBC.Val.isLLBC] using hllbc h
      · iexists u₀', τ₁', h₀
        isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
        rw [hhere, hstep, hsiz]; iframe Htag Hsub' Hpad
  | @right w_s w_k w_f τ sp _ ih =>
    intro q a fb fl u hv hb hG
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %τ₀', %h₀, %hp, Htag, Hsub, Hpad⟩
    rcases hp with ⟨rfl, hsz, rfl⟩
    cases hb with
    | right _ hb₀ =>
      icases (ih hnd hnd_sp hdisj_sp hLs hSs hb₀ hG) $$ Hsub with
        ⟨%q_c, %fl', %u₀', ⟨%heq_c, %hfl', %hstr, %hsiz, %hllbc⟩, Hsub'⟩
      have hmo : movedOnly (.right w_f τ) sp G = movedOnly w_f sp G := rfl
      rw [← hmo] at heq_c
      have hlt := posFrac_lt_of_step_eq heq_c
      let D := NFrac.embedStep .right (embedLoans (movedOnly (.right w_f τ) sp G) w_k)
      let q' := q.subOf D hlt
      have hhere : q'.here = q.here := posFrac_subOf_here_zero hlt (by simp [NFrac.embedStep])
      have hstep : q'.step .right = q_c := posFrac_subOf_step_eq hlt (by ext p; rfl) heq_c
      iexists q', fl', .right u₀' τ₀'
      isplitl []
      · ipureintro
        refine ⟨(PosFrac.subOf_add q D hlt).symm, hfl', ?_, ?_, fun h => ?_⟩
        · simp [LLBC.Val.stripShrLoans, hstr]
        · simp [LLBC.Val.sizeof, hsiz]
        · simpa [LLBC.Val.isLLBC] using hllbc h
      · iexists u₀', τ₀', h₀
        isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
        rw [hhere, hstep, hsiz]; iframe Htag Hsub' Hpad
  | @pair a_s a_k a_f b_s b_k b_f sp_a sp_b ha hb _ iha ihb =>
    intro q a fb fl u hv hb hG
    simp only [Val.allLoansShr, List.nodup_append] at hnd
    rw [List.map_append, List.nodup_append] at hnd_sp
    dsimp only [OwnShrPayload]
    iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    cases hb with
    | pair hb₀ hb₁ =>
      ihave %hdom₀ := OwnShrPayload.fl_dom a_s $$ H₀
      ihave %hdom₁ := OwnShrPayload.fl_dom b_s $$ H₁
      have hG₀ : ∀ ℓ ∈ a_s.allLoansShr, fl₀ ℓ = G ℓ := fun ℓ hm => by
        have h1 : fl₁ ℓ = none := by
          cases hf : fl₁ ℓ with
          | none => rfl
          | some _ => exact absurd rfl (hnd.2.2 ℓ hm ℓ (Val.mem_allLoansShr_iff.mpr (hdom₁ ℓ (by simp [hf]))))
        have hg := hG ℓ (List.mem_append_left _ hm)
        rw [FracMap.add_apply, h1, optQpAdd_none_right] at hg; exact hg
      have hG₁ : ∀ ℓ ∈ b_s.allLoansShr, fl₁ ℓ = G ℓ := fun ℓ hm => by
        have h0 : fl₀ ℓ = none := by
          cases hf : fl₀ ℓ with
          | none => rfl
          | some _ => exact absurd rfl (hnd.2.2 ℓ (Val.mem_allLoansShr_iff.mpr (hdom₀ ℓ (by simp [hf]))) ℓ hm)
        have hg := hG ℓ (List.mem_append_right _ hm)
        rw [FracMap.add_apply, h0, optQpAdd_none_left] at hg; exact hg
      have hd_a : ∀ p ∈ sp_a, p.2 ∉ a_s.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_append_left _ hp) (List.mem_append_left _ hm)
      have hd_b : ∀ p ∈ sp_b, p.2 ∉ b_s.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_append_right _ hp) (List.mem_append_right _ hm)
      have hLs_a := fun p hp => hLs p (List.mem_append_left _ hp)
      have hLs_b := fun p hp => hLs p (List.mem_append_right _ hp)
      have hSs_a := fun p hp => hSs p (List.mem_append_left _ hp)
      have hSs_b := fun p hp => hSs p (List.mem_append_right _ hp)
      icases (iha hnd.1 hnd_sp.1 hd_a hLs_a hSs_a hb₀ hG₀) $$ H₀ with
        ⟨%q₀, %fl₀', %u₀', ⟨%heq₀, %hfl₀', %hstr₀, %hsiz₀, %hllbc₀⟩, H₀'⟩
      icases (ihb hnd.2.1 hnd_sp.2.1 hd_b hLs_b hSs_b hb₁ hG₁) $$ H₁ with
        ⟨%q₁, %fl₁', %u₁', ⟨%heq₁, %hfl₁', %hstr₁, %hsiz₁, %hllbc₁⟩, H₁'⟩
      have cha := srv_loansShr_characterization ha
      have chb := srv_loansShr_characterization hb
      have hdisj_sides : ∀ ℓ, (ℓ ∈ a_s.allLoansShr ∨ ℓ ∈ sp_a.map Prod.snd) →
          ¬ (ℓ ∈ b_s.allLoansShr ∨ ℓ ∈ sp_b.map Prod.snd) := fun ℓ hl hr => by
        rcases hl with hl | hl <;> rcases hr with hr | hr
        · exact hnd.2.2 ℓ hl ℓ hr rfl
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr; exact hdisj_sp p (List.mem_append_right _ hp) (List.mem_append_left _ hl)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl; exact hdisj_sp p (List.mem_append_left _ hp) (List.mem_append_right _ hr)
        · exact hnd_sp.2.2 ℓ hl ℓ hr rfl
      have hmo_a : embedLoans (movedOnly (.pair a_f b_f) (sp_a ++ sp_b) G) a_k =
          embedLoans (movedOnly a_f sp_a G) a_k := embedLoans_congr fun ℓ hc => by
        have hnotb := hdisj_sides ℓ (cha.2.1 ℓ hc)
        refine movedOnly_congr_at ?_
        have hnb_f : ¬ b_f.containsLoanShr ℓ = Bool.true := fun h => hnotb (chb.2.2.1 ℓ h)
        have hn_fst : ℓ ∉ sp_b.map Prod.fst := fun hm => hnotb (.inl (chb.2.2.2.mem hm))
        have hn_snd : ℓ ∉ sp_b.map Prod.snd := fun hm => hnotb (.inr hm)
        simp [Val.containsLoanShr, hnb_f, List.map_append, hn_fst, hn_snd]
      have hmo_b : embedLoans (movedOnly (.pair a_f b_f) (sp_a ++ sp_b) G) b_k =
          embedLoans (movedOnly b_f sp_b G) b_k := embedLoans_congr fun ℓ hc => by
        have hloc := chb.2.1 ℓ hc
        have hnota : ¬ (ℓ ∈ a_s.allLoansShr ∨ ℓ ∈ sp_a.map Prod.snd) := fun h => hdisj_sides ℓ h hloc
        refine movedOnly_congr_at ?_
        have hna_f : ¬ a_f.containsLoanShr ℓ = Bool.true := fun h => hnota (cha.2.2.1 ℓ h)
        have hn_fst : ℓ ∉ sp_a.map Prod.fst := fun hm => hnota (.inl (cha.2.2.2.mem hm))
        have hn_snd : ℓ ∉ sp_a.map Prod.snd := fun hm => hnota (.inr hm)
        simp [Val.containsLoanShr, hna_f, List.map_append, hn_fst, hn_snd]
      rw [← hmo_a] at heq₀; rw [← hmo_b] at heq₁
      have hlt := posFrac_lt_of_pair_eq heq₀ heq₁
      let D := NFrac.embedStep .fst (embedLoans (movedOnly (.pair a_f b_f) (sp_a ++ sp_b) G) a_k) +
               NFrac.embedStep .snd (embedLoans (movedOnly (.pair a_f b_f) (sp_a ++ sp_b) G) b_k)
      let q' := q.subOf D hlt
      have hstep0 : q'.step .fst = q₀ := posFrac_subOf_step_eq hlt (by
        ext p; simp [NFrac.step, NFrac.add_fn, NFrac.embedStep]) heq₀
      have hstep1 : q'.step .snd = q₁ := posFrac_subOf_step_eq hlt (by
        ext p; simp [NFrac.step, NFrac.add_fn, NFrac.embedStep]) heq₁
      have hsplit_app : ∀ (xs ys : List (Loan × Loan)) ℓ,
          (ℓ ∉ xs.map Prod.snd → origSplit (xs ++ ys) ℓ = origSplit ys ℓ) ∧
          (ℓ ∉ ys.map Prod.snd → origSplit (xs ++ ys) ℓ = origSplit xs ℓ) := fun xs ys ℓ => by
        induction xs with
        | nil => exact ⟨fun _ => rfl, fun h => origSplit_eq_self_of_not_mem h⟩
        | cons p rs ihr =>
          rcases p with ⟨la, lr⟩
          simp only [List.map_cons, List.mem_cons, not_or, List.cons_append, origSplit]
          constructor
          · intro ⟨hne, hnr⟩; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact ihr.1 hnr
          · intro hny
            by_cases he : ℓ = lr
            · simp [he]
            · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]; exact ihr.2 hny
      iexists q', FracMap.add fl₀' fl₁', .pair u₀' u₁'
      isplitl []
      · ipureintro
        refine ⟨(PosFrac.subOf_add q D hlt).symm, fun ℓ => ?_,
          by simp [LLBC.Val.stripShrLoans, hstr₀, hstr₁],
          by simp [LLBC.Val.sizeof, hsiz₀, hsiz₁],
          fun h => by simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at h ⊢; exact ⟨hllbc₀ h.1, hllbc₁ h.2⟩⟩
        rw [FracMap.add_apply, hfl₀' ℓ, hfl₁' ℓ]
        simp only [Val.containsLoanShr, Bool.or_eq_true]
        cases hca : a_f.containsLoanShr ℓ <;> cases hcb : b_f.containsLoanShr ℓ
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, false_or, optQpAdd_none_left, splitRen]
          have hnota : ℓ ∉ sp_a.map Prod.snd := fun hm => hdisj_sides ℓ (.inr hm) (chb.2.2.1 ℓ hcb)
          rw [(hsplit_app sp_a sp_b ℓ).1 hnota]
        · simp only [Bool.false_eq_true, ↓reduceIte, true_or, optQpAdd_none_right, splitRen]
          have hnotb : ℓ ∉ sp_b.map Prod.snd := fun hm => hdisj_sides ℓ (cha.2.2.1 ℓ hca) (.inr hm)
          rw [(hsplit_app sp_a sp_b ℓ).2 hnotb]
        · exact False.elim (hdisj_sides ℓ (cha.2.2.1 ℓ hca) (chb.2.2.1 ℓ hcb))
      · iexists u₀', u₁', h₀, h₁, fb₀, fb₁, fl₀', fl₁'
        isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        rw [hstep0, hstep1, hsiz₀]; iframe H₀' H₁'
  | @loanShr_keep ℓ w_s w_k w_f sp hinner ih =>
    intro q a fb fl u hv hb hG
    simp only [Val.allLoansShr, List.nodup_cons] at hnd
    have hd_sp : ∀ p ∈ sp, p.2 ∉ w_s.allLoansShr := fun p hp hm =>
      hdisj_sp p hp (List.mem_cons_of_mem _ hm)
    dsimp only [OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, _, Hsub⟩
    rcases hp with ⟨hq, rfl, _, rfl⟩
    ihave %hdom := OwnShrPayload.fl_dom w_s $$ Hsub
    have hfl_in₀ : fl_in ℓ = none := by
      cases hf : fl_in ℓ with
      | none => rfl
      | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hf]))) hnd.1
    have hG0 : G ℓ = some q_o.toShrFrac := by
      have hg := hG ℓ List.mem_cons_self
      rw [FracMap.add_apply, hfl_in₀, optQpAdd_none_right, FracMap.single_apply, beq_self_eq_true] at hg
      exact hg.symm
    have hG_in : ∀ ℓ' ∈ w_s.allLoansShr, fl_in ℓ' = G ℓ' := fun ℓ' hm => by
      have hne : ℓ' ≠ ℓ := fun e => hnd.1 (e ▸ hm)
      have hg := hG ℓ' (List.mem_cons_of_mem _ hm)
      rw [FracMap.add_apply, FracMap.single_apply, beq_false_of_ne hne] at hg
      simpa [optQpAdd_none_left] using hg
    icases (ih hnd.2 hnd_sp hd_sp hLs hSs hb hG_in) $$ Hsub with
      ⟨%q_k', %fl', %u_in', ⟨%heq_k, %hfl', %hstr, %hsiz, %hllbc⟩, Hsub'⟩
    have ch := srv_loansShr_characterization hinner
    have hn_wf : w_f.containsLoanShr ℓ = Bool.false := by
      cases hc : w_f.containsLoanShr ℓ with
      | false => rfl
      | true =>
        rcases ch.2.2.1 ℓ hc with hm | hm
        · exact absurd hm hnd.1
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact absurd List.mem_cons_self (hdisj_sp p hp)
    have hn_fst : ℓ ∉ sp.map Prod.fst := fun hm => hnd.1 (ch.2.2.2.mem hm)
    have hn_snd : ℓ ∉ sp.map Prod.snd := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hdisj_sp p hp List.mem_cons_self
    iexists q_k', fl', u_in'
    isplitl []
    · ipureintro
      refine ⟨?_, hfl', by simpa [LLBC.Val.stripShrLoans] using hstr,
        by simpa [LLBC.Val.sizeof] using hsiz, fun h => hllbc (by simpa [LLBC.Val.isLLBC] using h)⟩
      subst hq; dsimp only [embedLoans]
      have hmo0 : movedOnly w_f sp G ℓ = some q_o.toShrFrac := by
        simp [movedOnly, hn_wf, hn_fst, hn_snd, hG0]
      have hopt : optToNFrac (some q_o.toShrFrac) = q_o.val := rfl
      rw [show (q_k + q_o).val = q_k.val + q_o.val from rfl, heq_k, hmo0, hopt]
      ext p; simp only [NFrac.add_fn, Qnn.add_val]; grind
    · iexact Hsub'
  | @loanShr_fresh ℓ w_s w_k w_f sp hinner ih =>
    intro q a fb fl u hv hb hG
    cases hb with
    | loanShr _ hb₀ =>
      simp only [Val.allLoansShr, List.nodup_cons] at hnd
      have hd_sp : ∀ p ∈ sp, p.2 ∉ w_s.allLoansShr := fun p hp hm =>
        hdisj_sp p hp (List.mem_cons_of_mem _ hm)
      dsimp only [OwnShrPayload]
      iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      rcases hp with ⟨hq, rfl, hS, rfl⟩
      ihave %hdom := OwnShrPayload.fl_dom w_s $$ Hsub
      have hfl_in₀ : fl_in ℓ = none := by
        cases hf : fl_in ℓ with
        | none => rfl
        | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ (by simp [hf]))) hnd.1
      have hG0 : G ℓ = some q_o.toShrFrac := by
        have hg := hG ℓ List.mem_cons_self
        rw [FracMap.add_apply, hfl_in₀, optQpAdd_none_right, FracMap.single_apply, beq_self_eq_true] at hg
        exact hg.symm
      have hG_in : ∀ ℓ' ∈ w_s.allLoansShr, fl_in ℓ' = G ℓ' := fun ℓ' hm => by
        have hne : ℓ' ≠ ℓ := fun e => hnd.1 (e ▸ hm)
        have hg := hG ℓ' (List.mem_cons_of_mem _ hm)
        rw [FracMap.add_apply, FracMap.single_apply, beq_false_of_ne hne] at hg
        simpa [optQpAdd_none_left] using hg
      icases (ih hnd.2 hnd_sp hd_sp hLs hSs hb₀ hG_in) $$ Hsub with
        ⟨%q_k', %fl_in', %u_in', ⟨%heq_k, %hfl_in', %hstr, %hsiz, %hllbc⟩, Hsub'⟩
      have ch := srv_loansShr_characterization hinner
      have hn_snd : ℓ ∉ sp.map Prod.snd := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; exact hdisj_sp p hp List.mem_cons_self
      have hmo_congr : embedLoans (movedOnly (.loanShr ℓ w_f) sp G) w_k =
          embedLoans (movedOnly w_f sp G) w_k := embedLoans_congr fun ℓ' hc => by
        have hne : ℓ' ≠ ℓ := fun e => by
          subst e; rcases ch.2.1 ℓ' hc with hm | hm
          · exact hnd.1 hm
          · exact hn_snd hm
        refine movedOnly_congr_at ?_
        simp [Val.containsLoanShr, beq_false_of_ne hne]
      let q' := q_k' + q_o
      let fl' := FracMap.add (FracMap.single ℓ q_o.toShrFrac) fl_in'
      iexists q', fl', .loanShr (L ℓ) u_in'
      isplitl []
      · ipureintro
        refine ⟨?_, fun ℓ' => ?_, by simp [LLBC.Val.stripShrLoans, hstr],
          by simp [LLBC.Val.sizeof, hsiz], fun h => by simpa [LLBC.Val.isLLBC] using hllbc h⟩
        · subst hq
          rw [show (q_k + q_o).val = q_k.val + q_o.val from rfl, heq_k, hmo_congr,
            show q'.val = q_k'.val + q_o.val from rfl]
          ext p; simp only [NFrac.add_fn, Qnn.add_val]; grind
        · dsimp only [fl']; rw [FracMap.add_apply, hfl_in' ℓ']
          by_cases he : ℓ' = ℓ
          · subst he
            have hn_wf : w_f.containsLoanShr ℓ' = Bool.false := by
              cases hc : w_f.containsLoanShr ℓ' with
              | false => rfl
              | true =>
                rcases ch.2.2.1 ℓ' hc with hm | hm
                · exact absurd hm hnd.1
                · exact absurd hm hn_snd
            simp [Val.containsLoanShr, hn_wf, splitRen, origSplit_eq_self_of_not_mem hn_snd, hG0]
          · simp [Val.containsLoanShr, beq_false_of_ne he, optQpAdd_none_left]
      · iexists q_k', q_o, u_in', fl_in'
        isplitl []; · ipureintro; exact ⟨rfl, rfl, by rw [hstr]; exact hS, rfl⟩
        · isplitl []; · iexact Haddr
          · iexact Hsub'
  | @loanShr_split_keep ℓ_a ℓ_r w_s w_k w_f sp hinner ih =>
    intro q a fb fl u hv hb hG
    cases hb with
    | loanShr _ hb₀ =>
      simp only [Val.allLoansShr, List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons] at hnd_sp
      have hne_ra : ℓ_r ≠ ℓ_a := fun e => hdisj_sp _ List.mem_cons_self (e ▸ List.mem_cons_self)
      have hnr_ws : ℓ_r ∉ w_s.allLoansShr := fun hm => hdisj_sp _ List.mem_cons_self (List.mem_cons_of_mem _ hm)
      have hna_sp : ℓ_a ∉ sp.map Prod.snd := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        exact hdisj_sp p (List.mem_cons_of_mem _ hp) List.mem_cons_self
      have hd_sp : ∀ p ∈ sp, p.2 ∉ w_s.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hm)
      have hLs' := fun p hp => hLs p (List.mem_cons_of_mem _ hp)
      have hSs' := fun p hp => hSs p (List.mem_cons_of_mem _ hp)
      dsimp only [OwnShrPayload]
      iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      rcases hp with ⟨hq, rfl, hS, rfl⟩
      ihave %hdom := OwnShrPayload.fl_dom w_s $$ Hsub
      have hfl_in₀ : fl_in ℓ_a = none := by
        cases hf : fl_in ℓ_a with
        | none => rfl
        | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ_a (by simp [hf]))) hnd.1
      have hG0 : G ℓ_a = some q_o.toShrFrac := by
        have hg := hG ℓ_a List.mem_cons_self
        rw [FracMap.add_apply, hfl_in₀, optQpAdd_none_right, FracMap.single_apply, beq_self_eq_true] at hg
        exact hg.symm
      have hG_in : ∀ ℓ' ∈ w_s.allLoansShr, fl_in ℓ' = G ℓ' := fun ℓ' hm => by
        have hne : ℓ' ≠ ℓ_a := fun e => hnd.1 (e ▸ hm)
        have hg := hG ℓ' (List.mem_cons_of_mem _ hm)
        rw [FracMap.add_apply, FracMap.single_apply, beq_false_of_ne hne] at hg
        simpa [optQpAdd_none_left] using hg
      icases (ih hnd.2 hnd_sp.2 hd_sp hLs' hSs' hb₀ hG_in) $$ Hsub with
        ⟨%q_k', %fl_in', %u_in', ⟨%heq_k, %hfl_in', %hstr, %hsiz, %hllbc⟩, Hsub'⟩
      have ch := srv_loansShr_characterization hinner
      have hmo_congr : embedLoans (movedOnly (.loanShr ℓ_r w_f) ((ℓ_a, ℓ_r) :: sp) G) w_k =
          embedLoans (movedOnly w_f sp G) w_k := embedLoans_congr fun ℓ' hc => by
        have hne_a : ℓ' ≠ ℓ_a := fun e => by
          subst e; rcases ch.2.1 ℓ' hc with hm | hm
          · exact hnd.1 hm
          · exact hna_sp hm
        have hne_r : ℓ' ≠ ℓ_r := fun e => by
          subst e; rcases ch.2.1 ℓ' hc with hm | hm
          · exact hnr_ws hm
          · exact hnd_sp.1 hm
        refine movedOnly_congr_at ?_
        simp [Val.containsLoanShr, beq_false_of_ne hne_r, List.map_cons, hne_a, hne_r]
      have hmo_a : movedOnly (.loanShr ℓ_r w_f) ((ℓ_a, ℓ_r) :: sp) G ℓ_a = none := by
        simp [movedOnly, List.map_cons]
      let q' := q_k' + q_o
      let fl' := FracMap.add (FracMap.single ℓ_r q_o.toShrFrac) fl_in'
      iexists q', fl', .loanShr (L ℓ_r) u_in'
      isplitl []
      · ipureintro
        refine ⟨?_, fun ℓ' => ?_, by simp [LLBC.Val.stripShrLoans, hstr],
          by simp [LLBC.Val.sizeof, hsiz], fun h => by simpa [LLBC.Val.isLLBC] using hllbc h⟩
        · subst hq
          dsimp only [embedLoans]
          rw [hmo_a, hmo_congr]
          have hopt0 : optToNFrac (none : Option ShrFrac) = 0 := rfl
          rw [show (q_k + q_o).val = q_k.val + q_o.val from rfl, heq_k,
            show q'.val = q_k'.val + q_o.val from rfl, hopt0, NFrac.zero_add]
          ext p; simp only [NFrac.add_fn, Qnn.add_val]; grind
        · dsimp only [fl']; rw [FracMap.add_apply, hfl_in' ℓ']
          by_cases he : ℓ' = ℓ_r
          · subst he
            have hn_wf : w_f.containsLoanShr ℓ' = Bool.false := by
              cases hc : w_f.containsLoanShr ℓ' with
              | false => rfl
              | true =>
                rcases ch.2.2.1 ℓ' hc with hm | hm
                · exact absurd hm hnr_ws
                · exact absurd hm hnd_sp.1
            simp [Val.containsLoanShr, hn_wf, splitRen, origSplit, hG0]
          · simp [Val.containsLoanShr, beq_false_of_ne he, splitRen, origSplit, optQpAdd_none_left]
      · iexists q_k', q_o, u_in', fl_in'
        isplitl []; · ipureintro; exact ⟨rfl, rfl, by rw [hSs (ℓ_a, ℓ_r) List.mem_cons_self, hstr]; exact hS, rfl⟩
        · rw [← hLs (ℓ_a, ℓ_r) List.mem_cons_self]
          isplitl []; · iexact Haddr
          · iexact Hsub'
  | @loanShr_split_fresh ℓ_a ℓ_r w_s w_k w_f sp hinner ih =>
    intro q a fb fl u hv hb hG
    cases hb with
    | loanShr _ hb₀ =>
      simp only [Val.allLoansShr, List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons] at hnd_sp
      have hne_ra : ℓ_r ≠ ℓ_a := fun e => hdisj_sp _ List.mem_cons_self (e ▸ List.mem_cons_self)
      have hnr_ws : ℓ_r ∉ w_s.allLoansShr := fun hm => hdisj_sp _ List.mem_cons_self (List.mem_cons_of_mem _ hm)
      have hna_sp : ℓ_a ∉ sp.map Prod.snd := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        exact hdisj_sp p (List.mem_cons_of_mem _ hp) List.mem_cons_self
      have hd_sp : ∀ p ∈ sp, p.2 ∉ w_s.allLoansShr := fun p hp hm =>
        hdisj_sp p (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ hm)
      have hLs' := fun p hp => hLs p (List.mem_cons_of_mem _ hp)
      have hSs' := fun p hp => hSs p (List.mem_cons_of_mem _ hp)
      dsimp only [OwnShrPayload]
      iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, #Haddr, Hsub⟩
      rcases hp with ⟨hq, rfl, hS, rfl⟩
      ihave %hdom := OwnShrPayload.fl_dom w_s $$ Hsub
      have hfl_in₀ : fl_in ℓ_a = none := by
        cases hf : fl_in ℓ_a with
        | none => rfl
        | some _ => exact absurd (Val.mem_allLoansShr_iff.mpr (hdom ℓ_a (by simp [hf]))) hnd.1
      have hG0 : G ℓ_a = some q_o.toShrFrac := by
        have hg := hG ℓ_a List.mem_cons_self
        rw [FracMap.add_apply, hfl_in₀, optQpAdd_none_right, FracMap.single_apply, beq_self_eq_true] at hg
        exact hg.symm
      have hG_in : ∀ ℓ' ∈ w_s.allLoansShr, fl_in ℓ' = G ℓ' := fun ℓ' hm => by
        have hne : ℓ' ≠ ℓ_a := fun e => hnd.1 (e ▸ hm)
        have hg := hG ℓ' (List.mem_cons_of_mem _ hm)
        rw [FracMap.add_apply, FracMap.single_apply, beq_false_of_ne hne] at hg
        simpa [optQpAdd_none_left] using hg
      icases (ih hnd.2 hnd_sp.2 hd_sp hLs' hSs' hb₀ hG_in) $$ Hsub with
        ⟨%q_k', %fl_in', %u_in', ⟨%heq_k, %hfl_in', %hstr, %hsiz, %hllbc⟩, Hsub'⟩
      have ch := srv_loansShr_characterization hinner
      have hmo_congr : embedLoans (movedOnly (.loanShr ℓ_a w_f) ((ℓ_a, ℓ_r) :: sp) G) w_k =
          embedLoans (movedOnly w_f sp G) w_k := embedLoans_congr fun ℓ' hc => by
        have hne_a : ℓ' ≠ ℓ_a := fun e => by
          subst e; rcases ch.2.1 ℓ' hc with hm | hm
          · exact hnd.1 hm
          · exact hna_sp hm
        have hne_r : ℓ' ≠ ℓ_r := fun e => by
          subst e; rcases ch.2.1 ℓ' hc with hm | hm
          · exact hnr_ws hm
          · exact hnd_sp.1 hm
        refine movedOnly_congr_at ?_
        simp [Val.containsLoanShr, beq_false_of_ne hne_a, List.map_cons, hne_a, hne_r]
      have hmo_r : movedOnly (.loanShr ℓ_a w_f) ((ℓ_a, ℓ_r) :: sp) G ℓ_r = none := by
        simp [movedOnly, List.map_cons]
      let q' := q_k' + q_o
      let fl' := FracMap.add (FracMap.single ℓ_a q_o.toShrFrac) fl_in'
      iexists q', fl', .loanShr (L ℓ_a) u_in'
      isplitl []
      · ipureintro
        refine ⟨?_, fun ℓ' => ?_, by simp [LLBC.Val.stripShrLoans, hstr],
          by simp [LLBC.Val.sizeof, hsiz], fun h => by simpa [LLBC.Val.isLLBC] using hllbc h⟩
        · subst hq
          dsimp only [embedLoans]
          rw [hmo_r, hmo_congr]
          have hopt0 : optToNFrac (none : Option ShrFrac) = 0 := rfl
          rw [show (q_k + q_o).val = q_k.val + q_o.val from rfl, heq_k,
            show q'.val = q_k'.val + q_o.val from rfl, hopt0, NFrac.zero_add]
          ext p; simp only [NFrac.add_fn, Qnn.add_val]; grind
        · dsimp only [fl']; rw [FracMap.add_apply, hfl_in' ℓ']
          by_cases he : ℓ' = ℓ_a
          · subst he
            have hn_wf : w_f.containsLoanShr ℓ' = Bool.false := by
              cases hc : w_f.containsLoanShr ℓ' with
              | false => rfl
              | true =>
                rcases ch.2.2.1 ℓ' hc with hm | hm
                · exact absurd hm hnd.1
                · exact absurd hm hna_sp
            simp [Val.containsLoanShr, hn_wf, splitRen, origSplit, Ne.symm hne_ra,
              origSplit_eq_self_of_not_mem hna_sp, hG0]
          · simp only [Val.containsLoanShr, beq_false_of_ne he, Bool.false_or, FracMap.single_apply]
            by_cases hc : w_f.containsLoanShr ℓ' = Bool.true
            · have hne_r : ℓ' ≠ ℓ_r := fun e => by
                subst e; rcases ch.2.2.1 ℓ' hc with hm | hm
                · exact absurd hm hnr_ws
                · exact absurd hm hnd_sp.1
              simp [hc, optQpAdd_none_left, splitRen, origSplit, hne_r]
            · simp [hc]
      · iexists q_k', q_o, u_in', fl_in'
        isplitl []; · ipureintro; exact ⟨rfl, rfl, by rw [hstr]; exact hS, rfl⟩
        · isplitl []; · iexact Haddr
          · iexact Hsub'

end SrvFresh

end LeanDev.LLBCSharp.IrisWP
