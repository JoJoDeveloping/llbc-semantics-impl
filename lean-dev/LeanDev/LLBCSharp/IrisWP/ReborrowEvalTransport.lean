import LeanDev.LLBCSharp.IrisWP.SharedReborrowBase

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

theorem rblg_evalVal_transport {Ω_l Ω_o : State} {ρ ρ' : DataEnv} {ℓ₀ ℓ₁ : Loan}
    {pairs splits : List (Loan × Loan)} {v v_k v_f : Val} {hv_s : DataVal}
    (hpart : SharedReborrowVal Ω_l v v_k v_f splits)
    (hev_v : EvalValData Ω_l ρ v (some hv_s)) (hbound : SrvBound ρ' v_f hv_s)
    (hfind : ∀ {ℓ_s ℓ_d : Loan} {w : Val} {hv? : Option DataVal},
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) → Ω_l.findSharedLoanVal? ℓ_s = some w → EvalValData Ω_l ρ w hv? →
      ∃ w_d, Ω_o.findSharedLoanVal? ℓ_d = some w_d ∧
        (RblgRen ℓ₀ ℓ₁ pairs v v_f w w_d ∨
         ∃ w_k w_f sp, SharedReborrowVal Ω_l w w_k w_f sp ∧
           (ValRewrites pairs w_k w_d ∨ (∃ hv, hv? = some hv ∧ SrvBound ρ' w_f hv ∧ ValRewrites pairs w_f w_d))))
    (hρ : ∀ σ, ¬ Ω_l.FreshSym σ → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ)) :
    ∀ {z : Val} {hv? : Option DataVal}, (∀ σ, z.containsSym σ = Bool.true → ¬ Ω_l.FreshSym σ) →
      EvalValData Ω_l ρ z hv? →
      (∀ z', RblgRen ℓ₀ ℓ₁ pairs v v_f z z' → EvalValData Ω_o ρ' z' hv?) ∧
      (∀ z_k z_f sp, SharedReborrowVal Ω_l z z_k z_f sp →
        (∀ z_k', ValRewrites pairs z_k z_k' → EvalValData Ω_o ρ' z_k' hv?) ∧
        (∀ hv, hv? = some hv → SrvBound ρ' z_f hv → ∀ z_f', ValRewrites pairs z_f z_f' → EvalValData Ω_o ρ' z_f' (some hv))) := by
  intro z hv? hns hev
  induction hev with
  | lit l =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; exact .lit l
    · cases hs with
      | lit => cases hr; exact .lit l
      | sym _ _ _ _ => cases hr; exact .lit l
    · cases hs with
      | lit => cases hhv; cases hr; exact .lit l
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | rawPtr bi off τ =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; exact .rawPtr bi off τ
    · cases hs with
      | rawPtr => cases hr; exact .rawPtr bi off τ
      | sym _ _ _ _ => cases hr; exact .rawPtr bi off τ
    · cases hs with
      | rawPtr => cases hhv; cases hr; exact .rawPtr bi off τ
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | sym σ' τ' =>
    have hnf : ¬ Ω_l.FreshSym σ' := hns σ' (by simp [Val.containsSym])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; rw [← hρ σ' hnf]; exact .sym σ' τ'
    · cases hs with | sym _ _ _ _ => cases hr; rw [← hρ σ' hnf]; exact .sym σ' τ'
    · cases hs with | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | symB σ' τ' =>
    have hnf : ¬ Ω_l.FreshSym σ' := hns σ' (by simp [Val.containsSym])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr; rw [← hρ σ' hnf]; exact .symB σ' τ'
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | bot τ | loanMut _ τ | ignored τ =>
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr <;> constructor
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hhv
  | @pair z₀ z₁ hv₀? hv₁? _ _ ih₀ ih₁ =>
    obtain ⟨ih0a, ih0b⟩ := ih₀ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    obtain ⟨ih1a, ih1b⟩ := ih₁ fun σ hc => hns σ (by simp [Val.containsSym, hc])
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .pair (ih0a _ (.refl _)) (ih1a _ (.refl _))
      | pair r₀ r₁ => exact .pair (ih0a _ r₀) (ih1a _ r₁)
    · cases hs with
      | pair hs₀ hs₁ _ =>
        cases hr with | pair r₀ r₁ => exact .pair ((ih0b _ _ _ hs₀).1 _ r₀) ((ih1b _ _ _ hs₁).1 _ r₁)
      | sym _ _ _ _ =>
        cases hr with | pair r₀ r₁ => exact .pair (ih0a _ (.of_valRewrites r₀)) (ih1a _ (.of_valRewrites r₁))
    · cases hs with
      | pair hs₀ hs₁ _ =>
        cases hb with | pair hb₀ hb₁ =>
          cases hv₀? with
          | none => simp [pairDataOpt] at hhv
          | some a =>
            cases hv₁? with
            | none => simp [pairDataOpt] at hhv
            | some b =>
              simp only [pairDataOpt_some_some, Option.some.injEq] at hhv
              cases hhv
              cases hr with | pair r₀ r₁ =>
                exact .pair ((ih0b _ _ _ hs₀).2 _ rfl hb₀ _ r₀) ((ih1b _ _ _ hs₁).2 _ rfl hb₁ _ r₁)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @left w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .left τ (iha _ (.refl _))
      | left _ r => exact .left τ (iha _ r)
    · cases hs with
      | left _ hs₀ => cases hr with | left _ r => exact .left τ ((ihb _ _ _ hs₀).1 _ r)
      | sym _ _ _ _ => cases hr with | left _ r => exact .left τ (iha _ (.of_valRewrites r))
    · cases hs with
      | left _ hs₀ =>
        cases hb with | left _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq] at hhv; cases hhv
            cases hr with | left _ r => exact .left τ ((ihb _ _ _ hs₀).2 _ rfl hb₀ _ r)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @right w τ hv? _ ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .right τ (iha _ (.refl _))
      | right _ r => exact .right τ (iha _ r)
    · cases hs with
      | right _ hs₀ => cases hr with | right _ r => exact .right τ ((ihb _ _ _ hs₀).1 _ r)
      | sym _ _ _ _ => cases hr with | right _ r => exact .right τ (iha _ (.of_valRewrites r))
    · cases hs with
      | right _ hs₀ =>
        cases hb with | right _ hb₀ =>
          cases hv? with
          | none => cases hhv
          | some a =>
            simp only [Option.map_some, Option.some.injEq] at hhv; cases hhv
            cases hr with | right _ r => exact .right τ ((ihb _ _ _ hs₀).2 _ rfl hb₀ _ r)
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
  | @borrowMut ℓ' w hv? _ ih =>
    obtain ⟨iha, _⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun _ _ _ _ _ => ?_⟩⟩
    · cases hr with
      | refl => exact .borrowMut ℓ' (iha _ (.refl _))
      | borrowMut _ r => exact .borrowMut ℓ' (iha _ r)
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @loanShr ℓ' w hv? hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc => hns σ (by simpa [Val.containsSym] using hc)
    refine ⟨fun z' hr => ?_, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv hb z_f' hr => ?_⟩⟩
    · cases hr with
      | refl => exact .loanShr ℓ' (iha _ (.refl _))
      | node hrew =>
        have hhv := EvalValData.det hew hev_v; subst hhv
        exact .loanShr ℓ₁ ((ihb _ _ _ hpart).2 hv_s rfl hbound _ hrew)
      | loanShr _ r => exact .loanShr ℓ' (iha _ r)
    · cases hs with
      | sym _ _ _ _ => cases hr with | loanShr _ r => exact .loanShr ℓ' (iha _ (.of_valRewrites r))
      | loanShr_keep hs₀ =>
        cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).1 _ r)
      | loanShr_fresh hs₀ => exact (ihb _ _ _ hs₀).1 _ hr
      | @loanShr_split_keep ℓ_a _ _ _ _ _ hs₀ =>
        cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).1 _ r)
      | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ hs₀ =>
        cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).1 _ r)
    · cases hs with
      | sym _ _ _ _ => cases hb with | sym hl => cases hr; rw [← hl]; exact .sym _ _
      | loanShr_keep hs₀ => exact (ihb _ _ _ hs₀).2 _ hhv hb _ hr
      | loanShr_fresh hs₀ =>
        cases hb with | loanShr _ hb₀ =>
          cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).2 _ hhv hb₀ _ r)
      | loanShr_split_keep hs₀ =>
        cases hb with | loanShr _ hb₀ =>
          cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).2 _ hhv hb₀ _ r)
      | loanShr_split_fresh hs₀ =>
        cases hb with | loanShr _ hb₀ =>
          cases hr with | loanShr _ r => exact .loanShr _ ((ihb _ _ _ hs₀).2 _ hhv hb₀ _ r)
  | @borrowShr ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvStateITree.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', RblgRen ℓ₀ ℓ₁ pairs v v_f (.borrowShr ℓ' τ') z' → EvalValData Ω_o ρ' z' hv? := by
      intro z' hr
      have step : ∀ {ℓ_d : Loan}, (ℓ_d = ℓ' ∨ (ℓ', ℓ_d) ∈ pairs) →
          EvalValData Ω_o ρ' (.borrowShr ℓ_d τ') hv? := fun h_or => by
        obtain ⟨w_d, hf_d, hcases⟩ := hfind h_or hf hew
        refine .borrowShr τ' hf_d ?_
        rcases hcases with hr_w | ⟨w_k, w_f, sp, hsrv, h_or2⟩
        · exact iha _ hr_w
        · rcases h_or2 with hr_k | ⟨hv, rfl, hb_f, hr_f⟩
          · exact (ihb _ _ _ hsrv).1 _ hr_k
          · exact (ihb _ _ _ hsrv).2 _ rfl hb_f _ hr_f
      cases hr with
      | refl => exact step (.inl rfl)
      | shr hm => exact step (.inr hm)
    refine ⟨part1, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun hv hhv _ z_f' hr => ?_⟩⟩
    · cases hs with
      | borrowShr _ _ => exact part1 _ (.of_valRewrites hr)
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with
      | borrowShr _ _ => rw [← hhv]; exact part1 _ (.of_valRewrites hr)
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
  | @borrowRes ℓ' τ' w hv? hf hew ih =>
    obtain ⟨iha, ihb⟩ := ih fun σ hc hfr => hfr (EnvStateITree.containsSym_of_findSharedLoanVal? hf hc)
    have part1 : ∀ z', RblgRen ℓ₀ ℓ₁ pairs v v_f (.borrowRes ℓ' τ') z' → EvalValData Ω_o ρ' z' hv? := by
      intro z' hr
      have step : ∀ {ℓ_d : Loan}, (ℓ_d = ℓ' ∨ (ℓ', ℓ_d) ∈ pairs) →
          EvalValData Ω_o ρ' (.borrowRes ℓ_d τ') hv? := fun h_or => by
        obtain ⟨w_d, hf_d, hcases⟩ := hfind h_or hf hew
        refine .borrowRes τ' hf_d ?_
        rcases hcases with hr_w | ⟨w_k, w_f, sp, hsrv, h_or2⟩
        · exact iha _ hr_w
        · rcases h_or2 with hr_k | ⟨hv, rfl, hb_f, hr_f⟩
          · exact (ihb _ _ _ hsrv).1 _ hr_k
          · exact (ihb _ _ _ hsrv).2 _ rfl hb_f _ hr_f
      cases hr with
      | refl => exact step (.inl rfl)
      | res hm => exact step (.inr hm)
    refine ⟨part1, fun z_k z_f sp hs => ⟨fun z_k' hr => ?_, fun _ _ _ _ _ => ?_⟩⟩
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain
    · cases hs with
      | sym hplain _ _ _ => simp [Val.isPlainVal] at hplain

end LeanDev.LLBCSharp.IrisWP
