/-
  ValCoherent Preservation for Shared Reborrows (`reborrowSharedLoan`, `reborrowSharedBorrow`).
-/
import LeanDev.LLBCSharp.StateWF.RefinementBase
import LeanDev.LLBCSharp.StateWF.Basic
import LeanDev.LLBCSharp.StateWF.RefinementLoanShr

namespace LeanDev.LLBCSharp

/-- Structural leaf-level borrow-loan rewriting along `pairs : List (Loan × Loan)`. -/
inductive ValRewrites (pairs : List (Loan × Loan)) : Val → Val → Prop where
  | lit (l : Lit) : ValRewrites pairs (.lit l) (.lit l)
  | rawPtr (bi off : Nat) (τ : Ty) : ValRewrites pairs (.rawPtr bi off τ) (.rawPtr bi off τ)
  | sym (σ : SymId) (τ : Ty) : ValRewrites pairs (.sym σ τ) (.sym σ τ)
  | bot (τ : Ty) : ValRewrites pairs (.bot τ) (.bot τ)
  | loanMut (ℓ : Loan) (τ : Ty) : ValRewrites pairs (.loanMut ℓ τ) (.loanMut ℓ τ)
  | ignored (τ : Ty) : ValRewrites pairs (.ignored τ) (.ignored τ)
  | pair {a₁ b₁ a₂ b₂ : Val} (ha : ValRewrites pairs a₁ a₂) (hb : ValRewrites pairs b₁ b₂) :
      ValRewrites pairs (.pair a₁ b₁) (.pair a₂ b₂)
  | left {v₁ v₂ : Val} (τ : Ty) (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.left v₁ τ) (.left v₂ τ)
  | right {v₁ v₂ : Val} (τ : Ty) (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.right v₁ τ) (.right v₂ τ)
  | borrowMut (ℓ : Loan) {v₁ v₂ : Val} (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.borrowMut ℓ v₁) (.borrowMut ℓ v₂)
  | loanShr (ℓ : Loan) {v₁ v₂ : Val} (hv : ValRewrites pairs v₁ v₂) :
      ValRewrites pairs (.loanShr ℓ v₁) (.loanShr ℓ v₂)
  | borrowShr_keep (ℓ : Loan) (τ : Ty) : ValRewrites pairs (.borrowShr ℓ τ) (.borrowShr ℓ τ)
  | borrowRes_keep (ℓ : Loan) (τ : Ty) : ValRewrites pairs (.borrowRes ℓ τ) (.borrowRes ℓ τ)
  | borrowShr_rew {ℓ_a ℓ_b : Loan} (τ : Ty) (hm : (ℓ_a, ℓ_b) ∈ pairs) :
      ValRewrites pairs (.borrowShr ℓ_a τ) (.borrowShr ℓ_b τ)
  | borrowRes_rew {ℓ_a ℓ_b : Loan} (τ : Ty) (hm : (ℓ_a, ℓ_b) ∈ pairs) :
      ValRewrites pairs (.borrowRes ℓ_a τ) (.borrowRes ℓ_b τ)

private theorem ValRewrites.refl {pairs : List (Loan × Loan)} (v : Val) : ValRewrites pairs v v := by
  induction v with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ
  | pair _ _ iha ihb => exact .pair iha ihb
  | left _ τ ih => exact .left τ ih
  | right _ τ ih => exact .right τ ih
  | borrowMut ℓ _ ih => exact .borrowMut ℓ ih
  | loanShr ℓ _ ih => exact .loanShr ℓ ih
  | borrowShr ℓ τ => exact .borrowShr_keep ℓ τ
  | borrowRes ℓ τ => exact .borrowRes_keep ℓ τ

private theorem ValRewrites.trans {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {v₁ v₂ v₃ : Val} (h₁₂ : ValRewrites pairs v₁ v₂) (h₂₃ : ValRewrites pairs v₂ v₃) :
    ValRewrites pairs v₁ v₃ := by
  induction h₁₂ generalizing v₃ with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _ =>
    exact h₂₃
  | pair _ _ iha ihb => cases h₂₃ with | pair ga gb => exact .pair (iha ga) (ihb gb)
  | left τ _ ih => cases h₂₃ with | left _ g => exact .left τ (ih g)
  | right τ _ ih => cases h₂₃ with | right _ g => exact .right τ (ih g)
  | borrowMut ℓ _ ih => cases h₂₃ with | borrowMut _ g => exact .borrowMut ℓ (ih g)
  | loanShr ℓ _ ih => cases h₂₃ with | loanShr _ g => exact .loanShr ℓ (ih g)
  | borrowShr_rew τ hm₁ =>
    cases h₂₃ with
    | borrowShr_keep _ _ => exact .borrowShr_rew τ hm₁
    | borrowShr_rew _ hm₂ => exact False.elim (hdisj _ hm₁ _ hm₂ rfl)
  | borrowRes_rew τ hm₁ =>
    cases h₂₃ with
    | borrowRes_keep _ _ => exact .borrowRes_rew τ hm₁
    | borrowRes_rew _ hm₂ => exact False.elim (hdisj _ hm₁ _ hm₂ rfl)

private theorem ValRewrites.isBot_eq {pairs : List (Loan × Loan)} {v₁ v₂ : Val}
    (h : ValRewrites pairs v₁ v₂) : v₂.isBot = v₁.isBot := by
  cases h <;> rfl

private theorem ValRewrites.findSharedLoan? {pairs : List (Loan × Loan)} {v₁ v₂ : Val}
    (h : ValRewrites pairs v₁ v₂) (ℓ : Loan) :
    (∀ z₁, v₁.findSharedLoan? ℓ = some z₁ → ∃ z₂, v₂.findSharedLoan? ℓ = some z₂ ∧ ValRewrites pairs z₁ z₂) ∧
    (v₁.findSharedLoan? ℓ = none → v₂.findSharedLoan? ℓ = none) := by
  induction h with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _
  | borrowShr_keep _ _ | borrowRes_keep _ _ | borrowShr_rew _ _ | borrowRes_rew _ _ =>
    simp [Val.findSharedLoan?]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.findSharedLoan?] using ih
  | loanShr ℓ₀ hv ih =>
    simp only [Val.findSharedLoan?]
    by_cases hℓ : ℓ₀ == ℓ
    · simp [hℓ, hv]
    · simpa [hℓ] using ih
  | @pair a₁ b₁ a₂ b₂ ha hb iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
    cases hf₁ : a₁.findSharedLoan? ℓ with
    | some z₁ =>
      obtain ⟨z₂, hf₂, hz⟩ := iha.1 z₁ hf₁
      refine ⟨fun z₁' h => ?_, fun h => by cases h⟩
      injection h with he; subst he; simp [hf₂, hz]
    | none =>
      rw [iha.2 hf₁]
      exact ihb

private theorem EvalVal.of_valRewrites {Ω : State} {ρ : HLLCEnv} {pairs : List (Loan × Loan)}
    (hpairs : ∀ ℓ_a ℓ_b z_a out, (ℓ_a, ℓ_b) ∈ pairs →
      Ω.findSharedLoanVal? ℓ_a = some z_a → EvalVal Ω ρ z_a out →
      ∃ z_b, Ω.findSharedLoanVal? ℓ_b = some z_b ∧ EvalVal Ω ρ z_b out)
    {w₁ w₂ : Val} {out : Option HLLC.Val}
    (hrew : ValRewrites pairs w₁ w₂) (hev : EvalVal Ω ρ w₁ out) :
    EvalVal Ω ρ w₂ out := by
  induction hrew generalizing out with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _ => exact hev
  | pair _ _ iha ihb => cases hev with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | left τ _ ih => cases hev with | left _ h => exact .left τ (ih h)
  | right τ _ ih => cases hev with | right _ h => exact .right τ (ih h)
  | borrowMut ℓ _ ih => cases hev with | borrowMut _ h => exact .borrowMut ℓ (ih h)
  | loanShr ℓ _ ih => cases hev with | loanShr _ h => exact .loanShr ℓ (ih h)
  | borrowShr_rew τ hm =>
    cases hev with | borrowShr _ hf hw =>
      obtain ⟨z_b, hf_b, hw_b⟩ := hpairs _ _ _ _ hm hf hw
      exact .borrowShr τ hf_b hw_b
  | borrowRes_rew τ hm =>
    cases hev with | borrowRes _ hf hw =>
      obtain ⟨z_b, hf_b, hw_b⟩ := hpairs _ _ _ _ hm hf hw
      exact .borrowRes τ hf_b hw_b

private theorem EvalValWithPrev.of_valRewrites {Ω : State} {ρ : HLLCEnv} {pairs : List (Loan × Loan)}
    (hpairs : ∀ ℓ_a ℓ_b z_a out, (ℓ_a, ℓ_b) ∈ pairs →
      Ω.findSharedLoanVal? ℓ_a = some z_a → EvalVal Ω ρ z_a out →
      ∃ z_b, Ω.findSharedLoanVal? ℓ_b = some z_b ∧ EvalVal Ω ρ z_b out)
    {w₁ w₂ : Val} {prev? out : Option HLLC.Val}
    (hrew : ValRewrites pairs w₁ w₂) (hev : EvalValWithPrev Ω ρ w₁ prev? out) :
    EvalValWithPrev Ω ρ w₂ prev? out := by
  induction hrew generalizing prev? out with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr_keep _ _ | borrowRes_keep _ _ => exact hev
  | pair _ _ iha ihb => cases hev with | pair ha hb => exact .pair (iha ha) (ihb hb)
  | left τ _ ih => cases hev with | left _ h => exact .left τ (ih h)
  | right τ _ ih => cases hev with | right _ h => exact .right τ (ih h)
  | borrowMut ℓ _ ih => cases hev with | borrowMut _ h => exact .borrowMut ℓ (ih h)
  | loanShr ℓ _ ih => cases hev with | loanShr _ h => exact .loanShr ℓ (ih h)
  | borrowShr_rew τ hm =>
    cases hev with | borrowShr _ _ hf hw =>
      obtain ⟨z_b, hf_b, hw_b⟩ := hpairs _ _ _ _ hm hf hw
      exact .borrowShr τ prev? hf_b hw_b
  | borrowRes_rew τ hm =>
    cases hev with | borrowRes _ _ hf hw =>
      obtain ⟨z_b, hf_b, hw_b⟩ := hpairs _ _ _ _ hm hf hw
      exact .borrowRes τ prev? hf_b hw_b

private def StateRewrites (pairs : List (Loan × Loan)) (Ω₁ Ω₂ : State) : Prop :=
  (∀ id w₁, Ω₁ id = some w₁ → ∃ w₂, Ω₂ id = some w₂ ∧ ValRewrites pairs w₁ w₂) ∧
  (∀ id w₂, Ω₂ id = some w₂ → ∃ w₁, Ω₁ id = some w₁ ∧ ValRewrites pairs w₁ w₂) ∧
  (∀ B₁ ∈ Ω₁.abs, ∀ z₁ ∈ B₁.vals, ∃ B₂ ∈ Ω₂.abs, ∃ z₂ ∈ B₂.vals, ValRewrites pairs z₁ z₂)

private theorem StateRewrites.refl {pairs : List (Loan × Loan)} (Ω : State) : StateRewrites pairs Ω Ω :=
  ⟨fun _ w h => ⟨w, h, .refl w⟩, fun _ w h => ⟨w, h, .refl w⟩,
   fun B hB z hz => ⟨B, hB, z, hz, .refl z⟩⟩

private theorem StateRewrites.trans {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {Ω₁ Ω₂ Ω₃ : State} (h₁₂ : StateRewrites pairs Ω₁ Ω₂) (h₂₃ : StateRewrites pairs Ω₂ Ω₃) :
    StateRewrites pairs Ω₁ Ω₃ := by
  refine ⟨fun id w₁ h₁ => ?_, fun id w₃ h₃ => ?_, fun B₁ hB₁ z₁ hz₁ => ?_⟩
  · obtain ⟨w₂, h₂, r₁₂⟩ := h₁₂.1 id w₁ h₁; obtain ⟨w₃, h₃, r₂₃⟩ := h₂₃.1 id w₂ h₂
    exact ⟨w₃, h₃, r₁₂.trans hdisj r₂₃⟩
  · obtain ⟨w₂, h₂, r₂₃⟩ := h₂₃.2.1 id w₃ h₃; obtain ⟨w₁, h₁, r₁₂⟩ := h₁₂.2.1 id w₂ h₂
    exact ⟨w₁, h₁, r₁₂.trans hdisj r₂₃⟩
  · obtain ⟨B₂, hB₂, z₂, hz₂, r₁₂⟩ := h₁₂.2.2 B₁ hB₁ z₁ hz₁
    obtain ⟨B₃, hB₃, z₃, hz₃, r₂₃⟩ := h₂₃.2.2 B₂ hB₂ z₂ hz₂
    exact ⟨B₃, hB₃, z₃, hz₃, r₁₂.trans hdisj r₂₃⟩

private theorem StateRewrites.of_hole_update {pairs : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    {h : Hole} {u₁ u₂ : Val}
    (hlook : Ω₁.lookup h = some u₁) (hupd : Ω₁.update h u₂ = some Ω₂)
    (huniq : h.UniqueAbsIn Ω₁) (hrew : ValRewrites pairs u₁ u₂) :
    StateRewrites pairs Ω₁ Ω₂ := by
  induction h generalizing u₁ u₂ with
  | id id₀ =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    refine ⟨fun id w₁ hw₁ => ?_, fun id w₂ hw₂ => ?_, fun B hB z hz => ⟨B, hB, z, hz, .refl z⟩⟩
    · by_cases he : id = id₀
      · subst he; rw [hlook] at hw₁; injection hw₁ with h; subst h
        exact ⟨u₂, State.set_self .., hrew⟩
      · exact ⟨w₁, by rw [State.set_ne _ _ he]; exact hw₁, .refl w₁⟩
    · by_cases he : id = id₀
      · subst he; rw [State.set_self] at hw₂; injection hw₂ with h; subst h
        exact ⟨u₁, hlook, hrew⟩
      · rw [State.set_ne _ _ he] at hw₂; exact ⟨w₂, hw₂, .refl w₂⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω₁.findAbs? absId with
    | none => simp [hA] at hlook
    | some A₀ =>
      simp only [hA] at hlook hupd; split at hupd <;> try contradiction
      rename_i hlt; injection hupd with hΩ; subst hΩ
      refine ⟨fun _ w h => ⟨w, h, .refl w⟩, fun _ w h => ⟨w, h, .refl w⟩, fun B₁ hB₁ z₁ hz₁ => ?_⟩
      by_cases he : (B₁.absId == absId) = Bool.true
      · have hBA : B₁ = A₀ := eq_of_find?_of_countP_le_one hA huniq hB₁ he
        subst hBA
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz₁
        refine ⟨{ B₁ with vals := B₁.vals.set idx u₂ }, List.mem_map.mpr ⟨B₁, hB₁, by simp [he]⟩, ?_⟩
        by_cases hi_eq : i = idx
        · subst hi_eq; rw [List.getElem?_eq_getElem hi] at hlook; injection hlook with hu; subst hu
          exact ⟨u₂, List.mem_of_getElem? (List.getElem?_set_self hlt), hrew⟩
        · exact ⟨B₁.vals[i], List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hi_eq), List.getElem?_eq_getElem hi]),
            .refl _⟩
      · exact ⟨B₁, List.mem_map.mpr ⟨B₁, hB₁, by simp [Bool.eq_false_iff.mpr he]⟩, z₁, hz₁, .refl z₁⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      exact ih hp hupd huniq (.pair hrew (.refl b))
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      exact ih hp hupd huniq (.pair (.refl a) hrew)
    · split at hlook <;> try contradiction
      rename_i a τ₁ hp; cases hlook; simp only [hp] at hupd
      exact ih hp hupd huniq (.left τ₁ hrew)
    · split at hlook <;> try contradiction
      rename_i a τ₀ hp; cases hlook; simp only [hp] at hupd
      exact ih hp hupd huniq (.right τ₀ hrew)
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; cases hlook; simp only [hp] at hupd
      exact ih hp hupd huniq (.borrowMut ℓ hrew)
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; cases hlook; simp only [hp] at hupd
      exact ih hp hupd huniq (.loanShr ℓ hrew)

private theorem StateRewrites.of_rewriteBorrowShr {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {ℓ₀ ℓ₁ : Loan} (hm : (ℓ₀, ℓ₁) ∈ pairs) {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : StateRewrites pairs Ω₁ Ω₂ := by
  induction hrew with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih =>
    exact ih.trans hdisj (.of_hole_update hlook hupd huniq (.borrowShr_rew _ hm))

private theorem StateRewrites.of_rewriteBorrowShrRes {pairs : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    {ℓ₀ ℓ₁ : Loan} (hm : (ℓ₀, ℓ₁) ∈ pairs) {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) : StateRewrites pairs Ω₁ Ω₂ := by
  induction hrew with
  | refl => exact .refl _
  | stepShr _ hlook hupd huniq ih =>
    exact ih.trans hdisj (.of_hole_update hlook hupd huniq (.borrowShr_rew _ hm))
  | stepRes _ hlook hupd huniq ih =>
    exact ih.trans hdisj (.of_hole_update hlook hupd huniq (.borrowRes_rew _ hm))

private theorem StateRewrites.of_rewriteBorrowShrList {pairs s : List (Loan × Loan)}
    (hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1)
    (hsub : ∀ p ∈ s, p ∈ pairs) {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList s Ω₁ Ω₂) : StateRewrites pairs Ω₁ Ω₂ := by
  induction hrew with
  | nil Ω => exact .refl Ω
  | @cons ℓ_a ℓ_b rest _ _ _ hstep _ ih =>
    exact (StateRewrites.of_rewriteBorrowShr hdisj (hsub _ (.head _)) hstep).trans hdisj
      (ih (fun p hp => hsub p (.tail _ hp)))

private theorem lookup?_bindValSymsEnv_of_containsSym_false {v : Val} (hv : HLLC.Val) (ρ : HLLCEnv)
    {σ : SymId} (hc : v.containsSym σ = Bool.false) :
    (bindValSymsEnv v hv ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction v generalizing hv ρ with
  | sym σ' _ =>
    simp only [Val.containsSym] at hc
    have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp (fun he => by subst he; simp at hc)
    simp [bindValSymsEnv, hne]
  | pair a b iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hc
    cases hv <;> simp [bindValSymsEnv, ihb _ _ hc.2, iha _ _ hc.1]
  | left a _ ih | right a _ ih =>
    cases hv <;> exact ih _ _ hc
  | borrowMut _ a ih | loanShr _ a ih => exact ih _ _ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem lookup?_bindValSymsEnv_ident (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv) (id : Ident) :
    (bindValSymsEnv v hv ρ).lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := by
  induction v generalizing hv ρ with
  | sym σ' _ => simp [bindValSymsEnv, identToHLLC_ne_symVar id σ']
  | pair _ _ iha ihb => cases hv <;> simp [bindValSymsEnv, ihb, iha]
  | left _ _ ih | right _ _ ih => cases hv <;> exact ih _ _
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih _ _
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem SharedReborrowVal.freshSym_of_containsSym_fresh {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {σ : SymId} (hc : v_f.containsSym σ = Bool.true) : Ω.FreshSym σ := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => simp [Val.containsSym] at hc
  | sym _ hfresh => simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; exact hfresh
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hc
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with ha | hb; exact iha ha; exact ihb hb

private theorem SharedReborrowVal.containsLoan_of_mem_splits {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {p : Loan × Loan} (hp : p ∈ splits) : v.containsLoan p.1 = Bool.true := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ => cases hp
  | left _ _ ih | right _ _ ih => simpa [Val.containsLoan] using ih hp
  | pair _ _ _ iha ihb =>
    rcases List.mem_append.mp hp with ha | hb
    · simp [Val.containsLoan, iha ha]
    · simp [Val.containsLoan, ihb hb]
  | loanShr_keep _ ih | loanShr_fresh _ ih => simp [Val.containsLoan, ih hp]
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hp with rfl | hr
    · simp [Val.containsLoan]
    · simp [Val.containsLoan, ih hr]

private def SymsEvalTo (ρ_r : HLLCEnv) : Val → HLLC.Val → Prop
  | .sym σ _, hv => ρ_r.lookup? (symVar σ) = some hv
  | .pair a b, .pair ha hb => SymsEvalTo ρ_r a ha ∧ SymsEvalTo ρ_r b hb
  | .left a _, .inl ha => SymsEvalTo ρ_r a ha
  | .right a _, .inr ha => SymsEvalTo ρ_r a ha
  | .borrowMut _ a, ha => SymsEvalTo ρ_r a ha
  | .loanShr _ a, ha => SymsEvalTo ρ_r a ha
  | _, _ => True

private theorem SharedReborrowVal.symsEvalTo_of_evalVal {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {ρ₀ ρ ρ_r : HLLCEnv} {hv : HLLC.Val} (hev : EvalVal Ω ρ₀ v (some hv))
    (hbind : ∀ σ, v_f.containsSym σ = Bool.true →
      ρ_r.lookup? (symVar σ) = (bindValSymsEnv v_f hv ρ).lookup? (symVar σ)) :
    SymsEvalTo ρ_r v_f hv := by
  induction hpart generalizing ρ hv with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => trivial
  | @sym _ σ _ _ _ =>
    simpa [SymsEvalTo, bindValSymsEnv] using hbind σ (by simp [Val.containsSym])
  | left _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ih h₀ (fun σ hs => hbind σ hs)
  | right _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact ih h₀ (fun σ hs => hbind σ hs)
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ha_ev hb_ev =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      refine ⟨iha (ρ := ρ) ha_ev (fun σ hs => ?_), ihb (ρ := bindValSymsEnv a_f hva ρ) hb_ev (fun σ hs => ?_)⟩
      · have hnb : b_f.containsSym σ = Bool.false :=
          (hdisj σ).elim (fun h => by rw [hs] at h; cases h) id
        exact (hbind σ (by simp [Val.containsSym, hs])).trans
          (lookup?_bindValSymsEnv_of_containsSym_false _ _ hnb)
      · exact hbind σ (by simp [Val.containsSym, hs])
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ h₀ => exact ih h₀ hbind
  | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    cases hev with | loanShr _ h₀ => exact ih h₀ (fun σ hs => hbind σ hs)

private inductive ValSubLoanShr (ℓ : Loan) (w : Val) : Val → Prop where
  | here : ValSubLoanShr ℓ w (.loanShr ℓ w)
  | loanShr {ℓ' : Loan} {u : Val} (h : ValSubLoanShr ℓ w u) : ValSubLoanShr ℓ w (.loanShr ℓ' u)
  | pair_l {a b : Val} (h : ValSubLoanShr ℓ w a) : ValSubLoanShr ℓ w (.pair a b)
  | pair_r {a b : Val} (h : ValSubLoanShr ℓ w b) : ValSubLoanShr ℓ w (.pair a b)
  | left {u : Val} (τ : Ty) (h : ValSubLoanShr ℓ w u) : ValSubLoanShr ℓ w (.left u τ)
  | right {u : Val} (τ : Ty) (h : ValSubLoanShr ℓ w u) : ValSubLoanShr ℓ w (.right u τ)
  | borrowMut {ℓ' : Loan} {u : Val} (h : ValSubLoanShr ℓ w u) : ValSubLoanShr ℓ w (.borrowMut ℓ' u)

private theorem ValSubLoanShr.countLoanShr_pos {ℓ : Loan} {w x : Val}
    (h : ValSubLoanShr ℓ w x) : 0 < x.countLoanShr ℓ := by
  induction h <;> simp [Val.countLoanShr] <;> omega

private theorem ValSubLoanShr.findSharedLoan? {ℓ : Loan} {w x : Val}
    (h : ValSubLoanShr ℓ w x) (hle : x.countLoanShr ℓ ≤ 1) : x.findSharedLoan? ℓ = some w := by
  induction h with
  | here => simp [Val.findSharedLoan?]
  | @loanShr ℓ' u h₀ ih =>
    have hp := h₀.countLoanShr_pos
    simp only [Val.countLoanShr] at hle
    by_cases he : ℓ' = ℓ
    · subst he; simp at hle; omega
    · simp [Val.findSharedLoan?, beq_false_of_ne he,
        ih (by simp [beq_false_of_ne (Ne.symm he)] at hle; omega)]
  | @pair_l a b _ ih =>
    simp only [Val.countLoanShr] at hle
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ih (by omega)]
  | @pair_r a b h₀ ih =>
    have hp := h₀.countLoanShr_pos
    simp only [Val.countLoanShr] at hle
    have ha0 := Val.findSharedLoan?_eq_none_iff.mpr (show a.countLoanShr ℓ = 0 by omega)
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ha0, ih (by omega)]
  | left _ _ ih | right _ _ ih | borrowMut _ ih =>
    simpa [Val.findSharedLoan?] using ih (by simpa [Val.countLoanShr] using hle)

private theorem plain_countLoanShr_zero {v : Val} (hplain : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hplain
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    simp [Val.countLoanShr, iha hplain.1, ihb hplain.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem SharedReborrowVal.sub_of_findSharedLoan? {Ω : State} {ρ₀ ρ_r : HLLCEnv}
    {v v_k v_f u : Val} {splits : List (Loan × Loan)} {ℓ : Loan} {hv : HLLC.Val}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hev : EvalVal Ω ρ₀ v (some hv)) (hse : SymsEvalTo ρ_r v_f hv)
    (hfu : v.findSharedLoan? ℓ = some u) :
    ∃ u_k u_f splits_u hv_u,
      EvalVal Ω ρ₀ u (some hv_u) ∧ SharedReborrowVal Ω u u_k u_f splits_u ∧
      SymsEvalTo ρ_r u_f hv_u ∧ (ValSubLoanShr ℓ u_k v_k ∨ ValSubLoanShr ℓ u_f v_f) := by
  induction hpart generalizing hv with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => simp [Val.findSharedLoan?] at hfu
  | sym hplain _ =>
    rw [Val.findSharedLoan?_eq_none_iff.mpr (plain_countLoanShr_zero hplain ℓ)] at hfu; cases hfu
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      rcases a? with _ | hva <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := ih h₀ hse (by simpa [Val.findSharedLoan?] using hfu)
      exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp (.left τ) (.left τ)⟩
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      rcases a? with _ | hva <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := ih h₀ hse (by simpa [Val.findSharedLoan?] using hfu)
      exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp (.right τ) (.right τ)⟩
  | @pair a _ _ b _ _ _ _ _ _ _ iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ha_ev hb_ev =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hfu
      cases hfa : a.findSharedLoan? ℓ with
      | some ua =>
        rw [hfa] at hfu; cases hfu
        obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := iha ha_ev hse.1 hfa
        exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp .pair_l .pair_l⟩
      | none =>
        rw [hfa] at hfu
        obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := ihb hb_ev hse.2 hfu
        exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp .pair_r .pair_r⟩
  | @loanShr_keep ℓ' _ _ _ _ hinner ih =>
    cases hev with | loanShr _ h₀ =>
      simp only [Val.findSharedLoan?] at hfu
      by_cases hℓ : ℓ' == ℓ
      · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfu; subst hfu
        have heq := eq_of_beq hℓ; subst heq
        exact ⟨_, _, _, hv, h₀, hinner, hse, .inl .here⟩
      · simp only [hℓ] at hfu
        obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := ih h₀ hse hfu
        exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp .loanShr id⟩
  | @loanShr_fresh ℓ' _ _ _ _ hinner ih =>
    cases hev with | loanShr _ h₀ =>
      simp only [Val.findSharedLoan?] at hfu
      by_cases hℓ : ℓ' == ℓ
      · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfu; subst hfu
        have heq := eq_of_beq hℓ; subst heq
        exact ⟨_, _, _, hv, h₀, hinner, hse, .inr .here⟩
      · simp only [hℓ] at hfu
        obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := ih h₀ hse hfu
        exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp id .loanShr⟩
  | @loanShr_split_keep ℓ_a _ _ _ _ _ hinner ih =>
    cases hev with | loanShr _ h₀ =>
      simp only [Val.findSharedLoan?] at hfu
      by_cases hℓ : ℓ_a == ℓ
      · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfu; subst hfu
        have heq := eq_of_beq hℓ; subst heq
        exact ⟨_, _, _, hv, h₀, hinner, hse, .inl .here⟩
      · simp only [hℓ] at hfu
        obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := ih h₀ hse hfu
        exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp .loanShr .loanShr⟩
  | @loanShr_split_fresh ℓ_a _ _ _ _ _ hinner ih =>
    cases hev with | loanShr _ h₀ =>
      simp only [Val.findSharedLoan?] at hfu
      by_cases hℓ : ℓ_a == ℓ
      · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfu; subst hfu
        have heq := eq_of_beq hℓ; subst heq
        exact ⟨_, _, _, hv, h₀, hinner, hse, .inr .here⟩
      · simp only [hℓ] at hfu
        obtain ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub⟩ := ih h₀ hse hfu
        exact ⟨u_k, u_f, sp, hv_u, he, hp, hs, hsub.imp .loanShr .loanShr⟩

private theorem SharedReborrowVal.sub_of_mem_splits {Ω : State} {ρ₀ ρ_r : HLLCEnv}
    {v v_k v_f : Val} {splits : List (Loan × Loan)} {ℓ_a ℓ_r : Loan} {hv : HLLC.Val}
    (hpart : SharedReborrowVal Ω v v_k v_f splits)
    (hev : EvalVal Ω ρ₀ v (some hv)) (hse : SymsEvalTo ρ_r v_f hv)
    (hp : (ℓ_a, ℓ_r) ∈ splits) :
    ∃ u u_k u_f splits_u hv_u,
      ValSubLoanShr ℓ_a u v ∧ EvalVal Ω ρ₀ u (some hv_u) ∧
      SharedReborrowVal Ω u u_k u_f splits_u ∧ SymsEvalTo ρ_r u_f hv_u ∧
      (ValSubLoanShr ℓ_r u_f v_f ∨ ValSubLoanShr ℓ_r u_k v_k) := by
  induction hpart generalizing hv with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ => cases hp
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      rcases a? with _ | hva <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := ih h₀ hse hp
      exact ⟨u, u_k, u_f, sp, hv_u, .left τ hsub_v, he, hpr, hs, hsub.imp (.left τ) (.left τ)⟩
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      rcases a? with _ | hva <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := ih h₀ hse hp
      exact ⟨u, u_k, u_f, sp, hv_u, .right τ hsub_v, he, hpr, hs, hsub.imp (.right τ) (.right τ)⟩
  | pair _ _ _ iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? ha_ev hb_ev =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      rcases List.mem_append.mp hp with ha_p | hb_p
      · obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := iha ha_ev hse.1 ha_p
        exact ⟨u, u_k, u_f, sp, hv_u, .pair_l hsub_v, he, hpr, hs, hsub.imp .pair_l .pair_l⟩
      · obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := ihb hb_ev hse.2 hb_p
        exact ⟨u, u_k, u_f, sp, hv_u, .pair_r hsub_v, he, hpr, hs, hsub.imp .pair_r .pair_r⟩
  | loanShr_keep _ ih =>
    cases hev with | loanShr _ h₀ =>
      obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := ih h₀ hse hp
      exact ⟨u, u_k, u_f, sp, hv_u, .loanShr hsub_v, he, hpr, hs, hsub.imp id .loanShr⟩
  | loanShr_fresh _ ih =>
    cases hev with | loanShr _ h₀ =>
      obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := ih h₀ hse hp
      exact ⟨u, u_k, u_f, sp, hv_u, .loanShr hsub_v, he, hpr, hs, hsub.imp .loanShr id⟩
  | loanShr_split_keep hinner ih =>
    cases hev with | loanShr _ h₀ =>
      rcases List.mem_cons.mp hp with ⟨rfl, rfl⟩ | hr
      · exact ⟨_, _, _, _, hv, .here, h₀, hinner, hse, .inl .here⟩
      · obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := ih h₀ hse hr
        exact ⟨u, u_k, u_f, sp, hv_u, .loanShr hsub_v, he, hpr, hs, hsub.imp .loanShr .loanShr⟩
  | loanShr_split_fresh hinner ih =>
    cases hev with | loanShr _ h₀ =>
      rcases List.mem_cons.mp hp with ⟨rfl, rfl⟩ | hr
      · exact ⟨_, _, _, _, hv, .here, h₀, hinner, hse, .inr .here⟩
      · obtain ⟨u, u_k, u_f, sp, hv_u, hsub_v, he, hpr, hs, hsub⟩ := ih h₀ hse hr
        exact ⟨u, u_k, u_f, sp, hv_u, .loanShr hsub_v, he, hpr, hs, hsub.imp .loanShr .loanShr⟩

private theorem evalVal_rewrites_frame_lt {S₁ S₂ : EnvState} {pairs : List (Loan × Loan)} {d : Nat}
    (hS₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (ih_lt : ∀ ℓ_s ℓ_d z' hv', z'.ty.astDepth < d → S₁.Ω.containsBorrowShrRes ℓ_s →
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
      S₁.Ω.findSharedLoanVal? ℓ_s = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
      ∃ z₂', S₂.Ω.findSharedLoanVal? ℓ_d = some z₂' ∧ EvalVal S₂.Ω S₂.ρ z₂' (some hv'))
    {x y : Val} {hv : HLLC.Val} (heval : EvalVal S₁.Ω S₁.ρ x (some hv))
    (hrew : ValRewrites pairs x y)
    (hx_sym : ∀ σ, x.containsSym σ = Bool.true → ¬ S₁.Ω.FreshSym σ)
    (hx_bor : ∀ ℓ', x.containsBorrowShrRes ℓ' = Bool.true → S₁.Ω.containsBorrowShrRes ℓ')
    (hx_bad : ∀ ℓ' τ_r, IsZeroOf (Val.badBorrowShrResTy ℓ' τ_r) S₁.Ω → x.badBorrowShrResTy ℓ' τ_r = 0)
    (hx_depth : x.ty.astDepth ≤ d) :
    EvalVal S₂.Ω S₂.ρ y (some hv) := by
  have hbor_step : ∀ {ℓ_s ℓ_d τ_b w hv'}, (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
      S₁.Ω.containsBorrowShrRes ℓ_s →
      (∀ τ_r, IsZeroOf (Val.badBorrowShrResTy ℓ_s τ_r) S₁.Ω → ¬ EqUpToRegions τ_b τ_r → False) →
      1 + τ_b.astDepth ≤ d →
      S₁.Ω.findSharedLoanVal? ℓ_s = some w → EvalVal S₁.Ω S₁.ρ w (some hv') →
      ∃ z₂', S₂.Ω.findSharedLoanVal? ℓ_d = some z₂' ∧ EvalVal S₂.Ω S₂.ρ z₂' (some hv') :=
    fun h_or hbor hbad hd hf hw => by
      obtain ⟨τ_ref, hz_l, hz_b⟩ := hS₁.wf_Ω.sharedLoansTyped _
      have hw_d := Ty.astDepth_eq_of_eqUpToRegions (eqUpToRegions_of_findSharedLoanVal? hz_l hf)
      have hτ_eq : EqUpToRegions _ τ_ref := Classical.byContradiction (hbad τ_ref hz_b)
      have hτ_d := Ty.astDepth_eq_of_eqUpToRegions hτ_eq
      exact ih_lt _ _ _ _ (by omega) hbor h_or hf hw
  induction hrew generalizing hv with
  | lit l => generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢; cases heval; exact .lit l
  | rawPtr bi off τ => generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢; cases heval; exact .rawPtr bi off τ
  | sym σ τ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    cases heval; rw [← hsym σ (hx_sym σ (by simp [Val.containsSym]))]; exact .sym σ τ
  | bot _ | loanMut _ _ | ignored _ =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval; cases heval; cases hout
  | pair _ _ iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | @pair _ _ a? b? h₀ h₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact .pair
        (iha h₀ (fun σ h => hx_sym σ (by simp [Val.containsSym, h]))
          (fun ℓ' h => hx_bor ℓ' (by simp [Val.containsBorrowShrRes, h]))
          (fun ℓ' τ_r hz => by have := hx_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy] at this; omega) (by omega))
        (ihb h₁ (fun σ h => hx_sym σ (by simp [Val.containsSym, h]))
          (fun ℓ' h => hx_bor ℓ' (by simp [Val.containsBorrowShrRes, h]))
          (fun ℓ' τ_r hz => by have := hx_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy] at this; omega) (by omega))
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact .left τ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) (by omega))
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval ⊢
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact .right τ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) (by omega))
  | borrowMut ℓ _ ih =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | borrowMut _ h₀ =>
      exact .borrowMut ℓ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) (by omega))
  | loanShr ℓ _ ih =>
    simp only [Val.ty] at hx_depth
    cases heval with | loanShr _ h₀ =>
      exact .loanShr ℓ (ih h₀ (fun σ h => hx_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hx_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hx_bad ℓ' τ_r hz) hx_depth)
  | borrowShr_keep ℓ' τ_b =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | borrowShr _ hf hw =>
      obtain ⟨z₂', hf₂, hw₂⟩ := hbor_step (.inl rfl) (hx_bor ℓ' (by simp [Val.containsBorrowShrRes]))
        (fun τ_r hz hnot => by have := hx_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy, hnot] at this) hx_depth hf hw
      exact .borrowShr τ_b hf₂ hw₂
  | borrowShr_rew τ_b hm =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | borrowShr _ hf hw =>
      obtain ⟨z₂', hf₂, hw₂⟩ := hbor_step (.inr hm) (hx_bor _ (by simp [Val.containsBorrowShrRes]))
        (fun τ_r hz hnot => by have := hx_bad _ τ_r hz; simp [Val.badBorrowShrResTy, hnot] at this) hx_depth hf hw
      exact .borrowShr τ_b hf₂ hw₂
  | borrowRes_keep ℓ' τ_b =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | borrowRes _ hf hw =>
      obtain ⟨z₂', hf₂, hw₂⟩ := hbor_step (.inl rfl) (hx_bor ℓ' (by simp [Val.containsBorrowShrRes]))
        (fun τ_r hz hnot => by have := hx_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy, hnot] at this) hx_depth hf hw
      exact .borrowRes τ_b hf₂ hw₂
  | borrowRes_rew τ_b hm =>
    simp only [Val.ty, Ty.astDepth] at hx_depth
    cases heval with | borrowRes _ hf hw =>
      obtain ⟨z₂', hf₂, hw₂⟩ := hbor_step (.inr hm) (hx_bor _ (by simp [Val.containsBorrowShrRes]))
        (fun τ_r hz hnot => by have := hx_bad _ τ_r hz; simp [Val.badBorrowShrResTy, hnot] at this) hx_depth hf hw
      exact .borrowRes τ_b hf₂ hw₂

private theorem SharedReborrowVal.eval_both_lt {S₁ S₂ : EnvState} {pairs : List (Loan × Loan)} {d : Nat}
    (hS₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (ih_lt : ∀ ℓ_s ℓ_d z' hv', z'.ty.astDepth < d → S₁.Ω.containsBorrowShrRes ℓ_s →
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
      S₁.Ω.findSharedLoanVal? ℓ_s = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
      ∃ z₂', S₂.Ω.findSharedLoanVal? ℓ_d = some z₂' ∧ EvalVal S₂.Ω S₂.ρ z₂' (some hv'))
    {u u_k u_f : Val} {splits_u : List (Loan × Loan)} {hv : HLLC.Val}
    (hpart : SharedReborrowVal S₁.Ω u u_k u_f splits_u)
    (heval : EvalVal S₁.Ω S₁.ρ u (some hv))
    (hse : SymsEvalTo S₂.ρ u_f hv)
    (hu_sym : ∀ σ, u.containsSym σ = Bool.true → ¬ S₁.Ω.FreshSym σ)
    (hu_bor : ∀ ℓ', u.containsBorrowShrRes ℓ' = Bool.true → S₁.Ω.containsBorrowShrRes ℓ')
    (hu_bad : ∀ ℓ' τ_r, IsZeroOf (Val.badBorrowShrResTy ℓ' τ_r) S₁.Ω → u.badBorrowShrResTy ℓ' τ_r = 0)
    (hu_depth : u.ty.astDepth ≤ d) :
    (∀ y_k, ValRewrites pairs u_k y_k → EvalVal S₂.Ω S₂.ρ y_k (some hv)) ∧
    (∀ y_f, ValRewrites pairs u_f y_f → EvalVal S₂.Ω S₂.ρ y_f (some hv)) := by
  induction hpart generalizing hv with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ =>
    exact ⟨fun _ hr => evalVal_rewrites_frame_lt hS₁ hsym ih_lt heval hr hu_sym hu_bor hu_bad hu_depth,
           fun _ hr => evalVal_rewrites_frame_lt hS₁ hsym ih_lt heval hr hu_sym hu_bor hu_bad hu_depth⟩
  | @sym _ σ τ _ _ =>
    refine ⟨fun _ hr => evalVal_rewrites_frame_lt hS₁ hsym ih_lt heval hr hu_sym hu_bor hu_bad hu_depth, ?_⟩
    intro y_f hr; cases hr; exact hse ▸ .sym σ τ
  | left τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval
    simp only [Val.ty, Ty.astDepth] at hu_depth
    cases heval with | @left _ _ a? h₀ =>
      rcases a? with _ | hva <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun σ h => hu_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hu_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hu_bad ℓ' τ_r hz) (by omega)
      exact ⟨fun _ hr => by cases hr with | left _ g => exact .left τ (hk _ g),
             fun _ hr => by cases hr with | left _ g => exact .left τ (hf _ g)⟩
  | right τ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval
    simp only [Val.ty, Ty.astDepth] at hu_depth
    cases heval with | @right _ _ a? h₀ =>
      rcases a? with _ | hva <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun σ h => hu_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hu_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hu_bad ℓ' τ_r hz) (by omega)
      exact ⟨fun _ hr => by cases hr with | right _ g => exact .right τ (hk _ g),
             fun _ hr => by cases hr with | right _ g => exact .right τ (hf _ g)⟩
  | pair _ _ _ iha ihb =>
    generalize hout : (some hv : Option HLLC.Val) = out at heval
    simp only [Val.ty, Ty.astDepth] at hu_depth
    cases heval with | @pair _ _ a? b? ha_ev hb_ev =>
      rcases a? with _ | hva <;> rcases b? with _ | hvb <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      obtain ⟨hak, haf⟩ := iha ha_ev hse.1 (fun σ h => hu_sym σ (by simp [Val.containsSym, h]))
        (fun ℓ' h => hu_bor ℓ' (by simp [Val.containsBorrowShrRes, h]))
        (fun ℓ' τ_r hz => by have := hu_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy] at this; omega) (by omega)
      obtain ⟨hbk, hbf⟩ := ihb hb_ev hse.2 (fun σ h => hu_sym σ (by simp [Val.containsSym, h]))
        (fun ℓ' h => hu_bor ℓ' (by simp [Val.containsBorrowShrRes, h]))
        (fun ℓ' τ_r hz => by have := hu_bad ℓ' τ_r hz; simp [Val.badBorrowShrResTy] at this; omega) (by omega)
      exact ⟨fun _ hr => by cases hr with | pair ga gb => exact .pair (hak _ ga) (hbk _ gb),
             fun _ hr => by cases hr with | pair ga gb => exact .pair (haf _ ga) (hbf _ gb)⟩
  | @loanShr_keep ℓ' _ _ _ _ _ ih =>
    simp only [Val.ty] at hu_depth
    cases heval with | loanShr _ h₀ =>
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun σ h => hu_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hu_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hu_bad ℓ' τ_r hz) hu_depth
      exact ⟨fun _ hr => by cases hr with | loanShr _ g => exact .loanShr ℓ' (hk _ g), hf⟩
  | @loanShr_fresh ℓ' _ _ _ _ _ ih =>
    simp only [Val.ty] at hu_depth
    cases heval with | loanShr _ h₀ =>
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun σ h => hu_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hu_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hu_bad ℓ' τ_r hz) hu_depth
      exact ⟨hk, fun _ hr => by cases hr with | loanShr _ g => exact .loanShr ℓ' (hf _ g)⟩
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih =>
    simp only [Val.ty] at hu_depth
    cases heval with | loanShr _ h₀ =>
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun σ h => hu_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hu_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hu_bad ℓ' τ_r hz) hu_depth
      exact ⟨fun _ hr => by cases hr with | loanShr _ g => exact .loanShr ℓ_a (hk _ g),
             fun _ hr => by cases hr with | loanShr _ g => exact .loanShr ℓ_r (hf _ g)⟩
  | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    simp only [Val.ty] at hu_depth
    cases heval with | loanShr _ h₀ =>
      obtain ⟨hk, hf⟩ := ih h₀ hse (fun σ h => hu_sym σ (by simpa [Val.containsSym] using h))
        (fun ℓ' h => hu_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
        (fun ℓ' τ_r hz => by simpa [Val.badBorrowShrResTy] using hu_bad ℓ' τ_r hz) hu_depth
      exact ⟨fun _ hr => by cases hr with | loanShr _ g => exact .loanShr ℓ_r (hk _ g),
             fun _ hr => by cases hr with | loanShr _ g => exact .loanShr ℓ_a (hf _ g)⟩

private theorem ValSubLoanShr.of_findSharedLoan? {ℓ : Loan} {w x : Val}
    (hf : x.findSharedLoan? ℓ = some w) : ValSubLoanShr ℓ w x := by
  induction x with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases hℓ : ℓ' == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hf; subst hf
      exact eq_of_beq hℓ ▸ .here
    · simp only [hℓ] at hf; exact .loanShr (ih hf)
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases ha : a.findSharedLoan? ℓ with
    | some _ => rw [ha] at hf; cases hf; exact .pair_l (iha ha)
    | none => rw [ha] at hf; exact .pair_r (ihb hf)
  | left _ τ ih => exact .left τ (ih (by simpa [Val.findSharedLoan?] using hf))
  | right _ τ ih => exact .right τ (ih (by simpa [Val.findSharedLoan?] using hf))
  | borrowMut _ _ ih => exact .borrowMut (ih (by simpa [Val.findSharedLoan?] using hf))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem ValSubLoanShr.of_valRewrites {pairs : List (Loan × Loan)} {ℓ : Loan} {w₁ x₁ x₂ : Val}
    (hsub : ValSubLoanShr ℓ w₁ x₁) (hrew : ValRewrites pairs x₁ x₂) :
    ∃ w₂, ValSubLoanShr ℓ w₂ x₂ ∧ ValRewrites pairs w₁ w₂ := by
  induction hsub generalizing x₂ with
  | here => cases hrew with | loanShr _ gw => exact ⟨_, .here, gw⟩
  | loanShr _ ih =>
    cases hrew with | loanShr _ gu => obtain ⟨w₂, hs, gr⟩ := ih gu; exact ⟨w₂, .loanShr hs, gr⟩
  | pair_l _ ih =>
    cases hrew with | pair ga _ => obtain ⟨w₂, hs, gr⟩ := ih ga; exact ⟨w₂, .pair_l hs, gr⟩
  | pair_r _ ih =>
    cases hrew with | pair _ gb => obtain ⟨w₂, hs, gr⟩ := ih gb; exact ⟨w₂, .pair_r hs, gr⟩
  | left τ _ ih =>
    cases hrew with | left _ gu => obtain ⟨w₂, hs, gr⟩ := ih gu; exact ⟨w₂, .left τ hs, gr⟩
  | right τ _ ih =>
    cases hrew with | right _ gu => obtain ⟨w₂, hs, gr⟩ := ih gu; exact ⟨w₂, .right τ hs, gr⟩
  | borrowMut _ ih =>
    cases hrew with | borrowMut _ gu => obtain ⟨w₂, hs, gr⟩ := ih gu; exact ⟨w₂, .borrowMut hs, gr⟩

private theorem findSharedLoanVal?_pushAbs_of_sub_Ω₁ {pairs : List (Loan × Loan)}
    {Ω₁ Ω₃ : State} {A : RegionAbs} {h : Hole} {x w₁ : Val} {ℓ : Loan}
    (hSR : StateRewrites pairs Ω₁ Ω₃) (huniq_r : (Ω₃.pushAbs A).UniqueLoanShr)
    (hlook : Ω₁.lookup h = some x) (hsub : ValSubLoanShr ℓ w₁ x) :
    ∃ w₃, (Ω₃.pushAbs A).findSharedLoanVal? ℓ = some w₃ ∧ ValRewrites pairs w₁ w₃ := by
  have hroot : (∃ id r₁, Ω₁ id = some r₁ ∧ ValSubLoanShr ℓ w₁ r₁) ∨
      (∃ B₁ ∈ Ω₁.abs, ∃ r₁ ∈ B₁.vals, ValSubLoanShr ℓ w₁ r₁) := by
    induction h generalizing x with
    | id id => exact .inl ⟨id, x, hlook, hsub⟩
    | abs absId idx =>
      simp only [State.lookup] at hlook
      cases hB : Ω₁.findAbs? absId with
      | none => simp [hB] at hlook
      | some B₁ =>
        simp only [hB] at hlook
        exact .inr ⟨B₁, List.mem_of_find?_eq_some hB, x, List.mem_of_getElem? hlook, hsub⟩
    | step h₀ δ ih =>
      cases δ <;> simp only [State.lookup] at hlook <;> (split at hlook <;> try contradiction) <;> cases hlook
      · exact ih ‹_› (.pair_l hsub)
      · exact ih ‹_› (.pair_r hsub)
      · exact ih ‹_› (.left _ hsub)
      · exact ih ‹_› (.right _ hsub)
      · exact ih ‹_› (.borrowMut hsub)
      · exact ih ‹_› (.loanShr hsub)
  rcases hroot with ⟨id, r₁, hr₁, hs₁⟩ | ⟨B₁, hB₁, r₁, hr₁, hs₁⟩
  · obtain ⟨r₃, hr₃, gr⟩ := hSR.1 id r₁ hr₁
    obtain ⟨w₃, hs₃, gw⟩ := hs₁.of_valRewrites gr
    have hle : r₃.countLoanShr ℓ ≤ 1 := (huniq_r ℓ).1 id r₃ hr₃
    exact ⟨w₃, (State.findSharedLoanVal?_eq_some_iff (huniq_r ℓ)).mpr
      (.inl ⟨id, r₃, hr₃, hs₃.findSharedLoan? hle⟩), gw⟩
  · obtain ⟨B₃, hB₃, r₃, hr₃, gr⟩ := hSR.2.2 B₁ hB₁ r₁ hr₁
    obtain ⟨w₃, hs₃, gw⟩ := hs₁.of_valRewrites gr
    have hB_mem : B₃ ∈ (Ω₃.pushAbs A).abs := List.mem_append_left _ hB₃
    have hle : r₃.countLoanShr ℓ ≤ 1 := by
      have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) hB_mem)
      have h2 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ) hr₃)
      have htot := (huniq_r ℓ).2.2.1; dsimp [absSumCnt, listSumCnt] at h1 h2 htot; omega
    exact ⟨w₃, (State.findSharedLoanVal?_eq_some_iff (huniq_r ℓ)).mpr
      (.inr ⟨B₃, hB_mem, r₃, hr₃, hs₃.findSharedLoan? hle⟩), gw⟩

private theorem findSharedLoanVal?_pushAbs_of_sub_A {Ω₃ : State} {A : RegionAbs} {x w : Val} {ℓ : Loan}
    (huniq_r : (Ω₃.pushAbs A).UniqueLoanShr) (hx : x ∈ A.vals) (hsub : ValSubLoanShr ℓ w x) :
    (Ω₃.pushAbs A).findSharedLoanVal? ℓ = some w := by
  have hA_mem : A ∈ (Ω₃.pushAbs A).abs := List.mem_append_right _ (List.mem_singleton_self _)
  have hle : x.countLoanShr ℓ ≤ 1 := by
    have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) hA_mem)
    have h2 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ) hx)
    have htot := (huniq_r ℓ).2.2.1; dsimp [absSumCnt, listSumCnt] at h1 h2 htot; omega
  exact (State.findSharedLoanVal?_eq_some_iff (huniq_r ℓ)).mpr (.inr ⟨A, hA_mem, x, hx, hsub.findSharedLoan? hle⟩)

private theorem badBorrowShrResTy_of_findSharedLoan_sub {u z : Val} {ℓ ℓ' : Loan} {τ_ref : Ty}
    (hf : u.findSharedLoan? ℓ = some z) (hz : u.badBorrowShrResTy ℓ' τ_ref = 0) :
    z.badBorrowShrResTy ℓ' τ_ref = 0 := by
  induction u with
  | loanShr ℓ₀ w ih =>
    simp only [Val.findSharedLoan?, Val.badBorrowShrResTy] at hf hz
    split at hf
    · cases hf; exact hz
    · exact ih hf hz
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, Val.badBorrowShrResTy, HOrElse.hOrElse, OrElse.orElse] at hf hz
    cases ha : a.findSharedLoan? ℓ with
    | some _ => rw [ha] at hf; cases hf; exact iha ha (by omega)
    | none => rw [ha] at hf; exact ihb hf (by omega)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hf) (by simpa [Val.badBorrowShrResTy] using hz)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem reborrow_hole_step {S₁ S₂ : EnvState} {Ω₁ Ω₃ : State} {A : RegionAbs}
    {pairs : List (Loan × Loan)} {h : Hole} {u w_new : Val} {d : Nat}
    (hS₁ : S₁.WF) (hS₂_Ω : S₂.Ω = Ω₃.pushAbs A)
    (hSR : StateRewrites pairs Ω₁ Ω₃) (huniq_r : (Ω₃.pushAbs A).UniqueLoanShr)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₁)
    (huniq_h : h.UniqueAbsIn S₁.Ω)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (ih_lt : ∀ ℓ_s ℓ_d z' hv', z'.ty.astDepth < d → S₁.Ω.containsBorrowShrRes ℓ_s →
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
      S₁.Ω.findSharedLoanVal? ℓ_s = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
      ∃ z₂', S₂.Ω.findSharedLoanVal? ℓ_d = some z₂' ∧ EvalVal S₂.Ω S₂.ρ z₂' (some hv'))
    (h_inner : ∀ ℓ z₁ hv, z₁.ty.astDepth ≤ d →
      u.findSharedLoan? ℓ = some z₁ → EvalVal S₁.Ω S₁.ρ z₁ (some hv) →
      ∃ z₂, S₂.Ω.findSharedLoanVal? ℓ = some z₂ ∧ EvalVal S₂.Ω S₂.ρ z₂ (some hv))
    (hg : ∀ hv_u, u.ty.astDepth ≤ d → EvalVal S₁.Ω S₁.ρ u (some hv_u) →
      ∀ y_h, ValRewrites pairs w_new y_h → EvalVal S₂.Ω S₂.ρ y_h (some hv_u)) :
    ∀ ℓ z₁ hv, z₁.ty.astDepth ≤ d →
      S₁.Ω.findSharedLoanVal? ℓ = some z₁ → EvalVal S₁.Ω S₁.ρ z₁ (some hv) →
      ∃ z₂, S₂.Ω.findSharedLoanVal? ℓ = some z₂ ∧ EvalVal S₂.Ω S₂.ρ z₂ (some hv) := by
  have hz_frame : ∀ {ℓ z₁ z₃ hv}, z₁.ty.astDepth ≤ d → S₁.Ω.findSharedLoanVal? ℓ = some z₁ →
      EvalVal S₁.Ω S₁.ρ z₁ (some hv) → ValRewrites pairs z₁ z₃ → EvalVal S₂.Ω S₂.ρ z₃ (some hv) :=
    fun {ℓ z₁ z₃ hv} hd hf hev hr => evalVal_rewrites_frame_lt hS₁ hsym ih_lt hev hr
      (fun _ hs hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hs))
      (fun _ hb => containsBorrowShrRes_of_findSharedLoanVal? hf hb)
      (fun _ _ hz => by
        rcases (State.findSharedLoanVal?_eq_some_iff (hS₁.uniqueLoanShr ℓ)).mp hf with
          ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
        · exact badBorrowShrResTy_of_findSharedLoan_sub hfr (hz.1 id' r₁ hid')
        · have hBz := list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hB)
          exact badBorrowShrResTy_of_findSharedLoan_sub hfr (list_sum_eq_zero_iff.mp hBz _ (List.mem_map_of_mem hr₁))) hd
  induction h generalizing u w_new with
  | id id_r =>
    intro ℓ z₁ hv hd hfind hev
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    rcases (State.findSharedLoanVal?_eq_some_iff (hS₁.uniqueLoanShr ℓ)).mp hfind with
      ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
    · by_cases he : id' = id_r
      · subst he; rw [hlook] at hid'; injection hid' with hr; subst hr
        exact h_inner ℓ z₁ hv hd hfr hev
      · obtain ⟨z₃, hf₃, gr⟩ := findSharedLoanVal?_pushAbs_of_sub_Ω₁ (h := .id id') hSR huniq_r
          (by simp [State.lookup, ← hupd, State.set_ne _ _ he, hid']) (.of_findSharedLoan? hfr)
        exact ⟨z₃, hS₂_Ω ▸ hf₃, hz_frame hd hfind hev gr⟩
    · obtain ⟨B₃, hB₃, r₃', hr₃', gr⟩ := hSR.2.2 B (by rw [← hupd]; exact hB) r₁ hr₁
      obtain ⟨z₃, hs₃, gz⟩ := (ValSubLoanShr.of_findSharedLoan? hfr).of_valRewrites gr
      have hB_mem : B₃ ∈ (Ω₃.pushAbs A).abs := List.mem_append_left _ hB₃
      have hle : r₃'.countLoanShr ℓ ≤ 1 := by
        have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := fun D => listSumCnt (Val.countLoanShr ℓ) D.vals) hB_mem)
        have h2 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ) hr₃')
        have htot := (huniq_r ℓ).2.2.1; dsimp [absSumCnt, listSumCnt] at h1 h2 htot; omega
      exact ⟨z₃, hS₂_Ω ▸ (State.findSharedLoanVal?_eq_some_iff (huniq_r ℓ)).mpr
        (.inr ⟨B₃, hB_mem, r₃', hr₃', hs₃.findSharedLoan? hle⟩), hz_frame hd hfind hev gz⟩
  | abs absId idx =>
    intro ℓ z₁ hv hd hfind hev
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : S₁.Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A₀ =>
      simp only [hA] at hlook hupd; split at hupd <;> try contradiction
      rename_i hlt; injection hupd with hΩ
      rcases (State.findSharedLoanVal?_eq_some_iff (hS₁.uniqueLoanShr ℓ)).mp hfind with
        ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
      · obtain ⟨z₃, hf₃, gr⟩ := findSharedLoanVal?_pushAbs_of_sub_Ω₁ (h := .id id') hSR huniq_r
          (by simpa [State.lookup, ← hΩ] using hid') (.of_findSharedLoan? hfr)
        exact ⟨z₃, hS₂_Ω ▸ hf₃, hz_frame hd hfind hev gr⟩
      · by_cases hb_eq : (B.absId == absId) = Bool.true
        · have hA_eq : A₀.absId = absId := eq_of_beq (@List.find?_some RegionAbs (fun D => D.absId == absId) _ _ hA)
          have hBA : B = A₀ := eq_of_find?_of_countP_le_one hA (hS₁.wf_Ω.allUniqueAbs.uniqueAbsAt absId) hB hb_eq
          subst hBA; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr₁
          by_cases hi_eq : i = idx
          · subst hi_eq; rw [List.getElem?_eq_getElem hi] at hlook; injection hlook with hu; subst hu
            exact h_inner ℓ z₁ hv hd hfr hev
          · obtain ⟨z₃, hf₃, gr⟩ := findSharedLoanVal?_pushAbs_of_sub_Ω₁ (h := .abs absId i) hSR huniq_r
              (by simp [State.lookup, ← hΩ, State.findAbs?_updateAbsVals_self hA,
                List.getElem?_set_ne (Ne.symm hi_eq), List.getElem?_eq_getElem hi])
              (.of_findSharedLoan? hfr)
            exact ⟨z₃, hS₂_Ω ▸ hf₃, hz_frame hd hfind hev gr⟩
        · have hB₁ : B ∈ Ω₁.abs := by rw [← hΩ]; exact List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hb_eq]⟩
          obtain ⟨B₃, hB₃, r₃', hr₃', gr⟩ := hSR.2.2 B hB₁ r₁ hr₁
          obtain ⟨z₃, hs₃, gz⟩ := (ValSubLoanShr.of_findSharedLoan? hfr).of_valRewrites gr
          have hB_mem : B₃ ∈ (Ω₃.pushAbs A).abs := List.mem_append_left _ hB₃
          have hle : r₃'.countLoanShr ℓ ≤ 1 := by
            have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := fun D => listSumCnt (Val.countLoanShr ℓ) D.vals) hB_mem)
            have h2 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ) hr₃')
            have htot := (huniq_r ℓ).2.2.1; dsimp [absSumCnt, listSumCnt] at h1 h2 htot; omega
          exact ⟨z₃, hS₂_Ω ▸ (State.findSharedLoanVal?_eq_some_iff (huniq_r ℓ)).mpr
            (.inr ⟨B₃, hB_mem, r₃', hr₃', hs₃.findSharedLoan? hle⟩), hz_frame hd hfind hev gz⟩
  | step h₀ δ ih =>
    have huniq₀ : h₀.UniqueAbsIn S₁.Ω := huniq_h
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i v₀ u₁ hpair; injection hlook with hu; subst hu; simp only [hpair] at hupd
      have hlook₁ := State.lookup_of_update_uniqueAbsIn hupd huniq₀
      refine ih hpair hupd huniq₀ (fun ℓ z₁ hv hd hfp hev => ?_) (fun hv_p hd_p hev_p y_p hy_p => ?_)
      · simp only [Val.findSharedLoan?] at hfp
        cases hf₀ : v₀.findSharedLoan? ℓ with
        | some _ => rw [hf₀] at hfp; cases hfp; exact h_inner ℓ z₁ hv hd hf₀ hev
        | none =>
          rw [hf₀] at hfp; change u₁.findSharedLoan? ℓ = some z₁ at hfp
          have hfind₁ := State.findSharedLoanVal?_of_lookup (w := z₁) (hS₁.uniqueLoanShr ℓ) hpair huniq₀
            (by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, hfp])
          obtain ⟨z₃, hf₃, gz⟩ := findSharedLoanVal?_pushAbs_of_sub_Ω₁ hSR huniq_r hlook₁
            (.pair_r (.of_findSharedLoan? hfp))
          exact ⟨z₃, hS₂_Ω ▸ hf₃, hz_frame hd hfind₁ hev gz⟩
      · simp only [Val.ty, Ty.astDepth] at hd_p
        generalize hout : (some hv_p : Option HLLC.Val) = out at hev_p
        cases hev_p with | @pair _ _ a? b? h₀_ev h₁_ev =>
          cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
          subst hout; cases hy_p with | pair ga gb =>
            exact .pair (hg _ (by omega) h₀_ev _ ga)
              (evalVal_rewrites_frame_lt hS₁ hsym ih_lt h₁_ev gb
                (fun _ hs hfr => hfr (EnvState.containsSym_of_lookup hpair (by simp [Val.containsSym, hs])))
                (fun _ hb => containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hb]))
                (fun _ _ hz => by have := badBorrowShrResTy_of_lookup hz hpair; simp [Val.badBorrowShrResTy] at this; omega)
                (by omega))
    · split at hlook <;> try contradiction
      rename_i u₀ v₁ hpair; injection hlook with hu; subst hu; simp only [hpair] at hupd
      have hlook₁ := State.lookup_of_update_uniqueAbsIn hupd huniq₀
      refine ih hpair hupd huniq₀ (fun ℓ z₁ hv hd hfp hev => ?_) (fun hv_p hd_p hev_p y_p hy_p => ?_)
      · simp only [Val.findSharedLoan?] at hfp
        cases hf₀ : u₀.findSharedLoan? ℓ with
        | some _ =>
          rw [hf₀] at hfp; cases hfp
          have hfind₁ := State.findSharedLoanVal?_of_lookup (w := z₁) (hS₁.uniqueLoanShr ℓ) hpair huniq₀
            (by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀])
          obtain ⟨z₃, hf₃, gz⟩ := findSharedLoanVal?_pushAbs_of_sub_Ω₁ hSR huniq_r hlook₁
            (.pair_l (.of_findSharedLoan? hf₀))
          exact ⟨z₃, hS₂_Ω ▸ hf₃, hz_frame hd hfind₁ hev gz⟩
        | none => rw [hf₀] at hfp; exact h_inner ℓ z₁ hv hd hfp hev
      · simp only [Val.ty, Ty.astDepth] at hd_p
        generalize hout : (some hv_p : Option HLLC.Val) = out at hev_p
        cases hev_p with | @pair _ _ a? b? h₀_ev h₁_ev =>
          cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
          subst hout; cases hy_p with | pair ga gb =>
            exact .pair
              (evalVal_rewrites_frame_lt hS₁ hsym ih_lt h₀_ev ga
                (fun _ hs hfr => hfr (EnvState.containsSym_of_lookup hpair (by simp [Val.containsSym, hs])))
                (fun _ hb => containsBorrowShrRes_of_lookup hpair (by simp [Val.containsBorrowShrRes, hb]))
                (fun _ _ hz => by have := badBorrowShrResTy_of_lookup hz hpair; simp [Val.badBorrowShrResTy] at this; omega)
                (by omega))
              (hg _ (by omega) h₁_ev _ gb)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      refine ih hl hupd huniq₀ (fun ℓ z₁ hv hd hfl hev => h_inner ℓ z₁ hv hd hfl hev) (fun hv_l hd_l hev_l y_l hy_l => ?_)
      simp only [Val.ty, Ty.astDepth] at hd_l
      generalize hout : (some hv_l : Option HLLC.Val) = out at hev_l
      cases hev_l with | @left _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; cases hy_l with | left _ g => exact .left τ₁ (hg _ (by omega) h₀_ev _ g)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hr; injection hlook with hu; subst hu; simp only [hr] at hupd
      refine ih hr hupd huniq₀ (fun ℓ z₁ hv hd hfr hev => h_inner ℓ z₁ hv hd hfr hev) (fun hv_r hd_r hev_r y_r hy_r => ?_)
      simp only [Val.ty, Ty.astDepth] at hd_r
      generalize hout : (some hv_r : Option HLLC.Val) = out at hev_r
      cases hev_r with | @right _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; cases hy_r with | right _ g => exact .right τ₀ (hg _ (by omega) h₀_ev _ g)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hb; injection hlook with hu; subst hu; simp only [hb] at hupd
      refine ih hb hupd huniq₀ (fun ℓ z₁ hv hd hfb hev => h_inner ℓ z₁ hv hd hfb hev) (fun hv_b hd_b hev_b y_b hy_b => ?_)
      simp only [Val.ty, Ty.astDepth] at hd_b
      cases hev_b with | borrowMut _ h₀_ev =>
        cases hy_b with | borrowMut _ g => exact .borrowMut ℓ₀ (hg _ (by omega) h₀_ev _ g)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      have hlook₁ := State.lookup_of_update_uniqueAbsIn hupd huniq₀
      refine ih hl hupd huniq₀ (fun ℓ z₁ hv hd hfl hev => ?_)
        (fun hv_l hd_l hev_l y_l hy_l => by
          cases hev_l with | loanShr _ h₀_ev =>
            cases hy_l with | loanShr _ g => exact .loanShr ℓ₀ (hg _ hd_l h₀_ev _ g))
      simp only [Val.findSharedLoan?] at hfl
      by_cases hℓ : ℓ₀ == ℓ
      · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfl; subst hfl
        have heq : ℓ₀ = ℓ := eq_of_beq hℓ; subst heq
        obtain ⟨z₃, hf₃, gz⟩ := findSharedLoanVal?_pushAbs_of_sub_Ω₁ hSR huniq_r hlook₁ .here
        exact ⟨z₃, hS₂_Ω ▸ hf₃, hg hv hd hev z₃ gz⟩
      · simp only [hℓ] at hfl; exact h_inner ℓ z₁ hv hd hfl hev

private theorem RewriteBorrowShr.toRewriteBorrowShrRes {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂ := by
  induction h with
  | refl => exact .refl _
  | step _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq

private theorem countLoanShr_le_one_of_lookup {Ω : State} {h : Hole} {x : Val} {ℓ : Loan}
    (huniq : Ω.UniqueLoanShr) (hlook : Ω.lookup h = some x) : x.countLoanShr ℓ ≤ 1 := by
  induction h generalizing x with
  | id id => exact (huniq ℓ).1 id x hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      have hA_mem := List.mem_of_find?_eq_some hA
      have hx_mem := List.mem_of_getElem? hlook
      have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) hA_mem)
      have h2 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ) hx_mem)
      have htot := (huniq ℓ).2.2.1; dsimp [absSumCnt, listSumCnt] at h1 h2 htot; omega
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> (split at hlook <;> try contradiction) <;> cases hlook
    · have := ih ‹_›; simp [Val.countLoanShr] at this; omega
    · have := ih ‹_›; simp [Val.countLoanShr] at this; omega
    · have := ih ‹_›; simpa [Val.countLoanShr] using this
    · have := ih ‹_›; simpa [Val.countLoanShr] using this
    · have := ih ‹_›; simpa [Val.countLoanShr] using this
    · have := ih ‹_›; simp [Val.countLoanShr] at this; split at this <;> omega

private theorem find_in_keep_or_fresh {pairs : List (Loan × Loan)} {Ω₁ Ω₃ : State} {A : RegionAbs}
    {h_loan : Hole} {w_hole v_keep v_fresh w : Val} {ℓ₀ ℓ₁ ℓ : Loan}
    (hSR : StateRewrites pairs Ω₁ Ω₃) (huniq_r : (Ω₃.pushAbs A).UniqueLoanShr)
    (hlook₁ : Ω₁.lookup h_loan = some w_hole)
    (hloc : (w_hole = .loanShr ℓ₁ v_fresh ∧ A.vals = [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep]) ∨
            (w_hole = .loanShr ℓ₀ v_keep ∧ A.vals = [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh]))
    (hsub : ValSubLoanShr ℓ w (.loanShr ℓ₀ v_keep) ∨ ValSubLoanShr ℓ w (.loanShr ℓ₁ v_fresh)) :
    ∃ z_r, (Ω₃.pushAbs A).findSharedLoanVal? ℓ = some z_r ∧ ValRewrites pairs w z_r := by
  rcases hloc with ⟨rfl, hA⟩ | ⟨rfl, hA⟩
  · rcases hsub with hk | hf
    · exact ⟨w, findSharedLoanVal?_pushAbs_of_sub_A huniq_r (by simp [hA]) hk, .refl w⟩
    · exact findSharedLoanVal?_pushAbs_of_sub_Ω₁ hSR huniq_r hlook₁ hf
  · rcases hsub with hk | hf
    · exact findSharedLoanVal?_pushAbs_of_sub_Ω₁ hSR huniq_r hlook₁ hk
    · exact ⟨w, findSharedLoanVal?_pushAbs_of_sub_A huniq_r (by simp [hA]) hf, .refl w⟩

private theorem eval_part_of_findSharedLoanVal? {S₁ S₂ : EnvState} {pairs : List (Loan × Loan)} {d : Nat}
    (hS₁ : S₁.WF)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (ih_lt : ∀ ℓ_s ℓ_d z' hv', z'.ty.astDepth < d → S₁.Ω.containsBorrowShrRes ℓ_s →
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
      S₁.Ω.findSharedLoanVal? ℓ_s = some z' → EvalVal S₁.Ω S₁.ρ z' (some hv') →
      ∃ z₂', S₂.Ω.findSharedLoanVal? ℓ_d = some z₂' ∧ EvalVal S₂.Ω S₂.ρ z₂' (some hv'))
    {ℓ_u : Loan} {u u_k u_f : Val} {splits_u : List (Loan × Loan)} {hv : HLLC.Val}
    (hf_u : S₁.Ω.findSharedLoanVal? ℓ_u = some u)
    (hpart : SharedReborrowVal S₁.Ω u u_k u_f splits_u)
    (heval : EvalVal S₁.Ω S₁.ρ u (some hv))
    (hse : SymsEvalTo S₂.ρ u_f hv)
    (hu_depth : u.ty.astDepth ≤ d) :
    (∀ y_k, ValRewrites pairs u_k y_k → EvalVal S₂.Ω S₂.ρ y_k (some hv)) ∧
    (∀ y_f, ValRewrites pairs u_f y_f → EvalVal S₂.Ω S₂.ρ y_f (some hv)) :=
  hpart.eval_both_lt hS₁ hsym ih_lt heval hse
    (fun _ hs hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf_u hs))
    (fun _ hb => containsBorrowShrRes_of_findSharedLoanVal? hf_u hb)
    (fun _ _ hz => by
      rcases (State.findSharedLoanVal?_eq_some_iff (hS₁.uniqueLoanShr ℓ_u)).mp hf_u with
        ⟨id', r₁, hid', hfr⟩ | ⟨B, hB, r₁, hr₁, hfr⟩
      · exact badBorrowShrResTy_of_findSharedLoan_sub hfr (hz.1 id' r₁ hid')
      · have hBz := list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hB)
        exact badBorrowShrResTy_of_findSharedLoan_sub hfr (list_sum_eq_zero_iff.mp hBz _ (List.mem_map_of_mem hr₁)))
    hu_depth

private theorem not_freshLoan_of_lookup {Ω : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hc : u.containsLoan ℓ = Bool.true) : ¬ Ω.FreshLoan ℓ := by
  induction h generalizing u with
  | id id => exact fun hf => hf (.inl ⟨id, u, hlook, hc⟩)
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hlook
    | some A =>
      simp only [hA] at hlook
      exact fun hf => hf (.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨u, List.mem_of_getElem? hlook, hc⟩⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> (split at hlook <;> try contradiction) <;> cases hlook
    · exact ih ‹_› (by simp [Val.containsLoan, hc])
    · exact ih ‹_› (by simp [Val.containsLoan, hc])
    · exact ih ‹_› (by simpa [Val.containsLoan] using hc)
    · exact ih ‹_› (by simpa [Val.containsLoan] using hc)
    · exact ih ‹_› (by simp [Val.containsLoan, hc])
    · exact ih ‹_› (by simp [Val.containsLoan, hc])

theorem evalValWithPrev_root_of_hole_update_tgt {S₁ S₂ : EnvState} {Ω₁ : State}
    {h : Hole} {id_r : Ident} {u w_new v₁ v₂ : Val} {hv₀ : HLLC.Val}
    (hroot : h.rootIdent? = some id_r)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₁)
    (hv₁ : S₁.Ω id_r = some v₁) (hv₂ : Ω₁ id_r = some v₂)
    (hlook_ρ : S₁.ρ.lookup? (identToHLLC id_r) = some hv₀)
    (hev₁ : EvalValWithPrev S₁.Ω S₁.ρ v₁ (some hv₀) (some hv₀))
    (hshr : SharedLoansEvalPreserved S₁ S₂)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hw : ∀ hv_u, evalHolePrev? S₁.ρ h = some hv_u →
      EvalValWithPrev S₁.Ω S₁.ρ u (some hv_u) (some hv_u) →
      EvalValWithPrev S₂.Ω S₂.ρ w_new (some hv_u) (some hv_u)) :
    EvalValWithPrev S₂.Ω S₂.ρ v₂ (some hv₀) (some hv₀) := by
  induction h generalizing u w_new with
  | id id' =>
    simp only [Hole.rootIdent?, State.lookup, State.update, Option.some.injEq] at hroot hlook hupd
    subst hroot; rw [hv₁] at hlook; injection hlook with hu; subst hu
    rw [← hupd, State.set_self] at hv₂; injection hv₂ with hw₂; subst hw₂
    exact hw hv₀ hlook_ρ hev₁
  | abs _ _ => simp [Hole.rootIdent?] at hroot
  | step h₀ δ ih =>
    change h₀.rootIdent? = some id_r at hroot
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      refine ih hroot hp hupd (fun hv_p hep hevp => ?_)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? h₀_ev h₁_ev =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        exact .pair (hw _ (by simp [evalHolePrev?, hep, fstHLLCOpt]) h₀_ev)
          (h₁_ev.frame (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr)
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      refine ih hroot hp hupd (fun hv_p hep hevp => ?_)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? h₀_ev h₁_ev =>
        cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        exact .pair
          (h₀_ev.frame (fun σ hs => hsym σ (fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs]))))
            (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr)
          (hw _ (by simp [evalHolePrev?, hep, sndHLLCOpt]) h₁_ev)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      refine ih hroot hl hupd (fun hv_l hel hevl => ?_)
      generalize hout : (some hv_l : Option HLLC.Val) = out at hevl
      cases hevl with | @left _ _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .left τ₁ (hw _ (by simp [evalHolePrev?, hel, inlPrevHLLCOpt]) h₀_ev)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hr; injection hlook with hu; subst hu; simp only [hr] at hupd
      refine ih hroot hr hupd (fun hv_r her hevr => ?_)
      generalize hout : (some hv_r : Option HLLC.Val) = out at hevr
      cases hevr with | @right _ _ _ a? h₀_ev =>
        cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
        subst hout; exact .right τ₀ (hw _ (by simp [evalHolePrev?, her, inrPrevHLLCOpt]) h₀_ev)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hb; injection hlook with hu; subst hu; simp only [hb] at hupd
      exact ih hroot hb hupd (fun hv_b heb hevb => by cases hevb with | borrowMut _ h₀ => exact .borrowMut ℓ₀ (hw _ heb h₀))
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih hroot hl hupd (fun hv_l hel hevl => by cases hevl with | loanShr _ h₀ => exact .loanShr ℓ₀ (hw _ hel h₀))

private theorem reborrow_valCoherent_core {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh w_hole : Val}
    {splits : List (Loan × Loan)} {A : RegionAbs} {hv? : Option HLLC.Val}
    (hS : S_l.WF) (huniq_r : (Ω₃.pushAbs A).UniqueLoanShr)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h_loan w_hole = some Ω₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hloc : (w_hole = .loanShr ℓ₁ v_fresh ∧ A.vals = [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep]) ∨
            (w_hole = .loanShr ℓ₀ v_keep ∧ A.vals = [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh])) :
    (S_l.stepTo (Ω₃.pushAbs A)
      ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
        (backVar A.absId) (.lam (tmpVar 0) (.val (.lit .unit))))).ValCoherent := by
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS.uniqueLoanShr ℓ₀) hlook huniq
  obtain ⟨hv_v, hev_v⟩ := hS.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  let pairs := (ℓ₀, ℓ₁) :: splits
  let ρ_r := (bindValSymsEnv v_fresh hv_v S_l.ρ).set (backVar A.absId) (.lam (tmpVar 0) (.val (.lit .unit)))
  let S_r : EnvState := { Ω := Ω₃.pushAbs A, ρ := ρ_r }
  change S_r.ValCoherent
  have hlook₁ := State.lookup_of_update_uniqueAbsIn hupd huniq
  have hsym_r : ∀ σ, ¬ S_l.Ω.FreshSym σ → S_r.ρ.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ) := fun σ hnot => by
    have hc : v_fresh.containsSym σ = Bool.false := by
      cases hb : v_fresh.containsSym σ
      · rfl
      · exact False.elim (hnot (hpart.freshSym_of_containsSym_fresh hb))
    simp [S_r, ρ_r, symVar_ne_backVar σ A.absId, lookup?_bindValSymsEnv_of_containsSym_false _ _ hc]
  have hse_v : SymsEvalTo S_r.ρ v_fresh hv_v :=
    hpart.symsEvalTo_of_evalVal (ρ := S_l.ρ) hev_v (fun σ _ => by simp [S_r, ρ_r, symVar_ne_backVar σ A.absId])
  have hdisj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 ≠ p₂.1 := fun p₁ hp₁ p₂ hp₂ heq => by
    have hf₁ : S_l.Ω.FreshLoan p₁.2 := by
      rcases List.mem_cons.mp hp₁ with rfl | h; exact hfreshLoan; exact hfreshSplits _ h
    have hnf₂ : ¬ S_l.Ω.FreshLoan p₂.1 := by
      rcases List.mem_cons.mp hp₂ with rfl | h
      · exact not_freshLoan_of_lookup hlook (by simp [Val.containsLoan])
      · exact not_freshLoan_of_lookup hlook (by simp [Val.containsLoan, hpart.containsLoan_of_mem_splits h])
    exact hnf₂ (heq ▸ hf₁)
  have hSR : StateRewrites pairs Ω₁ Ω₃ :=
    (StateRewrites.of_rewriteBorrowShrRes hdisj (.head _) hrew).trans hdisj
      (StateRewrites.of_rewriteBorrowShrList hdisj (fun _ h => .tail _ h) hrewSplits)
  have hshr_all : ∀ d ℓ_s ℓ_d z₀ hv, z₀.ty.astDepth ≤ d →
      (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
      S_l.Ω.findSharedLoanVal? ℓ_s = some z₀ → EvalVal S_l.Ω S_l.ρ z₀ (some hv) →
      ∃ z_r, S_r.Ω.findSharedLoanVal? ℓ_d = some z_r ∧ EvalVal S_r.Ω S_r.ρ z_r (some hv) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      have ih_lt : ∀ ℓ_s ℓ_d z' hv', z'.ty.astDepth < d → S_l.Ω.containsBorrowShrRes ℓ_s →
          (ℓ_d = ℓ_s ∨ (ℓ_s, ℓ_d) ∈ pairs) →
          S_l.Ω.findSharedLoanVal? ℓ_s = some z' → EvalVal S_l.Ω S_l.ρ z' (some hv') →
          ∃ z₂', S_r.Ω.findSharedLoanVal? ℓ_d = some z₂' ∧ EvalVal S_r.Ω S_r.ρ z₂' (some hv') :=
        fun ℓ_s ℓ_d z' hv' hlt _ hor hf' hev' => ih z'.ty.astDepth hlt ℓ_s ℓ_d z' hv' (Nat.le_refl _) hor hf' hev'
      intro ℓ_s ℓ_d z₀ hv hd hor hfind hev
      rcases hor with rfl | hm
      · refine reborrow_hole_step hS rfl hSR huniq_r hlook hupd huniq hsym_r ih_lt
          (fun ℓ z₁ hv₁ hd₁ hfu hev₁ => ?_) (fun hv_u hd_u hev_u y_h hy_h => ?_) ℓ_d z₀ hv hd hfind hev
        · simp only [Val.findSharedLoan?] at hfu
          by_cases hℓ : ℓ₀ == ℓ
          · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfu; subst hfu
            have heq := eq_of_beq hℓ; subst heq; cases hev_v.det hev₁
            obtain ⟨z₂, hf₂, gr⟩ := find_in_keep_or_fresh hSR huniq_r hlook₁ hloc (.inl .here)
            exact ⟨z₂, hf₂, (eval_part_of_findSharedLoanVal? hS hsym_r ih_lt hf₀ hpart hev_v hse_v hd₁).1 z₂ gr⟩
          · simp only [hℓ, Bool.false_eq_true, ↓reduceIte] at hfu
            have hf₁ := State.findSharedLoanVal?_of_lookup (w := z₁) (hS.uniqueLoanShr ℓ) hlook huniq
              (by simp [Val.findSharedLoan?, hℓ, hfu])
            obtain ⟨u_k, u_f, _, hv_u, he_u, hp_u, hs_u, hsub⟩ := hpart.sub_of_findSharedLoan? hev_v hse_v hfu
            cases he_u.det hev₁
            have hboth := eval_part_of_findSharedLoanVal? hS hsym_r ih_lt hf₁ hp_u hev₁ hs_u hd₁
            rcases hsub with hk | hf
            · obtain ⟨z₂, hf₂, gr⟩ := find_in_keep_or_fresh hSR huniq_r hlook₁ hloc (.inl (.loanShr hk))
              exact ⟨z₂, hf₂, hboth.1 z₂ gr⟩
            · obtain ⟨z₂, hf₂, gr⟩ := find_in_keep_or_fresh hSR huniq_r hlook₁ hloc (.inr (.loanShr hf))
              exact ⟨z₂, hf₂, hboth.2 z₂ gr⟩
        · cases hev_u with | loanShr _ hv' =>
            cases hev_v.det hv'
            have hboth := eval_part_of_findSharedLoanVal? hS hsym_r ih_lt hf₀ hpart hev_v hse_v hd_u
            rcases hloc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (cases hy_h with | loanShr _ g => first | exact .loanShr _ (hboth.2 _ g) | exact .loanShr _ (hboth.1 _ g))
      · rcases List.mem_cons.mp hm with ⟨rfl, rfl⟩ | hp
        · cases hf₀.symm.trans hfind; cases hev_v.det hev
          obtain ⟨z_r, hf_r, gr⟩ := find_in_keep_or_fresh hSR huniq_r hlook₁ hloc (.inr .here)
          exact ⟨z_r, hf_r, (eval_part_of_findSharedLoanVal? hS hsym_r ih_lt hf₀ hpart hev_v hse_v hd).2 z_r gr⟩
        · obtain ⟨u, u_k, u_f, _, hv_u, hsub_v, he_u, hp_u, hs_u, hsub_d⟩ := hpart.sub_of_mem_splits hev_v hse_v hp
          have hfu := State.findSharedLoanVal?_of_lookup (hS.uniqueLoanShr ℓ_s) hlook huniq
            (hsub_v.loanShr.findSharedLoan? (countLoanShr_le_one_of_lookup hS.uniqueLoanShr hlook))
          cases hfu.symm.trans hfind; cases he_u.det hev
          have hboth := eval_part_of_findSharedLoanVal? hS hsym_r ih_lt hfu hp_u hev hs_u hd
          rcases hsub_d with hf | hk
          · obtain ⟨z_r, hf_r, gr⟩ := find_in_keep_or_fresh hSR huniq_r hlook₁ hloc (.inr (.loanShr hf))
            exact ⟨z_r, hf_r, hboth.2 z_r gr⟩
          · obtain ⟨z_r, hf_r, gr⟩ := find_in_keep_or_fresh hSR huniq_r hlook₁ hloc (.inl (.loanShr hk))
            exact ⟨z_r, hf_r, hboth.1 z_r gr⟩
  have hshr_pres : SharedLoansEvalPreserved S_l S_r :=
    fun ℓ z₀ hv _ hf hev => hshr_all z₀.ty.astDepth ℓ ℓ z₀ hv (Nat.le_refl _) (.inl rfl) hf hev
  have hpairs_r : ∀ ℓ_a ℓ_b z_a out, (ℓ_a, ℓ_b) ∈ pairs →
      S_r.Ω.findSharedLoanVal? ℓ_a = some z_a → EvalVal S_r.Ω S_r.ρ z_a out →
      ∃ z_b, S_r.Ω.findSharedLoanVal? ℓ_b = some z_b ∧ EvalVal S_r.Ω S_r.ρ z_b out :=
    fun ℓ_a ℓ_b z_a out hm hf_a hev_a => by
      have ⟨z₀, hfz₀⟩ : ∃ z₀, S_l.Ω.findSharedLoanVal? ℓ_a = some z₀ := by
        rcases List.mem_cons.mp hm with ⟨rfl, rfl⟩ | hp
        · exact ⟨v, hf₀⟩
        · obtain ⟨u, _, _, _, _, hsub_v, _, _, _, _⟩ := hpart.sub_of_mem_splits hev_v hse_v hp
          exact ⟨u, State.findSharedLoanVal?_of_lookup (hS.uniqueLoanShr ℓ_a) hlook huniq
            (hsub_v.loanShr.findSharedLoan? (countLoanShr_le_one_of_lookup hS.uniqueLoanShr hlook))⟩
      obtain ⟨hv_a, hev_z₀⟩ := hS.evalVal_of_findSharedLoanVal? hfz₀
      obtain ⟨z_a', hf_a', hev_a'⟩ := hshr_all z₀.ty.astDepth ℓ_a ℓ_a z₀ hv_a (Nat.le_refl _) (.inl rfl) hfz₀ hev_z₀
      cases hf_a.symm.trans hf_a'; cases hev_a.det hev_a'
      exact hshr_all z₀.ty.astDepth ℓ_a ℓ_b z₀ hv_a (Nat.le_refl _) (.inr hm) hfz₀ hev_z₀
  have hboth_v := eval_part_of_findSharedLoanVal? hS hsym_r
    (fun ℓ_s ℓ_d z' hv' _ _ hor hf' hev' => hshr_all z'.ty.astDepth ℓ_s ℓ_d z' hv' (Nat.le_refl _) hor hf' hev')
    hf₀ hpart hev_v hse_v (Nat.le_refl _)
  have hev_whole : EvalVal S_r.Ω S_r.ρ w_hole (some hv_v) := by
    rcases hloc with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact .loanShr _ (hboth_v.2 _ (.refl _))
    · exact .loanShr _ (hboth_v.1 _ (.refl _))
  intro id w₃ hlook₃ hnb₃
  obtain ⟨w₁, hw₁, gr⟩ := hSR.2.1 id w₃ hlook₃
  have hnb₁ : w₁.isBot = Bool.false := gr.isBot_eq.symm.trans hnb₃
  have hid_eq : S_r.ρ.lookup? (identToHLLC id) = S_l.ρ.lookup? (identToHLLC id) := by
    simp [S_r, ρ_r, identToHLLC_ne_backVar id A.absId, lookup?_bindValSymsEnv_ident]
  by_cases hroot : h_loan.rootIdent? = some id
  · have ⟨v₁, hv₁, hnb_v₁⟩ : ∃ v₁, S_l.Ω id = some v₁ ∧ v₁.isBot = Bool.false := by
      cases h_loan with
      | id _ => simp [Hole.rootIdent?] at hroot; subst hroot; exact ⟨_, hlook, rfl⟩
      | abs _ _ => simp [Hole.rootIdent?] at hroot
      | step _ _ => exact State.root_not_bot_of_step_lookup hroot hlook
    obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS.val_coherent id v₁ hv₁ hnb_v₁
    have hw_ev : EvalValWithPrev S_r.Ω S_r.ρ w₁ (some hv₀) (some hv₀) :=
      evalValWithPrev_root_of_hole_update_tgt hroot hlook hupd hv₁ hw₁ hlook_ρ hev₁ hshr_pres hsym_r
        (fun hv_u _ hevp => by
          cases hevp.det (EvalValWithPrev.of_evalVal_some (.loanShr ℓ₀ hev_v) (some hv_u))
          exact EvalValWithPrev.of_evalVal_some hev_whole (some hv_v))
    exact ⟨hv₀, hid_eq.trans hlook_ρ, hw_ev.of_valRewrites hpairs_r gr⟩
  · have hv₁ : S_l.Ω id = some w₁ := (State.update_apply_ne_rootIdent? hupd hroot) ▸ hw₁
    obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS.val_coherent id w₁ hv₁ hnb₁
    have hw_ev : EvalValWithPrev S_r.Ω S_r.ρ w₁ (some hv₀) (some hv₀) :=
      hev₁.frame (S₂ := S_r) (fun σ hs => hsym_r σ (fun hf => hf (.inl ⟨id, w₁, hv₁, hs⟩)))
        (fun _ hb => containsBorrowShrRes_of_lookup (h := .id id) hv₁ hb) hshr_pres
    exact ⟨hv₀, hid_eq.trans hlook_ρ, hw_ev.of_valRewrites hpairs_r gr⟩

theorem reborrowSharedLoan_valCoherent {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS : S_l.WF)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃) :
    (S_l.stepTo
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).ValCoherent :=
  reborrow_valCoherent_core hS
    ((StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_uniqueLoanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr)
    hlook hpart hfreshLoan hupd hrew heval huniq hfreshSplits hrewSplits (.inl ⟨rfl, rfl⟩)

theorem reborrowSharedBorrow_valCoherent {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS : S_l.WF)
    (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r) :
    (S_l.stepTo
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
      ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
        (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))).ValCoherent :=
  reborrow_valCoherent_core hS
    ((StateRelEnv.reborrowSharedBorrow (regions := regions) hloan hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_uniqueLoanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr)
    hloan hpart hfreshLoan hupd hrew.toRewriteBorrowShrRes heval huniq hfreshSplits hrewSplits (.inr ⟨rfl, rfl⟩)

end LeanDev.LLBCSharp
