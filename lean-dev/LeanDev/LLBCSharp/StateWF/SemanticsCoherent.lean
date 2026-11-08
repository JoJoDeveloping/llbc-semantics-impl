/-
  Preservation of `EnvState.ValCoherent` and `EnvState.WF` Across Operational Judgments
  (`EvalOpEnv`, `EvalRvalEnv`, `ReorgEnv`, and Overwrite-and-Save Writes).
-/
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

namespace LeanDev.LLBCSharp

/-! ## 1. Value & Hole-Update Coherence Helpers -/

theorem EvalVal.congr_find_and_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {z : Val}
    {out : Option HLLC.Val} (heval : EvalVal Ω₁ ρ₁ z out)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym_z : ∀ σ, z.containsSym σ = Bool.true → ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (hsym_shr : ∀ ℓ w σ, Ω₁.findSharedLoanVal? ℓ = some w → w.containsSym σ = Bool.true →
      ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ z out := by
  induction heval with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym_z σ (by simp [Val.containsSym])]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun σ h => hsym_z σ (by simp [Val.containsSym, h]))
      (ih₁ fun σ h => hsym_z σ (by simp [Val.containsSym, h]))
  | left τ _ ih => exact .left τ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | right τ _ ih => exact .right τ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | borrowShr τ hf _ ih => exact .borrowShr τ ((hfind _).trans hf) (ih (hsym_shr _ _ · hf))
  | borrowRes τ hf _ ih => exact .borrowRes τ ((hfind _).trans hf) (ih (hsym_shr _ _ · hf))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValWithPrev.congr_find_and_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {z : Val}
    {prev? out : Option HLLC.Val} (heval : EvalValWithPrev Ω₁ ρ₁ z prev? out)
    (hfind : ∀ ℓ, Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym_z : ∀ σ, z.containsSym σ = Bool.true → ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (hsym_shr : ∀ ℓ w σ, Ω₁.findSharedLoanVal? ℓ = some w → w.containsSym σ = Bool.true →
      ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalValWithPrev Ω₂ ρ₂ z prev? out := by
  induction heval with
  | lit l p => exact .lit l p
  | sym σ τ p => rw [← hsym_z σ (by simp [Val.containsSym])]; exact .sym σ τ p
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun σ h => hsym_z σ (by simp [Val.containsSym, h]))
      (ih₁ fun σ h => hsym_z σ (by simp [Val.containsSym, h]))
  | left τ _ ih => exact .left τ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | right τ _ ih => exact .right τ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun σ h => hsym_z σ (by simpa [Val.containsSym] using h))
  | borrowShr τ p hf hev =>
    exact .borrowShr τ p ((hfind _).trans hf) (hev.congr_find_and_sym hfind (hsym_shr _ _ · hf) hsym_shr)
  | borrowRes τ p hf hev =>
    exact .borrowRes τ p ((hfind _).trans hf) (hev.congr_find_and_sym hfind (hsym_shr _ _ · hf) hsym_shr)
  | bot τ p => exact .bot τ p
  | loanMut ℓ τ p => exact .loanMut ℓ τ p
  | ignored τ p => exact .ignored τ p

theorem valCoherent_of_hole_update_bot {S₁ : EnvState} {Ω₂ : State} {h : Hole} {u : Val} {τ : Ty}
    (hvc₁ : S₁.ValCoherent) (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h (.bot τ) = some Ω₂)
    (hshr : SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := S₁.ρ }) :
    EnvState.ValCoherent { Ω := Ω₂, ρ := S₁.ρ } :=
  valCoherent_of_hole_update_same hvc₁ hlook hupd hshr (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ hb => by simp [Val.isBot] at hb) (fun hv_u _ _ _ => .bot τ (some hv_u))

theorem EnvState.WF.set_fresh_symVar {S : EnvState} (hS : S.WF) {σ' : SymId}
    (hfresh : S.FreshSym σ') (w : HLLC.Val) :
    (S.stepTo S.Ω (S.ρ.set (symVar σ') w)).WF := by
  have hsym : ∀ σ, ¬ S.Ω.FreshSym σ → (S.ρ.set (symVar σ') w).lookup? (symVar σ) = S.ρ.lookup? (symVar σ) :=
    fun σ hnot => by
      have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp fun he => hnot (he ▸ hfresh)
      simp [hne]
  refine ⟨hS.toRhoWF.set_symVar σ' w, hS.wf_Ω, hS.uniqueLoanShr, hS.loanShrClean, fun id z hg hnb => ?_⟩
  obtain ⟨hv, hlook_ρ, hev⟩ := hS.val_coherent id z hg hnb
  exact ⟨hv, by simp [identToHLLC_ne_symVar id σ', hlook_ρ],
    hev.congr_find_and_sym (fun _ => rfl)
      (fun σ hc => hsym σ (fun hf => hf (.inl ⟨id, z, hg, hc⟩)))
      (fun ℓ u σ hf hc => hsym σ (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)))⟩

theorem EnvState.WF.evalVal_some_of_containsLoanShr {S : EnvState} (hS : S.WF) {v : Val}
    (hno : v.hasNoBotLoanMutIgnored = Bool.true)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S.ρ.lookup? (symVar σ) = some hv)
    (hloan : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → S.Ω.containsLoanShr ℓ) :
    ∃ hv, EvalVal S.Ω S.ρ v (some hv) := by
  induction v with
  | lit l => exact ⟨.lit (evalLit l), .lit l⟩
  | sym σ τ => obtain ⟨hv, hl⟩ := hsym σ (by simp [Val.containsSym]); exact ⟨hv, hl ▸ .sym σ τ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoBotLoanMutIgnored, Bool.and_eq_true] at hno
    obtain ⟨a, ha⟩ := ih₀ hno.1 (fun σ h => hsym σ (by simp [Val.containsSym, h]))
      (fun ℓ h => hloan ℓ (by simp [Val.containsBorrowShrRes, h]))
    obtain ⟨b, hb⟩ := ih₁ hno.2 (fun σ h => hsym σ (by simp [Val.containsSym, h]))
      (fun ℓ h => hloan ℓ (by simp [Val.containsBorrowShrRes, h]))
    exact ⟨.pair a b, .pair ha hb⟩
  | left v τ ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ h => hloan ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨.inl a, .left τ ha⟩
  | right v τ ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ h => hloan ℓ (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨.inr a, .right τ ha⟩
  | borrowMut ℓ v ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ' h => hloan ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨a, .borrowMut ℓ ha⟩
  | loanShr ℓ v ih =>
    obtain ⟨a, ha⟩ := ih hno (fun σ h => hsym σ (by simpa [Val.containsSym] using h))
      (fun ℓ' h => hloan ℓ' (by simpa [Val.containsBorrowShrRes] using h))
    exact ⟨a, .loanShr ℓ ha⟩
  | borrowShr ℓ τ =>
    obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
      (hloan ℓ (by simp [Val.containsBorrowShrRes]))
    obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
    exact ⟨hv, .borrowShr τ hf hev⟩
  | borrowRes ℓ τ =>
    obtain ⟨w, hf⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hS.uniqueLoanShr ℓ)
      (hloan ℓ (by simp [Val.containsBorrowShrRes]))
    obtain ⟨hv, hev⟩ := hS.evalVal_of_findSharedLoanVal? hf
    exact ⟨hv, .borrowRes τ hf hev⟩
  | bot _ | loanMut _ _ | ignored _ => simp [Val.hasNoBotLoanMutIgnored] at hno

theorem evalVal_some_of_set_wf {S : EnvState} (hS : S.WF) {v : Val}
    (hno : v.hasNoBotLoanMutIgnored = Bool.true)
    (hno_shr : ∀ ℓ, v.containsLoanShr ℓ = Bool.false)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S.ρ.lookup? (symVar σ) = some hv)
    (hwf_set : ∀ id, S.Ω id = none → (S.Ω.set id v).WF) :
    ∃ hv, EvalVal S.Ω S.ρ v (some hv) := by
  obtain ⟨u, hu⟩ := S.Ω.exists_fresh_unnamed
  refine hS.evalVal_some_of_containsLoanShr hno hsym fun ℓ hb => ?_
  have hls := (hwf_set (.unnamed u) hu).borrowShrResHasLoan ℓ
    (.inl ⟨.unnamed u, v, State.set_self .., hb⟩)
  rcases hls with ⟨id', w, hg, hc⟩ | hA
  · by_cases he : id' = .unnamed u
    · subst he; rw [State.set_self] at hg; cases hg; rw [hno_shr ℓ] at hc; cases hc
    · rw [State.set_ne _ _ he] at hg; exact .inl ⟨id', w, hg, hc⟩
  · exact .inr hA

/-! ## 2. `EvalOpEnv` and `EvalRvalEnv` Preservation of `EnvState.WF` -/

theorem CopyValEnv.lookup?_unchanged {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v v' ρ') :
    (∀ σ, ¬ S.Ω.FreshSym σ → ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
    (∀ id, ρ'.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id)) := by
  induction hcopy with
  | scalar _ _ | sharedBorrow _ _ _ => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨fun σ hnot => (ih₁.1 σ hnot).trans (ih₀.1 σ hnot),
      fun id => (ih₁.2 id).trans (ih₀.2 id)⟩
  | @sym _ _ σ' _ _ _ hfresh _ =>
    refine ⟨fun σ hnot => ?_, fun id => by simp [identToHLLC_ne_symVar id σ']⟩
    have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp fun he => hnot (he ▸ hfresh)
    simp [hne]

/-- Bundled operand evaluation `EvalOpEnv` preserves `EnvState.WF`. -/
theorem EvalOpEnv.preserves_wf {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.WF) (heval : EvalOpEnv m S op v S') : S'.WF := by
  induction heval with
  | @move S₀ Ω' p _ _ _ hlook _ hupd _ =>
    obtain ⟨hu', hz', hf'⟩ := (EvalOpEnv.move ‹_› hlook ‹_› hupd ‹_› (m := m)).toEvalOp.preserves_loanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean
    refine ⟨(EvalOpEnv.move ‹_› hlook ‹_› hupd ‹_› (m := m)).preserves_rhoWF hS.toRhoWF,
      (EvalOp.preserves_wf hS.wf_Ω (EvalOpEnv.move ‹_› hlook ‹_› hupd ‹_› (m := m)).toEvalOp).1,
      hu', hz', valCoherent_of_hole_update_bot hS.val_coherent hlook hupd
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ _ => hf' ℓ)⟩
  | copy hread hcopy =>
    obtain ⟨hsym, hid⟩ := hcopy.lookup?_unchanged
    refine ⟨(EvalOpEnv.copy hread hcopy).preserves_rhoWF hS.toRhoWF,
      hS.wf_Ω, hS.uniqueLoanShr, hS.loanShrClean, fun id z hg hnb => ?_⟩
    obtain ⟨hv, hlook_ρ, hev⟩ := hS.val_coherent id z hg hnb
    exact ⟨hv, (hid id).trans hlook_ρ, hev.congr_find_and_sym (fun _ => rfl)
      (fun σ hc => hsym σ (fun hf => hf (.inl ⟨id, z, hg, hc⟩)))
      (fun ℓ u σ hf hc => hsym σ (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc)))⟩
  | const _ => exact hS
  | sumLeft _ ih | sumRight _ ih => exact ih hS
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hS)

theorem EvalOpEnv.evalVal_some {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.WF) (heval : EvalOpEnv m S op v S') :
    S'.WF ∧ ∃ hv, EvalVal S'.Ω S'.ρ v (some hv) := by
  have hS' := heval.preserves_wf hS
  have hcan := heval.toEvalOp.canTakeMutBor_true
  exact ⟨hS', evalVal_some_of_set_wf hS'
    (Val.hasNoBotLoanMutIgnored_of_canTakeImmBor (Val.canTakeImmBor_of_canTakeMutBor hcan))
    (fun ℓ => Val.containsLoanShr_false_of_canEndMutBor ℓ (Val.canEndMutBor_of_canTakeMutBor hcan))
    (heval.preserves_rhoWF_and_sym_bound hS.toRhoWF).2.2
    (EvalOp.preserves_wf hS.wf_Ω heval.toEvalOp).2⟩

theorem EvalRval.hasNoBotLoanMutIgnored {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') : v.hasNoBotLoanMutIgnored = Bool.true := by
  cases hrv with
  | op heval =>
    exact Val.hasNoBotLoanMutIgnored_of_canTakeImmBor
      (Val.canTakeImmBor_of_canTakeMutBor heval.canTakeMutBor_true)
  | mutBorrow _ _ hvalid _ _ _ _ =>
    simpa [Val.hasNoBotLoanMutIgnored] using
      Val.hasNoBotLoanMutIgnored_of_canTakeImmBor (Val.canTakeImmBor_of_canTakeMutBor hvalid)
  | _ => rfl

/-- Bundled assignable rvalue evaluation `EvalRvalEnv` preserves `EnvState.WF`. -/
theorem EvalRvalEnv.preserves_wf {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.WF) (hrv : EvalRvalEnv m S rv v S') : S'.WF := by
  cases hrv with
  | op heval | unOpNeg heval | unOpNot heval => exact heval.preserves_wf hS
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact h₁.preserves_wf (h₀.preserves_wf hS)
  | unOpNegSym _ heval hfresh | unOpNotSym _ heval hfresh =>
    exact (heval.preserves_wf hS).set_fresh_symVar hfresh _
  | binOpArithSym _ _ h₀ h₁ _ _ _ hfresh _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ hfresh _ _ =>
    exact (h₁.preserves_wf (h₀.preserves_wf hS)).set_fresh_symVar hfresh _
  | @mutBorrow Ω' _ h v₀ ℓ τ hres hlook hvalid hfresh hupd hsize hty =>
    have hrv₀ := EvalRvalEnv.mutBorrow (m := m) hres hlook hvalid hfresh hupd hsize hty
    obtain ⟨hu', hz'⟩ := hrv₀.toEvalRval.preserves_loanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean
    have hns := hres.insideSharedValue_false_of_ne_imm (by decide)
    have hc := Val.canEndMutBor_of_canTakeMutBor hvalid
    have hf_eq : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = S.Ω.findSharedLoanVal? ℓ' := fun ℓ' =>
      update_preserves_findSharedLoanVal?_of_find_eq hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hns hlook hupd
        (Nat.zero_le _) (by rw [Val.findSharedLoan?_eq_none_iff.mpr rfl,
          Val.findSharedLoan?_eq_none_iff.mpr (Val.countLoanShr_eq_zero_of_containsLoanShr_false
            (Val.containsLoanShr_false_of_canEndMutBor ℓ' hc))])
    exact ⟨hrv₀.preserves_rhoWF hS.toRhoWF, (EvalRval.preserves_wf hS.wf_Ω hrv₀.toEvalRval).1, hu', hz',
      valCoherent_of_hole_update_same hS.val_coherent hlook hupd
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf_eq ℓ')
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => (Val.badInShared_and_clean_of_canTakeMutBor hvalid).2.2)
        (fun hv_u _ _ _ => .loanMut ℓ τ (some hv_u))⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd; cases hupd; exact hS
    · exact (StateRelEnv.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
        (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)) hvalid).preserves_wf hS
  | @reservedBorrow _ _ h _ _ _ hres hlook hvalid hloan hupd =>
    have huniq := hS.wf_Ω.allUniqueAbs.uniqueAbsIn h
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd; cases hupd; exact hS
    · exact (StateRelEnv.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
        (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)) hvalid).preserves_wf hS

theorem EvalRvalEnv.evalVal_some {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hS : S.WF) (hrv : EvalRvalEnv m S rv v S') :
    S'.WF ∧ ∃ hv, EvalVal S'.Ω S'.ρ v (some hv) := by
  have hS' := hrv.preserves_wf hS
  exact ⟨hS', evalVal_some_of_set_wf hS' hrv.toEvalRval.hasNoBotLoanMutIgnored
    hrv.toEvalRval.no_loanShr_and_clean.1
    (hrv.preserves_rhoWF_and_sym_bound hS.toRhoWF).2
    (EvalRval.preserves_wf hS.wf_Ω hrv.toEvalRval).2⟩

/-! ## 3. `ReorgEnv` Preservation of `EnvState.WF` -/

private theorem lookup?_bindReleaseTupleEnv_unchanged (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) {x : Var}
    (hx : ∀ p ∈ pairs, x ≠ symVar p.2.1 ∧ x ≠ anonVar p.1) :
    (bindReleaseTupleEnv ρ pairs hv?).lookup? x = ρ.lookup? x := by
  induction pairs generalizing ρ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    obtain ⟨hσ, hu⟩ := hx (u, σ, τ) (.head _)
    have hstep (w : HLLC.Val) : (((ρ.set (symVar σ) w).set (anonVar u) w).lookup? x) = ρ.lookup? x := by
      simp [hu, hσ]
    have hrest := fun q hq => hx q (.tail _ hq)
    cases rest with
    | nil => exact hstep _
    | cons _ _ =>
      cases hv? with
      | none => exact (ih _ none hrest).trans (hstep _)
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact (ih _ (some v_rest) hrest).trans (hstep v₀)
        | _ => exact (ih _ none hrest).trans (hstep _)

private theorem lookup?_bindReleaseTupleEnv_mem (ρ : HLLCEnv)
    {pairs : List (Unnamed × SymId × Ty)} (hv? : Option HLLC.Val)
    (hnd_u : (pairs.map Prod.fst).Nodup) (hnd_s : (pairs.map (fun p => p.2.1)).Nodup)
    {u : Unnamed} {σ : SymId} {τ : Ty} (hmem : (u, σ, τ) ∈ pairs) :
    ∃ hv, (bindReleaseTupleEnv ρ pairs hv?).lookup? (anonVar u) = some hv ∧
      (bindReleaseTupleEnv ρ pairs hv?).lookup? (symVar σ) = some hv := by
  induction pairs generalizing ρ hv? with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    obtain ⟨hu₀, hnd_u'⟩ := List.nodup_cons.mp hnd_u
    obtain ⟨hσ₀, hnd_s'⟩ := List.nodup_cons.mp hnd_s
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl, rfl⟩ | htl
    · have hun_u : ∀ q ∈ rest, anonVar u ≠ symVar q.2.1 ∧ anonVar u ≠ anonVar q.1 :=
        fun q hq => ⟨anonVar_ne_symVar u q.2.1, mt anonVar_inj.mp fun he => hu₀ (List.mem_map.mpr ⟨q, hq, he.symm⟩)⟩
      have hun_s : ∀ q ∈ rest, symVar σ ≠ symVar q.2.1 ∧ symVar σ ≠ anonVar q.1 :=
        fun q hq => ⟨mt symVar_inj.mp fun he => hσ₀ (List.mem_map.mpr ⟨q, hq, he.symm⟩), (anonVar_ne_symVar q.1 σ).symm⟩
      have hstep (w : HLLC.Val) (hv' : Option HLLC.Val) :
          ∃ hv, (bindReleaseTupleEnv ((ρ.set (symVar σ) w).set (anonVar u) w) rest hv').lookup? (anonVar u) = some hv ∧
            (bindReleaseTupleEnv ((ρ.set (symVar σ) w).set (anonVar u) w) rest hv').lookup? (symVar σ) = some hv :=
        ⟨w, by rw [lookup?_bindReleaseTupleEnv_unchanged _ _ _ hun_u]; simp,
          by rw [lookup?_bindReleaseTupleEnv_unchanged _ _ _ hun_s]; simp [(anonVar_ne_symVar u σ).symm]⟩
      cases rest with
      | nil =>
        exact ⟨hv?.getD (defaultHLLCVal τ), by simp [bindReleaseTupleEnv],
          by simp [bindReleaseTupleEnv, (anonVar_ne_symVar u σ).symm]⟩
      | cons _ _ =>
        cases hv? with
        | none => exact hstep _ none
        | some hv =>
          cases hv with
          | pair v₀ v_rest => exact hstep v₀ (some v_rest)
          | _ => exact hstep _ none
    · cases rest with
      | nil => cases htl
      | cons _ _ =>
        cases hv? with
        | none => exact ih _ none hnd_u' hnd_s' htl
        | some hv =>
          cases hv with
          | pair v₀ v_rest => exact ih _ (some v_rest) hnd_u' hnd_s' htl
          | _ => exact ih _ none hnd_u' hnd_s' htl

private theorem BindShrReleasesEnv.lookup?_unchanged {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (h : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out) {x : Var}
    (hx : ∀ p ∈ shrPairs, x ≠ anonVar p.1) :
    ρ_out.lookup? x = ρ.lookup? x := by
  induction h with
  | nil _ => rfl
  | @cons u _ _ _ _ _ _ _ _ ih =>
    exact (ih fun q hq => hx q (.tail _ hq)).trans
      (HLLCEnv.lookup?_setOpt_of_ne _ (hx _ (.head _)) _)

private theorem BindShrReleasesEnv.lookup?_mem {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (h : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out)
    (hnd : (shrPairs.map Prod.fst).Nodup)
    {u : Unnamed} {ℓ : Loan} {τ : Ty} {hv : HLLC.Val} (hmem : (u, ℓ, τ) ∈ shrPairs)
    (heval_hv : ∀ ρ_cur, (∀ σ, ρ_cur.lookup? (symVar σ) = ρ.lookup? (symVar σ)) →
      EvalVal Ω_rem ρ_cur (.borrowShr ℓ τ) (some hv)) :
    ρ_out.lookup? (anonVar u) = some hv := by
  induction h with
  | nil _ => cases hmem
  | @cons u₀ ℓ₀ τ₀ rest ρ₀ _ hv₀? hev₀ hrest ih =>
    obtain ⟨hu₀, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl, rfl⟩ | htl
    · cases hev₀.det (heval_hv ρ₀ fun _ => rfl)
      rw [hrest.lookup?_unchanged fun q hq =>
        mt anonVar_inj.mp fun he => hu₀ (List.mem_map.mpr ⟨q, hq, he.symm⟩)]
      simp [HLLCEnv.setOpt]
    · exact ih hnd' htl fun ρ_cur hsym => heval_hv ρ_cur fun σ =>
        (hsym σ).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm _)

private theorem ReorgEnv.mkWF_of_valCoherent {m : SymMode} {S S' : EnvState}
    (hreorg : ReorgEnv m S S') (hS : S.WF) (hvc : S'.ValCoherent) : S'.WF :=
  let ⟨_, hu', hz'⟩ := hreorg.preserves_loanShr
    hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean
  ⟨hreorg.preserves_rhoWF hS.toRhoWF, hreorg.preserves_stateWF hS.wf_Ω, hu', hz', hvc⟩

private theorem Hole.insideAbs_of_root_abs {h : Hole} {a : AbsId} {i : Nat}
    (hr : h.root = .abs a i) : h.insideAbs = Bool.true := by
  induction h with
  | id _ => simp [Hole.root] at hr
  | abs _ _ => rfl
  | step _ _ ih => exact ih hr

theorem ReorgEnv.preserves_valCoherent {m : SymMode} {S S' : EnvState}
    (hS : S.WF) (hreorg : ReorgEnv m S S') : S'.ValCoherent := by
  induction hreorg with
  | @endMutBorrow S₀ Ω₁ Ω' h_loan h_borrow ℓ τ v ρ' hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly _ _ huniq _ =>
    obtain ⟨hlook₁, _, _, _, _, hf₁, hf₂⟩ := reorg_endMutBorrow_loanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
    have hvc₁ : EnvState.ValCoherent { Ω := Ω₁, ρ := S₀.ρ } :=
      valCoherent_of_hole_update_bot hS.val_coherent hbor hupd₁
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₁ ℓ')
    have hshr₂ : SharedLoansEvalPreserved { Ω := Ω₁, ρ := S₀.ρ } { Ω := Ω', ρ := S₀.ρ } :=
      SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₂ ℓ'
    cases happly with
    | @absSome absId _ _ _ _ _ hroot _ _ _ _ =>
      intro id w hg hnb
      dsimp [EnvState.stepTo] at hg ⊢
      rw [State.update_apply_of_insideAbs (Hole.insideAbs_of_root_abs hroot) hupd₂ id] at hg
      obtain ⟨hv, hlook_ρ, hev⟩ := hvc₁ id w hg hnb
      exact ⟨hv, by simp [identToHLLC_ne_backVar id absId, hlook_ρ],
        (hev.congr_findSharedLoanVal?_eq hf₂).congr_sym_all fun σ => by simp [symVar_ne_backVar σ absId]⟩
    | absNone hroot _ =>
      intro id w hg hnb
      dsimp [EnvState.stepTo] at hg ⊢
      rw [State.update_apply_of_insideAbs (Hole.insideAbs_of_root_abs hroot) hupd₂ id] at hg
      obtain ⟨hv, hlook_ρ, hev⟩ := hvc₁ id w hg hnb
      exact ⟨hv, hlook_ρ, hev.congr_findSharedLoanVal?_eq hf₂⟩
    | envRoot _ heval =>
      obtain ⟨hv, rfl, hevp⟩ := hS.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hbor heval
      exact applyHoleUpdateEnv_valCoherent (S₁ := { Ω := Ω₁, ρ := S₀.ρ }) hvc₁ hlook₁ hupd₂ hshr₂
        (hevp.congr_findSharedLoanVal?_eq fun ℓ' => (hf₂ ℓ').trans (hf₁ ℓ'))
  | @endSharedReservedBorrow S₀ Ω' h _ _ v _ hlook hv hnotInBor hnotInAbs _ hupd =>
    have hf_eq : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = S₀.Ω.findSharedLoanVal? ℓ' := fun ℓ' =>
      update_preserves_findSharedLoanVal?_of_find_eq hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
        (insideSharedValue_of_insideBorrowedValue_false hnotInBor) hlook hupd (Nat.zero_le _)
        (by rcases hv with ⟨_, rfl | rfl⟩ <;> rfl)
    exact valCoherent_of_hole_update_bot hS.val_coherent hlook hupd
      (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf_eq ℓ')
  | @endSharedLoan S₀ Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    have hu' : Ω'.UniqueLoanShr :=
      ((ReorgEnv.endSharedLoan hlook hnoBor hupd hfres_abs huniq (m := m)).preserves_loanShr
        hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean).2.1
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S₀.ρ) hS hu' hlook hupd huniq
      (fun _ _ => rfl) (fun ℓ' _ hb hfu => by
        simp only [Val.findSharedLoan?] at hfu
        by_cases hℓ : ℓ == ℓ'
        · exact False.elim (hnoBor (eq_of_beq hℓ ▸ hb))
        · simpa [hℓ] using hfu)
      (.inr fun _ _ hev₂ => by cases hev₂ with | loanShr _ hw => exact hw)
    exact valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => rfl) fun _ _ _ hevp => by
        cases hevp with | loanShr _ hw =>
          exact hw.frame (S₂ := { Ω := Ω', ρ := S₀.ρ }) (fun _ _ => rfl)
            (fun _ hb => containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb)) hshr
  | @activateReserved S₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v ρ' hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href _ _ =>
    obtain ⟨hdisj, hlook₃, _, _, _, _, hf₃, hf'⟩ := reorg_activateReserved_loanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
    have hf₀ : S₀.Ω.findSharedLoanVal? ℓ = some v :=
      State.findSharedLoanVal?_of_lookup_loanShr (hS.uniqueLoanShr ℓ) hloan
        (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
    obtain ⟨hv_v, hev_v⟩ := hS.evalVal_of_findSharedLoanVal? hf₀
    have hvc₃ : EnvState.ValCoherent { Ω := Ω₃, ρ := S₀.ρ } :=
      valCoherent_of_hole_update_same hS.val_coherent hbor hupd₁
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₃ ℓ')
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ hevp => by
          cases hevp with | borrowRes _ _ hf_b hw_b =>
            cases hf₀.symm.trans hf_b; cases hev_v.det hw_b
            exact EvalValWithPrev.of_evalVal_some (.borrowMut ℓ (hev_v.congr_findSharedLoanVal?_eq hf₃)) (some hv_v)
    obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj.symm hclear₂
      ((State.update_idem hclear₁ _).trans hupd₁)
    have hnot_bsr₃ : ¬ Ω₃.containsBorrowShrRes ℓ := fun hbsr₃ => by
      have hm := State.AnyValTree.to_update_le hlook₃ hm₂
        (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs) (by simp [Val.treeSum, fBorShrRes])
        ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr₃)
      have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ) := by
        rcases State.AnyValTree.of_update hm₁ hm with h₂ | hv
        · exact h₂
        · exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) (by simpa [Val.treeSum, fBorShrRes] using hv)
      have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ) ≤ u.treeSum (fLoanAny ℓ) := fun u => by
        induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
      exact hnoLoan ((State.containsLoan_iff_anyValTree _ ℓ).mpr
        (h₂.imp (fun ⟨i, u, hi, hp⟩ => ⟨i, u, hi, Nat.le_trans hp (hle u)⟩)
                (fun ⟨B, hB, u, hu, hp⟩ => ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩)))
    exact href.preserves_valCoherent (valCoherent_of_hole_update_same (S₁ := { Ω := Ω₃, ρ := S₀.ρ })
      hvc₃ hlook₃ hupd₂
      (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' hb =>
        hf' ℓ' fun he => hnot_bsr₃ (he ▸ hb))
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun hv_u _ _ _ => .loanMut ℓ τ (some hv_u))
  | @expandPair S₀ Ω' h σ σ₀ σ₁ τ₀ τ₁ hv₀ hv₁ hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    let ρ' := (S₀.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁
    have hu' : Ω'.UniqueLoanShr :=
      ((ReorgEnv.expandPair hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq (m := m)).preserves_loanShr
        hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean).2.1
    have hsym : ∀ σ', ¬ S₀.Ω.FreshSym σ' → ρ'.lookup? (symVar σ') = S₀.ρ.lookup? (symVar σ') := fun σ' hnot => by
      have hne₁ : symVar σ' ≠ symVar σ₁ := mt symVar_inj.mp fun he => hnot (he ▸ hfresh₁)
      have hne₀ : symVar σ' ≠ symVar σ₀ := mt symVar_inj.mp fun he => hnot (he ▸ hfresh₀)
      simp [ρ', hne₁, hne₀]
    have hl₀ : ρ'.lookup? (symVar σ₀) = some hv₀ := by simp [ρ', mt symVar_inj.mp hne]
    have hl₁ : ρ'.lookup? (symVar σ₁) = some hv₁ := by simp [ρ']
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := ρ') hS hu' hlook hupd huniq hsym
      (fun _ _ _ hfu => by simp [Val.findSharedLoan?] at hfu)
      (.inr fun hv_u hev_u _ => by
        cases hev_u.det (by simpa [hlook_ρ] using EvalVal.sym (Ω := S₀.Ω) (ρ := S₀.ρ) σ (.pair τ₀ τ₁))
        exact .pair (by simpa [hl₀] using EvalVal.sym (Ω := Ω') (ρ := ρ') σ₀ τ₀)
          (by simpa [hl₁] using EvalVal.sym (Ω := Ω') (ρ := ρ') σ₁ τ₁))
    exact valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr hsym
      (fun id => by simp [identToHLLC_ne_symVar id σ₁, identToHLLC_ne_symVar id σ₀])
      (fun _ _ _ => rfl) fun hv_u _ _ hevp => by
        cases hevp.det (by simpa [hlook_ρ] using EvalValWithPrev.sym (Ω := S₀.Ω) (ρ := S₀.ρ) σ (.pair τ₀ τ₁) (some hv_u))
        exact .pair (prev? := some (.pair hv₀ hv₁))
          (by simpa [hl₀, fstHLLCOpt] using EvalValWithPrev.sym (Ω := Ω') (ρ := ρ') σ₀ τ₀ (some hv₀))
          (by simpa [hl₁, sndHLLCOpt] using EvalValWithPrev.sym (Ω := Ω') (ρ := ρ') σ₁ τ₁ (some hv₁))
  | @endAbstraction S₀ Ω' A pairs shrPairs ρ' _ hA hrel happly _ =>
    let Ω_rem := S₀.Ω.removeAbs A.absId
    have hf_rem : ∀ ℓ, Ω_rem.findSharedLoanVal? ℓ = S₀.Ω.findSharedLoanVal? ℓ := fun ℓ =>
      findSharedLoanVal?_removeAbs_no_loanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hA
        (fun z hz => hrel.vals_countLoanShr_zero hz ℓ)
    have hf_rel := (hrel.preserves_loanShr
      (fun ℓ => (hS.uniqueLoanShr ℓ).of_removeAbs _) (hS.loanShrClean.of_removeAbs _)).2.2
    have hf_all : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = S₀.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (hf_rel ℓ).trans (hf_rem ℓ)
    obtain ⟨_, hnd_u, hnd_s, hfr_s, hmem_shr, hchar⟩ := hrel.inv
    obtain ⟨hnd_up, hnd_us, hdisj_u⟩ := List.nodup_append.mp hnd_u
    cases happly with | @mk hv_out? ρ' _ hshr =>
      let ρ_mid := bindReleaseTupleEnv (S₀.ρ.erase (backVar A.absId)) pairs hv_out?
      have hsym_mid : ∀ σ, ¬ Ω_rem.FreshSym σ → ρ_mid.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) :=
        fun σ hnot => (lookup?_bindReleaseTupleEnv_unchanged _ _ _ (x := symVar σ) fun p hp =>
          ⟨fun he => hnot (symVar_inj.mp he ▸ hfr_s p hp), (anonVar_ne_symVar p.1 σ).symm⟩).trans
          (by simp [symVar_ne_backVar σ A.absId])
      have hsym_out : ∀ σ, ¬ Ω_rem.FreshSym σ → ρ'.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) :=
        fun σ hnot => (hshr.lookup?_unchanged fun p _ => (anonVar_ne_symVar p.1 σ).symm).trans (hsym_mid σ hnot)
      have hsym_shr_mid : ∀ ℓ w σ, S₀.Ω.findSharedLoanVal? ℓ = some w → w.containsSym σ = Bool.true →
          ρ_mid.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) :=
        fun ℓ w σ hf hc => hsym_mid σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? ((hf_rem ℓ).trans hf) hc)
      have hsym_shr_out : ∀ ℓ w σ, S₀.Ω.findSharedLoanVal? ℓ = some w → w.containsSym σ = Bool.true →
          ρ'.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) :=
        fun ℓ w σ hf hc => hsym_out σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? ((hf_rem ℓ).trans hf) hc)
      intro id w hg hnb
      dsimp [EnvState.stepTo] at hg ⊢
      rcases hchar id w hg with ⟨hg₀, hnu⟩ | ⟨u, σ, τ, ℓ, rfl, hm, rfl⟩ | ⟨u, ℓ, τ, rfl, hm, rfl⟩
      · obtain ⟨hv, hlook_ρ, hev⟩ := hS.val_coherent id w hg₀ hnb
        have hid_s : ∀ p ∈ shrPairs, identToHLLC id ≠ anonVar p.1 :=
          fun p hp he => (hnu p.1 (identToHLLC_inj.mp he)).2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hid_p : ∀ p ∈ pairs, identToHLLC id ≠ symVar p.2.1 ∧ identToHLLC id ≠ anonVar p.1 :=
          fun p hp => ⟨identToHLLC_ne_symVar id p.2.1,
            fun he => (hnu p.1 (identToHLLC_inj.mp he)).1 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
        exact ⟨hv, (hshr.lookup?_unchanged hid_s).trans ((lookup?_bindReleaseTupleEnv_unchanged _ _ _ hid_p).trans
            (by simp [identToHLLC_ne_backVar id A.absId, hlook_ρ])),
          hev.congr_find_and_sym hf_all
            (fun σ hc => hsym_out σ fun hfr => hfr (.inl ⟨id, w, hg₀, hc⟩)) hsym_shr_out⟩
      · obtain ⟨hv, hl_u, hl_σ⟩ := lookup?_bindReleaseTupleEnv_mem _ hv_out? hnd_up hnd_s hm
        have hl_u' : ρ'.lookup? (anonVar u) = some hv :=
          (hshr.lookup?_unchanged (x := anonVar u) fun p hp he =>
            hdisj_u u (List.mem_map.mpr ⟨_, hm, rfl⟩) p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
              (anonVar_inj.mp he)).trans hl_u
        have hl_σ' : ρ'.lookup? (symVar σ) = some hv :=
          (hshr.lookup?_unchanged fun p _ => (anonVar_ne_symVar p.1 σ).symm).trans hl_σ
        exact ⟨hv, hl_u', .borrowMut ℓ (by simpa [hl_σ'] using EvalValWithPrev.sym (Ω := Ω') (ρ := ρ') σ τ (some hv))⟩
      · have hbsr : S₀.Ω.containsBorrowShrRes ℓ := .inr ⟨A, List.mem_of_find?_eq_some hA,
          List.any_eq_true.mpr ⟨.borrowShr ℓ τ, hmem_shr (u, ℓ, τ) hm, by simp [Val.containsBorrowShrRes]⟩⟩
        obtain ⟨w_ℓ, hf_ℓ⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr
          (hS.uniqueLoanShr ℓ) (hS.wf_Ω.borrowShrResHasLoan ℓ hbsr)
        obtain ⟨hv_ℓ, hev_ℓ⟩ := hS.evalVal_of_findSharedLoanVal? hf_ℓ
        have hl_u' : ρ'.lookup? (anonVar u) = some hv_ℓ := hshr.lookup?_mem hnd_us hm fun ρ_cur hsym_cur =>
          .borrowShr τ ((hf_rem ℓ).trans hf_ℓ) (hev_ℓ.congr_find_and_sym hf_rem
            (fun σ hc => (hsym_cur σ).trans (hsym_shr_mid ℓ w_ℓ σ hf_ℓ hc))
            (fun ℓ' w' σ hf' hc' => (hsym_cur σ).trans (hsym_shr_mid ℓ' w' σ hf' hc')))
        exact ⟨hv_ℓ, hl_u', .borrowShr τ (some hv_ℓ) ((hf_all ℓ).trans hf_ℓ)
          (hev_ℓ.congr_find_and_sym hf_all (hsym_shr_out ℓ w_ℓ · hf_ℓ) hsym_shr_out)⟩
  | seq h₁ _ ih₁ ih₂ =>
    exact ih₂ (h₁.mkWF_of_valCoherent hS (ih₁ hS))
  | none =>
    exact hS.val_coherent

/-- Bundled reorganization `ReorgEnv` preserves `EnvState.WF`. -/
theorem ReorgEnv.preserves_wf {m : SymMode} {S S' : EnvState}
    (hS : S.WF) (hreorg : ReorgEnv m S S') : S'.WF :=
  hreorg.mkWF_of_valCoherent hS (hreorg.preserves_valCoherent hS)

/-! ## 4. Variable Erase & Overwrite-and-Save (`ApplyAssignWriteEnv`) Helpers -/

theorem EnvState.WF.erase_var_bot {S : EnvState} (hS : S.WF) {x : Var} {τ : Ty}
    (hbot : S.Ω (.var x) = some (.bot τ)) :
    (S.stepTo (S.Ω.erase (.var x)) (S.ρ.erase (progVar x))).WF := by
  have hE := hS.erase (.var x) fun w hw _ => by rw [hbot] at hw; cases hw; exact ⟨rfl, rfl⟩
  refine ⟨{ sym_bound := fun σ hnot => by
              simpa [(progVar_ne_symVar x σ).symm] using hE.toRhoWF.sym_bound σ hnot
            abs_bound := fun A hA => by
              simpa [(progVar_ne_backVar x A.absId).symm] using hE.toRhoWF.abs_bound A hA
            no_tmp := HLLCEnv.noTmpVars_erase hS.toRhoWF.no_tmp (progVar x) },
    hE.wf_Ω, hE.uniqueLoanShr, hE.loanShrClean, fun id' w hg hnb => ?_⟩
  have hne : id' ≠ .var x := fun he => by
    subst he; dsimp [EnvState.stepTo] at hg; rw [State.erase_apply] at hg; simp at hg
  have hne' : identToHLLC id' ≠ progVar x := fun he => hne (identToHLLC_inj.mp he)
  obtain ⟨hv, hlook_ρ, hev⟩ := hE.val_coherent id' w hg hnb
  exact ⟨hv, by simpa [EnvState.erase, EnvState.stepTo, hne'] using hlook_ρ,
    hev.congr_sym_all fun σ => by simp [(progVar_ne_symVar x σ).symm]⟩

theorem evalValWithPrev_root_of_hole_update_evalVal_tgt {S₁ : EnvState} {Ω_upd Ω_fin : State}
    {ρ₂ : HLLCEnv} {h : Hole} {id_r : Ident} {u w_new v₂ : Val} {hv_w : HLLC.Val}
    (hvc₁ : S₁.ValCoherent) (hroot : h.rootIdent? = some id_r)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω_upd)
    (hv₂ : Ω_upd id_r = some v₂)
    (hshr : SharedLoansEvalPreserved S₁ { Ω := Ω_fin, ρ := ρ₂ })
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hid_eq : ρ₂.lookup? (identToHLLC id_r) = S₁.ρ.lookup? (identToHLLC id_r))
    (hw : EvalValWithPrev Ω_fin ρ₂ w_new (evalHolePrev? S₁.ρ h) (some hv_w)) :
    ∃ hv₂, EvalValWithPrev Ω_fin ρ₂ v₂ (ρ₂.lookup? (identToHLLC id_r)) (some hv₂) := by
  induction h generalizing u w_new hv_w with
  | id _ =>
    simp only [Hole.rootIdent?, State.lookup, State.update, Option.some.injEq] at hroot hlook hupd
    subst hroot; rw [← hupd, State.set_self] at hv₂; injection hv₂ with hw₂; subst hw₂
    exact ⟨hv_w, hid_eq.symm ▸ hw⟩
  | abs _ _ => simp [Hole.rootIdent?] at hroot
  | step h₀ δ ih =>
    change h₀.rootIdent? = some id_r at hroot
    have hin : h₀.insideAbs = Bool.false := by
      cases hi : h₀.insideAbs
      · rfl
      · rw [Hole.rootIdent?_eq_none_of_insideAbs hi] at hroot; cases hroot
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      obtain ⟨hv_p, hep, hevp⟩ := hvc₁.evalHolePrev?_of_lookup hin hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? _ h₁_ev =>
        rcases a? with _ | a <;> rcases b? with _ | b <;>
          simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        refine ih (hv_w := .pair hv_w b) hroot hp hupd ?_
        change EvalValWithPrev Ω_fin ρ₂ w_new (fstHLLCOpt (evalHolePrev? S₁.ρ h₀)) (some hv_w) at hw
        rw [hep] at hw ⊢; exact .pair hw (h₁_ev.frame (S₂ := { Ω := Ω_fin, ρ := ρ₂ })
          (fun σ hs => hsym σ fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs])))
          (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr)
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; injection hlook with hu; subst hu; simp only [hp] at hupd
      obtain ⟨hv_p, hep, hevp⟩ := hvc₁.evalHolePrev?_of_lookup hin hp (fun _ _ => rfl)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? h₀_ev _ =>
        rcases a? with _ | a <;> rcases b? with _ | b <;>
          simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
        subst hout
        refine ih (hv_w := .pair a hv_w) hroot hp hupd ?_
        change EvalValWithPrev Ω_fin ρ₂ w_new (sndHLLCOpt (evalHolePrev? S₁.ρ h₀)) (some hv_w) at hw
        rw [hep] at hw ⊢; exact .pair (h₀_ev.frame (S₂ := { Ω := Ω_fin, ρ := ρ₂ })
          (fun σ hs => hsym σ fun hf => hf (EnvState.containsSym_of_lookup hp (by simp [Val.containsSym, hs])))
          (fun ℓ hb => containsBorrowShrRes_of_lookup hp (by simp [Val.containsBorrowShrRes, hb])) hshr) hw
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih (hv_w := .inl hv_w) hroot hl hupd (.left τ₁ hw)
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hr; injection hlook with hu; subst hu; simp only [hr] at hupd
      exact ih (hv_w := .inr hv_w) hroot hr hupd (.right τ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hb; injection hlook with hu; subst hu; simp only [hb] at hupd
      exact ih (hv_w := hv_w) hroot hb hupd (.borrowMut ℓ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hl; injection hlook with hu; subst hu; simp only [hl] at hupd
      exact ih (hv_w := hv_w) hroot hl hupd (.loanShr ℓ₀ hw)

theorem assign_write_wf {S₁ : EnvState} {Ω_upd : State} {p : Place} {h : Hole}
    {v v_p : Val} {u : Unnamed} {ρ' : HLLCEnv}
    (hS₁ : S₁.WF) (hres : ResolvePlace S₁.Ω .mut p h)
    (hlook : S₁.Ω.lookup h = some v_p) (hupd : S₁.Ω.update h v = some Ω_upd)
    (hfresh : Ω_upd (.unnamed u) = none)
    (hwrite : ApplyAssignWriteEnv S₁.Ω Ω_upd p h v_p u S₁.ρ ρ')
    (hwf_set : (S₁.Ω.set (.unnamed u) v).WF)
    (hv_shr : ∀ ℓ, v.containsLoanShr ℓ = Bool.false)
    (hsym_v : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S₁.ρ.lookup? (symVar σ) = some hv)
    (hev_v : ∃ hv_v, EvalVal S₁.Ω S₁.ρ v (some hv_v)) :
    (S₁.stepTo (Ω_upd.set (.unnamed u) v_p) ρ').WF := by
  let Ω_fin := Ω_upd.set (.unnamed u) v_p
  have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
  have hnotShr := hres.insideSharedValue_false_of_ne_imm (by decide)
  have hroot := (hres.rootIdent?_of_ne_imm (by decide)).1
  obtain ⟨hu_fin, hz_fin, hf_eq⟩ := assign_write_loanShr
    hS₁.wf_Ω.allUniqueAbs hS₁.uniqueLoanShr hS₁.loanShrClean hlook hupd hfresh hnotShr
    (fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hv_shr ℓ))
    (Val.badLoanShrClean_eq_zero_of_no_loanShr hv_shr)
  refine ⟨hwrite.rhoWF hS₁.toRhoWF hlook hupd hsym_v,
    State.WF.of_assign_write hwf_set hlook hupd hfresh
      (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres)) hnotAbs hnotShr,
    hu_fin, hz_fin, ?_⟩
  obtain ⟨hv_v, hev_v₀⟩ := hev_v
  have hne_ur : Ident.var p.rootVar ≠ .unnamed u := fun hc => Ident.noConfusion hc
  cases hwrite with
  | isBot hbot href =>
    refine href.valCoherent (fun id w heq hg hnb => ?_) (fun w hg _ => ?_)
    · by_cases hu_id : id = .unnamed u
      · subst hu_id; rw [State.set_self] at hg; cases hg; rw [hbot] at hnb; cases hnb
      · rw [State.set_ne _ _ hu_id] at hg
        have hr_ne : h.rootIdent? ≠ some id := fun hr => heq (Option.some.inj (hr.symm.trans hroot))
        obtain ⟨hv, hlook_ρ, hev⟩ := hS₁.val_coherent id w (State.update_apply_ne_rootIdent? hupd hr_ne ▸ hg) hnb
        exact ⟨hv, hlook_ρ, hev.congr_findSharedLoanVal?_eq hf_eq⟩
    · rw [State.set_ne _ _ hne_ur] at hg
      exact evalValWithPrev_root_of_hole_update_evalVal_tgt hS₁.val_coherent hroot hlook hupd hg
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ _ => hf_eq ℓ)
        (fun _ _ => rfl) rfl (EvalValWithPrev.of_evalVal_some (hev_v₀.congr_findSharedLoanVal?_eq hf_eq) _)
  | @notBot hv_p? ρ' hnotBot heval_vp href =>
    obtain ⟨hv_p, rfl, hevp_vp⟩ := hS₁.evalHoleOrVal_not_insideAbs hnotAbs hlook (fun _ _ => hnotBot) heval_vp
    let ρ_pre := S₁.ρ.setOpt (anonVar u) (some hv_p)
    have hsym_pre : ∀ σ, ρ_pre.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ) :=
      fun σ => HLLCEnv.lookup?_setOpt_of_ne S₁.ρ (anonVar_ne_symVar u σ).symm (some hv_p)
    refine href.valCoherent (fun id w heq hg hnb => ?_) (fun w hg _ => ?_)
    · by_cases hu_id : id = .unnamed u
      · subst hu_id; rw [State.set_self] at hg; cases hg
        exact ⟨hv_p, by simp [HLLCEnv.setOpt, identToHLLC],
          (hevp_vp.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all hsym_pre⟩
      · rw [State.set_ne _ _ hu_id] at hg
        have hr_ne : h.rootIdent? ≠ some id := fun hr => heq (Option.some.inj (hr.symm.trans hroot))
        obtain ⟨hv, hlook_ρ, hev⟩ := hS₁.val_coherent id w (State.update_apply_ne_rootIdent? hupd hr_ne ▸ hg) hnb
        have hid_ne : identToHLLC id ≠ anonVar u := fun he => hu_id (identToHLLC_inj.mp he)
        exact ⟨hv, (HLLCEnv.lookup?_setOpt_of_ne S₁.ρ hid_ne _).trans hlook_ρ,
          (hev.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all hsym_pre⟩
    · rw [State.set_ne _ _ hne_ur] at hg
      exact evalValWithPrev_root_of_hole_update_evalVal_tgt hS₁.val_coherent hroot hlook hupd hg
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym_pre σ) fun ℓ _ => hf_eq ℓ)
        (fun σ _ => hsym_pre σ) (HLLCEnv.lookup?_setOpt_of_ne S₁.ρ (progVar_ne_anonVar p.rootVar u) _)
        ((EvalValWithPrev.of_evalVal_some (hev_v₀.congr_findSharedLoanVal?_eq hf_eq) _).congr_sym_all hsym_pre)

end LeanDev.LLBCSharp
