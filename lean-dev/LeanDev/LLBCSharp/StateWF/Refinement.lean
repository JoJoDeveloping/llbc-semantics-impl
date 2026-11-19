/-
  Preservation of `State.WF` and `EnvState.WF` Across HLLC Refinement (`StateRelHLLC`, `StateRelEnv`).
-/
import LeanDev.LLBCSharp.StateWF.RefinementBase
import LeanDev.LLBCSharp.StateWF.Basic
import LeanDev.LLBCSharp.StateWF.RefinementLoanShr
import LeanDev.LLBCSharp.StateWF.RefinementReborrow

namespace LeanDev.LLBCSharp

private theorem StateRelEnv.mkWF_of_valCoherent {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hS : S_l.WF) (hvc : S_r.ValCoherent) : S_r.WF :=
  ⟨hrel.preserves_rhoWF hS.toRhoWF,
   hrel.preserves_stateWF hS.wf_Ω,
   hrel.preserves_uniqueLoanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr,
   hrel.preserves_loanShrClean hS.wf_Ω.allUniqueAbs hS.loanShrClean,
   hvc⟩

private theorem valCoherent_of_findSharedLoanVal?_eq {S₁ S₂ : EnvState}
    (hvc₁ : S₁.ValCoherent)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hfind : ∀ ℓ, S₁.Ω.containsBorrowShrRes ℓ → S₂.Ω.findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ)
    (henv : ∀ id w, S₂.Ω id = some w → w.isBot = Bool.false →
      S₁.Ω id = some w ∧ S₂.ρ.lookup? (identToHLLC id) = S₁.ρ.lookup? (identToHLLC id)) :
    S₂.ValCoherent := by
  have hshr := SharedLoansEvalPreserved.of_findSharedLoanVal?_eq hsym hfind
  intro id w hlook₂ hnb
  obtain ⟨hlook₁, hid_eq⟩ := henv id w hlook₂ hnb
  obtain ⟨hv, hlook_ρ, hev⟩ := hvc₁ id w hlook₁ hnb
  exact ⟨hv, hid_eq.trans hlook_ρ,
    hev.frame (fun σ hs => hsym σ (fun hf => hf (.inl ⟨id, w, hlook₁, hs⟩)))
      (fun ℓ hb => containsBorrowShrRes_of_lookup (h := .id id) hlook₁ hb) hshr⟩

private theorem toAbsEnv_lookup?_ne_backVar {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat} (h : ToAbsEnv e_u v As ρ idx ρ_out)
    {x : Var} (hx : ∀ a, x ≠ backVar a) :
    ρ_out.lookup? x = ρ.lookup? x := by
  induction h with
  | empty _ => rfl
  | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ => simp [hx a]
  | sharedLoan a _ _ _ => dsimp [applyToAbsSharedLoanEnv]; simp [hx a]
  | mutBorrow a _ _ _ _ _ _ => dsimp [applyToAbsMutBorrowEnv]; simp [hx a]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr => exact ihr.trans ihl

private theorem badBorrowShrResTy_of_findSharedLoan? {u z : Val} {ℓ ℓ' : Loan} {τ_ref : Ty}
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

private theorem val_countLoanShr_of_hasNoLoansOrBorrows {v : Val}
    (hplain : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) : v.countLoanShr ℓ = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hplain
  | pair a b iha ihb =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hplain
    simp [Val.countLoanShr, iha hplain.1, ihb hplain.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.hasNoLoansOrBorrows] at hplain

theorem SharedLoansEvalPreserved.of_hole_update_sub {S₁ : EnvState} {Ω₂ : State} {ρ₂ : HLLCEnv}
    {h : Hole} {u w_new : Val}
    (hS₁ : S₁.WF) (huniq₂ : Ω₂.UniqueLoanShr)
    (hlook : S₁.Ω.lookup h = some u) (hupd : S₁.Ω.update h w_new = some Ω₂)
    (huniq_h : h.UniqueAbsIn S₁.Ω)
    (hsym : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ₂.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hfind_sub : ∀ ℓ z₁, S₁.Ω.containsBorrowShrRes ℓ →
      u.findSharedLoan? ℓ = some z₁ → w_new.findSharedLoan? ℓ = some z₁)
    (h_encl : h.insideSharedValue = Bool.false ∨
      (∀ hv_u, EvalVal S₁.Ω S₁.ρ u (some hv_u) → EvalVal Ω₂ ρ₂ u (some hv_u) →
        EvalVal Ω₂ ρ₂ w_new (some hv_u))) :
    SharedLoansEvalPreserved S₁ { Ω := Ω₂, ρ := ρ₂ } := by
  refine SharedLoansEvalPreserved.of_hole_update hS₁ huniq₂ hlook hupd huniq_h hsym ?_ ?_
  · intro ℓ z₁ hv hbor hfu hev ih_lt
    have hf₁ := State.findSharedLoanVal?_of_lookup (hS₁.uniqueLoanShr ℓ) hlook huniq_h hfu
    refine ⟨z₁, State.findSharedLoanVal?_of_lookup (huniq₂ ℓ)
      (State.lookup_of_update_uniqueAbsIn hupd huniq_h) (Hole.uniqueAbsIn_of_update hupd huniq_h)
      (hfind_sub ℓ z₁ hbor hfu), ?_⟩
    exact evalVal_frame_lt (S₂ := { Ω := Ω₂, ρ := ρ₂ }) hS₁ hsym ih_lt hev
      (fun _ hs hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf₁ hs))
      (fun _ hb => containsBorrowShrRes_of_findSharedLoanVal? hf₁ hb)
      (fun _ _ hz => badBorrowShrResTy_of_findSharedLoan? hfu (badBorrowShrResTy_of_lookup hz hlook)) (Nat.le_refl _)
  · refine h_encl.imp id fun hg hv_u hev_u ih_lt => hg hv_u hev_u ?_
    exact evalVal_frame_lt (S₂ := { Ω := Ω₂, ρ := ρ₂ }) hS₁ hsym ih_lt hev_u
      (fun _ hs hfr => hfr (EnvState.containsSym_of_lookup hlook hs))
      (fun _ hb => containsBorrowShrRes_of_lookup hlook hb)
      (fun _ _ hz => badBorrowShrResTy_of_lookup hz hlook) (Nat.le_refl _)

private theorem valCoherent_of_updateAbsVals_same_ρ {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hS : S_l.WF) (hA : S_l.findAbs? A.absId = some A) (huniq : S_l.UniqueAbsAt A.absId)
    (hle : ∀ ℓ, listSumCnt (Val.countLoanShr ℓ) vals' ≤ listSumCnt (Val.countLoanShr ℓ) A.vals)
    (hiff : ∀ ℓ w, (∃ z ∈ vals', z.findSharedLoan? ℓ = some w) ↔ (∃ z ∈ A.vals, z.findSharedLoan? ℓ = some w)) :
    (S_l.stepTo (S_l.Ω.updateAbsVals A.absId vals') S_l.ρ).ValCoherent :=
  valCoherent_of_findSharedLoanVal?_eq hS.val_coherent (fun _ _ => rfl)
    (fun ℓ _ => findSharedLoanVal?_updateAbsVals hS.uniqueLoanShr hA huniq (hle ℓ) (hiff ℓ))
    (fun _ _ hl _ => ⟨hl, rfl⟩)

private theorem val_countLoanShr_of_isPlainVal {v : Val}
    (hplain : v.isPlainVal = Bool.true) (ℓ : Loan) : v.countLoanShr ℓ = 0 ∧ v.isBot = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ⟨(ih hplain).1, rfl⟩
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    exact ⟨by simp [Val.countLoanShr, (iha hplain.1).1, (ihb hplain.2).1], rfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

private theorem evalValDefault_of_isAnonClearable {Ω : State} {ρ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} (hclear : v.isAnonClearable = Bool.true)
    (heval : EvalValDefault Ω ρ v hv?) :
    ∃ hv, hv? = some hv ∧ ∀ Ω', EvalValWithPrev Ω' ρ v (some hv) (some hv) := by
  induction v generalizing hv? with
  | lit l => cases heval; exact ⟨_, rfl, fun _ => .lit l _⟩
  | rawPtr bi off τ => cases heval; exact ⟨_, rfl, fun _ => .rawPtr bi off τ _⟩
  | bot τ => cases heval; exact ⟨_, rfl, fun _ => .bot τ _⟩
  | left v τ ih =>
    cases heval with | left _ hv =>
      obtain ⟨a, rfl, ha⟩ := ih hclear hv
      exact ⟨.inl a, rfl, fun Ω' => .left (prev? := some (.inl a)) τ (ha Ω')⟩
  | right v τ ih =>
    cases heval with | right _ hv =>
      obtain ⟨a, rfl, ha⟩ := ih hclear hv
      exact ⟨.inr a, rfl, fun Ω' => .right (prev? := some (.inr a)) τ (ha Ω')⟩
  | pair a b iha ihb =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at hclear
    cases heval with | pair ha hb =>
      obtain ⟨va, rfl, hva⟩ := iha hclear.1 ha
      obtain ⟨vb, rfl, hvb⟩ := ihb hclear.2 hb
      exact ⟨.pair va vb, rfl, fun Ω' => .pair (prev? := some (.pair va vb)) (hva Ω') (hvb Ω')⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at hclear

private theorem EvalVal.substLoan {Ω : State} {ρ : HLLCEnv} {ℓ_new ℓ_old : Loan}
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr)
    (hfresh : Ω.FreshLoan ℓ_new) {z : Val} {out : Option HLLC.Val}
    (heval : EvalVal Ω ρ z out) :
    EvalVal (Ω.substLoan ℓ_new ℓ_old) ρ (z.substLoan ℓ_new ℓ_old) out := by
  induction heval with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | pair _ _ iha ihb => exact .pair iha ihb
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih
  | borrowShr τ hf _ ih => exact .borrowShr τ (findSharedLoanVal?_substLoan hu hu' hfresh hf) ih
  | borrowRes τ hf _ ih => exact .borrowRes τ (findSharedLoanVal?_substLoan hu hu' hfresh hf) ih
  | bot τ => exact .bot τ
  | loanMut _ τ => exact .loanMut _ τ
  | ignored τ => exact .ignored τ

private theorem EvalValWithPrev.substLoan {Ω : State} {ρ : HLLCEnv} {ℓ_new ℓ_old : Loan}
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.substLoan ℓ_new ℓ_old).UniqueLoanShr)
    (hfresh : Ω.FreshLoan ℓ_new) {z : Val} {prev? out : Option HLLC.Val}
    (heval : EvalValWithPrev Ω ρ z prev? out) :
    EvalValWithPrev (Ω.substLoan ℓ_new ℓ_old) ρ (z.substLoan ℓ_new ℓ_old) prev? out := by
  induction heval with
  | lit l p => exact .lit l p
  | rawPtr bi off τ p => exact .rawPtr bi off τ p
  | sym σ τ p => exact .sym σ τ p
  | pair _ _ iha ihb => exact .pair iha ihb
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih
  | borrowShr τ p hf hev =>
    exact .borrowShr τ p (findSharedLoanVal?_substLoan hu hu' hfresh hf) (hev.substLoan hu hu' hfresh)
  | borrowRes τ p hf hev =>
    exact .borrowRes τ p (findSharedLoanVal?_substLoan hu hu' hfresh hf) (hev.substLoan hu hu' hfresh)
  | bot τ p => exact .bot τ p
  | loanMut _ τ p => exact .loanMut _ τ p
  | ignored τ p => exact .ignored τ p

private theorem insideSharedValue_of_not_insideBorrowed {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h₀ δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    cases δ <;> simp [Hole.insideSharedValue, ValStep.isShared, ValStep.isBorrowed, ih hb.2] at hb ⊢

/-- Forward preservation of `EnvState.ValCoherent` under `StateRelEnv`. -/
theorem StateRelEnv.preserves_valCoherent {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hS : S_l.WF) : S_r.ValCoherent := by
  induction hrel with
  | refl => exact hS.val_coherent
  | envEquiv hsym _ hlive _ =>
    intro id w hlook hnb
    obtain ⟨hv₀, hlook₀, hev₀⟩ := hS.val_coherent id w hlook hnb
    obtain ⟨hv₀', hv₁, hl₀, hl₁, hagree⟩ := hlive id w hlook hnb
    cases hl₀.symm.trans hlook₀
    exact ⟨hv₁, hl₁, hev₀.of_valLiveAgree_env hlook hagree
      (fun σ hnot => by obtain ⟨hv, h₀, h₁⟩ := hsym σ hnot; exact h₀.trans h₁.symm)⟩
  | trans h₀₁ _ ih₁ ih₂ =>
    exact ih₂ (h₀₁.mkWF_of_valCoherent hS (ih₁ hS))
  | @toSymbolic S₀ Ω_r h v σ₀ τ hv hlook hplain hfresh hupd heval hsize hty huniq =>
    have huniq₂ := (StateRelEnv.toSymbolic hlook hplain hfresh hupd heval hsize hty huniq).preserves_uniqueLoanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
    have hsym : ∀ σ, ¬ S₀.Ω.FreshSym σ → (S₀.ρ.set (symVar σ₀) hv).lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) :=
      fun σ hnot => by
        have hne : symVar σ ≠ symVar σ₀ := mt symVar_inj.mp fun he => hnot (he ▸ hfresh)
        simp [hne]
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S₀.ρ.set (symVar σ₀) hv)
      hS huniq₂ hlook hupd huniq hsym
      (fun ℓ _ _ hfu => by rw [Val.findSharedLoan?_eq_none_iff.mpr (val_countLoanShr_of_isPlainVal hplain ℓ).1] at hfu; cases hfu)
      (.inr fun hv_u hev_u _ => by
        cases hev_u.det heval
        have hself : (S₀.ρ.set (symVar σ₀) hv).lookup? (symVar σ₀) = some hv := by simp
        exact hself ▸ EvalVal.sym σ₀ τ)
    exact valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr hsym
      (fun id => by simp [identToHLLC_ne_symVar id σ₀])
      (fun _ _ _ => (val_countLoanShr_of_isPlainVal hplain 0).2)
      (fun hv_u _ _ hevp => by
        cases hevp.det (EvalValWithPrev.of_evalVal_some heval (some hv_u))
        have hself : (S₀.ρ.set (symVar σ₀) hv).lookup? (symVar σ₀) = some hv := by simp
        simpa [hself] using EvalValWithPrev.sym (Ω := Ω_r) (ρ := S₀.ρ.set (symVar σ₀) hv) σ₀ τ (some hv))
  | @moveValue S₀ Ω₁ h v u τ hv? ρ' hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    refine href.preserves_valCoherent ?_
    obtain ⟨hv, rfl, hevp_v⟩ := hS.evalHoleOrVal_not_insideAbs hnotInAbs hlook (fun _ _ => hnotBot) heval
    let S_set : EnvState := { Ω := Ω₁.set (.unnamed u) v, ρ := S₀.ρ.setOpt (anonVar u) (some hv) }
    have hsym : ∀ σ, S_set.ρ.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) :=
      fun σ => HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm (some hv)
    have hshr : SharedLoansEvalPreserved S₀ S_set :=
      SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym σ) (fun ℓ _ =>
        findSharedLoanVal?_hole_relocate hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
          (insideSharedValue_of_not_insideBorrowed hnotInBor) hlook hupd hfresh rfl (Nat.le_refl _) rfl)
    intro id w hlook₂ hnb₂
    by_cases heq_u : id = .unnamed u
    · subst heq_u
      have hw : (Ω₁.set (.unnamed u) v) (.unnamed u) = some w := hlook₂
      rw [State.set_self] at hw; injection hw with hw'; subst hw'
      exact ⟨hv, by simp [identToHLLC, HLLCEnv.setOpt],
        hevp_v.frame (S₂ := S_set) (fun σ _ => hsym σ) (fun _ hb => containsBorrowShrRes_of_lookup hlook hb) hshr⟩
    · have hw₁ : Ω₁ id = some w := by simpa [S_set, State.set_ne _ _ heq_u] using hlook₂
      have hne_var : identToHLLC id ≠ anonVar u := fun hc => by
        change identToHLLC id = identToHLLC (.unnamed u) at hc
        exact heq_u (identToHLLC_inj.mp hc)
      have hid_eq : S_set.ρ.lookup? (identToHLLC id) = S₀.ρ.lookup? (identToHLLC id) :=
        HLLCEnv.lookup?_setOpt_of_ne S₀.ρ hne_var (some hv)
      by_cases hroot : h.rootIdent? = some id
      · have hv₁_ex : ∃ v₁, S₀.Ω id = some v₁ ∧ v₁.isBot = Bool.false := by
          cases h with
          | id id' =>
            simp only [Hole.rootIdent?, State.update, Option.some.injEq] at hroot hupd
            subst hroot; rw [← hupd, State.set_self] at hw₁; cases hw₁; simp [Val.isBot] at hnb₂
          | abs _ _ => simp [Hole.rootIdent?] at hroot
          | step _ _ => exact State.root_not_bot_of_step_lookup hroot hlook
        obtain ⟨v₁, hv₁, hnb₁⟩ := hv₁_ex
        obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS.val_coherent id v₁ hv₁ hnb₁
        exact ⟨hv₀, hid_eq.trans hlook_ρ, evalValWithPrev_root_of_hole_update_tgt hroot hlook hupd hv₁ hw₁
          hlook_ρ hev₁ hshr (fun σ _ => hsym σ) (fun hv_u _ _ => .bot τ (some hv_u))⟩
      · have hv₁ : S₀.Ω id = some w := (State.update_apply_ne_rootIdent? hupd hroot) ▸ hw₁
        obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS.val_coherent id w hv₁ hnb₂
        exact ⟨hv₀, hid_eq.trans hlook_ρ, hev₁.frame (S₂ := S_set) (fun σ _ => hsym σ)
          (fun _ hb => containsBorrowShrRes_of_lookup (h := .id id) hv₁ hb) hshr⟩
  | @toAbs _ u _ _ _ _ hlook _ htoAbs =>
    refine valCoherent_of_findSharedLoanVal?_eq hS.val_coherent
      (fun σ _ => (toAbsEnv_lookup?_ne_backVar htoAbs (symVar_ne_backVar σ)).trans
        (by simp [(anonVar_ne_symVar u σ).symm]))
      (fun ℓ _ => findSharedLoanVal?_toAbs hS.uniqueLoanShr hlook htoAbs.toToAbs ℓ)
      (fun id w hl _ => ?_)
    dsimp [EnvState.stepTo] at hl ⊢
    rw [State.erase_apply] at hl
    split at hl <;> try contradiction
    rename_i hne_u
    have hne_var : identToHLLC id ≠ anonVar u := fun hc => by
      change identToHLLC id = identToHLLC (.unnamed u) at hc
      have heq := identToHLLC_inj.mp hc
      subst heq; simp at hne_u
    exact ⟨hl, (toAbsEnv_lookup?_ne_backVar htoAbs (identToHLLC_ne_backVar id)).trans
      (by simp [hne_var])⟩
  | @mergeAbs _ A₀ A₁ A _ hA₀ hA₁ hne hmerge =>
    cases hmerge with
    | mk hm =>
      exact valCoherent_of_findSharedLoanVal?_eq hS.val_coherent
        (fun σ _ => by dsimp [EnvState.stepTo, applyMergeAbsHLLC]; simp [symVar_ne_backVar])
        (fun ℓ _ => findSharedLoanVal?_mergeAbs hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hA₀ hA₁ hne hm ℓ)
        (fun id _ hl _ => ⟨hl, by dsimp [EnvState.stepTo, applyMergeAbsHLLC]; simp [identToHLLC_ne_backVar]⟩)
  | clearAbs hA hempty =>
    exact valCoherent_of_findSharedLoanVal?_eq hS.val_coherent
      (fun σ _ => by dsimp [EnvState.stepTo]; simp [symVar_ne_backVar])
      (fun ℓ _ => findSharedLoanVal?_clearAbs hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hA hempty ℓ)
      (fun id _ hl _ => ⟨hl, by dsimp [EnvState.stepTo]; simp [identToHLLC_ne_backVar]⟩)
  | @freshMutLoan S₀ Ω₁ h v ℓ₀ τ u hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    refine href.preserves_valCoherent ?_
    let S_set : EnvState :=
      { Ω := Ω₁.set (.unnamed u) (.borrowMut ℓ₀ v)
        ρ := initFreshMutLoanRootEnv h v τ (S₀.ρ.setOpt (anonVar u) hv?) }
    have hsym : ∀ σ, S_set.ρ.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) := fun σ =>
      (initFreshMutLoanRootEnv_lookup?_symVar h v τ _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv?)
    have hshr : SharedLoansEvalPreserved S₀ S_set :=
      SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym σ) (fun ℓ _ =>
        findSharedLoanVal?_hole_relocate hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
          hnotInShr hlook hupd hfreshAnon rfl (Nat.le_refl _) rfl)
    by_cases hrb : ∃ id_r, h = .id id_r ∧ v.isBot = Bool.true
    · obtain ⟨id_r, rfl, hbot⟩ := hrb
      cases v <;> try (simp [Val.isBot] at hbot)
      rename_i τ₀
      simp only [State.update, Option.some.injEq] at hupd; subst hupd
      have hne_ru : id_r ≠ .unnamed u := fun he => by
        subst he; rw [State.set_self] at hfreshAnon; cases hfreshAnon
      have hhv : hv? = some (defaultHLLCVal τ₀) := by
        cases heval with
        | someHole hs _ =>
          dsimp [holeToExprStateHLLC] at hs
          change S₀.Ω.lookup (.id id_r) = some (.bot τ₀) at hlook
          rw [hlook] at hs; simp [Val.stripLoans] at hs
        | noneHole _ hd => cases hd; rfl
      subst hhv
      intro id w hlook₂ hnb₂
      by_cases heq_u : id = .unnamed u
      · subst heq_u
        have hw : ((S₀.Ω.set id_r (.loanMut ℓ₀ τ)).set (.unnamed u) (.borrowMut ℓ₀ (.bot τ₀))) (.unnamed u) = some w := hlook₂
        rw [State.set_self] at hw; injection hw with hw'; subst hw'
        have hne_v : anonVar u ≠ identToHLLC id_r := fun hc => by
          change identToHLLC (.unnamed u) = identToHLLC id_r at hc
          exact hne_ru (identToHLLC_inj.mp hc.symm)
        have hl_u : S_set.ρ.lookup? (identToHLLC (.unnamed u)) = some (defaultHLLCVal τ₀) := by
          change ((S₀.ρ.set (anonVar u) (defaultHLLCVal τ₀)).set (identToHLLC id_r) (defaultHLLCVal τ)).lookup? (anonVar u) = _
          simp [hne_v]
        exact ⟨defaultHLLCVal τ₀, hl_u, .borrowMut ℓ₀ (.bot τ₀ _)⟩
      · have hw₁ : (S₀.Ω.set id_r (.loanMut ℓ₀ τ)) id = some w := by
          simpa [S_set, State.set_ne _ _ heq_u] using hlook₂
        by_cases heq_r : id = id_r
        · subst heq_r; rw [State.set_self] at hw₁; injection hw₁ with hw'; subst hw'
          exact ⟨defaultHLLCVal τ, by simp [initFreshMutLoanRootEnv, Val.isBot], .loanMut ℓ₀ τ _⟩
        · rw [State.set_ne _ _ heq_r] at hw₁
          obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS.val_coherent id w hw₁ hnb₂
          have hne_vr : identToHLLC id ≠ identToHLLC id_r := mt identToHLLC_inj.mp heq_r
          have hne_vu : identToHLLC id ≠ anonVar u := fun hc => by
            change identToHLLC id = identToHLLC (.unnamed u) at hc; exact heq_u (identToHLLC_inj.mp hc)
          exact ⟨hv₀, by simpa [S_set, initFreshMutLoanRootEnv, Val.isBot, HLLCEnv.setOpt, hne_vr, hne_vu] using hlook_ρ,
            hev₁.frame (S₂ := S_set) (fun σ _ => hsym σ) (fun _ hb => containsBorrowShrRes_of_lookup (h := .id id) hw₁ hb) hshr⟩
    · have hnotRootBot : ∀ id_r, h = .id id_r → v.isBot = Bool.false := fun id_r he => by
        cases hb : v.isBot
        · rfl
        · exact False.elim (hrb ⟨id_r, he, hb⟩)
      have hinit_eq : initFreshMutLoanRootEnv h v τ (S₀.ρ.setOpt (anonVar u) hv?) = S₀.ρ.setOpt (anonVar u) hv? := by
        cases h with
        | id id_r => simp [initFreshMutLoanRootEnv, hnotRootBot id_r rfl]
        | _ => rfl
      obtain ⟨hv, hhv, hevp_v⟩ := hS.evalHoleOrVal_not_insideAbs hnotInAbs hlook hnotRootBot heval
      intro id w hlook₂ hnb₂
      by_cases heq_u : id = .unnamed u
      · subst heq_u
        have hw : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ v)) (.unnamed u) = some w := hlook₂
        rw [State.set_self] at hw; injection hw with hw'; subst hw'
        have hl_u : S_set.ρ.lookup? (identToHLLC (.unnamed u)) = some hv := by
          change (initFreshMutLoanRootEnv h v τ (S₀.ρ.setOpt (anonVar u) hv?)).lookup? (identToHLLC (.unnamed u)) = some hv
          rw [hinit_eq, hhv]; simp [identToHLLC, HLLCEnv.setOpt]
        exact ⟨hv, hl_u,
          .borrowMut ℓ₀ (hevp_v.frame (S₂ := S_set) (fun σ _ => hsym σ) (fun _ hb => containsBorrowShrRes_of_lookup hlook hb) hshr)⟩
      · have hw₁ : Ω₁ id = some w := by simpa [S_set, State.set_ne _ _ heq_u] using hlook₂
        have hne_vu : identToHLLC id ≠ anonVar u := fun hc => by
          change identToHLLC id = identToHLLC (.unnamed u) at hc; exact heq_u (identToHLLC_inj.mp hc)
        have hid_eq : S_set.ρ.lookup? (identToHLLC id) = S₀.ρ.lookup? (identToHLLC id) := by
          change (initFreshMutLoanRootEnv h v τ (S₀.ρ.setOpt (anonVar u) hv?)).lookup? _ = _
          rw [hinit_eq]; exact HLLCEnv.lookup?_setOpt_of_ne S₀.ρ hne_vu hv?
        by_cases hroot : h.rootIdent? = some id
        · have hv₁_ex : ∃ v₁, S₀.Ω id = some v₁ ∧ v₁.isBot = Bool.false := by
            cases h with
            | id id' =>
              simp only [Hole.rootIdent?, Option.some.injEq] at hroot; subst hroot
              exact ⟨v, hlook, hnotRootBot id' rfl⟩
            | abs _ _ => simp [Hole.rootIdent?] at hroot
            | step _ _ => exact State.root_not_bot_of_step_lookup hroot hlook
          obtain ⟨v₁, hv₁, hnb₁⟩ := hv₁_ex
          obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS.val_coherent id v₁ hv₁ hnb₁
          exact ⟨hv₀, hid_eq.trans hlook_ρ, evalValWithPrev_root_of_hole_update_tgt hroot hlook hupd hv₁ hw₁
            hlook_ρ hev₁ hshr (fun σ _ => hsym σ) (fun hv_u _ _ => .loanMut ℓ₀ τ (some hv_u))⟩
        · have hv₁ : S₀.Ω id = some w := (State.update_apply_ne_rootIdent? hupd hroot) ▸ hw₁
          obtain ⟨hv₀, hlook_ρ, hev₁⟩ := hS.val_coherent id w hv₁ hnb₂
          exact ⟨hv₀, hid_eq.trans hlook_ρ, hev₁.frame (S₂ := S_set) (fun σ _ => hsym σ)
            (fun _ hb => containsBorrowShrRes_of_lookup (h := .id id) hv₁ hb) hshr⟩
  | @freshSharedLoan S₀ Ω_r h v ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have huniq₂ := (StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_uniqueLoanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S₀.ρ) hS huniq₂ hlook hupd huniq (fun _ _ => rfl)
      (fun ℓ z₁ hbor hfu => by
        have hne : ℓ₀ ≠ ℓ := fun he => by
          subst he
          rcases hS.wf_Ω.borrowShrResHasLoan ℓ₀ hbor with ⟨id, z, hid, hcz⟩ | ⟨B, hB, hcB⟩
          · exact hfreshLoan (.inl ⟨id, z, hid, Val.containsLoan_of_containsLoanShr hcz⟩)
          · obtain ⟨z, hzm, hcz⟩ := List.any_eq_true.mp hcB
            exact hfreshLoan (.inr ⟨B, hB, List.any_eq_true.mpr ⟨z, hzm, Val.containsLoan_of_containsLoanShr hcz⟩⟩)
        simp [Val.findSharedLoan?, beq_false_of_ne hne, hfu])
      (.inr fun _ _ hev₂ => .loanShr ℓ₀ hev₂)
    exact valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => by cases v <;> simp [Val.canTakeImmBor, Val.isBot] at hcan ⊢)
      (fun _ _ _ hevp => .loanShr ℓ₀ (hevp.frame (S₂ := { Ω := Ω_r, ρ := S₀.ρ }) (fun _ _ => rfl)
        (fun _ hb => containsBorrowShrRes_of_lookup hlook hb) hshr))
  | @reborrowMutBorrow S₀ Ω₁ h ℓ₀ ℓ₁ v τ u hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have huniq₁ : Ω₁.UniqueLoanShr := fun ℓ =>
      (hS.uniqueLoanShr ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.le_refl _)
    let S₁ : EnvState := { Ω := Ω₁, ρ := S₀.ρ }
    have hshr₁ : SharedLoansEvalPreserved S₀ S₁ :=
      SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S₀.ρ) hS huniq₁ hlook hupd huniq (fun _ _ => rfl)
        (fun _ _ _ hfu => hfu)
        (.inr fun _ _ hev₂ => by cases hev₂ with | borrowMut _ h₀ => exact .borrowMut ℓ₁ h₀)
    have hvc₁ : S₁.ValCoherent :=
      valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr₁ (fun _ _ => rfl) (fun _ => rfl)
        (fun _ _ _ => rfl)
        (fun _ _ _ hevp => by
          have hevp' := hevp.frame (S₂ := S₁) (fun _ _ => rfl)
            (fun _ hb => containsBorrowShrRes_of_lookup hlook hb) hshr₁
          cases hevp' with | borrowMut _ h₀ => exact .borrowMut ℓ₁ h₀)
    obtain ⟨hv, rfl⟩ := hS.evalHoleOrVal_borrowMut_some hlook heval
    exact EnvState.ValCoherent.set_ident (id₀ := .unnamed u) hvc₁
      (fun ℓ _ => State.findSharedLoanVal?_eq_of_set_no_loanShr (huniq₁ ℓ)
        (fun w hw => by rw [hfreshAnon] at hw; cases hw) rfl)
      (fun _ => ⟨hv, rfl, .borrowMut ℓ₀ (.loanMut ℓ₁ τ (some hv))⟩)
  | @freshSharedBorrow S₀ h ℓ₀ v u τ hv? hlook hfreshAnon heval hty =>
    have hf := State.findSharedLoanVal?_of_lookup_loanShr (hS.uniqueLoanShr ℓ₀) hlook
      (hS.wf_Ω.allUniqueAbs.uniqueAbsIn h)
    obtain ⟨hv, hev_v⟩ := hS.evalVal_of_findSharedLoanVal? hf
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hno_shr : ∀ ℓ, (S₀.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ)).findSharedLoanVal? ℓ = S₀.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS.uniqueLoanShr ℓ)
        (fun w hw => by rw [show S₀.Ω (.unnamed u) = none from hfreshAnon] at hw; cases hw) rfl
    exact EnvState.ValCoherent.set_ident (id₀ := .unnamed u) hS.val_coherent
      (fun ℓ _ => hno_shr ℓ)
      (fun _ => ⟨hv, rfl, .borrowShr τ (some hv) ((hno_shr ℓ₀).trans hf)
        (hev_v.frame (S₁ := S₀) (S₂ := { Ω := S₀.Ω.set (.unnamed u) (.borrowShr ℓ₀ τ), ρ := S₀.ρ })
          (fun _ _ => rfl) (fun _ hb => containsBorrowShrRes_of_findSharedLoanVal? hf hb)
          (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) (fun ℓ _ => hno_shr ℓ)))⟩)
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact reborrowSharedLoan_valCoherent hS hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval
      hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | @absEndSharedLoan S₀ Ω_r h ℓ₀ v hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have huniq₂ := (StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_uniqueLoanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S₀.ρ) hS huniq₂ hlook hupd huniq (fun _ _ => rfl)
      (fun ℓ z₁ hbor hfu => by
        have hne : ℓ₀ ≠ ℓ := fun he => hnoBor (he ▸ hbor)
        simpa [Val.findSharedLoan?, beq_false_of_ne hne] using hfu)
      (.inr fun _ _ hev₂ => by cases hev₂ with | loanShr _ h₀ => exact h₀)
    exact valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr (fun _ _ => rfl) (fun _ => rfl)
      (fun _ hid => by rw [hid] at hinAbs; cases hinAbs) (fun _ hf => by rw [hinAbs] at hf; cases hf)
  | absEndDupSharedBorrow hA hvals _ huniq =>
    refine valCoherent_of_updateAbsVals_same_ρ hS hA huniq
      (fun ℓ => by simp [hvals, listSumCnt, Val.countLoanShr]) (fun ℓ w => ?_)
    simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨z, (hp | rfl) | hs, hf⟩
      · exact ⟨z, .inl (.inl hp), hf⟩
      · simp [Val.findSharedLoan?] at hf
      · exact ⟨z, .inr hs, hf⟩
    · rintro ⟨z, (hp | rfl | rfl) | hs, hf⟩
      · exact ⟨z, .inl (.inl hp), hf⟩
      · simp [Val.findSharedLoan?] at hf
      · simp [Val.findSharedLoan?] at hf
      · exact ⟨z, .inr hs, hf⟩
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact reborrowSharedBorrow_valCoherent hS hloan hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | @absClearValue _ A v _ _ hA hplain hvals huniq =>
    refine valCoherent_of_updateAbsVals_same_ρ hS hA huniq
      (fun ℓ => by simp [hvals, listSumCnt]) (fun ℓ w => ?_)
    have hnone := Val.findSharedLoan?_eq_none_iff.mpr (val_countLoanShr_of_hasNoLoansOrBorrows hplain ℓ)
    simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro ⟨z, hp | hs, hf⟩; exact ⟨z, .inl (.inl hp), hf⟩; exact ⟨z, .inr hs, hf⟩,
      by rintro ⟨z, (hp | rfl) | hs, hf⟩; exact ⟨z, .inl hp, hf⟩; simp [hnone] at hf; exact ⟨z, .inr hs, hf⟩⟩
  | @absDeconstructPair _ A v₀ v₁ _ _ hA hvals _ _ huniq =>
    refine valCoherent_of_updateAbsVals_same_ρ hS hA huniq
      (fun ℓ => by simp [hvals, listSumCnt, Val.countLoanShr]; omega) (fun ℓ w => ?_)
    have hle1 : (Val.pair v₀ v₁).countLoanShr ℓ ≤ 1 := by
      have hA_le := list_le_sum_of_mem
        (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ) B.vals) (List.mem_of_find?_eq_some hA))
      have hp_le : (Val.pair v₀ v₁).countLoanShr ℓ ≤ listSumCnt (Val.countLoanShr ℓ) A.vals := by
        rw [hvals]; exact list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ) (by simp))
      have htot := (hS.uniqueLoanShr ℓ).2.2.1; dsimp [absSumCnt] at htot; omega
    simp only [Val.countLoanShr] at hle1
    simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨z, (hp | rfl | rfl) | hs, hf⟩
      · exact ⟨z, .inl (.inl hp), hf⟩
      · exact ⟨_, .inl (.inr rfl), by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hf]⟩
      · have := Val.countLoanShr_pos_of_findSharedLoan? hf
        have h0 := Val.findSharedLoan?_eq_none_iff.mpr (show v₀.countLoanShr ℓ = 0 by omega)
        exact ⟨_, .inl (.inr rfl), by simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, h0, hf]⟩
      · exact ⟨z, .inr hs, hf⟩
    · rintro ⟨z, (hp | rfl) | hs, hf⟩
      · exact ⟨z, .inl (.inl hp), hf⟩
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases hf₀ : v₀.findSharedLoan? ℓ with
        | some _ => rw [hf₀] at hf; cases hf; exact ⟨v₀, .inl (.inr (.inl rfl)), hf₀⟩
        | none => rw [hf₀] at hf; exact ⟨v₁, .inl (.inr (.inr rfl)), hf⟩
      · exact ⟨z, .inr hs, hf⟩
  | absDeconstructSum hA hw hvals _ huniq =>
    refine valCoherent_of_updateAbsVals_same_ρ hS hA huniq
      (fun ℓ => by rcases hw with rfl | rfl <;> simp [hvals, listSumCnt, Val.countLoanShr])
      (fun ℓ w => ?_)
    rcases hw with rfl | rfl <;> {
      simp only [hvals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨by rintro ⟨z, (hp | rfl) | hs, hf⟩
                · exact ⟨z, .inl (.inl hp), hf⟩
                · exact ⟨_, .inl (.inr rfl), hf⟩
                · exact ⟨z, .inr hs, hf⟩,
             by rintro ⟨z, (hp | rfl) | hs, hf⟩
                · exact ⟨z, .inl (.inl hp), hf⟩
                · exact ⟨_, .inl (.inr rfl), hf⟩
                · exact ⟨z, .inr hs, hf⟩⟩ }
  | @anonValue S₀ u v hv? hfreshAnon hclear heval =>
    refine EnvState.ValCoherent.set_ident (id₀ := .unnamed u) hS.val_coherent
      (fun ℓ _ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS.uniqueLoanShr ℓ)
        (fun w hw => by rw [show S₀.Ω (.unnamed u) = none from hfreshAnon] at hw; cases hw) ?_)
      (fun _ => let ⟨hv, heq, hall⟩ := evalValDefault_of_isAnonClearable hclear heval; ⟨hv, heq, hall _⟩)
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => have := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc; have := val_countLoanShr_of_isAnonClearable hclear ℓ; omega
  | absPerm hA hperm huniq =>
    exact valCoherent_of_findSharedLoanVal?_eq hS.val_coherent
      (fun σ _ => by dsimp [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]; simp [symVar_ne_backVar])
      (fun ℓ _ => findSharedLoanVal?_updateAbsVals hS.uniqueLoanShr hA huniq
        (by simp [listSumCnt, list_perm_sum_eq (hperm.map _)])
        (fun w => ⟨fun ⟨z, hz, hf⟩ => ⟨z, hperm.mem_iff.mpr hz, hf⟩,
                  fun ⟨z, hz, hf⟩ => ⟨z, hperm.mem_iff.mp hz, hf⟩⟩))
      (fun id _ hl _ => ⟨hl, by dsimp [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]; simp [identToHLLC_ne_backVar]⟩)
  | @substLoan S₀ ℓ_new ℓ_old hfresh hvalid =>
    have huniq₂ := (StateRelEnv.substLoan hfresh hvalid).preserves_uniqueLoanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
    intro id w hlook hnb
    dsimp [EnvState.stepTo] at hlook ⊢
    rw [State.substLoan_apply] at hlook
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hlook
    have hnb_u : u.isBot = Bool.false := by cases u <;> simp [Val.substLoan, Val.isBot] at hnb ⊢
    obtain ⟨hv, hlook_ρ, hev⟩ := hS.val_coherent id u hu hnb_u
    exact ⟨hv, hlook_ρ, hev.substLoan hS.uniqueLoanShr huniq₂ hfresh⟩
  | @botCongr S₀ Ω_r h τ₁ τ₂ hlook hupd hty huniq =>
    have huniq₂ := (StateRelEnv.botCongr hlook hupd hty huniq).preserves_uniqueLoanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S₀.ρ) hS huniq₂ hlook hupd huniq (fun _ _ => rfl)
      (fun _ _ _ hfu => by simp [Val.findSharedLoan?] at hfu)
      (.inr fun hv_u hev _ => by generalize hout : (some hv_u : Option HLLC.Val) = out at hev; cases hev; cases hout)
    exact valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ hb => by simp [Val.isBot] at hb) (fun hv_u _ _ _ => .bot τ₂ (some hv_u))
  | @borrowCongr S₀ Ω_r h ℓ₀ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have huniq₂ := (StateRelEnv.borrowCongr hv hlook hupd hty huniq).preserves_uniqueLoanShr hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S₀.ρ) hS huniq₂ hlook hupd huniq (fun _ _ => rfl)
      (fun _ _ _ hfu => by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.findSharedLoan?] at hfu)
      (.inr fun _ _ hev₂ => by
        rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hev₂ with | borrowShr _ hf hw => exact .borrowShr τ₂ hf hw
        · cases hev₂ with | borrowRes _ hf hw => exact .borrowRes τ₂ hf hw)
    exact valCoherent_of_hole_update_same hS.val_coherent hlook hupd hshr (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ _ => by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl)
      (fun hv_u _ _ hevp => by
        have hevp₂ := hevp.frame (S₂ := { Ω := Ω_r, ρ := S₀.ρ }) (fun _ _ => rfl)
          (fun _ hb => containsBorrowShrRes_of_lookup hlook hb) hshr
        rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hevp₂ with | borrowShr _ _ hf hw => exact .borrowShr τ₂ (some hv_u) hf hw
        · cases hevp₂ with | borrowRes _ _ hf hw => exact .borrowRes τ₂ (some hv_u) hf hw)

/-- Forward preservation of bundled `EnvState.WF` under `StateRelEnv`. -/
theorem StateRelEnv.preserves_wf {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hS : S_l.WF) : S_r.WF :=
  hrel.mkWF_of_valCoherent hS (hrel.preserves_valCoherent hS)

/-- Alias for forward preservation of `EnvState.WF` under `StateRelEnv`. -/
theorem EnvState.WF.of_stateRelEnv {S_l S_r : EnvState}
    (hS : S_l.WF) (hrel : StateRelEnv S_l S_r) : S_r.WF :=
  hrel.preserves_wf hS

/-! ## Environment Borrow-Loan Matching (`State.EnvBorrowsHaveLoan`) -/

/-- Every `.borrowShr` or `.borrowRes` stored in the environment `Ω.env` has a matching
    `.loanShr ℓ` somewhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def State.EnvBorrowsHaveLoan (Ω : State) : Prop :=
  ∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ

theorem State.WF.envBorrowsHaveLoan {Ω : State} (h : Ω.WF) : Ω.EnvBorrowsHaveLoan :=
  fun id v ℓ hid hbor => h.borrowShrResHasLoan ℓ (.inl ⟨id, v, hid, hbor⟩)

private theorem ProjOutput.borrowShrRes_has_loanShr {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val} (hproj : ProjOutput Ω τ v A) {ℓ : Loan}
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ ρ ∈ τ.allRegions, ∃ u ∈ A ρ, u.containsLoanShr ℓ = Bool.true := by
  induction hproj with
  | symbolic _ _ | «mut» _ _ _ => simp [Val.containsBorrowShrRes] at hb
  | @shared ρ₀ τ₀ σ₀ ℓ₀ _ _ _ =>
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact ⟨ρ₀, by simp [Ty.allRegions], .loanShr ℓ (.sym σ₀ τ₀), by simp, by simp [Val.containsLoanShr]⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb
    rcases hb with h₀ | h₁
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₀ h₀
      exact ⟨ρ, List.mem_append_left _ hρ, u, List.mem_append_left _ hu, hls⟩
    · obtain ⟨ρ, hρ, u, hu, hls⟩ := ih₁ h₁
      exact ⟨ρ, List.mem_append_right _ hρ, u, List.mem_append_right _ hu, hls⟩

private theorem ProjOutputList.borrowShrRes_has_loanShr {Ω : State} {ps : List (Var × Ty)}
    {vs : List Val} {A : RegionVar → List Val}
    (hproj : ProjOutputList Ω (ps.map Prod.snd) vs A) :
    ∀ {x v}, (x, v) ∈ (ps.map Prod.fst).zip vs → ∀ {ℓ}, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ p ∈ ps, ∃ ρ ∈ p.2.allRegions, ∃ u ∈ A ρ, u.containsLoanShr ℓ = Bool.true := by
  induction ps generalizing vs A with
  | nil => intro _ _ hm; simp at hm
  | cons p ps ih =>
    cases hproj with
    | cons hhd htl =>
      rename_i v₀ vs' A₀ A₁ _
      intro x v hm ℓ hb
      rcases List.mem_cons.mp hm with heq | hmem
      · cases heq
        obtain ⟨ρ, hρ, u, hu, hls⟩ := hhd.borrowShrRes_has_loanShr hb
        exact ⟨p, .head _, ρ, hρ, u, List.mem_append_left _ hu, hls⟩
      · obtain ⟨q, hq, ρ, hρ, u, hu, hls⟩ := ih htl hmem hb
        exact ⟨q, .tail _ hq, ρ, hρ, u, List.mem_append_right _ hu, hls⟩

private theorem State.bindBotVars_get_bot_or {Ω : State} {ls : List (Var × Ty)}
    {id : Ident} {w : Val} (hg : (Ω.bindBotVars ls) id = some w) :
    (∃ τ, w = .bot τ) ∨ Ω id = some w := by
  induction ls generalizing Ω with
  | nil => exact .inr hg
  | cons p rest ih =>
    rcases ih hg with hb | hs
    · exact .inl hb
    · by_cases he : id = .var p.1
      · subst he; rw [State.set_self] at hs; cases hs; exact .inl ⟨p.2, rfl⟩
      · rw [State.set_ne _ _ he] at hs; exact .inr hs

private theorem State.bindVars_get_mem_or {Ω : State} {kvs : List (Var × Val)}
    {id : Ident} {w : Val} (hg : (Ω.bindVars kvs) id = some w) :
    (∃ x, id = .var x ∧ (x, w) ∈ kvs) ∨ Ω id = some w := by
  induction kvs generalizing Ω with
  | nil => exact .inr hg
  | cons p rest ih =>
    rcases ih hg with ⟨x, hidx, hmem⟩ | hs
    · exact .inl ⟨x, hidx, .tail _ hmem⟩
    · by_cases he : id = .var p.1
      · subst he; rw [State.set_self] at hs; cases hs; exact .inl ⟨p.1, rfl, .head _⟩
      · rw [State.set_ne _ _ he] at hs; exact .inr hs

theorem InitSym.envBorrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) :
    Ω₀.EnvBorrowsHaveLoan := by
  cases hinit with
  | mk =>
    next A_out_params A_in hlen _ _ hA_in _ _ hparams _ =>
    intro id v ℓ hid hb
    dsimp only [FunDecl.initSymState] at hid
    rw [State.pushAbsList_apply] at hid
    by_cases hret : id = .var fd.retVar
    · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.containsBorrowShrRes] at hb
    · rw [State.set_ne _ _ hret] at hid
      rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
      · simp [Val.containsBorrowShrRes] at hb
      · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
        · obtain ⟨p, hp, ρ, hρ, u, hu, hls⟩ := ProjOutputList.borrowShrRes_has_loanShr hparams hmem hb
          have hreg := hparams_regs p hp ρ hρ
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hreg
          let aid := absIds[i]'(hlen ▸ hi)
          let A_abs : RegionAbs :=
            { absId := aid, regions := [fd.regions[i]],
              vals := A_ext fd.regions[i] ++ A_out_params fd.regions[i] }
          refine .inr ⟨A_abs, ?_, ?_⟩
          · rw [FunDecl.initSymState_abs, hA_in, List.mem_map]
            exact ⟨(aid, fd.regions[i]), List.mem_iff_getElem.mpr
              ⟨i, by simp [hlen, hi], by simp [aid]⟩, rfl⟩
          · exact List.any_eq_true.mpr ⟨u, List.mem_append_right _ hu, hls⟩
        · simp [State.empty, State.get?] at hemp

private theorem State.containsLoanShr_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w' =>
    obtain ⟨_, ⟨id, v⟩, _, hEq, hfz, _⟩ := List.findSome?_eq_some_iff.mp henv
    have hm : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env := by
      rw [hEq]; simp
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩
  | none =>
    rw [henv] at hf
    obtain ⟨_, A, _, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
    obtain ⟨_, v, _, hEqv, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
    exact .inr ⟨A, by rw [hEqA]; simp, List.any_eq_true.mpr ⟨v, by rw [hEqv]; simp,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfz)⟩⟩

private theorem State.containsLoanShr_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    {ℓ : Loan} (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hle : u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ))
    (hls : Ω.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ :=
  (State.containsLoanShr_iff_anyValTree Ω' ℓ).mpr
    (State.AnyValTree.to_update_le hlook hupd huniq hle
      ((State.containsLoanShr_iff_anyValTree Ω ℓ).mp hls))

private theorem State.containsLoanShr_of_lookup_borrowShrRes {Ω : State} {h : Hole} {v : Val}
    {ℓ : Loan} (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hb : v.containsBorrowShrRes ℓ = Bool.true) (hno : Ω.EnvBorrowsHaveLoan) :
    Ω.containsLoanShr ℓ := by
  obtain ⟨Ω₁, hupd, _⟩ := State.update_lookup_self hlook v
  obtain ⟨id, v₀, _, hid, _, hle, _⟩ := (state_update_hole_balance
    (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd
    (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
  have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
  exact hno id v₀ ℓ hid (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))

private theorem State.envBorrowsHaveLoan_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    (hno : Ω.EnvBorrowsHaveLoan) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hsrc : ∀ ℓ, h.insideAbs = Bool.false → w.containsBorrowShrRes ℓ = Bool.true →
      Ω.containsLoanShr ℓ)
    (hkeep : ∀ ℓ, Ω'.containsBorrowShrRes ℓ →
      u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ)) :
    Ω'.EnvBorrowsHaveLoan := by
  obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countBorrowShrRes 0) hlook hupd huniq
  intro id v' ℓ hid hb
  have hbsr' : Ω'.containsBorrowShrRes ℓ := .inl ⟨id, v', hid, hb⟩
  have hls_Ω : Ω.containsLoanShr ℓ := by
    cases hin : h.insideAbs with
    | true =>
      obtain ⟨henv, _, _⟩ := ht hin
      have hid₀ : Ω id = some v' := by simpa [State.get?, henv] using hid
      exact hno id v' ℓ hid₀ hb
    | false =>
      obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hin
      by_cases he : id = id₀
      · subst he; rw [hset, State.set_self] at hid; cases hid
        have hp' := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        by_cases hv0 : 1 ≤ v₀.countBorrowShrRes ℓ
        · exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hv0)
        · exact hsrc ℓ hin (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he] at hid
        exact hno id v' ℓ hid hb
  exact State.containsLoanShr_of_hole_update hlook hupd huniq (hkeep ℓ hbsr') hls_Ω

private theorem Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor {v : Val}
    (h : v.canEndMutBor = Bool.true) (ℓ : Loan) : v.treeSum (fLoanShr ℓ) = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih => simpa [Val.treeSum, fLoanShr] using ih h
  | pair _ _ iha ihb =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at h
    simp [Val.treeSum, iha h.1, ihb h.2]
  | loanShr _ _ _ => simp [Val.canEndMutBor] at h

private theorem ReleaseAbsValsHLLC.vals_no_loanShr {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) {z : Val} (hz : z ∈ vs) (ℓ : Loan) :
    z.containsLoanShr ℓ = Bool.false := by
  induction hrel with
  | nil => cases hz
  | plain hplain _ ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
      exact this z hplain
    · exact ih htl
  | sharedBorrow _ _ ih => rcases List.mem_cons.mp hz with rfl | htl; rfl; exact ih htl
  | mutBorrow _ _ _ _ _ hv' ih =>
    rcases List.mem_cons.mp hz with rfl | htl
    · have hp : ∀ u : Val, u.isPlainVal = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.containsLoanShr]
      have hpi : ∀ u : Val, u.isPlainOrIgnored = Bool.true → u.containsLoanShr ℓ = Bool.false := by
        intro u hu; cases u <;> first | rfl | exact hp _ hu
      simpa [Val.containsLoanShr] using hpi _ hv'
    · exact ih htl

private theorem ReleaseAbsValsHLLC.get?_cases {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) {id : Ident} {w : Val}
    (hg : Ω' id = some w) :
    Ω₀ id = some w ∨
    (∃ u σ τ ℓ, id = .unnamed u ∧ w = .borrowMut ℓ (.sym σ τ)) ∨
    (∃ u ℓ τ, id = .unnamed u ∧ (u, ℓ, τ) ∈ shrPairs ∧ w = .borrowShr ℓ τ) := by
  induction hrel with
  | nil => exact .inl hg
  | plain _ _ ih => exact ih hg
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ hfresh _ ih =>
    rcases ih hg with hg' | hmut | ⟨u, ℓ, τ, hid, hm, hw⟩
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'
        exact .inr (.inr ⟨u₀, ℓ₀, τ₀, rfl, .head _, rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr ⟨u, ℓ, τ, hid, .tail _ hm, hw⟩)
  | @mutBorrow _ _ ℓ₀ _ _ u₀ σ₀ τ₀ _ _ hfreshAnon _ _ _ _ _ ih =>
    rcases ih hg with hg' | hmut | hshr
    · by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg'; cases hg'
        exact .inr (.inl ⟨u₀, σ₀, τ₀, ℓ₀, rfl, rfl⟩)
      · rw [State.set_ne _ _ he] at hg'; exact .inl hg'
    · exact .inr (.inl hmut)
    · exact .inr (.inr hshr)

private theorem ReleaseAbsValsHLLC.to_containsLoanShr {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs) {ℓ : Loan}
    (hls : Ω₀.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hls
  | plain _ _ ih => exact ih hls
  | @sharedBorrow _ _ _ _ _ u _ _ hfresh _ ih =>
    apply ih; rcases hls with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfresh] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA
  | @mutBorrow _ _ _ _ _ u _ _ _ _ hfreshAnon _ _ _ _ _ ih =>
    apply ih; rcases hls with ⟨id, v, hid, hc⟩ | hA
    · have hne : id ≠ .unnamed u := fun he => by subst he; rw [hfreshAnon] at hid; cases hid
      exact .inl ⟨id, v, by rwa [State.set_ne _ _ hne], hc⟩
    · exact .inr hA

private theorem BindShrReleasesHLLC.findSharedLoanVal?_of_mem {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k k_shr)
    {q : Unnamed × Loan × Ty} (hq : q ∈ shrPairs) :
    ∃ w, Ω_rem.findSharedLoanVal? q.2.1 = some w := by
  induction hshr with
  | nil _ => cases hq
  | @cons _ _ _ _ _ _ _ he _ ih =>
    rcases List.mem_cons.mp hq with rfl | hm
    · cases he with | borrowShr _ hfind _ => exact ⟨_, hfind⟩
    · exact ih hm

theorem ReorgHLLCM.preserves_envBorrowsHaveLoan {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hno : Ω.EnvBorrowsHaveLoan) (hreorg : ReorgHLLCM m Ω Ω' k e) :
    Ω'.EnvBorrowsHaveLoan := by
  induction hreorg with
  | none => exact hno
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan; rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try simp [Val.lookup] at hln
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hno₁ : Ω₁.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    exact State.envBorrowsHaveLoan_of_hole_update hno₁ hlook_loan₁ hupd₂ (huniq.of_update hupd₁)
      (fun ℓ' _ hb => State.containsLoanShr_of_hole_update hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
        (State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hbor
          (by simpa [Val.containsBorrowShrRes] using hb) hno))
      (fun ℓ' _ => by simp [Val.treeSum, fLoanShr])
  | endSharedReservedBorrow hlook hv _ hnotInAbs _ hupd =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' _ => by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.treeSum, fLoanShr])
  | @endSharedLoan Ω Ω' h ℓ v k hlook hnoBor hupd _ huniq =>
    refine State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun ℓ' hf hb => State.containsLoanShr_of_lookup_borrowShrRes hf hlook
        (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ := by
      rintro rfl
      apply hnoBor
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
      rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω'₀ h_loan h_borrow ℓ τ τ_b v _
      hloan hbor hloanNotAbs hborNotAbs hvalid _ hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ _ =>
    have hdisj : h_borrow.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
        · have hbr := hbor; rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
          cases δ <;> try simp [Val.lookup] at hbr
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hbr)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hno₃ : Ω₃.EnvBorrowsHaveLoan :=
      State.envBorrowsHaveLoan_of_hole_update hno hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
        (fun ℓ' _ hb => State.containsLoanShr_of_lookup_borrowShrRes hloanNotAbs hloan
          (by simpa [Val.containsBorrowShrRes] using hb) hno)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    have hlook_loan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
    refine State.envBorrowsHaveLoan_of_hole_update hno₃ hlook_loan₃ hupd₂
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ := by
      rintro rfl
      obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj.symm hclear₂
        ((State.update_idem hclear₁ _).trans hupd₁)
      have hm_end : Ω_mid.update h_loan (.loanMut ℓ' τ) = some Ω'₀ := (State.update_idem hm₂ _).trans hupd₂
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ') := by
        rcases State.AnyValTree.of_update hm_end hbsr' with hmid | hmut
        · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
          · exact h₂
          · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
            exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) hbor_tree
        · simp [Val.treeSum, fBorShrRes] at hmut
      have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ') ≤ u.treeSum (fLoanAny ℓ') := by
        intro u; induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
      apply hnoLoan; rw [State.containsLoan_iff_anyValTree]
      rcases h₂ with ⟨i, u, hi, hp⟩ | ⟨B, hB, u, hu, hp⟩
      · exact .inl ⟨i, u, hi, Nat.le_trans hp (hle u)⟩
      · exact .inr ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne,
      Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ']
  | expandPair _ hlook _ _ _ hupd huniq =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | @endAbstraction Ω₀ Ω'₀ A _ _ _ _ _ hA hrel hshr huniq =>
    intro id w ℓ' hid hb
    rcases hrel.get?_cases hid with hrem | ⟨u, σ, τ, ℓ, rfl, rfl⟩ | ⟨u, ℓ₀, τ₀, rfl, hm, rfl⟩
    · have hls₀ := hno id w ℓ' hrem hb
      refine hrel.to_containsLoanShr ?_
      rcases hls₀ with ⟨id', v', hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id', v', hg, hc⟩
      · by_cases he : (B.absId == A.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
          simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
          rcases hc with ⟨z, hz, hzc⟩
          rw [hrel.vals_no_loanShr hz ℓ'] at hzc; cases hzc
        · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩
    · simp [Val.containsBorrowShrRes] at hb
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
      obtain ⟨w₀, hw₀⟩ := hshr.findSharedLoanVal?_of_mem hm
      exact hrel.to_containsLoanShr (State.containsLoanShr_of_findSharedLoanVal? hw₀)

private theorem State.envBorrowsHaveLoan_set_of_none {Ω : State} {id₀ : Ident} {w : Val}
    (hno : Ω.EnvBorrowsHaveLoan) (hnone : Ω id₀ = none)
    (hw : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ) :
    (Ω.set id₀ w).EnvBorrowsHaveLoan := by
  intro id v ℓ hid hb
  have hls : Ω.containsLoanShr ℓ := by
    by_cases he : id = id₀
    · subst he; rw [State.set_self] at hid; cases hid; exact hw ℓ hb
    · rw [State.set_ne _ _ he] at hid; exact hno id v ℓ hid hb
  rcases hls with ⟨id', v', hg, hc⟩ | hA
  · have hne : id' ≠ id₀ := fun he => by subst he; rw [hnone] at hg; cases hg
    exact .inl ⟨id', v', by rwa [State.set_ne _ _ hne], hc⟩
  · exact .inr hA

private theorem State.envBorrowsHaveLoan_of_hole_relocate {Ω Ω₁ : State} {h : Hole}
    {v w_hole w_new : Val} {u : Unnamed} (hno : Ω.EnvBorrowsHaveLoan)
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w_hole = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (hwh_bor : ∀ ℓ, w_hole.containsBorrowShrRes ℓ = Bool.false)
    (hwh_ls : ∀ ℓ, w_hole.countLoanShr ℓ = 0)
    (hwn_bor : ∀ ℓ, w_new.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ)
    (hwn_ls : ∀ ℓ, v.countLoanShr ℓ ≤ w_new.countLoanShr ℓ) :
    (Ω₁.set (.unnamed u) w_new).EnvBorrowsHaveLoan := by
  have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  intro id w ℓ hid hb
  have hls_Ω : Ω.containsLoanShr ℓ := by
    by_cases he : id = .unnamed u
    · subst he; rw [State.set_self] at hid; cases hid
      rw [hwn_bor ℓ] at hb
      exact State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hlook hb hno
    · rw [State.set_ne _ _ he] at hid
      obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hnotInAbs
      by_cases he₀ : id = id₀
      · subst he₀; rw [hset, State.set_self] at hid; cases hid
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        have hwh0 : w_hole.countBorrowShrRes ℓ = 0 := by
          cases hc : w_hole.countBorrowShrRes ℓ
          · rfl
          · have htr := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr
              (show 1 ≤ w_hole.countBorrowShrRes ℓ by omega)
            rw [hwh_bor ℓ] at htr; cases htr
        exact hno id v₀ ℓ hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega))
      · rw [hset, State.set_ne _ _ he₀] at hid; exact hno id w ℓ hid hb
  obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
    (state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq).1 hnotInAbs
  have hnone₀ : Ω (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  have hv_le := hwn_ls ℓ
  have hwh_c := hwh_ls ℓ
  rcases hls_Ω with ⟨id', u', hg', hc'⟩ | ⟨A, hA, hc'⟩
  · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
    by_cases he₀ : id' = id₀
    · subst he₀; rw [hid₀] at hg'; cases hg'
      by_cases hn : 1 ≤ v_new.countLoanShr ℓ
      · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hid₀; cases hid₀
        exact .inl ⟨id', v_new, by rw [State.set_ne _ _ hne_u, hset, State.set_self],
          Val.containsLoanShr_iff_countLoanShr_pos.mpr hn⟩
      · exact .inl ⟨.unnamed u, w_new, State.set_self ..,
          Val.containsLoanShr_iff_countLoanShr_pos.mpr (by omega)⟩
    · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hg'; cases hg'
      exact .inl ⟨id', u', by rw [State.set_ne _ _ hne_u, hset, State.set_ne _ _ he₀, hg'], hc'⟩
  · exact .inr ⟨A, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hA, hc'⟩

private theorem ToAbs.containsLoanShr {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {ℓ : Loan} (hc : v.containsLoanShr ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoanShr ℓ = Bool.true := by
  have hno_bor : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanShr ℓ = Bool.false := by
    intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
  have hno_pl : ∀ u : Val, u.isPlainVal = Bool.true → u.containsLoanShr ℓ = Bool.false := by
    intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.containsLoanShr]
  induction hto with
  | empty hno => rw [hno_bor _ hno] at hc; cases hc
  | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ => simp [Val.containsLoanShr] at hc
  | plain _ _ hpl => rw [hno_pl _ hpl] at hc; cases hc
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair _ _ _ iha ihb =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with ha | hb
    · obtain ⟨A, hA, hca⟩ := iha ha; exact ⟨A, List.mem_append_left _ hA, hca⟩
    · obtain ⟨A, hA, hcb⟩ := ihb hb; exact ⟨A, List.mem_append_right _ hA, hcb⟩
  | sharedLoan absId regions ℓ₀ v₀ =>
    exact ⟨_, List.mem_singleton_self _, List.any_eq_true.mpr ⟨.loanShr ℓ₀ v₀, .head _, hc⟩⟩
  | mutBorrow =>
    rename_i ih
    simp only [Val.containsLoanShr] at hc
    obtain ⟨A, hA, hca⟩ := ih hc
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hca
    obtain ⟨z, hz, hzc⟩ := hca
    exact ⟨_, List.mem_singleton_self _, List.any_eq_true.mpr
      ⟨z, .tail _ (List.mem_flatMap.mpr ⟨A, hA, hz⟩), hzc⟩⟩

private theorem MergeAbs.containsLoanShr_mpr {A₀ A₁ A : RegionAbs}
    (hm : MergeAbs A₀ A₁ A) {ℓ : Loan} :
    (∃ z ∈ A₀.vals, z.containsLoanShr ℓ = Bool.true) ∨
      (∃ z ∈ A₁.vals, z.containsLoanShr ℓ = Bool.true) →
      ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true := by
  induction hm with
  | union =>
    rintro (⟨z, hz, hc⟩ | ⟨z, hz, hc⟩)
    · exact ⟨z, List.mem_append_left _ hz, hc⟩
    · exact ⟨z, List.mem_append_right _ hz, hc⟩
  | mutCancel h₀ h₁ _ ih =>
    rintro (⟨z, hz, hc⟩ | ⟨z, hz, hc⟩)
    · rw [h₀] at hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hp | rfl) | hs
      · exact ih (.inl ⟨z, List.mem_append_left _ hp, hc⟩)
      · simp [Val.containsLoanShr] at hc
      · exact ih (.inl ⟨z, List.mem_append_right _ hs, hc⟩)
    · rw [h₁] at hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hp | rfl) | hs
      · exact ih (.inr ⟨z, List.mem_append_left _ hp, hc⟩)
      · simp [Val.containsLoanShr] at hc
      · exact ih (.inr ⟨z, List.mem_append_right _ hs, hc⟩)
  | sharedCancel _ h₁ _ ih =>
    rintro (h₀ | ⟨z, hz, hc⟩)
    · exact ih (.inl h₀)
    · rw [h₁] at hz; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hp | rfl) | hs
      · exact ih (.inr ⟨z, List.mem_append_left _ hp, hc⟩)
      · simp [Val.containsLoanShr] at hc
      · exact ih (.inr ⟨z, List.mem_append_right _ hs, hc⟩)

private theorem State.envBorrowsHaveLoan_of_updateAbsVals {Ω : State} {A : RegionAbs}
    {vals' : List Val} (hno : Ω.EnvBorrowsHaveLoan) (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hle : ∀ ℓ, A.containsLoanShr ℓ = Bool.true → List.any vals' (·.containsLoanShr ℓ) = Bool.true) :
    (Ω.updateAbsVals A.absId vals').EnvBorrowsHaveLoan := by
  intro id v ℓ hid hb
  rcases hno id v ℓ (by simpa [State.updateAbsVals, State.get?] using hid) hb with
      ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
  · exact .inl ⟨id', v', by simpa [State.updateAbsVals, State.get?] using hg', hc'⟩
  · by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      exact .inr ⟨{ B with vals := vals' },
        List.mem_map.mpr ⟨B, hB, by simp⟩, by simpa [RegionAbs.containsLoanShr] using hle ℓ hc'⟩
    · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩

private theorem SharedReborrowVal.containsBorrowShrRes_imp {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    (v_k.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) ∧
    (v_f.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true) := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨id, id⟩
  | sym _ _ _ _ => exact ⟨id, fun h => by simp [Val.containsBorrowShrRes] at h⟩
  | left _ _ ih | right _ _ ih => simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true]
    exact ⟨fun h => h.imp iha.1 ihb.1, fun h => h.imp iha.2 ihb.2⟩
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.containsBorrowShrRes] using ih

private theorem RewriteBorrowShr.preserves_containsLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hls : Ω₀.containsLoanShr ℓ) : Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hls
  | step _ hlook hupd huniq ih =>
    exact State.containsLoanShr_of_hole_update hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) ih

private theorem RewriteBorrowShrRes.preserves_containsLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hls : Ω₀.containsLoanShr ℓ) : Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hls
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    exact State.containsLoanShr_of_hole_update hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) ih

private theorem RewriteBorrowShrList.preserves_containsLoanShr {splits : List (Loan × Loan)}
    {ℓ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hls : Ω₀.containsLoanShr ℓ) : Ω₁.containsLoanShr ℓ := by
  induction hrew with
  | nil => exact hls
  | cons hs _ ih => exact ih (hs.preserves_containsLoanShr hls)

private theorem state_update_borrowShrRes_imp {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ₁ ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hu : ℓ ≠ ℓ₁ → w.countBorrowShrRes ℓ ≤ u.countBorrowShrRes ℓ)
    {id : Ident} {v : Val} (hid : Ω' id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ℓ = ℓ₁ ∨ ∃ id' v', Ω id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  by_cases he : ℓ = ℓ₁
  · exact .inl he
  · right
    cases hin : h.insideAbs with
    | true =>
      obtain ⟨henv, _, _⟩ := (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).2 hin
      exact ⟨id, v, by simpa [State.get?, henv] using hid, hb⟩
    | false =>
      obtain ⟨id₀, v₀, v_new, hid₀, hset, hle, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ) hlook hupd huniq).1 hin
      by_cases hid_eq : id = id₀
      · subst hid_eq; rw [hset, State.set_self] at hid; cases hid
        have hp := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb
        have hwu := hu he
        exact ⟨id, v₀, hid₀, Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by omega)⟩
      · rw [hset, State.set_ne _ _ hid_eq] at hid
        exact ⟨id, v, hid, hb⟩

private theorem RewriteBorrowShr.borrowShrRes_imp {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} {v : Val} {ℓ : Loan}
    (hid : Ω₁ id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ℓ = ℓ₁ ∨ ∃ id' v', Ω₀ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  induction hrew generalizing id v with
  | refl => exact .inr ⟨id, v, hid, hb⟩
  | step _ hlook hupd huniq ih =>
    rcases state_update_borrowShrRes_imp (ℓ₁ := ℓ₁) hlook hupd huniq
        (fun hne => by simp [Val.countBorrowShrRes, beq_false_of_ne hne]) hid hb with
      rfl | ⟨id', v', hid', hb'⟩
    · exact .inl rfl
    · exact ih hid' hb'

private theorem RewriteBorrowShrRes.borrowShrRes_imp {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} {v : Val} {ℓ : Loan}
    (hid : Ω₁ id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    ℓ = ℓ₁ ∨ ∃ id' v', Ω₀ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  induction hrew generalizing id v with
  | refl => exact .inr ⟨id, v, hid, hb⟩
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    rcases state_update_borrowShrRes_imp (ℓ₁ := ℓ₁) hlook hupd huniq
        (fun hne => by simp [Val.countBorrowShrRes, beq_false_of_ne hne]) hid hb with
      rfl | ⟨id', v', hid', hb'⟩
    · exact .inl rfl
    · exact ih hid' hb'

private theorem RewriteBorrowShrList.borrowShrRes_imp {splits : List (Loan × Loan)}
    {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) {id : Ident} {v : Val} {ℓ : Loan}
    (hid : Ω₁ id = some v) (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    (∃ p ∈ splits, ℓ = p.2) ∨ ∃ id' v', Ω₀ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true := by
  induction hrew generalizing id v with
  | nil => exact .inr ⟨id, v, hid, hb⟩
  | cons hs _ ih =>
    rcases ih hid hb with ⟨p, hp, rfl⟩ | ⟨id', v', hid', hb'⟩
    · exact .inl ⟨p, .tail _ hp, rfl⟩
    · rcases hs.borrowShrRes_imp hid' hb' with rfl | h₀
      · exact .inl ⟨_, .head _, rfl⟩
      · exact .inr h₀

private theorem State.envBorrowsHaveLoan_of_reborrowShared
    {Ω_l Ω₁ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_h ℓ_a : Loan}
    {v v_keep v_fresh v_h v_a : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {τ_b : Ty}
    (hno : Ω_l.EnvBorrowsHaveLoan) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn Ω_l) (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ_h v_h) = some Ω₁)
    (hsym : (ℓ_h = ℓ₀ ∧ v_h = v_keep ∧ ℓ_a = ℓ₁ ∧ v_a = v_fresh) ∨
            (ℓ_h = ℓ₁ ∧ v_h = v_fresh ∧ ℓ_a = ℓ₀ ∧ v_a = v_keep))
    (hrew_bsr : ∀ {id w ℓ}, Ω₃ id = some w → w.containsBorrowShrRes ℓ = Bool.true →
      ℓ = ℓ₁ ∨ (∃ p ∈ splits, ℓ = p.2) ∨
        ∃ id' v', Ω₁ id' = some v' ∧ v'.containsBorrowShrRes ℓ = Bool.true)
    (hrew_ls : ∀ ℓ, Ω₁.containsLoanShr ℓ → Ω₃.containsLoanShr ℓ) :
    (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a])).EnvBorrowsHaveLoan := by
  have hpush : ∀ {ℓ'}, (Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ') →
      (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a])).containsLoanShr ℓ' := by
    rintro ℓ' (hls₁ | hpos)
    · rcases hrew_ls ℓ' hls₁ with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · exact .inr ⟨B, List.mem_append_left _ hB, hc⟩
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), List.any_eq_true.mpr
        ⟨.loanShr ℓ_a v_a, .tail _ (.head _), Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos⟩⟩
  have hsum : ∀ ℓ', (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' =
      (Val.loanShr ℓ₀ v).countLoanShr ℓ' + (if ℓ' == ℓ₁ then 1 else 0) + (splits.map Prod.snd).count ℓ' := by
    intro ℓ'; have hc := sharedReborrowVal_countLoanShr hpart ℓ'
    rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [Val.countLoanShr] at hc ⊢ <;> omega
  have hfrom_sum : ∀ ℓ', 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' →
      Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ' := by
    intro ℓ' hle
    by_cases h1 : 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ'
    · left
      have hts : ∀ z : Val, z.treeSum (fLoanShr ℓ') = z.countLoanShr ℓ' := fun z => by
        induction z <;> simp_all [Val.treeSum, fLoanShr, Val.countLoanShr]
      exact (State.containsLoanShr_iff_anyValTree _ _).mpr (State.AnyValTree.of_lookup
        (State.lookup_of_update hupd) (by rw [hts]; exact h1))
    · right; omega
  intro id w ℓ' hid hb
  rcases hrew_bsr hid hb with rfl | ⟨p, hp, rfl⟩ | ⟨id', v', hid', hb'⟩
  · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; simp at this; omega))
  · have hpos : 0 < (splits.map Prod.snd).count p.2 :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact hpush (hfrom_sum p.2 (by have := hsum p.2; omega))
  · have hls_Ω : Ω_l.containsLoanShr ℓ' := by
      cases hin : h_loan.insideAbs with
      | true =>
        obtain ⟨henv, _, _⟩ := (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ') hlook hupd huniq).2 hin
        exact hno id' v' ℓ' (by simpa [State.get?, henv] using hid') hb'
      | false =>
        obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
          (state_update_hole_balance (valHoleAdditive_countBorrowShrRes ℓ') hlook hupd huniq).1 hin
        by_cases he : id' = id₀
        · subst he; rw [hset, State.set_self] at hid'; cases hid'
          have hp' := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mp hb'
          by_cases hv0 : 1 ≤ v₀.countBorrowShrRes ℓ'
          · exact hno id' v₀ ℓ' hid₀ (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hv0)
          · have hbh : v_h.containsBorrowShrRes ℓ' = Bool.true :=
              Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr (by
                simpa [Val.countBorrowShrRes] using (by omega : 1 ≤ (Val.loanShr ℓ_h v_h).countBorrowShrRes ℓ'))
            have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
              rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
              · exact (hpart.containsBorrowShrRes_imp ℓ').1 hbh
              · exact (hpart.containsBorrowShrRes_imp ℓ').2 hbh
            exact State.containsLoanShr_of_lookup_borrowShrRes hin hlook
              (by simpa [Val.containsBorrowShrRes] using hbv) hno
        · rw [hset, State.set_ne _ _ he] at hid'; exact hno id' v' ℓ' hid' hb'
    obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
    have hsplit : Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ' := by
      cases hin : h_loan.insideAbs with
      | false =>
        obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ := hf hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · by_cases he : id'' = id₀
          · subst he; rw [hid₀] at hg''; cases hg''
            have hup := Val.containsLoanShr_iff_countLoanShr_pos.mp hc''
            by_cases hvn : 1 ≤ v_new.countLoanShr ℓ'
            · left; exact .inl ⟨id'', v_new, by rw [hset, State.set_self],
                Val.containsLoanShr_iff_countLoanShr_pos.mpr hvn⟩
            · right; omega
          · left; exact .inl ⟨id'', u'', by rw [hset, State.set_ne _ _ he, hg''], hc''⟩
        · left; exact .inr ⟨B, by simpa [State.update_abs_eq_of_not_insideAbs hin hupd] using hB, hc''⟩
      | true =>
        obtain ⟨henv, _, hbal⟩ := ht hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · left; exact .inl ⟨id'', u'', by simpa [State.get?, henv] using hg'', hc''⟩
        · obtain ⟨u'', hu'', huc⟩ := List.any_eq_true.mp hc''
          have hu_pos := Val.containsLoanShr_iff_countLoanShr_pos.mp huc
          have hpos : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω_l.abs :=
            Nat.le_trans hu_pos (Nat.le_trans (list_le_sum_of_mem (List.mem_map_of_mem hu''))
              (list_le_sum_of_mem (List.mem_map_of_mem hB)))
          by_cases hpa : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω₁.abs
          · left; right; exact Classical.byContradiction fun hnone => by
              have hzero : absSumCnt (Val.countLoanShr ℓ') Ω₁.abs = 0 := by
                simp only [absSumCnt]; rw [list_sum_eq_zero_iff]
                intro x hx; obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hx
                simp only [listSumCnt]; rw [list_sum_eq_zero_iff]
                intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
                apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
                cases hc : z.containsLoanShr ℓ' with
                | false => rfl
                | true => exact False.elim (hnone ⟨B', hB', List.any_eq_true.mpr ⟨z, hz, hc⟩⟩)
              omega
          · right; omega
    rcases hsplit with hls₁ | hpos₀
    · exact hpush (.inl hls₁)
    · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; omega))

theorem StateRelHLLC.preserves_envBorrowsHaveLoan {Ω_l Ω_r : State} {k_r k_l : HLLC.Expr}
    (hno : Ω_l.EnvBorrowsHaveLoan) (hrel : StateRelHLLC Ω_l Ω_r k_r k_l) :
    Ω_r.EnvBorrowsHaveLoan := by
  induction hrel with
  | refl => exact hno
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | toSymbolic hlook hplain _ hupd _ _ _ huniq =>
    have hno_pl : ∀ z : Val, z.isPlainVal = Bool.true → ∀ ℓ, z.treeSum (fLoanShr ℓ) = 0 := by
      intro z hz ℓ; induction z <;> simp_all [Val.isPlainVal, Val.treeSum, fLoanShr]
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun ℓ' _ => by simp [hno_pl _ hplain ℓ', Val.treeSum, fLoanShr])
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ _ _ _ =>
    exact State.envBorrowsHaveLoan_of_hole_relocate hno hnotInAbs hlook hupd hfresh
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => Nat.le_refl _)
  | @toAbs Ω_l u v As _ _ hlook htoAbs _ _ =>
    intro id w ℓ hid hb
    simp only [State.pushAbsList_apply, State.erase_apply] at hid
    split at hid <;> try contradiction
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [hlook] at hg'; cases hg'
        obtain ⟨A, hA, hcA⟩ := htoAbs.toToAbs.containsLoanShr hc'
        exact .inr ⟨A, List.mem_append_right _ hA, hcA⟩
      · exact .inl ⟨id', v', by simp [State.pushAbsList_apply, State.erase_apply,
          beq_false_of_ne heq, hg'], hc'⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hc'⟩
  | @mergeAbs Ω_l A₀ A₁ A _ _ hA₀ hA₁ _ hm huniq₀ huniq₁ _ _ _ _ =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀; subst hBA
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁; subst hBA
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨B, List.mem_append_left _ (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
              by simp [bne, Bool.eq_false_iff.mpr h₁]⟩), hc'⟩
  | @clearAbs Ω_l A _ hA hempty huniq =>
    intro id w ℓ hid hb
    rcases hno id w ℓ hid hb with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp [RegionAbs.containsLoanShr, hempty] at hc'
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | freshMutLoan hlook _ hupd hfreshAnon _ _ _ hnotInAbs _ _ =>
    exact State.envBorrowsHaveLoan_of_hole_relocate hno hnotInAbs hlook hupd hfreshAnon
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [Val.countLoanShr])
  | freshSharedLoan hlook _ hupd _ huniq _ _ _ _ _ =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ hf hb => State.containsLoanShr_of_lookup_borrowShrRes hf hlook
        (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ _ huniq _ _ hnotInAbs =>
    have hno₁ := State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ hf hb => State.containsLoanShr_of_lookup_borrowShrRes hf hlook
        (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
    exact State.envBorrowsHaveLoan_set_of_none hno₁ hfreshAnon
      (fun _ hb => by simp [Val.containsBorrowShrRes] at hb)
  | freshSharedBorrow hlook hfreshAnon _ _ =>
    refine State.envBorrowsHaveLoan_set_of_none hno hfreshAnon (fun ℓ' hb => ?_)
    simp only [Val.containsBorrowShrRes, beq_iff_eq] at hb; subst hb
    exact (State.containsLoanShr_iff_anyValTree _ _).mpr
      (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ huniq _ _ _ hrewSplits =>
    refine State.envBorrowsHaveLoan_of_reborrowShared hno hlook huniq hpart hupd (.inr ⟨rfl, rfl, rfl, rfl⟩)
      (fun hid hb => ?_) (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.borrowShrRes_imp hid hb with hm | ⟨id', v', hid', hb'⟩
    · exact .inr (.inl hm)
    · rcases hrew.borrowShrRes_imp hid' hb' with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absEndSharedLoan Ω_l Ω_r h ℓ₀ v _ hinAbs hlook hnoBor hupd _ huniq =>
    refine State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ hf _ => by rw [hinAbs] at hf; cases hf) (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ₀ := by
      rintro rfl; apply hnoBor
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
      rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @absEndDupSharedBorrow _ A ℓ₁ τ₁ τ₂ pre suf _ hA hvals _ huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
      Bool.or_eq_true, Val.containsLoanShr, Bool.false_or] at hc ⊢
    rcases hc with (h | h) | h <;> simp [h]
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ _ huniq _ _ _ hrewSplits =>
    refine State.envBorrowsHaveLoan_of_reborrowShared hno hloan huniq hpart hupd (.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun hid hb => ?_) (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.borrowShrRes_imp hid hb with hm | ⟨id', v', hid', hb'⟩
    · exact .inr (.inl hm)
    · rcases hrew.borrowShrRes_imp hid' hb' with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absClearValue _ A v pre suf _ hA hplain hvals huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    have hnv : v.containsLoanShr ℓ' = Bool.false := by
      have : ∀ u : Val, u.hasNoLoansOrBorrows = Bool.true → u.containsLoanShr ℓ' = Bool.false := by
        intro u hu; induction u <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]
      exact this v hplain
    simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
      Bool.or_eq_true, hnv, Bool.or_false] at hc ⊢
    exact hc
  | @absDeconstructPair _ A v₀ v₁ pre suf _ hA hvals _ _ huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
      Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
    rcases hc with (h | h₀ | h₁) | h <;> simp [*]
  | @absDeconstructSum _ A w v τ pre suf _ hA hw hvals _ huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    rcases hw with rfl | rfl <;> {
      simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
      exact hc }
  | anonValue hfreshAnon hclear _ =>
    refine State.envBorrowsHaveLoan_set_of_none hno hfreshAnon (fun ℓ' hb => ?_)
    have : ∀ u : Val, u.isAnonClearable = Bool.true → u.containsBorrowShrRes ℓ' = Bool.false := by
      intro u hu; induction u <;> simp_all [Val.isAnonClearable, Val.containsBorrowShrRes]
    rw [this _ hclear] at hb; cases hb
  | @absPerm _ A vals' _ hA hperm huniq =>
    refine State.envBorrowsHaveLoan_of_updateAbsVals hno hA huniq (fun ℓ' hc => ?_)
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    exact List.any_eq_true.mpr ⟨z, hperm.mem_iff.mp hz, hzc⟩
  | @substLoan Ω_l ℓ_new ℓ_old _ _ _ =>
    have hbsr_imp : ∀ (u : Val) ℓ, (u.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = Bool.true →
        (ℓ = ℓ_new ∧ u.containsBorrowShrRes ℓ_old = Bool.true) ∨
          (ℓ ≠ ℓ_old ∧ u.containsBorrowShrRes ℓ = Bool.true) := by
      intro u ℓ hu; induction u with
      | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => simp [Val.substLoan, Val.containsBorrowShrRes] at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [Val.substLoan, Val.containsBorrowShrRes] using ih hu
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, Bool.or_eq_true] at hu ⊢
        rcases hu with ha | hb
        · rcases iha ha with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
        · rcases ihb hb with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
      | borrowShr ℓ' _ | borrowRes ℓ' _ =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, beq_iff_eq] at hu ⊢
        by_cases he : ℓ' = ℓ_old
        · subst he; simp_all
        · simp [he] at hu; exact .inr ⟨hu ▸ he, hu⟩
    have hls_map : ∀ (z : Val) ℓ, z.containsLoanShr ℓ = Bool.true →
        (z.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
      intro z ℓ hz; induction z with
      | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.containsLoanShr] at hz
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
        simpa [Val.substLoan, Val.containsLoanShr] using ih hz
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hz ⊢
        exact hz.imp iha ihb
      | loanShr ℓ' _ ih =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hz ⊢
        rcases hz with rfl | hz'
        · by_cases he : ℓ = ℓ_old <;> simp [he]
        · exact .inr (by simpa using ih hz')
    have lift : ∀ {ℓ₀ : Loan}, Ω_l.containsLoanShr ℓ₀ →
        (Ω_l.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
      rintro ℓ₀ (⟨id', z, hg, hz⟩ | ⟨A, hA, hz⟩)
      · exact .inl ⟨id', z.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg], hls_map z ℓ₀ hz⟩
      · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hz
        exact .inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA,
          List.any_eq_true.mpr ⟨z.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hz, hls_map z ℓ₀ hzc⟩⟩
    intro id w ℓ hid hb
    rw [State.substLoan_apply] at hid; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid
    rcases hbsr_imp u ℓ hb with ⟨rfl, hbo⟩ | ⟨hne, hbu⟩
    · simpa using lift (hno id u ℓ_old hu hbo)
    · simpa [beq_false_of_ne hne] using lift (hno id u ℓ hu hbu)
  | botCongr hlook hupd _ huniq =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun _ _ hb => by simp [Val.containsBorrowShrRes] at hb)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | borrowCongr hv hlook hupd _ huniq =>
    exact State.envBorrowsHaveLoan_of_hole_update hno hlook hupd huniq
      (fun ℓ' hf hb => by
        rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact State.containsLoanShr_of_lookup_borrowShrRes hf hlook
            (by simpa [Val.containsBorrowShrRes] using hb) hno)
      (fun _ _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.treeSum, fLoanShr])

/-! ## Shared-Loan Payload Borrow-Loan Matching (`State.SharedLoansBorrowsHaveLoan`) -/

/-- Every `.borrowShr` or `.borrowRes` stored inside a shared-loan payload found by
    `Ω.findSharedLoanVal? ℓ_s` has a matching `.loanShr ℓ` somewhere in `Ω` (`Ω.env` or `Ω.abs`). -/
def State.SharedLoansBorrowsHaveLoan (Ω : State) : Prop :=
  ∀ ℓ_s w_s ℓ, Ω.findSharedLoanVal? ℓ_s = some w_s →
    w_s.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ

theorem State.WF.sharedLoansBorrowsHaveLoan {Ω : State} (h : Ω.WF) :
    Ω.SharedLoansBorrowsHaveLoan :=
  fun _ _ ℓ hf hb => h.borrowShrResHasLoan ℓ (containsBorrowShrRes_of_findSharedLoanVal? hf hb)

private theorem exists_lookup_loanShr_of_lookup_findSharedLoan? {Ω : State} {h₀ : Hole}
    {z w_s : Val} {ℓ_s : Loan} (hlook : Ω.lookup h₀ = some z)
    (hf : z.findSharedLoan? ℓ_s = some w_s) :
    ∃ h, Ω.lookup h = some (.loanShr ℓ_s w_s) := by
  induction z generalizing h₀ with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ' == ℓ_s
    · simp only [he, ↓reduceIte, Option.some.injEq] at hf
      subst hf
      exact ⟨h₀, (eq_of_beq he) ▸ hlook⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf
      exact ih (h₀ := .step h₀ .loanShr) (by simp [State.lookup, hlook]) hf
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hf₀ : v₀.findSharedLoan? ℓ_s with
    | some _ =>
      rw [hf₀] at hf; cases hf
      exact ih₀ (h₀ := .step h₀ .fst) (by simp [State.lookup, hlook]) hf₀
    | none =>
      rw [hf₀] at hf
      exact ih₁ (h₀ := .step h₀ .snd) (by simp [State.lookup, hlook]) hf
  | left u _ ih =>
    exact ih (h₀ := .step h₀ .left) (by simp [State.lookup, hlook])
      (by simpa [Val.findSharedLoan?] using hf)
  | right u _ ih =>
    exact ih (h₀ := .step h₀ .right) (by simp [State.lookup, hlook])
      (by simpa [Val.findSharedLoan?] using hf)
  | borrowMut _ u ih =>
    exact ih (h₀ := .step h₀ .borrowMut) (by simp [State.lookup, hlook])
      (by simpa [Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem State.findAbs?_of_mem_allUniqueAbs {Ω : State} (hall : Ω.AllUniqueAbs)
    {A : RegionAbs} (hA : A ∈ Ω.abs) : Ω.findAbs? A.absId = some A := by
  unfold State.AllUniqueAbs at hall
  unfold State.findAbs?
  generalize Ω.abs = As at hall hA
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hall
    rcases List.mem_cons.mp hA with rfl | hBs
    · simp
    · have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne fun he => hall.1 ⟨A, hBs, he.symm⟩
      simpa [List.find?, hne] using ih hall.2 hBs

theorem State.exists_lookup_loanShr_of_findSharedLoanVal? {Ω : State} (hall : Ω.AllUniqueAbs)
    {ℓ_s : Loan} {w_s : Val} (hf : Ω.findSharedLoanVal? ℓ_s = some w_s) :
    ∃ h, Ω.lookup h = some (.loanShr ℓ_s w_s) := by
  dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ_s) with
  | some w' =>
    rw [henv] at hf; cases hf
    obtain ⟨_, ⟨id, z⟩, _, hEq, hfz, _⟩ := List.findSome?_eq_some_iff.mp henv
    have hm : (id, z) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env := by rw [hEq]; simp
    exact exists_lookup_loanShr_of_lookup_findSharedLoan? (h₀ := .id id)
      ((Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm) hfz
  | none =>
    rw [henv] at hf
    obtain ⟨_, A, _, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
    obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
    have hAm : A ∈ Ω.abs := by rw [hEqA]; simp
    have hzm : z ∈ A.vals := by rw [hEqz]; simp
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hzm
    exact exists_lookup_loanShr_of_lookup_findSharedLoan? (h₀ := .abs A.absId idx)
      (by simp [State.lookup, State.findAbs?_of_mem_allUniqueAbs hall hAm, List.getElem?_eq_getElem hidx])
      hfz

theorem State.SharedLoansBorrowsHaveLoan.of_lookup {Ω : State}
    (hshr : Ω.SharedLoansBorrowsHaveLoan) (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    {h : Hole} {ℓ_s : Loan} {w_s : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.loanShr ℓ_s w_s))
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsLoanShr ℓ :=
  hshr ℓ_s w_s ℓ (State.findSharedLoanVal?_of_lookup_loanShr (hu ℓ_s) hlook (hall.uniqueAbsIn h)) hb

theorem State.sharedLoansBorrowsHaveLoan_of_lookup {Ω : State} (hall : Ω.AllUniqueAbs)
    (hlook_all : ∀ h ℓ_s w_s ℓ, Ω.lookup h = some (.loanShr ℓ_s w_s) →
      w_s.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ) :
    Ω.SharedLoansBorrowsHaveLoan := by
  intro ℓ_s w_s ℓ hf hb
  obtain ⟨h, hlook⟩ := State.exists_lookup_loanShr_of_findSharedLoanVal? hall hf
  exact hlook_all h ℓ_s w_s ℓ hlook hb

theorem State.sharedLoansBorrowsHaveLoan_iff_lookup {Ω : State}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) :
    Ω.SharedLoansBorrowsHaveLoan ↔
      ∀ h ℓ_s w_s ℓ, Ω.lookup h = some (.loanShr ℓ_s w_s) →
        w_s.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ :=
  ⟨fun hshr _ _ _ _ hlook hb => hshr.of_lookup hall hu hlook hb,
   State.sharedLoansBorrowsHaveLoan_of_lookup hall⟩

theorem ProjOutput.val_findSharedLoan?_eq_none {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val} (hproj : ProjOutput Ω τ v A) (ℓ_s : Loan) :
    v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | symbolic _ _ | shared _ _ _ | «mut» _ _ _ => rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ih₀, ih₁]

theorem ProjOutput.abs_findSharedLoan?_containsBorrowShrRes_false {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val} (hproj : ProjOutput Ω τ v A) {ρ : RegionVar} {z w_s : Val}
    {ℓ_s ℓ : Loan} (hz : z ∈ A ρ) (hf : z.findSharedLoan? ℓ_s = some w_s) :
    w_s.containsBorrowShrRes ℓ = Bool.false := by
  induction hproj with
  | symbolic _ _ => cases hz
  | «mut» _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf; simp [Val.findSharedLoan?] at hf
    · cases hz
  | shared _ _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz] at hf
      simp only [Val.findSharedLoan?] at hf
      split at hf
      · cases hf; rfl
      · cases hf
    · cases hz
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁

private theorem ProjOutputList.val_findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {vs : List Val} {A : RegionVar → List Val} (hproj : ProjOutputList Ω τs vs A)
    {v : Val} (hv : v ∈ vs) (ℓ_s : Loan) : v.findSharedLoan? ℓ_s = none := by
  induction hproj with
  | nil => cases hv
  | cons hhd _ _ ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact hhd.val_findSharedLoan?_eq_none ℓ_s
    · exact ih htl

private theorem ProjOutputList.abs_findSharedLoan?_containsBorrowShrRes_false {Ω : State}
    {τs : List Ty} {vs : List Val} {A : RegionVar → List Val}
    (hproj : ProjOutputList Ω τs vs A) {ρ : RegionVar} {z w_s : Val} {ℓ_s ℓ : Loan}
    (hz : z ∈ A ρ) (hf : z.findSharedLoan? ℓ_s = some w_s) :
    w_s.containsBorrowShrRes ℓ = Bool.false := by
  induction hproj with
  | nil => cases hz
  | cons hhd _ _ ih =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact hhd.abs_findSharedLoan?_containsBorrowShrRes_false h₀ hf
    · exact ih h₁

private theorem InitExtern.findSharedLoan?_eq_none {Ω : State} {τ : Ty}
    {A : RegionVar → List Val} (hext : InitExtern Ω τ A) {ρ : RegionVar} {z : Val}
    (hz : z ∈ A ρ) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | symbolic _ => cases hz
  | pair _ _ _ ih₀ ih₁ =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact ih₀ h₀
    · exact ih₁ h₁
  | shared _ _ | «mut» _ _ =>
    dsimp only at hz; split at hz
    · rw [List.mem_singleton.mp hz]; rfl
    · cases hz

private theorem InitExternList.findSharedLoan?_eq_none {Ω : State} {τs : List Ty}
    {A : RegionVar → List Val} (hext : InitExternList Ω τs A) {ρ : RegionVar} {z : Val}
    (hz : z ∈ A ρ) (ℓ_s : Loan) : z.findSharedLoan? ℓ_s = none := by
  induction hext with
  | nil => cases hz
  | cons hhd _ _ ih =>
    rcases List.mem_append.mp hz with h₀ | h₁
    · exact hhd.findSharedLoan?_eq_none h₀ ℓ_s
    · exact ih h₁

theorem InitSym.sharedLoansBorrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    Ω₀.SharedLoansBorrowsHaveLoan := by
  cases hinit with
  | mk =>
    next A_out_params A_in _ _ hext hA_in _ _ hparams _ =>
    intro ℓ_s w_s ℓ hf hb
    dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases henv : (Iris.Std.FiniteMap.toList (M := StateF)
        (fd.initSymState paramVals A_in).env).findSome? (fun (_, v) => v.findSharedLoan? ℓ_s) with
    | some w' =>
      obtain ⟨_, ⟨id, v⟩, _, hEq, hfv, _⟩ := List.findSome?_eq_some_iff.mp henv
      have hm : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF)
          (fd.initSymState paramVals A_in).env := by rw [hEq]; simp
      have hid : (fd.initSymState paramVals A_in) id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm
      dsimp only [FunDecl.initSymState] at hid
      rw [State.pushAbsList_apply] at hid
      by_cases hret : id = .var fd.retVar
      · subst hret; rw [State.set_self] at hid; cases hid; simp [Val.findSharedLoan?] at hfv
      · rw [State.set_ne _ _ hret] at hid
        rcases State.bindBotVars_get_bot_or hid with ⟨τ, rfl⟩ | hbv
        · simp [Val.findSharedLoan?] at hfv
        · rcases State.bindVars_get_mem_or hbv with ⟨x, _, hmem⟩ | hemp
          · dsimp only at hfv
            rw [hparams.val_findSharedLoan?_eq_none (List.of_mem_zip hmem).2 ℓ_s] at hfv
            cases hfv
          · simp [State.empty, State.get?] at hemp
    | none =>
      rw [henv] at hf
      obtain ⟨_, A, _, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
      obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
      have hAm : A ∈ (fd.initSymState paramVals A_in).abs := by rw [hEqA]; simp
      have hzm : z ∈ A.vals := by rw [hEqz]; simp
      rw [FunDecl.initSymState_abs, hA_in, List.mem_map] at hAm
      obtain ⟨⟨aid, ρ⟩, _, rfl⟩ := hAm
      rcases List.mem_append.mp hzm with hext_m | hout_m
      · rw [hext.findSharedLoan?_eq_none hext_m ℓ_s] at hfz; cases hfz
      · rw [hparams.abs_findSharedLoan?_containsBorrowShrRes_false hout_m hfz] at hb; cases hb

theorem InitSym.borrowsHaveLoan {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀)
    (hparams_regs : ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) :
    Ω₀.EnvBorrowsHaveLoan ∧ Ω₀.SharedLoansBorrowsHaveLoan :=
  ⟨hinit.envBorrowsHaveLoan hparams_regs, hinit.sharedLoansBorrowsHaveLoan⟩

/-- Whether `v` contains a `.loanShr _ w` subvalue whose payload `w` has
    `w.containsBorrowShrRes ℓ = Bool.true`. -/
def Val.hasBorInLoanShr (ℓ : Loan) : Val → Bool
  | .loanShr _ w => w.containsBorrowShrRes ℓ
  | .pair a b => a.hasBorInLoanShr ℓ || b.hasBorInLoanShr ℓ
  | .left a _ | .right a _ | .borrowMut _ a => a.hasBorInLoanShr ℓ
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ =>
    Bool.false

/-- Whether some root value in `Ω` (`Ω.env` or `Ω.abs`) has `hasBorInLoanShr ℓ = Bool.true`. -/
def State.AnyBorInLoanShr (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id z, Ω id = some z ∧ z.hasBorInLoanShr ℓ = Bool.true) ∨
  (∃ A ∈ Ω.abs, ∃ z ∈ A.vals, z.hasBorInLoanShr ℓ = Bool.true)

/-- Structural equivalent of `SharedLoansBorrowsHaveLoan` (under `UniqueLoanShr`) quantifying
    over all `.loanShr` subvalues in `Ω` without needing `UniqueLoanShr` at intermediate steps. -/
def State.AllSharedLoansBorrowsHaveLoan (Ω : State) : Prop :=
  ∀ ℓ, Ω.AnyBorInLoanShr ℓ → Ω.containsLoanShr ℓ

theorem Val.containsBorrowShrRes_of_hasBorInLoanShr {v : Val} {ℓ : Loan}
    (h : v.hasBorInLoanShr ℓ = Bool.true) : v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | loanShr _ _ _ => exact h
  | pair _ _ iha ihb =>
    simp only [Val.hasBorInLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
    exact h.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.hasBorInLoanShr, Val.containsBorrowShrRes] using ih h
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases h

theorem State.containsBorrowShrRes_of_anyBorInLoanShr {Ω : State} {ℓ : Loan}
    (h : Ω.AnyBorInLoanShr ℓ) : Ω.containsBorrowShrRes ℓ := by
  rcases h with ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz, hzb⟩
  · exact .inl ⟨id, z, hid, Val.containsBorrowShrRes_of_hasBorInLoanShr hz⟩
  · exact .inr ⟨A, hA, List.any_eq_true.mpr
      ⟨z, hz, Val.containsBorrowShrRes_of_hasBorInLoanShr hzb⟩⟩

private theorem Val.hasBorInLoanShr_of_findSharedLoan? {z w_s : Val} {ℓ_s ℓ : Loan}
    (hf : z.findSharedLoan? ℓ_s = some w_s) (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    z.hasBorInLoanShr ℓ = Bool.true := by
  induction z with
  | loanShr ℓ' u ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases he : ℓ' == ℓ_s
    · simp only [he, ↓reduceIte, Option.some.injEq] at hf; subst hf; exact hb
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hf
      exact Val.containsBorrowShrRes_of_hasBorInLoanShr (ih hf)
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases ha : a.findSharedLoan? ℓ_s with
    | some _ => rw [ha] at hf; cases hf; simp [Val.hasBorInLoanShr, iha ha]
    | none => rw [ha] at hf; simp [Val.hasBorInLoanShr, ihb hf]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem Val.exists_findSharedLoan?_of_hasBorInLoanShr {z : Val} {ℓ : Loan}
    (hz : z.hasBorInLoanShr ℓ = Bool.true) :
    ∃ ℓ_s w_s, (z.countLoanShr ℓ_s ≤ 1 → z.findSharedLoan? ℓ_s = some w_s) ∧
      w_s.containsBorrowShrRes ℓ = Bool.true := by
  induction z with
  | loanShr ℓ₀ w _ =>
    exact ⟨ℓ₀, w, fun _ => by simp [Val.findSharedLoan?], hz⟩
  | pair a b iha ihb =>
    simp only [Val.hasBorInLoanShr, Bool.or_eq_true] at hz
    rcases hz with ha | hb
    · obtain ⟨ℓ_s, w_s, hfa, hbw⟩ := iha ha
      refine ⟨ℓ_s, w_s, fun hle => ?_, hbw⟩
      simp only [Val.countLoanShr] at hle
      simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, hfa (by omega)]
    · obtain ⟨ℓ_s, w_s, hfb, hbw⟩ := ihb hb
      refine ⟨ℓ_s, w_s, fun hle => ?_, hbw⟩
      simp only [Val.countLoanShr] at hle
      have hfb' := hfb (by omega)
      have hbp := Val.countLoanShr_pos_of_findSharedLoan? hfb'
      have ha0 := Val.findSharedLoan?_eq_none_iff.mpr (show a.countLoanShr ℓ_s = 0 by omega)
      simp [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, ha0, hfb']
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    obtain ⟨ℓ_s, w_s, hfa, hbw⟩ := ih hz
    exact ⟨ℓ_s, w_s, fun hle => by
      simpa [Val.findSharedLoan?] using hfa (by simpa [Val.countLoanShr] using hle), hbw⟩
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases hz

theorem State.AllSharedLoansBorrowsHaveLoan.to_sharedLoansBorrowsHaveLoan {Ω : State}
    (hall_shr : Ω.AllSharedLoansBorrowsHaveLoan) : Ω.SharedLoansBorrowsHaveLoan := by
  intro ℓ_s w_s ℓ hf hb
  apply hall_shr ℓ
  dsimp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ_s) with
  | some _ =>
    rw [henv] at hf; cases hf
    obtain ⟨_, ⟨id, z⟩, _, hEq, hfz, _⟩ := List.findSome?_eq_some_iff.mp henv
    have hm : (id, z) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env := by rw [hEq]; simp
    exact .inl ⟨id, z, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hm,
      Val.hasBorInLoanShr_of_findSharedLoan? hfz hb⟩
  | none =>
    rw [henv] at hf
    obtain ⟨_, A, _, hEqA, ha, _⟩ := List.findSome?_eq_some_iff.mp hf
    obtain ⟨_, z, _, hEqz, hfz, _⟩ := List.findSome?_eq_some_iff.mp ha
    exact .inr ⟨A, by rw [hEqA]; simp, z, by rw [hEqz]; simp,
      Val.hasBorInLoanShr_of_findSharedLoan? hfz hb⟩

theorem State.SharedLoansBorrowsHaveLoan.to_all {Ω : State}
    (hu : Ω.UniqueLoanShr) (hshr : Ω.SharedLoansBorrowsHaveLoan) :
    Ω.AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany
  rcases hany with ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hzm, hz⟩
  · obtain ⟨ℓ_s, w_s, hfz, hbw⟩ := Val.exists_findSharedLoan?_of_hasBorInLoanShr hz
    have hfind := (State.findSharedLoanVal?_eq_some_iff (hu ℓ_s)).mpr
      (.inl ⟨id, z, hid, hfz ((hu ℓ_s).1 id z hid)⟩)
    exact hshr ℓ_s w_s ℓ hfind hbw
  · obtain ⟨ℓ_s, w_s, hfz, hbw⟩ := Val.exists_findSharedLoan?_of_hasBorInLoanShr hz
    have hz_le : z.countLoanShr ℓ_s ≤ 1 := by
      have h1 := list_le_sum_of_mem (List.mem_map_of_mem (f := Val.countLoanShr ℓ_s) hzm)
      have h2 := list_le_sum_of_mem
        (List.mem_map_of_mem (f := fun B => listSumCnt (Val.countLoanShr ℓ_s) B.vals) hA)
      have h3 := (hu ℓ_s).2.2.1; dsimp only [absSumCnt, listSumCnt] at h2 h3; omega
    have hfind := (State.findSharedLoanVal?_eq_some_iff (hu ℓ_s)).mpr
      (.inr ⟨A, hA, z, hzm, hfz hz_le⟩)
    exact hshr ℓ_s w_s ℓ hfind hbw

theorem State.anyBorInLoanShr_of_lookup_hasBorInLoanShr {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hb : v.hasBorInLoanShr ℓ = Bool.true) :
    Ω.AnyBorInLoanShr ℓ := by
  induction h generalizing v with
  | id id => exact .inl ⟨id, v, hlook, hb⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      exact .inr ⟨A, List.mem_of_find?_eq_some hA, v, List.mem_of_getElem? hlook, hb⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hp (by simp [Val.hasBorInLoanShr, hb])
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hp (by simp [Val.hasBorInLoanShr, hb])
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hp hb
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; exact ih hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook
      exact ih hp (Val.containsBorrowShrRes_of_hasBorInLoanShr hb)

theorem State.anyBorInLoanShr_of_lookup_loanShr {Ω : State} {h : Hole} {ℓ_s ℓ : Loan} {w_s : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ_s w_s))
    (hb : w_s.containsBorrowShrRes ℓ = Bool.true) :
    Ω.AnyBorInLoanShr ℓ :=
  State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hb

theorem State.anyBorInLoanShr_of_lookup_insideSharedValue {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hin : h.insideSharedValue = Bool.true) (hlook : Ω.lookup h = some v)
    (hb : v.containsBorrowShrRes ℓ = Bool.true) :
    Ω.AnyBorInLoanShr ℓ := by
  induction h generalizing v with
  | id _ | abs _ _ => simp [Hole.insideSharedValue] at hin
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, Hole.insideSharedValue, ValStep.isShared,
      Bool.false_or, Bool.true_or] at hin hlook
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hin hp (by simp [Val.containsBorrowShrRes, hb])
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; exact ih hin hp (by simp [Val.containsBorrowShrRes, hb])
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hin hp hb
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; exact ih hin hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; exact ih hin hp hb
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook
      exact State.anyBorInLoanShr_of_lookup_loanShr hp hb

theorem State.anyBorInLoanShr_of_hole_update_imp {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hany' : Ω'.AnyBorInLoanShr ℓ) :
    Ω.AnyBorInLoanShr ℓ ∨ w.hasBorInLoanShr ℓ = Bool.true ∨
      (h.insideSharedValue = Bool.true ∧ w.containsBorrowShrRes ℓ = Bool.true) := by
  induction h generalizing u w Ω' with
  | id id₀ =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    rcases hany' with ⟨id, z, hg, hz⟩ | hB
    · by_cases he : id = id₀
      · subst he; rw [State.set_self] at hg; cases hg; exact .inr (.inl hz)
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, z, hg, hz⟩)
    · exact .inl (.inr hB)
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      simp only [hA] at hlook hupd
      split at hupd <;> try contradiction
      injection hupd with hΩ; subst hΩ
      rcases hany' with hE | ⟨B', hB', z', hz', hzb⟩
      · exact .inl (.inl hE)
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == absId) = Bool.true
        · simp only [he, ↓reduceIte] at hz'
          rcases List.mem_or_eq_of_mem_set hz' with hm | rfl
          · exact .inl (.inr ⟨A, List.mem_of_find?_eq_some hA, z', hm, hzb⟩)
          · exact .inr (.inl hzb)
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
          exact .inl (.inr ⟨B, hB, z', hz', hzb⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      rcases ih hp hupd hany' with h₀_any | hw_pair | hshr_pair
      · exact .inl h₀_any
      · simp only [Val.hasBorInLoanShr, Bool.or_eq_true] at hw_pair
        rcases hw_pair with hwa | hwb
        · exact .inr (.inl hwa)
        · exact .inl (State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hp
            (by simp [Val.hasBorInLoanShr, hwb]))
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hshr_pair
        rcases hshr_pair with ⟨hin, hwa | hwb⟩
        · exact .inr (.inr ⟨by simpa [Hole.insideSharedValue, ValStep.isShared] using hin, hwa⟩)
        · exact .inl (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hp
            (by simp [Val.containsBorrowShrRes, hwb]))
    · split at hlook <;> try contradiction
      rename_i a b hp; cases hlook; simp only [hp] at hupd
      rcases ih hp hupd hany' with h₀_any | hw_pair | hshr_pair
      · exact .inl h₀_any
      · simp only [Val.hasBorInLoanShr, Bool.or_eq_true] at hw_pair
        rcases hw_pair with hwa | hwb
        · exact .inl (State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hp
            (by simp [Val.hasBorInLoanShr, hwa]))
        · exact .inr (.inl hwb)
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hshr_pair
        rcases hshr_pair with ⟨hin, hwa | hwb⟩
        · exact .inl (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hp
            (by simp [Val.containsBorrowShrRes, hwa]))
        · exact .inr (.inr ⟨by simpa [Hole.insideSharedValue, ValStep.isShared] using hin, hwb⟩)
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; simp only [hp] at hupd
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.hasBorInLoanShr,
        Val.containsBorrowShrRes] using ih hp hupd hany'
    · split at hlook <;> try contradiction
      rename_i a τ hp; cases hlook; simp only [hp] at hupd
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.hasBorInLoanShr,
        Val.containsBorrowShrRes] using ih hp hupd hany'
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; simp only [hp] at hupd
      simpa [Hole.insideSharedValue, ValStep.isShared, Val.hasBorInLoanShr,
        Val.containsBorrowShrRes] using ih hp hupd hany'
    · split at hlook <;> try contradiction
      rename_i ℓ' a hp; cases hlook; simp only [hp] at hupd
      rcases ih hp hupd hany' with h₀_any | hw | ⟨_, hw⟩
      · exact .inl h₀_any
      · exact .inr (.inr ⟨by simp [Hole.insideSharedValue, ValStep.isShared], hw⟩)
      · exact .inr (.inr ⟨by simp [Hole.insideSharedValue, ValStep.isShared], hw⟩)

theorem State.allSharedLoansBorrowsHaveLoan_of_hole_update {Ω Ω' : State} {h : Hole} {u w : Val}
    (hshr : Ω.AllSharedLoansBorrowsHaveLoan) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hsrc : ∀ ℓ, (w.hasBorInLoanShr ℓ = Bool.true ∨
        (h.insideSharedValue = Bool.true ∧ w.containsBorrowShrRes ℓ = Bool.true)) →
      Ω.containsLoanShr ℓ)
    (hkeep : ∀ ℓ, Ω'.containsBorrowShrRes ℓ →
      u.treeSum (fLoanShr ℓ) ≤ w.treeSum (fLoanShr ℓ)) :
    Ω'.AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany'
  have hbsr' := State.containsBorrowShrRes_of_anyBorInLoanShr hany'
  have hls_Ω : Ω.containsLoanShr ℓ := by
    rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany' with h₀ | hw | hsw
    · exact hshr ℓ h₀
    · exact hsrc ℓ (.inl hw)
    · exact hsrc ℓ (.inr hsw)
  exact State.containsLoanShr_of_hole_update hlook hupd huniq (hkeep ℓ hbsr') hls_Ω

theorem State.allSharedLoansBorrowsHaveLoan_set_of_none {Ω : State} {id₀ : Ident} {w : Val}
    (hshr : Ω.AllSharedLoansBorrowsHaveLoan) (hnone : Ω id₀ = none)
    (hw : ∀ ℓ, w.hasBorInLoanShr ℓ = Bool.true → Ω.containsLoanShr ℓ) :
    (Ω.set id₀ w).AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany'
  have hls : Ω.containsLoanShr ℓ := by
    rcases hany' with ⟨id, z, hg, hz⟩ | hB
    · by_cases he : id = id₀
      · subst he; rw [State.set_self] at hg; cases hg; exact hw ℓ hz
      · rw [State.set_ne _ _ he] at hg; exact hshr ℓ (.inl ⟨id, z, hg, hz⟩)
    · exact hshr ℓ (.inr hB)
  rcases hls with ⟨id', v', hg, hc⟩ | hA
  · have hne : id' ≠ id₀ := fun he => by subst he; rw [hnone] at hg; cases hg
    exact .inl ⟨id', v', by rwa [State.set_ne _ _ hne], hc⟩
  · exact .inr hA

theorem State.containsLoanShr_of_hole_relocate {Ω Ω₁ : State} {h : Hole}
    {v w_hole w_new : Val} {u : Unnamed} {ℓ : Loan}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h w_hole = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
    (hwh_ls : w_hole.countLoanShr ℓ = 0)
    (hwn_ls : v.countLoanShr ℓ ≤ w_new.countLoanShr ℓ)
    (hls_Ω : Ω.containsLoanShr ℓ) :
    (Ω₁.set (.unnamed u) w_new).containsLoanShr ℓ := by
  obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
    (state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
  have hnone₀ : Ω (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  rcases hls_Ω with ⟨id', u', hg', hc'⟩ | ⟨A, hA, hc'⟩
  · have hp' := Val.containsLoanShr_iff_countLoanShr_pos.mp hc'
    by_cases he₀ : id' = id₀
    · subst he₀; rw [hid₀] at hg'; cases hg'
      by_cases hn : 1 ≤ v_new.countLoanShr ℓ
      · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hid₀; cases hid₀
        exact .inl ⟨id', v_new, by rw [State.set_ne _ _ hne_u, hset, State.set_self],
          Val.containsLoanShr_iff_countLoanShr_pos.mpr hn⟩
      · exact .inl ⟨.unnamed u, w_new, State.set_self ..,
          Val.containsLoanShr_iff_countLoanShr_pos.mpr (by omega)⟩
    · have hne_u : id' ≠ .unnamed u := fun hc => by subst hc; rw [hnone₀] at hg'; cases hg'
      exact .inl ⟨id', u', by rw [State.set_ne _ _ hne_u, hset, State.set_ne _ _ he₀, hg'], hc'⟩
  · exact .inr ⟨A, by simpa [State.update_abs_eq_of_not_insideAbs hnotInAbs hupd] using hA, hc'⟩

private theorem State.allSharedLoansBorrowsHaveLoan_of_reorg {m : SymMode} {Ω Ω' : State}
    {k e : HLLC.Expr}
    (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.AllSharedLoansBorrowsHaveLoan)
    (hreorg : ReorgHLLCM m Ω Ω' k e) :
    Ω'.AllSharedLoansBorrowsHaveLoan := by
  induction hreorg with
  | none => exact hshr
  | seq h₁ _ ih₁ ih₂ => exact ih₂ (h₁.preserves_envBorrowsHaveLoan hno) (ih₁ hno hshr)
  | @endMutBorrow Ω Ω₁ Ω' h_loan h_borrow ℓ τ v k hloan hbor _ hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan; rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try simp [Val.lookup] at hln
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hln)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hshr₁ : Ω₁.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
        (fun ℓ' _ => by
          simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr₁ hlook_loan₁ hupd₂
      (huniq.of_update hupd₁) (fun ℓ' hs => ?_) (fun _ _ => by simp [Val.treeSum, fLoanShr])
    have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
      rcases hs with hw | ⟨_, hw⟩
      · exact Val.containsBorrowShrRes_of_hasBorInLoanShr hw
      · exact hw
    exact State.containsLoanShr_of_hole_update hbor hupd₁
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
      (State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hbor
        (by simpa [Val.containsBorrowShrRes] using hbv) hno)
  | endSharedReservedBorrow hlook hv _ hnotInAbs _ hupd =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd
      (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun _ _ => by rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.treeSum, fLoanShr])
  | @endSharedLoan Ω Ω' h ℓ v k hlook hnoBor hupd _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => ?_) (fun ℓ' hbsr' => ?_)
    · have hbv : v.containsBorrowShrRes ℓ' = Bool.true :=
        hs.elim Val.containsBorrowShrRes_of_hasBorInLoanShr And.right
      exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_loanShr hlook hbv)
    · have hne : ℓ' ≠ ℓ := by
        rintro rfl; apply hnoBor
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
      simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω'₀ h_loan h_borrow ℓ τ τ_b v _
      hloan hbor hloanNotAbs hborNotAbs hvalid _ hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ _ =>
    have hdisj : h_borrow.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
        · have hbr := hbor; rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
          cases δ <;> try simp [Val.lookup] at hbr
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hbr)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hshr₃ : Ω₃.AllSharedLoansBorrowsHaveLoan :=
      State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
        (fun ℓ' hs => by
          have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
            rcases hs with hw | ⟨_, hw⟩
            · exact Val.containsBorrowShrRes_of_hasBorInLoanShr (by simpa [Val.hasBorInLoanShr] using hw)
            · simpa [Val.containsBorrowShrRes] using hw
          exact State.containsLoanShr_of_lookup_borrowShrRes hloanNotAbs hloan
            (by simpa [Val.containsBorrowShrRes] using hbv) hno)
        (fun _ _ => by simp [Val.treeSum, fLoanShr])
    have hlook_loan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) := by
      rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr₃ hlook_loan₃ hupd₂
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun ℓ' hbsr' => ?_)
    have hne : ℓ' ≠ ℓ := by
      rintro rfl
      obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj.symm hclear₂
        ((State.update_idem hclear₁ _).trans hupd₁)
      have hm_end : Ω_mid.update h_loan (.loanMut ℓ' τ) = some Ω'₀ := (State.update_idem hm₂ _).trans hupd₂
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ') := by
        rcases State.AnyValTree.of_update hm_end hbsr' with hmid | hmut
        · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
          · exact h₂
          · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
            exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) hbor_tree
        · simp [Val.treeSum, fBorShrRes] at hmut
      have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ') ≤ u.treeSum (fLoanAny ℓ') := by
        intro u; induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
      apply hnoLoan; rw [State.containsLoan_iff_anyValTree]
      rcases h₂ with ⟨i, u, hi, hp⟩ | ⟨B, hB, u, hu, hp⟩
      · exact .inl ⟨i, u, hi, Nat.le_trans hp (hle u)⟩
      · exact .inr ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩
    simp [Val.treeSum, fLoanShr, beq_false_of_ne hne,
      Val.treeSum_fLoanShr_eq_zero_of_canEndMutBor hvalid ℓ']
  | expandPair _ hlook _ _ _ hupd huniq =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | @endAbstraction Ω₀ Ω'₀ A _ _ _ _ _ hA hrel _ huniq =>
    intro ℓ' hany'
    have hany₀ : Ω₀.AnyBorInLoanShr ℓ' := by
      rcases hany' with ⟨id, w, hid, hwb⟩ | ⟨B, hB, z, hzm, hzb⟩
      · rcases hrel.get?_cases hid with hrem | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, _, rfl⟩
        · exact .inl ⟨id, w, hrem, hwb⟩
        · simp [Val.hasBorInLoanShr] at hwb
        · simp [Val.hasBorInLoanShr] at hwb
      · rw [hrel.abs_eq] at hB
        exact .inr ⟨B, (List.mem_filter.mp hB).1, z, hzm, hzb⟩
    refine hrel.to_containsLoanShr ?_
    rcases hshr ℓ' hany₀ with ⟨id', v', hg, hc⟩ | ⟨B, hB, hc⟩
    · exact .inl ⟨id', v', hg, hc⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
        rcases hc with ⟨z, hz, hzc⟩
        rw [hrel.vals_no_loanShr hz ℓ'] at hzc; cases hzc
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc⟩

theorem ReorgHLLCM.preserves_sharedLoansBorrowsHaveLoan {m : SymMode} {Ω Ω' : State}
    {k e : HLLC.Expr}
    (hu : Ω.UniqueLoanShr) (hno : Ω.EnvBorrowsHaveLoan)
    (hshr : Ω.SharedLoansBorrowsHaveLoan) (hreorg : ReorgHLLCM m Ω Ω' k e) :
    Ω'.SharedLoansBorrowsHaveLoan :=
  (State.allSharedLoansBorrowsHaveLoan_of_reorg hno (hshr.to_all hu) hreorg).to_sharedLoansBorrowsHaveLoan

theorem ReorgHLLCM.preserves_borrowsHaveLoan {m : SymMode} {Ω Ω' : State}
    {k e : HLLC.Expr}
    (hu : Ω.UniqueLoanShr) (hno : Ω.EnvBorrowsHaveLoan)
    (hshr : Ω.SharedLoansBorrowsHaveLoan) (hreorg : ReorgHLLCM m Ω Ω' k e) :
    Ω'.EnvBorrowsHaveLoan ∧ Ω'.SharedLoansBorrowsHaveLoan :=
  ⟨hreorg.preserves_envBorrowsHaveLoan hno,
   hreorg.preserves_sharedLoansBorrowsHaveLoan hu hno hshr⟩

private theorem ToAbs.hasBorInLoanShr_imp {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) {A : RegionAbs} {z : Val} {ℓ : Loan}
    (hA : A ∈ As) (hz : z ∈ A.vals) (hzb : z.hasBorInLoanShr ℓ = Bool.true) :
    v.hasBorInLoanShr ℓ = Bool.true := by
  induction hto generalizing A z with
  | empty _ => cases hA
  | plain _ _ hpl =>
    rw [List.mem_singleton.mp hA] at hz
    rw [List.mem_singleton.mp hz] at hzb
    have hnb : ∀ u : Val, u.isPlainVal = Bool.true → u.hasBorInLoanShr ℓ = Bool.false := by
      intro u hu; induction u <;> simp_all [Val.isPlainVal, Val.hasBorInLoanShr]
    rw [hnb _ hpl] at hzb; cases hzb
  | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ =>
    rw [List.mem_singleton.mp hA] at hz
    rw [List.mem_singleton.mp hz] at hzb
    simp [Val.hasBorInLoanShr] at hzb
  | sharedLoan _ _ _ _ =>
    rw [List.mem_singleton.mp hA] at hz
    rw [List.mem_singleton.mp hz] at hzb
    exact hzb
  | sumLeft _ ih | sumRight _ ih => exact ih hA hz hzb
  | pair _ _ _ iha ihb =>
    rcases List.mem_append.mp hA with ha | hb
    · simp [Val.hasBorInLoanShr, iha ha hz hzb]
    · simp [Val.hasBorInLoanShr, ihb hb hz hzb]
  | mutBorrow _ _ _ _ _ _ _ ih =>
    rw [List.mem_singleton.mp hA] at hz
    rcases List.mem_cons.mp hz with rfl | hflat
    · simp [Val.hasBorInLoanShr] at hzb
    · obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hflat
      exact ih hB hzB hzb

private theorem MergeAbs.mem_vals_imp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    {z : Val} (hz : z ∈ A.vals) : z ∈ A₀.vals ∨ z ∈ A₁.vals := by
  induction hm with
  | union => exact List.mem_append.mp hz
  | mutCancel h₀ h₁ _ ih =>
    rcases ih hz with hm₀ | hm₁
    · rw [h₀]
      rcases List.mem_append.mp hm₀ with hp | hs
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact .inl (List.mem_append_right _ hs)
    · rw [h₁]
      rcases List.mem_append.mp hm₁ with hp | hs
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact .inr (List.mem_append_right _ hs)
  | sharedCancel _ h₁ _ ih =>
    rcases ih hz with hm₀ | hm₁
    · exact .inl hm₀
    · rw [h₁]
      rcases List.mem_append.mp hm₁ with hp | hs
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact .inr (List.mem_append_right _ hs)

private theorem State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals {Ω : State} {A : RegionAbs}
    {vals' : List Val} (hshr : Ω.AllSharedLoansBorrowsHaveLoan)
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hvals_bor : ∀ z' ∈ vals', ∀ ℓ, z'.hasBorInLoanShr ℓ = Bool.true →
      ∃ z ∈ A.vals, z.hasBorInLoanShr ℓ = Bool.true)
    (hle : ∀ ℓ, A.containsLoanShr ℓ = Bool.true → List.any vals' (·.containsLoanShr ℓ) = Bool.true) :
    (Ω.updateAbsVals A.absId vals').AllSharedLoansBorrowsHaveLoan := by
  intro ℓ hany'
  have hany₀ : Ω.AnyBorInLoanShr ℓ := by
    rcases hany' with ⟨id, z, hg, hz⟩ | ⟨B', hB', z', hz', hzb'⟩
    · exact .inl ⟨id, z, by simpa [State.updateAbsVals, State.get?] using hg, hz⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte] at hz'
        obtain ⟨z, hz, hzb⟩ := hvals_bor z' hz' ℓ hzb'
        exact .inr ⟨A, List.mem_of_find?_eq_some hA, z, hz, hzb⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
        exact .inr ⟨B, hB, z', hz', hzb'⟩
  rcases hshr ℓ hany₀ with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
  · exact .inl ⟨id', v', by simpa [State.updateAbsVals, State.get?] using hg', hc'⟩
  · by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
      exact .inr ⟨{ B with vals := vals' },
        List.mem_map.mpr ⟨B, hB, by simp⟩, by simpa [RegionAbs.containsLoanShr] using hle ℓ hc'⟩
    · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, hc'⟩

private theorem RewriteBorrowShr.anyBorInLoanShr_imp {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) (hany : Ω₁.AnyBorInLoanShr ℓ) :
    ℓ = ℓ₁ ∨ Ω₀.AnyBorInLoanShr ℓ := by
  induction hrew with
  | refl => exact .inr hany
  | step _ hlook hupd _ ih =>
    rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany with h₀ | hw | ⟨_, hw⟩
    · exact ih h₀
    · simp [Val.hasBorInLoanShr] at hw
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw; exact .inl hw

private theorem RewriteBorrowShrRes.anyBorInLoanShr_imp {ℓ₀ ℓ₁ ℓ : Loan} {Ω₀ Ω₁ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) (hany : Ω₁.AnyBorInLoanShr ℓ) :
    ℓ = ℓ₁ ∨ Ω₀.AnyBorInLoanShr ℓ := by
  induction hrew with
  | refl => exact .inr hany
  | stepShr _ hlook hupd _ ih | stepRes _ hlook hupd _ ih =>
    rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany with h₀ | hw | ⟨_, hw⟩
    · exact ih h₀
    · simp [Val.hasBorInLoanShr] at hw
    · simp only [Val.containsBorrowShrRes, beq_iff_eq] at hw; exact .inl hw

private theorem RewriteBorrowShrList.anyBorInLoanShr_imp {splits : List (Loan × Loan)} {ℓ : Loan}
    {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁) (hany : Ω₁.AnyBorInLoanShr ℓ) :
    (∃ p ∈ splits, ℓ = p.2) ∨ Ω₀.AnyBorInLoanShr ℓ := by
  induction hrew with
  | nil => exact .inr hany
  | cons hs _ ih =>
    rcases ih hany with ⟨p, hp, rfl⟩ | h_mid
    · exact .inl ⟨p, .tail _ hp, rfl⟩
    · rcases hs.anyBorInLoanShr_imp h_mid with rfl | h₀
      · exact .inl ⟨_, .head _, rfl⟩
      · exact .inr h₀

private theorem State.allSharedLoansBorrowsHaveLoan_of_reborrowShared
    {Ω_l Ω₁ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ_h ℓ_a : Loan}
    {v v_keep v_fresh v_h v_a : Val} {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar} {τ_b : Ty}
    (hshr : Ω_l.AllSharedLoansBorrowsHaveLoan)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn Ω_l) (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hupd : Ω_l.update h_loan (.loanShr ℓ_h v_h) = some Ω₁)
    (hsym : (ℓ_h = ℓ₀ ∧ v_h = v_keep ∧ ℓ_a = ℓ₁ ∧ v_a = v_fresh) ∨
            (ℓ_h = ℓ₁ ∧ v_h = v_fresh ∧ ℓ_a = ℓ₀ ∧ v_a = v_keep))
    (hrew_any : ∀ {ℓ}, Ω₃.AnyBorInLoanShr ℓ →
      ℓ = ℓ₁ ∨ (∃ p ∈ splits, ℓ = p.2) ∨ Ω₁.AnyBorInLoanShr ℓ)
    (hrew_ls : ∀ ℓ, Ω₁.containsLoanShr ℓ → Ω₃.containsLoanShr ℓ) :
    (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a])).AllSharedLoansBorrowsHaveLoan := by
  have hpush : ∀ {ℓ'}, (Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ') →
      (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a])).containsLoanShr ℓ' := by
    rintro ℓ' (hls₁ | hpos)
    · rcases hrew_ls ℓ' hls₁ with hE | ⟨B, hB, hc⟩
      · exact .inl hE
      · exact .inr ⟨B, List.mem_append_left _ hB, hc⟩
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), List.any_eq_true.mpr
        ⟨.loanShr ℓ_a v_a, .tail _ (.head _), Val.containsLoanShr_iff_countLoanShr_pos.mpr hpos⟩⟩
  have hsum : ∀ ℓ', (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' =
      (Val.loanShr ℓ₀ v).countLoanShr ℓ' + (if ℓ' == ℓ₁ then 1 else 0) + (splits.map Prod.snd).count ℓ' := by
    intro ℓ'; have hc := sharedReborrowVal_countLoanShr hpart ℓ'
    rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp only [Val.countLoanShr] at hc ⊢ <;> omega
  have hfrom_sum : ∀ ℓ', 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ' + (Val.loanShr ℓ_a v_a).countLoanShr ℓ' →
      Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ_a v_a).countLoanShr ℓ' := by
    intro ℓ' hle
    by_cases h1 : 1 ≤ (Val.loanShr ℓ_h v_h).countLoanShr ℓ'
    · left
      have hts : ∀ z : Val, z.treeSum (fLoanShr ℓ') = z.countLoanShr ℓ' := fun z => by
        induction z <;> simp_all [Val.treeSum, fLoanShr, Val.countLoanShr]
      exact (State.containsLoanShr_iff_anyValTree _ _).mpr (State.AnyValTree.of_lookup
        (State.lookup_of_update hupd) (by rw [hts]; exact h1))
    · right; omega
  have hfrom_Ωl : ∀ {ℓ'}, Ω_l.containsLoanShr ℓ' →
      (Ω₃.pushAbs (RegionAbs.mk absId regions [.borrowShr ℓ_h τ_b, .loanShr ℓ_a v_a])).containsLoanShr ℓ' := by
    intro ℓ' hls_Ω
    obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
    have hsplit : Ω₁.containsLoanShr ℓ' ∨ 1 ≤ (Val.loanShr ℓ₀ v).countLoanShr ℓ' := by
      cases hin : h_loan.insideAbs with
      | false =>
        obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ := hf hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · by_cases he : id'' = id₀
          · subst he; rw [hid₀] at hg''; cases hg''
            have hup := Val.containsLoanShr_iff_countLoanShr_pos.mp hc''
            by_cases hvn : 1 ≤ v_new.countLoanShr ℓ'
            · left; exact .inl ⟨id'', v_new, by rw [hset, State.set_self],
                Val.containsLoanShr_iff_countLoanShr_pos.mpr hvn⟩
            · right; omega
          · left; exact .inl ⟨id'', u'', by rw [hset, State.set_ne _ _ he, hg''], hc''⟩
        · left; exact .inr ⟨B, by simpa [State.update_abs_eq_of_not_insideAbs hin hupd] using hB, hc''⟩
      | true =>
        obtain ⟨henv, _, hbal⟩ := ht hin
        rcases hls_Ω with ⟨id'', u'', hg'', hc''⟩ | ⟨B, hB, hc''⟩
        · left; exact .inl ⟨id'', u'', by simpa [State.get?, henv] using hg'', hc''⟩
        · obtain ⟨u'', hu'', huc⟩ := List.any_eq_true.mp hc''
          have hu_pos := Val.containsLoanShr_iff_countLoanShr_pos.mp huc
          have hpos : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω_l.abs :=
            Nat.le_trans hu_pos (Nat.le_trans (list_le_sum_of_mem (List.mem_map_of_mem hu''))
              (list_le_sum_of_mem (List.mem_map_of_mem hB)))
          by_cases hpa : 1 ≤ absSumCnt (Val.countLoanShr ℓ') Ω₁.abs
          · left; right; exact Classical.byContradiction fun hnone => by
              have hzero : absSumCnt (Val.countLoanShr ℓ') Ω₁.abs = 0 := by
                simp only [absSumCnt]; rw [list_sum_eq_zero_iff]
                intro x hx; obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hx
                simp only [listSumCnt]; rw [list_sum_eq_zero_iff]
                intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
                apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
                cases hc : z.containsLoanShr ℓ' with
                | false => rfl
                | true => exact False.elim (hnone ⟨B', hB', List.any_eq_true.mpr ⟨z, hz, hc⟩⟩)
              omega
          · right; omega
    rcases hsplit with hls₁ | hpos₀
    · exact hpush (.inl hls₁)
    · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; omega))
  intro ℓ' hany_push
  have hany₃_or_va : Ω₃.AnyBorInLoanShr ℓ' ∨ v_a.containsBorrowShrRes ℓ' = Bool.true := by
    rcases hany_push with hE | ⟨B, hB, z, hz, hzb⟩
    · exact .inl (.inl hE)
    · rcases List.mem_append.mp hB with hB₃ | hnew
      · exact .inl (.inr ⟨B, hB₃, z, hz, hzb⟩)
      · rw [List.mem_singleton.mp hnew] at hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · simp [Val.hasBorInLoanShr] at hzb
        · rw [List.mem_singleton.mp hz'] at hzb
          exact .inr hzb
  rcases hany₃_or_va with hany₃ | hva_bor
  · rcases hrew_any hany₃ with rfl | ⟨p, hp, rfl⟩ | hany₁
    · exact hpush (hfrom_sum ℓ' (by have := hsum ℓ'; simp at this; omega))
    · have hpos : 0 < (splits.map Prod.snd).count p.2 :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact hpush (hfrom_sum p.2 (by have := hsum p.2; omega))
    · have hany_l : Ω_l.AnyBorInLoanShr ℓ' := by
        rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd hany₁ with h₀ | hvh | ⟨_, hvh⟩
        · exact h₀
        · have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
            rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
            · exact (hpart.containsBorrowShrRes_imp ℓ').1 hvh
            · exact (hpart.containsBorrowShrRes_imp ℓ').2 hvh
          exact State.anyBorInLoanShr_of_lookup_loanShr hlook hbv
        · have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
            rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
            · exact (hpart.containsBorrowShrRes_imp ℓ').1 hvh
            · exact (hpart.containsBorrowShrRes_imp ℓ').2 hvh
          exact State.anyBorInLoanShr_of_lookup_loanShr hlook hbv
      exact hfrom_Ωl (hshr ℓ' hany_l)
  · have hbv : v.containsBorrowShrRes ℓ' = Bool.true := by
      rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact (hpart.containsBorrowShrRes_imp ℓ').2 hva_bor
      · exact (hpart.containsBorrowShrRes_imp ℓ').1 hva_bor
    exact hfrom_Ωl (hshr ℓ' (State.anyBorInLoanShr_of_lookup_loanShr hlook hbv))

private theorem State.allSharedLoansBorrowsHaveLoan_of_stateRel {Ω_l Ω_r : State}
    {k_r k_l : HLLC.Expr}
    (hno : Ω_l.EnvBorrowsHaveLoan) (hshr : Ω_l.AllSharedLoansBorrowsHaveLoan)
    (hrel : StateRelHLLC Ω_l Ω_r k_r k_l) :
    Ω_r.AllSharedLoansBorrowsHaveLoan := by
  induction hrel with
  | refl => exact hshr
  | trans h₀₁ _ ih₁ ih₂ => exact ih₂ (h₀₁.preserves_envBorrowsHaveLoan hno) (ih₁ hno hshr)
  | toSymbolic hlook hplain _ hupd _ _ _ huniq =>
    have hno_pl : ∀ z : Val, z.isPlainVal = Bool.true → ∀ ℓ, z.treeSum (fLoanShr ℓ) = 0 := by
      intro z hz ℓ; induction z <;> simp_all [Val.isPlainVal, Val.treeSum, fLoanShr]
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun ℓ' _ => by simp [hno_pl _ hplain ℓ', Val.treeSum, fLoanShr])
  | @moveValue Ω_l₀ Ω₁ h v u _ _ _ hlook _ _ hnotInAbs hupd hfresh _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l₀.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, z, hg, hz⟩ | hB
      · by_cases he : id = .unnamed u
        · subst he; rw [State.set_self] at hg; cases hg
          exact State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hz
        · rw [State.set_ne _ _ he] at hg
          rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, z, hg, hz⟩) with
              h₀ | hw | ⟨_, hw⟩
          · exact h₀
          · simp [Val.hasBorInLoanShr] at hw
          · simp [Val.containsBorrowShrRes] at hw
      · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inr hB) with
            h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp [Val.containsBorrowShrRes] at hw
    exact State.containsLoanShr_of_hole_relocate hnotInAbs hlook hupd hfresh rfl (Nat.le_refl _)
      (hshr ℓ hany_l)
  | @toAbs Ω_l u v As _ _ hlook htoAbs _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, z, hg, hz⟩ | ⟨B, hB, z, hzm, hzb⟩
      · simp only [State.pushAbsList_apply, State.erase_apply] at hg
        split at hg <;> try contradiction
        exact .inl ⟨id, z, hg, hz⟩
      · rcases List.mem_append.mp hB with hB_old | hB_new
        · exact .inr ⟨B, hB_old, z, hzm, hzb⟩
        · exact .inl ⟨.unnamed u, v, hlook, htoAbs.toToAbs.hasBorInLoanShr_imp hB_new hzm hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [hlook] at hg'; cases hg'
        obtain ⟨A, hA, hcA⟩ := htoAbs.toToAbs.containsLoanShr hc'
        exact .inr ⟨A, List.mem_append_right _ hA, hcA⟩
      · exact .inl ⟨id', v', by simp [State.pushAbsList_apply, State.erase_apply,
          beq_false_of_ne heq, hg'], hc'⟩
    · exact .inr ⟨B, List.mem_append_left _ hB, hc'⟩
  | @mergeAbs Ω_l A₀ A₁ A _ _ hA₀ hA₁ _ hm huniq₀ huniq₁ _ _ _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hrem | rfl
        · simp only [State.removeAbs, List.mem_filter] at hrem
          exact .inr ⟨B, hrem.1.1, z, hzm, hzb⟩
        · rcases hm.toMergeAbs.mem_vals_imp hzm with hz₀ | hz₁
          · exact .inr ⟨A₀, List.mem_of_find?_eq_some hA₀, z, hz₀, hzb⟩
          · exact .inr ⟨A₁, List.mem_of_find?_eq_some hA₁, z, hz₁, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases h₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA₀ huniq₀ hB h₀; subst hBA
        obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
        obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inl ⟨z, hz, hzc⟩)
        exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
          List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
      · by_cases h₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA := eq_of_find?_of_countP_le_one hA₁ huniq₁ hB h₁; subst hBA
          obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc'
          obtain ⟨z', hz', hzc'⟩ := hm.toMergeAbs.containsLoanShr_mpr (.inr ⟨z, hz, hzc⟩)
          exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _),
            List.any_eq_true.mpr ⟨z', hz', hzc'⟩⟩
        · exact .inr ⟨B, List.mem_append_left _ (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr h₀]⟩,
              by simp [bne, Bool.eq_false_iff.mpr h₁]⟩), hc'⟩
  | @clearAbs Ω_l A _ hA hempty huniq =>
    intro ℓ hany_r
    have hany_l : Ω_l.AnyBorInLoanShr ℓ := by
      rcases hany_r with hE | ⟨B, hB, z, hzm, hzb⟩
      · exact .inl hE
      · exact .inr ⟨B, (List.mem_filter.mp hB).1, z, hzm, hzb⟩
    rcases hshr ℓ hany_l with ⟨id', v', hg', hc'⟩ | ⟨B, hB, hc'⟩
    · exact .inl ⟨id', v', hg', hc'⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA huniq hB he; subst hBA
        simp [RegionAbs.containsLoanShr, hempty] at hc'
      · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, hc'⟩
  | @freshMutLoan Ω_l₀ Ω₁ h v ℓ₀ τ u _ _ hlook _ hupd hfreshAnon _ _ _ hnotInAbs _ _ =>
    intro ℓ hany_r
    have hany_l : Ω_l₀.AnyBorInLoanShr ℓ := by
      rcases hany_r with ⟨id, z, hg, hz⟩ | hB
      · by_cases he : id = .unnamed u
        · subst he; rw [State.set_self] at hg; cases hg
          exact State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hz
        · rw [State.set_ne _ _ he] at hg
          rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inl ⟨id, z, hg, hz⟩) with
              h₀ | hw | ⟨_, hw⟩
          · exact h₀
          · simp [Val.hasBorInLoanShr] at hw
          · simp [Val.containsBorrowShrRes] at hw
      · rcases State.anyBorInLoanShr_of_hole_update_imp hlook hupd (.inr hB) with
            h₀ | hw | ⟨_, hw⟩
        · exact h₀
        · simp [Val.hasBorInLoanShr] at hw
        · simp [Val.containsBorrowShrRes] at hw
    exact State.containsLoanShr_of_hole_relocate hnotInAbs hlook hupd hfreshAnon rfl
      (by simp [Val.countLoanShr]) (hshr ℓ hany_l)
  | freshSharedLoan hlook _ hupd _ huniq _ _ _ hnotInAbs _ =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => State.containsLoanShr_of_lookup_borrowShrRes hnotInAbs hlook
        (hs.elim id And.right) hno)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ _ huniq _ _ _ =>
    have hshr₁ := State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => by
        rcases hs with hw | ⟨hin, hw⟩
        · exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_hasBorInLoanShr hlook hw)
        · exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hlook hw))
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
    exact State.allSharedLoansBorrowsHaveLoan_set_of_none hshr₁ hfreshAnon
      (fun _ hb => by simp [Val.hasBorInLoanShr] at hb)
  | freshSharedBorrow _ hfreshAnon _ _ =>
    exact State.allSharedLoansBorrowsHaveLoan_set_of_none hshr hfreshAnon
      (fun _ hb => by simp [Val.hasBorInLoanShr] at hb)
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ huniq _ _ _ hrewSplits =>
    refine State.allSharedLoansBorrowsHaveLoan_of_reborrowShared hshr hlook huniq hpart hupd
      (.inr ⟨rfl, rfl, rfl, rfl⟩) (fun hany => ?_)
      (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.anyBorInLoanShr_imp hany with hm | hany₂
    · exact .inr (.inl hm)
    · rcases hrew.anyBorInLoanShr_imp hany₂ with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absEndSharedLoan Ω_l₀ Ω_r₀ h ℓ₀ v _ _ hlook hnoBor hupd _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => ?_) (fun ℓ' hbsr' => ?_)
    · have hbv : v.containsBorrowShrRes ℓ' = Bool.true :=
        hs.elim Val.containsBorrowShrRes_of_hasBorInLoanShr And.right
      exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_loanShr hlook hbv)
    · have hne : ℓ' ≠ ℓ₀ := by
        rintro rfl; apply hnoBor
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
      simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]
  | @absEndDupSharedBorrow _ A ℓ₁ τ₁ τ₂ pre suf _ hA hvals _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' ℓ' hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
      rcases hz' with (hp | rfl) | hs
      · exact ⟨z', .inl (.inl hp), hzb⟩
      · simp [Val.hasBorInLoanShr] at hzb
      · exact ⟨z', .inr hs, hzb⟩
    · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons,
        Bool.or_eq_true, Val.containsLoanShr, Bool.false_or] at hc ⊢
      rcases hc with (h | h) | h <;> simp [h]
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ _ huniq _ _ _ hrewSplits =>
    refine State.allSharedLoansBorrowsHaveLoan_of_reborrowShared hshr hloan huniq hpart hupd
      (.inl ⟨rfl, rfl, rfl, rfl⟩) (fun hany => ?_)
      (fun ℓ' hls => hrewSplits.preserves_containsLoanShr (hrew.preserves_containsLoanShr hls))
    rcases hrewSplits.anyBorInLoanShr_imp hany with hm | hany₂
    · exact .inr (.inl hm)
    · rcases hrew.anyBorInLoanShr_imp hany₂ with rfl | h₁
      · exact .inl rfl
      · exact .inr (.inr h₁)
  | @absClearValue _ A v pre suf _ hA hplain hvals huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      rcases List.mem_append.mp hz' with hp | hs
      · exact ⟨z', List.mem_append_left _ (List.mem_append_left _ hp), hzb⟩
      · exact ⟨z', List.mem_append_right _ hs, hzb⟩
    · have hnv : v.containsLoanShr ℓ' = Bool.false :=
        Val.containsLoanShr_false_of_hasNoLoansOrBorrows ℓ' hplain
      simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, hnv, Bool.or_false] at hc ⊢
      exact hc
  | @absDeconstructPair _ A v₀ v₁ pre suf _ hA hvals _ _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' ℓ' hzb => ?_) (fun ℓ' hc => ?_)
    · rw [hvals]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
      rcases hz' with (hp | rfl | rfl) | hs
      · exact ⟨z', .inl (.inl hp), hzb⟩
      · exact ⟨.pair z' v₁, .inl (.inr rfl), by simp [Val.hasBorInLoanShr, hzb]⟩
      · exact ⟨.pair v₀ z', .inl (.inr rfl), by simp [Val.hasBorInLoanShr, hzb]⟩
      · exact ⟨z', .inr hs, hzb⟩
    · simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
        Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
      rcases hc with (h | h₀ | h₁) | h <;> simp [*]
  | @absDeconstructSum _ A w v τ pre suf _ hA hw hvals _ huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ?_) (fun ℓ' hc => ?_)
    · rcases hw with rfl | rfl <;> {
        rw [hvals]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz' ⊢
        rcases hz' with (hp | rfl) | hs
        · exact ⟨z', .inl (.inl hp), hzb⟩
        · exact ⟨_, .inl (.inr rfl), hzb⟩
        · exact ⟨z', .inr hs, hzb⟩ }
    · rcases hw with rfl | rfl <;> {
        simp only [RegionAbs.containsLoanShr, hvals, List.any_append, List.any_cons, List.any_nil,
          Bool.or_eq_true, Val.containsLoanShr, Bool.or_false] at hc ⊢
        exact hc }
  | anonValue hfreshAnon hclear _ =>
    refine State.allSharedLoansBorrowsHaveLoan_set_of_none hshr hfreshAnon (fun ℓ' hb => ?_)
    have : ∀ u : Val, u.isAnonClearable = Bool.true → u.hasBorInLoanShr ℓ' = Bool.false := by
      intro u hu; induction u <;> simp_all [Val.isAnonClearable, Val.hasBorInLoanShr]
    rw [this _ hclear] at hb; cases hb
  | @absPerm _ A vals' _ hA hperm huniq =>
    refine State.allSharedLoansBorrowsHaveLoan_of_updateAbsVals hshr hA huniq
      (fun z' hz' _ hzb => ⟨z', hperm.mem_iff.mpr hz', hzb⟩) (fun ℓ' hc => ?_)
    obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hc
    exact List.any_eq_true.mpr ⟨z, hperm.mem_iff.mp hz, hzc⟩
  | @substLoan Ω_l ℓ_new ℓ_old _ _ _ =>
    have hbsr_imp : ∀ (u : Val) ℓ, (u.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = Bool.true →
        (ℓ = ℓ_new ∧ u.containsBorrowShrRes ℓ_old = Bool.true) ∨
          (ℓ ≠ ℓ_old ∧ u.containsBorrowShrRes ℓ = Bool.true) := by
      intro u ℓ hu; induction u with
      | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ => simp [Val.substLoan, Val.containsBorrowShrRes] at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [Val.substLoan, Val.containsBorrowShrRes] using ih hu
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, Bool.or_eq_true] at hu ⊢
        rcases hu with ha | hb
        · rcases iha ha with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
        · rcases ihb hb with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
      | borrowShr ℓ' _ | borrowRes ℓ' _ =>
        simp only [Val.substLoan, Val.containsBorrowShrRes, beq_iff_eq] at hu ⊢
        by_cases he : ℓ' = ℓ_old
        · subst he; simp_all
        · simp [he] at hu; exact .inr ⟨hu ▸ he, hu⟩
    have hbis_imp : ∀ (u : Val) ℓ, (u.substLoan ℓ_new ℓ_old).hasBorInLoanShr ℓ = Bool.true →
        (ℓ = ℓ_new ∧ u.hasBorInLoanShr ℓ_old = Bool.true) ∨
          (ℓ ≠ ℓ_old ∧ u.hasBorInLoanShr ℓ = Bool.true) := by
      intro u ℓ hu; induction u with
      | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.substLoan, Val.hasBorInLoanShr] at hu
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
        simpa [Val.substLoan, Val.hasBorInLoanShr] using ih hu
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.hasBorInLoanShr, Bool.or_eq_true] at hu ⊢
        rcases hu with ha | hb
        · rcases iha ha with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
        · rcases ihb hb with ⟨rfl, h⟩ | ⟨hne, h⟩ <;> simp [*]
      | loanShr _ w _ =>
        exact hbsr_imp w ℓ hu
    have hls_map : ∀ (z : Val) ℓ, z.containsLoanShr ℓ = Bool.true →
        (z.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
      intro z ℓ hz; induction z with
      | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.containsLoanShr] at hz
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
        simpa [Val.substLoan, Val.containsLoanShr] using ih hz
      | pair _ _ iha ihb =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hz ⊢
        exact hz.imp iha ihb
      | loanShr ℓ' _ ih =>
        simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hz ⊢
        rcases hz with rfl | hz'
        · by_cases he : ℓ = ℓ_old <;> simp [he]
        · exact .inr (by simpa using ih hz')
    have lift : ∀ {ℓ₀ : Loan}, Ω_l.containsLoanShr ℓ₀ →
        (Ω_l.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ₀ == ℓ_old then ℓ_new else ℓ₀) := by
      rintro ℓ₀ (⟨id', z, hg, hz⟩ | ⟨A, hA, hz⟩)
      · exact .inl ⟨id', z.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hg], hls_map z ℓ₀ hz⟩
      · obtain ⟨z, hz, hzc⟩ := List.any_eq_true.mp hz
        exact .inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA,
          List.any_eq_true.mpr ⟨z.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hz, hls_map z ℓ₀ hzc⟩⟩
    intro ℓ hany_r
    rcases hany_r with ⟨id, w, hid, hwb⟩ | ⟨B, hB, w, hwm, hwb⟩
    · rw [State.substLoan_apply] at hid; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hid
      rcases hbis_imp u ℓ hwb with ⟨rfl, hbo⟩ | ⟨hne, hbu⟩
      · simpa using lift (hshr ℓ_old (.inl ⟨id, u, hu, hbo⟩))
      · simpa [beq_false_of_ne hne] using lift (hshr ℓ (.inl ⟨id, u, hu, hbu⟩))
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hwm
      rcases hbis_imp u ℓ hwb with ⟨rfl, hbo⟩ | ⟨hne, hbu⟩
      · simpa using lift (hshr ℓ_old (.inr ⟨A, hA, u, hu, hbo⟩))
      · simpa [beq_false_of_ne hne] using lift (hshr ℓ (.inr ⟨A, hA, u, hu, hbu⟩))
  | botCongr hlook hupd _ huniq =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun _ hs => by rcases hs with hw | ⟨_, hw⟩ <;> simp [Val.hasBorInLoanShr, Val.containsBorrowShrRes] at hw)
      (fun _ _ => by simp [Val.treeSum, fLoanShr])
  | borrowCongr hv hlook hupd _ huniq =>
    exact State.allSharedLoansBorrowsHaveLoan_of_hole_update hshr hlook hupd huniq
      (fun ℓ' hs => by
        rcases hs with hw | ⟨hin, hw⟩
        · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.hasBorInLoanShr] at hw
        · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact hshr ℓ' (State.anyBorInLoanShr_of_lookup_insideSharedValue hin hlook hw))
      (fun _ _ => by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.treeSum, fLoanShr])

theorem StateRelHLLC.preserves_sharedLoansBorrowsHaveLoan {Ω_l Ω_r : State}
    {k_r k_l : HLLC.Expr}
    (hu : Ω_l.UniqueLoanShr) (hno : Ω_l.EnvBorrowsHaveLoan)
    (hshr : Ω_l.SharedLoansBorrowsHaveLoan) (hrel : StateRelHLLC Ω_l Ω_r k_r k_l) :
    Ω_r.SharedLoansBorrowsHaveLoan :=
  (State.allSharedLoansBorrowsHaveLoan_of_stateRel hno (hshr.to_all hu) hrel).to_sharedLoansBorrowsHaveLoan

theorem StateRelHLLC.preserves_borrowsHaveLoan {Ω_l Ω_r : State}
    {k_r k_l : HLLC.Expr}
    (hu : Ω_l.UniqueLoanShr) (hno : Ω_l.EnvBorrowsHaveLoan)
    (hshr : Ω_l.SharedLoansBorrowsHaveLoan) (hrel : StateRelHLLC Ω_l Ω_r k_r k_l) :
    Ω_r.EnvBorrowsHaveLoan ∧ Ω_r.SharedLoansBorrowsHaveLoan :=
  ⟨hrel.preserves_envBorrowsHaveLoan hno,
   hrel.preserves_sharedLoansBorrowsHaveLoan hu hno hshr⟩

end LeanDev.LLBCSharp
