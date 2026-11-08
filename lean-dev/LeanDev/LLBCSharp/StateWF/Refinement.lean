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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf

private theorem val_countLoanShr_of_hasNoLoansOrBorrows {v : Val}
    (hplain : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) : v.countLoanShr ℓ = 0 := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ => rfl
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
  | lit _ | sym _ _ => exact ⟨rfl, rfl⟩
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

end LeanDev.LLBCSharp
