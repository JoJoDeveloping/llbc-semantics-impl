import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.IrisWP.EvalAssignSound
import LeanDev.LLBCSharp.IrisWP.StmtSoundProj

/-!
# Symbolic Statement Helpers and Call Specs (`StmtSound`)

Provides pure WF preservation lemmas (`PureWFPreservation`), call specification defs (`unitBackITree`,
`ProgFnSpecs`), and `pw_*` helpers used by downstream Stage 1b/nested soundness modules.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `StmtWF`, `outcomeToRtVal`, and `SemWF` Extraction -/

section CoreDefs

/-- Map an `LLBCSharp.Outcome` to its corresponding `PL.Iris.RtVal`. -/
def outcomeToRtVal : Outcome → PL.Iris.RtVal
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

theorem valContainsSymWithTy_exists_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) :
    ∃ τ, valContainsSymWithTy v σ τ = Bool.true := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.containsSym] at h
    exact ⟨τ', by simp [valContainsSymWithTy, beq_iff_eq.mp h]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨τ, hτ⟩ := ih₀ h₀
      exact ⟨τ, by simp [valContainsSymWithTy, hτ]⟩
    · obtain ⟨τ, hτ⟩ := ih₁ h₁
      exact ⟨τ, by simp [valContainsSymWithTy, hτ]⟩
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym] at h

theorem stateContainsSymWithTy_of_containsValsSym {Ω : LLBCSharp.State} {σ : SymId}
    (hcon : Ω.containsValsSym σ) :
    ∃ τ, stateContainsSymWithTy Ω σ τ := by
  rcases hcon with ⟨id, v, hget, hsym⟩ | ⟨A, hA, hsym⟩
  · obtain ⟨τ, hτ⟩ := valContainsSymWithTy_exists_of_containsSym hsym
    exact ⟨τ, .inl ⟨id, v, hget, hτ⟩⟩
  · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hsym
    obtain ⟨v, hv, hsym⟩ := hsym
    obtain ⟨τ, hτ⟩ := valContainsSymWithTy_exists_of_containsSym hsym
    exact ⟨τ, .inr ⟨A, hA, v, hv, hτ⟩⟩

theorem sym_bound_of_stateSymWT {Eff : LeanDev.ITree.Effect} {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    (hwt : StateSymWT Ω ρ) :
    ∀ σ, Ω.containsValsSym σ → ∃ v, ρ.getVar (.sym σ) = some v := by
  intro σ hcon
  obtain ⟨τ, hc⟩ := stateContainsSymWithTy_of_containsValsSym hcon
  obtain ⟨hv, hρ, _⟩ := hwt σ τ hc
  exact ⟨hv, hρ⟩

end CoreDefs



/-! ### Pure `ReorgITreeM`, `EvalOp`, `EvalRval`, `Assign`, `SubstSym`, and `CallSymbolic` WF Preservation -/

section PureWFPreservation

def EnvSymWTAt (ρ : DataEnv) (v : Val) : Prop :=
  ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
    ∃ hv_σ, ρ.lookup? (.sym σ) = some hv_σ ∧ DataValHasTy hv_σ (eraseTyData τ)

theorem OwnShrPayload.extract_envSymWTAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜EnvSymWTAt ρ v ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnShrPayload γt L S ρ q_amb a f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing q_amb a f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    iintro H; isplitl []
    · ipureintro; exact ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc,
        fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
    · iexact H
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    dsimp only [OwnShrPayload]; iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Htok, Haddr, Hcells⟩
    isplitl []
    · ipureintro
      refine ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc, fun ℓ hc => ?_⟩
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
      exact ⟨u_pl, hv_s, hp.2.1⟩
    · iexists q, a_pl, u_pl, hv_s; isplitl []; · ipureintro; exact hp
      · iframe Htok Haddr Hcells
  | sym σ' τ' =>
    dsimp only [OwnShrPayload]; iintro ⟨%hp, Hcells⟩
    isplitl []
    · ipureintro
      refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨hv, hp.1, ShrPlainValTy.valHasType hp.2.1⟩
    · isplitl []; · ipureintro; exact hp
      · iexact Hcells
  | symB σ' τ' =>
    dsimp only [OwnShrPayload]; iintro ⟨%shrOrig, %hp, Hcells⟩
    isplitl []
    · ipureintro
      refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨hv, hp.1, hp.2.2.1.valHasType⟩
    · iexists shrOrig; isplitl []; · ipureintro; exact hp
      · iexact Hcells
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%w, %τ', %hv₀, %hp, Htag, H0, Hpad⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists w, τ', hv₀; isplitl []; · ipureintro; exact hp
      · iframe Htag H0' Hpad
  | borrowMut _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%a', %w, %hp, Haddr, Hptr, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists a', w; isplitl []; · ipureintro; exact hp
      · iframe Haddr Hptr H0'
  | loanShr _ _ ih =>
    dsimp only [OwnShrPayload]; iintro ⟨%qk, %qo, %w, %fli, %hp, Haddr, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists qk, qo, w, fli; isplitl []; · ipureintro; exact hp
      · iframe Haddr H0'
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnShrPayload]; iintro ⟨%w₀, %w₁, %hw₀, %hw₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H0, H1⟩
    icases ih₀ $$ H0 with ⟨⟨%hwt₀, %hs₀⟩, H0'⟩
    icases ih₁ $$ H1 with ⟨⟨%hwt₁, %hs₁⟩, H1'⟩
    isplitl []
    · ipureintro
      refine ⟨fun σ τ hc => ?_, fun ℓ hc => ?_⟩
      · simp only [valContainsSymWithTy, Bool.or_eq_true] at hc
        exact hc.elim (hwt₀ σ τ) (hwt₁ σ τ)
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
        exact hc.elim (hs₀ ℓ) (hs₁ ℓ)
    · iexists w₀, w₁, hw₀, hw₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
      · iframe H0' H1'

theorem OwnValLoanFrac.extract_envSymWTAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v v_llbc hv S_sym ⊢
      ⌜EnvSymWTAt ρ v ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v v_llbc hv S_sym := by
  induction v generalizing f_bor f_loan v_llbc hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ =>
    iintro H; isplitl []
    · ipureintro; exact ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc,
        fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
    · iexact H
  | borrowShr ℓ₀ _ | borrowRes ℓ₀ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Htok, Haddr⟩
    isplitl []
    · ipureintro
      refine ⟨fun _ _ hc => by simp [valContainsSymWithTy] at hc, fun ℓ hc => ?_⟩
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc; subst hc
      exact ⟨u_pl, hv_s, hp.2.1⟩
    · iexists q, a_pl, u_pl, hv_s; isplitl []; · ipureintro; exact hp
      · iframe Htok Haddr
  | sym σ' τ' =>
    dsimp only [OwnValLoanFrac]; iintro %hp
    isplitl []
    · ipureintro
      refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨hv, hp.1, OwnPlainValTy.valHasType hp.2.1⟩
    · ipureintro; exact hp
  | symB σ' τ' =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%shrOrig, %hp⟩
    isplitl []
    · ipureintro
      refine ⟨fun σ τ hc => ?_, fun _ hc => by simp [Val.containsBorrowShrRes] at hc⟩
      simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact ⟨hv, hp.1, hp.2.2.1.valHasType⟩
    · iexists shrOrig; ipureintro; exact hp
  | left _ _ ih | right _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%w, %τ', %hv₀, %hp, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists w, τ', hv₀; isplitl []; · ipureintro; exact hp
      · iexact H0'
  | borrowMut _ _ ih =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%w, %hp, H0⟩
    icases ih $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists w; isplitl []; · ipureintro; exact hp
      · iexact H0'
  | loanShr _ _ _ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%qk, %qo, %a, %w, %fli, %hp, Haddr, H0⟩
    icases OwnShrPayload.extract_envSymWTAt $$ H0 with ⟨%hwt, H0'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists qk, qo, a, w, fli; isplitl []; · ipureintro; exact hp
      · iframe Haddr H0'
  | pair _ _ ih₀ ih₁ =>
    dsimp only [OwnValLoanFrac]; iintro ⟨%w₀, %w₁, %hw₀, %hw₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H0, H1⟩
    icases ih₀ $$ H0 with ⟨⟨%hwt₀, %hs₀⟩, H0'⟩
    icases ih₁ $$ H1 with ⟨⟨%hwt₁, %hs₁⟩, H1'⟩
    isplitl []
    · ipureintro
      refine ⟨fun σ τ hc => ?_, fun ℓ hc => ?_⟩
      · simp only [valContainsSymWithTy, Bool.or_eq_true] at hc
        exact hc.elim (hwt₀ σ τ) (hwt₁ σ τ)
      · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
        exact hc.elim (hs₀ ℓ) (hs₁ ℓ)
    · iexists w₀, w₁, hw₀, hw₁, fb₀, fb₁, fl₀, fl₁; isplitl []; · ipureintro; exact hp
      · iframe H0' H1'

theorem OwnIdEntry.extract_envSymWTAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ⌜EnvSymWTAt ρ v ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  cases id with
  | var x =>
    dsimp only [OwnIdEntry, OwnVarEntry]
    iintro ⟨%bi, %v_llbc, %hv, %hp, Hpt, Hov⟩
    icases OwnValLoanFrac.extract_envSymWTAt $$ Hov with ⟨%hwt, Hov'⟩
    isplitl []; · ipureintro; exact hwt
    · iexists bi, v_llbc, hv; isplitl []; · ipureintro; exact hp
      · iframe Hpt Hov'
  | unnamed u =>
    dsimp only [OwnIdEntry, OwnAnonEntry]
    cases hu : uMap u with
    | some u_pl =>
      iintro ⟨%v_llbc, %hv, %hp, Hpt, Hov⟩
      icases OwnValLoanFrac.extract_envSymWTAt $$ Hov with ⟨%hwt, Hov'⟩
      isplitl []; · ipureintro; exact hwt
      · iexists v_llbc, hv; isplitl []; · ipureintro; exact hp
        · iframe Hpt Hov'
    | none =>
      iintro ⟨%v_llbc, %hv, %hp, Hov⟩
      icases OwnValLoanFrac.extract_envSymWTAt $$ Hov with ⟨%hwt, Hov'⟩
      isplitl []; · ipureintro; exact hwt
      · iexists v_llbc, hv; isplitl []; · ipureintro; exact hp
        · iexact Hov'

theorem PartialStateWF.set_of_zero_loans {Ω : LLBCSharp.State} (hΩ : PartialStateWF Ω)
    (id : Ident) {v : Val}
    (hz_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0)
    (hz_mut : ∀ ℓ, v.treeSum (fLoanMut ℓ) = 0)
    (hz_bm : ∀ ℓ, v.treeSum (fBorMut ℓ) = 0)
    (h_sym : (Ω.set id v).UniqueSym)
    (hz_lm : ∀ ℓ, v.countLoanMut ℓ = 0)
    (hz_lbm : ∀ ℓ, v.countBorrowMut ℓ = 0)
    (hv_env : v.isEnvVal = Bool.true := by rfl)
    (h_bsr_ty : ∀ ℓ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω →
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω → v.badBorrowShrResTy ℓ τ_ref = 0 :=
      by intro _ _ _ _; rfl) :
    PartialStateWF (Ω.set id v) := by
  have hvl_zero : ∀ ℓ τ_ref, v.badLoanShrTy ℓ τ_ref = 0 := fun ℓ τ_ref => by
    have hle := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref v
    have hcnt : ∀ u : Val, u.countLoanShr ℓ = u.treeSum (fLoanShr ℓ) := fun u => by
      induction u <;> simp_all [Val.countLoanShr, Val.treeSum, fLoanShr]
    rw [hcnt v, hz_shr ℓ] at hle; omega
  refine ⟨hΩ.allUniqueAbs, ?_, h_sym, ?_, ?_,
    hΩ.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr).2,
    hΩ.envIsEnvVal.set id hv_env, fun ℓ => by
      obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
      exact ⟨τ_ref, hzl.of_set_zero_general id (hvl_zero ℓ τ_ref),
        hzb.of_set_zero_general id (h_bsr_ty ℓ τ_ref hzl hzb)⟩⟩
  · intro ℓ' hshr
    have hshr_l : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'; rw [hz_shr ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'; rw [hz_mut ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'; rw [hz_bm ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
  · intro ℓ'; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_set_zero_general id (hz_lm ℓ')
  · intro ℓ'; rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_set_zero_general id (hz_lbm ℓ')

theorem PartialStateWF.set_lit {Ω : LLBCSharp.State} (hΩ : PartialStateWF Ω) (id : Ident)
    (l : Lit) : PartialStateWF (Ω.set id (.lit l)) :=
  hΩ.set_of_zero_loans id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun σ => (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero_general id rfl))
    (fun _ => rfl) (fun _ => rfl)

theorem PartialStateWF.set_fresh_sym {Ω : LLBCSharp.State} (hΩ : PartialStateWF Ω)
    {σ : SymId} (hfresh : Ω.FreshSym σ) (id : Ident) (τ : Ty) :
    PartialStateWF (Ω.set id (.sym σ τ)) :=
  hΩ.set_of_zero_loans id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun σ' => (atMostOneSym_iff).mpr <|
      if heq : σ' = σ then heq ▸ AtMostOneOf.of_zero_set (isZeroOf_countSym_of_freshSym hfresh) id
        (by simp [Val.countSym]; split <;> omega)
      else ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_set_zero_general id (by simp [Val.countSym, beq_false_of_ne heq]))
    (fun _ => rfl) (fun _ => rfl)

theorem CopyVal.preserves_partialWF {m : SymMode} {Ω : LLBCSharp.State} {v v' : Val}
    (hΩ : PartialStateWF Ω) (hcopy : CopyVal m Ω v v') {id : Ident} (hfresh : Ω id = none)
    (hbad_bsr : ∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω →
      v.badBorrowShrResTy ℓ τ_ref = 0 := by intro _ _ _; rfl) :
    PartialStateWF (Ω.set id v') :=
  hΩ.set_of_zero_loans id hcopy.treeSum_fLoanShr_eq_zero hcopy.treeSum_fLoanMut_eq_zero
    hcopy.treeSum_fBorMut_eq_zero
    (fun σ => (atMostOneSym_iff).mpr <| by
      by_cases hpos : 1 ≤ v'.countSym σ
      · exact AtMostOneOf.of_zero_set (isZeroOf_countSym_of_freshSym (hcopy.freshSym_of_countSym_pos σ hpos))
          id (hcopy.countSym_le_one σ)
      · exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero hfresh (by omega))
    hcopy.countLoanMut_eq_zero hcopy.countBorrowMut_eq_zero
    (Val.isEnvVal_of_canTakeMutBor hcopy.canTakeMutBor_true)
    (fun ℓ τ_ref _ hzb => by
      have h1 := hcopy.badBorrowShrResTy_le ℓ τ_ref
      have h2 := hbad_bsr ℓ τ_ref hzb
      omega)

private theorem anyValTree_set_eq_of_eq {f : Val → Nat} {Ω : LLBCSharp.State} {id : Ident} {v w : Val}
    (hfeq : w.treeSum f = v.treeSum f) :
    State.AnyValTree f (Ω.set id w) ↔ State.AnyValTree f (Ω.set id v) := by
  constructor <;> rintro (⟨id', u, hg, hp⟩ | hA)
  · by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; cases hg
      exact .inl ⟨id', v, State.set_self .., hfeq ▸ hp⟩
    · rw [State.set_ne _ _ heq] at hg
      exact .inl ⟨id', u, by rwa [State.set_ne _ _ heq], hp⟩
  · exact .inr hA
  · by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; cases hg
      exact .inl ⟨id', w, State.set_self .., hfeq.symm ▸ hp⟩
    · rw [State.set_ne _ _ heq] at hg
      exact .inl ⟨id', u, by rwa [State.set_ne _ _ heq], hp⟩
  · exact .inr hA

private theorem isZeroOf_set_eq {f : Val → Nat} {Ω : LLBCSharp.State} {id : Ident} {v w : Val}
    (hfeq : f w = f v) (hz : IsZeroOf f (Ω.set id v)) : IsZeroOf f (Ω.set id w) :=
  ⟨fun id' u hg => by
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; cases hg; rw [hfeq]; exact hz.1 id' v (State.set_self ..)
    · rw [State.set_ne _ _ heq] at hg; exact hz.1 id' u (by rwa [State.set_ne _ _ heq]),
   by simpa [State.set_abs] using hz.2⟩

private theorem PartialStateWF.of_set_eq_val {Ω : LLBCSharp.State} {id : Ident} {v w : Val}
    (h : PartialStateWF (Ω.set id v))
    (hshr_t : ∀ ℓ, w.treeSum (fLoanShr ℓ) = v.treeSum (fLoanShr ℓ))
    (hmut_t : ∀ ℓ, w.treeSum (fLoanMut ℓ) = v.treeSum (fLoanMut ℓ))
    (hbm_t : ∀ ℓ, w.treeSum (fBorMut ℓ) = v.treeSum (fBorMut ℓ))
    (hsym : ∀ σ, w.countSym σ = v.countSym σ)
    (hlm : ∀ ℓ, w.countLoanMut ℓ = v.countLoanMut ℓ)
    (hbm : ∀ ℓ, w.countBorrowMut ℓ = v.countBorrowMut ℓ)
    (hns : w.noStackedLoanShr = v.noStackedLoanShr)
    (henv : w.isEnvVal = v.isEnvVal)
    (hbl : ∀ ℓ τ_ref, w.badLoanShrTy ℓ τ_ref = v.badLoanShrTy ℓ τ_ref)
    (hbb : ∀ ℓ τ_ref, w.badBorrowShrResTy ℓ τ_ref = v.badBorrowShrResTy ℓ τ_ref) :
    PartialStateWF (Ω.set id w) := by
  refine ⟨h.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, fun ℓ => by
    obtain ⟨τ_ref, hzl, hzb⟩ := h.sharedLoansTyped ℓ
    exact ⟨τ_ref, isZeroOf_set_eq (hbl ℓ τ_ref) hzl, isZeroOf_set_eq (hbb ℓ τ_ref) hzb⟩⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, anyValTree_set_eq_of_eq (hshr_t ℓ),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm₀, hbm₀⟩ := h.noMixedLoans ℓ hshr
    exact ⟨fun hm => hlm₀ ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        ((anyValTree_set_eq_of_eq (hmut_t ℓ)).mp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm))),
      fun hb => hbm₀ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        ((anyValTree_set_eq_of_eq (hbm_t ℓ)).mp ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hb)))⟩
  · intro σ; rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (h.uniqueSym σ)).of_set_eq (hsym σ)
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (h.uniqueLoanMut ℓ)).of_set_eq (hlm ℓ)
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (h.uniqueBorrowMut ℓ)).of_set_eq (hbm ℓ)
  · refine ⟨fun id' u hg => ?_, h.noStackedLoanShr.2⟩
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; cases hg; rw [hns]; exact h.noStackedLoanShr.1 id' v (State.set_self ..)
    · rw [State.set_ne _ _ heq] at hg; exact h.noStackedLoanShr.1 id' u (by rwa [State.set_ne _ _ heq])
  · intro id' u hg
    by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hg; cases hg; rw [henv]; exact h.envIsEnvVal id' v (State.set_self ..)
    · rw [State.set_ne _ _ heq] at hg; exact h.envIsEnvVal id' u (by rwa [State.set_ne _ _ heq])

theorem PartialStateWF.set_left {Ω : LLBCSharp.State} {id : Ident} {v : Val} (τ₁ : Ty)
    (h : PartialStateWF (Ω.set id v)) : PartialStateWF (Ω.set id (.left v τ₁)) :=
  h.of_set_eq_val (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

theorem PartialStateWF.set_right {Ω : LLBCSharp.State} {id : Ident} {v : Val} (τ₀ : Ty)
    (h : PartialStateWF (Ω.set id v)) : PartialStateWF (Ω.set id (.right v τ₀)) :=
  h.of_set_eq_val (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

private theorem PartialStateWF.evalOp_move_aux {m : SymMode} {Ω Ω' : LLBCSharp.State}
    {p : Place} {h : Hole} {v : Val}
    (hΩ : PartialStateWF Ω) (hres : ResolvePlace Ω .mov p h) (hlook : Ω.lookup h = some v)
    (hvalid : v.canMove = Bool.true) (hupd : Ω.update h (.bot p.ty) = some Ω')
    (hsize : v.sizeof = p.ty.sizeof) :
    PartialStateWF Ω' ∧ ∀ id : Ident, Ω' id = none → PartialStateWF (Ω'.set id v) := by
  have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
  have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid
  have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid
  have hz_cnt_mut := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid
  have hbad := fun {ℓ τ_ref} hzl hzb =>
    EvalOp.preserves_badShr_zero (EvalOp.move (m := m) hres hlook hvalid hupd hsize)
      hΩ.allUniqueAbs (ℓ := ℓ) (τ_ref := τ_ref) hzl hzb
  have hall' : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have hΩ' : PartialStateWF Ω' := by
    refine ⟨hall', ?_, ?_, ?_, ?_,
      hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl),
      hΩ.envIsEnvVal.of_update hupd (fun _ => rfl),
      fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
        let ⟨hzl', hzb', _, _⟩ := hbad hzl hzb; ⟨τ_ref, hzl', hzb'⟩⟩
    · intro ℓ hshr
      have hshr_Ω : Ω.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h' | hbot
        · exact h'
        · simp [Val.treeSum, fLoanShr] at hbot
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
      refine ⟨fun h_lm => hlm ?_, fun h_bm => hbm ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree] at h_lm ⊢
        rcases State.AnyValTree.of_update hupd h_lm with h' | hbot
        · exact h'
        · simp [Val.treeSum, fLoanMut] at hbot
      · rw [State.containsBorrowMut_iff_anyValTree] at h_bm ⊢
        rcases State.AnyValTree.of_update hupd h_bm with h' | hbot
        · exact h'
        · simp [Val.treeSum, fBorMut] at hbot
    · intro σ; rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le (valStepAdditive_countSym σ)
        hlook hupd huniq (Nat.zero_le _)
    · intro ℓ; rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)).of_update_le (valStepAdditive_countLoanMut ℓ)
        hlook hupd huniq (Nat.zero_le _)
    · intro ℓ; rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)).of_update_le (valStepAdditive_countBorrowMut ℓ)
        hlook hupd huniq (Nat.zero_le _)
  refine ⟨hΩ', fun id hnone => ?_⟩
  refine ⟨hall', ?_, ?_, ?_, ?_,
    hΩ'.noStackedLoanShr.set id (hΩ.noStackedLoanShr.of_lookup hlook),
    hΩ'.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hvalid),
    fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
      let ⟨hzl', hzb', hvl, hvb⟩ := hbad hzl hzb
      ⟨τ_ref, hzl'.of_set_zero_general id hvl, hzb'.of_set_zero_general id hvb⟩⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone (hz_shr ℓ),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    have hshr_Ω : Ω.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h' | hbot
      · exact h'
      · simp [Val.treeSum, fLoanShr] at hbot
    obtain ⟨_, hbm_orig⟩ := hΩ.noMixedLoans ℓ hshr_Ω
    obtain ⟨hlm', hbm'⟩ := hΩ'.noMixedLoans ℓ hshr
    refine ⟨?_, fun hbm => ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone (hz_mut ℓ),
        ← State.containsLoanMut_iff_anyValTree]
      exact hlm'
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      rcases hbm with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'
          exact hbm_orig ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (State.AnyValTree.of_lookup hlook hc))
        · rw [State.set_ne _ _ heq] at hid'
          exact hbm' ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (Or.inl ⟨id', w, hid', hc⟩))
      · exact hbm' ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (Or.inr hA))
  · intro σ; rw [atMostOneSym_iff]
    exact AtMostOneOf.of_move_to_set (valStepAdditive_countSym σ) ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))
      hlook hupd huniq rfl hnone (Nat.le_refl _)
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ'.uniqueLoanMut ℓ)).of_set_zero hnone (hz_cnt_mut ℓ)
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact AtMostOneOf.of_move_to_set (valStepAdditive_countBorrowMut ℓ)
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)) hlook hupd huniq rfl hnone (Nat.le_refl _)

private theorem PartialStateWF.evalOp_pair_aux {m : SymMode} {Ω₀ Ω₁ Ω₂ : LLBCSharp.State}
    {op₀ op₁ : Operand} {v₀ v₁ : Val}
    (hΩ : PartialStateWF Ω₀) (heval₀ : EvalOp m Ω₀ op₀ v₀ Ω₁) (heval₁ : EvalOp m Ω₁ op₁ v₁ Ω₂)
    (hdisj : ∀ σ : SymId, v₀.containsSym σ = Bool.true →
      (∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false) → v₁.containsSym σ = Bool.false)
    (ih₀ : PartialStateWF Ω₀ → PartialStateWF Ω₁ ∧ ∀ id, Ω₁ id = none → PartialStateWF (Ω₁.set id v₀))
    (ih₁ : PartialStateWF Ω₁ → PartialStateWF Ω₂ ∧ ∀ id, Ω₂ id = none → PartialStateWF (Ω₂.set id v₁)) :
    PartialStateWF Ω₂ ∧ ∀ id, Ω₂ id = none → PartialStateWF (Ω₂.set id (.pair v₀ v₁)) := by
  obtain ⟨hΩ₁, ih₀_set⟩ := ih₀ hΩ
  obtain ⟨hΩ₂, ih₁_set⟩ := ih₁ hΩ₁
  obtain ⟨u, hu⟩ := State.exists_fresh_unnamed Ω₁
  have hwf_u := ih₀_set (.unnamed u) hu
  have hpair_can : (Val.pair v₀ v₁).canTakeMutBor = Bool.true := by
    simp [Val.canTakeMutBor, heval₀.canTakeMutBor_true, heval₁.canTakeMutBor_true]
  refine ⟨hΩ₂, fun id hnone => ?_⟩
  refine ⟨hΩ₂.allUniqueAbs, ?_, ?_, ?_, ?_,
    hΩ₂.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero
      (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hpair_can)).2,
    hΩ₂.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hpair_can), fun ℓ =>
      let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
      let ⟨hzl₂, hzb₂, hvl, hvb⟩ :=
        EvalOp.preserves_badShr_zero (EvalOp.pair heval₀ heval₁ hdisj) hΩ.allUniqueAbs hzl hzb
      ⟨τ_ref, hzl₂.of_set_zero_general id hvl, hzb₂.of_set_zero_general id hvb⟩⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree,
      State.anyValTree_set_of_treeSum_zero hnone (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hpair_can ℓ),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    have ⟨hlm_Ω₂, hbm_Ω₂⟩ := hΩ₂.noMixedLoans ℓ hshr
    refine ⟨by rw [State.containsLoanMut_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone (Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hpair_can ℓ),
        ← State.containsLoanMut_iff_anyValTree]; exact hlm_Ω₂, fun hbm => ?_⟩
    rw [State.containsBorrowMut_iff_anyValTree] at hbm
    rcases hbm with ⟨id', w, hid', hc⟩ | hA
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hid'; cases hid'; simp only [Val.treeSum] at hc
        rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with hc₀ | hc₁
        · have hshr_u : (Ω₁.set (.unnamed u) v₀).containsLoanShr ℓ := by
            rw [State.containsLoanShr_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hu (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor heval₀.canTakeMutBor_true ℓ),
              ← State.containsLoanShr_iff_anyValTree]
            exact heval₁.containsLoanShr_imp hshr
          exact (hwf_u.noMixedLoans ℓ hshr_u).2
            ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨.unnamed u, v₀, State.set_self .., hc₀⟩))
        · have hshr_v₁ : (Ω₂.set id' v₁).containsLoanShr ℓ := by
            rw [State.containsLoanShr_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hnone (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor heval₁.canTakeMutBor_true ℓ),
              ← State.containsLoanShr_iff_anyValTree]
            exact hshr
          exact ((ih₁_set id' hnone).noMixedLoans ℓ hshr_v₁).2
            ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨id', v₁, State.set_self .., hc₁⟩))
      · rw [State.set_ne _ _ heq] at hid'
        exact hbm_Ω₂ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨id', w, hid', hc⟩))
    · exact hbm_Ω₂ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inr hA))
  · intro σ; rw [atMostOneSym_iff]
    by_cases hv₀ : v₀.countSym σ = 0
    · exact AtMostOneOf.of_set_eq (by simp [Val.countSym, hv₀]) ((atMostOneSym_iff).mp ((ih₁_set id hnone).uniqueSym σ))
    · have hamo_u := (atMostOneSym_iff).mp (hwf_u.uniqueSym σ)
      have hz₁ := AtMostOneOf.isZeroOf_of_set hu hamo_u (by omega)
      have hv₁_not_sym := hdisj σ (Val.containsSym_iff_countSym_pos.mpr (by omega)) fun id' w hw => by
        have := hz₁.1 id' w hw
        rw [← Bool.not_eq_true]
        intro hc
        exact absurd (Val.containsSym_iff_countSym_pos.mp hc) (by omega)
      have hv₁ : v₁.countSym σ = 0 := Classical.byContradiction fun hnz => by
        rw [Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hnz)] at hv₁_not_sym
        cases hv₁_not_sym
      exact AtMostOneOf.of_zero_set (heval₁.isZeroOf_countSym hΩ₁.allUniqueAbs hz₁) id
        (by simp [Val.countSym, hv₁]; exact hamo_u.1 (.unnamed u) v₀ (State.set_self ..))
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ₂.uniqueLoanMut ℓ)).of_set_zero hnone (Val.countLoanMut_eq_zero_of_canTakeMutBor hpair_can ℓ)
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    by_cases hv₀ : v₀.countBorrowMut ℓ = 0
    · exact AtMostOneOf.of_set_eq (by simp [Val.countBorrowMut, hv₀]) ((atMostOneBorrowMut_iff).mp ((ih₁_set id hnone).uniqueBorrowMut ℓ))
    · have hamo_u := (atMostOneBorrowMut_iff).mp (hwf_u.uniqueBorrowMut ℓ)
      have hz₁ := AtMostOneOf.isZeroOf_of_set hu hamo_u (by omega)
      obtain ⟨hv₁, hz₂⟩ := heval₁.isZeroOf_countBorrowMut hΩ₁.allUniqueAbs hz₁
      exact AtMostOneOf.of_zero_set hz₂ id (by simp [Val.countBorrowMut, hv₁]; exact hamo_u.1 (.unnamed u) v₀ (State.set_self ..))

theorem EvalOp.preserves_partialWF {m : SymMode} {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val}
    (hΩ : PartialStateWF Ω) (heval : EvalOp m Ω op v Ω') :
    PartialStateWF Ω' ∧ ∀ id : Ident, Ω' id = none → PartialStateWF (Ω'.set id v) := by
  induction heval with
  | move hres hlook hvalid hupd hsize => exact @PartialStateWF.evalOp_move_aux m _ _ _ _ _ hΩ hres hlook hvalid hupd hsize
  | copy hread hcopy =>
    cases hread with
    | mk hres hlook hsize =>
      exact ⟨hΩ, fun id hnone => CopyVal.preserves_partialWF hΩ hcopy hnone fun ℓ τ_ref hzb =>
        Classical.byContradiction fun hne =>
          IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook
            (hΩ.allUniqueAbs.uniqueAbsIn _) (Nat.pos_of_ne_zero hne) hzb⟩
  | const l => exact ⟨hΩ, fun id _ => hΩ.set_lit id l⟩
  | sumLeft _ ih =>
    obtain ⟨h1, h2⟩ := ih hΩ; exact ⟨h1, fun id hn => (h2 id hn).set_left _⟩
  | sumRight _ ih =>
    obtain ⟨h1, h2⟩ := ih hΩ; exact ⟨h1, fun id hn => (h2 id hn).set_right _⟩
  | pair h₀ h₁ hdisj ih₀ ih₁ => exact PartialStateWF.evalOp_pair_aux hΩ h₀ h₁ hdisj ih₀ ih₁

private theorem listSumCnt_mem_eq_zero {cnt : Val → Nat} {vs : List Val}
    (hz : listSumCnt cnt vs = 0) {v : Val} (hv : v ∈ vs) : cnt v = 0 := by
  induction vs with
  | nil => cases hv
  | cons x xs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hv with rfl | hx
    · omega
    · exact ih (by simp only [listSumCnt] at hz ⊢; omega) hx

private theorem absSumCnt_mem_eq_zero {cnt : Val → Nat} {As : List RegionAbs}
    (hz : absSumCnt cnt As = 0) {A : RegionAbs} (hA : A ∈ As) {v : Val} (hv : v ∈ A.vals) : cnt v = 0 := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hA with rfl | hB
    · exact listSumCnt_mem_eq_zero (by omega) hv
    · exact ih (by simp only [absSumCnt]; omega) hB

theorem not_containsValsSym_of_isZeroOf_countSym {Ω : State} {σ : SymId}
    (hz : IsZeroOf (Val.countSym σ) Ω) : ¬ Ω.containsValsSym σ := by
  intro hcon
  rcases hcon with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
  · have := Val.containsSym_iff_countSym_pos.mp hc
    have := hz.1 id v hg
    omega
  · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hc
    obtain ⟨v, hv, hc⟩ := hc
    have hpos := Val.containsSym_iff_countSym_pos.mp hc
    have hzv := absSumCnt_mem_eq_zero hz.2 hA hv
    omega

theorem EvalOp.abs_eq {m : SymMode} {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') : Ω'.abs = Ω.abs := by
  induction heval with
  | move hres _ _ hupd _ =>
    exact State.update_abs_eq_of_not_insideAbs (ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)) hupd
  | copy | const => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

private theorem Val.eq_sym_of_canMove_stripLoans {v : Val} {σ : SymId} {τ : Ty}
    (hvalid : v.canMove = Bool.true) (hstrip : v.stripLoans = .sym σ τ) : v = .sym σ τ := by
  cases v <;> simp [Val.canMove, Val.canTakeMutBor, Val.stripLoans] at hvalid hstrip
  simp [hstrip]

theorem EvalOp.isZeroOf_countSym_of_stripLoans_sym {m : SymMode} {Ω Ω' : LLBCSharp.State} {op : Operand}
    {v : Val} {σ : SymId} {τ : Ty} (hΩ : PartialStateWF Ω) (heval : EvalOp m Ω op v Ω')
    (hstrip : v.stripLoans = .sym σ τ) : v = .sym σ τ ∧ IsZeroOf (Val.countSym σ) Ω' := by
  induction heval with
  | move _ hlook hvalid hupd _ =>
    have hv := Val.eq_sym_of_canMove_stripLoans hvalid hstrip
    rw [hv] at hlook
    obtain ⟨u, hu⟩ := State.exists_fresh_unnamed _
    exact ⟨hv, AtMostOneOf.isZeroOf_of_set hu
      (AtMostOneOf.of_move_to_set (valStepAdditive_countSym σ) ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))
        hlook hupd (hΩ.allUniqueAbs.uniqueAbsIn _) rfl hu (Nat.le_refl _))
      (by simp [Val.countSym])⟩
  | copy hread hcopy =>
    clear hread
    induction hcopy with
    | sharedLoan _ ih => exact ih hstrip
    | sym _ hfresh =>
      simp only [Val.stripLoans] at hstrip; cases hstrip
      exact ⟨rfl, isZeroOf_countSym_of_freshSym hfresh⟩
    | scalar | rawPtr | sharedBorrow | sumLeft | sumRight | pair => simp [Val.stripLoans] at hstrip
  | const | sumLeft | sumRight | pair => simp [Val.stripLoans] at hstrip

private theorem list_map_eq_self {α : Type _} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem Val.substSym_eq_self_of_containsSym_false {v : Val} {σ : SymId} {w : Val}
    (hc : v.containsSym σ = Bool.false) : Val.substSym σ w v = v := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.containsSym] at hc
    have hne : σ' ≠ σ := fun e => by subst e; simp at hc
    simp [Val.substSym, beq_false_of_ne hne]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hc
    simp [Val.substSym, ih₀ hc.1, ih₁ hc.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [Val.substSym, ih hc]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem State.substSym_abs_eq_of_zero {Ω : State} {σ : SymId} {w : Val}
    (hz : absSumCnt (Val.countSym σ) Ω.abs = 0) : (Ω.substSym σ w).abs = Ω.abs := by
  simp only [State.substSym]
  refine list_map_eq_self fun A hA => ?_
  cases A with
  | mk absId regions vals projs =>
    simp only [RegionAbs.substSym, RegionAbs.mk.injEq, true_and]
    refine ⟨list_map_eq_self fun v hv => Val.substSym_eq_self_of_containsSym_false ?_, trivial⟩
    have hzv := absSumCnt_mem_eq_zero hz hA hv
    cases hc : v.containsSym σ with
    | false => rfl
    | true => exfalso; have := Val.containsSym_iff_countSym_pos.mp hc; omega

theorem Val.ty_eq_of_substSym {v : Val} {σ : SymId} {w : Val}
    (hty : ValHasSymTy σ w.ty v) : (Val.substSym σ w v).ty = v.ty := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.substSym]
    split
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      exact (hty τ' (by rw [heq.1]; simp [valAllSymTys])).symm
    · rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₀ := ih₀ fun τ' hm => hty τ' (by simp [valAllSymTys, hm])
    have h₁ := ih₁ fun τ' hm => hty τ' (by simp [valAllSymTys, hm])
    simp [Val.substSym, Val.ty, h₀, h₁]
  | left v₀ τ₁ ih =>
    simp [Val.substSym, Val.ty, ih (fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm))]
  | right v₀ τ₀ ih =>
    simp [Val.substSym, Val.ty, ih (fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm))]
  | borrowMut ℓ v₀ ih =>
    simp [Val.substSym, Val.ty, ih (fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm))]
  | loanShr ℓ v₀ ih =>
    simp [Val.substSym, Val.ty, ih (fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm))]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem Val.substSym_treeSum_eq {f : Val → Nat} {v w : Val} {σ : SymId}
    (hf_w : w.treeSum f = 0) (hf_base : ∀ σ' τ', f (.sym σ' τ') = 0)
    (hf_baseB : ∀ σ' τ', f (.symB σ' τ') = 0 := by intro _ _; rfl) :
    (Val.substSym σ w v).treeSum f = v.treeSum f := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.substSym]
    split
    · rw [hf_w, Val.treeSum, hf_base]
    · rfl
  | symB σ' τ' =>
    simp only [Val.substSym]
    split
    · rw [hf_w, Val.treeSum, hf_baseB]
    · rfl
  | pair _ _ ih₀ ih₁ => simp only [Val.substSym, Val.treeSum, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [Val.substSym, Val.treeSum, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem Val.plainVal_counts_zero {w : Val} (hw : w.isPlainVal = Bool.true) :
    (∀ ℓ, w.treeSum (fLoanShr ℓ) = 0 ∧ w.treeSum (fLoanMut ℓ) = 0 ∧
      w.treeSum (fBorMut ℓ) = 0 ∧ w.treeSum (fBorShrRes ℓ) = 0 ∧
      w.countLoanShr ℓ = 0 ∧ w.countLoanMut ℓ = 0 ∧ w.countBorrowMut ℓ = 0 ∧
      w.countBorrowShrRes ℓ = 0) ∧
    w.badInShared = 0 ∧ w.badLoanShrClean = 0 ∧ w.isBot = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => simp [Val.treeSum, fLoanShr, fLoanMut, fBorMut, fBorShrRes,
      Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, Val.countBorrowShrRes,
      Val.badInShared, Val.badLoanShrClean, Val.isBot]
  | left u _ ih | right u _ ih =>
    simp only [Val.isPlainVal] at hw
    obtain ⟨hc, hb, hcl, _⟩ := ih hw
    refine ⟨fun ℓ => by obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc ℓ; simp [Val.treeSum, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, Val.countBorrowShrRes, h1, h2, h3, h4, h5, h6, h7, h8], hb, hcl, rfl⟩
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hw
    obtain ⟨hc₀, hb₀, hcl₀, _⟩ := ih₀ hw.1
    obtain ⟨hc₁, hb₁, hcl₁, _⟩ := ih₁ hw.2
    refine ⟨fun ℓ => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hc₀ ℓ
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hc₁ ℓ
      simp [Val.treeSum, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, Val.countBorrowShrRes, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8],
      by simp [Val.badInShared, hb₀, hb₁], by simp [Val.badLoanShrClean, hcl₀, hcl₁], rfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hw

private theorem Val.substSym_counts_eq {v w : Val} {σ : SymId}
    (hw : w.isPlainVal = Bool.true) (hty : ValHasSymTy σ w.ty v) :
    (∀ ℓ, (Val.substSym σ w v).countLoanShr ℓ = v.countLoanShr ℓ ∧
      (Val.substSym σ w v).countLoanMut ℓ = v.countLoanMut ℓ ∧
      (Val.substSym σ w v).countBorrowMut ℓ = v.countBorrowMut ℓ) ∧
    (Val.substSym σ w v).badInShared = v.badInShared ∧
    (Val.substSym σ w v).badLoanShrClean = v.badLoanShrClean ∧
    (∀ ℓ τ, (Val.substSym σ w v).badLoanShrTy ℓ τ = v.badLoanShrTy ℓ τ ∧
      (Val.substSym σ w v).badBorrowShrResTy ℓ τ = v.badBorrowShrResTy ℓ τ) ∧
    ((Val.substSym σ w v).noStackedLoanShr = v.noStackedLoanShr) ∧
    ((Val.substSym σ w v).outerLoanShr?.isNone = v.outerLoanShr?.isNone) ∧
    ((Val.substSym σ w v).isEnvVal = v.isEnvVal) := by
  have hzero := Val.plainVal_counts_zero hw
  have hno := fun ℓ τ => Val.badLoanShrTy_le_countLoanShr ℓ τ w
  have hbo := fun ℓ τ => Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ w
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.substSym]
    split
    · have hc := hzero.1
      refine ⟨fun ℓ => by obtain ⟨_, _, _, _, c1, c2, c3, _⟩ := hc ℓ; simp [Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, c1, c2, c3],
        by simp [Val.badInShared, hzero.2.1], by simp [Val.badLoanShrClean, hzero.2.2.1],
        fun ℓ τ => by
          have h1 := hno ℓ τ; have h2 := hbo ℓ τ
          obtain ⟨_, _, _, _, hc1, _, _, hb1⟩ := hc ℓ
          simp [Val.badLoanShrTy, Val.badBorrowShrResTy]; omega,
        by simp [Val.noStackedLoanShr, Val.noStackedLoanShr_of_isPlainVal hw],
        by rw [Val.outerLoanShr?_isNone_of_isPlainVal hw]; rfl,
        by simp [Val.isEnvVal, Val.isEnvVal_of_isPlainVal hw]⟩
    · simp
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨a1, a2, a3, a4, a5, _, a7⟩ := ih₀ fun τ' hm => hty τ' (by simp [valAllSymTys, hm])
    obtain ⟨b1, b2, b3, b4, b5, _, b7⟩ := ih₁ fun τ' hm => hty τ' (by simp [valAllSymTys, hm])
    refine ⟨fun ℓ => by obtain ⟨x1, x2, x3⟩ := a1 ℓ; obtain ⟨y1, y2, y3⟩ := b1 ℓ; simp [Val.substSym, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, x1, x2, x3, y1, y2, y3],
      by simp [Val.substSym, Val.badInShared, a2, b2], by simp [Val.substSym, Val.badLoanShrClean, a3, b3],
      fun ℓ τ => by obtain ⟨x4, x5⟩ := a4 ℓ τ; obtain ⟨y4, y5⟩ := b4 ℓ τ; simp [Val.substSym, Val.badLoanShrTy, Val.badBorrowShrResTy, x4, x5, y4, y5],
      by simp [Val.substSym, Val.noStackedLoanShr, a5, b5], by simp [Val.substSym, Val.outerLoanShr?], by simp [Val.substSym, Val.isEnvVal, a7, b7]⟩
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih =>
    obtain ⟨a1, a2, a3, a4, a5, _, a7⟩ := ih fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm)
    refine ⟨fun ℓ => by obtain ⟨x1, x2, x3⟩ := a1 ℓ; simp [Val.substSym, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, x1, x2, x3],
      by simpa [Val.substSym, Val.badInShared] using a2, by simpa [Val.substSym, Val.badLoanShrClean] using a3,
      fun ℓ τ => by obtain ⟨x4, x5⟩ := a4 ℓ τ; simp [Val.substSym, Val.badLoanShrTy, Val.badBorrowShrResTy, x4, x5],
      by simpa [Val.substSym, Val.noStackedLoanShr] using a5, by simp [Val.substSym, Val.outerLoanShr?],
      by simpa [Val.substSym, Val.isEnvVal] using a7⟩
  | loanShr ℓ₀ v₀ ih =>
    have hty₀ : ValHasSymTy σ w.ty v₀ := fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih hty₀
    have hty_eq := Val.ty_eq_of_substSym hty₀
    refine ⟨fun ℓ => by obtain ⟨x1, x2, x3⟩ := a1 ℓ; simp [Val.substSym, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, x1, x2, x3],
      by simpa [Val.substSym, Val.badInShared] using a2,
      by simp only [Val.substSym, Val.badLoanShrClean, a2, a3],
      fun ℓ τ => by obtain ⟨x4, x5⟩ := a4 ℓ τ; simp [Val.substSym, Val.badLoanShrTy, Val.badBorrowShrResTy, hty_eq, x4, x5],
      by simp only [Val.substSym, Val.noStackedLoanShr, a5, a6], by simp [Val.substSym, Val.outerLoanShr?],
      by simpa [Val.substSym, Val.isEnvVal] using a7⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [Val.substSym]

private theorem Val.substSym_countSym_zero {v w : Val} {σ : SymId}
    (hwz : w.countSym σ = 0) (hsz : w.sizeof = w.ty.sizeof) (hty : ValHasSymTy σ w.ty v) :
    (Val.substSym σ w v).countSym σ = 0 := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.substSym]
    split
    · exact hwz
    · rename_i hf
      by_cases he : σ' = σ
      · subst he; have hty' := hty τ' (by simp [valAllSymTys]); subst hty'
        rw [hsz] at hf; simp at hf
      · simp [Val.countSym, beq_false_of_ne (Ne.symm he)]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substSym, Val.countSym, ih₀ (fun τ' hm => hty τ' (by simp [valAllSymTys, hm])),
      ih₁ (fun τ' hm => hty τ' (by simp [valAllSymTys, hm]))]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substSym, Val.countSym] using ih (fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem Val.substSym_countSym_ne {v w : Val} {σ σ' : SymId} (hne : σ' ≠ σ) :
    (Val.substSym σ w v).countSym σ' ≤ v.countSym σ' + v.countSym σ * w.countSym σ' := by
  induction v with
  | sym σ₁ τ₁ | symB σ₁ τ₁ =>
    simp only [Val.substSym, Val.countSym]
    split
    · rename_i he; simp only [Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨rfl, _⟩
      simp [beq_false_of_ne hne]
    · simp only [Val.countSym]; omega
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.substSym, Val.countSym]; rw [Nat.add_mul]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substSym, Val.countSym] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.substSym, Val.countSym]

structure SubstPlainSpec (Ω : LLBCSharp.State) (σ : SymId) (w : Val) : Prop where
  hasSymTy : StateHasSymTy Ω σ w.ty
  absZero : absSumCnt (Val.countSym σ) Ω.abs = 0
  isPlain : w.isPlainVal = Bool.true
  sizeEq : w.sizeof = w.ty.sizeof
  countZero : w.countSym σ = 0
  countLe : ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ')

theorem State.substSym_wf {Ω : LLBCSharp.State} {σ : SymId} {w : Val}
    (hΩ : PartialStateWF Ω) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (hspec : SubstPlainSpec Ω σ w) :
    PartialStateWF (Ω.substSym σ w) ∧ (Ω.substSym σ w).UniqueLoanShr ∧
      (Ω.substSym σ w).LoanShrClean ∧ (Ω.substSym σ w).abs = Ω.abs ∧
      ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.substSym σ w).containsBorrowShrRes ℓ := by
  have hzero := Val.plainVal_counts_zero hspec.isPlain
  have habs : (Ω.substSym σ w).abs = Ω.abs := State.substSym_abs_eq_of_zero hspec.absZero
  have hany : ∀ f : Val → Nat, w.treeSum f = 0 →
      (∀ σ' τ', f (.sym σ' τ') = 0 ∧ f (.symB σ' τ') = 0) →
      (State.AnyValTree f (Ω.substSym σ w) ↔ State.AnyValTree f Ω) := fun f hfw hfb => by
    constructor <;> rintro (⟨id, u, hg, hp⟩ | hA)
    · rw [State.substSym_apply] at hg; cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v =>
        rw [hget] at hg; cases hg
        rw [Val.substSym_treeSum_eq hfw (fun σ' τ' => (hfb σ' τ').1) (fun σ' τ' => (hfb σ' τ').2)] at hp
        exact .inl ⟨id, v, hget, hp⟩
    · rw [habs] at hA; exact .inr hA
    · refine .inl ⟨id, Val.substSym σ w u, by rw [State.substSym_apply, hg]; rfl, ?_⟩
      rwa [Val.substSym_treeSum_eq hfw (fun σ' τ' => (hfb σ' τ').1) (fun σ' τ' => (hfb σ' τ').2)]
    · rw [← habs] at hA; exact .inr hA
  have hcnt : ∀ (cnt : Val → Nat), (∀ id v, Ω id = some v → cnt (Val.substSym σ w v) = cnt v) →
      (AtMostOneOf cnt Ω → AtMostOneOf cnt (Ω.substSym σ w)) ∧
      (IsZeroOf cnt Ω → IsZeroOf cnt (Ω.substSym σ w)) := fun cnt hceq => by
    refine ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨?_, ?_, ?_, ?_⟩, fun ⟨hz1, hz2⟩ => ⟨?_, by rwa [habs]⟩⟩
    · intro id u hg; rw [State.substSym_apply] at hg; cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v => rw [hget] at hg; cases hg; rw [hceq id v hget]; exact h1 id v hget
    · intro id₁ id₂ u₁ u₂ hne hg₁ hg₂ hp
      rw [State.substSym_apply] at hg₁ hg₂
      cases hget₁ : Ω id₁ <;> cases hget₂ : Ω id₂ <;> simp_all
      · rename_i v₁ v₂; subst hg₁ hg₂
        rw [hceq id₁ v₁ hget₁] at hp; rw [hceq id₂ v₂ hget₂]; exact h2 id₁ id₂ v₁ v₂ hne hget₁ hget₂ hp
    · rwa [habs]
    · rintro ⟨⟨id, u, hg, hp⟩, ha⟩; rw [habs] at ha; rw [State.substSym_apply] at hg
      cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v => rw [hget] at hg; cases hg; rw [hceq id v hget] at hp; exact h4 ⟨⟨id, v, hget, hp⟩, ha⟩
    · intro id u hg; rw [State.substSym_apply] at hg; cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v => rw [hget] at hg; cases hg; rw [hceq id v hget]; exact hz1 id v hget
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, habs, ?_⟩
  · unfold State.AllUniqueAbs; rw [habs]; exact hΩ.allUniqueAbs
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, hany _ (hzero.1 ℓ).1 (fun _ _ => ⟨rfl, rfl⟩),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        ((hany _ (hzero.1 ℓ).2.1 (fun _ _ => ⟨rfl, rfl⟩)).mp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        ((hany _ (hzero.1 ℓ).2.2.1 (fun _ _ => ⟨rfl, rfl⟩)).mp ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  · intro σ'; rw [atMostOneSym_iff]
    by_cases hσ : σ' = σ
    · subst hσ; refine AtMostOneOf.of_zero ⟨fun id u hg => ?_, ?_⟩
      · rw [State.substSym_apply] at hg; cases hget : Ω id with
        | none => rw [hget] at hg; cases hg
        | some v => rw [hget] at hg; cases hg; exact Val.substSym_countSym_zero hspec.countZero hspec.sizeEq (hspec.hasSymTy.1 id v hget)
      · rw [habs]; exact hspec.absZero
    · by_cases hwz : w.countSym σ' = 0
      · have hle : ∀ u, (Val.substSym σ w u).countSym σ' ≤ u.countSym σ' := fun u => by
          have := Val.substSym_countSym_ne (v := u) (w := w) hσ; rw [hwz, Nat.mul_zero, Nat.add_zero] at this; exact this
        have ⟨ha1, ha2, ha3, ha4⟩ := (atMostOneSym_iff).mp (hΩ.uniqueSym σ')
        refine ⟨fun id u hg => ?_, fun id₁ id₂ u₁ u₂ hne hg₁ hg₂ hp => ?_, by rwa [habs], ?_⟩
        · rw [State.substSym_apply] at hg; cases hget : Ω id <;> simp_all
          · subst hg; exact Nat.le_trans (hle _) (ha1 id _ hget)
        · rw [State.substSym_apply] at hg₁ hg₂; cases hget₁ : Ω id₁ <;> cases hget₂ : Ω id₂ <;> simp_all
          · rename_i v₁ v₂; subst hg₁ hg₂; have := Nat.le_trans hp (hle v₁); have := ha2 id₁ id₂ v₁ v₂ hne hget₁ hget₂ this; have := hle v₂; omega
        · rintro ⟨⟨id, u, hg, hp⟩, ha⟩; rw [habs] at ha; rw [State.substSym_apply] at hg
          cases hget : Ω id with
          | none => rw [hget] at hg; cases hg
          | some v => rw [hget] at hg; cases hg; exact ha4 ⟨⟨id, v, hget, Nat.le_trans hp (hle v)⟩, ha⟩
      · obtain ⟨hw1, hfr⟩ := hspec.countLe σ'
        have hz' := isZeroOf_countSym_of_freshSym (hfr (Nat.pos_of_ne_zero hwz))
        have hle : ∀ id v, Ω id = some v → (Val.substSym σ w v).countSym σ' ≤ v.countSym σ := fun id v hg => by
          have hne := Val.substSym_countSym_ne (v := v) (w := w) hσ
          have hz0 := hz'.1 id v hg
          have hmul := Nat.mul_le_mul_left (v.countSym σ) hw1
          omega
        have ⟨ha1, ha2, _, _⟩ := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
        refine ⟨fun id u hg => ?_, fun id₁ id₂ u₁ u₂ hne hg₁ hg₂ hp => ?_, by rw [habs, hz'.2]; omega, ?_⟩
        · rw [State.substSym_apply] at hg; cases hget : Ω id <;> simp_all
          · subst hg; exact Nat.le_trans (hle id _ hget) (ha1 id _ hget)
        · rw [State.substSym_apply] at hg₁ hg₂; cases hget₁ : Ω id₁ <;> cases hget₂ : Ω id₂ <;> simp_all
          · subst hg₁ hg₂; have := Nat.le_trans hp (hle id₁ _ hget₁); have := ha2 id₁ id₂ _ _ hne hget₁ hget₂ this; have := hle id₂ _ hget₂; omega
        · rintro ⟨_, ha⟩; rw [habs, hz'.2] at ha; omega
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact (hcnt _ (fun id v hg => ((Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id v hg)).1 ℓ).2.1)).1
      ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ))
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact (hcnt _ (fun id v hg => ((Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id v hg)).1 ℓ).2.2)).1
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ))
  · constructor
    · intro id u hg; rw [State.substSym_apply] at hg; cases hget : Ω id <;> simp_all
      subst hg; rw [(Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id _ hget)).2.2.2.2.1]; exact hΩ.noStackedLoanShr.1 id _ hget
    · intro A hA u hu; rw [habs] at hA; exact hΩ.noStackedLoanShr.2 A hA u hu
  · intro id u hg; rw [State.substSym_apply] at hg; cases hget : Ω id <;> simp_all
    subst hg; rw [(Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id _ hget)).2.2.2.2.2.2]; exact hΩ.envIsEnvVal id _ hget
  · intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
    exact ⟨τ_ref, (hcnt _ (fun id v hg => ((Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id v hg)).2.2.2.1 ℓ τ_ref).1)).2 hzl,
      (hcnt _ (fun id v hg => ((Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id v hg)).2.2.2.1 ℓ τ_ref).2)).2 hzb⟩
  · intro ℓ
    exact (hcnt _ (fun id v hg => ((Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id v hg)).1 ℓ).1)).1 (hu ℓ)
  · exact (hcnt _ (fun id v hg => (Val.substSym_counts_eq hspec.isPlain (hspec.hasSymTy.1 id v hg)).2.2.1)).2 hclean
  · intro ℓ hc; rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact (hany _ (hzero.1 ℓ).2.2.2.1 (fun _ _ => ⟨rfl, rfl⟩)).mpr hc

private theorem valAllSymTys_countSym_props {u : Val} {σ : SymId} :
    (∀ τ', (σ, τ') ∈ valAllSymTys u → 1 ≤ u.countSym σ) ∧
    (u.countSym σ ≤ 1 → ∀ τ₁ τ₂, (σ, τ₁) ∈ valAllSymTys u → (σ, τ₂) ∈ valAllSymTys u → τ₁ = τ₂) := by
  induction u with
  | sym σ' τ' | symB σ' τ' =>
    refine ⟨fun τ'' hm => ?_, fun _ τ₁ τ₂ h₁ h₂ => ?_⟩
    · simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; simp [Val.countSym]
    · simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
  | pair u₀ u₁ ih₀ ih₁ =>
    refine ⟨fun τ' hm => ?_, fun hle τ₁ τ₂ h₁ h₂ => ?_⟩
    · simp only [valAllSymTys, List.mem_append] at hm
      simp only [Val.countSym]
      rcases hm with h₀ | h₁
      · have := ih₀.1 τ' h₀; omega
      · have := ih₁.1 τ' h₁; omega
    · simp only [Val.countSym] at hle
      simp only [valAllSymTys, List.mem_append] at h₁ h₂
      rcases h₁ with a₁ | a₂ <;> rcases h₂ with b₁ | b₂
      · exact ih₀.2 (by omega) τ₁ τ₂ a₁ b₁
      · have := ih₀.1 τ₁ a₁; have := ih₁.1 τ₂ b₂; omega
      · have := ih₁.1 τ₁ a₂; have := ih₀.1 τ₂ b₁; omega
      · exact ih₁.2 (by omega) τ₁ τ₂ a₂ b₂
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨fun _ h => by simp [valAllSymTys] at h, fun _ _ _ h => by simp [valAllSymTys] at h⟩

theorem SubstPlainSpec.of_isZeroOf_countSym {Ω : LLBCSharp.State} {σ : SymId} {w : Val}
    (hz : IsZeroOf (Val.countSym σ) Ω) (hpl : w.isPlainVal = Bool.true) (hsz : w.sizeof = w.ty.sizeof)
    (hcz : w.countSym σ = 0) (hle : ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ')) :
    SubstPlainSpec Ω σ w :=
  ⟨⟨fun id v hg τ' hm => absurd (valAllSymTys_countSym_props.1 τ' hm) (by have := hz.1 id v hg; omega),
    fun A hA v hv τ' hm => absurd (valAllSymTys_countSym_props.1 τ' hm) (by have := absSumCnt_mem_eq_zero hz.2 hA hv; omega)⟩,
   hz.2, hpl, hsz, hcz, hle⟩

theorem ResolvePlace.mut_to_imm {Ω : LLBCSharp.State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .mut p h) : ResolvePlace Ω .imm p h := by
  refine @ResolvePlace.rec Ω (fun k p h _ => k = .mut → ResolvePlace Ω .imm p h)
    (fun k p h _ => k = .mut → ResolvePlaceIn Ω .imm p h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ hres rfl
  · intro _ _ _ hdom _; exact .base hdom
  · intro _ _ _ _ _ _ hl ih hk; exact .projPairFst (ih hk) hl
  · intro _ _ _ _ _ _ hl hs ih hk; exact .projPairSnd (ih hk) hl hs
  · intro _ _ _ _ _ _ hl ih hk; exact .projSumLeft (ih hk) hl
  · intro _ _ _ _ _ _ hl ih hk; exact .projSumRight (ih hk) hl
  · intro _ _ _ _ _ _ _ hl ih hk; exact .derefMutBorrow (.inl rfl) (ih hk) hl
  · intro _ _ _ _ _ _ _ _ _ _ hk; cases hk
  · intro _ _ _ _ ih hk; exact .sub (ih hk)
  · intro _ _ _ _ _ _ _ hk; cases hk

inductive EvalOpNoShr (m : SymMode) : LLBCSharp.State → Operand → Val → LLBCSharp.State → Prop where
  | const (Ω : LLBCSharp.State) (l : Lit) : EvalOpNoShr m Ω (.lit l) (.lit l) Ω
  | move {Ω Ω' : LLBCSharp.State} {p : Place} {h : Hole} {v : Val} :
    ResolvePlace Ω .mov p h → Ω.lookup h = some v → v.canMove = Bool.true →
    Ω.update h (.bot p.ty) = some Ω' → v.sizeof = p.ty.sizeof →
    EvalOpNoShr m Ω (.move p) v Ω'
  | copy {Ω : LLBCSharp.State} {p : Place} {h : Hole} {v v' : Val} :
    ResolvePlace Ω .mut p h → Ω.lookup h = some v → v.sizeof = p.ty.sizeof →
    valHasNoLoanShr v = Bool.true → CopyVal m Ω v v' →
    EvalOpNoShr m Ω (.copy p) v' Ω
  | sumLeft {Ω Ω' : LLBCSharp.State} {op : Operand} {τ₁ : Ty} {v : Val} :
    EvalOpNoShr m Ω op v Ω' → EvalOpNoShr m Ω (.left op τ₁) (.left v τ₁) Ω'
  | sumRight {Ω Ω' : LLBCSharp.State} {op : Operand} {τ₀ : Ty} {v : Val} :
    EvalOpNoShr m Ω op v Ω' → EvalOpNoShr m Ω (.right op τ₀) (.right v τ₀) Ω'
  | pair {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {op₀ op₁ : Operand} {v₀ v₁ : Val} :
    EvalOpNoShr m Ω₀ op₀ v₀ Ω₁ → EvalOpNoShr m Ω₁ op₁ v₁ Ω₂ →
    (∀ σ, v₀.containsSym σ = Bool.true →
      (∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false) → v₁.containsSym σ = Bool.false) →
    EvalOpNoShr m Ω₀ (.pair op₀ op₁) (.pair v₀ v₁) Ω₂

theorem EvalOpNoShr.to_evalOp {m : SymMode} {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val}
    (h : EvalOpNoShr m Ω op v Ω') : EvalOp m Ω op v Ω' := by
  induction h with
  | const _ l => exact .const l
  | move hr hl hc hu hs => exact .move hr hl hc hu hs
  | copy hr hl hs _ hc => exact .copy (.mk (ResolvePlace.mut_to_imm hr) hl hs) hc
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hd ih₀ ih₁ => exact .pair ih₀ ih₁ hd

inductive EvalRvalNoShr (m : SymMode) : LLBCSharp.State → Rval → Val → LLBCSharp.State → Prop where
  | op {Ω Ω' : LLBCSharp.State} {o : Operand} {v : Val} :
    EvalOpNoShr m Ω o v Ω' → EvalRvalNoShr m Ω (.op o) v Ω'
  | mutBorrow {Ω Ω' : LLBCSharp.State} {p : Place} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} :
    ResolvePlace Ω .mut p h → Ω.lookup h = some v → v.canTakeMutBor = Bool.true →
    Ω.FreshLoan ℓ → Ω.update h (.loanMut ℓ τ) = some Ω' → v.sizeof = τ.sizeof →
    EqUpToRegions v.ty τ → EvalRvalNoShr m Ω (.mutBorrow p) (.borrowMut ℓ v) Ω'
  | unOpNeg {Ω Ω' : LLBCSharp.State} {o : Operand} {n : Int} :
    EvalOpNoShr m Ω o (.int n) Ω' → EvalRvalNoShr m Ω (.unop .neg o) (.int (-n)) Ω'
  | unOpNot {Ω Ω' : LLBCSharp.State} {o : Operand} {b : Bool} :
    EvalOpNoShr m Ω o (.lit (.bool b)) Ω' → EvalRvalNoShr m Ω (.unop .not o) (.lit (.bool !b)) Ω'
  | binOpAdd {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {o₀ o₁ : Operand} {n₀ n₁ : Int} :
    EvalOpNoShr m Ω₀ o₀ (.int n₀) Ω₁ → EvalOpNoShr m Ω₁ o₁ (.int n₁) Ω₂ →
    EvalRvalNoShr m Ω₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) Ω₂
  | binOpSub {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {o₀ o₁ : Operand} {n₀ n₁ : Int} :
    EvalOpNoShr m Ω₀ o₀ (.int n₀) Ω₁ → EvalOpNoShr m Ω₁ o₁ (.int n₁) Ω₂ →
    EvalRvalNoShr m Ω₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) Ω₂
  | binOpMul {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {o₀ o₁ : Operand} {n₀ n₁ : Int} :
    EvalOpNoShr m Ω₀ o₀ (.int n₀) Ω₁ → EvalOpNoShr m Ω₁ o₁ (.int n₁) Ω₂ →
    EvalRvalNoShr m Ω₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) Ω₂
  | binOpLe {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {o₀ o₁ : Operand} {n₀ n₁ : Int} :
    EvalOpNoShr m Ω₀ o₀ (.int n₀) Ω₁ → EvalOpNoShr m Ω₁ o₁ (.int n₁) Ω₂ →
    EvalRvalNoShr m Ω₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) Ω₂
  | binOpEq {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {o₀ o₁ : Operand} {n₀ n₁ : Int} :
    EvalOpNoShr m Ω₀ o₀ (.int n₀) Ω₁ → EvalOpNoShr m Ω₁ o₁ (.int n₁) Ω₂ →
    EvalRvalNoShr m Ω₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) Ω₂
  | unOpNegSym {Ω Ω' : LLBCSharp.State} {o : Operand} {σ σ' : SymId} :
    (m = .llbcPlus ∨ m = .llbcSharp) → EvalOpNoShr m Ω o (.sym σ .int) Ω' → Ω'.FreshSym σ' →
    EvalRvalNoShr m Ω (.unop .neg o) (.sym σ' .int) Ω'
  | unOpNotSym {Ω Ω' : LLBCSharp.State} {o : Operand} {σ σ' : SymId} :
    (m = .llbcPlus ∨ m = .llbcSharp) → EvalOpNoShr m Ω o (.sym σ .bool) Ω' → Ω'.FreshSym σ' →
    EvalRvalNoShr m Ω (.unop .not o) (.sym σ' .bool) Ω'
  | binOpArithSym {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {bop : BinOp} {o₀ o₁ : Operand}
    {v₀ v₁ : Val} {σ' : SymId} :
    (m = .llbcPlus ∨ m = .llbcSharp) → (bop = .add ∨ bop = .sub ∨ bop = .mul) →
    EvalOpNoShr m Ω₀ o₀ v₀ Ω₁ → EvalOpNoShr m Ω₁ o₁ v₁ Ω₂ →
    v₀.isIntOrSymInt = Bool.true → v₁.isIntOrSymInt = Bool.true →
    (v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false) → Ω₂.FreshSym σ' →
    EvalRvalNoShr m Ω₀ (.binop bop o₀ o₁) (.sym σ' .int) Ω₂
  | binOpCmpSym {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {bop : BinOp} {o₀ o₁ : Operand}
    {v₀ v₁ : Val} {σ' : SymId} :
    (m = .llbcPlus ∨ m = .llbcSharp) → (bop = .le ∨ bop = .eq) →
    EvalOpNoShr m Ω₀ o₀ v₀ Ω₁ → EvalOpNoShr m Ω₁ o₁ v₁ Ω₂ →
    v₀.isIntOrSymInt = Bool.true → v₁.isIntOrSymInt = Bool.true →
    (v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false) → Ω₂.FreshSym σ' →
    EvalRvalNoShr m Ω₀ (.binop bop o₀ o₁) (.sym σ' .bool) Ω₂

theorem State.update_get?_none_of_none {Ω Ω' : LLBCSharp.State} {h : Hole} {w : Val}
    {id : Ident} (hupd : Ω.update h w = some Ω') (hnone : Ω' id = none) : Ω id = none := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update] at hupd; cases hupd
    by_cases heq : id = i
    · subst heq; simp at hnone
    · rwa [State.set_ne _ _ heq] at hnone
  | abs _ _ =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    cases hupd; exact hnone
  | step h δ ih =>
    cases δ <;> dsimp only [State.update] at hupd <;>
      cases hl : Ω.lookup h <;> simp only [hl] at hupd <;> try contradiction
    all_goals cases ‹Val› <;> simp only at hupd <;> try contradiction
    all_goals exact ih hupd hnone

private theorem anyValTree_of_set_none {f : Val → Nat} {Ω : LLBCSharp.State} {id : Ident} {w : Val}
    (hnone : Ω id = none) (h : State.AnyValTree f Ω) : State.AnyValTree f (Ω.set id w) := by
  rcases h with ⟨id', u, hg, hp⟩ | hA
  · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
    exact .inl ⟨id', u, by rwa [State.set_ne _ _ hne], hp⟩
  · exact .inr hA

theorem PartialStateWF.of_set_none {Ω : LLBCSharp.State} {id : Ident} {w : Val}
    (hnone : Ω id = none) (h : PartialStateWF (Ω.set id w)) : PartialStateWF Ω := by
  refine ⟨h.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := h.noMixedLoans ℓ ((State.containsLoanShr_iff_anyValTree _ ℓ).mpr (anyValTree_of_set_none hnone hshr))
    exact ⟨fun hm => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (anyValTree_of_set_none hnone
        ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm))),
      fun hb => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (anyValTree_of_set_none hnone
        ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hb)))⟩
  · intro σ; rw [atMostOneSym_iff]; exact ((atMostOneSym_iff).mp (h.uniqueSym σ)).of_set_none hnone
  · intro ℓ; rw [atMostOneLoanMut_iff]; exact ((atMostOneLoanMut_iff).mp (h.uniqueLoanMut ℓ)).of_set_none hnone
  · intro ℓ; rw [atMostOneBorrowMut_iff]; exact ((atMostOneBorrowMut_iff).mp (h.uniqueBorrowMut ℓ)).of_set_none hnone
  · refine ⟨fun id' u hg => ?_, h.noStackedLoanShr.2⟩
    have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
    exact h.noStackedLoanShr.1 id' u (by rwa [State.set_ne _ _ hne])
  · intro id' u hg
    have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
    exact h.envIsEnvVal id' u (by rwa [State.set_ne _ _ hne])
  · intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := h.sharedLoansTyped ℓ
    refine ⟨τ_ref, ⟨fun id' u hg => ?_, hzl.2⟩, ⟨fun id' u hg => ?_, hzb.2⟩⟩
    · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
      exact hzl.1 id' u (by rwa [State.set_ne _ _ hne])
    · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
      exact hzb.1 id' u (by rwa [State.set_ne _ _ hne])

private theorem Val.containsLoan_of_containsLoanShr {ℓ : Loan} {v : Val}
    (h : v.containsLoanShr ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanShr _ _ ih =>
    simp only [Val.containsLoanShr, Val.containsLoan, Bool.or_eq_true] at h ⊢
    exact h.imp id ih
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Val.containsLoan, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih => simp only [Val.containsLoanShr, Val.containsLoan, Bool.or_eq_true] at h ⊢; exact .inr (ih h)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsLoanShr] at h

private theorem State.not_containsLoanShr_of_freshLoan {Ω : LLBCSharp.State} {ℓ : Loan}
    (hfr : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanShr ℓ := fun hshr => hfr <| by
  rcases hshr with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
  · exact .inl ⟨id, v, hg, Val.containsLoan_of_containsLoanShr hc⟩
  · refine .inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
    obtain ⟨v, hv, hcv⟩ := hc
    exact .inl ⟨v, hv, Val.containsLoan_of_containsLoanShr hcv⟩

private theorem PartialStateWF.mutBorrow_aux {Ω Ω' : LLBCSharp.State} {p : Place} {h : Hole}
    {v : Val} {ℓ : Loan} {τ : Ty} (hΩ : PartialStateWF Ω) (hres : ResolvePlace Ω .mut p h)
    (hlook : Ω.lookup h = some v) (hcan : v.canTakeMutBor = Bool.true)
    (hfr : Ω.FreshLoan ℓ) (hupd : Ω.update h (.loanMut ℓ τ) = some Ω') :
    PartialStateWF Ω' ∧ ∀ id : Ident, Ω' id = none → PartialStateWF (Ω'.set id (.borrowMut ℓ v)) := by
  have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
  have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hcan
  have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hcan
  have hz_cnt_mut := Val.countLoanMut_eq_zero_of_canTakeMutBor hcan
  have hnot_shr := State.not_containsLoanShr_of_freshLoan hfr
  have hfr_lm := isZeroOf_countLoanMut_of_freshLoan hfr
  have hfr_bm := isZeroOf_countBorrowMut_of_freshLoan hfr
  have hall' : Ω'.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hΩ.allUniqueAbs
  have hnotShr : h.insideSharedValue = Bool.false := ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
  have hbad_v : ∀ ℓ' τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ' τ_ref) Ω → v.badBorrowShrResTy ℓ' τ_ref = 0 :=
    fun ℓ' τ_ref hzb => Classical.byContradiction fun hne =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook huniq (Nat.pos_of_ne_zero hne) hzb
  have hbad_upd : ∀ ℓ' τ_ref, IsZeroOf (Val.badLoanShrTy ℓ' τ_ref) Ω →
      IsZeroOf (Val.badBorrowShrResTy ℓ' τ_ref) Ω →
      IsZeroOf (Val.badLoanShrTy ℓ' τ_ref) Ω' ∧ IsZeroOf (Val.badBorrowShrResTy ℓ' τ_ref) Ω' :=
    fun ℓ' τ_ref hzl hzb =>
      ⟨isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inl hnotShr) (by simp [Val.badLoanShrTy]),
       IsZeroOf.of_hole_update_zero (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hzb hlook hupd huniq rfl⟩
  have hΩ' : PartialStateWF Ω' := by
    refine ⟨hall', ?_, ?_, ?_, ?_,
      hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl),
      hΩ.envIsEnvVal.of_update hupd (fun _ => rfl),
      fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
        let ⟨hzl', hzb'⟩ := hbad_upd ℓ' τ_ref hzl hzb; ⟨τ_ref, hzl', hzb'⟩⟩
    · intro ℓ' hshr
      have hshr_Ω : Ω.containsLoanShr ℓ' := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h' | hlm
        · exact h'
        · simp [Val.treeSum, fLoanShr] at hlm
      have hne : ℓ' ≠ ℓ := fun e => hnot_shr (e ▸ hshr_Ω)
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
      refine ⟨fun hm => hlm ?_, fun hb => hbm ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree] at hm ⊢
        rcases State.AnyValTree.of_update hupd hm with h' | hlm'
        · exact h'
        · simp [Val.treeSum, fLoanMut, beq_false_of_ne hne] at hlm'
      · rw [State.containsBorrowMut_iff_anyValTree] at hb ⊢
        rcases State.AnyValTree.of_update hupd hb with h' | hbm'
        · exact h'
        · simp [Val.treeSum, fBorMut] at hbm'
    · intro σ; rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le (valStepAdditive_countSym σ)
        hlook hupd huniq (Nat.zero_le _)
    · intro ℓ'; rw [atMostOneLoanMut_iff]
      by_cases heq : ℓ' = ℓ
      · subst heq; exact AtMostOneOf.of_zero_update (valStepAdditive_countLoanMut ℓ') hfr_lm hlook hupd huniq
          (by simp [Val.countLoanMut])
      · exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
          hlook hupd huniq (by simp [Val.countLoanMut, beq_false_of_ne heq])
    · intro ℓ'; rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
        hlook hupd huniq (Nat.zero_le _)
  have hbad_l_v : ∀ ℓ' τ_ref, v.badLoanShrTy ℓ' τ_ref = 0 := fun ℓ' τ_ref => by
    have aux : ∀ w : Val, w.canTakeMutBor = Bool.true → w.badLoanShrTy ℓ' τ_ref = 0 := by
      intro w hw; induction w with
      | loanShr => simp [Val.canTakeMutBor] at hw
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih hw
      | pair _ _ ih₀ ih₁ =>
        simp only [Val.canTakeMutBor, Bool.and_eq_true] at hw
        simp [Val.badLoanShrTy, ih₀ hw.1, ih₁ hw.2]
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
    exact aux v hcan
  have hcnt_bm_eq : ∀ (ℓ' : Loan) (w : Val), w.countBorrowMut ℓ' = w.treeSum (fBorMut ℓ') := by
    intro ℓ' w; induction w with
    | borrowMut ℓ₀ u ih => simp [Val.countBorrowMut, Val.treeSum, fBorMut, ih]
    | pair _ _ ih₀ ih₁ => simp [Val.countBorrowMut, Val.treeSum, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => simp [Val.countBorrowMut, Val.treeSum, fBorMut, ih]
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
      simp [Val.countBorrowMut, Val.treeSum, fBorMut]
  refine ⟨hΩ', fun id hnone => ?_⟩
  refine ⟨hall', ?_, ?_, ?_, ?_,
    hΩ'.noStackedLoanShr.set id (by simpa [Val.noStackedLoanShr] using hΩ.noStackedLoanShr.of_lookup hlook),
    hΩ'.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hcan),
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      let ⟨hzl', hzb'⟩ := hbad_upd ℓ' τ_ref hzl hzb
      ⟨τ_ref, hzl'.of_set_zero_general id (by simpa [Val.badLoanShrTy] using hbad_l_v ℓ' τ_ref),
        hzb'.of_set_zero_general id (by simpa [Val.badBorrowShrResTy] using hbad_v ℓ' τ_ref hzb)⟩⟩
  · intro ℓ' hshr
    rw [State.containsLoanShr_iff_anyValTree,
      State.anyValTree_set_of_treeSum_zero hnone (by simp [Val.treeSum, fLoanShr, hz_shr ℓ']),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h' | hlm
      · exact h'
      · simp [Val.treeSum, fLoanShr] at hlm
    have hne : ℓ' ≠ ℓ := fun e => hnot_shr (e ▸ hshr_Ω)
    obtain ⟨_, hbm_orig⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    obtain ⟨hlm', hbm'⟩ := hΩ'.noMixedLoans ℓ' hshr
    refine ⟨by rw [State.containsLoanMut_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone (by simp [Val.treeSum, fLoanMut, hz_mut ℓ']),
        ← State.containsLoanMut_iff_anyValTree]; exact hlm', fun hb => ?_⟩
    rw [State.containsBorrowMut_iff_anyValTree] at hb
    rcases hb with ⟨id', w, hid', hc⟩ | hA
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hid'; cases hid'
        simp [Val.treeSum, fBorMut, beq_false_of_ne hne] at hc
        exact hbm_orig ((State.containsBorrowMut_iff_anyValTree _ ℓ').mpr (State.AnyValTree.of_lookup hlook hc))
      · rw [State.set_ne _ _ heq] at hid'
        exact hbm' ((State.containsBorrowMut_iff_anyValTree _ ℓ').mpr (.inl ⟨id', w, hid', hc⟩))
    · exact hbm' ((State.containsBorrowMut_iff_anyValTree _ ℓ').mpr (.inr hA))
  · intro σ; rw [atMostOneSym_iff]
    exact AtMostOneOf.of_move_to_set (valStepAdditive_countSym σ) ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))
      hlook hupd huniq rfl hnone (by simp [Val.countSym])
  · intro ℓ'; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ'.uniqueLoanMut ℓ')).of_set_zero hnone (by simpa [Val.countLoanMut] using hz_cnt_mut ℓ')
  · intro ℓ'; rw [atMostOneBorrowMut_iff]
    by_cases heq : ℓ' = ℓ
    · subst heq
      have hz' := IsZeroOf.of_update_zero (valStepAdditive_countBorrowMut ℓ') hfr_bm hlook hupd huniq rfl
      have hvb : v.countBorrowMut ℓ' = 0 := Classical.byContradiction fun hne => by
        have hpos : 1 ≤ v.treeSum (fBorMut ℓ') := by rw [← hcnt_bm_eq]; omega
        exact (isZeroOf_countBorrowMut_iff.mp hfr_bm)
          ((State.containsBorrowMut_iff_anyValTree _ ℓ').mpr (State.AnyValTree.of_lookup hlook hpos))
      exact AtMostOneOf.of_zero_set hz' id (by simp [Val.countBorrowMut, hvb])
    · exact AtMostOneOf.of_move_to_set (valStepAdditive_countBorrowMut ℓ')
        ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')) hlook hupd huniq rfl hnone
        (by simp [Val.countBorrowMut, beq_false_of_ne heq])

theorem EvalRvalNoShr.preserves_partialWF {m : SymMode} {Ω Ω' : LLBCSharp.State} {rv : Rval} {v : Val}
    (hΩ : PartialStateWF Ω) (hrv : EvalRvalNoShr m Ω rv v Ω') :
    PartialStateWF Ω' ∧ ∀ id : Ident, Ω' id = none → PartialStateWF (Ω'.set id v) := by
  cases hrv with
  | op h => exact EvalOp.preserves_partialWF hΩ h.to_evalOp
  | mutBorrow hr hl hc hfr hu _ _ => exact hΩ.mutBorrow_aux hr hl hc hfr hu
  | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    have hΩ' := (EvalOp.preserves_partialWF hΩ h.to_evalOp).1
    refine ⟨hΩ', fun id _ => ?_⟩
    first | exact hΩ'.set_lit id _ | exact hΩ'.set_fresh_sym ‹_› id _
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    have hΩ' := (EvalOp.preserves_partialWF (EvalOp.preserves_partialWF hΩ h₀.to_evalOp).1 h₁.to_evalOp).1
    refine ⟨hΩ', fun id _ => ?_⟩
    first | exact hΩ'.set_lit id _ | exact hΩ'.set_fresh_sym ‹_› id _

/-! ### General `EvalRval` & `Assign` WF Preservation (`AssignWF`) -/

theorem StateRelCoreI.preserves_partialWF {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (hΩ : PartialStateWF Ω_l) : PartialStateWF Ω_r :=
  ⟨hrel.preserves_allUniqueAbs hΩ.allUniqueAbs,
   hrel.preserves_noMixedLoans hΩ.noMixedLoans,
   hrel.preserves_uniqueSym hΩ.uniqueSym,
   hrel.preserves_uniqueLoanMut hΩ.uniqueLoanMut,
   hrel.preserves_uniqueBorrowMut hΩ.uniqueBorrowMut,
   hrel.preserves_noStackedLoanShr hΩ.noStackedLoanShr,
   hrel.preserves_envIsEnvVal hΩ.envIsEnvVal,
   hrel.preserves_sharedLoansTyped hΩ.allUniqueAbs hΩ.sharedLoansTyped⟩

theorem PartialStateWF.set_borrowShr {Ω : State} (hΩ : PartialStateWF Ω) (id : Ident)
    {ℓ : Loan} {τ : Ty}
    (hlook_loan : ∃ h₀ w, Ω.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty τ) :
    PartialStateWF (Ω.set id (.borrowShr ℓ τ)) := by
  refine hΩ.set_of_zero_loans id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun σ => (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero_general id rfl))
    (fun _ => rfl) (fun _ => rfl) rfl ?_
  intro ℓ' τ_ref hz_l _
  simp only [Val.badBorrowShrResTy]
  by_cases hEq : ℓ' = ℓ
  · subst hEq
    obtain ⟨h₀, w, hlook₀, hty_w⟩ := hlook_loan
    have hty_ref := eqUpToRegions_of_isZeroOf_badLoanShrTy hz_l (hΩ.allUniqueAbs.uniqueAbsIn h₀) hlook₀
    have hτ : EqUpToRegions τ τ_ref := hty_w.symm.trans hty_ref
    simp [hτ]
  · simp [beq_false_of_ne hEq]

theorem PartialStateWF.set_borrowRes {Ω : State} (hΩ : PartialStateWF Ω) (id : Ident)
    {ℓ : Loan} {τ : Ty}
    (hlook_loan : ∃ h₀ w, Ω.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty τ) :
    PartialStateWF (Ω.set id (.borrowRes ℓ τ)) := by
  refine hΩ.set_of_zero_loans id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun σ => (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero_general id rfl))
    (fun _ => rfl) (fun _ => rfl) rfl ?_
  intro ℓ' τ_ref hz_l _
  simp only [Val.badBorrowShrResTy]
  by_cases hEq : ℓ' = ℓ
  · subst hEq
    obtain ⟨h₀, w, hlook₀, hty_w⟩ := hlook_loan
    have hty_ref := eqUpToRegions_of_isZeroOf_badLoanShrTy hz_l (hΩ.allUniqueAbs.uniqueAbsIn h₀) hlook₀
    have hτ : EqUpToRegions τ τ_ref := hty_w.symm.trans hty_ref
    simp [hτ]
  · simp [beq_false_of_ne hEq]

theorem PartialStateWF.sharedLoanStep {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {v v' : Val} {ℓ : Loan} (hΩ : PartialStateWF Ω)
    (hres : ResolvePlace Ω k p h) (hlook : Ω.lookup h = some v)
    (hvalid : v.canTakeImmBor = Bool.true) (hloan : SharedLoanStep Ω v v' ℓ)
    (hupd : Ω.update h v' = some Ω') :
    PartialStateWF Ω' ∧ ∃ h₀ w, Ω'.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty v.ty := by
  have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
  have hlook_loan : ∃ h₀ w, Ω'.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty v.ty := by
    rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨h, v'', State.lookup_of_update hupd, .refl _⟩
    · exact ⟨h, v, State.lookup_of_update hupd, .refl _⟩
  refine ⟨?_, hlook_loan⟩
  rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
  · have hself := State.update_self_of_lookup_uniqueAbsIn huniq hlook
    rw [hself] at hupd
    injection hupd with heq
    subst heq
    exact hΩ
  · have hnotStep : ∀ h', h ≠ .step h' .loanShr := fun h' heq =>
      ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
        (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hall := hΩ.allUniqueAbs
      unfold State.AllUniqueAbs at hall ⊢; rwa [State.abs_map_absId_update hupd]
    · intro ℓ' hshr
      have hlm_imp : Ω'.containsLoanMut ℓ' → Ω.containsLoanMut ℓ' := by
        intro hm; rw [State.containsLoanMut_iff_anyValTree] at hm ⊢
        rcases State.AnyValTree.of_update hupd hm with h0 | hv
        · exact h0
        · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook hv
      have hbm_imp : Ω'.containsBorrowMut ℓ' → Ω.containsBorrowMut ℓ' := by
        intro hm; rw [State.containsBorrowMut_iff_anyValTree] at hm ⊢
        rcases State.AnyValTree.of_update hupd hm with h0 | hv
        · exact h0
        · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook hv
      by_cases heq : ℓ' = ℓ
      · subst heq
        exact ⟨fun hm => hfresh (State.containsLoan_of_containsLoanMut (hlm_imp hm)),
          fun hm => hfresh (State.containsLoan_of_containsBorrowMut (hbm_imp hm))⟩
      · have hbeq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne heq
        have hshr_l : Ω.containsLoanShr ℓ' := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases State.AnyValTree.of_update hupd hshr with h0 | hv
          · exact h0
          · simp only [Val.treeSum, fLoanShr, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook hv
        exact ⟨fun hm => (hΩ.noMixedLoans ℓ' hshr_l).1 (hlm_imp hm),
          fun hm => (hΩ.noMixedLoans ℓ' hshr_l).2 (hbm_imp hm)⟩
    · intro σ'
      rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_update_le (valStepAdditive_countSym σ')
        hlook hupd huniq (Nat.le_refl _)
    · intro ℓ'
      rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
        hlook hupd huniq (Nat.le_refl _)
    · intro ℓ'
      rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
        hlook hupd huniq (Nat.le_refl _)
    · have hv_ns : v.noStackedLoanShr = Bool.true := hΩ.noStackedLoanShr.of_lookup hlook
      have hv_out : v.outerLoanShr?.isNone = Bool.true :=
        Val.outerLoanShr?_isNone_iff.mpr (fun ℓ₀ w hw => hnot ℓ₀ w hw)
      exact hΩ.noStackedLoanShr.of_update hupd (by simp [Val.noStackedLoanShr, hv_out, hv_ns])
        (Or.inr hnotStep)
    · exact hΩ.envIsEnvVal.of_update hupd (fun hna => by
        simpa [Val.isEnvVal] using hΩ.envIsEnvVal.of_lookup hlook hna)
    · intro ℓ'; by_cases hEq : ℓ' = ℓ
      · subst hEq; obtain ⟨hzl, hzb⟩ := isZeroOf_badShr_of_freshLoan hfresh v.ty
        exact ⟨v.ty, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _))
            (by simp [Val.badLoanShrTy, EqUpToRegions.refl]),
          hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' v.ty) hlook hupd huniq (Nat.le_refl _)⟩
      · obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
        exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _))
            (by simp [Val.badLoanShrTy, beq_false_of_ne hEq]),
          hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.le_refl _)⟩

theorem EvalRval.preserves_partialWF {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : PartialStateWF Ω) (hrv : EvalRval m Ω rv v Ω') :
    PartialStateWF Ω' ∧ ∀ id : Ident, Ω' id = none → PartialStateWF (Ω'.set id v) := by
  cases hrv with
  | op h => exact EvalOp.preserves_partialWF hΩ h
  | mutBorrow hr hl hc hfr hu hs ht =>
    exact EvalRvalNoShr.preserves_partialWF (m := m) hΩ (.mutBorrow hr hl hc hfr hu hs ht)
  | sharedBorrow hres hlook hvalid hloan hupd _ =>
    obtain ⟨hΩ', hl⟩ := hΩ.sharedLoanStep hres hlook hvalid hloan hupd
    exact ⟨hΩ', fun id _ => hΩ'.set_borrowShr id hl⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    obtain ⟨hΩ', hl⟩ := hΩ.sharedLoanStep hres hlook hvalid hloan hupd
    exact ⟨hΩ', fun id _ => hΩ'.set_borrowRes id hl⟩
  | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    have hΩ' := (EvalOp.preserves_partialWF hΩ h).1
    refine ⟨hΩ', fun id _ => ?_⟩
    first | exact hΩ'.set_lit id _ | exact hΩ'.set_fresh_sym ‹_› id _
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    have hΩ' := (EvalOp.preserves_partialWF (EvalOp.preserves_partialWF hΩ h₀).1 h₁).1
    refine ⟨hΩ', fun id _ => ?_⟩
    first | exact hΩ'.set_lit id _ | exact hΩ'.set_fresh_sym ‹_› id _

private theorem aw_listSumCnt_mem_eq_zero {cnt : Val → Nat} {vs : List Val}
    (hz : listSumCnt cnt vs = 0) {v : Val} (hv : v ∈ vs) : cnt v = 0 := by
  induction vs with
  | nil => cases hv
  | cons x xs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hv with rfl | hx
    · omega
    · exact ih (by simp only [listSumCnt] at hz ⊢; omega) hx

private theorem aw_absSumCnt_mem_eq_zero {cnt : Val → Nat} {As : List RegionAbs}
    (hz : absSumCnt cnt As = 0) {A : RegionAbs} (hA : A ∈ As) {v : Val} (hv : v ∈ A.vals) : cnt v = 0 := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hA with rfl | hB
    · exact aw_listSumCnt_mem_eq_zero (by omega) hv
    · exact ih (by simp only [absSumCnt]; omega) hB

private theorem aw_anyValTree_of_set_none {f : Val → Nat} {Ω : State} {id : Ident} {w : Val}
    (hnone : Ω id = none) (h : State.AnyValTree f Ω) : State.AnyValTree f (Ω.set id w) := by
  rcases h with ⟨id', u, hg, hp⟩ | hA
  · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
    exact .inl ⟨id', u, by rwa [State.set_ne _ _ hne], hp⟩
  · exact .inr hA

private theorem aw_lookup_zero_of_mono {cnt : Val → Nat}
    (hp : ∀ a b, cnt a ≤ cnt (.pair a b) ∧ cnt b ≤ cnt (.pair a b))
    (hl : ∀ a τ, cnt a ≤ cnt (.left a τ)) (hr : ∀ a τ, cnt a ≤ cnt (.right a τ))
    (hb : ∀ ℓ a, cnt a ≤ cnt (.borrowMut ℓ a)) (hs : ∀ ℓ a, cnt a ≤ cnt (.loanShr ℓ a))
    {Ω : State} {h : Hole} {u : Val} (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u) :
    cnt u = 0 := by
  induction h generalizing u with
  | id i => exact hz.1 i u hlook
  | abs a idx =>
    dsimp only [State.lookup] at hlook
    cases hfa : Ω.findAbs? a with
    | none => simp [hfa] at hlook
    | some A =>
      simp only [hfa] at hlook
      exact aw_absSumCnt_mem_eq_zero hz.2 (List.mem_of_find?_eq_some hfa) (List.mem_of_getElem? hlook)
  | step h δ ih =>
    cases δ <;> dsimp only [State.lookup] at hlook <;> cases hup : Ω.lookup h with
    | none => simp [hup] at hlook
    | some w =>
      rw [hup] at hlook
      have hw0 := ih hup
      cases w <;> simp at hlook <;> try contradiction
      all_goals subst hlook
      all_goals first
        | exact Nat.le_zero.mp (Nat.le_trans (hp _ _).1 (Nat.le_of_eq hw0))
        | exact Nat.le_zero.mp (Nat.le_trans (hp _ _).2 (Nat.le_of_eq hw0))
        | exact Nat.le_zero.mp (Nat.le_trans (hl _ _) (Nat.le_of_eq hw0))
        | exact Nat.le_zero.mp (Nat.le_trans (hr _ _) (Nat.le_of_eq hw0))
        | exact Nat.le_zero.mp (Nat.le_trans (hb _ _) (Nat.le_of_eq hw0))
        | exact Nat.le_zero.mp (Nat.le_trans (hs _ _) (Nat.le_of_eq hw0))

private theorem aw_lookup_badLoanShrTy_zero {Ω : State} {h : Hole} {u : Val} {ℓ : Loan} {τ : Ty}
    (hz : IsZeroOf (Val.badLoanShrTy ℓ τ) Ω) (hlook : Ω.lookup h = some u) :
    u.badLoanShrTy ℓ τ = 0 :=
  aw_lookup_zero_of_mono (cnt := Val.badLoanShrTy ℓ τ)
    (fun a b => by simp only [Val.badLoanShrTy]; omega)
    (fun a _ => by simp only [Val.badLoanShrTy]; omega)
    (fun a _ => by simp only [Val.badLoanShrTy]; omega)
    (fun _ a => by simp only [Val.badLoanShrTy]; omega)
    (fun _ a => by simp only [Val.badLoanShrTy]; omega) hz hlook

private theorem aw_valStepAdditive_lookup_zero {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω : State} {h : Hole} {u : Val} (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u) :
    cnt u = 0 :=
  aw_lookup_zero_of_mono
    (fun a b => by have := hadd.pair_add a b; omega)
    (fun a τ => by have := hadd.left_eq a τ; omega)
    (fun a τ => by have := hadd.right_eq a τ; omega)
    (fun ℓ a => hadd.borrowMut_ge ℓ a)
    (fun ℓ a => by have := hadd.loanShr_eq ℓ a; omega) hz hlook

private theorem aw_atMostOneOf_assign_write {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hset : AtMostOneOf cnt (Ω'.set (.unnamed u) v)) (hΩ' : AtMostOneOf cnt Ω')
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (huniq : h.UniqueAbsIn Ω') (hnone' : Ω' (.unnamed u) = none) (hfresh : Ω'' (.unnamed u) = none) :
    AtMostOneOf cnt (Ω''.set (.unnamed u) v_p) := by
  by_cases hv0 : cnt v = 0
  · exact hΩ'.of_move_to_set hadd hlook hupd huniq hv0 hfresh (Nat.le_refl _)
  · have hz' := hset.isZeroOf_of_set hnone' (Nat.pos_of_ne_zero hv0)
    have hvp0 := aw_valStepAdditive_lookup_zero hadd hz' hlook
    have hv1 : cnt v ≤ 1 := hset.1 (.unnamed u) v (State.set_self ..)
    exact (AtMostOneOf.of_zero_update hadd hz' hlook hupd huniq hv1).of_set_zero hfresh hvp0

theorem PartialStateWF.of_assign_write_gen {Ω' Ω'' : State} {h : Hole} {v v_p : Val}
    {u : Unnamed} (hset : PartialStateWF (Ω'.set (.unnamed u) v))
    (hlook : Ω'.lookup h = some v_p)
    (hv_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false) :
    PartialStateWF (Ω''.set (.unnamed u) v_p) := by
  have hnone' := State.update_get?_none_of_none hupd hfresh
  have hΩ' := PartialStateWF.of_set_none hnone' hset
  have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω') hnotAbs
  have hv_nostk := Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hv_shr
  have hvp_nostk : v_p.noStackedLoanShr = Bool.true := hΩ'.noStackedLoanShr.of_lookup hlook
  have h_env_v := hset.envIsEnvVal (.unnamed u) v (State.set_self ..)
  have h_env_vp := hΩ'.envIsEnvVal.of_lookup hlook hnotAbs
  refine ⟨by unfold State.AllUniqueAbs; rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]; exact hΩ'.allUniqueAbs,
    ?_, ?_, ?_, ?_,
    (hΩ'.noStackedLoanShr.of_update hupd hv_nostk.2 (Or.inl hv_nostk.1)).set (.unnamed u) hvp_nostk,
    (hΩ'.envIsEnvVal.of_update hupd (fun _ => h_env_v)).set (.unnamed u) h_env_vp, ?_⟩
  · intro ℓ hshr
    have hshr' : Ω'.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          exact State.AnyValTree.of_lookup hlook hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (.inl ⟨id', w, hid', hpos⟩) with h' | hpos'
          · exact h'
          · have := hv_shr ℓ; omega
      · rcases State.AnyValTree.of_update hupd (.inr hA) with h' | hpos'
        · exact h'
        · have := hv_shr ℓ; omega
    have hshr_set : (Ω'.set (.unnamed u) v).containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr' ⊢
      exact aw_anyValTree_of_set_none hnone' hshr'
    obtain ⟨hlm', hbm'⟩ := hΩ'.noMixedLoans ℓ hshr'
    obtain ⟨hlm_set, hbm_set⟩ := hset.noMixedLoans ℓ hshr_set
    have h_v_lm : v.treeSum (fLoanMut ℓ) = 0 := by
      cases hz : v.treeSum (fLoanMut ℓ) with
      | zero => rfl
      | succ _ => exfalso; exact hlm_set ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (.inl ⟨.unnamed u, v, State.set_self .., by omega⟩))
    have h_v_bm : v.treeSum (fBorMut ℓ) = 0 := by
      cases hz : v.treeSum (fBorMut ℓ) with
      | zero => rfl
      | succ _ => exfalso; exact hbm_set ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨.unnamed u, v, State.set_self .., by omega⟩))
    have h_vp_lm : v_p.treeSum (fLoanMut ℓ) = 0 := by
      cases hz : v_p.treeSum (fLoanMut ℓ) with
      | zero => rfl
      | succ _ => exfalso; exact hlm' ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (State.AnyValTree.of_lookup hlook (by omega)))
    have h_vp_bm : v_p.treeSum (fBorMut ℓ) = 0 := by
      cases hz : v_p.treeSum (fBorMut ℓ) with
      | zero => rfl
      | succ _ => exfalso; exact hbm' ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (State.AnyValTree.of_lookup hlook (by omega)))
    refine ⟨fun hm => hlm' ?_, fun hb => hbm' ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh h_vp_lm] at hm
      rcases State.AnyValTree.of_update hupd hm with h' | hpos
      · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr h'
      · omega
    · rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh h_vp_bm] at hb
      rcases State.AnyValTree.of_update hupd hb with h' | hpos
      · exact (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr h'
      · omega
  · intro σ; rw [atMostOneSym_iff]
    exact aw_atMostOneOf_assign_write (valStepAdditive_countSym σ) ((atMostOneSym_iff).mp (hset.uniqueSym σ))
      ((atMostOneSym_iff).mp (hΩ'.uniqueSym σ)) hlook hupd huniq hnone' hfresh
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact aw_atMostOneOf_assign_write (valStepAdditive_countLoanMut ℓ) ((atMostOneLoanMut_iff).mp (hset.uniqueLoanMut ℓ))
      ((atMostOneLoanMut_iff).mp (hΩ'.uniqueLoanMut ℓ)) hlook hupd huniq hnone' hfresh
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact aw_atMostOneOf_assign_write (valStepAdditive_countBorrowMut ℓ) ((atMostOneBorrowMut_iff).mp (hset.uniqueBorrowMut ℓ))
      ((atMostOneBorrowMut_iff).mp (hΩ'.uniqueBorrowMut ℓ)) hlook hupd huniq hnone' hfresh
  · intro ℓ
    obtain ⟨τ_ref, hzl_s, hzb_s⟩ := hset.sharedLoansTyped ℓ
    have hv_l : v.badLoanShrTy ℓ τ_ref = 0 := hzl_s.1 (.unnamed u) v (State.set_self ..)
    have hv_b : v.badBorrowShrResTy ℓ τ_ref = 0 := hzb_s.1 (.unnamed u) v (State.set_self ..)
    have hzl' : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω' :=
      ⟨fun id' w' hg => hzl_s.1 id' w' (by
        have hne : id' ≠ .unnamed u := fun e => by subst e; rw [hnone'] at hg; cases hg
        rwa [State.set_ne _ _ hne]), hzl_s.2⟩
    have hzb' : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω' :=
      ⟨fun id' w' hg => hzb_s.1 id' w' (by
        have hne : id' ≠ .unnamed u := fun e => by subst e; rw [hnone'] at hg; cases hg
        rwa [State.set_ne _ _ hne]), hzb_s.2⟩
    have hvp_l : v_p.badLoanShrTy ℓ τ_ref = 0 := aw_lookup_badLoanShrTy_zero hzl' hlook
    have hvp_b : v_p.badBorrowShrResTy ℓ τ_ref = 0 := Classical.byContradiction fun hne =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (Nat.pos_of_ne_zero hne) hzb'
    have hzl'' := isZeroOf_badLoanShrTy_of_update_le hzl' hlook hupd huniq (Or.inl hnotShr) (by omega)
    have hzb'' := IsZeroOf.of_hole_update_zero (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hzb' hlook hupd huniq hv_b
    exact ⟨τ_ref, hzl''.of_set_zero_general (.unnamed u) hvp_l, hzb''.of_set_zero_general (.unnamed u) hvp_b⟩

theorem assign_wf_gen {m : SymMode} {Ω Ω' Ω'' : State} {rv : Rval} {p : Place} {h : Hole}
    {v v_p : Val} {u : Unnamed}
    (hΩ : PartialStateWF Ω) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (hrv : EvalRval m Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) :
    PartialStateWF (Ω''.set (.unnamed u) v_p) ∧ (Ω''.set (.unnamed u) v_p).UniqueLoanShr ∧
      (Ω''.set (.unnamed u) v_p).LoanShrClean := by
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hnotShr : h.insideSharedValue = Bool.false :=
    ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
  obtain ⟨hΩ', hset⟩ := EvalRval.preserves_partialWF hΩ hrv
  obtain ⟨hv_noshr, hv_clean, _⟩ := EvalRval.no_loanShr_and_clean hrv
  have hv_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0 := fun ℓ => by
    cases hz : v.treeSum (fLoanShr ℓ) with
    | zero => rfl
    | succ _ =>
      have := (Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr (by omega)
      rw [hv_noshr ℓ] at this; cases this
  have hpwf := PartialStateWF.of_assign_write_gen
    (hset (.unnamed u) (State.update_get?_none_of_none hupd hfresh)) hlook hv_shr hupd hfresh hnotAbs hnotShr
  obtain ⟨hu', hclean'⟩ := EvalRval.preserves_loanShr hrv hΩ.allUniqueAbs hu hclean
  have hr := assign_write_loanShr hΩ'.allUniqueAbs hu' hclean' hlook hupd hfresh hnotShr
    (fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hv_noshr ℓ)) hv_clean
  exact ⟨hpwf, hr.1, hr.2.1⟩

private theorem aw_val_update_syms {v : Val} {vh : ValHole} :
    ∀ {u w v' : Val}, v.lookup vh = some u →
      (∀ σ τ, valContainsSymWithTy w σ τ = Bool.true → valContainsSymWithTy u σ τ = Bool.true) →
      v.update vh w = some v' →
      ∀ σ τ, valContainsSymWithTy v' σ τ = Bool.true → valContainsSymWithTy v σ τ = Bool.true := by
  induction vh with
  | here =>
    intro u w v' hl hsub hupd σ τ hc
    simp only [Val.lookup, Option.some.injEq] at hl
    simp only [Val.update, Option.some.injEq] at hupd
    subst hl hupd; exact hsub σ τ hc
  | step vh δ ih =>
    intro u w v' hl hsub hupd
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hupd <;>
      cases hp : v.lookup vh with
    | none => all_goals (rw [hp] at hl; cases hl)
    | some par =>
      all_goals (rw [hp] at hl hupd)
      all_goals (cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hl <;> try contradiction)
      all_goals (subst hl)
      all_goals refine ih hp (fun σ τ hc => ?_) hupd
      all_goals (simp only [valContainsSymWithTy, Bool.or_eq_true] at hc ⊢)
      all_goals first
        | exact hsub σ τ hc
        | (rcases hc with hc | hc
           · exact .inl (hsub σ τ hc)
           · exact .inr hc)
        | (rcases hc with hc | hc
           · exact .inl hc
           · exact .inr (hsub σ τ hc))

private theorem aw_val_update_nnr_both {v : Val} {vh : ValHole} :
    ∀ {u w v' : Val}, v.lookup vh = some u →
      (absBorrowMutPayloadOK u = Bool.true → absBorrowMutPayloadOK w = Bool.true) →
      (absValNoNestedRef u = Bool.true → absValNoNestedRef w = Bool.true) →
      v.update vh w = some v' →
      (absBorrowMutPayloadOK v = Bool.true → absBorrowMutPayloadOK v' = Bool.true) ∧
        (absValNoNestedRef v = Bool.true → absValNoNestedRef v' = Bool.true) := by
  induction vh with
  | here =>
    intro u w v' hl hpay hnnr hupd
    simp only [Val.lookup, Option.some.injEq] at hl
    simp only [Val.update, Option.some.injEq] at hupd
    subst hl hupd; exact ⟨hpay, hnnr⟩
  | step vh δ ih =>
    intro u w v' hl hpay hnnr hupd
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hupd <;>
      cases hp : v.lookup vh with
    | none => all_goals (rw [hp] at hl; cases hl)
    | some par =>
      all_goals (rw [hp] at hl hupd)
      all_goals (cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hl <;> try contradiction)
      all_goals (subst hl)
      all_goals refine ih hp (fun hpar => ?_) (fun hpar => ?_) hupd
      all_goals (simp only [absBorrowMutPayloadOK, absValNoNestedRef, Bool.and_eq_true] at hpar ⊢)
      all_goals first
        | contradiction
        | exact hpay hpar
        | exact hnnr hpar
        | exact ⟨hpay hpar.1, hpar.2⟩
        | exact ⟨hpar.1, hpay hpar.2⟩
        | exact ⟨hnnr hpar.1, hpar.2⟩
        | exact ⟨hpar.1, hnnr hpar.2⟩

private theorem aw_mem_updateAbsVals {Ω : State} {absId : AbsId} {vals' : List Val}
    {A' : RegionAbs} {u' : Val}
    (hA' : A' ∈ (Ω.updateAbsVals absId vals').abs) (hu' : u' ∈ A'.vals) :
    (∃ B ∈ Ω.abs, u' ∈ B.vals) ∨ u' ∈ vals' := by
  simp only [State.updateAbsVals, List.mem_map] at hA'
  obtain ⟨B, hB, rfl⟩ := hA'
  split at hu'
  · exact .inr hu'
  · exact .inl ⟨B, hB, hu'⟩

def AbsFacts (Ω Ω' : State) : Prop :=
  (∀ A' ∈ Ω'.abs, ∀ u' ∈ A'.vals, ∀ σ τ, valContainsSymWithTy u' σ τ = Bool.true →
    ∃ A ∈ Ω.abs, ∃ u ∈ A.vals, valContainsSymWithTy u σ τ = Bool.true) ∧
  ((∀ A ∈ Ω.abs, ∀ u ∈ A.vals, absValNoNestedRef u = Bool.true) →
    ∀ A' ∈ Ω'.abs, ∀ u' ∈ A'.vals, absValNoNestedRef u' = Bool.true)

theorem AbsFacts.of_abs_eq {Ω Ω' : State} (h : Ω'.abs = Ω.abs) : AbsFacts Ω Ω' :=
  ⟨fun A' hA' u' hu' _ _ hc => ⟨A', h ▸ hA', u', hu', hc⟩,
   fun hn A' hA' u' hu' => hn A' (h ▸ hA') u' hu'⟩

theorem AbsFacts.trans {Ω₁ Ω₂ Ω₃ : State} (h₁ : AbsFacts Ω₁ Ω₂) (h₂ : AbsFacts Ω₂ Ω₃) :
    AbsFacts Ω₁ Ω₃ :=
  ⟨fun A' hA' u' hu' σ τ hc =>
    let ⟨B, hB, w, hw, hcw⟩ := h₂.1 A' hA' u' hu' σ τ hc
    h₁.1 B hB w hw σ τ hcw,
   fun hn => h₂.2 (h₁.2 hn)⟩

theorem AbsFacts.wrap_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    AbsFacts Ω Ω' := by
  cases hia : h.insideAbs with
  | false => exact AbsFacts.of_abs_eq (State.update_abs_eq_of_not_insideAbs hia hupd)
  | true =>
    obtain ⟨absId, idx, A, v_r, v_r', _, hfind, hget, _, hlr, hur, rfl⟩ :=
      abs_lookup_update_of_insideAbs_true hia hlook hupd
    have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hfind
    have hvr : v_r ∈ A.vals := List.mem_of_getElem? hget
    refine ⟨fun A' hA' u' hu' σ τ hc => ?_, fun hn A' hA' u' hu' => ?_⟩
    · rcases aw_mem_updateAbsVals hA' hu' with ⟨B, hB, hu⟩ | hu
      · exact ⟨B, hB, u', hu, hc⟩
      · rcases List.mem_or_eq_of_mem_set hu with hu | rfl
        · exact ⟨A, hA, u', hu, hc⟩
        · exact ⟨A, hA, v_r, hvr, aw_val_update_syms hlr
            (fun _ _ hc => by simpa [valContainsSymWithTy] using hc) hur σ τ hc⟩
    · rcases aw_mem_updateAbsVals hA' hu' with ⟨B, hB, hu⟩ | hu
      · exact hn B hB u' hu
      · rcases List.mem_or_eq_of_mem_set hu with hu | rfl
        · exact hn A hA u' hu
        · exact (aw_val_update_nnr_both hlr
            (fun hu => by simpa [absBorrowMutPayloadOK] using hu)
            (fun hu => by simpa [absValNoNestedRef] using hu) hur).2 (hn A hA v_r hvr)

theorem EvalRval.absFacts {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') : AbsFacts Ω Ω' := by
  cases hrv with
  | op h => exact AbsFacts.of_abs_eq (EvalOp.abs_eq h)
  | mutBorrow hr _ _ _ hu _ _ =>
    exact AbsFacts.of_abs_eq (State.update_abs_eq_of_not_insideAbs
      (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hu)
  | reservedBorrow hr _ _ _ hu =>
    exact AbsFacts.of_abs_eq (State.update_abs_eq_of_not_insideAbs
      (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hu)
  | sharedBorrow _ hlook _ hloan hupd huniq =>
    rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, _, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
      injection hupd with heq; subst heq; exact AbsFacts.of_abs_eq rfl
    · exact AbsFacts.wrap_loanShr hlook hupd
  | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    exact AbsFacts.of_abs_eq (EvalOp.abs_eq h)
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact AbsFacts.of_abs_eq ((EvalOp.abs_eq h₁).trans (EvalOp.abs_eq h₀))

theorem assign_abs_facts {m : SymMode} {Ω Ω' Ω'' : State} {rv : Rval} {p : Place} {h : Hole}
    {v v_p : Val} {u : Unnamed}
    (hrv : EvalRval m Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h)
    (hupd : Ω'.update h v = some Ω'') :
    (∀ A' ∈ (Ω''.set (.unnamed u) v_p).abs, ∀ w' ∈ A'.vals, ∀ σ τ,
      valContainsSymWithTy w' σ τ = Bool.true →
        ∃ A ∈ Ω.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) ∧
    ((∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) →
      ∀ A' ∈ (Ω''.set (.unnamed u) v_p).abs, ∀ w' ∈ A'.vals, absValNoNestedRef w' = Bool.true) := by
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have heq : (Ω''.set (.unnamed u) v_p).abs = Ω'.abs := by
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]
  exact (EvalRval.absFacts hrv).trans (AbsFacts.of_abs_eq heq)

theorem evalRval_abs_disjoint_sym {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    {u : Unnamed} (hΩ : PartialStateWF Ω) (hrv : EvalRval m Ω rv v Ω')
    (hnone' : Ω' (.unnamed u) = none)
    {σ : SymId} (habs : ∃ A ∈ Ω'.abs, A.containsValsSym σ = Bool.true) :
    v.containsSym σ = Bool.false := by
  have hset := (EvalRval.preserves_partialWF hΩ hrv).2 (.unnamed u) hnone'
  cases hc : v.containsSym σ with
  | false => rfl
  | true =>
    exfalso
    have hpos : 1 ≤ v.countSym σ := Val.containsSym_iff_countSym_pos.mp hc
    obtain ⟨A, hA, hAc⟩ := habs
    simp only [RegionAbs.containsValsSym, List.any_eq_true] at hAc
    obtain ⟨w, hw, hwc⟩ := hAc
    have hapos : 1 ≤ absSumCnt (Val.countSym σ) (Ω'.set (.unnamed u) v).abs :=
      Classical.byContradiction fun hle => by
        rw [State.set_abs] at hle
        have hzv := absSumCnt_mem_eq_zero (cnt := Val.countSym σ) (by omega) hA hw
        have := Val.containsSym_iff_countSym_pos.mp hwc
        omega
    exact ((atMostOneSym_iff).mp (hset.uniqueSym σ)).2.2.2
      ⟨⟨.unnamed u, v, State.set_self .., hpos⟩, hapos⟩

end PureWFPreservation

private theorem bindValSymsValITree_const_sym {E : LeanDev.ITree.Effect} {R : Type}
    {σ : SymId} {hv : DataVal} :
    ∀ (v : Val) (dv : DataVal) (k₁ k₂ : ContITree E R),
      v.containsSym σ = Bool.false →
      (∀ ρ, ρ.getVar (.sym σ) = some hv → k₁ ρ = k₂ ρ) →
      ∀ ρ, ρ.getVar (.sym σ) = some hv →
        bindValSymsValITree v dv k₁ ρ = bindValSymsValITree v dv k₂ ρ
  | .sym σ' _, dv, k₁, k₂, hno, hk, ρ, hρ | .symB σ' _, dv, k₁, k₂, hno, hk, ρ, hρ => by
    have hne : VarKey.sym σ ≠ VarKey.sym σ' := by
      intro he; cases he; simp [Val.containsSym] at hno
    apply hk
    simpa [SemEnv.getVar, SemEnv.setVar, hne] using hρ
  | .pair v₀ v₁, .pair dv₀ dv₁, k₁, k₂, hno, hk, ρ, hρ => by
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hno
    exact bindValSymsValITree_const_sym v₀ dv₀ _ _ hno.1
      (bindValSymsValITree_const_sym v₁ dv₁ k₁ k₂ hno.2 hk) ρ hρ
  | .pair _ _, .lit _, _, _, _, _, _, _ | .pair _ _, .inl _, _, _, _, _, _, _
  | .pair _ _, .inr _, _, _, _, _, _, _ | .pair _ _, .rawPtr _ _, _, _, _, _, _, _
  | .pair _ _, .cellId _, _, _, _, _, _, _ | .pair _ _, .adt _ _, _, _, _, _, _, _ => rfl
  | .left v _, .inl dv, k₁, k₂, hno, hk, ρ, hρ =>
    bindValSymsValITree_const_sym v dv k₁ k₂ hno hk ρ hρ
  | .left _ _, .lit _, _, _, _, _, _, _ | .left _ _, .pair _ _, _, _, _, _, _, _
  | .left _ _, .inr _, _, _, _, _, _, _ | .left _ _, .rawPtr _ _, _, _, _, _, _, _
  | .left _ _, .cellId _, _, _, _, _, _, _ | .left _ _, .adt _ _, _, _, _, _, _, _ => rfl
  | .right v _, .inr dv, k₁, k₂, hno, hk, ρ, hρ =>
    bindValSymsValITree_const_sym v dv k₁ k₂ hno hk ρ hρ
  | .right _ _, .lit _, _, _, _, _, _, _ | .right _ _, .pair _ _, _, _, _, _, _, _
  | .right _ _, .inl _, _, _, _, _, _, _ | .right _ _, .rawPtr _ _, _, _, _, _, _, _
  | .right _ _, .cellId _, _, _, _, _, _, _ | .right _ _, .adt _ _, _, _, _, _, _, _ => rfl
  | .borrowMut _ v, dv, k₁, k₂, hno, hk, ρ, hρ
  | .loanShr _ v, dv, k₁, k₂, hno, hk, ρ, hρ =>
    bindValSymsValITree_const_sym v dv k₁ k₂ hno hk ρ hρ
  | .lit _, _, _, _, _, hk, ρ, hρ | .rawPtr _ _ _, _, _, _, _, hk, ρ, hρ
  | .bot _, _, _, _, _, hk, ρ, hρ | .loanMut _ _, _, _, _, _, hk, ρ, hρ
  | .borrowShr _ _, _, _, _, _, hk, ρ, hρ | .borrowRes _ _, _, _, _, _, hk, ρ, hρ
  | .ignored _, _, _, _, _, hk, ρ, hρ => hk ρ hρ

private theorem applyAssignITree_const_sym {E : LeanDev.ITree.Effect} {R : Type}
    {Ω₀ : LLBCSharp.State} {p : Place} {rv : Rval} {v v_p : Val} {u : Unnamed}
    {σ : SymId} {hv : DataVal} (hv_disj : v.containsSym σ = Bool.false)
    (k₁ k₂ : ContITree E R) (hk : ∀ ρ, ρ.getVar (.sym σ) = some hv → k₁ ρ = k₂ ρ) :
    ∀ ρ, ρ.getVar (.sym σ) = some hv →
      applyAssignITree Ω₀ p rv v v_p u k₁ ρ = applyAssignITree Ω₀ p rv v v_p u k₂ ρ := by
  have hupd : ∀ dv_rv (ρ_sym : SemEnv E), ρ_sym.getVar (.sym σ) = some hv →
      LeanDev.ITree.ITree.bind (translatePlaceUpdateITree Ω₀ p (fun _ => .ret dv_rv) ρ_sym)
        (fun dv_upd => k₁ (ρ_sym.setVar (.prog p.rootVar) dv_upd)) =
      LeanDev.ITree.ITree.bind (translatePlaceUpdateITree Ω₀ p (fun _ => .ret dv_rv) ρ_sym)
        (fun dv_upd => k₂ (ρ_sym.setVar (.prog p.rootVar) dv_upd)) := by
    intro dv_rv ρ_sym hρ
    have hne : VarKey.sym σ ≠ VarKey.prog p.rootVar := by intro h; cases h
    congr 1; funext dv_upd
    exact hk _ (by simpa [SemEnv.getVar, SemEnv.setVar, hne] using hρ)
  intro ρ hρ
  dsimp only [applyAssignITree]
  by_cases hbot : v_p.isBot = Bool.true
  · simp only [hbot, ↓reduceIte]; congr 1; funext dv_rv
    cases rv <;> dsimp only
    all_goals first
      | exact bindValSymsValITree_const_sym v dv_rv _ _ hv_disj (hupd dv_rv) ρ hρ
      | exact hupd dv_rv ρ hρ
  · simp only [hbot, Bool.false_eq_true, ↓reduceIte]; congr 1; funext dv_p; congr 1; funext dv_rv
    have hne : VarKey.sym σ ≠ VarKey.anon u := by intro h; cases h
    have hρ' : (ρ.setVar (.anon u) dv_p).getVar (.sym σ) = some hv := by
      simpa [SemEnv.getVar, SemEnv.setVar, hne] using hρ
    cases rv <;> dsimp only
    all_goals first
      | exact bindValSymsValITree_const_sym v dv_rv _ _ hv_disj (hupd dv_rv) _ hρ'
      | exact hupd dv_rv _ hρ'

theorem fupd_list_pure {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {E : CoPset} {α : Type _} (xs : List α) (P : α → Prop)
    (h : ∀ x ∈ xs, ⊢ (|={E}=> ⌜P x⌝ : IProp GF)) :
    ⊢ (|={E}=> ⌜∀ x ∈ xs, P x⌝ : IProp GF) := by
  induction xs with
  | nil => istart; imodintro; ipureintro; intro _ hx; cases hx
  | cons x xs ih =>
    istart
    ihave Hx := h x (by simp)
    ihave Hxs := ih (fun y hy => h y (by simp [hy]))
    imod Hx with %hx
    imod Hxs with %hxs
    imodintro; ipureintro
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hxs y hy'

theorem applyAssignITree_recover_abs_sym {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {E : CoPset} {Ω₀ : LLBCSharp.State} {ρ₀ ρ_final : SemEnv Eff}
    {p : Place} {rv : Rval} {v v_p : Val} {u : Unnamed}
    {σ : SymId} {hv₀ : DataVal}
    (hv_disj : v.containsSym σ = Bool.false) (hρ₀ : ρ₀.getVar (.sym σ) = some hv₀)
    (heq_wp : ∀ {R : Type} (k : ContITree Eff R) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Φ_itree : R → IProp GF),
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (applyAssignITree Ω₀ p rv v v_p u k ρ₀) Φ_itree =
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ_final) Φ_itree) :
    ⊢ (|={E}=> ⌜ρ_final.getVar (.sym σ) = some hv₀⌝ : IProp GF) := by
  let Ψ : Option DataVal → IProp GF := fun r => iprop(⌜r = some hv₀⌝)
  have h1 := heq_wp (fun ρ => .ret (ρ.getVar (.sym σ))) LeanDev.ITree.Iris.FailPost.none Ψ
  have h2 := heq_wp (fun _ => .ret (some hv₀)) LeanDev.ITree.Iris.FailPost.none Ψ
  rw [applyAssignITree_const_sym hv_disj _ _ (fun _ hρ => by rw [hρ]) ρ₀ hρ₀] at h1
  have h3 := h1.symm.trans h2
  dsimp only [LeanDev.ITree.Iris.wpMWithFail] at h3
  rw [LeanDev.ITree.Iris.wpWithFail_ret, LeanDev.ITree.Iris.wpWithFail_ret] at h3
  have H0 : ⊢ (|={E}=> Ψ (some hv₀) : IProp GF) := by istart; imodintro; ipureintro; rfl
  rw [← h3] at H0
  istart
  ihave H := H0
  imod H with %heq_r
  imodintro; ipureintro; exact heq_r

private theorem mem_valAllSymTys_iff_valContainsSymWithTy {w : Val} {σ : SymId} {τ : Ty} :
    (σ, τ) ∈ valAllSymTys w ↔ valContainsSymWithTy w σ τ = Bool.true := by
  induction w with
  | sym σ' τ' | symB σ' τ' =>
    simp only [valAllSymTys, valContainsSymWithTy, List.mem_singleton, Prod.mk.injEq,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  | pair _ _ ih₀ ih₁ => simp [valAllSymTys, valContainsSymWithTy, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [valAllSymTys, valContainsSymWithTy]

theorem applyAssignITree_recover_abs_symWT {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {E : CoPset} {Ω₀ Ω_fin : LLBCSharp.State} {ρ₀ ρ_final : SemEnv Eff}
    {p : Place} {rv : Rval} {v v_p : Val} {u : Unnamed}
    (habs_sub : ∀ A' ∈ Ω_fin.abs, ∀ w' ∈ A'.vals, ∀ σ τ, valContainsSymWithTy w' σ τ = Bool.true →
      ∃ A ∈ Ω₀.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true)
    (hsym_abs : ∀ σ τ, (∃ A ∈ Ω₀.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv₀, ρ₀.getVar (.sym σ) = some hv₀ ∧ DataValHasTy hv₀ (eraseTyData τ))
    (hv_disj : ∀ σ, (∃ A ∈ Ω_fin.abs, A.containsValsSym σ = Bool.true) → v.containsSym σ = Bool.false)
    (heq_wp : ∀ {R : Type} (k : ContITree Eff R) (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Φ_itree : R → IProp GF),
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (applyAssignITree Ω₀ p rv v v_p u k ρ₀) Φ_itree =
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ_final) Φ_itree) :
    ⊢ (|={E}=> ⌜∀ σ τ, (∃ A ∈ Ω_fin.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
        ∃ hv, ρ_final.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ)⌝ : IProp GF) := by
  let pairs : List (SymId × Ty) := Ω_fin.abs.flatMap (fun A => A.vals.flatMap valAllSymTys)
  have h1 : ∀ x ∈ pairs, ⊢ (|={E}=> ⌜∃ hv, ρ_final.getVar (.sym x.1) = some hv ∧
      DataValHasTy hv (eraseTyData x.2)⌝ : IProp GF) := by
    rintro ⟨σ, τ⟩ hx
    simp only [pairs, List.mem_flatMap] at hx
    obtain ⟨A, hA, w, hw, hm⟩ := hx
    have hcon := mem_valAllSymTys_iff_valContainsSymWithTy.mp hm
    obtain ⟨hv₀, hρ₀, hty₀⟩ := hsym_abs σ τ (habs_sub A hA w hw σ τ hcon)
    have hAc : A.containsValsSym σ = Bool.true := by
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      exact ⟨w, hw, containsSym_of_valContainsSymWithTy hcon⟩
    have Hrec := applyAssignITree_recover_abs_sym (hv_disj σ ⟨A, hA, hAc⟩) hρ₀ heq_wp
    istart; ihave H := Hrec; imod H with %hlook; imodintro; ipureintro; exact ⟨hv₀, hlook, hty₀⟩
  istart
  ihave Hall := fupd_list_pure pairs _ h1
  imod Hall with %hpairs
  imodintro; ipureintro
  intro σ τ ⟨A, hA, w, hw, hcon⟩
  exact hpairs (σ, τ) (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨w, hw,
    mem_valAllSymTys_iff_valContainsSymWithTy.mpr hcon⟩⟩)

/-! ## Section 3: Unified Call Specifications, `BranchPost`, and `StmtGoal` -/

section StmtSoundDefs

/-- Default backward closure bound by `applyCallSymbolicITree` for a region of a call without
    mutable borrows in its parameters. -/
def unitBackITree {Eff : LeanDev.ITree.Effect} : BackClosure Eff := fun _ => .ret []

/-- Unified index of all function call specifications in `prog`, supporting arbitrary
    plain, `&^ρ T` shared-reference, and `&^ρ mut T` mutable-reference inputs and outputs. -/
structure FunSpecIdx {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (prog : Prog) : Type where
  fnName : FunName
  fd : FunDecl
  hfd : prog.findFun? fnName = some fd
  arg_pls : List PL.PLVal
  arg_llbcs : List LLBC.Val
  arg_hvs : List DataVal
  shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  hlen_pls : arg_pls.length = fd.params.length
  Φ_fail : LeanDev.ITree.Iris.FailPost GF
  Ψ_itree : FnOutcome Eff → IProp GF

def funSpecFn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {prog : Prog}
    (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) : FunName :=
  i.fnName

def funSpecArgs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {prog : Prog}
    (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) : List PL.PLVal :=
  i.arg_pls

def funSpecPre {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) : IProp GF :=
  iprop(∃ (f_sem : FnSem Eff),
    ⌜fnEnv i.fnName = some f_sem ∧
      i.arg_llbcs.length = i.fd.params.length ∧ i.arg_hvs.length = i.fd.params.length ∧
      List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
      ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2)⌝ ∗
    ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
      ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) ∗
    rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
    ▷ LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree)

def funSpecPost {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    PL.Iris.RtVal → IProp GF
  | .val vs_ret =>
    let hasMut := i.fd.hasNonStaticMutSignature
    iprop(∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
        (backHVs : List (BackClosure Eff))
        (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜vs_ret.length = i.fd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
        v_ret_llbc.hasOuterLoan = Bool.false ∧
        v_ret_llbc.sizeof = i.fd.retTy.sizeof ∧ TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret ∧
        backHVs.length = (if hasMut then i.fd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret)⌝ ∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> i.Ψ_itree (.inl (hv_ret, if hasMut then backHVs else []))) ∗
      ([∗list] p ∈ i.fd.regions.zip (if hasMut then backHVs else i.fd.regions.map fun _ => unitBackITree),
        if i.fd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 i.fd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 i.fd.retTy v_ret_llbc)
            (llbcBorrowsOutListAt p.1 i.fd.params i.arg_llbcs)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)))
  | .eff .panic =>
    let hasMut := i.fd.hasNonStaticMutSignature
    iprop(∃ (panicBacks : List (BackClosure Eff)),
      ⌜panicBacks.length = (if hasMut then i.fd.regions.length else 0)⌝ ∗
      (|={E}=> i.Ψ_itree (.inr (if hasMut then panicBacks else []))) ∗
      ([∗list] p ∈ i.fd.regions.zip (if hasMut then panicBacks else i.fd.regions.map fun _ => unitBackITree),
        if i.fd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            [] [] []
            (llbcBorrowsOutListAt p.1 i.fd.params i.arg_llbcs)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
        else
          ConcreteAbsInterpG γt E
            []
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)))
  | .eff .abort => iprop(|={E}=> i.Φ_fail.onAbort)
  | _ => iprop(False)

abbrev ProgFnSpecs {hlc : HasLC} (γt : LLBC.ThreadId) (st : Iris.Stuckness) (E : CoPset)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (prog : Prog) (fnEnv : FnEnv Eff) : IProp GF :=
  LLBC.Iris.LAllFnSpecs γt st E
    (funSpecFn (hlc := hlc) (GF := GF) (Eff := Eff) (prog := prog))
    (funSpecArgs (hlc := hlc) (GF := GF) (Eff := Eff) (prog := prog))
    (funSpecPre (hlc := hlc) (GF := GF) γt E fnEnv)
    (funSpecPost (hlc := hlc) (GF := GF) γt E)

end StmtSoundDefs

section StmtSoundCases

theorem pw_listSumCnt_mem_eq_zero {cnt : Val → Nat} {vs : List Val}
    (hz : listSumCnt cnt vs = 0) {v : Val} (hv : v ∈ vs) : cnt v = 0 := by
  induction vs with
  | nil => cases hv
  | cons x xs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hv with rfl | hx
    · omega
    · exact ih (by simp only [listSumCnt] at hz ⊢; omega) hx

theorem pw_absSumCnt_mem_eq_zero {cnt : Val → Nat} {As : List RegionAbs}
    (hz : absSumCnt cnt As = 0) {A : RegionAbs} (hA : A ∈ As) {v : Val} (hv : v ∈ A.vals) : cnt v = 0 := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hA with rfl | hB
    · exact pw_listSumCnt_mem_eq_zero (by omega) hv
    · exact ih (by simp only [absSumCnt]; omega) hB

theorem pw_le_listSumCnt_of_mem {cnt : Val → Nat} {w : Val} {ws : List Val} (h : w ∈ ws) :
    cnt w ≤ listSumCnt cnt ws := by
  induction ws with
  | nil => cases h
  | cons y ys ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hy
    · omega
    · exact Nat.le_trans (ih hy) (Nat.le_add_left _ _)

theorem pw_le_absSumCnt_of_mem {cnt : Val → Nat} {A : RegionAbs} {As : List RegionAbs} (h : A ∈ As) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => cases h
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hB
    · omega
    · exact Nat.le_trans (ih hB) (Nat.le_add_left _ _)

theorem pw_mem_valAllSymTys_iff_valContainsSymWithTy {w : Val} {σ : SymId} {τ : Ty} :
    (σ, τ) ∈ valAllSymTys w ↔ valContainsSymWithTy w σ τ = Bool.true := by
  induction w with
  | sym σ' τ' | symB σ' τ' =>
    simp only [valAllSymTys, valContainsSymWithTy, List.mem_singleton, Prod.mk.injEq,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  | pair _ _ ih₀ ih₁ => simp [valAllSymTys, valContainsSymWithTy, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [valAllSymTys, valContainsSymWithTy]

theorem pw_valAllSymTys_countSym_props {u : Val} {σ : SymId} :
    (∀ τ', (σ, τ') ∈ valAllSymTys u → 1 ≤ u.countSym σ) ∧
    (u.countSym σ ≤ 1 → ∀ τ₁ τ₂, (σ, τ₁) ∈ valAllSymTys u → (σ, τ₂) ∈ valAllSymTys u → τ₁ = τ₂) := by
  induction u with
  | sym σ' τ' | symB σ' τ' =>
    refine ⟨fun τ'' hm => ?_, fun _ τ₁ τ₂ h₁ h₂ => ?_⟩
    · simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; simp [Val.countSym]
    · simp only [valAllSymTys, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
  | pair u₀ u₁ ih₀ ih₁ =>
    refine ⟨fun τ' hm => ?_, fun hle τ₁ τ₂ h₁ h₂ => ?_⟩
    · simp only [valAllSymTys, List.mem_append] at hm
      simp only [Val.countSym]
      rcases hm with h₀ | h₁
      · have := ih₀.1 τ' h₀; omega
      · have := ih₁.1 τ' h₁; omega
    · simp only [Val.countSym] at hle
      simp only [valAllSymTys, List.mem_append] at h₁ h₂
      rcases h₁ with a₁ | a₂ <;> rcases h₂ with b₁ | b₂
      · exact ih₀.2 (by omega) τ₁ τ₂ a₁ b₁
      · have := ih₀.1 τ₁ a₁; have := ih₁.1 τ₂ b₂; omega
      · have := ih₁.1 τ₁ a₂; have := ih₀.1 τ₂ b₁; omega
      · exact ih₁.2 (by omega) τ₁ τ₂ a₂ b₂
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨fun _ h => by simp [valAllSymTys] at h, fun _ _ _ h => by simp [valAllSymTys] at h⟩

theorem pw_substSym_treeSum_eq {f : Val → Nat} {v w : Val} {σ : SymId}
    (hf_w : w.treeSum f = 0) (hf_base : ∀ σ' τ', f (.sym σ' τ') = 0 ∧ f (.symB σ' τ') = 0) :
    (Val.substSym σ w v).treeSum f = v.treeSum f := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.substSym]
    split
    · rw [hf_w, Val.treeSum, (hf_base σ' τ').1]
    · rfl
  | symB σ' τ' =>
    simp only [Val.substSym]
    split
    · rw [hf_w, Val.treeSum, (hf_base σ' τ').2]
    · rfl
  | pair _ _ ih₀ ih₁ => simp only [Val.substSym, Val.treeSum, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp only [Val.substSym, Val.treeSum, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem pw_plainVal_counts_zero {w : Val} (hw : w.isPlainVal = Bool.true) :
    (∀ ℓ, w.treeSum (fLoanShr ℓ) = 0 ∧ w.treeSum (fLoanMut ℓ) = 0 ∧
      w.treeSum (fBorMut ℓ) = 0 ∧ w.treeSum (fBorShrRes ℓ) = 0 ∧
      w.countLoanShr ℓ = 0 ∧ w.countLoanMut ℓ = 0 ∧ w.countBorrowMut ℓ = 0 ∧
      w.countBorrowShrRes ℓ = 0) ∧
    w.badInShared = 0 ∧ w.badLoanShrClean = 0 ∧ w.isBot = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => simp [Val.treeSum, fLoanShr, fLoanMut, fBorMut, fBorShrRes,
      Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, Val.countBorrowShrRes,
      Val.badInShared, Val.badLoanShrClean, Val.isBot]
  | left u _ ih | right u _ ih =>
    simp only [Val.isPlainVal] at hw
    obtain ⟨hc, hb, hcl, _⟩ := ih hw
    refine ⟨fun ℓ => by obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc ℓ; simp [Val.treeSum, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, Val.countBorrowShrRes, h1, h2, h3, h4, h5, h6, h7, h8], hb, hcl, rfl⟩
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hw
    obtain ⟨hc₀, hb₀, hcl₀, _⟩ := ih₀ hw.1
    obtain ⟨hc₁, hb₁, hcl₁, _⟩ := ih₁ hw.2
    refine ⟨fun ℓ => by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hc₀ ℓ
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hc₁ ℓ
      simp [Val.treeSum, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, Val.countBorrowShrRes, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8],
      by simp [Val.badInShared, hb₀, hb₁], by simp [Val.badLoanShrClean, hcl₀, hcl₁], rfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hw

theorem pw_substSym_counts_eq {v w : Val} {σ : SymId}
    (hw : w.isPlainVal = Bool.true) (hty : ValHasSymTy σ w.ty v) :
    (∀ ℓ, (Val.substSym σ w v).countLoanShr ℓ = v.countLoanShr ℓ ∧
      (Val.substSym σ w v).countLoanMut ℓ = v.countLoanMut ℓ ∧
      (Val.substSym σ w v).countBorrowMut ℓ = v.countBorrowMut ℓ) ∧
    (Val.substSym σ w v).badInShared = v.badInShared ∧
    (Val.substSym σ w v).badLoanShrClean = v.badLoanShrClean ∧
    (∀ ℓ τ, (Val.substSym σ w v).badLoanShrTy ℓ τ = v.badLoanShrTy ℓ τ ∧
      (Val.substSym σ w v).badBorrowShrResTy ℓ τ = v.badBorrowShrResTy ℓ τ) ∧
    ((Val.substSym σ w v).noStackedLoanShr = v.noStackedLoanShr) ∧
    ((Val.substSym σ w v).outerLoanShr?.isNone = v.outerLoanShr?.isNone) ∧
    ((Val.substSym σ w v).isEnvVal = v.isEnvVal) := by
  have hzero := pw_plainVal_counts_zero hw
  have hno := fun ℓ τ => Val.badLoanShrTy_le_countLoanShr ℓ τ w
  have hbo := fun ℓ τ => Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ w
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.substSym]
    split
    · have hc := hzero.1
      refine ⟨fun ℓ => by obtain ⟨_, _, _, _, c1, c2, c3, _⟩ := hc ℓ; simp [Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, c1, c2, c3],
        by simp [Val.badInShared, hzero.2.1], by simp [Val.badLoanShrClean, hzero.2.2.1],
        fun ℓ τ => by
          have h1 := hno ℓ τ; have h2 := hbo ℓ τ
          obtain ⟨_, _, _, _, hc1, _, _, hb1⟩ := hc ℓ
          simp [Val.badLoanShrTy, Val.badBorrowShrResTy]; omega,
        by simp [Val.noStackedLoanShr, Val.noStackedLoanShr_of_isPlainVal hw],
        by rw [Val.outerLoanShr?_isNone_of_isPlainVal hw]; rfl,
        by simp [Val.isEnvVal, Val.isEnvVal_of_isPlainVal hw]⟩
    · simp
  | pair v₀ v₁ ih₀ ih₁ =>
    obtain ⟨a1, a2, a3, a4, a5, _, a7⟩ := ih₀ fun τ' hm => hty τ' (by simp [valAllSymTys, hm])
    obtain ⟨b1, b2, b3, b4, b5, _, b7⟩ := ih₁ fun τ' hm => hty τ' (by simp [valAllSymTys, hm])
    refine ⟨fun ℓ => by obtain ⟨x1, x2, x3⟩ := a1 ℓ; obtain ⟨y1, y2, y3⟩ := b1 ℓ; simp [Val.substSym, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, x1, x2, x3, y1, y2, y3],
      by simp [Val.substSym, Val.badInShared, a2, b2], by simp [Val.substSym, Val.badLoanShrClean, a3, b3],
      fun ℓ τ => by obtain ⟨x4, x5⟩ := a4 ℓ τ; obtain ⟨y4, y5⟩ := b4 ℓ τ; simp [Val.substSym, Val.badLoanShrTy, Val.badBorrowShrResTy, x4, x5, y4, y5],
      by simp [Val.substSym, Val.noStackedLoanShr, a5, b5], by simp [Val.substSym, Val.outerLoanShr?], by simp [Val.substSym, Val.isEnvVal, a7, b7]⟩
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih =>
    obtain ⟨a1, a2, a3, a4, a5, _, a7⟩ := ih fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm)
    refine ⟨fun ℓ => by obtain ⟨x1, x2, x3⟩ := a1 ℓ; simp [Val.substSym, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, x1, x2, x3],
      by simpa [Val.substSym, Val.badInShared] using a2, by simpa [Val.substSym, Val.badLoanShrClean] using a3,
      fun ℓ τ => by obtain ⟨x4, x5⟩ := a4 ℓ τ; simp [Val.substSym, Val.badLoanShrTy, Val.badBorrowShrResTy, x4, x5],
      by simpa [Val.substSym, Val.noStackedLoanShr] using a5, by simp [Val.substSym, Val.outerLoanShr?],
      by simpa [Val.substSym, Val.isEnvVal] using a7⟩
  | loanShr ℓ₀ v₀ ih =>
    have hty₀ : ValHasSymTy σ w.ty v₀ := fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih hty₀
    have hty_eq := Val.ty_eq_of_substSym hty₀
    refine ⟨fun ℓ => by obtain ⟨x1, x2, x3⟩ := a1 ℓ; simp [Val.substSym, Val.countLoanShr, Val.countLoanMut, Val.countBorrowMut, x1, x2, x3],
      by simpa [Val.substSym, Val.badInShared] using a2,
      by simp only [Val.substSym, Val.badLoanShrClean, a2, a3],
      fun ℓ τ => by obtain ⟨x4, x5⟩ := a4 ℓ τ; simp [Val.substSym, Val.badLoanShrTy, Val.badBorrowShrResTy, hty_eq, x4, x5],
      by simp only [Val.substSym, Val.noStackedLoanShr, a5, a6], by simp [Val.substSym, Val.outerLoanShr?],
      by simpa [Val.substSym, Val.isEnvVal] using a7⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [Val.substSym]

theorem pw_substSym_countSym_zero {v w : Val} {σ : SymId}
    (hwz : w.countSym σ = 0) (hsz : w.sizeof = w.ty.sizeof) (hty : ValHasSymTy σ w.ty v) :
    (Val.substSym σ w v).countSym σ = 0 := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.substSym]
    split
    · exact hwz
    · rename_i hf
      by_cases he : σ' = σ
      · subst he; have hty' := hty τ' (by simp [valAllSymTys]); subst hty'
        rw [hsz] at hf; simp at hf
      · simp [Val.countSym, beq_false_of_ne (Ne.symm he)]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substSym, Val.countSym, ih₀ (fun τ' hm => hty τ' (by simp [valAllSymTys, hm])),
      ih₁ (fun τ' hm => hty τ' (by simp [valAllSymTys, hm]))]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substSym, Val.countSym] using ih (fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

theorem pw_substSym_countSym_ne {v w : Val} {σ σ' : SymId} (hne : σ' ≠ σ) :
    (Val.substSym σ w v).countSym σ' ≤ v.countSym σ' + v.countSym σ * w.countSym σ' := by
  induction v with
  | sym σ₁ τ₁ | symB σ₁ τ₁ =>
    simp only [Val.substSym, Val.countSym]
    split
    · rename_i he; simp only [Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ⟨rfl, _⟩
      simp [beq_false_of_ne hne]
    · simp only [Val.countSym]; omega
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.substSym, Val.countSym]; rw [Nat.add_mul]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substSym, Val.countSym] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => simp [Val.substSym, Val.countSym]

/-! ## Abstraction membership after `State.substSym`. -/

theorem State.substSym_abs (Ω : State) (σ : SymId) (w : Val) :
    (Ω.substSym σ w).abs = Ω.abs.map (RegionAbs.substSym σ w) := rfl

theorem State.mem_substSym_abs {Ω : State} {σ : SymId} {w : Val} {A' : RegionAbs} :
    A' ∈ (Ω.substSym σ w).abs ↔ ∃ A ∈ Ω.abs, A' = A.substSym σ w := by
  simp only [State.substSym_abs, List.mem_map]
  exact ⟨fun ⟨A, hA, he⟩ => ⟨A, hA, he.symm⟩, fun ⟨A, hA, he⟩ => ⟨A, hA, he.symm⟩⟩

theorem RegionAbs.mem_substSym_vals {A : RegionAbs} {σ : SymId} {w u' : Val} :
    u' ∈ (A.substSym σ w).vals ↔ ∃ u ∈ A.vals, u' = Val.substSym σ w u := by
  simp only [RegionAbs.substSym, List.mem_map]
  exact ⟨fun ⟨u, hu, he⟩ => ⟨u, hu, he.symm⟩, fun ⟨u, hu, he⟩ => ⟨u, hu, he.symm⟩⟩

theorem State.mem_substSym_abs_vals {Ω : State} {σ : SymId} {w : Val} {A' : RegionAbs} {u' : Val}
    (hA' : A' ∈ (Ω.substSym σ w).abs) (hu' : u' ∈ A'.vals) :
    ∃ A ∈ Ω.abs, ∃ u ∈ A.vals, A' = A.substSym σ w ∧ u' = Val.substSym σ w u := by
  obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
  obtain ⟨u, hu, rfl⟩ := RegionAbs.mem_substSym_vals.mp hu'
  exact ⟨A, hA, u, hu, rfl, rfl⟩

/-! ## Generic counting transfer through `State.substSym` (env and abs). -/

theorem pw_listSumCnt_map_le {cnt g : Val → Nat} {f : Val → Val} {vs : List Val}
    (h : ∀ v ∈ vs, cnt (f v) ≤ g v) : listSumCnt cnt (vs.map f) ≤ listSumCnt g vs := by
  induction vs with
  | nil => simp [listSumCnt]
  | cons x xs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := h x (by simp)
    have h2 := ih (fun v hv => h v (by simp [hv]))
    omega

theorem pw_absSumCnt_substSym_le {cnt g : Val → Nat} {σ : SymId} {w : Val} {As : List RegionAbs}
    (h : ∀ A ∈ As, ∀ v ∈ A.vals, cnt (Val.substSym σ w v) ≤ g v) :
    absSumCnt cnt (As.map (RegionAbs.substSym σ w)) ≤ absSumCnt g As := by
  induction As with
  | nil => simp [absSumCnt]
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    have h1 : listSumCnt cnt (RegionAbs.substSym σ w B).vals ≤ listSumCnt g B.vals :=
      pw_listSumCnt_map_le (h B (by simp))
    have h2 := ih (fun A hA => h A (by simp [hA]))
    omega

theorem pw_atMostOneOf_substSym {cnt g : Val → Nat} {Ω : State} {σ : SymId} {w : Val}
    (hg : AtMostOneOf g Ω)
    (henv : ∀ id v, Ω id = some v → cnt (Val.substSym σ w v) ≤ g v)
    (habs : ∀ A ∈ Ω.abs, ∀ v ∈ A.vals, cnt (Val.substSym σ w v) ≤ g v) :
    AtMostOneOf cnt (Ω.substSym σ w) := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have hA : absSumCnt cnt (Ω.substSym σ w).abs ≤ absSumCnt g Ω.abs :=
    pw_absSumCnt_substSym_le habs
  refine ⟨fun id u hu => ?_, fun id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp => ?_, by omega, ?_⟩
  · rw [State.substSym_apply] at hu
    cases hget : Ω id with
    | none => rw [hget] at hu; cases hu
    | some v => rw [hget] at hu; cases hu; exact Nat.le_trans (henv id v hget) (h1 id v hget)
  · rw [State.substSym_apply] at hu₁ hu₂
    cases hget₁ : Ω id₁ with
    | none => rw [hget₁] at hu₁; cases hu₁
    | some v₁ =>
      cases hget₂ : Ω id₂ with
      | none => rw [hget₂] at hu₂; cases hu₂
      | some v₂ =>
        rw [hget₁] at hu₁; rw [hget₂] at hu₂; cases hu₁; cases hu₂
        have := h2 id₁ id₂ v₁ v₂ hne hget₁ hget₂ (Nat.le_trans hp (henv id₁ v₁ hget₁))
        have := henv id₂ v₂ hget₂
        omega
  · rintro ⟨⟨id, u, hu, hp⟩, ha⟩
    rw [State.substSym_apply] at hu
    cases hget : Ω id with
    | none => rw [hget] at hu; cases hu
    | some v =>
      rw [hget] at hu; cases hu
      exact h4 ⟨⟨id, v, hget, Nat.le_trans hp (henv id v hget)⟩, by omega⟩

theorem pw_isZeroOf_substSym {cnt g : Val → Nat} {Ω : State} {σ : SymId} {w : Val}
    (hg : IsZeroOf g Ω)
    (henv : ∀ id v, Ω id = some v → cnt (Val.substSym σ w v) ≤ g v)
    (habs : ∀ A ∈ Ω.abs, ∀ v ∈ A.vals, cnt (Val.substSym σ w v) ≤ g v) :
    IsZeroOf cnt (Ω.substSym σ w) := by
  obtain ⟨h1, h2⟩ := hg
  have hA : absSumCnt cnt (Ω.substSym σ w).abs ≤ absSumCnt g Ω.abs :=
    pw_absSumCnt_substSym_le habs
  refine ⟨fun id u hu => ?_, by omega⟩
  rw [State.substSym_apply] at hu
  cases hget : Ω id with
  | none => rw [hget] at hu; cases hu
  | some v => rw [hget] at hu; cases hu; have := henv id v hget; have := h1 id v hget; omega

theorem pw_anyValTree_substSym_iff {f : Val → Nat} {Ω : State} {σ : SymId} {w : Val}
    (hfw : w.treeSum f = 0) (hfb : ∀ σ' τ', f (.sym σ' τ') = 0 ∧ f (.symB σ' τ') = 0) :
    State.AnyValTree f (Ω.substSym σ w) ↔ State.AnyValTree f Ω := by
  constructor
  · rintro (⟨id, u, hg, hp⟩ | ⟨A', hA', u', hu', hp⟩)
    · rw [State.substSym_apply] at hg
      cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v => rw [hget] at hg; cases hg; rw [pw_substSym_treeSum_eq hfw hfb] at hp; exact .inl ⟨id, v, hget, hp⟩
    · obtain ⟨A, hA, u, hu, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
      rw [pw_substSym_treeSum_eq hfw hfb] at hp
      exact .inr ⟨A, hA, u, hu, hp⟩
  · rintro (⟨id, u, hg, hp⟩ | ⟨A, hA, u, hu, hp⟩)
    · refine .inl ⟨id, Val.substSym σ w u, by rw [State.substSym_apply, hg]; rfl, ?_⟩
      rwa [pw_substSym_treeSum_eq hfw hfb]
    · refine .inr ⟨A.substSym σ w, State.mem_substSym_abs.mpr ⟨A, hA, rfl⟩,
        Val.substSym σ w u, RegionAbs.mem_substSym_vals.mpr ⟨u, hu, rfl⟩, ?_⟩
      rwa [pw_substSym_treeSum_eq hfw hfb]

/-! ## Plainness / `absValNoNestedRef` under substitution of a plain value. -/

theorem pw_absValNoNestedRef_of_isPlainVal {w : Val} (hw : w.isPlainVal = Bool.true) :
    absValNoNestedRef w = Bool.true := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hw; simpa [absValNoNestedRef] using ih hw
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hw
    simp [absValNoNestedRef, ih₀ hw.1, ih₁ hw.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hw

theorem pw_absBorrowMutPayloadOK_of_isPlainVal {w : Val} (hw : w.isPlainVal = Bool.true) :
    absBorrowMutPayloadOK w = Bool.true := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih =>
    simp only [Val.isPlainVal] at hw; simpa [absBorrowMutPayloadOK] using ih hw
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hw
    simp [absBorrowMutPayloadOK, ih₀ hw.1, ih₁ hw.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hw

theorem pw_absBorrowMutPayloadOK_substSym {v w : Val} {σ : SymId} (hw : w.isPlainVal = Bool.true)
    (hv : absBorrowMutPayloadOK v = Bool.true) :
    absBorrowMutPayloadOK (Val.substSym σ w v) = Bool.true := by
  induction v with
  | sym _ _ | symB _ _ =>
    simp only [Val.substSym]; split
    · exact pw_absBorrowMutPayloadOK_of_isPlainVal hw
    · exact hv
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simp only [absBorrowMutPayloadOK] at hv
    simpa [Val.substSym, absBorrowMutPayloadOK] using ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [absBorrowMutPayloadOK, Bool.and_eq_true] at hv
    simp [Val.substSym, absBorrowMutPayloadOK, ih₀ hv.1, ih₁ hv.2]
  | lit _ | rawPtr _ _ _ | ignored _ => rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [absBorrowMutPayloadOK] at hv

theorem pw_absValNoNestedRef_substSym {v w : Val} {σ : SymId} (hw : w.isPlainVal = Bool.true)
    (hv : absValNoNestedRef v = Bool.true) : absValNoNestedRef (Val.substSym σ w v) = Bool.true := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [Val.substSym]; split
    · exact pw_absValNoNestedRef_of_isPlainVal hw
    · rfl
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simp only [absValNoNestedRef] at hv; simpa [Val.substSym, absValNoNestedRef] using ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [absValNoNestedRef, Bool.and_eq_true] at hv
    simp [Val.substSym, absValNoNestedRef, ih₀ hv.1, ih₁ hv.2]
  | borrowMut ℓ v₀ _ =>
    simp only [absValNoNestedRef] at hv
    simpa [Val.substSym, absValNoNestedRef] using pw_absBorrowMutPayloadOK_substSym hw hv
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

/-! ## (T2) `State.substSym_wf_gen`: no `absZero` hypothesis. -/

theorem State.substSym_wf_gen {Ω : State} {σ : SymId} {w : Val}
    (hΩ : PartialStateWF Ω) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (hty : StateHasSymTy Ω σ w.ty) (hpl : w.isPlainVal = Bool.true)
    (hsz : w.sizeof = w.ty.sizeof) (hcz : w.countSym σ = 0)
    (hle : ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ')) :
    PartialStateWF (Ω.substSym σ w) ∧ (Ω.substSym σ w).UniqueLoanShr ∧
      (Ω.substSym σ w).LoanShrClean ∧
      ((∀ A ∈ Ω.abs, ∀ u ∈ A.vals, absValNoNestedRef u = Bool.true) →
        ∀ A ∈ (Ω.substSym σ w).abs, ∀ u ∈ A.vals, absValNoNestedRef u = Bool.true) ∧
      ∀ ℓ, Ω.containsBorrowShrRes ℓ → (Ω.substSym σ w).containsBorrowShrRes ℓ := by
  have hzero := pw_plainVal_counts_zero hpl
  have hce := fun id v (hg : Ω id = some v) => pw_substSym_counts_eq hpl (hty.1 id v hg)
  have hca := fun A (hA : A ∈ Ω.abs) v (hv : v ∈ A.vals) => pw_substSym_counts_eq hpl (hty.2 A hA v hv)
  -- equality-preserved counters
  have hamo : ∀ cnt : Val → Nat,
      (∀ v, ValHasSymTy σ w.ty v → cnt (Val.substSym σ w v) = cnt v) →
      (AtMostOneOf cnt Ω → AtMostOneOf cnt (Ω.substSym σ w)) ∧
      (IsZeroOf cnt Ω → IsZeroOf cnt (Ω.substSym σ w)) := fun cnt hc =>
    ⟨fun h => pw_atMostOneOf_substSym h (fun id v hg => Nat.le_of_eq (hc v (hty.1 id v hg)))
        (fun A hA v hv => Nat.le_of_eq (hc v (hty.2 A hA v hv))),
     fun h => pw_isZeroOf_substSym h (fun id v hg => Nat.le_of_eq (hc v (hty.1 id v hg)))
        (fun A hA v hv => Nat.le_of_eq (hc v (hty.2 A hA v hv)))⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold State.AllUniqueAbs
    rw [State.substSym_abs, List.map_map]
    exact hΩ.allUniqueAbs
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, pw_anyValTree_substSym_iff (hzero.1 ℓ).1 (fun _ _ => ⟨rfl, rfl⟩),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        ((pw_anyValTree_substSym_iff (hzero.1 ℓ).2.1 (fun _ _ => ⟨rfl, rfl⟩)).mp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        ((pw_anyValTree_substSym_iff (hzero.1 ℓ).2.2.1 (fun _ _ => ⟨rfl, rfl⟩)).mp ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  · intro σ'; rw [atMostOneSym_iff]
    have hσ_amo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
    by_cases hσ : σ' = σ
    · subst hσ
      refine pw_atMostOneOf_substSym hσ_amo (fun id v hg => ?_) (fun A hA v hv => ?_)
      · rw [pw_substSym_countSym_zero hcz hsz (hty.1 id v hg)]; exact Nat.zero_le _
      · rw [pw_substSym_countSym_zero hcz hsz (hty.2 A hA v hv)]; exact Nat.zero_le _
    · by_cases hwz : w.countSym σ' = 0
      · have hle' : ∀ u, (Val.substSym σ w u).countSym σ' ≤ u.countSym σ' := fun u => by
          have := pw_substSym_countSym_ne (v := u) (w := w) hσ; rw [hwz, Nat.mul_zero, Nat.add_zero] at this; exact this
        exact pw_atMostOneOf_substSym ((atMostOneSym_iff).mp (hΩ.uniqueSym σ'))
          (fun _ v _ => hle' v) (fun _ _ v _ => hle' v)
      · obtain ⟨hw1, hfr⟩ := hle σ'
        have hz' := isZeroOf_countSym_of_freshSym (hfr (Nat.pos_of_ne_zero hwz))
        have hbound : ∀ v, v.countSym σ' = 0 → (Val.substSym σ w v).countSym σ' ≤ v.countSym σ := fun v hz0 => by
          have hne := pw_substSym_countSym_ne (v := v) (w := w) hσ
          have hmul := Nat.mul_le_mul_left (v.countSym σ) hw1
          omega
        exact pw_atMostOneOf_substSym hσ_amo (fun id v hg => hbound v (hz'.1 id v hg))
          (fun A hA v hv => hbound v (pw_absSumCnt_mem_eq_zero hz'.2 hA hv))
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact (hamo _ (fun v hv => ((pw_substSym_counts_eq hpl hv).1 ℓ).2.1)).1
      ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ))
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact (hamo _ (fun v hv => ((pw_substSym_counts_eq hpl hv).1 ℓ).2.2)).1
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ))
  · constructor
    · intro id u hg; rw [State.substSym_apply] at hg
      cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v =>
        rw [hget] at hg; cases hg
        rw [(hce id v hget).2.2.2.2.1]; exact hΩ.noStackedLoanShr.1 id _ hget
    · intro A' hA' u' hu'
      obtain ⟨A, hA, u, hu, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
      rw [(hca A hA u hu).2.2.2.2.1]; exact hΩ.noStackedLoanShr.2 A hA u hu
  · intro id u hg; rw [State.substSym_apply] at hg
    cases hget : Ω id with
    | none => rw [hget] at hg; cases hg
    | some v =>
      rw [hget] at hg; cases hg
      rw [(hce id v hget).2.2.2.2.2.2]; exact hΩ.envIsEnvVal id _ hget
  · intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
    exact ⟨τ_ref, (hamo _ (fun v hv => ((pw_substSym_counts_eq hpl hv).2.2.2.1 ℓ τ_ref).1)).2 hzl,
      (hamo _ (fun v hv => ((pw_substSym_counts_eq hpl hv).2.2.2.1 ℓ τ_ref).2)).2 hzb⟩
  · intro ℓ
    exact (hamo _ (fun v hv => ((pw_substSym_counts_eq hpl hv).1 ℓ).1)).1 (hu ℓ)
  · exact (hamo _ (fun v hv => (pw_substSym_counts_eq hpl hv).2.2.1)).2 hclean
  · intro hnn A' hA' u' hu'
    obtain ⟨A, hA, u, hu, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
    exact pw_absValNoNestedRef_substSym hpl (hnn A hA u hu)
  · intro ℓ hc; rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact (pw_anyValTree_substSym_iff (hzero.1 ℓ).2.2.2.1 (fun _ _ => ⟨rfl, rfl⟩)).mpr hc

private theorem pw_containsBorrowShrRes_of_isPlainVal {w : Val} (hpl : w.isPlainVal = Bool.true)
    (ℓ : Loan) : w.containsBorrowShrRes ℓ = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hpl; exact ih hpl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [Val.containsBorrowShrRes, ih₀ hpl.1, ih₁ hpl.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hpl

private theorem pw_hasBorInLoanShr_of_isPlainVal {w : Val} (hpl : w.isPlainVal = Bool.true)
    (ℓ : Loan) : w.hasBorInLoanShr ℓ = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hpl; exact ih hpl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [Val.hasBorInLoanShr, ih₀ hpl.1, ih₁ hpl.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hpl

private theorem pw_substSym_borrows_eq {v w : Val} {σ : SymId} (hpl : w.isPlainVal = Bool.true)
    (ℓ : Loan) :
    (Val.substSym σ w v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    (Val.substSym σ w v).hasBorInLoanShr ℓ = v.hasBorInLoanShr ℓ := by
  induction v with
  | sym _ _ | symB _ _ =>
    simp only [Val.substSym]; split
    · exact ⟨pw_containsBorrowShrRes_of_isPlainVal hpl ℓ, pw_hasBorInLoanShr_of_isPlainVal hpl ℓ⟩
    · exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.substSym, Val.containsBorrowShrRes, Val.hasBorInLoanShr] using ih
  | loanShr _ _ ih =>
    simp [Val.substSym, Val.containsBorrowShrRes, Val.hasBorInLoanShr, ih.1]
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substSym, Val.containsBorrowShrRes, Val.hasBorInLoanShr, ih₀.1, ih₀.2, ih₁.1, ih₁.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨rfl, rfl⟩

theorem State.substSym_preserves_borrowsHaveLoan {Ω : State} {σ : SymId} {w : Val}
    (hu : Ω.UniqueLoanShr) (hno : Ω.EnvBorrowsHaveLoan) (hshr : Ω.SharedLoansBorrowsHaveLoan)
    (hpl : w.isPlainVal = Bool.true) :
    (Ω.substSym σ w).EnvBorrowsHaveLoan ∧ (Ω.substSym σ w).SharedLoansBorrowsHaveLoan := by
  have hzero := pw_plainVal_counts_zero hpl
  have hcls : ∀ ℓ, Ω.containsLoanShr ℓ → (Ω.substSym σ w).containsLoanShr ℓ := fun ℓ h => by
    rw [State.containsLoanShr_iff_anyValTree] at h ⊢
    exact (pw_anyValTree_substSym_iff (hzero.1 ℓ).1 (fun _ _ => ⟨rfl, rfl⟩)).mpr h
  refine ⟨fun id u ℓ hg hb => ?_, ?_⟩
  · rw [State.substSym_apply] at hg
    cases hget : Ω id with
    | none => rw [hget] at hg; cases hg
    | some v =>
      rw [hget] at hg; cases hg
      rw [(pw_substSym_borrows_eq hpl ℓ).1] at hb
      exact hcls ℓ (hno id v ℓ hget hb)
  · have hall : Ω.AllSharedLoansBorrowsHaveLoan := hshr.to_all hu
    refine State.AllSharedLoansBorrowsHaveLoan.to_sharedLoansBorrowsHaveLoan (fun ℓ hany => ?_)
    apply hcls ℓ (hall ℓ ?_)
    rcases hany with ⟨id, u, hg, hb⟩ | ⟨A', hA', u', hu', hb⟩
    · rw [State.substSym_apply] at hg
      cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v =>
        rw [hget] at hg; cases hg
        rw [(pw_substSym_borrows_eq hpl ℓ).2] at hb
        exact .inl ⟨id, v, hget, hb⟩
    · obtain ⟨A, hA, v, hv, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
      rw [(pw_substSym_borrows_eq hpl ℓ).2] at hb
      exact .inr ⟨A, hA, v, hv, hb⟩

/-! ## (T1) `StateHasSymTy` from a lookup anywhere (env, abs, under shared loans). -/

theorem pw_lookup_root {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    ∃ u, ((∃ id, Ω id = some u) ∨ (∃ A ∈ Ω.abs, u ∈ A.vals)) ∧
      ∀ σ τ, (σ, τ) ∈ valAllSymTys v → (σ, τ) ∈ valAllSymTys u := by
  induction h generalizing v with
  | id i => exact ⟨v, .inl ⟨i, hlook⟩, fun _ _ hm => hm⟩
  | abs a idx =>
    dsimp only [State.lookup] at hlook
    cases hf : Ω.findAbs? a with
    | none => rw [hf] at hlook; cases hlook
    | some A =>
      rw [hf] at hlook
      have hA : A ∈ Ω.abs := List.mem_of_find?_eq_some hf
      exact ⟨v, .inr ⟨A, hA, List.mem_of_getElem? hlook⟩, fun _ _ hm => hm⟩
  | step h δ ih =>
    cases δ <;> dsimp only [State.lookup] at hlook <;> cases hup : Ω.lookup h with
    | none => simp [hup] at hlook
    | some w =>
      rw [hup] at hlook
      obtain ⟨u, hroot, hmem⟩ := ih hup
      refine ⟨u, hroot, fun σ τ hm => hmem σ τ ?_⟩
      cases w <;> simp at hlook <;> try contradiction
      all_goals (subst hlook; simp [valAllSymTys, hm])

theorem pw_listSumCnt_eq_of_pos {cnt : Val → Nat} {vs : List Val} (hle : listSumCnt cnt vs ≤ 1)
    {u u' : Val} (hu : u ∈ vs) (hu' : u' ∈ vs) (hp : 1 ≤ cnt u) (hp' : 1 ≤ cnt u') : u = u' := by
  induction vs with
  | nil => cases hu
  | cons x xs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hle
    have hxs : listSumCnt cnt xs ≤ 1 := by simp only [listSumCnt]; omega
    rcases List.mem_cons.mp hu with h1 | h1 <;> rcases List.mem_cons.mp hu' with h2 | h2
    · rw [h1, h2]
    · subst h1
      have := pw_le_listSumCnt_of_mem (cnt := cnt) h2; simp only [listSumCnt] at this; omega
    · subst h2
      have := pw_le_listSumCnt_of_mem (cnt := cnt) h1; simp only [listSumCnt] at this; omega
    · exact ih hxs h1 h2

theorem pw_absSumCnt_eq_of_pos {cnt : Val → Nat} {As : List RegionAbs} (hle : absSumCnt cnt As ≤ 1)
    {A B : RegionAbs} {u u' : Val} (hA : A ∈ As) (hu : u ∈ A.vals) (hB : B ∈ As) (hu' : u' ∈ B.vals)
    (hp : 1 ≤ cnt u) (hp' : 1 ≤ cnt u') : u = u' := by
  induction As with
  | nil => cases hA
  | cons C Cs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hle
    have hCs : absSumCnt cnt Cs ≤ 1 := by simp only [absSumCnt]; omega
    rcases List.mem_cons.mp hA with e1 | e1 <;> rcases List.mem_cons.mp hB with e2 | e2
    · subst e1 e2; exact pw_listSumCnt_eq_of_pos (by omega) hu hu' hp hp'
    · subst e1
      have h1 := pw_le_listSumCnt_of_mem (cnt := cnt) hu
      have h2 := Nat.le_trans (pw_le_listSumCnt_of_mem (cnt := cnt) hu') (pw_le_absSumCnt_of_mem (cnt := cnt) e2)
      simp only [absSumCnt] at h2; omega
    · subst e2
      have h1 := pw_le_listSumCnt_of_mem (cnt := cnt) hu'
      have h2 := Nat.le_trans (pw_le_listSumCnt_of_mem (cnt := cnt) hu) (pw_le_absSumCnt_of_mem (cnt := cnt) e1)
      simp only [absSumCnt] at h2; omega
    · exact ih hCs e1 e2

theorem stateHasSymTy_of_lookup_mem {Ω : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    (hΩ : PartialStateWF Ω) (hl : Ω.lookup h = some v) (hm : (σ, τ) ∈ valAllSymTys v) :
    StateHasSymTy Ω σ τ := by
  obtain ⟨u, hroot, hmem⟩ := pw_lookup_root hl
  have hmu : (σ, τ) ∈ valAllSymTys u := hmem σ τ hm
  have hpos : 1 ≤ u.countSym σ := pw_valAllSymTys_countSym_props.1 τ hmu
  obtain ⟨ha1, ha2, ha3, ha4⟩ := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
  rcases hroot with ⟨id₀, hg₀⟩ | ⟨A₀, hA₀, hu₀⟩
  · have habs_z : absSumCnt (Val.countSym σ) Ω.abs = 0 :=
      Classical.byContradiction fun hne => ha4 ⟨⟨id₀, u, hg₀, hpos⟩, Nat.pos_of_ne_zero hne⟩
    refine ⟨fun id v' hg τ' hm' => ?_, fun A hA v' hv' τ' hm' => ?_⟩
    · by_cases hid : id = id₀
      · subst hid; rw [hg₀] at hg; cases hg
        exact pw_valAllSymTys_countSym_props.2 (ha1 id u hg₀) τ' τ hm' hmu
      · exfalso; have := ha2 id₀ id u v' (Ne.symm hid) hg₀ hg hpos
        have := pw_valAllSymTys_countSym_props.1 τ' hm'; omega
    · exfalso; have := pw_absSumCnt_mem_eq_zero habs_z hA hv'
      have := pw_valAllSymTys_countSym_props.1 τ' hm'; omega
  · have habs_pos : 1 ≤ absSumCnt (Val.countSym σ) Ω.abs :=
      Nat.le_trans hpos (Nat.le_trans (pw_le_listSumCnt_of_mem hu₀) (pw_le_absSumCnt_of_mem hA₀))
    have hcu : u.countSym σ ≤ 1 :=
      Nat.le_trans (Nat.le_trans (pw_le_listSumCnt_of_mem hu₀) (pw_le_absSumCnt_of_mem hA₀)) ha3
    refine ⟨fun id v' hg τ' hm' => ?_, fun A hA v' hv' τ' hm' => ?_⟩
    · exfalso
      exact ha4 ⟨⟨id, v', hg, pw_valAllSymTys_countSym_props.1 τ' hm'⟩, habs_pos⟩
    · have hp' := pw_valAllSymTys_countSym_props.1 τ' hm'
      have heq := pw_absSumCnt_eq_of_pos ha3 hA₀ hu₀ hA hv' hpos hp'
      subst heq
      exact pw_valAllSymTys_countSym_props.2 hcu τ' τ hm' hmu

theorem pw_mem_valAllSymTys_of_stripLoans {v : Val} {σ : SymId} {τ : Ty}
    (h : v.stripLoans = .sym σ τ) : (σ, τ) ∈ valAllSymTys v := by
  induction v with
  | loanShr ℓ v ih => simp only [Val.stripLoans] at h; simpa [valAllSymTys] using ih h
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [valAllSymTys]
  | _ => simp [Val.stripLoans] at h

theorem stateHasSymTy_of_readPlace_sym {Ω : State} {k : Cap} {p : Place} {v : Val}
    {σ : SymId} {τ : Ty} (hΩ : PartialStateWF Ω) (hrd : ReadPlace Ω k p v)
    (hsym : v.stripLoans = .sym σ τ) : StateHasSymTy Ω σ τ := by
  cases hrd with
  | mk _ hlook _ => exact stateHasSymTy_of_lookup_mem hΩ hlook (pw_mem_valAllSymTys_of_stripLoans hsym)

/-! ## (T3) Abs-sym typing after substituting `σ ↦ inl/inr (sym σᵢ τᵢ)`. -/

theorem pw_valContainsSymWithTy_substSym {u w : Val} {σ σ' : SymId} {τ' : Ty}
    (h : valContainsSymWithTy (Val.substSym σ w u) σ' τ' = Bool.true) :
    valContainsSymWithTy u σ' τ' = Bool.true ∨
      ((∃ τ'', valContainsSymWithTy u σ τ'' = Bool.true) ∧ valContainsSymWithTy w σ' τ' = Bool.true) := by
  induction u with
  | sym σ₁ τ₁ | symB σ₁ τ₁ =>
    simp only [Val.substSym] at h
    split at h
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      exact .inr ⟨⟨τ₁, by simp [valContainsSymWithTy, heq.1]⟩, h⟩
    · exact .inl h
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.substSym, valContainsSymWithTy, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases ih₀ h with h' | ⟨⟨τ'', h''⟩, hw⟩
      · exact .inl (.inl h')
      · exact .inr ⟨⟨τ'', .inl h''⟩, hw⟩
    · rcases ih₁ h with h' | ⟨⟨τ'', h''⟩, hw⟩
      · exact .inl (.inr h')
      · exact .inr ⟨⟨τ'', .inr h''⟩, hw⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.substSym, valContainsSymWithTy] at h ⊢
    exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.substSym, valContainsSymWithTy] at h

theorem pw_ne_of_abs_contains_fresh {Ω : State} {A : RegionAbs} {u : Val} {σ' σ₀ : SymId} {τ' : Ty}
    (hA : A ∈ Ω.abs) (hu : u ∈ A.vals) (hct : valContainsSymWithTy u σ' τ' = Bool.true)
    (hfr : Ω.FreshSym σ₀) : VarKey.sym σ' ≠ VarKey.sym σ₀ := by
  intro e
  cases e
  have hcs : u.containsSym σ' = Bool.true :=
    Val.containsSym_iff_countSym_pos.mpr
      (pw_valAllSymTys_countSym_props.1 τ' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hct))
  exact hfr (Or.inr ⟨A, hA, by
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨u, hu, hcs⟩⟩)

end StmtSoundCases

end LeanDev.LLBCSharp.IrisWP
