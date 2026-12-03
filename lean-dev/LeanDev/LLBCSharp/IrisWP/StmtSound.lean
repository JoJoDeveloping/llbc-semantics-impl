import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.IrisWP.EvalAssignSound
import LeanDev.LLBCSharp.IrisWP.StmtSoundProj

/-!
# Symbolic Statement, Loop, and Function Call Soundness (`StmtSound`)

Proves unconditional Iris WP soundness for `SymEvalStmtITree`, `SymEvalContITree`,
`SymEvalLoopContITree`, general shared- and mutable-reference function calls (`callSymbolic`),
parameterized by `StateRelSoundProp` (discharged by `StateRelComplete.stateRelITree_sound`
downstream in `FnSound`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-- Soundness contract for `StateRelITree`, kept as a parameter in `StmtSound` so `StmtSound`
    builds in parallel with `StateRelSound` / `StateRelComplete` and is discharged in `FnSound`. -/
def StateRelSoundProp {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (P_rel : ∀ {R : Type} {Ω_l Ω_r : LLBCSharp.State} {k_r k_l : ContITree Eff R},
      StateRelITree Ω_l Ω_r k_r k_l → Prop) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (_hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l Ω_r : LLBCSharp.State} {k_r k_l : ContITree Eff R} {ρ : SemEnv Eff}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l),
    P_rel hrel → ReorgWF Ω_l ρ →
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜ReorgWF Ω_r ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ)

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

theorem OwnAbsEntry.extract_abs_bound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : SemEnv Eff}
    {q_req f_out : FracMap} (A : RegionAbs) :
    OwnAbsEntry (GF := GF) γt E L S S_sym ρ q_req f_out A ⊢
      ⌜∃ f, ρ.getBack A.absId = some f⌝ ∗ OwnAbsEntry γt E L S S_sym ρ q_req f_out A := by
  refine (BI.and_intro ?_ .rfl).trans BI.persistent_and_sep_mp
  dsimp only [OwnAbsEntry]
  iintro ⟨_, %v_back, %rawHeld, %projShrHeld, %projMutHeld, %hp, _, _⟩
  ipureintro; exact ⟨v_back, hp.1⟩

private theorem OwnAbsList.cons_iff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} (A : RegionAbs) (rest : List RegionAbs) :
    OwnAbsList (GF := GF) γt E L S S_sym ρ fracsReq fracsOut (A :: rest) ⊣⊢
      OwnAbsEntry γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      OwnAbsList γt E L S S_sym ρ fracsReq fracsOut rest :=
  (OwnAbsList.pushAbsList [A] rest).trans
    (BI.sep_congr_left ((OwnAbsList.pushAbs [] A).trans BI.emp_sep))

theorem OwnAbsList.extract_abs_bound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : SemEnv Eff}
    {fracsReq fracsOut : AbsId → FracMap} (abs : List RegionAbs) :
    OwnAbsList (GF := GF) γt E L S S_sym ρ fracsReq fracsOut abs ⊢
      ⌜∀ A ∈ abs, ∃ f, ρ.getBack A.absId = some f⌝ ∗
      OwnAbsList γt E L S S_sym ρ fracsReq fracsOut abs := by
  induction abs with
  | nil =>
    iintro Hemp
    isplitl []; · ipureintro; intro A hA; cases hA
    · iexact Hemp
  | cons A rest ih =>
    iintro Hlist
    icases (OwnAbsList.cons_iff A rest).mp $$ Hlist with ⟨HA, Hrest⟩
    icases (OwnAbsEntry.extract_abs_bound A) $$ HA with ⟨%hA, HA'⟩
    icases ih $$ Hrest with ⟨%hrest, Hrest'⟩
    isplitl []
    · ipureintro
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hBm
      · exact hA
      · exact hrest B hBm
    · iapply (OwnAbsList.cons_iff A rest).mpr
      iframe HA' Hrest'

theorem OwnStateFrameAt.extract_semWF {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    (hwf : ReorgWF Ω ρ) :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      ⌜({ Ω := Ω, ρ := ρ } : LLBCSharp.EnvStateITree Eff).SemWF⌝ ∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext := by
  unfold OwnStateFrameAt OwnStateWith
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    %hpin, %hp, Henv, Habs, Hpool, Hsym⟩
  icases (OwnAbsList.extract_abs_bound Ω.abs) $$ Habs with ⟨%habs_bound, Habs'⟩
  isplitl []
  · ipureintro
    exact ⟨sym_bound_of_stateSymWT hwf.symWT, habs_bound⟩
  · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    isplitl []; · ipureintro; exact hp
    · iframe Henv Habs' Hpool Hsym

end CoreDefs



/-! ### Pure `ReorgITreeM`, `EvalOp`, `EvalRval`, `Assign`, `SubstSym`, and `CallSymbolic` WF Preservation -/

section PureWFPreservation

def EnvSymWTAt (ρ : DataEnv) (v : Val) : Prop :=
  ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
    ∃ hv_σ, ρ.lookup? (.sym σ) = some hv_σ ∧ DataValHasTy hv_σ (eraseTyData τ)

theorem valSymHasNoBorrows_of_envSymWTAt {ρ : DataEnv} {v : Val} (_ : EnvSymWTAt ρ v) :
    valSymHasNoBorrows v = Bool.true := rfl

private theorem state_containsLoanShr_of_findSharedLoanVal? {Ω : LLBCSharp.State} {w : Val} {ℓ : Loan}
    (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    obtain ⟨⟨id, v⟩, hmem, hfv⟩ := List.exists_of_findSome?_eq_some h₁
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfv)⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v, hmemv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hmemv,
      Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hfv)⟩⟩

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

theorem OwnStateFrameAt.extract_envSymWT {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      ⌜(∀ id v, Ω id = some v → EnvSymWTAt ρ.vars v) ∧
        (∀ ℓ q, qTargets ℓ = some q → ¬ Ω.containsLoanShr ℓ) ∧
        ((∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → qTargets ℓ = none) →
          Ω.EnvBorrowsHaveLoan)⌝ ∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext := by
  unfold OwnStateFrameAt OwnStateWith
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin,
    ⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hpool_sub, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsym⟩
  have hmono : ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ⊢
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
      ⌜∀ id v, Ω id = some v →
        EnvSymWTAt ρ.vars v ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ := by
    refine (BI.BigSepM.bigSepM_mono fun _ => OwnIdEntry.extract_envSymWTAt.trans BI.sep_comm.mp).trans ?_
    rw [BI.BigSepM.bigSepM_sep_eq]
    exact BI.sep_mono_right (BI.BigSepM.bigSepM_pure_intro.trans (BI.pure_mono fun h => h))
  icases hmono $$ Henv with ⟨Henv', %hall⟩
  isplitl []
  · ipureintro
    refine ⟨fun id v hid => (hall id v hid).1, fun ℓ q hq => (hqt ℓ q hq).2.1, fun hqt_env id v ℓ hid hb => ?_⟩
    obtain ⟨u_pl, hv_s, hSℓ⟩ := (hall id v hid).2 ℓ hb
    obtain ⟨w, hfind, _⟩ := hagree ℓ u_pl hv_s (hqt_env id v ℓ hid hb) hSℓ
    exact state_containsLoanShr_of_findSharedLoanVal? hfind
  · iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    isplitl []
    · ipureintro
      exact ⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hpool_sub, hpool_res, hshr_e, hshr_a, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
    · iframe Henv' Habs Hpool Hsym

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

private theorem val_treeSum_fBorShrRes_eq_zero {ℓ : Loan} {v : Val}
    (h : v.containsBorrowShrRes ℓ = Bool.false) : v.treeSum (fBorShrRes ℓ) = 0 := by
  cases hz : v.treeSum (fBorShrRes ℓ) with
  | zero => rfl
  | succ n =>
    exfalso
    have := (Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mpr (by omega)
    rw [this] at h; cases h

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

private theorem copyValEnv_freshSym_of_changed {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {S : EnvStateITree Eff} {v u : Val} {ρ' : SemEnv Eff} {σ : SymId} {τ : Ty}
    (hc : CopyValEnvI m S v u ρ') (hu : u = .sym σ τ)
    (hchg : ρ'.getVar (.sym σ) ≠ S.ρ.getVar (.sym σ)) : S.Ω.FreshSym σ := by
  induction hc with
  | sharedLoan _ ih => exact ih hu hchg
  | sym _ hfresh _ _ => cases hu; exact hfresh
  | scalar | rawPtr | sharedBorrow | sumLeft | sumRight | pair => cases hu

theorem evalOpEnv_freshSym_of_changed_sym {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : Operand} {σ : SymId} {τ : Ty}
    (heval : EvalOpEnvI m S₀ op (.sym σ τ) S₁)
    (hchg : S₁.ρ.getVar (.sym σ) ≠ S₀.ρ.getVar (.sym σ)) : S₁.Ω.FreshSym σ := by
  generalize hu : Val.sym σ τ = u at heval
  induction heval with
  | move => exact absurd rfl hchg
  | @copy S _ _ _ ρ' _ hc => simpa using copyValEnv_freshSym_of_changed hc hu.symm (by simpa using hchg)
  | const | sumLeft | sumRight | pair => cases hu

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

theorem SubstPlainSpec.of_freshSym {Ω : LLBCSharp.State} {σ : SymId} {w : Val}
    (hfr : Ω.FreshSym σ) (hpl : w.isPlainVal = Bool.true) (hsz : w.sizeof = w.ty.sizeof)
    (hcz : w.countSym σ = 0) (hle : ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ')) :
    SubstPlainSpec Ω σ w :=
  SubstPlainSpec.of_isZeroOf_countSym (isZeroOf_countSym_of_freshSym hfr) hpl hsz hcz hle

private theorem move_containsBorrowShrRes_or {Ω Ω' : LLBCSharp.State} {h : Hole} {v : Val}
    {p : Place} {ℓ : Loan} (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.bot p.ty) = some Ω') (hc : Ω.containsBorrowShrRes ℓ) :
    Ω'.containsBorrowShrRes ℓ ∨ v.containsBorrowShrRes ℓ = Bool.true := by
  by_cases hbv : v.containsBorrowShrRes ℓ = Bool.true
  · exact .inr hbv
  · left
    have hfalse : v.containsBorrowShrRes ℓ = Bool.false := by
      cases hc_eq : v.containsBorrowShrRes ℓ <;> simp_all
    rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact State.AnyValTree.to_update_le hlook hupd (hall.uniqueAbsIn _)
      (by simp [Val.treeSum, fBorShrRes, val_treeSum_fBorShrRes_eq_zero hfalse]) hc

theorem EvalOp.containsBorrowShrRes_or {m : SymMode} {Ω Ω' : LLBCSharp.State}
    {op : Operand} {v : Val} {ℓ : Loan} (hall : Ω.AllUniqueAbs)
    (heval : EvalOp m Ω op v Ω') (hc : Ω.containsBorrowShrRes ℓ) :
    Ω'.containsBorrowShrRes ℓ ∨ v.containsBorrowShrRes ℓ = Bool.true := by
  induction heval with
  | move _ hlook _ hupd _ => exact move_containsBorrowShrRes_or hall hlook hupd hc
  | copy | const => exact .inl hc
  | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih hall hc
  | pair h₀ _ _ ih₀ ih₁ =>
    rcases ih₀ hall hc with h₁ | hv₀
    · rcases ih₁ (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀]; exact hall) h₁ with h₂ | hv₁
      · exact .inl h₂
      · exact .inr (by simp [Val.containsBorrowShrRes, hv₁])
    · exact .inr (by simp [Val.containsBorrowShrRes, hv₀])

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
  · have hrel := StateRelCoreI.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
      (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
        (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl))
      hvalid
    exact StateRelCoreI.preserves_partialWF hrel hΩ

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

theorem ReorgWF.of_frame_and_abs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    (hwf : PartialStateWF Ω) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (henv_bor : (∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → qTargets ℓ = none) ∨
      Ω.EnvBorrowsHaveLoan)
    (hshr_bor : Ω.SharedLoansBorrowsHaveLoan)
    (habs_sym : ∀ σ τ, (∃ A ∈ Ω.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (habs_nr : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hproj : StateProjWF Ω)
    (hnp : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnw : ∀ A ∈ Ω.abs, A.waitsOn = []) :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      ⌜ReorgWF Ω ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext := by
  iintro Hfr
  icases OwnStateFrameAt.extract_envSymWT $$ Hfr with ⟨⟨%henvWT, _, %hbor_from_qt⟩, Hfr'⟩
  isplitl []
  · ipureintro
    refine ⟨hwf, hu, hclean, henv_bor.elim hbor_from_qt id, hshr_bor, ?_, ?_, hproj, hnp, hnw⟩
    · intro σ τ hcon
      rcases hcon with ⟨id, v, hg, hc⟩ | hA
      · exact (henvWT id v hg) σ τ hc
      · exact habs_sym σ τ hA
    · exact ⟨fun id v hg => valSymHasNoBorrows_of_envSymWTAt (henvWT id v hg), habs_nr⟩
  · iexact Hfr'

private theorem state_abs_map_waitsOn_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.waitsOn = Ω.abs.map RegionAbs.waitsOn := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem evalRval_abs_map_waitsOn {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') :
    Ω'.abs.map RegionAbs.waitsOn = Ω.abs.map RegionAbs.waitsOn := by
  cases hrv with
  | op h => rw [EvalOp.abs_eq h]
  | mutBorrow hr _ _ _ hu _ _ =>
    rw [State.update_abs_eq_of_not_insideAbs (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hu]
  | reservedBorrow hr _ _ _ hu =>
    rw [State.update_abs_eq_of_not_insideAbs (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hu]
  | sharedBorrow _ _ _ _ hupd _ => exact state_abs_map_waitsOn_update hupd
  | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ => rw [EvalOp.abs_eq h]
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    rw [EvalOp.abs_eq h₁, EvalOp.abs_eq h₀]

private theorem state_abs_map_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map]
    exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem state_containsSym_of_projBorrows {Ω : State} {A : RegionAbs} {σ : SymId}
    {τ : Ty} {R : List RegionVar} (hA : A ∈ Ω.abs) (hp : AbsProj.projBorrows σ τ R ∈ A.projs) :
    Ω.containsSym σ :=
  .inr ⟨A, hA, by
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨.projBorrows σ τ R, hp, by simp [AbsProj.containsSym]⟩⟩

private theorem extSymCtxPin_of_update_same {S_sym_ext S_sym S_sym' : SymCtx} {Ω Ω' : State}
    {h : Hole} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ sr, S_sym_ext σ = some sr → w.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' Ω' := by
  intro σ sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ sr hs
  have hprojs := state_abs_map_projs_update hupd
  refine ⟨?_, ?_, ?_, (hS σ sr hs).trans hss⟩
  · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (hprojs ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact ⟨A', hA', τ, R, hp' ▸ hp⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (hprojs.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
    exact hnl B hB p (hpB ▸ hp') hpl hpid
  · intro hc
    rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
    · rw [hw σ sr hs] at hwc; cases hwc
    · exact hnv hΩc

private theorem extSymCtxPin_of_set {S_sym_ext S_sym S_sym' : SymCtx} {Ω : State}
    {id : Ident} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hw : ∀ σ sr, S_sym_ext σ = some sr → w.containsSym σ = Bool.false)
    (hS : ∀ σ sr, S_sym_ext σ = some sr → S_sym' σ = S_sym σ) :
    ExtSymCtxPin S_sym_ext S_sym' (Ω.set id w) :=
  extSymCtxPin_of_update_same (h := .id id) hpin rfl hw hS

private theorem val_containsSym_substSym_false {σ σ_ext : SymId} {w : Val}
    (hw : w.containsSym σ_ext = Bool.false) :
    ∀ u : Val, u.containsSym σ_ext = Bool.false → (Val.substSym σ w u).containsSym σ_ext = Bool.false
  | .sym σ' τ, hu => by
    simp only [Val.substSym]
    split
    · exact hw
    · exact hu
  | .symB σ' τ, hu => by
    simp only [Val.substSym]
    split
    · exact hw
    · exact hu
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .ignored _, _
  | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ => rfl
  | .left u _, hu | .right u _, hu | .borrowMut _ u, hu | .loanShr _ u, hu =>
    val_containsSym_substSym_false hw u hu
  | .pair u₀ u₁, hu => by
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hu
    simp only [Val.substSym, Val.containsSym, Bool.or_eq_false_iff]
    exact ⟨val_containsSym_substSym_false hw u₀ hu.1, val_containsSym_substSym_false hw u₁ hu.2⟩

private theorem extSymCtxPin_of_substSym {S_sym_ext S_sym : SymCtx} {Ω : State}
    {σ : SymId} {w : Val} (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hw : ∀ σ' sr, S_sym_ext σ' = some sr → w.containsSym σ' = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym (Ω.substSym σ w) := by
  intro σ' sr hs
  obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ' sr hs
  refine ⟨⟨A.substSym σ w, List.mem_map_of_mem hA, τ, R, hp⟩, ?_, ?_, hss⟩
  · intro A' hA' p hp' hpl hpid
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
    exact hnl B hB p hp' hpl hpid
  · intro hc
    rcases hc with ⟨id, v', hg', hvc⟩ | ⟨A', hA', hAc⟩
    · rw [State.substSym_apply] at hg'
      cases hg : Ω id with
      | none => rw [hg] at hg'; cases hg'
      | some u =>
        rw [hg] at hg'; cases hg'
        have hu : u.containsSym σ' = Bool.false :=
          Bool.eq_false_iff.mpr fun hu' => hnv (Or.inl ⟨id, u, hg, hu'⟩)
        rw [val_containsSym_substSym_false (hw σ' sr hs) u hu] at hvc; cases hvc
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
      simp only [RegionAbs.containsValsSym, RegionAbs.substSym, List.any_eq_true, List.mem_map] at hAc
      obtain ⟨_, ⟨u, hu_m, rfl⟩, hvc⟩ := hAc
      have hu : u.containsSym σ' = Bool.false :=
        Bool.eq_false_iff.mpr fun hu' => hnv (Or.inr ⟨B, hB, by
          simp only [RegionAbs.containsValsSym, List.any_eq_true]; exact ⟨u, hu_m, hu'⟩⟩)
      rw [val_containsSym_substSym_false (hw σ' sr hs) u hu] at hvc; cases hvc

private theorem copyVal_containsSym_false {m : SymMode} {Ω : State} {σ_ext : SymId}
    (hnfr : ¬ Ω.FreshSym σ_ext)
    {v v' : Val} (hcopy : CopyVal m Ω v v') (hv : v.containsSym σ_ext = Bool.false) :
    v'.containsSym σ_ext = Bool.false := by
  induction hcopy with
  | scalar _ => exact hv
  | rawPtr _ _ _ => exact hv
  | sharedBorrow _ _ => exact hv
  | sharedLoan _ ih => exact ih hv
  | sumLeft _ ih => exact ih hv
  | sumRight _ ih => exact ih hv
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv ⊢
    exact ⟨ih₀ hv.1, ih₁ hv.2⟩
  | sym _ hfr _ =>
    simp only [Val.containsSym]
    exact beq_false_of_ne (fun he => hnfr (he ▸ hfr))

private theorem evalOp_preserves_extSymCtxPin {m : SymMode} {S_sym_ext S_sym : SymCtx}
    {Ω Ω' : State} {op : Operand} {v : Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hev : EvalOp m Ω op v Ω') :
    ExtSymCtxPin S_sym_ext S_sym Ω' ∧ (∀ σ sr, S_sym_ext σ = some sr → v.containsSym σ = Bool.false) := by
  induction hev with
  | move _ hlook _ hupd _ =>
    refine ⟨extSymCtxPin_of_update_same hpin hupd (fun _ _ _ => rfl) (fun _ _ _ => rfl), fun σ sr hs => ?_⟩
    exact Bool.eq_false_iff.mpr fun hc => (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hlook hc)
  | copy hread hcopy =>
    refine ⟨hpin, fun σ sr hs => ?_⟩
    obtain ⟨⟨A, hA, τ, R, hp⟩, _, hnv, _⟩ := hpin σ sr hs
    cases hread with | @mk h _ hl _ =>
    have hv₀ : _ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_lookup hl hc)
    exact copyVal_containsSym_false (fun hfr => hfr (state_containsSym_of_projBorrows hA hp)) hcopy hv₀
  | const _ => exact ⟨hpin, fun _ _ _ => rfl⟩
  | sumLeft _ ih => exact ih hpin
  | sumRight _ ih => exact ih hpin
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hpin₁, hv₀⟩ := ih₀ hpin
    obtain ⟨hpin₂, hv₁⟩ := ih₁ hpin₁
    exact ⟨hpin₂, fun σ sr hs => by simp [Val.containsSym, hv₀ σ sr hs, hv₁ σ sr hs]⟩

private theorem evalArgs_preserves_extSymCtxPin {m : SymMode} {S_sym_ext S_sym : SymCtx} :
    ∀ {Ω Ω' : State} {args : List Operand} {vs : List Val},
      ExtSymCtxPin S_sym_ext S_sym Ω → EvalArgs m Ω args vs Ω' →
      ExtSymCtxPin S_sym_ext S_sym Ω' ∧ (∀ σ sr, S_sym_ext σ = some sr → ∀ v ∈ vs, v.containsSym σ = Bool.false)
  | _, _, [], [], hpin, .nil _ => ⟨hpin, fun _ _ _ _ hv => by cases hv⟩
  | _, _, _ :: _, _ :: _, hpin, .cons h₀ hrest => by
    obtain ⟨hpin₁, hv₀⟩ := evalOp_preserves_extSymCtxPin hpin h₀
    obtain ⟨hpin₂, hvs⟩ := evalArgs_preserves_extSymCtxPin hpin₁ hrest
    refine ⟨hpin₂, fun σ sr hs w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact hv₀ σ sr hs
    · exact hvs σ sr hs w hw'

private theorem evalRval_preserves_extSymCtxPin {m : SymMode} {S_sym_ext S_sym : SymCtx} :
    ∀ {Ω Ω' : State} {rv : Rval} {v : Val},
      ExtSymCtxPin S_sym_ext S_sym Ω → EvalRval m Ω rv v Ω' →
      ExtSymCtxPin S_sym_ext S_sym Ω' ∧ (∀ σ sr, S_sym_ext σ = some sr → v.containsSym σ = Bool.false)
  | _, _, _, _, hpin, .op hev => evalOp_preserves_extSymCtxPin hpin hev
  | Ω, Ω', _, _, hpin, .mutBorrow _ hlook _ _ hupd _ _ => by
    refine ⟨extSymCtxPin_of_update_same hpin hupd (fun _ _ _ => rfl) (fun _ _ _ => rfl), fun σ sr hs => ?_⟩
    exact Bool.eq_false_iff.mpr fun hc => (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hlook hc)
  | Ω, Ω', _, _, hpin, .sharedBorrow _ hlook _ hloan hupd _ => by
    refine ⟨extSymCtxPin_of_update_same hpin hupd ?_ (fun _ _ _ => rfl), fun _ _ _ => rfl⟩
    intro σ sr hs
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
    · exact Bool.eq_false_iff.mpr fun hc => (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hlook hc)
    · exact Bool.eq_false_iff.mpr fun hc => (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hlook hc)
  | Ω, Ω', _, _, hpin, .reservedBorrow _ hlook _ hloan hupd => by
    refine ⟨extSymCtxPin_of_update_same hpin hupd ?_ (fun _ _ _ => rfl), fun _ _ _ => rfl⟩
    intro σ sr hs
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
    · exact Bool.eq_false_iff.mpr fun hc => (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hlook hc)
    · exact Bool.eq_false_iff.mpr fun hc => (hpin σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hlook hc)
  | _, _, _, _, hpin, .unOpNeg hev | _, _, _, _, hpin, .unOpNot hev =>
    ⟨(evalOp_preserves_extSymCtxPin hpin hev).1, fun _ _ _ => rfl⟩
  | _, _, _, _, hpin, .binOpAdd hev₀ hev₁ | _, _, _, _, hpin, .binOpSub hev₀ hev₁
  | _, _, _, _, hpin, .binOpMul hev₀ hev₁ | _, _, _, _, hpin, .binOpLe hev₀ hev₁
  | _, _, _, _, hpin, .binOpEq hev₀ hev₁ =>
    ⟨(evalOp_preserves_extSymCtxPin (evalOp_preserves_extSymCtxPin hpin hev₀).1 hev₁).1, fun _ _ _ => rfl⟩
  | _, _, _, _, hpin, .unOpNegSym _ hev hfr | _, _, _, _, hpin, .unOpNotSym _ hev hfr => by
    have hpin' := (evalOp_preserves_extSymCtxPin hpin hev).1
    refine ⟨hpin', fun σ sr hs => ?_⟩
    obtain ⟨⟨A, hA, τ, R, hp⟩, _, _, _⟩ := hpin' σ sr hs
    simp only [Val.containsSym]
    exact beq_false_of_ne fun he => hfr (he ▸ state_containsSym_of_projBorrows hA hp)
  | _, _, _, _, hpin, .binOpArithSym _ _ hev₀ hev₁ _ _ _ hfr
  | _, _, _, _, hpin, .binOpCmpSym _ _ hev₀ hev₁ _ _ _ hfr => by
    have hpin' := (evalOp_preserves_extSymCtxPin (evalOp_preserves_extSymCtxPin hpin hev₀).1 hev₁).1
    refine ⟨hpin', fun σ sr hs => ?_⟩
    obtain ⟨⟨A, hA, τ, R, hp⟩, _, _, _⟩ := hpin' σ sr hs
    simp only [Val.containsSym]
    exact beq_false_of_ne fun he => hfr (he ▸ state_containsSym_of_projBorrows hA hp)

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
    (heq_wp : ∀ {R : Type} (k : ContITree Eff R) (Φ_panic : IProp GF) (Φ_itree : R → IProp GF),
      LeanDev.ITree.Iris.wpMWith E Φ_panic (applyAssignITree Ω₀ p rv v v_p u k ρ₀) Φ_itree =
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ_final) Φ_itree) :
    ⊢ (|={E}=> ⌜ρ_final.getVar (.sym σ) = some hv₀⌝ : IProp GF) := by
  let Ψ : Option DataVal → IProp GF := fun r => iprop(⌜r = some hv₀⌝)
  have h1 := heq_wp (fun ρ => .ret (ρ.getVar (.sym σ))) iprop(False) Ψ
  have h2 := heq_wp (fun _ => .ret (some hv₀)) iprop(False) Ψ
  rw [applyAssignITree_const_sym hv_disj _ _ (fun _ hρ => by rw [hρ]) ρ₀ hρ₀] at h1
  have h3 := h1.symm.trans h2
  dsimp only [LeanDev.ITree.Iris.wpMWith] at h3
  rw [LeanDev.ITree.Iris.wpWith_ret, LeanDev.ITree.Iris.wpWith_ret] at h3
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
    (heq_wp : ∀ {R : Type} (k : ContITree Eff R) (Φ_panic : IProp GF) (Φ_itree : R → IProp GF),
      LeanDev.ITree.Iris.wpMWith E Φ_panic (applyAssignITree Ω₀ p rv v v_p u k ρ₀) Φ_itree =
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k ρ_final) Φ_itree) :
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

section CallWFPreservation

/-! ### General (Shared-Reference) `EvalArgs` / `InstSig` / Call WF Preservation (`CallWF`) -/

private theorem cw_anyValTree_of_set_none {f : Val → Nat} {Ω : LLBCSharp.State} {id : Ident} {w : Val}
    (hnone : Ω id = none) (h : State.AnyValTree f Ω) : State.AnyValTree f (Ω.set id w) := by
  rcases h with ⟨id', u, hg, hp⟩ | hA
  · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
    exact .inl ⟨id', u, by rwa [State.set_ne _ _ hne], hp⟩
  · exact .inr hA

private theorem cw_val_countLoanShr_and_clean_zero_of_treeSum {v : Val}
    (hz : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0) :
    (∀ ℓ, v.countLoanShr ℓ = 0) ∧ v.badLoanShrClean = 0 := by
  refine ⟨fun ℓ => ?_, ?_⟩
  · induction v with
    | loanShr ℓ₀ _ => have := hz ℓ₀; simp [Val.treeSum, fLoanShr] at this
    | pair _ _ ih₀ ih₁ =>
      have a := ih₀ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      have b := ih₁ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      simp [Val.countLoanShr, a, b]
    | left _ _ ih | right _ _ ih => exact ih hz
    | borrowMut _ _ ih => exact ih fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  · induction v with
    | loanShr ℓ₀ _ => have := hz ℓ₀; simp [Val.treeSum, fLoanShr] at this
    | pair _ _ ih₀ ih₁ =>
      have a := ih₀ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      have b := ih₁ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      simp [Val.badLoanShrClean, a, b]
    | left _ _ ih | right _ _ ih => exact ih hz
    | borrowMut _ _ ih => exact ih fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl

private theorem cw_val_containsLoan_of_countBorrowMut_pos {v : Val} {ℓ : Loan}
    (h : 1 ≤ v.countBorrowMut ℓ) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowMut ℓ' v₀ ih =>
    by_cases heq : ℓ = ℓ'
    · subst heq; simp [Val.containsLoan]
    · simp only [Val.countBorrowMut, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      simp [Val.containsLoan, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    change 1 ≤ v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    rcases (show 1 ≤ v₀.countBorrowMut ℓ ∨ 1 ≤ v₁.countBorrowMut ℓ by omega) with h₀ | h₁
    · exact .inl (ih₀ h₀)
    · exact .inr (ih₁ h₁)
  | left _ _ ih | right _ _ ih => exact ih h
  | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.countBorrowMut] at h

private theorem cw_val_containsLoan_of_countLoanMut_pos {v : Val} {ℓ : Loan}
    (h : 1 ≤ v.countLoanMut ℓ) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut ℓ' _ =>
    by_cases heq : ℓ = ℓ'
    · subst heq; simp [Val.containsLoan]
    · simp [Val.countLoanMut, beq_false_of_ne heq] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    change 1 ≤ v₀.countLoanMut ℓ + v₁.countLoanMut ℓ at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    rcases (show 1 ≤ v₀.countLoanMut ℓ ∨ 1 ≤ v₁.countLoanMut ℓ by omega) with h₀ | h₁
    · exact .inl (ih₀ h₀)
    · exact .inr (ih₁ h₁)
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ _ ih => simp [Val.containsLoan, ih h]
  | loanShr _ _ ih => simp [Val.containsLoan, ih h]
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.countLoanMut] at h

private theorem cw_PI_inv_pair {ρ : RegionVar} {kpRegions : List RegionVar} {v : Val} {τ₀ τ₁ : Ty}
    {vals : List Val} {projs : List AbsProj} (h : ProjInput ρ kpRegions v (.pair τ₀ τ₁) vals projs) :
    (vals = [] ∧ projs = [] ∧ Ty.containsRegion ρ (.pair τ₀ τ₁) = Bool.false) ∨
    ∃ v₀ v₁ vals₀ vals₁ projs₀ projs₁, v = .pair v₀ v₁ ∧ vals = vals₀ ++ vals₁ ∧
      projs = projs₀ ++ projs₁ ∧
      ProjInput ρ kpRegions v₀ τ₀ vals₀ projs₀ ∧ ProjInput ρ kpRegions v₁ τ₁ vals₁ projs₁ := by
  cases h with
  | ignore hnc => exact .inl ⟨rfl, rfl, hnc⟩
  | pair h₀ h₁ => exact .inr ⟨_, _, _, _, _, _, rfl, rfl, rfl, h₀, h₁⟩
  | symProj _ _ _ hhead _ => cases hhead

private theorem cw_PI_inv_sum {ρ : RegionVar} {kpRegions : List RegionVar} {v : Val} {τ₀ τ₁ : Ty}
    {vals : List Val} {projs : List AbsProj} (h : ProjInput ρ kpRegions v (.sum τ₀ τ₁) vals projs) :
    (vals = [] ∧ projs = [] ∧ Ty.containsRegion ρ (.sum τ₀ τ₁) = Bool.false) ∨
    (∃ v₀ τ₁', v = .left v₀ τ₁' ∧ ProjInput ρ kpRegions v₀ τ₀ vals projs) ∨
    (∃ v₁ τ₀', v = .right v₁ τ₀' ∧ ProjInput ρ kpRegions v₁ τ₁ vals projs) ∨
    (vals = [] ∧ ∃ σ τ', v = .symB σ τ') := by
  cases h with
  | ignore hnc => exact .inl ⟨rfl, rfl, hnc⟩
  | sumLeft h₀ _ _ => exact .inr (.inl ⟨_, _, rfl, h₀⟩)
  | sumRight h₁ _ _ => exact .inr (.inr (.inl ⟨_, _, rfl, h₁⟩))
  | symProj => exact .inr (.inr (.inr ⟨rfl, _, _, rfl⟩))

private theorem cw_PI_inv_refMut {ρ : RegionVar} {kpRegions : List RegionVar} {v : Val}
    {ρ₀ : RegionVar} {τ₀ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput ρ kpRegions v (.refMut ρ₀ τ₀) vals projs) :
    vals = [] ∨
    ∃ ℓ v', ρ = ρ₀ ∧ v = .borrowMut ℓ v' ∧ vals = [.borrowMut ℓ (.ignored τ₀)] := by
  cases h with
  | ignore _ | symProj => exact .inl rfl
  | «mut» _ => exact .inr ⟨_, _, rfl, rfl, rfl⟩
  | mutKeyPres =>
    by_cases heq : ρ = ρ₀
    · subst heq; exact .inr ⟨_, _, rfl, rfl, by simp⟩
    · exact .inl (by simp [beq_false_of_ne heq])

private theorem cw_PI_flatten_countBorrowMut_le_other {ρ : RegionVar} {kpRegions : List RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput ρ kpRegions v τ vals projs)
    (hnt : match τ with | .pair _ _ | .sum _ _ | .refMut _ _ => False | _ => True)
    (ℓ : Loan) : (vals.map (Val.countBorrowMut ℓ)).sum = 0 := by
  cases h with
  | ignore | symProj => rfl
  | shared => rfl
  | sharedOpaque => split <;> rfl
  | pair | sumLeft | sumRight | «mut» | mutKeyPres => cases hnt

private theorem cw_PI_flatten_countBorrowMut_le {regions kpRegions : List RegionVar}
    (hnd : regions.Nodup) (ℓ : Loan) :
    ∀ (τ : Ty) {v : Val} {f : RegionVar → List Val × List AbsProj},
      (∀ ρ ∈ regions, ProjInput ρ kpRegions v τ (f ρ).1 (f ρ).2) →
      (regions.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum ≤
        v.countBorrowMut ℓ
  | .pair τ₀ τ₁, v, f, hf => by
    by_cases hall_ign : ∀ ρ ∈ regions, (f ρ).1 = [] ∧ (f ρ).2 = []
    · have hz : (regions.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
        clear hnd hf; induction regions with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, (hall_ign r (.head _)).1,
            List.map_nil, List.sum_nil, Nat.zero_add]
          exact ih (fun r' hr' => hall_ign r' (.tail _ hr'))
      omega
    · have hex : ∃ ρ ∈ regions, ¬ ((f ρ).1 = [] ∧ (f ρ).2 = []) :=
        Classical.byContradiction fun hne => hall_ign fun ρ hρ =>
          Classical.byContradiction fun hne' => hne ⟨ρ, hρ, hne'⟩
      obtain ⟨ρ_ex, hρ_ex, hne⟩ := hex
      rcases cw_PI_inv_pair (hf ρ_ex hρ_ex) with ⟨h1, h2, _⟩ | ⟨v₀, v₁, _, _, _, _, rfl, _, _, _, _⟩
      · exact absurd ⟨h1, h2⟩ hne
      · have hex_decomp : ∀ ρ, ρ ∈ regions → ∃ p₀ p₁ : List Val × List AbsProj,
            ProjInput ρ kpRegions v₀ τ₀ p₀.1 p₀.2 ∧ ProjInput ρ kpRegions v₁ τ₁ p₁.1 p₁.2 ∧
            (f ρ).1 = p₀.1 ++ p₁.1 := by
          intro ρ hρ
          rcases cw_PI_inv_pair (hf ρ hρ) with ⟨w_eq, _, hnc⟩ | ⟨_, _, u₀, u₁, p₀, p₁, hv_eq, w_eq, _, hi₀, hi₁⟩
          · simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
            exact ⟨([], []), ([], []), .ignore hnc.1, .ignore hnc.2, by simp [w_eq]⟩
          · cases hv_eq
            exact ⟨(u₀, p₀), (u₁, p₁), hi₀, hi₁, w_eq⟩
        classical
        let g₀ : RegionVar → List Val × List AbsProj := fun ρ =>
          if h : ρ ∈ regions then (hex_decomp ρ h).choose else ([], [])
        let g₁ : RegionVar → List Val × List AbsProj := fun ρ =>
          if h : ρ ∈ regions then (hex_decomp ρ h).choose_spec.choose else ([], [])
        have hg : ∀ ρ ∈ regions, ProjInput ρ kpRegions v₀ τ₀ (g₀ ρ).1 (g₀ ρ).2 ∧
            ProjInput ρ kpRegions v₁ τ₁ (g₁ ρ).1 (g₁ ρ).2 ∧
            ((f ρ).1.map (Val.countBorrowMut ℓ)).sum =
              ((g₀ ρ).1.map (Val.countBorrowMut ℓ)).sum +
              ((g₁ ρ).1.map (Val.countBorrowMut ℓ)).sum := by
          intro ρ hρ
          have hs := (hex_decomp ρ hρ).choose_spec.choose_spec
          have hg₀ : g₀ ρ = (hex_decomp ρ hρ).choose := by dsimp only [g₀]; split; rfl; contradiction
          have hg₁ : g₁ ρ = (hex_decomp ρ hρ).choose_spec.choose := by dsimp only [g₁]; split; rfl; contradiction
          rw [hg₀, hg₁]
          refine ⟨hs.1, hs.2.1, ?_⟩
          have hmap := congrArg (List.map (Val.countBorrowMut ℓ)) hs.2.2
          rw [List.map_append] at hmap
          exact (congrArg List.sum hmap).trans (List.sum_append)
        have hsum_add : ∀ rs : List RegionVar,
            (∀ ρ ∈ rs, ((f ρ).1.map (Val.countBorrowMut ℓ)).sum =
              ((g₀ ρ).1.map (Val.countBorrowMut ℓ)).sum +
              ((g₁ ρ).1.map (Val.countBorrowMut ℓ)).sum) →
            (rs.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum =
            (rs.map (fun ρ => (((g₀ ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum +
            (rs.map (fun ρ => (((g₁ ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum := by
          intro rs hrs; induction rs with
          | nil => simp
          | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, hrs r (.head _)]
            rw [ih (fun ρ hρ => hrs ρ (.tail _ hρ))]; omega
        rw [hsum_add regions (fun ρ hρ => (hg ρ hρ).2.2)]
        have le₀ := cw_PI_flatten_countBorrowMut_le hnd ℓ τ₀ (fun ρ hρ => (hg ρ hρ).1)
        have le₁ := cw_PI_flatten_countBorrowMut_le hnd ℓ τ₁ (fun ρ hρ => (hg ρ hρ).2.1)
        change _ + _ ≤ v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ
        omega
  | .sum τ₀ τ₁, v, f, hf => by
    by_cases hall_nil : ∀ ρ ∈ regions, (f ρ).1 = []
    · have hz : (regions.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
        clear hnd hf; induction regions with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, hall_nil r (.head _),
            List.map_nil, List.sum_nil, Nat.zero_add]
          exact ih (fun r' hr' => hall_nil r' (.tail _ hr'))
      omega
    · have hex : ∃ ρ ∈ regions, (f ρ).1 ≠ [] :=
        Classical.byContradiction fun hne => hall_nil fun ρ hρ =>
          Classical.byContradiction fun hne' => hne ⟨ρ, hρ, hne'⟩
      obtain ⟨ρ_ex, hρ_ex, hne⟩ := hex
      rcases cw_PI_inv_sum (hf ρ_ex hρ_ex) with ⟨h1, _⟩ | ⟨v₀, τ₁', rfl, _⟩ | ⟨v₁, τ₀', rfl, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hne
      · have hf₀ : ∀ ρ ∈ regions, ProjInput ρ kpRegions v₀ τ₀ (f ρ).1 (f ρ).2 := by
          intro ρ hρ
          rcases cw_PI_inv_sum (hf ρ hρ) with ⟨h1, h2, hnc⟩ | ⟨_, _, heq, hi⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, _, heq⟩
          · simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
            rw [h1, h2]; exact .ignore hnc.1
          · cases heq; exact hi
          · cases heq
          · cases heq
        exact Nat.le_trans (cw_PI_flatten_countBorrowMut_le hnd ℓ τ₀ hf₀) (by simp [Val.countBorrowMut])
      · have hf₁ : ∀ ρ ∈ regions, ProjInput ρ kpRegions v₁ τ₁ (f ρ).1 (f ρ).2 := by
          intro ρ hρ
          rcases cw_PI_inv_sum (hf ρ hρ) with ⟨h1, h2, hnc⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, hi⟩ | ⟨_, _, _, heq⟩
          · simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
            rw [h1, h2]; exact .ignore hnc.2
          · cases heq
          · cases heq; exact hi
          · cases heq
        exact Nat.le_trans (cw_PI_flatten_countBorrowMut_le hnd ℓ τ₁ hf₁) (by simp [Val.countBorrowMut])
      · exact absurd h1 hne
  | .refMut ρ₀ τ₀, v, f, hf => by
    by_cases hex : ∃ ρ ∈ regions, 1 ≤ ((f ρ).1.map (Val.countBorrowMut ℓ)).sum
    · obtain ⟨ρ_hit, hρ_hit, hpos⟩ := hex
      rcases cw_PI_inv_refMut (hf ρ_hit hρ_hit) with heq | ⟨ℓ_b, u, rfl, rfl, hfeq⟩
      · simp [heq] at hpos
      · have heq_l : ℓ = ℓ_b := by
          by_cases heq : ℓ = ℓ_b
          · exact heq
          · simp [hfeq, Val.countBorrowMut, beq_false_of_ne heq] at hpos
        subst heq_l
        have hsum_le : (regions.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum ≤ 1 := by
          clear hρ_hit hpos hfeq
          induction regions with
          | nil => simp
          | cons r rs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases cw_PI_inv_refMut (hf r (.head _)) with hr_ign | ⟨ℓ', u', rfl, heq_b, hr_mut⟩
            · simp only [hr_ign, List.map_nil, List.sum_nil, Nat.zero_add]
              exact ih hnd.2 (fun r' hr' => hf r' (.tail _ hr'))
            · have hz_rs : (rs.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
                have hnin := hnd.1; clear ih hnd heq_b hr_mut
                induction rs with
                | nil => simp
                | cons r' rs' ih' =>
                  have hne : r' ≠ r := fun e => hnin (e ▸ .head _)
                  rcases cw_PI_inv_refMut (hf r' (.tail _ (.head _))) with h1 | ⟨_, _, h2, _⟩
                  · simp only [List.map_cons, List.sum_cons, h1, List.map_nil, List.sum_nil, Nat.zero_add]
                    exact ih' (fun r'' hr'' => hf r'' (by rcases List.mem_cons.mp hr'' with rfl | hm <;> simp [*]))
                      (fun hm => hnin (.tail _ hm))
                  · exact absurd h2 hne
              rw [hz_rs, Nat.add_zero]
              cases heq_b
              simp [hr_mut, Val.countBorrowMut]
        have hcv : 1 ≤ (Val.borrowMut ℓ u).countBorrowMut ℓ := by simp [Val.countBorrowMut]
        omega
    · have hz : (regions.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
        clear hnd hf; induction regions with
        | nil => simp
        | cons r rs ih =>
          have hz_r : ((f r).1.map (Val.countBorrowMut ℓ)).sum = 0 :=
            Classical.byContradiction fun hne => hex ⟨r, .head _, Nat.pos_of_ne_zero hne⟩
          simp only [List.map_cons, List.sum_cons, hz_r, Nat.zero_add]
          exact ih (fun ⟨ρ, hρ, h⟩ => hex ⟨ρ, .tail _ hρ, h⟩)
      omega
  | .bool, _, f, hf | .int, _, f, hf | .unit, _, f, hf | .rawPtr _, _, f, hf
  | .unsafeCell _, _, f, hf | .adt _, _, f, hf | .ref _ _, _, f, hf => by
    have hz : (regions.map (fun ρ => (((f ρ).1.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
      clear hnd; induction regions with
      | nil => simp
      | cons r rs ih =>
        have hz_r := cw_PI_flatten_countBorrowMut_le_other (hf r (.head _)) trivial ℓ
        simp only [List.map_cons, List.sum_cons, hz_r, Nat.zero_add]
        exact ih (fun r' hr' => hf r' (.tail _ hr'))
    omega

private theorem cw_PIs_inv_nil {ρ : RegionVar} {paramKP : List (Nat × List RegionVar)} {idx : Nat}
    {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs ρ paramKP idx [] [] vals projs) : vals = [] ∧ projs = [] := by
  cases h; exact ⟨rfl, rfl⟩

private theorem cw_PIs_inv_cons {ρ : RegionVar} {paramKP : List (Nat × List RegionVar)} {idx : Nat}
    {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
    {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs ρ paramKP idx (v :: vs) (τ :: τs) vals projs) :
    ∃ vals₁ vals₂ projs₁ projs₂, vals = vals₁ ++ vals₂ ∧ projs = projs₁ ++ projs₂ ∧
      ProjInput ρ (keyPresRegionsFor paramKP idx) v τ vals₁ projs₁ ∧
      ProjInputs ρ paramKP (idx + 1) vs τs vals₂ projs₂ := by
  cases h with | cons h₀ h₁ => exact ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

private theorem cw_PIs_flatten_countBorrowMut_le {regions : List RegionVar}
    {paramKP : List (Nat × List RegionVar)} (hnd : regions.Nodup) (ℓ : Loan) :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty} {A_in : RegionVar → List Val × List AbsProj},
      vs.length = τs.length →
      (∀ ρ ∈ regions, ProjInputs ρ paramKP idx vs τs (A_in ρ).1 (A_in ρ).2) →
      (regions.map (fun ρ => ((A_in ρ).1.map (Val.countBorrowMut ℓ)).sum)).sum ≤
        (vs.map (Val.countBorrowMut ℓ)).sum
  | _, [], [], A_in, _, hin => by
    have hz : (regions.map (fun ρ => ((A_in ρ).1.map (Val.countBorrowMut ℓ)).sum)).sum = 0 := by
      clear hnd; induction regions with
      | nil => simp
      | cons r rs ih =>
        have h_nil := (cw_PIs_inv_nil (hin r (.head _))).1
        simp only [List.map_cons, List.sum_cons, h_nil, List.map_nil, List.sum_nil, Nat.zero_add]
        exact ih (fun r' hr' => hin r' (.tail _ hr'))
    omega
  | idx, v :: vs, τ :: τs, A_in, hlen, hin => by
    have hex : ∀ ρ, ρ ∈ regions → ∃ p₁ p₂ : List Val × List AbsProj,
        (A_in ρ).1 = p₁.1 ++ p₂.1 ∧
        ProjInput ρ (keyPresRegionsFor paramKP idx) v τ p₁.1 p₁.2 ∧
        ProjInputs ρ paramKP (idx + 1) vs τs p₂.1 p₂.2 := by
      intro ρ hρ
      obtain ⟨v₁, v₂, pr₁, pr₂, hv_eq, _, h₀, h₁⟩ := cw_PIs_inv_cons (hin ρ hρ)
      exact ⟨(v₁, pr₁), (v₂, pr₂), hv_eq, h₀, h₁⟩
    classical
    let hd : RegionVar → List Val × List AbsProj := fun ρ =>
      if h : ρ ∈ regions then (hex ρ h).choose else ([], [])
    let tl : RegionVar → List Val × List AbsProj := fun ρ =>
      if h : ρ ∈ regions then (hex ρ h).choose_spec.choose else ([], [])
    have hspec : ∀ ρ ∈ regions,
        ProjInput ρ (keyPresRegionsFor paramKP idx) v τ (hd ρ).1 (hd ρ).2 ∧
        ProjInputs ρ paramKP (idx + 1) vs τs (tl ρ).1 (tl ρ).2 ∧
        ((A_in ρ).1.map (Val.countBorrowMut ℓ)).sum =
          ((hd ρ).1.map (Val.countBorrowMut ℓ)).sum +
          ((tl ρ).1.map (Val.countBorrowMut ℓ)).sum := by
      intro ρ hρ
      have hs := (hex ρ hρ).choose_spec.choose_spec
      have hhd : hd ρ = (hex ρ hρ).choose := by dsimp only [hd]; split; rfl; contradiction
      have htl : tl ρ = (hex ρ hρ).choose_spec.choose := by dsimp only [tl]; split; rfl; contradiction
      rw [hhd, htl]
      refine ⟨hs.2.1, hs.2.2, ?_⟩
      have hmap := congrArg (List.map (Val.countBorrowMut ℓ)) hs.1
      rw [List.map_append] at hmap
      exact (congrArg List.sum hmap).trans (List.sum_append)
    have hsum_add : ∀ rs : List RegionVar,
        (∀ ρ ∈ rs, ((A_in ρ).1.map (Val.countBorrowMut ℓ)).sum =
          ((hd ρ).1.map (Val.countBorrowMut ℓ)).sum +
          ((tl ρ).1.map (Val.countBorrowMut ℓ)).sum) →
        (rs.map (fun ρ => ((A_in ρ).1.map (Val.countBorrowMut ℓ)).sum)).sum =
        (rs.map (fun ρ => ((hd ρ).1.map (Val.countBorrowMut ℓ)).sum)).sum +
        (rs.map (fun ρ => ((tl ρ).1.map (Val.countBorrowMut ℓ)).sum)).sum := by
      intro rs hrs; induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, hrs r (.head _)]
        rw [ih (fun ρ hρ => hrs ρ (.tail _ hρ))]; omega
    rw [hsum_add regions (fun ρ hρ => (hspec ρ hρ).2.2)]
    have le_hd := cw_PI_flatten_countBorrowMut_le hnd ℓ τ (fun ρ hρ => (hspec ρ hρ).1)
    have le_tl := cw_PIs_flatten_countBorrowMut_le hnd ℓ (Nat.succ.inj hlen) (fun ρ hρ => (hspec ρ hρ).2.1)
    simp only [List.map_cons, List.sum_cons]; omega

private theorem cw_val_treeSum_fBorMut_pos_of_countBorrowMut_pos {v : Val} {ℓ : Loan}
    (h : 1 ≤ v.countBorrowMut ℓ) : 1 ≤ v.treeSum (fBorMut ℓ) := by
  induction v with
  | borrowMut ℓ' v₀ ih =>
    by_cases heq : ℓ = ℓ'
    · subst heq; simp [Val.treeSum, fBorMut]
    · simp only [Val.countBorrowMut, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      have := ih h; simp [Val.treeSum, fBorMut]; omega
  | pair v₀ v₁ ih₀ ih₁ =>
    change 1 ≤ v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ at h
    change 1 ≤ v₀.treeSum (fBorMut ℓ) + v₁.treeSum (fBorMut ℓ)
    rcases (show 1 ≤ v₀.countBorrowMut ℓ ∨ 1 ≤ v₁.countBorrowMut ℓ by omega) with h₀ | h₁
    · have := ih₀ h₀; omega
    · have := ih₁ h₁; omega
  | left _ _ ih | right _ _ ih => exact ih h
  | loanShr _ _ ih => have := ih h; simp [Val.treeSum, fBorMut]; omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.countBorrowMut] at h

private theorem cw_val_countBorrowMut_eq_zero_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) : v.countBorrowMut ℓ = 0 :=
  Classical.byContradiction fun hne => by
    have := cw_val_containsLoan_of_countBorrowMut_pos (Nat.pos_of_ne_zero hne)
    rw [h] at this; cases this

private theorem cw_listSumCnt_eq_zero_of_forall_mem {cnt : Val → Nat} {xs : List Val}
    (h : ∀ w ∈ xs, cnt w = 0) : listSumCnt cnt xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons, h y (.head _), Nat.zero_add]
    exact ih (fun w hw => h w (.tail _ hw))

private theorem cw_list_map_snd_zip_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [cw_list_map_snd_zip_eq (Nat.succ.inj h)]

private theorem cw_isZeroOf_pushAbsList {cnt : Val → Nat} {Ω : LLBCSharp.State} {As : List RegionAbs}
    (h : IsZeroOf cnt Ω) (hAs : absSumCnt cnt As = 0) : IsZeroOf cnt (Ω.pushAbsList As) :=
  ⟨h.1, by simp [State.pushAbsList, absSumCnt_append, h.2, hAs]⟩

private theorem cw_atMostOneOf_pushAbsList_zero {cnt : Val → Nat} {Ω : LLBCSharp.State} {As : List RegionAbs}
    (h : AtMostOneOf cnt Ω) (hAs : absSumCnt cnt As = 0) : AtMostOneOf cnt (Ω.pushAbsList As) :=
  ⟨h.1, h.2.1, by simp only [State.pushAbsList, absSumCnt_append, hAs, Nat.add_zero]; exact h.2.2.1,
    fun ⟨hex, hp⟩ => by
      simp only [State.pushAbsList, absSumCnt_append, hAs, Nat.add_zero] at hp
      exact h.2.2.2 ⟨hex, hp⟩⟩

private theorem cw_atMostOneOf_of_zero_abs_le_one {cnt : Val → Nat} {Ω : LLBCSharp.State}
    (hz : ∀ id v, Ω id = some v → cnt v = 0) (ha : absSumCnt cnt Ω.abs ≤ 1) :
    AtMostOneOf cnt Ω :=
  ⟨fun id v hg => by have := hz id v hg; omega,
    fun _ id₂ _ v₂ _ _ hg₂ _ => hz id₂ v₂ hg₂, ha,
    fun ⟨⟨id, v, hg, hp⟩, _⟩ => by have := hz id v hg; omega⟩

private theorem cw_le_listSumCnt_of_mem {cnt : Val → Nat} {w : Val} {ws : List Val} (h : w ∈ ws) :
    cnt w ≤ listSumCnt cnt ws := by
  induction ws with
  | nil => cases h
  | cons y ys ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hy
    · omega
    · exact Nat.le_trans (ih hy) (Nat.le_add_left _ _)

private theorem cw_le_absSumCnt_of_mem {cnt : Val → Nat} {A : RegionAbs} {As : List RegionAbs} (h : A ∈ As) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => cases h
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hB
    · omega
    · exact Nat.le_trans (ih hB) (Nat.le_add_left _ _)

theorem EvalArgs.preserves_partialWF {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} (hΩ : PartialStateWF Ω₀) (h : EvalArgs m Ω₀ args argVals Ω_n) :
    PartialStateWF Ω_n := by
  induction h with
  | nil _ => exact hΩ
  | cons h₀ _ ih => exact ih (EvalOp.preserves_partialWF hΩ h₀).1

private theorem EvalArgs.preserves_loanShr_cw {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} (hall : Ω₀.AllUniqueAbs) (hu : Ω₀.UniqueLoanShr) (hclean : Ω₀.LoanShrClean)
    (h : EvalArgs m Ω₀ args argVals Ω_n) :
    Ω_n.UniqueLoanShr ∧ Ω_n.LoanShrClean ∧
      (∀ ℓ, Ω_n.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ) := by
  obtain ⟨_, hu', hclean', hf'⟩ := h.preserves_loanShr hall hu hclean
  exact ⟨hu', hclean', hf'⟩

theorem EvalArgs.preserves_wf_gen {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} (hΩ : PartialStateWF Ω₀) (hu : Ω₀.UniqueLoanShr) (hclean : Ω₀.LoanShrClean)
    (h : EvalArgs m Ω₀ args argVals Ω_n) :
    PartialStateWF Ω_n ∧ Ω_n.UniqueLoanShr ∧ Ω_n.LoanShrClean ∧
      (∀ ℓ, Ω_n.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ) :=
  ⟨EvalArgs.preserves_partialWF hΩ h, EvalArgs.preserves_loanShr_cw hΩ.allUniqueAbs hu hclean h⟩

theorem EvalArgs.preserves_not_containsLoanShr_cw {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {ℓ : Loan}
    (h : EvalArgs m Ω₀ args argVals Ω_n) (hnot : ¬ Ω₀.containsLoanShr ℓ) :
    ¬ Ω_n.containsLoanShr ℓ := by
  induction h with
  | nil _ => exact hnot
  | cons h₀ _ ih => exact ih (fun hc => hnot (EvalOp.containsLoanShr_imp h₀ hc))

theorem EvalArgs.isZeroOf_countBorrowMut_cw {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω₀)
    (h : EvalArgs m Ω₀ args argVals Ω_n) :
    (argVals.map (Val.countBorrowMut ℓ)).sum = 0 ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω_n := by
  induction h with
  | nil _ => exact ⟨rfl, hz⟩
  | cons h₀ _ ih =>
    obtain ⟨hv, hz₁⟩ := h₀.isZeroOf_countBorrowMut hall hz
    obtain ⟨hvs, hzn⟩ := ih (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀]; exact hall) hz₁
    exact ⟨by simp [hv, hvs], hzn⟩

theorem EvalArgs.borrowMut_inv_cw {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} (hΩ : PartialStateWF Ω₀)
    (h : EvalArgs m Ω₀ args argVals Ω_n) (ℓ : Loan) :
    ((IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧ (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1) ∨
      (AtMostOneOf (Val.countBorrowMut ℓ) Ω_n ∧ (argVals.map (Val.countBorrowMut ℓ)).sum = 0)) ∧
    (1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum → ¬ Ω_n.containsLoanShr ℓ) := by
  induction h with
  | nil _ =>
    exact ⟨.inr ⟨(atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ), rfl⟩, fun hp => by simp at hp⟩
  | @cons Ω₀ Ω₁ Ω₂ op ops v vs h₀ hrest ih =>
    obtain ⟨hΩ₁, hset₁⟩ := EvalOp.preserves_partialWF hΩ h₀
    have hall₁ : Ω₁.AllUniqueAbs := hΩ₁.allUniqueAbs
    obtain ⟨ih_d, ih_ns⟩ := ih hΩ₁
    by_cases hv : v.countBorrowMut ℓ = 0
    · refine ⟨?_, fun hp => ?_⟩
      · rcases ih_d with ⟨hz₂, hle⟩ | ⟨hamo₂, hz⟩
        · exact .inl ⟨hz₂, by simp [hv, hle]⟩
        · exact .inr ⟨hamo₂, by simp [hv, hz]⟩
      · simp only [List.map_cons, List.sum_cons, hv, Nat.zero_add] at hp
        exact ih_ns hp
    · obtain ⟨u, hu⟩ := State.exists_fresh_unnamed Ω₁
      have hwf_u := hset₁ (.unnamed u) hu
      have hamo_u := (atMostOneBorrowMut_iff).mp (hwf_u.uniqueBorrowMut ℓ)
      have hv_pos : 1 ≤ v.countBorrowMut ℓ := Nat.pos_of_ne_zero hv
      have hle_1 : v.countBorrowMut ℓ ≤ 1 := hamo_u.1 (.unnamed u) v (State.set_self ..)
      have hz₁ : IsZeroOf (Val.countBorrowMut ℓ) Ω₁ := AtMostOneOf.isZeroOf_of_set hu hamo_u hv_pos
      obtain ⟨hvs_z, hz₂⟩ := EvalArgs.isZeroOf_countBorrowMut_cw hall₁ hz₁ hrest
      have hnot_shr₁ : ¬ Ω₁.containsLoanShr ℓ := fun hc => by
        have hts := cw_val_treeSum_fBorMut_pos_of_countBorrowMut_pos hv_pos
        have hc_u : (Ω₁.set (.unnamed u) v).containsLoanShr ℓ := by
          rw [State.containsLoanShr_iff_anyValTree] at hc ⊢
          exact cw_anyValTree_of_set_none hu hc
        exact (hwf_u.noMixedLoans ℓ hc_u).2
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨.unnamed u, v, State.set_self .., hts⟩))
      refine ⟨.inl ⟨hz₂, by simp [hvs_z, hle_1]⟩, fun _ => EvalArgs.preserves_not_containsLoanShr_cw hrest hnot_shr₁⟩

private def AbsMap.containsValsSym (A : RegionVar → List Val × List AbsProj) (σ : SymId) : Prop :=
  ∃ ρ, ∃ w ∈ (A ρ).1, w.containsSym σ = Bool.true

private theorem cw_absMap_containsValsSym_append {A₀ A₁ : RegionVar → List Val × List AbsProj} {σ : SymId} :
    AbsMap.containsValsSym (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2)) σ ↔
      AbsMap.containsValsSym A₀ σ ∨ AbsMap.containsValsSym A₁ σ := by
  simp only [AbsMap.containsValsSym, List.mem_append]
  constructor
  · rintro ⟨ρ, w, hw | hw, hc⟩
    · exact .inl ⟨ρ, w, hw, hc⟩
    · exact .inr ⟨ρ, w, hw, hc⟩
  · rintro (⟨ρ, w, hw, hc⟩ | ⟨ρ, w, hw, hc⟩)
    · exact ⟨ρ, w, .inl hw, hc⟩
    · exact ⟨ρ, w, .inr hw, hc⟩

private theorem cw_absMap_containsLoan_append {A₀ A₁ : RegionVar → List Val × List AbsProj} {ℓ : Loan} :
    AbsMap.containsLoan (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2)) ℓ ↔
      AbsMap.containsLoan A₀ ℓ ∨ AbsMap.containsLoan A₁ ℓ := by
  simp only [AbsMap.containsLoan, List.mem_append]
  constructor
  · rintro ⟨ρ, ⟨w, hw | hw, hc⟩ | ⟨p, hp | hp, hc⟩⟩
    · exact .inl ⟨ρ, .inl ⟨w, hw, hc⟩⟩
    · exact .inr ⟨ρ, .inl ⟨w, hw, hc⟩⟩
    · exact .inl ⟨ρ, .inr ⟨p, hp, hc⟩⟩
    · exact .inr ⟨ρ, .inr ⟨p, hp, hc⟩⟩
  · rintro (⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩)
    · exact ⟨ρ, .inl ⟨w, .inl hw, hc⟩⟩
    · exact ⟨ρ, .inr ⟨p, .inl hp, hc⟩⟩
    · exact ⟨ρ, .inl ⟨w, .inr hw, hc⟩⟩
    · exact ⟨ρ, .inr ⟨p, .inr hp, hc⟩⟩

private theorem cw_val_containsLoan_of_treeSum_fBorMut_pos {v : Val} {ℓ : Loan}
    (h : 1 ≤ v.treeSum (fBorMut ℓ)) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowMut ℓ' v₀ ih =>
    simp only [Val.treeSum, fBorMut] at h
    simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq]
    by_cases heq : ℓ = ℓ'
    · exact .inl heq
    · simp [beq_false_of_ne heq] at h; exact .inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.treeSum] at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with h₀ | h₁
    · exact .inl (ih₀ h₀)
    · exact .inr (ih₁ h₁)
  | left _ _ ih | right _ _ ih => exact ih h
  | loanShr _ _ ih =>
    simp only [Val.treeSum, fBorMut, Nat.zero_add] at h
    simp [Val.containsLoan, ih h]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.treeSum, fBorMut] at h

private theorem cw_val_bad_zero_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) (τ : Ty) :
    v.badBorrowShrResTy ℓ τ = 0 ∧ v.badLoanShrTy ℓ τ = 0 := by
  induction v with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsLoan, beq_eq_false_iff_ne] at h
    simp [Val.badBorrowShrResTy, Val.badLoanShrTy, beq_false_of_ne h]
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have := ih h.2
    simp [Val.badBorrowShrResTy, Val.badLoanShrTy, beq_false_of_ne h.1, this.1, this.2]
  | borrowMut ℓ' u ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    simpa [Val.badBorrowShrResTy, Val.badLoanShrTy] using ih h.2
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h
    have a := ih₀ h.1; have b := ih₁ h.2
    simp [Val.badBorrowShrResTy, Val.badLoanShrTy, a, b]
  | left _ _ ih | right _ _ ih => exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.badBorrowShrResTy, Val.badLoanShrTy]

theorem cw_PO_basic {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0 ∧ v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧
      (∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0)) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧
      (1 ≤ v_out.countSym σ → Ω.FreshSym σ ∧ ¬ AbsMap.containsValsSym A_out σ)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω.FreshLoan ℓ) ∧
      (1 ≤ v_out.treeSum (fBorMut ℓ) →
        Ω.FreshLoan ℓ ∧ ∀ ρ w, w ∈ (A_out ρ).1 → w.containsLoanShr ℓ = Bool.false)) := by
  induction h with
  | @symbolic τ σ hnoBor hfs =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun σ' => ?_,
      fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h,
        fun h => by simp [Val.treeSum, fBorMut] at h⟩⟩
    by_cases heq : σ' = σ
    · subst heq; exact ⟨by simp [Val.countSym], fun _ => ⟨hfs, fun ⟨_, _, hw, _⟩ => by cases hw⟩⟩
    · simp [Val.countSym, beq_false_of_ne heq]
  | @symProj τ σ hbor hflat hfs _ _ =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun σ' => ?_,
      fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h,
        fun h => by simp [Val.treeSum, fBorMut] at h⟩⟩
    by_cases heq : σ' = σ
    · subst heq; exact ⟨by simp [Val.countSym], fun _ => ⟨hfs, fun ⟨_, _, hw, _⟩ => by dsimp only at hw; split at hw <;> cases hw⟩⟩
    · simp [Val.countSym, beq_false_of_ne heq]
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    obtain ⟨p₀, e₀, s₀, b₀⟩ := ih₀
    obtain ⟨p₁, e₁, s₁, b₁⟩ := ih₁
    refine ⟨fun ℓ => ⟨by simp [Val.treeSum, (p₀ ℓ).1, (p₁ ℓ).1],
      by simp [Val.treeSum, (p₀ ℓ).2.1, (p₁ ℓ).2.1],
      by simp [Val.countLoanMut, (p₀ ℓ).2.2, (p₁ ℓ).2.2]⟩,
      ⟨by simp [Val.noStackedLoanShr, e₀.1, e₁.1], by simp [Val.isEnvVal, e₀.2.1, e₁.2.1],
        fun ℓ τ_ref => by simp [Val.badLoanShrTy, e₀.2.2 ℓ τ_ref, e₁.2.2 ℓ τ_ref]⟩,
      fun σ => ?_, fun ℓ => ?_⟩
    · have hsplit : (Val.pair v₀ v₁).countSym σ = v₀.countSym σ + v₁.countSym σ := rfl
      rw [hsplit]
      by_cases hpos₀ : 1 ≤ v₀.countSym σ
      · have hd := hdisj.1 σ (.inl (Val.containsSym_iff_countSym_pos.mpr hpos₀))
        have hzero₁ : v₁.countSym σ = 0 := by
          have h1 := hd.1
          exact Classical.byContradiction fun hne => by
            rw [Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne)] at h1; cases h1
        obtain ⟨hle, hfr⟩ := s₀ σ
        refine ⟨by omega, fun _ => ⟨(hfr hpos₀).1, fun hc => ?_⟩⟩
        rcases cw_absMap_containsValsSym_append.mp hc with hc₀ | hc₁
        · exact (hfr hpos₀).2 hc₀
        · exact hd.2 ⟨hc₁.choose, .inl hc₁.choose_spec⟩
      · have hv₀z : v₀.countSym σ = 0 := by omega
        obtain ⟨hle, hfr⟩ := s₁ σ
        refine ⟨by omega, fun hp => ?_⟩
        have hp₁ : 1 ≤ v₁.countSym σ := by omega
        refine ⟨(hfr hp₁).1, fun hc => ?_⟩
        rcases cw_absMap_containsValsSym_append.mp hc with hc₀ | hc₁
        · have := (hdisj.1 σ (.inr ⟨hc₀.choose, .inl hc₀.choose_spec⟩)).1
          rw [Val.containsSym_iff_countSym_pos.mpr hp₁] at this; cases this
        · exact (hfr hp₁).2 hc₁
    · have hsplit : (Val.pair v₀ v₁).countBorrowMut ℓ = v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ := rfl
      have hsplitT : (Val.pair v₀ v₁).treeSum (fBorMut ℓ) =
          v₀.treeSum (fBorMut ℓ) + v₁.treeSum (fBorMut ℓ) := rfl
      rw [hsplit, hsplitT]
      refine ⟨?_, ?_, fun hts => ?_⟩
      · by_cases hpos₀ : 1 ≤ v₀.countBorrowMut ℓ
        · have hv₁_cnt : v₁.countBorrowMut ℓ = 0 := Classical.byContradiction fun hne => by
            have h1 := cw_val_containsLoan_of_countBorrowMut_pos (Nat.pos_of_ne_zero hne)
            have := (hdisj.2 ℓ (.inl (cw_val_containsLoan_of_countBorrowMut_pos hpos₀))).1
            rw [h1] at this; cases this
          have := (b₀ ℓ).1; omega
        · have := (b₁ ℓ).1; omega
      · intro hp
        rcases (show 1 ≤ v₀.countBorrowMut ℓ ∨ 1 ≤ v₁.countBorrowMut ℓ by omega) with h | h
        · exact (b₀ ℓ).2.1 h
        · exact (b₁ ℓ).2.1 h
      · rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with ht | ht
        · obtain ⟨hfl, hA⟩ := (b₀ ℓ).2.2 ht
          have hnA₁ := (hdisj.2 ℓ (.inl (cw_val_containsLoan_of_treeSum_fBorMut_pos ht))).2
          refine ⟨hfl, fun ρ w hw => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact hA ρ w hw
          · cases hc : w.containsLoanShr ℓ
            · rfl
            · exact (hnA₁ ⟨ρ, .inl ⟨w, hw, Val.containsLoan_of_containsLoanShr hc⟩⟩).elim
        · obtain ⟨hfl, hA⟩ := (b₁ ℓ).2.2 ht
          refine ⟨hfl, fun ρ w hw => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · cases hc : w.containsLoanShr ℓ
            · rfl
            · have := (hdisj.2 ℓ (.inr ⟨ρ, .inl ⟨w, hw, Val.containsLoan_of_containsLoanShr hc⟩⟩)).1
              rw [cw_val_containsLoan_of_treeSum_fBorMut_pos ht] at this; cases this
          · exact hA ρ w hw
  | @shared ρ τ σ ℓ hnoBor hfs hfl _ =>
    exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => rfl⟩,
      fun σ' => ⟨by simp [Val.countSym], fun h => by simp [Val.countSym] at h⟩,
      fun ℓ' => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h,
        fun h => by simp [Val.treeSum, fBorMut] at h⟩⟩
  | @«mut» ρ τ σ ℓ hnoBor hfs hfl =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun σ' => ?_, fun ℓ' => ?_⟩
    · by_cases heq : σ' = σ
      · subst heq; refine ⟨by simp [Val.countSym], fun _ => ⟨hfs, fun ⟨ρ', w, hw, hc⟩ => ?_⟩⟩
        by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw; subst hw; simp [Val.containsSym] at hc
        · simp [hρ] at hw
      · simp [Val.countSym, beq_false_of_ne heq]
    · refine ⟨?_, ?_, fun hts => ⟨?_, fun ρ' w hw => ?_⟩⟩
      · by_cases heq : ℓ' = ℓ
        · subst heq; simp [Val.countBorrowMut]
        · simp [Val.countBorrowMut, beq_false_of_ne heq]
      · intro hp; by_cases heq : ℓ' = ℓ
        · subst heq; exact hfl
        · simp [Val.countBorrowMut, beq_false_of_ne heq] at hp
      · by_cases heq : ℓ' = ℓ
        · subst heq; exact hfl
        · simp [Val.treeSum, fBorMut, beq_false_of_ne heq] at hts
      · by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw; subst hw; rfl
        · simp [hρ] at hw

private theorem cw_PO_canonTy {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) (ℓ : Loan) :
    ∃ τ', v_out.badBorrowShrResTy ℓ τ' = 0 ∧
      ∀ ρ σ τ'', .loanShr ℓ (Val.mkSym σ τ'') ∈ (A_out ρ).1 → τ'' = τ' := by
  induction h with
  | symbolic =>
    exact ⟨.unit, by simp [Val.badBorrowShrResTy], fun _ _ _ hw => by cases hw⟩
  | symProj =>
    exact ⟨.unit, by simp [Val.badBorrowShrResTy], fun _ _ _ hw => by dsimp only at hw; split at hw <;> cases hw⟩
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    by_cases hin : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
    · obtain ⟨τ', hb, hA⟩ := ih₀
      have hd := hdisj.2 ℓ hin
      refine ⟨τ', by simp [Val.badBorrowShrResTy, hb,
        (cw_val_bad_zero_of_containsLoan_false hd.1 τ').1], fun ρ σ τ'' hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact hA ρ σ τ'' hw
      · exact (hd.2 ⟨ρ, .inl ⟨_, hw, by simp [Val.containsLoan]⟩⟩).elim
    · obtain ⟨τ', hb, hA⟩ := ih₁
      have hv₀ : v₀.containsLoan ℓ = Bool.false := by
        cases hc : v₀.containsLoan ℓ
        · rfl
        · exact (hin (.inl hc)).elim
      refine ⟨τ', by simp [Val.badBorrowShrResTy, hb,
        (cw_val_bad_zero_of_containsLoan_false hv₀ τ').1], fun ρ σ τ'' hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact (hin (.inr ⟨ρ, .inl ⟨_, hw, by simp [Val.containsLoan]⟩⟩)).elim
      · exact hA ρ σ τ'' hw
  | @shared ρ τ σ ℓ₀ _ _ _ _ =>
    refine ⟨τ, by simp [Val.badBorrowShrResTy, EqUpToRegions.refl], fun ρ' σ' τ'' hw => ?_⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      injection hw with _ h2
      have hty := congrArg Val.ty h2
      simpa [Val.mkSym_ty] using hty
    · simp [hρ] at hw
  | «mut» =>
    exact ⟨.unit, by simp [Val.badBorrowShrResTy], fun ρ' σ' τ'' hw => by dsimp only at hw; split at hw <;> simp at hw⟩

private theorem cw_PO_A_noMixed {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) (ℓ : Loan) :
    ∀ ρ ρ' w w', w ∈ (A_out ρ).1 → w' ∈ (A_out ρ').1 → w.containsLoanShr ℓ = Bool.true →
      w'.containsLoanMut ℓ = Bool.false := by
  induction h with
  | symbolic => intro _ _ _ _ hw; cases hw
  | symProj => intro _ _ _ _ hw; dsimp only at hw; split at hw <;> cases hw
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro ρ ρ' w w' hw hw' hc
    have hcl := Val.containsLoan_of_containsLoanShr hc
    cases hm : w'.containsLoanMut ℓ
    · rfl
    · have hcl' : w'.containsLoan ℓ = Bool.true := Val.containsLoan_of_containsLoanMut hm
      rcases List.mem_append.mp hw with hw | hw <;> rcases List.mem_append.mp hw' with hw' | hw'
      · rw [← hm]; exact ih₀ ρ ρ' w w' hw hw' hc
      · exact ((hdisj.2 ℓ (.inr ⟨ρ, .inl ⟨w, hw, hcl⟩⟩)).2 ⟨ρ', .inl ⟨w', hw', hcl'⟩⟩).elim
      · exact ((hdisj.2 ℓ (.inr ⟨ρ', .inl ⟨w', hw', hcl'⟩⟩)).2 ⟨ρ, .inl ⟨w, hw, hcl⟩⟩).elim
      · rw [← hm]; exact ih₁ ρ ρ' w w' hw hw' hc
  | shared =>
    intro _ _ _ w' _ hw' _
    dsimp only at hw'; split at hw' <;> simp at hw'
    subst hw'; simp [Val.containsLoanMut]
  | «mut» =>
    intro _ _ w _ hw _ hc
    dsimp only at hw; split at hw <;> simp at hw
    subst hw; simp [Val.containsLoanShr] at hc

private theorem cw_list_exists_mem_cnt_pos {cnt : Val → Nat} {xs : List Val}
    (h : 1 ≤ (xs.map cnt).sum) : ∃ w ∈ xs, 1 ≤ cnt w := by
  induction xs with
  | nil => simp at h
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases (show 1 ≤ cnt w ∨ 1 ≤ (ws.map cnt).sum by omega) with hw | hws
    · exact ⟨w, .head _, hw⟩
    · obtain ⟨w', hm, hp⟩ := ih hws; exact ⟨w', .tail _ hm, hp⟩

private theorem cw_absMap_cnt_pos_implies {A_map : RegionVar → List Val × List AbsProj}
    {cnt : Val → Nat} {regions : List RegionVar}
    (h : 1 ≤ (regions.map (fun ρ => ((A_map ρ).1.map cnt).sum)).sum) :
    ∃ ρ, ∃ w ∈ (A_map ρ).1, 1 ≤ cnt w := by
  induction regions with
  | nil => simp at h
  | cons ρ rs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases (show 1 ≤ ((A_map ρ).1.map cnt).sum ∨
        1 ≤ (rs.map (fun r => ((A_map r).1.map cnt).sum)).sum by omega) with h₁ | h₂
    · obtain ⟨w, hw, hp⟩ := cw_list_exists_mem_cnt_pos h₁
      exact ⟨ρ, w, hw, hp⟩
    · exact ih h₂

private theorem cw_regions_single_sum_le {cnt : Val → Nat} {x : Val} {ρ₀ : RegionVar} (hx : cnt x ≤ 1) :
    ∀ {rs : List RegionVar}, rs.Nodup →
      (rs.map (fun ρ => (((if (ρ == ρ₀) = true then [x] else []) : List Val).map cnt).sum)).sum ≤ 1 := by
  have hzero : ∀ {rs : List RegionVar}, ρ₀ ∉ rs →
      (rs.map (fun ρ => (((if (ρ == ρ₀) = true then [x] else []) : List Val).map cnt).sum)).sum = 0 := by
    intro rs hnin
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have hne : r ≠ ρ₀ := fun e => hnin (e ▸ .head _)
      simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        List.map_nil, List.sum_nil, Nat.zero_add]
      exact ih (fun hm => hnin (.tail _ hm))
  intro rs hndr
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.nodup_cons] at hndr
    by_cases hr : r = ρ₀
    · subst hr
      simp only [List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte, hzero hndr.1, Nat.add_zero,
        List.map_nil, List.sum_nil]
      exact hx
    · simp only [List.map_cons, List.sum_cons, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte,
        List.map_nil, List.sum_nil, Nat.zero_add]
      exact ih hndr.2

private theorem cw_PO_A_out_cnt {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out)
    (cnt : Val → Nat) (key : Val → Bool) (hkey : ∀ w, 1 ≤ cnt w → key w = Bool.true)
    (hdisjK : ∀ v₀ A₀ v₁ A₁, DisjProjOutput v₀ A₀ v₁ A₁ → ∀ ρ w, w ∈ (A₀ ρ).1 → key w = Bool.true →
      ∀ ρ' w', w' ∈ (A₁ ρ').1 → key w' = Bool.false)
    (h1 : ∀ ℓ' σ τ', cnt (.loanShr ℓ' (Val.mkSym σ τ')) ≤ 1)
    (h2 : ∀ ℓ' τ', cnt (.loanMut ℓ' τ') ≤ 1) :
    ∀ {regions : List RegionVar}, regions.Nodup →
      (regions.map (fun ρ => ((A_out ρ).1.map cnt).sum)).sum ≤ 1 := by
  induction h with
  | symbolic =>
    intro regions _
    have hz : ∀ rs : List RegionVar,
        (rs.map (fun _ : RegionVar => (([] : List Val).map cnt).sum)).sum = 0 := by
      intro rs; induction rs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.zero_add]; exact ih
    rw [hz]; exact Nat.zero_le _
  | symProj =>
    intro regions hnd
    dsimp only
    induction regions with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      split <;> simp only [List.map_nil, List.sum_nil, Nat.zero_add] <;> exact ih (List.nodup_cons.mp hnd).2
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro regions hnd
    have ha₀ := ih₀ hnd
    have ha₁ := ih₁ hnd
    have hsplit : ∀ rs : List RegionVar,
        (rs.map (fun ρ => ((((A₀ ρ).1 ++ (A₁ ρ).1).map cnt).sum))).sum =
        (rs.map (fun ρ => ((A₀ ρ).1.map cnt).sum)).sum + (rs.map (fun ρ => ((A₁ ρ).1.map cnt).sum)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]; rw [List.map_append, List.sum_append, ih]; omega
    rw [hsplit]
    by_cases hp₀ : 1 ≤ (regions.map (fun ρ => ((A₀ ρ).1.map cnt).sum)).sum
    · have hz₁ : (regions.map (fun ρ => ((A₁ ρ).1.map cnt).sum)).sum = 0 :=
        Classical.byContradiction fun hne => by
          obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp₀
          obtain ⟨ρ', w', hw', hpw'⟩ := cw_absMap_cnt_pos_implies (Nat.pos_of_ne_zero hne)
          have := hdisjK _ _ _ _ hdisj ρ w hw (hkey w hpw) ρ' w' hw'
          rw [hkey w' hpw'] at this; cases this
      omega
    · omega
  | shared => intro regions hnd; exact cw_regions_single_sum_le (h1 _ _ _) hnd
  | «mut» => intro regions hnd; exact cw_regions_single_sum_le (h2 _ _) hnd

private theorem cw_WTAs_length_eq {Ω : LLBCSharp.State} {regions : List RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} {vs : List Val} {τs : List Ty}
    (ht : WellTypedArgs Ω regions paramKP idx vs τs) : vs.length = τs.length := by
  induction ht with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem cw_PI_vals_containsLoan {ρ : RegionVar} {kpRegions : List RegionVar} {v : Val} {τ : Ty}
    {vals : List Val} {projs : List AbsProj} (hi : ProjInput ρ kpRegions v τ vals projs) {ℓ : Loan} :
    ∀ w ∈ vals, w.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.true :=
  fun w hw hc => ProjInput.containsLoan_vals hi ⟨w, hw, hc⟩

private theorem cw_PI_vals_eq_nil_of_isPlainVal {ρ : RegionVar} {kpRegions : List RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (hi : ProjInput ρ kpRegions v τ vals projs) (hpl : v.isPlainVal = Bool.true) : vals = [] := by
  induction hi with
  | ignore | symProj => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [ih₀ hpl.1, ih₁ hpl.2]
  | sumLeft _ _ _ ih | sumRight _ _ _ ih =>
    simp only [Val.isPlainVal] at hpl; exact ih hpl
  | shared | sharedOpaque | «mut» | mutKeyPres => simp [Val.isPlainVal] at hpl

private theorem cw_PI_vals_noBorrowShr_of_plain {ρ : RegionVar} {kpRegions : List RegionVar}
    {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (hi : ProjInput ρ kpRegions v τ vals projs) (hpl : v.isPlainVal = Bool.true) :
    ∀ w ∈ vals, ∀ ℓ τ', w ≠ .borrowShr ℓ τ' := by
  intro w hw ℓ τ' _
  rw [cw_PI_vals_eq_nil_of_isPlainVal hi hpl] at hw; cases hw

private theorem cw_PIs_vals_props {Ω : LLBCSharp.State} {regions : List RegionVar}
    {paramKP : List (Nat × List RegionVar)} {ρ : RegionVar}
    {idx : Nat} {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (hi : ProjInputs ρ paramKP idx vs τs vals projs)
    (ht : WellTypedArgs Ω regions paramKP idx vs τs) :
    ∀ w ∈ vals,
      (∀ ℓ, w.containsLoan ℓ = Bool.true → ∃ v ∈ vs, v.containsLoan ℓ = Bool.true) ∧
      (∀ ℓ τ', w = .borrowShr ℓ τ' →
        (τ'.hasBorrows = Bool.false ∧ ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr) ∧
          v_shr.isPlainVal = Bool.true ∧ v_shr.ty = τ') ∨
        (τ'.hasBorrows = Bool.true ∧ ∃ h σ τ_sv, Ω.lookup h = some (.loanShr ℓ (.symB σ τ_sv)) ∧
          EqUpToRegions τ_sv τ')) ∧
      (∀ ℓ τ', w = .borrowMut ℓ (.ignored τ') → τ'.flatMut = Bool.true) := by
  induction hi with
  | nil => intro w hw; cases hw
  | @cons idx' v vs' τ τs' vals₁ vals₂ projs₁ projs₂ hhead htail ih =>
    cases ht with
    | cons ha hr =>
      intro w hw
      simp only [List.mem_append] at hw
      rcases hw with hw | hw
      · refine ⟨fun ℓ hc => ⟨v, .head _, cw_PI_vals_containsLoan hhead w hw hc⟩,
          fun ℓ τ' heq => ?_, fun ℓ τ' heq => ?_⟩
        · rcases ProjInput.vals_in_abs_of_wellTyped ha hhead w hw with
              ⟨ℓ₀, τ₀, rfl, _, hbr⟩ | ⟨_, _, heq', _⟩
          · injection heq with h1 h2; subst h1; subst h2; exact hbr
          · rw [heq'] at heq; cases heq
        · rcases ProjInput.vals_in_abs_of_wellTyped ha hhead w hw with
              ⟨_, _, heq', _⟩ | ⟨ℓ₀, τ₀, rfl, hflat, _⟩
          · rw [heq'] at heq; cases heq
          · injection heq with _ h_ign; injection h_ign with hτ'; subst hτ'; exact hflat
      · obtain ⟨a, b, c⟩ := ih hr w hw
        exact ⟨fun ℓ hc => let ⟨v₁, hm, hv⟩ := a ℓ hc; ⟨v₁, .tail _ hm, hv⟩, b, c⟩

private theorem cw_sum_map_eq_zero {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, h x (.head _), Nat.zero_add]
    exact cw_sum_map_eq_zero (fun y hy => h y (.tail _ hy))

private theorem cw_absSumCnt_split {A_in A_out : RegionVar → List Val × List AbsProj} (cnt : Val → Nat)
    (F : AbsId × RegionVar → RegionAbs)
    (hF : ∀ p, (F p).vals = (A_in p.2).1 ++ (A_out p.2).1) :
    ∀ (xs : List (AbsId × RegionVar)),
      absSumCnt cnt (xs.map F) =
        ((xs.map Prod.snd).map (fun ρ => listSumCnt cnt (A_in ρ).1)).sum +
        ((xs.map Prod.snd).map (fun ρ => ((A_out ρ).1.map cnt).sum)).sum
  | [] => by simp [absSumCnt]
  | hd :: tl => by
    have ih := cw_absSumCnt_split cnt F hF tl
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hF, listSumCnt_append]; simp only [listSumCnt]; omega

theorem instSig_gen_abs_props {Ω_n : LLBCSharp.State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {paramKP : List (Nat × List RegionVar)} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy paramKP As v_out) (hnodupR : regions.Nodup)
    (hnested : nestedInnerRegionsOf regions paramTys retTy = []) :
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.flatMut = Bool.true ∧
        v_out.containsLoan ℓ = Bool.false) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true ∧
        ((τ'.hasBorrows = Bool.false ∧ ∃ h v_shr, Ω_n.lookup h = some (.loanShr ℓ v_shr) ∧
          v_shr.isPlainVal = Bool.true ∧ v_shr.ty = τ') ∨
         (τ'.hasBorrows = Bool.true ∧ ∃ h σ τ_sv, Ω_n.lookup h = some (.loanShr ℓ (.symB σ τ_sv)) ∧
          EqUpToRegions τ_sv τ')) ∧
        v_out.containsLoan ℓ = Bool.false) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ σ τ', w = .loanShr ℓ (Val.mkSym σ τ') ∧ τ'.flatMut = Bool.true ∧ Ω_n.FreshLoan ℓ ∧
        Ω_n.FreshSym σ ∧ v_out.containsLoan ℓ = Bool.true ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ cnt : Val → Nat,
      (∀ ℓ τ', cnt (.borrowMut ℓ (.ignored τ')) = 0 ∧ cnt (.borrowShr ℓ τ') = 0 ∧
        cnt (.loanMut ℓ τ') = 0) →
      (∀ ℓ σ τ', cnt (.loanShr ℓ (Val.mkSym σ τ')) = 0) → absSumCnt cnt As = 0) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ σ, absSumCnt (Val.countSym σ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countSym σ) As → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) := by
  rcases InstSig.abs_spec hinst hnested with ⟨absIds, A_in, A_out, hlen, _, _, ht, hin, hout, _, hdisj, _, _, hAs⟩
  have hbasic := cw_PO_basic hout
  have hin_vals : ∀ ρ ∈ regions, ∀ w ∈ (A_in ρ).1,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.flatMut = Bool.true ∧
        v_out.containsLoan ℓ = Bool.false) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true ∧
        ((τ'.hasBorrows = Bool.false ∧ ∃ h v_shr, Ω_n.lookup h = some (.loanShr ℓ v_shr) ∧
          v_shr.isPlainVal = Bool.true ∧ v_shr.ty = τ') ∨
         (τ'.hasBorrows = Bool.true ∧ ∃ h σ τ_sv, Ω_n.lookup h = some (.loanShr ℓ (.symB σ τ_sv)) ∧
          EqUpToRegions τ_sv τ')) ∧
        v_out.containsLoan ℓ = Bool.false) := by
    intro ρ hρ w hw
    obtain ⟨hcl, hshr, hbm⟩ := cw_PIs_vals_props (hin ρ hρ) ht w hw
    have hnot : ∀ ℓ, w.containsLoan ℓ = Bool.true → v_out.containsLoan ℓ = Bool.false := fun ℓ hc => by
      obtain ⟨v, hv, hvc⟩ := hcl ℓ hc
      cases hvo : v_out.containsLoan ℓ
      · rfl
      · have := hdisj v hv ℓ hvo; rw [hvc] at this; cases this
    rcases ProjInputs.vals_in_abs (hin ρ hρ) w hw with ⟨ℓ, τ', rfl, hfl⟩ | ⟨ℓ, τ', rfl⟩
    · exact .inr ⟨ℓ, τ', rfl, hfl, hshr ℓ τ' rfl, hnot ℓ (by simp [Val.containsLoan])⟩
    · exact .inl ⟨ℓ, τ', rfl, hbm ℓ τ' rfl, hnot ℓ (by simp [Val.containsLoan])⟩
  have hout_vals : ∀ ρ, ∀ w ∈ (A_out ρ).1,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ σ τ', w = .loanShr ℓ (Val.mkSym σ τ') ∧ τ'.flatMut = Bool.true ∧ Ω_n.FreshLoan ℓ ∧
        Ω_n.FreshSym σ ∧ v_out.containsLoan ℓ = Bool.true ∧ v_out.containsSym σ = Bool.false) := by
    intro ρ w hw
    rcases ProjOutput.vals_in_abs hout ρ w hw with ⟨ℓ, σ, τ', rfl, hfl, hfln, hfs⟩ | hm
    · refine .inr ⟨ℓ, σ, τ', rfl, hfl, hfln, hfs, (ProjOutput.containsLoan_abs_iff hout ℓ).mp
        ⟨ρ, .inl ⟨_, hw, by simp [Val.containsLoan]⟩⟩, ?_⟩
      cases hc : v_out.containsSym σ
      · rfl
      · have := ((hbasic.2.2.1 σ).2 (Val.containsSym_iff_countSym_pos.mp hc)).2
        exact (this ⟨ρ, _, hw, by simp [Val.containsSym, Val.mkSym_containsSym]⟩).elim
    · exact .inl hm
  have hsplit : ∀ cnt : Val → Nat, absSumCnt cnt As =
      (regions.map (fun ρ => listSumCnt cnt (A_in ρ).1)).sum +
      (regions.map (fun ρ => ((A_out ρ).1.map cnt).sum)).sum := fun cnt => by
    rw [hAs, cw_absSumCnt_split cnt _ (fun ⟨_, _⟩ => rfl), cw_list_map_snd_zip_eq hlen]
  have hin_zero : ∀ cnt : Val → Nat,
      (∀ ℓ τ', cnt (.borrowMut ℓ (.ignored τ')) = 0 ∧ cnt (.borrowShr ℓ τ') = 0) →
      (regions.map (fun ρ => listSumCnt cnt (A_in ρ).1)).sum = 0 := by
    intro cnt hc
    apply cw_sum_map_eq_zero; intro ρ hρ
    apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
    rcases hin_vals ρ hρ w hw with ⟨ℓ, τ', rfl, _⟩ | ⟨ℓ, τ', rfl, _⟩
    · exact (hc ℓ τ').1
    · exact (hc ℓ τ').2
  have hdisjL : ∀ ℓ, ∀ v₀ A₀ v₁ A₁, DisjProjOutput v₀ A₀ v₁ A₁ → ∀ ρ w, w ∈ (A₀ ρ).1 →
      w.containsLoan ℓ = Bool.true → ∀ ρ' w', w' ∈ (A₁ ρ').1 → w'.containsLoan ℓ = Bool.false :=
    fun ℓ _ _ _ _ hd ρ w hw hk ρ' w' hw' => by
      cases hk' : w'.containsLoan ℓ
      · rfl
      · exact ((hd.2 ℓ (.inr ⟨ρ, .inl ⟨w, hw, hk⟩⟩)).2 ⟨ρ', .inl ⟨w', hw', hk'⟩⟩).elim
  have hdisjS : ∀ σ, ∀ v₀ A₀ v₁ A₁, DisjProjOutput v₀ A₀ v₁ A₁ → ∀ ρ w, w ∈ (A₀ ρ).1 →
      w.containsSym σ = Bool.true → ∀ ρ' w', w' ∈ (A₁ ρ').1 → w'.containsSym σ = Bool.false :=
    fun σ _ _ _ _ hd ρ w hw hk ρ' w' hw' => by
      cases hk' : w'.containsSym σ
      · rfl
      · exact ((hd.1 σ (.inr ⟨ρ, .inl ⟨w, hw, hk⟩⟩)).2 ⟨ρ', .inl ⟨w', hw', hk'⟩⟩).elim
  refine ⟨?_, ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ => ?_, fun ℓ => ?_⟩
  · intro A hA w hw
    rw [hAs] at hA
    rcases List.mem_map.mp hA with ⟨⟨_, ρ⟩, hzip, rfl⟩
    have hρ : ρ ∈ regions := (List.of_mem_zip hzip).2
    rcases List.mem_append.mp hw with hw₁ | hw₂
    · rcases hin_vals ρ hρ w hw₁ with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hout_vals ρ w hw₂ with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  · intro cnt hc hc'
    rw [hsplit, hin_zero cnt (fun ℓ τ' => ⟨(hc ℓ τ').1, (hc ℓ τ').2.1⟩), Nat.zero_add]
    apply cw_sum_map_eq_zero; intro ρ _
    apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
    rcases hout_vals ρ w hw with ⟨ℓ, τ', rfl, _⟩ | ⟨ℓ, σ, τ', rfl, _⟩
    · exact (hc ℓ τ').2.2
    · exact hc' ℓ σ τ'
  · rw [hsplit, hin_zero _ (fun _ _ => ⟨rfl, rfl⟩), Nat.zero_add]
    have hkey : ∀ w : Val, 1 ≤ w.countLoanMut ℓ → w.containsLoan ℓ = Bool.true :=
      fun w h => cw_val_containsLoan_of_countLoanMut_pos h
    refine ⟨cw_PO_A_out_cnt hout (Val.countLoanMut ℓ) (Val.containsLoan ℓ) hkey (hdisjL ℓ)
      (fun _ _ _ => by unfold Val.mkSym; split <;> simp [Val.countLoanMut])
      (fun _ _ => by simp only [Val.countLoanMut]; split <;> omega)
      hnodupR, fun hp => ?_⟩
    obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp
    exact ProjOutput.freshLoan hout (.inr ⟨ρ, .inl ⟨w, hw, hkey w hpw⟩⟩)
  · rw [hsplit, hin_zero _ (fun _ _ => ⟨rfl, rfl⟩), Nat.zero_add]
    have hkey : ∀ w : Val, 1 ≤ w.countLoanShr ℓ → w.containsLoan ℓ = Bool.true :=
      fun w h => Val.containsLoan_of_containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr h)
    refine ⟨cw_PO_A_out_cnt hout (Val.countLoanShr ℓ) (Val.containsLoan ℓ) hkey (hdisjL ℓ)
      (fun _ _ _ => by unfold Val.mkSym; split <;> simp [Val.countLoanShr] <;> split <;> omega)
      (fun _ _ => by simp [Val.countLoanShr])
      hnodupR, fun hp => ?_⟩
    obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp
    exact ProjOutput.freshLoan hout (.inr ⟨ρ, .inl ⟨w, hw, hkey w hpw⟩⟩)
  · rw [hsplit, hin_zero _ (fun _ _ => ⟨rfl, rfl⟩), Nat.zero_add]
    have hkey : ∀ w : Val, 1 ≤ w.countSym σ → w.containsSym σ = Bool.true :=
      fun w h => Val.containsSym_iff_countSym_pos.mpr h
    refine ⟨cw_PO_A_out_cnt hout (Val.countSym σ) (Val.containsSym σ) hkey (hdisjS σ)
      (fun _ _ _ => by unfold Val.mkSym; split <;> simp [Val.countSym] <;> split <;> omega)
      (fun _ _ => by simp [Val.countSym])
      hnodupR, fun hp => ?_⟩
    obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp
    refine ⟨ProjOutput.freshSym hout (.inr ⟨ρ, .inl ⟨w, hw, hkey w hpw⟩⟩), ?_⟩
    cases hc : v_out.containsSym σ
    · rfl
    · exact (((hbasic.2.2.1 σ).2 (Val.containsSym_iff_countSym_pos.mp hc)).2 ⟨ρ, w, hw, hkey w hpw⟩).elim
  · rw [hsplit]
    have hz : (regions.map (fun ρ => ((A_out ρ).1.map (Val.countBorrowMut ℓ)).sum)).sum = 0 := by
      apply cw_sum_map_eq_zero; intro ρ _
      apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
      rcases hout_vals ρ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
      · rfl
      · unfold Val.mkSym; split <;> simp [Val.countBorrowMut]
    rw [hz, Nat.add_zero]
    exact cw_PIs_flatten_countBorrowMut_le hnodupR ℓ (cw_WTAs_length_eq ht) hin

def valHasBorrowShrWithTy (ℓ : Loan) (τ : Ty) : Val → Bool
  | .borrowShr ℓ' τ' => (ℓ' == ℓ) && (τ' == τ)
  | .pair v₀ v₁ => valHasBorrowShrWithTy ℓ τ v₀ || valHasBorrowShrWithTy ℓ τ v₁
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valHasBorrowShrWithTy ℓ τ v
  | _ => Bool.false

private theorem cw_PO_loanShr_borrowShr {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) :
    ∀ ρ ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ (A_out ρ).1 → valHasBorrowShrWithTy ℓ τ' v_out = Bool.true := by
  induction h with
  | symbolic => intro _ _ _ _ hw; cases hw
  | symProj => intro _ _ _ _ hw; dsimp only at hw; split at hw <;> cases hw
  | pair _ _ _ ih₀ ih₁ =>
    intro ρ ℓ σ τ' hw
    rcases List.mem_append.mp hw with hw | hw
    · simp [valHasBorrowShrWithTy, ih₀ ρ ℓ σ τ' hw]
    · simp [valHasBorrowShrWithTy, ih₁ ρ ℓ σ τ' hw]
  | shared =>
    intro _ _ _ _ hw
    dsimp only at hw; split at hw <;> simp at hw
    obtain ⟨rfl, h2⟩ := hw
    have hty := congrArg Val.ty h2
    simp only [Val.mkSym_ty] at hty
    subst hty; simp [valHasBorrowShrWithTy]
  | «mut» => intro _ _ _ _ hw; dsimp only at hw; split at hw <;> simp at hw

theorem instSig_gen_abs_extra {Ω_n : LLBCSharp.State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {paramKP : List (Nat × List RegionVar)} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy paramKP As v_out)
    (hnested : nestedInnerRegionsOf regions paramTys retTy = []) :
    (∀ ℓ, ∃ τ_c, v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      ∀ A ∈ As, ∀ σ τ'', .loanShr ℓ (Val.mkSym σ τ'') ∈ A.vals → τ'' = τ_c) ∧
    (∀ ℓ, ∀ A ∈ As, ∀ A' ∈ As, ∀ w ∈ A.vals, ∀ w' ∈ A'.vals,
      w.containsLoanShr ℓ = Bool.true → w'.containsLoanMut ℓ = Bool.false) ∧
    (∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ A.vals →
      valHasBorrowShrWithTy ℓ τ' v_out = Bool.true) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → ∀ A ∈ As, ∀ w ∈ A.vals,
      w.containsLoanShr ℓ = Bool.false) := by
  rcases InstSig.abs_spec hinst hnested with ⟨absIds, A_in, A_out, _, _, _, _, hin, hout, _, _, _, _, hAs⟩
  have hmem : ∀ A ∈ As, ∃ ρ ∈ regions, ∀ w ∈ A.vals,
      (w ∈ (A_in ρ).1) ∨ w ∈ (A_out ρ).1 := by
    intro A hA; rw [hAs] at hA
    rcases List.mem_map.mp hA with ⟨⟨_, ρ⟩, hzip, rfl⟩
    exact ⟨ρ, (List.of_mem_zip hzip).2, fun w hw => List.mem_append.mp hw⟩
  have hin_shape : ∀ ρ ∈ regions, ∀ w ∈ (A_in ρ).1,
      (∃ ℓ τ', w = .borrowShr ℓ τ') ∨ (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) := fun ρ hρ w hw =>
    (ProjInputs.vals_in_abs (hin ρ hρ) w hw).imp (fun ⟨ℓ, τ', h, _⟩ => ⟨ℓ, τ', h⟩) id
  refine ⟨fun ℓ => ?_, fun ℓ A hA A' hA' w hw w' hw' hc => ?_, fun A hA ℓ σ τ' hw => ?_,
    fun ℓ hbt A hA w hw => ?_⟩
  · obtain ⟨τ_c, hb, hc⟩ := cw_PO_canonTy hout ℓ
    refine ⟨τ_c, hb, fun A hA σ τ'' hw => ?_⟩
    obtain ⟨ρ, hρ, hsplit⟩ := hmem A hA
    rcases hsplit _ hw with hw | hw
    · rcases hin_shape ρ hρ _ hw with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · exact hc ρ σ τ'' hw
  · obtain ⟨ρ, hρ, hs⟩ := hmem A hA
    obtain ⟨ρ', hρ', hs'⟩ := hmem A' hA'
    rcases hs w hw with hw | hw
    · rcases hin_shape ρ hρ w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsLoanShr] at hc
    · rcases hs' w' hw' with hw' | hw'
      · rcases hin_shape ρ' hρ' w' hw' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsLoanMut]
      · exact cw_PO_A_noMixed hout ℓ ρ ρ' w w' hw hw' hc
  · obtain ⟨ρ, hρ, hs⟩ := hmem A hA
    rcases hs _ hw with hw | hw
    · rcases hin_shape ρ hρ _ hw with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · exact cw_PO_loanShr_borrowShr hout ρ ℓ σ τ' hw
  · obtain ⟨ρ, hρ, hs⟩ := hmem A hA
    rcases hs w hw with hw | hw
    · rcases hin_shape ρ hρ w hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsLoanShr]
    · exact ((((cw_PO_basic hout).2.2.2 ℓ).2.2 hbt).2) ρ w hw

private theorem cw_lookup_zero_of_mono {cnt : Val → Nat}
    (hpair : ∀ a b, cnt a + cnt b ≤ cnt (.pair a b)) (hleft : ∀ a τ, cnt a ≤ cnt (.left a τ))
    (hright : ∀ a τ, cnt a ≤ cnt (.right a τ)) (hbm : ∀ ℓ a, cnt a ≤ cnt (.borrowMut ℓ a))
    (hls : ∀ ℓ a, cnt a ≤ cnt (.loanShr ℓ a))
    {Ω : LLBCSharp.State} {h : Hole} {u : Val} (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u) :
    cnt u = 0 := by
  induction h generalizing u with
  | id i => exact hz.1 i u hlook
  | abs a idx =>
    dsimp only [State.lookup] at hlook
    cases hfa : Ω.findAbs? a with
    | none => simp [hfa] at hlook
    | some A =>
      simp only [hfa] at hlook
      have hmem := List.mem_of_getElem? hlook
      have hA := List.mem_of_find?_eq_some hfa
      have : listSumCnt cnt A.vals ≤ absSumCnt cnt Ω.abs := cw_le_absSumCnt_of_mem hA
      have := cw_le_listSumCnt_of_mem (cnt := cnt) hmem
      have := hz.2
      omega
  | step h δ ih =>
    cases hup : Ω.lookup h with
    | none => cases δ <;> simp [State.lookup, hup] at hlook
    | some w =>
      have hw0 := ih hup
      cases w with
      | pair v₀ v₁ =>
        cases δ <;> simp [State.lookup, hup] at hlook <;> subst hlook <;>
          (have := hpair v₀ v₁; omega)
      | left v₀ τ =>
        cases δ <;> simp [State.lookup, hup] at hlook <;> subst hlook <;>
          (have := hleft v₀ τ; omega)
      | right v₀ τ =>
        cases δ <;> simp [State.lookup, hup] at hlook <;> subst hlook <;>
          (have := hright v₀ τ; omega)
      | borrowMut ℓ₀ v₀ =>
        cases δ <;> simp [State.lookup, hup] at hlook <;> subst hlook <;>
          (have := hbm ℓ₀ v₀; omega)
      | loanShr ℓ₀ v₀ =>
        cases δ <;> simp [State.lookup, hup] at hlook <;> subst hlook <;>
          (have := hls ℓ₀ v₀; omega)
      | _ => cases δ <;> simp [State.lookup, hup] at hlook

private theorem cw_lookup_badLoanShrTy_zero {Ω : LLBCSharp.State} {ℓ : Loan} {τ_ref : Ty} {h : Hole} {u : Val}
    (hz : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω) (hlook : Ω.lookup h = some u) :
    u.badLoanShrTy ℓ τ_ref = 0 :=
  cw_lookup_zero_of_mono (fun _ _ => by simp [Val.badLoanShrTy]) (fun _ _ => by simp [Val.badLoanShrTy])
    (fun _ _ => by simp [Val.badLoanShrTy]) (fun _ _ => by simp [Val.badLoanShrTy])
    (fun _ _ => by simp [Val.badLoanShrTy]) hz hlook

theorem call_pushAbsList_wf_gen {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} {fd : FunDecl} {As : List RegionAbs} {v_out : Val}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    PartialStateWF (Ω_n.pushAbsList As) ∧
    (Ω_n.pushAbsList As).UniqueLoanShr ∧ (Ω_n.pushAbsList As).LoanShrClean ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true ∧
      ∀ σ, w.containsSym σ = Bool.true → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false ∧
        ∃ ℓ τ, w = .loanShr ℓ (Val.mkSym σ τ) ∧ valHasBorrowShrWithTy ℓ τ v_out = Bool.true) := by
  obtain ⟨hΩ_n, hu_n, hclean_n, _⟩ := EvalArgs.preserves_wf_gen hΩ₀ hu₀ hclean₀ hargs
  obtain ⟨hAs_vals, hAs_z, hAs_lm, hAs_ls, hAs_sym, hAs_bm⟩ := instSig_gen_abs_props hinst hnodupR hnested
  obtain ⟨hAs_canon, hAs_mix, hAs_bs, _⟩ := instSig_gen_abs_extra hinst hnested
  have hfr_abs : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    rcases List.mem_map.mp hm with ⟨B, hB, heq⟩
    exact InstSig.freshAbs hinst A hA ⟨B, hB, heq⟩
  have hAs_shr : ∀ ℓ, ∀ A ∈ As, A.containsLoanShr ℓ = Bool.true →
      Ω_n.FreshLoan ℓ ∧ v_out.containsLoan ℓ = Bool.true := by
    intro ℓ A hA hc
    simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
    obtain ⟨w, hw, hwc⟩ := hc
    rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
        ⟨ℓ', _, _, rfl, _, hfl, _, hvl, _⟩
    · simp [Val.containsLoanShr] at hwc
    · simp [Val.containsLoanShr] at hwc
    · simp [Val.containsLoanShr] at hwc
    · simp [Val.containsLoanShr, Val.mkSym_containsLoanShr, beq_iff_eq] at hwc; subst hwc; exact ⟨hfl, hvl⟩
  have hzero_all : ∀ cnt : Val → Nat,
      (∀ ℓ τ', cnt (.borrowMut ℓ (.ignored τ')) = 0 ∧ cnt (.borrowShr ℓ τ') = 0 ∧
        cnt (.loanMut ℓ τ') = 0) →
      (∀ ℓ σ τ', cnt (.loanShr ℓ (Val.mkSym σ τ')) = 0) → absSumCnt cnt As = 0 := hAs_z
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hΩ_n.envIsEnvVal, ?_⟩, ?_, ?_, ?_⟩
  · unfold State.AllUniqueAbs; simp only [State.pushAbsList, List.map_append]
    exact List.nodup_append.mpr ⟨hΩ_n.allUniqueAbs, InstSig.abs_nodup hinst, fun id h₁ _ h₂ heq => by
      rcases List.mem_map.mp h₂ with ⟨A, hA, rfl⟩; exact hfr_abs A hA (heq ▸ h₁)⟩
  · intro ℓ hshr
    have hcase : Ω_n.containsLoanShr ℓ ∨ (Ω_n.FreshLoan ℓ ∧ v_out.containsLoan ℓ = Bool.true) := by
      rcases hshr with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl (.inl ⟨id, w, hg, hc⟩)
      · rcases List.mem_append.mp hA with h₁ | h₂
        · exact .inl (.inr ⟨A, h₁, hc⟩)
        · exact .inr (hAs_shr ℓ A h₂ hc)
    rcases hcase with hshr_n | ⟨hfl, hvl⟩
    · have hshr_cl : Ω_n.containsLoan ℓ := State.containsLoan_of_containsLoanShr hshr_n
      obtain ⟨hlm_n, hbm_n⟩ := hΩ_n.noMixedLoans ℓ hshr_n
      refine ⟨fun hlm => hlm_n ?_, fun hbm => hbm_n ?_⟩
      · rcases hlm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
        · exact .inl ⟨id, w, hg, hc⟩
        · rcases List.mem_append.mp hA with h₁ | h₂
          · exact .inr ⟨A, h₁, hc⟩
          · exfalso; simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
            obtain ⟨w, hw, hwc⟩ := hc
            rcases hAs_vals A h₂ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨ℓ', _, rfl, _, hfl⟩ |
                ⟨_, _, _, rfl, _⟩
            · simp [Val.containsLoanMut] at hwc
            · simp [Val.containsLoanMut] at hwc
            · simp [Val.containsLoanMut, beq_iff_eq] at hwc; subst hwc
              exact hfl hshr_cl
            · unfold Val.mkSym at hwc; split at hwc <;> simp [Val.containsLoanMut] at hwc
      · rcases hbm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
        · exact .inl ⟨id, w, hg, hc⟩
        · rcases List.mem_append.mp hA with h₁ | h₂
          · exact .inr ⟨A, h₁, hc⟩
          · exfalso; simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hc
            obtain ⟨w, hw, hwc⟩ := hc
            rcases hAs_vals A h₂ w hw with ⟨ℓ', τ', rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
                ⟨_, _, _, rfl, _⟩
            · have heql : ℓ = ℓ' := by
                by_cases he : ℓ = ℓ'
                · exact he
                · simp [Val.containsBorrowMut, beq_false_of_ne he] at hwc
              subst heql
              have hpos_as : 1 ≤ absSumCnt (Val.countBorrowMut ℓ) As := by
                have h1 := cw_le_listSumCnt_of_mem (cnt := Val.countBorrowMut ℓ) hw
                have h2 := cw_le_absSumCnt_of_mem (cnt := Val.countBorrowMut ℓ) h₂
                have h3 : (Val.borrowMut ℓ (Val.ignored τ')).countBorrowMut ℓ = 1 := by
                  simp [Val.countBorrowMut]
                omega
              exact (EvalArgs.borrowMut_inv_cw hΩ₀ hargs ℓ).2 (Nat.le_trans hpos_as (hAs_bm ℓ)) hshr_n
            · simp [Val.containsBorrowMut] at hwc
            · simp [Val.containsBorrowMut] at hwc
            · unfold Val.mkSym at hwc; split at hwc <;> simp [Val.containsBorrowMut] at hwc
    · obtain ⟨A₀, hA₀, hc₀⟩ : ∃ A ∈ As, A.containsLoanShr ℓ = Bool.true := by
        rcases hshr with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
        · exact (hfl (State.containsLoan_of_containsLoanShr (.inl ⟨id, w, hg, hc⟩))).elim
        · rcases List.mem_append.mp hA with h₁ | h₂
          · exact (hfl (State.containsLoan_of_containsLoanShr (.inr ⟨A, h₁, hc⟩))).elim
          · exact ⟨A, h₂, hc⟩
      simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc₀
      obtain ⟨w₀, hw₀, hwc₀⟩ := hc₀
      refine ⟨fun hlm => ?_, fun hbm => ?_⟩
      · rcases hlm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
        · exact hfl (State.containsLoan_of_containsLoanMut (.inl ⟨id, w, hg, hc⟩))
        · rcases List.mem_append.mp hA with h₁ | h₂
          · exact hfl (State.containsLoan_of_containsLoanMut (.inr ⟨A, h₁, hc⟩))
          · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
            obtain ⟨w, hw, hwc⟩ := hc
            have := hAs_mix ℓ A₀ hA₀ A h₂ w₀ hw₀ w hw hwc₀
            rw [hwc] at this; cases this
      · rcases hbm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
        · exact hfl (State.containsLoan_of_containsBorrowMut (.inl ⟨id, w, hg, hc⟩))
        · rcases List.mem_append.mp hA with h₁ | h₂
          · exact hfl (State.containsLoan_of_containsBorrowMut (.inr ⟨A, h₁, hc⟩))
          · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hc
            obtain ⟨w, hw, hwc⟩ := hc
            rcases hAs_vals A h₂ w hw with ⟨ℓ', _, rfl, _, hvl'⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
                ⟨_, _, _, rfl, _⟩
            · have heql : ℓ = ℓ' := by
                by_cases he : ℓ = ℓ'
                · exact he
                · simp [Val.containsBorrowMut, beq_false_of_ne he] at hwc
              subst heql; rw [hvl] at hvl'; cases hvl'
            · simp [Val.containsBorrowMut] at hwc
            · simp [Val.containsBorrowMut] at hwc
            · unfold Val.mkSym at hwc; split at hwc <;> simp [Val.containsBorrowMut] at hwc
  · intro σ; rw [atMostOneSym_iff]
    by_cases hpos : 1 ≤ absSumCnt (Val.countSym σ) As
    · have hz := isZeroOf_countSym_of_freshSym ((hAs_sym σ).2 hpos).1
      exact cw_atMostOneOf_of_zero_abs_le_one hz.1
        (by simp [State.pushAbsList, absSumCnt_append, hz.2]; exact (hAs_sym σ).1)
    · exact cw_atMostOneOf_pushAbsList_zero ((atMostOneSym_iff).mp (hΩ_n.uniqueSym σ)) (by omega)
  · intro ℓ; rw [atMostOneLoanMut_iff]
    by_cases hpos : 1 ≤ absSumCnt (Val.countLoanMut ℓ) As
    · have hzn := isZeroOf_countLoanMut_of_freshLoan ((hAs_lm ℓ).2 hpos)
      exact cw_atMostOneOf_of_zero_abs_le_one hzn.1
        (by simp [State.pushAbsList, absSumCnt_append, hzn.2]; exact (hAs_lm ℓ).1)
    · exact cw_atMostOneOf_pushAbsList_zero ((atMostOneLoanMut_iff).mp (hΩ_n.uniqueLoanMut ℓ)) (by omega)
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    obtain ⟨hinv, _⟩ := EvalArgs.borrowMut_inv_cw hΩ₀ hargs ℓ
    rcases hinv with ⟨hz_n, hsum_le⟩ | ⟨hamo_n, hsum_z⟩
    · exact cw_atMostOneOf_of_zero_abs_le_one hz_n.1
        (by simp [State.pushAbsList, absSumCnt_append, hz_n.2]; exact Nat.le_trans (hAs_bm ℓ) hsum_le)
    · have haz : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by have := hAs_bm ℓ; omega
      exact cw_atMostOneOf_pushAbsList_zero hamo_n haz
  · constructor
    · exact hΩ_n.noStackedLoanShr.1
    · intro A hA w hw
      rcases List.mem_append.mp hA with h₁ | h₂
      · exact hΩ_n.noStackedLoanShr.2 A h₁ w hw
      · rcases hAs_vals A h₂ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
          ⟨_, _, _, rfl, _⟩
        · rfl
        · rfl
        · rfl
        · unfold Val.mkSym; split <;> simp [Val.noStackedLoanShr, Val.outerLoanShr?]
  · intro ℓ
    by_cases hfl : Ω_n.FreshLoan ℓ
    · obtain ⟨τ_c, _, hcanon⟩ := hAs_canon ℓ
      obtain ⟨hz1, hz2⟩ := isZeroOf_badShr_of_freshLoan hfl τ_c
      refine ⟨τ_c, cw_isZeroOf_pushAbsList hz1 ?_, cw_isZeroOf_pushAbsList hz2 ?_⟩
      · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
        apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
        rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
            ⟨ℓ', σ, τ', rfl, _⟩
        · rfl
        · rfl
        · rfl
        · by_cases heq : ℓ = ℓ'
          · subst heq; have := hcanon A hA σ τ' hw; subst this
            unfold Val.mkSym; split <;> simp [Val.badLoanShrTy, Val.ty] <;> exact decide_eq_true (EqUpToRegions.refl _)
          · simp only [Val.badLoanShrTy, beq_false_of_ne heq, Bool.false_eq_true, Bool.false_and,
              ↓reduceIte, Nat.zero_add]
            unfold Val.mkSym; split <;> simp [Val.badLoanShrTy]
      · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
        apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
        rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨ℓ', _, rfl, _, hbr, _⟩ |
            ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · rfl
        · have heq : ℓ ≠ ℓ' := by
            intro e; subst e
            rcases hbr with ⟨_, _, _, hl, _⟩ | ⟨_, _, _, _, hl, _⟩ <;>
              exact State.not_containsLoanShr_of_freshLoan hfl ((State.containsLoanShr_iff_anyValTree _ ℓ).mpr
                (State.AnyValTree.of_lookup hl (by simp [Val.treeSum, fLoanShr])))
          simp [Val.badBorrowShrResTy, beq_false_of_ne heq]
        · rfl
        · unfold Val.mkSym; split <;> simp [Val.badBorrowShrResTy]
    · obtain ⟨τ_ref, hzl, hzb⟩ := hΩ_n.sharedLoansTyped ℓ
      refine ⟨τ_ref, cw_isZeroOf_pushAbsList hzl ?_, cw_isZeroOf_pushAbsList hzb ?_⟩
      · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
        apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
        rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
            ⟨ℓ', _, _, rfl, _, hfl', _⟩
        · rfl
        · rfl
        · rfl
        · have heq : ℓ ≠ ℓ' := fun e => hfl (e ▸ hfl')
          simp only [Val.badLoanShrTy, beq_false_of_ne heq, Bool.false_eq_true, Bool.false_and,
            ↓reduceIte, Nat.zero_add]
          unfold Val.mkSym; split <;> simp [Val.badLoanShrTy]
      · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
        apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
        rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨ℓ', τ', rfl, _, hbr, _⟩ |
            ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · rfl
        · by_cases heq : ℓ = ℓ'
          · subst heq
            have hty' : EqUpToRegions τ' τ_ref := by
              rcases hbr with ⟨_, _, v_shr, hl, _, hty⟩ | ⟨_, _, _, τ_sv, hl, heq_sv⟩
              · have hb := cw_lookup_badLoanShrTy_zero hzl hl
                simp only [Val.badLoanShrTy, beq_self_eq_true, Bool.true_and] at hb
                have hty₀ : EqUpToRegions v_shr.ty τ_ref :=
                  Classical.byContradiction fun hne => by simp [hne] at hb
                exact hty ▸ hty₀
              · have hb := cw_lookup_badLoanShrTy_zero hzl hl
                simp only [Val.badLoanShrTy, Val.ty, beq_self_eq_true, Bool.true_and] at hb
                have hty₀ : EqUpToRegions τ_sv τ_ref :=
                  Classical.byContradiction fun hne => by simp [hne] at hb
                exact heq_sv.symm.trans hty₀
            simp [Val.badBorrowShrResTy, hty']
          · simp [Val.badBorrowShrResTy, beq_false_of_ne heq]
        · rfl
        · unfold Val.mkSym; split <;> simp [Val.badBorrowShrResTy]
  · intro ℓ
    by_cases hpos : 1 ≤ absSumCnt (Val.countLoanShr ℓ) As
    · have hz := isZeroOf_countLoanShr_of_freshLoan ((hAs_ls ℓ).2 hpos)
      exact cw_atMostOneOf_of_zero_abs_le_one hz.1
        (by simp [State.pushAbsList, absSumCnt_append, hz.2]; exact (hAs_ls ℓ).1)
    · exact cw_atMostOneOf_pushAbsList_zero (hu_n ℓ) (by omega)
  · exact cw_isZeroOf_pushAbsList hclean_n (hzero_all _ (fun _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ => by unfold Val.mkSym; split <;> simp [Val.badLoanShrClean, Val.badInShared]))
  · intro A hA w hw
    rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
        ⟨ℓ, σ_w, τ', rfl, _, _, hfs, _, hvs⟩
    · exact ⟨rfl, fun σ h => by simp [Val.containsSym] at h⟩
    · exact ⟨rfl, fun σ h => by simp [Val.containsSym] at h⟩
    · exact ⟨rfl, fun σ h => by simp [Val.containsSym] at h⟩
    · refine ⟨by unfold Val.mkSym; split <;> rfl, fun σ' h => ?_⟩
      simp only [Val.containsSym, Val.mkSym_containsSym, beq_iff_eq] at h
      subst h; exact ⟨hfs, hvs, ℓ, τ', rfl, hAs_bs A hA ℓ σ' τ' hw⟩

private theorem cw_val_treeSum_fBorShrRes_eq_zero {ℓ : Loan} {v : Val}
    (h : v.containsBorrowShrRes ℓ = Bool.false) : v.treeSum (fBorShrRes ℓ) = 0 := by
  cases hz : v.treeSum (fBorShrRes ℓ) with
  | zero => rfl
  | succ _ =>
    exfalso
    have := (Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mpr (by omega)
    rw [this] at h; cases h

private theorem cw_containsBorrowShrRes_set_of_none {Ω : LLBCSharp.State} {id : Ident} {w : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id w).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', v, hg, hc⟩ | ⟨B, hB, hBc⟩
  · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
    exact .inl ⟨id', v, by rwa [State.set_ne _ _ hne], hc⟩
  · exact .inr ⟨B, hB, hBc⟩

private theorem cw_val_containsLoan_of_containsBorrowShrRes {ℓ : Loan} {u : Val}
    (h : u.containsBorrowShrRes ℓ = Bool.true) : u.containsLoan ℓ = Bool.true := by
  induction u with
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Val.containsLoan, Bool.or_eq_true] at h ⊢; exact h.imp ih₀ ih₁
  | _ => simp_all [Val.containsBorrowShrRes, Val.containsLoan]

private theorem cw_val_badBorrowShrResTy_zero {ℓ : Loan} {τ : Ty} {u : Val}
    (h : u.containsBorrowShrRes ℓ = Bool.false) : u.badBorrowShrResTy ℓ τ = 0 := by
  induction u with
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp only [Val.containsBorrowShrRes, beq_eq_false_iff_ne] at h
    simp [Val.badBorrowShrResTy, beq_false_of_ne h]
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at h
    simp [Val.badBorrowShrResTy, ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.badBorrowShrResTy] using ih (by simpa [Val.containsBorrowShrRes] using h)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.badBorrowShrResTy]

theorem EvalArgs.containsBorrowShrRes_or_cw {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (h : EvalArgs m Ω₀ args argVals Ω_n)
    (hc : Ω₀.containsBorrowShrRes ℓ) :
    Ω_n.containsBorrowShrRes ℓ ∨ ∃ v ∈ argVals, v.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | nil _ => exact .inl hc
  | cons h₀ _ ih =>
    rcases EvalOp.containsBorrowShrRes_or hall h₀ hc with h₁ | hv₀
    · rcases ih (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀]; exact hall) h₁ with h₂ | ⟨v', hm', hv'⟩
      · exact .inl h₂
      · exact .inr ⟨v', .tail _ hm', hv'⟩
    · exact .inr ⟨_, .head _, hv₀⟩

theorem EvalArgs.containsBorrowShrRes_of_instSig_cw {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {regions : List RegionVar} {paramTys : List Ty}
    {retTy : Ty} {paramKP : List (Nat × List RegionVar)} {As : List RegionAbs} {v_out : Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (h : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy paramKP As v_out)
    (hnot : ¬ Ω₀.containsLoanShr ℓ) (hc : Ω₀.containsBorrowShrRes ℓ) :
    Ω_n.containsBorrowShrRes ℓ := by
  rcases EvalArgs.containsBorrowShrRes_or_cw hall h hc with hres | ⟨v, hv_mem, hv_bor⟩
  · exact hres
  · exfalso
    cases hinst with
    | mk _ _ _ _ _ _ hshr _ _ _ _ =>
      obtain ⟨h_loan, _, hlook⟩ := hshr v hv_mem ℓ hv_bor
      exact EvalArgs.preserves_not_containsLoanShr_cw h hnot
        ((State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr])))
    | mkNested _ _ _ _ _ _ _ _ _ _ _ hshr _ _ _ _ =>
      obtain ⟨h_loan, _, hlook⟩ := hshr v hv_mem ℓ hv_bor
      exact EvalArgs.preserves_not_containsLoanShr_cw h hnot
        ((State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr])))

theorem call_assign_wf_gen {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} {fd : FunDecl} {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none) :
    PartialStateWF (Ω'.set (.unnamed u) v_p) ∧
    (Ω'.set (.unnamed u) v_p).UniqueLoanShr ∧ (Ω'.set (.unnamed u) v_p).LoanShrClean ∧
    (∀ ℓ, (Ω'.set (.unnamed u) v_p).findSharedLoanVal? ℓ = Ω_abs.findSharedLoanVal? ℓ) ∧
    (∀ ℓ, ¬ Ω₀.containsLoanShr ℓ → Ω₀.containsBorrowShrRes ℓ →
      (Ω'.set (.unnamed u) v_p).containsBorrowShrRes ℓ) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true ∧
      ∀ σ, w.containsSym σ = Bool.true → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false ∧
        ∃ ℓ τ, w = .loanShr ℓ (Val.mkSym σ τ) ∧ valHasBorrowShrWithTy ℓ τ v_out = Bool.true) := by
  subst habs
  obtain ⟨hΩ_abs, hu_abs, hclean_abs, hAs_nr⟩ :=
    call_pushAbsList_wf_gen hΩ₀ hu₀ hclean₀ hargs hinst hnodupR hnested
  obtain ⟨hAs_vals, _, _, _, hAs_sym, hAs_bm⟩ := instSig_gen_abs_props hinst hnodupR hnested
  obtain ⟨hAs_canon, _, _, hAs_nobm⟩ := instSig_gen_abs_extra hinst hnested
  rcases InstSig.abs_spec hinst hnested with ⟨_, _, _, _, _, _, _, _, hout, _, hdisj, _, _, _⟩
  have hout_p := cw_PO_basic hout
  have hnone_abs := State.update_get?_none_of_none hupd hfresh
  have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hnotShr := ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
  have hset_wf : PartialStateWF ((Ω_n.pushAbsList As).set (.unnamed u) v_out) := by
    refine ⟨hΩ_abs.allUniqueAbs, ?_, ?_, ?_, ?_,
      hΩ_abs.noStackedLoanShr.set (.unnamed u) hout_p.2.1.1,
      hΩ_abs.envIsEnvVal.set (.unnamed u) hout_p.2.1.2.1, ?_⟩
    · intro ℓ hshr
      rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hnone_abs (hout_p.1 ℓ).1,
        ← State.containsLoanShr_iff_anyValTree] at hshr
      obtain ⟨hlm, hbm⟩ := hΩ_abs.noMixedLoans ℓ hshr
      refine ⟨by rw [State.containsLoanMut_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone_abs (hout_p.1 ℓ).2.1,
          ← State.containsLoanMut_iff_anyValTree]; exact hlm, fun hb => ?_⟩
      rw [State.containsBorrowMut_iff_anyValTree] at hb
      rcases hb with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          have hfl := ((hout_p.2.2.2 ℓ).2.2 hc).1
          rcases hshr with ⟨id, w', hg, hc'⟩ | ⟨A, hA, hc'⟩
          · exact hfl (State.containsLoan_of_containsLoanShr (.inl ⟨id, w', hg, hc'⟩))
          · rcases List.mem_append.mp hA with h₁ | h₂
            · exact hfl (State.containsLoan_of_containsLoanShr (.inr ⟨A, h₁, hc'⟩))
            · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc'
              obtain ⟨z, hz, hzc⟩ := hc'
              rw [hAs_nobm ℓ hc A h₂ z hz] at hzc; cases hzc
        · rw [State.set_ne _ _ heq] at hid'
          exact hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨id', w, hid', hc⟩))
      · exact hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inr hA))
    · intro σ; rw [atMostOneSym_iff]
      by_cases hv0 : v_out.countSym σ = 0
      · exact ((atMostOneSym_iff).mp (hΩ_abs.uniqueSym σ)).of_set_zero hnone_abs hv0
      · have hpos := Nat.pos_of_ne_zero hv0
        have hz_n := isZeroOf_countSym_of_freshSym ((hout_p.2.2.1 σ).2 hpos).1
        have haz : absSumCnt (Val.countSym σ) As = 0 := Classical.byContradiction fun hne => by
          have := ((hAs_sym σ).2 (Nat.pos_of_ne_zero hne)).2
          rw [Val.containsSym_iff_countSym_pos.mpr hpos] at this; cases this
        exact AtMostOneOf.of_zero_set (cw_isZeroOf_pushAbsList hz_n haz) (.unnamed u) (hout_p.2.2.1 σ).1
    · intro ℓ; rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ_abs.uniqueLoanMut ℓ)).of_set_zero hnone_abs (hout_p.1 ℓ).2.2
    · intro ℓ; rw [atMostOneBorrowMut_iff]
      by_cases hv0 : v_out.countBorrowMut ℓ = 0
      · exact ((atMostOneBorrowMut_iff).mp (hΩ_abs.uniqueBorrowMut ℓ)).of_set_zero hnone_abs hv0
      · have hv_pos : 1 ≤ v_out.countBorrowMut ℓ := Nat.pos_of_ne_zero hv0
        have hz_n := isZeroOf_countBorrowMut_of_freshLoan ((hout_p.2.2.2 ℓ).2.1 hv_pos)
        have hvc := cw_val_containsLoan_of_countBorrowMut_pos hv_pos
        have hsum_z : (argVals.map (Val.countBorrowMut ℓ)).sum = 0 := by
          have hz_fn : ∀ vs : List Val, (∀ v ∈ vs, v.containsLoan ℓ = Bool.false) →
              (vs.map (Val.countBorrowMut ℓ)).sum = 0 := by
            intro vs hvs; induction vs with
            | nil => rfl
            | cons v vs ih =>
              simp only [List.map_cons, List.sum_cons,
                cw_val_countBorrowMut_eq_zero_of_containsLoan_false (hvs v (.head _)), Nat.zero_add]
              exact ih (fun v' hv' => hvs v' (.tail _ hv'))
          exact hz_fn argVals (fun v hv => hdisj v hv ℓ hvc)
        have haz : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by have := hAs_bm ℓ; omega
        exact AtMostOneOf.of_zero_set (cw_isZeroOf_pushAbsList hz_n haz) (.unnamed u) (hout_p.2.2.2 ℓ).1
    · intro ℓ
      by_cases hb : v_out.containsBorrowShrRes ℓ = Bool.true
      · have hvl := cw_val_containsLoan_of_containsBorrowShrRes hb
        have hfl : Ω_n.FreshLoan ℓ := ProjOutput.freshLoan hout (.inl hvl)
        obtain ⟨τ_c, hbc, hcanon⟩ := hAs_canon ℓ
        obtain ⟨hz1, hz2⟩ := isZeroOf_badShr_of_freshLoan hfl τ_c
        refine ⟨τ_c, (cw_isZeroOf_pushAbsList hz1 ?_).of_set_zero_general _ (hout_p.2.1.2.2 ℓ τ_c),
          (cw_isZeroOf_pushAbsList hz2 ?_).of_set_zero_general _ hbc⟩
        · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
          apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
          rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
              ⟨ℓ', σ, τ', rfl, _⟩
          · rfl
          · rfl
          · rfl
          · by_cases heq : ℓ = ℓ'
            · subst heq; have := hcanon A hA σ τ' hw; subst this
              unfold Val.mkSym; split <;> simp [Val.badLoanShrTy, Val.ty] <;> exact decide_eq_true (EqUpToRegions.refl _)
            · simp only [Val.badLoanShrTy, beq_false_of_ne heq, Bool.false_eq_true, Bool.false_and,
                ↓reduceIte, Nat.zero_add]
              unfold Val.mkSym; split <;> simp [Val.badLoanShrTy]
        · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
          apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
          rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨ℓ', _, rfl, _, _, hvl'⟩ |
              ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
          · rfl
          · have heq : ℓ ≠ ℓ' := fun e => by subst e; rw [hvl] at hvl'; cases hvl'
            simp [Val.badBorrowShrResTy, beq_false_of_ne heq]
          · rfl
          · unfold Val.mkSym; split <;> simp [Val.badBorrowShrResTy]
      · have hbf : v_out.containsBorrowShrRes ℓ = Bool.false := by simpa using hb
        obtain ⟨τ_ref, hzl, hzb⟩ := hΩ_abs.sharedLoansTyped ℓ
        exact ⟨τ_ref, hzl.of_set_zero_general _ (hout_p.2.1.2.2 ℓ τ_ref),
          hzb.of_set_zero_general _ (cw_val_badBorrowShrResTy_zero hbf)⟩
  have hwf_fin := PartialStateWF.of_assign_write_gen hset_wf hlook (fun ℓ => (hout_p.1 ℓ).1)
    hupd hfresh hnotAbs hnotShr
  have hc := cw_val_countLoanShr_and_clean_zero_of_treeSum (fun ℓ => (hout_p.1 ℓ).1)
  have hls := assign_write_loanShr hΩ_abs.allUniqueAbs hu_abs hclean_abs hlook hupd hfresh hnotShr hc.1 hc.2
  refine ⟨hwf_fin, hls.1, hls.2.1, hls.2.2, fun ℓ hnot hc₀ => ?_, hAs_nr⟩
  have h_n := EvalArgs.containsBorrowShrRes_of_instSig_cw hΩ₀.allUniqueAbs hargs hinst hnot hc₀
  have h_abs : (Ω_n.pushAbsList As).containsBorrowShrRes ℓ := by
    rcases h_n with h1 | ⟨A, hA, hcA⟩
    · exact .inl h1
    · exact .inr ⟨A, List.mem_append_left _ hA, hcA⟩
  by_cases hvp : v_p.containsBorrowShrRes ℓ = Bool.true
  · exact .inl ⟨.unnamed u, v_p, State.set_self .., hvp⟩
  · have hvpf : v_p.containsBorrowShrRes ℓ = Bool.false := by
      cases h' : v_p.containsBorrowShrRes ℓ <;> simp_all
    have h2 : Ω'.containsBorrowShrRes ℓ := by
      rw [State.containsBorrowShrRes_iff_anyValTree] at h_abs ⊢
      exact State.AnyValTree.to_update_le hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
        (by simp [cw_val_treeSum_fBorShrRes_eq_zero hvpf]) h_abs
    exact cw_containsBorrowShrRes_set_of_none hfresh h2

end CallWFPreservation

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
  Φ_panic : IProp GF
  Ψ_itree : FnRetData Eff → IProp GF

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
    ▷ LeanDev.ITree.Iris.wpMWith E i.Φ_panic (f_sem i.arg_hvs) i.Ψ_itree)

def funSpecPost {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    PL.Iris.RtVal → IProp GF
  | .val vs_ret =>
    let hasMut := i.fd.hasMutSignature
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
      (|={E}=> i.Ψ_itree (hv_ret, if hasMut then backHVs else [])) ∗
      ([∗list] p ∈ i.fd.regions.zip (if hasMut then backHVs else i.fd.regions.map fun _ => unitBackITree),
        if i.fd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1
            (llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 i.fd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 i.fd.retTy v_ret_llbc)
            (llbcBorrowsOutKPListAt p.1 i.fd.paramKeyPreserving 0 i.fd.params i.arg_llbcs)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
        else
          ConcreteAbsInterpG γt E
            (llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
            ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)))
  | .eff .panic => iprop(|={E}=> i.Φ_panic)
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

def BranchPost {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (γt : LLBC.ThreadId) (E : CoPset) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx)
    (S : List (Outcome × LLBCSharp.State)) (K : List (ContITree Eff R))
    (Φ_panic : IProp GF) (Ψ : R → IProp GF) (w : PL.Iris.RtVal) : IProp GF :=
  iprop((⌜w = .eff .panic⌝ ∗ Φ_panic) ∨
    ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length) (ρ' : SemEnv Eff),
      ⌜w = outcomeToRtVal (S[i]'hi).1 ∧ (S[i]'hi).1 ≠ .panic ∧ ReorgWF (S[i]'hi).2 ρ'⌝ ∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext (S[i]'hi).2 ρ' S_sym_ext ∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic ((K[i]'hk) ρ') Ψ)

def StmtGoal {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (prog : Prog) (fnEnv : FnEnv Eff)
    (env : PL.Iris.VarEnv) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx)
    (Ω : LLBCSharp.State) (s : Stmt) (S : List (Outcome × LLBCSharp.State))
    (K : List (ContITree Eff R)) (e : ContITree Eff R) : IProp GF :=
  iprop(□ ProgFnSpecs γt st E prog fnEnv -∗
    ∀ (ρ : SemEnv Eff) (Φ_panic : IProp GF) (Ψ : R → IProp GF),
      ⌜ReorgWF Ω ρ⌝ -∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (e ρ) Ψ -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s)) st E
        (fun w => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ w))

def ContGoal {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (prog : Prog) (fnEnv : FnEnv Eff)
    (env : PL.Iris.VarEnv) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx)
    (S₀ : List (Outcome × LLBCSharp.State)) (s₁ : Stmt)
    (S : List (Outcome × LLBCSharp.State)) (K K₀ : List (ContITree Eff R)) : IProp GF :=
  iprop(□ ProgFnSpecs γt st E prog fnEnv -∗
    ∀ (i : Nat) (hi : i < S₀.length) (hk : i < K₀.length)
      (ρ : SemEnv Eff) (Φ_panic : IProp GF) (Ψ : R → IProp GF),
      ⌜(S₀[i]'hi).1 ≠ .panic ∧ ReorgWF (S₀[i]'hi).2 ρ⌝ -∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext (S₀[i]'hi).2 ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic ((K₀[i]'hk) ρ) Ψ -∗
      match (S₀[i]'hi).1 with
      | .unit => LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s₁)) st E
          (fun w => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ w)
      | _ => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ (outcomeToRtVal (S₀[i]'hi).1))

def LoopContGoal {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} (prog : Prog) (fnEnv : FnEnv Eff)
    (env : PL.Iris.VarEnv) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_sym_ext : SymCtx)
    (S_body : List (Outcome × LLBCSharp.State)) (s : Stmt)
    (S : List (Outcome × LLBCSharp.State)) (K K_exit : List (ContITree Eff R)) : IProp GF :=
  iprop(□ ProgFnSpecs γt st E prog fnEnv -∗
    ∀ (i : Nat) (hi : i < S_body.length) (hk : i < K_exit.length)
      (ρ : SemEnv Eff) (Φ_panic : IProp GF) (Ψ : R → IProp GF),
      ⌜(S_body[i]'hi).1 ≠ .unit ∧ (S_body[i]'hi).1 ≠ .panic ∧ ReorgWF (S_body[i]'hi).2 ρ⌝ -∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext (S_body[i]'hi).2 ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic ((K_exit[i]'hk) ρ) Ψ -∗
      match (S_body[i]'hi).1 with
      | .brk 0 => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ .unit
      | .brk (j + 1) => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ (.eff (.brk j))
      | .cont 0 => LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.loop (ofSymbolicStmt s))) st E
          (fun w => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ w)
      | .cont (j + 1) => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ (.eff (.cont j))
      | .ret => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ (.eff .ret)
      | .unit => iprop(False)
      | .panic => iprop(False))

end StmtSoundDefs

section StmtSoundCases

private theorem BranchPost.mono_append_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S₁ S₂ : List (Outcome × LLBCSharp.State)} {K₁ K₂ : List (ContITree Eff R)}
    {Φ_panic : IProp GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) γt E bMap qTargets L_ext S_ext S_sym_ext S₁ K₁ Φ_panic Ψ w ⊢
      BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext (S₁ ++ S₂) (K₁ ++ K₂) Φ_panic Ψ w := by
  unfold BranchPost
  iintro (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk, %ρ', ⟨%hw, %hne, %hwf⟩, Hfr, Hwp⟩)
  · ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · iright
    have hi' : i < (S₁ ++ S₂).length := by simp only [List.length_append]; omega
    have hk' : i < (K₁ ++ K₂).length := by simp only [List.length_append]; omega
    iexists i, hi', hk', ρ'
    simp only [List.getElem_append_left hi, List.getElem_append_left hk]
    isplitl []; · ipureintro; exact ⟨hw, hne, hwf⟩
    · iframe Hfr Hwp

private theorem BranchPost.mono_append_right {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S₁ S₂ : List (Outcome × LLBCSharp.State)} {K₁ K₂ : List (ContITree Eff R)}
    (hlen : S₁.length = K₁.length)
    {Φ_panic : IProp GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) γt E bMap qTargets L_ext S_ext S_sym_ext S₂ K₂ Φ_panic Ψ w ⊢
      BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext (S₁ ++ S₂) (K₁ ++ K₂) Φ_panic Ψ w := by
  unfold BranchPost
  iintro (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk, %ρ', ⟨%hw, %hne, %hwf⟩, Hfr, Hwp⟩)
  · ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · iright
    have hi' : S₁.length + i < (S₁ ++ S₂).length := by simp only [List.length_append]; omega
    have hk' : S₁.length + i < (K₁ ++ K₂).length := by simp only [List.length_append]; omega
    iexists (S₁.length + i), hi', hk', ρ'
    have h1 : (S₁ ++ S₂)[S₁.length + i]'hi' = S₂[i]'hi := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; congr 1; omega
    have h2 : (K₁ ++ K₂)[S₁.length + i]'hk' = K₂[i]'hk := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    rw [h1, h2]
    isplitl []; · ipureintro; exact ⟨hw, hne, hwf⟩
    · iframe Hfr Hwp

private theorem BranchPost.mono_cons {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r : Outcome} {Ω : LLBCSharp.State} {S : List (Outcome × LLBCSharp.State)}
    {k : ContITree Eff R} {K : List (ContITree Eff R)}
    {Φ_panic : IProp GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ w ⊢
      BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext ((r, Ω) :: S) (k :: K) Φ_panic Ψ w :=
  BranchPost.mono_append_right (S₁ := [(r, Ω)]) (K₁ := [k]) rfl

private theorem BranchPost.to_or {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {S : List (Outcome × LLBCSharp.State)} {K : List (ContITree Eff R)}
    {Φ_panic : IProp GF} {Ψ : R → IProp GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ w ⊢
      (⌜w = .eff .panic⌝ ∗ Φ_panic) ∨
        ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length) (ρ' : SemEnv Eff),
          ⌜w = outcomeToRtVal (S[i]'hi).1 ∧ (S[i]'hi).1 ≠ .panic ∧ ReorgWF (S[i]'hi).2 ρ'⌝ ∗
          OwnStateFrameAt γt E bMap qTargets L_ext S_ext (S[i]'hi).2 ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith E Φ_panic ((K[i]'hk) ρ') Ψ := by
  unfold BranchPost; exact .rfl

private theorem case_reorg {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω₁ : LLBCSharp.State} {s : Stmt} {S : List (Outcome × LLBCSharp.State)}
    {K : List (ContITree Eff R)} {k₀ k₁ : ContITree Eff R}
    (hreorg : ReorgITree Ω₀ Ω₁ k₁ k₀) (hnn : hreorg.IsNonNested)
    (ih : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₁ s S K k₁) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀ s S K k₀ := by
  unfold StmtGoal
  unfold StmtGoal at ih
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  iapply LLBC.Iris.LUpd_lwp
  imod (reorgITreeM_sound hsub hwf hnn) $$ Hfr Hwp with ⟨%ρ', %hwf', Hfr', Hwp'⟩
  iapply LLBC.Iris.LUpd_intro
  iapply ih $$ HAll %ρ' %Φ_panic %Ψ %hwf' Hfr' Hwp'

private theorem case_skip {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : LLBCSharp.State) (k : ContITree Eff R) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω .skip [(.unit, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.ltwp_to_lwp
  iapply stmt_skip_sound
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_ret {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : LLBCSharp.State) (k : ContITree Eff R) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω .ret [(.ret, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.lwp_ret
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_panic {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : LLBCSharp.State) (k : ContITree Eff R) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω .panic [(.panic, Ω)] [k] (fun _ => LeanDev.ITree.ITree.panic) := by
  unfold StmtGoal
  iintro _ %ρ %Φ_panic %Ψ _ _ Hwp
  dsimp only [ofSymbolicStmt]
  dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [LeanDev.ITree.Iris.wpWith_panic]
  imod Hwp
  iapply LLBC.Iris.lwp_panic
  unfold BranchPost; ileft
  isplitl []; · ipureintro; rfl
  · iexact Hwp

private theorem case_brk {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : LLBCSharp.State) (i : Nat) (k : ContITree Eff R) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.brk i) [(.brk i, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.lwp_brk
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_cont {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (Ω : LLBCSharp.State) (i : Nat) (k : ContITree Eff R) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.cont i) [(.cont i, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.lwp_cont
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_join {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {P_rel : ∀ {R : Type} {Ω_l Ω_r : LLBCSharp.State} {k_r k_l : ContITree Eff R},
      StateRelITree Ω_l Ω_r k_r k_l → Prop}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hStateRel : StateRelSoundProp GF Eff P_rel)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {s : Stmt} {S₀ S : List (Outcome × LLBCSharp.State)}
    {K₀ K : List (ContITree Eff R)} {e : ContITree Eff R}
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧
      ∃ (hsr : StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))),
        P_rel hsr)
    (ih : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S₀ K₀ e) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e := by
  unfold StmtGoal at ih ⊢
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  iapply LLBC.Iris.lwp_LUpd
  ihave Hw := ih $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hw
  unfold BranchPost
  iintro %w (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', ⟨%hw, %hne, %hwf'⟩, Hfr', Hwp'⟩)
  · iapply LLBC.Iris.LUpd_intro; ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · obtain ⟨j, hj, heq_r, hsr, hsr_nn⟩ := hjoin i hi
    imod (hStateRel hsub hsr hsr_nn hwf') $$ Hfr' Hwp' with ⟨%ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
    iapply LLBC.Iris.LUpd_intro; iright
    iexists j, hj, (by omega), ρ₁
    isplitl []; · ipureintro; exact ⟨by rw [hw, heq_r], by rw [← heq_r]; exact hne, hwf₁⟩
    · iframe Hfr₁ Hwp₁

private theorem case_postReorg {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {s : Stmt} {S₀ S : List (Outcome × LLBCSharp.State)}
    {K₀ K : List (ContITree Eff R)} {e : ContITree Eff R}
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧
      ∃ (hre : ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))),
        hre.IsNonNested)
    (ih : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S₀ K₀ e) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e := by
  unfold StmtGoal at ih ⊢
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  iapply LLBC.Iris.lwp_LUpd
  ihave Hw := ih $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hw
  unfold BranchPost
  iintro %w (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', ⟨%hw, %hne, %hwf'⟩, Hfr', Hwp'⟩)
  · iapply LLBC.Iris.LUpd_intro; ileft; isplitl []; · ipureintro; exact hw
    · iexact HΨ
  · obtain ⟨j, hj, heq_r, hre, hnn⟩ := hreorg i hi
    imod (reorgITreeM_sound hsub hwf' hnn) $$ Hfr' Hwp' with ⟨%ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
    iapply LLBC.Iris.LUpd_intro; iright
    iexists j, hj, (by omega), ρ₁
    isplitl []; · ipureintro; exact ⟨by rw [hw, heq_r], by rw [← heq_r]; exact hne, hwf₁⟩
    · iframe Hfr₁ Hwp₁

private theorem case_congr {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {s : Stmt} {S : List (Outcome × LLBCSharp.State)}
    {K : List (ContITree Eff R)} {k k' : ContITree Eff R}
    (heq : ∀ ρ, k' ρ = k ρ)
    (ih : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K k) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K k' := by
  unfold StmtGoal at ih ⊢
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  rw [heq ρ]
  iapply ih $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp

private theorem case_seq {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × LLBCSharp.State)}
    {K₀ K : List (ContITree Eff R)} {k₀ : ContITree Eff R}
    (ih₀ : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s₀ S₀ K₀ k₀)
    (ih_c : ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.seq s₀ s₁) S K k₀ := by
  unfold StmtGoal at ih₀ ⊢; unfold ContGoal at ih_c
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.lwp_seq
  iapply LLBC.Iris.lwp_fupd
  ihave Hw := ih₀ $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hw
  iintro %w Hbr
  icases BranchPost.to_or $$ Hbr with
    (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', ⟨%hw, %hne, %hwf'⟩, Hfr', Hwp'⟩)
  · subst hw; imodintro; iintro !>; unfold BranchPost; ileft
    isplitl []; · ipureintro; rfl
    · iexact HΨ
  · ihave Hpure_sub : ⌜(S₀[i]'hi).1 ≠ .panic ∧ ReorgWF (S₀[i]'hi).2 ρ'⌝ $$ []
    · ipureintro; exact ⟨hne, hwf'⟩
    ihave Hc := ih_c $$ HAll %i %hi %hk₀ %ρ' %Φ_panic %Ψ Hpure_sub Hfr' Hwp'
    cases hr : (S₀[i]'hi).1
    · rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]
      imodintro; iintro !>; iexact Hc
    · rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]
      imodintro; iintro !>; iexact Hc
    · exact absurd hr hne
    all_goals
      rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]
      imodintro; iintro !>; iexact Hc

private theorem case_cont_nil {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (s₁ : Stmt) :
    ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext [] s₁ [] [] [] := by
  unfold ContGoal; iintro _ %i %hi; cases hi

private theorem case_cont_consUnit {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {rest S₁ S_rest : List (Outcome × LLBCSharp.State)}
    {s₁ : Stmt} {K₁ K_rest K₀_rest : List (ContITree Eff R)} {k_unit : ContITree Eff R}
    (heval₁ : SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k_unit)
    (ih₁ : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s₁ S₁ K₁ k_unit)
    (ih_r : ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s₁ S_rest K_rest K₀_rest) :
    ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((.unit, Ω) :: rest) s₁
        (S₁ ++ S_rest) (K₁ ++ K_rest) (k_unit :: K₀_rest) := by
  unfold ContGoal at ih_r ⊢; unfold StmtGoal at ih₁
  iintro #HAll %i %hi %hk %ρ %Φ_panic %Ψ ⟨%hne, %hwf⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne hwf ⊢
    ihave H1 := ih₁ $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
    iapply LLBC.Iris.lwp_wand $$ H1
    iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K₀_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne hwf ⊢
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne, hwf⟩
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %Φ_panic %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1
    · iapply LLBC.Iris.lwp_wand $$ Hr
      iintro %w Hbr; iapply (BranchPost.mono_append_right heval₁.length_eq); iexact Hbr
    · iapply (BranchPost.mono_append_right heval₁.length_eq); iexact Hr
    · exact absurd hr hne
    all_goals
      iapply (BranchPost.mono_append_right heval₁.length_eq); iexact Hr

private theorem case_cont_consNonUnit {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r : Outcome} {Ω : LLBCSharp.State}
    {rest S_rest : List (Outcome × LLBCSharp.State)} {s₁ : Stmt}
    {K_rest K₀_rest : List (ContITree Eff R)} {k : ContITree Eff R} (hr_ne : r ≠ .unit)
    (ih_r : ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s₁ S_rest K_rest K₀_rest) :
    ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((r, Ω) :: rest) s₁
        ((r, Ω) :: S_rest) (k :: K_rest) (k :: K₀_rest) := by
  unfold ContGoal at ih_r ⊢
  iintro #HAll %i %hi %hk %ρ %Φ_panic %Ψ ⟨%hne, %hwf⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne hwf ⊢
    cases r
    · exact absurd rfl hr_ne
    all_goals
      dsimp only []
      unfold BranchPost; iright
      iexists 0, (by simp), (by simp), ρ
      dsimp only [List.getElem_cons_zero]
      isplitl []; · ipureintro; exact ⟨rfl, hne, hwf⟩
      · iframe Hfr Hwp
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K₀_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne hwf ⊢
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne, hwf⟩
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %Φ_panic %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1
    · iapply LLBC.Iris.lwp_wand $$ Hr
      iintro %w Hbr; iapply BranchPost.mono_cons; iexact Hbr
    · dsimp only; iapply BranchPost.mono_cons; iexact Hr
    · exact absurd hr hne
    all_goals
      dsimp only; iapply BranchPost.mono_cons; iexact Hr

private theorem loopCont_ne_unit {Eff : LeanDev.ITree.Effect} {R : Type}
    {prog : Prog} {fnEnv : FnEnv Eff}
    {S_body : List (Outcome × LLBCSharp.State)} {s : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K K_exit : List (ContITree Eff R)}
    (h : SymEvalLoopContITree prog fnEnv S_body s S K K_exit) :
    ∀ (i : Nat) (hi : i < S_body.length), (S_body[i]'hi).1 ≠ .unit :=
  match h with
  | .nil _ => fun _ hi => by cases hi
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueInner _ hrest
  | .consContinueOuter hrest | .consPanic hrest | .consReturn hrest => fun i hi =>
    match i with
    | 0 => fun heq => by cases heq
    | i' + 1 => loopCont_ne_unit hrest i' (Nat.lt_of_succ_lt_succ hi)

private theorem case_loop {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {s : Stmt} {S_body S : List (Outcome × LLBCSharp.State)}
    {K_body K : List (ContITree Eff R)} {k_body : ContITree Eff R}
    (hcont : SymEvalLoopContITree prog fnEnv S_body s S K K_body)
    (ih_b : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S_body K_body k_body)
    (ih_c : ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_body) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.loop s) S K k_body := by
  unfold StmtGoal at ih_b ⊢; unfold LoopContGoal at ih_c
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.lwp_loop
  iapply LLBC.Iris.lwp_fupd
  ihave Hb := ih_b $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  iapply LLBC.Iris.lwp_wand $$ Hb
  iintro %w Hbr
  icases BranchPost.to_or $$ Hbr with
    (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk_b, %ρ', ⟨%hw, %hne_p, %hwf'⟩, Hfr', Hwp'⟩)
  · subst hw; imodintro; iintro !>; unfold BranchPost; ileft
    isplitl []; · ipureintro; rfl
    · iexact HΨ
  · have hne_u : (S_body[i]'hi).1 ≠ .unit := loopCont_ne_unit hcont i hi
    ihave Hpure_sub : ⌜(S_body[i]'hi).1 ≠ .unit ∧ (S_body[i]'hi).1 ≠ .panic ∧
        ReorgWF (S_body[i]'hi).2 ρ'⌝ $$ []
    · ipureintro; exact ⟨hne_u, hne_p, hwf'⟩
    ihave Hc := ih_c $$ HAll %i %hi %hk_b %ρ' %Φ_panic %Ψ Hpure_sub Hfr' Hwp'
    cases hr : (S_body[i]'hi).1 with
    | unit => exact absurd hr hne_u
    | panic => exact absurd hr hne_p
    | ret =>
      rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]
      imodintro; iintro !>; iexact Hc
    | brk j =>
      cases j <;> (rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]; imodintro; iintro !>; iexact Hc)
    | cont j =>
      cases j <;> (rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]; imodintro; iintro !>; iexact Hc)

private theorem case_loopCont_nil {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (s : Stmt) :
    ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext [] s [] [] [] := by
  unfold LoopContGoal; iintro _ %i %hi; cases hi

private theorem case_loopCont_cons_single {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {r_in r_out : Outcome} {Ω : LLBCSharp.State}
    {rest S_rest : List (Outcome × LLBCSharp.State)} {s : Stmt}
    {K_rest K_exit_rest : List (ContITree Eff R)} {k : ContITree Eff R}
    (ih_r : ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s S_rest K_rest K_exit_rest)
    (hhead : r_in ≠ .unit → r_in ≠ .panic →
      (match r_in with
        | .brk 0 => outcomeToRtVal r_out = .unit
        | .brk (j + 1) => outcomeToRtVal r_out = .eff (.brk j)
        | .cont (j + 1) => outcomeToRtVal r_out = .eff (.cont j)
        | .ret => outcomeToRtVal r_out = .eff .ret
        | _ => False) ∧ r_out ≠ .panic) :
    ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((r_in, Ω) :: rest) s
        ((r_out, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest) := by
  unfold LoopContGoal at ih_r ⊢
  iintro #HAll %i %hi %hk %ρ %Φ_panic %Ψ ⟨%hne_u, %hne_p, %hwf⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne_u hne_p hwf ⊢
    obtain ⟨hm, hno⟩ := hhead hne_u hne_p
    cases r_in with
    | unit | panic => exact False.elim hm
    | ret =>
      dsimp only at hm ⊢; rw [← hm]; unfold BranchPost; iright
      iexists 0, (by simp), (by simp), ρ; dsimp only [List.getElem_cons_zero]
      isplitl []; · ipureintro; exact ⟨rfl, hno, hwf⟩
      · iframe Hfr Hwp
    | brk j =>
      cases j
      · dsimp only at hm ⊢; rw [← hm]; unfold BranchPost; iright
        iexists 0, (by simp), (by simp), ρ; dsimp only [List.getElem_cons_zero]
        isplitl []; · ipureintro; exact ⟨rfl, hno, hwf⟩
        · iframe Hfr Hwp
      · dsimp only at hm ⊢; rw [← hm]; unfold BranchPost; iright
        iexists 0, (by simp), (by simp), ρ; dsimp only [List.getElem_cons_zero]
        isplitl []; · ipureintro; exact ⟨rfl, hno, hwf⟩
        · iframe Hfr Hwp
    | cont j =>
      cases j
      · exact False.elim hm
      · dsimp only at hm ⊢; rw [← hm]; unfold BranchPost; iright
        iexists 0, (by simp), (by simp), ρ; dsimp only [List.getElem_cons_zero]
        isplitl []; · ipureintro; exact ⟨rfl, hno, hwf⟩
        · iframe Hfr Hwp
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K_exit_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne_u hne_p hwf ⊢
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .unit ∧ (rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne_u, hne_p, hwf⟩
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %Φ_panic %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit => exact absurd hr hne_u
    | panic => exact absurd hr hne_p
    | ret => dsimp only; iapply BranchPost.mono_cons; iexact Hr
    | brk j => cases j <;> (dsimp only; iapply BranchPost.mono_cons; iexact Hr)
    | cont j =>
      cases j
      · iapply LLBC.Iris.lwp_wand $$ Hr
        iintro %w Hbr; iapply BranchPost.mono_cons; iexact Hbr
      · dsimp only; iapply BranchPost.mono_cons; iexact Hr

private theorem case_loopCont_consContinueInner {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State}
    {rest S_loop S_rest : List (Outcome × LLBCSharp.State)} {s : Stmt}
    {K_loop K_rest K_exit_rest : List (ContITree Eff R)} {k_loop : ContITree Eff R}
    (hloop : SymEvalStmtITree prog fnEnv Ω (.loop s) S_loop K_loop k_loop)
    (ih_l : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.loop s) S_loop K_loop k_loop)
    (ih_r : ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext rest s S_rest K_rest K_exit_rest) :
    ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext ((.cont 0, Ω) :: rest) s
        (S_loop ++ S_rest) (K_loop ++ K_rest) (k_loop :: K_exit_rest) := by
  unfold LoopContGoal at ih_r ⊢; unfold StmtGoal at ih_l
  iintro #HAll %i %hi %hk %ρ %Φ_panic %Ψ ⟨%hne_u, %hne_p, %hwf⟩ Hfr Hwp
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne_u hne_p hwf ⊢
    ihave Hl := ih_l $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
    irevert Hl; dsimp only [ofSymbolicStmt]; iintro Hl
    iapply LLBC.Iris.lwp_wand $$ Hl
    iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K_exit_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne_u hne_p hwf ⊢
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .unit ∧ (rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne_u, hne_p, hwf⟩
    ihave Hr := ih_r $$ HAll %i' %hi' %hk' %ρ %Φ_panic %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit => exact absurd hr hne_u
    | panic => exact absurd hr hne_p
    | ret => dsimp only; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hr
    | brk j => cases j <;> (dsimp only; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hr)
    | cont j =>
      cases j
      · iapply LLBC.Iris.lwp_wand $$ Hr
        iintro %w Hbr; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hbr
      · dsimp only; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hr

private theorem valContainsSym_of_valContainsSymWithTy {v : Val} {σ : SymId}
    {τ : LLBCSharp.Ty} (h : valContainsSymWithTy v σ τ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' τ' | symB σ' τ' =>
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.containsSym, h.1]
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymWithTy, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.elim (fun h₀ => .inl (ih₀ h₀)) (fun h₁ => .inr (ih₁ h₁))
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsSym] using ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [valContainsSymWithTy] at h

private theorem copyValEnv_rho_eq_of_lit {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {S : EnvStateITree Eff} {v : Val} {l : Lit}
    {ρ' : SemEnv Eff} (h : CopyValEnvI m S v (.lit l) ρ') : ρ' = S.ρ := by
  generalize hres : Val.lit l = u at h
  induction h with
  | scalar => rfl
  | sharedLoan _ ih => exact ih hres
  | rawPtr | sharedBorrow | sumLeft | sumRight | pair | sym => cases hres

private theorem evalOpEnv_rho_eq_of_lit {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {S S' : EnvStateITree Eff} {op : Operand}
    {l : Lit} (h : EvalOpEnvI m S op (.lit l) S') : S'.ρ = S.ρ := by
  generalize hres : Val.lit l = u at h
  induction h with
  | const | move => rfl
  | copy _ hc => subst hres; exact copyValEnv_rho_eq_of_lit hc
  | sumLeft | sumRight | pair => cases hres

private theorem val_substSym_lit_containsSym_false {v : Val} {σ σ' : SymId} {l : Lit}
    (hc : v.containsSym σ' = Bool.false) :
    (Val.substSym σ (.lit l) v).containsSym σ' = Bool.false := by
  induction v with
  | sym σ'' τ | symB σ'' τ =>
    simp only [Val.substSym]
    cases hcond : (σ'' == σ && (Val.lit l).sizeof == τ.sizeof) <;> simp_all [Val.containsSym]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substSym, Val.containsSym, Bool.or_eq_false_iff] at hc ⊢
    exact ⟨ih₀ hc.1, ih₁ hc.2⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [Val.substSym, Val.containsSym] at hc ⊢; exact ih hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp only [Val.substSym]; exact hc

private theorem state_freshSym_substSym_lit {Ω : LLBCSharp.State} {σ σ' : SymId} {l : Lit}
    (hfr : Ω.FreshSym σ') : (Ω.substSym σ (.lit l)).FreshSym σ' := by
  intro hc
  rcases hc with ⟨id, u, hg, hcu⟩ | ⟨A, hA, hca⟩
  · simp only [State.substSym, State.get?, Iris.Std.PartialMap.map] at hg
    rw [Iris.Std.LawfulPartialMap.get?_bindAlter] at hg
    cases hget : Iris.Std.get? Ω.env id with
    | none => rw [hget, Option.bind_none] at hg; cases hg
    | some v₀ =>
      rw [hget, Option.bind_some] at hg; cases hg
      have hc0 : v₀.containsSym σ' = false := by
        cases hc_eq : v₀.containsSym σ' with
        | false => rfl
        | true => exact absurd (Or.inl ⟨id, v₀, hget, hc_eq⟩) hfr
      rw [val_substSym_lit_containsSym_false hc0] at hcu; cases hcu
  · simp only [State.substSym, List.mem_map] at hA
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    simp only [RegionAbs.containsSym, RegionAbs.substSym, Bool.or_eq_true] at hca
    rcases hca with hcv | hcp
    · simp only [RegionAbs.containsValsSym, List.any_eq_true, List.mem_map] at hcv
      obtain ⟨_, ⟨v₀, hv₀, rfl⟩, hc⟩ := hcv
      have hc0 : v₀.containsSym σ' = false := by
        cases hc_eq : v₀.containsSym σ' with
        | false => rfl
        | true =>
          exact absurd (Or.inr ⟨A₀, hA₀, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v₀, hv₀, hc_eq⟩⟩) hfr
      rw [val_substSym_lit_containsSym_false hc0] at hc; cases hc
    · exact absurd (Or.inr ⟨A₀, hA₀, by
        simp only [RegionAbs.containsSym, Bool.or_eq_true]
        exact .inr hcp⟩) hfr

/-! ### Pure WF facts for the symbolic `matchSum` through shared reads (from @purewf) -/

/-! ## Copies of private helpers from StmtSound.lean (renamed with `pw_`). -/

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

/-- Generic core: abs-sym typing for `Ω.substSym σ w` under `ρ'`. -/
theorem absSymWT_substSym_core {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ ρ' : SemEnv Eff}
    {σ : SymId} {w : Val} (hwf : ReorgWF Ω ρ)
    (hold : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, ∀ σ' τ', valContainsSymWithTy u σ' τ' = Bool.true →
      ρ'.getVar (.sym σ') = ρ.getVar (.sym σ'))
    (hnew : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, ∀ τ'', valContainsSymWithTy u σ τ'' = Bool.true →
      ∀ σ' τ', valContainsSymWithTy w σ' τ' = Bool.true →
        ∃ hv, ρ'.getVar (.sym σ') = some hv ∧ DataValHasTy hv (eraseTyData τ')) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ w).abs, ∃ u ∈ A.vals, valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, ρ'.getVar (.sym σ') = some hv ∧ DataValHasTy hv (eraseTyData τ') := by
  rintro σ' τ' ⟨A', hA', u', hu', hct⟩
  obtain ⟨A, hA, u, hu, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
  rcases pw_valContainsSymWithTy_substSym hct with hct' | ⟨⟨τ'', hσ⟩, hw⟩
  · rw [hold A hA u hu σ' τ' hct']
    exact hwf.symWT σ' τ' (Or.inr ⟨A, hA, u, hu, hct'⟩)
  · exact hnew A hA u hu τ'' hσ σ' τ' hw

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

theorem absSymWT_substSym_left {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    {σ σ₀ : SymId} {τ₀ τ₁ : Ty} {dv₀ : DataVal}
    (hwf : ReorgWF Ω ρ) (hρ : ρ.getVar (.sym σ) = some (.inl dv₀))
    (hfr : Ω.FreshSym σ₀) (hty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)).abs, ∃ u ∈ A.vals,
        valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, (ρ.setVar (.sym σ₀) dv₀).getVar (.sym σ') = some hv ∧
        DataValHasTy hv (eraseTyData τ') := by
  refine absSymWT_substSym_core hwf (fun A hA u hu σ' τ' hct => ?_) (fun A hA u hu τ'' hσ σ' τ' hw => ?_)
  · rw [SemEnv.getVar_setVar, ite_eq_right (pw_ne_of_abs_contains_fresh hA hu hct hfr)]
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hτ : τ'' = τ₀.sum τ₁ :=
      hty.2 A hA u hu τ'' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hσ)
    subst hτ
    obtain ⟨hv, hlk, htyv⟩ := hwf.symWT σ _ (Or.inr ⟨A, hA, u, hu, hσ⟩)
    rw [hρ] at hlk; cases hlk
    simp only [eraseTyData] at htyv
    cases htyv with
    | inl h => exact ⟨dv₀, by simp [SemEnv.getVar, SemEnv.setVar], h⟩

theorem absSymWT_substSym_right {Eff : LeanDev.ITree.Effect} {Ω : State} {ρ : SemEnv Eff}
    {σ σ₁ : SymId} {τ₀ τ₁ : Ty} {dv₁ : DataVal}
    (hwf : ReorgWF Ω ρ) (hρ : ρ.getVar (.sym σ) = some (.inr dv₁))
    (hfr : Ω.FreshSym σ₁) (hty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)).abs, ∃ u ∈ A.vals,
        valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, (ρ.setVar (.sym σ₁) dv₁).getVar (.sym σ') = some hv ∧
        DataValHasTy hv (eraseTyData τ') := by
  refine absSymWT_substSym_core hwf (fun A hA u hu σ' τ' hct => ?_) (fun A hA u hu τ'' hσ σ' τ' hw => ?_)
  · rw [SemEnv.getVar_setVar, ite_eq_right (pw_ne_of_abs_contains_fresh hA hu hct hfr)]
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hτ : τ'' = τ₀.sum τ₁ :=
      hty.2 A hA u hu τ'' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hσ)
    subst hτ
    obtain ⟨hv, hlk, htyv⟩ := hwf.symWT σ _ (Or.inr ⟨A, hA, u, hu, hσ⟩)
    rw [hρ] at hlk; cases hlk
    simp only [eraseTyData] at htyv
    cases htyv with
    | inr h => exact ⟨dv₁, by simp [SemEnv.getVar, SemEnv.setVar], h⟩

private theorem pw_valContainsSymB_false_of_isPlainVal {w : Val} (hpl : w.isPlainVal = Bool.true)
    (σ : SymId) : valContainsSymB σ w = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hpl; exact ih hpl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [valContainsSymB, ih₀ hpl.1, ih₁ hpl.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hpl

private theorem pw_valContainsSymBWithTy_false_of_isPlainVal {w : Val} (hpl : w.isPlainVal = Bool.true)
    (σ : SymId) (τ : Ty) : valContainsSymBWithTy w σ τ = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hpl; exact ih hpl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [valContainsSymBWithTy, ih₀ hpl.1, ih₁ hpl.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hpl

private theorem pw_valContainsAnySymWithTy_false_of_isPlainVal_eq_false {w : Val} (σ : SymId) (τ : Ty)
    (hw : ∀ σ' τ', valContainsAnySymWithTy w σ' τ' = Bool.false) : valContainsSymBWithTy w σ τ = Bool.false := by
  cases h : valContainsSymBWithTy w σ τ
  · rfl
  · have := valContainsAnySymWithTy_of_valContainsSymBWithTy h
    rw [hw σ τ] at this; cases this

private theorem pw_valContainsSymB_substSym_plain {v w : Val} {σ σ' : SymId}
    (hpl : w.isPlainVal = Bool.true) (h : valContainsSymB σ' (Val.substSym σ w v) = Bool.true) :
    valContainsSymB σ' v = Bool.true := by
  induction v with
  | sym _ _ | symB _ _ =>
    simp only [Val.substSym] at h; split at h
    · rw [pw_valContainsSymB_false_of_isPlainVal hpl] at h; cases h
    · exact h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.substSym, valContainsSymB, Bool.or_eq_true] at h ⊢; exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.substSym, valContainsSymB] at h

private theorem pw_valContainsSymBWithTy_substSym_plain {v w : Val} {σ σ' : SymId} {τ' : Ty}
    (hpl : w.isPlainVal = Bool.true) (hno : valContainsSymB σ v = Bool.false) :
    valContainsSymBWithTy (Val.substSym σ w v) σ' τ' = valContainsSymBWithTy v σ' τ' := by
  induction v with
  | sym _ _ =>
    simp only [Val.substSym]; split
    · exact pw_valContainsSymBWithTy_false_of_isPlainVal hpl σ' τ'
    · rfl
  | symB σ₀ _ =>
    have hne : σ₀ ≠ σ := fun e => by subst e; simp [valContainsSymB] at hno
    simp [Val.substSym, beq_false_of_ne hne]
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymB, Bool.or_eq_false_iff] at hno
    simp [Val.substSym, valContainsSymBWithTy, ih₀ hno.1, ih₁ hno.2]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hno
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem pw_valContainsAnySymWithTy_substSym {v w : Val} {σ σ' : SymId} {τ' : Ty}
    (h : valContainsAnySymWithTy (Val.substSym σ w v) σ' τ' = Bool.true) :
    valContainsAnySymWithTy v σ' τ' = Bool.true ∨ valContainsAnySymWithTy w σ' τ' = Bool.true := by
  induction v with
  | sym _ _ | symB _ _ =>
    simp only [Val.substSym] at h; split at h
    · exact .inr h
    · exact .inl h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.substSym, valContainsAnySymWithTy, Bool.or_eq_true] at h ⊢
    rcases h with h₀ | h₁
    · exact (ih₀ h₀).imp_left .inl
    · exact (ih₁ h₁).imp_left .inr
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.substSym, valContainsAnySymWithTy] at h

private theorem pw_activeSlots_of_isPlainVal {w : Val} (hpl : w.isPlainVal = Bool.true) :
    w.activeLoansMutData = [] ∧ w.activeBorrowsMutData = [] := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih hpl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    have a := ih₀ hpl.1; have b := ih₁ hpl.2
    simp [Val.activeLoansMutData, Val.activeBorrowsMutData, a.1, a.2, b.1, b.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hpl

private theorem pw_activeSlots_substSym_plain {v w : Val} {σ : SymId} (hpl : w.isPlainVal = Bool.true)
    (hty : ValHasSymTy σ w.ty v) :
    (Val.substSym σ w v).activeLoansMutData = v.activeLoansMutData ∧
    (Val.substSym σ w v).activeBorrowsMutData = v.activeBorrowsMutData := by
  have hw := pw_activeSlots_of_isPlainVal hpl
  induction v with
  | sym _ _ | symB _ _ =>
    simp only [Val.substSym]; split
    · exact hw
    · exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    have ih' := ih (fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm))
    simp [Val.substSym, Val.activeLoansMutData, Val.activeBorrowsMutData, ih'.1, ih'.2]
  | borrowMut _ v₀ ih =>
    have hty₀ : ValHasSymTy σ w.ty v₀ := fun τ' hm => hty τ' (by simpa [valAllSymTys] using hm)
    have ih' := ih hty₀
    have hteq := Val.ty_eq_of_substSym hty₀
    simp [Val.substSym, Val.activeLoansMutData, Val.activeBorrowsMutData, ih'.1, hteq]
  | pair _ _ ih₀ ih₁ =>
    have ih₀' := ih₀ (fun τ' hm => hty τ' (by simp [valAllSymTys, hm]))
    have ih₁' := ih₁ (fun τ' hm => hty τ' (by simp [valAllSymTys, hm]))
    simp [Val.substSym, Val.activeLoansMutData, Val.activeBorrowsMutData, ih₀'.1, ih₀'.2, ih₁'.1, ih₁'.2]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨rfl, rfl⟩

private theorem pw_stateProjWF_of_substSym_plain {Ω : State} {σ : SymId} {w : Val}
    (hproj : StateProjWF Ω) (hpl : w.isPlainVal = Bool.true) (hnsb : σ ∉ stateValSymBs Ω)
    (hty_abs : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, ValHasSymTy σ w.ty u)
    (hw_fr : ∀ σ' τ', valContainsAnySymWithTy w σ' τ' = Bool.true → Ω.FreshSym σ') :
    StateProjWF (Ω.substSym σ w) := by
  refine StateProjWF.of_projs_preserved hproj ?_ ?_ ?_ ?_ ?_ ?_
  · simp [State.substSym, RegionAbs.substSym, List.map_map, Function.comp_def]
  · intro A' hA'
    simp only [State.substSym, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hls : ∀ vs : List Val, (∀ u ∈ vs, ValHasSymTy σ w.ty u) →
        (vs.map (Val.substSym σ w)).flatMap Val.activeLoansMutData = vs.flatMap Val.activeLoansMutData := by
      intro vs hvs
      induction vs with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons, List.flatMap_cons,
          (pw_activeSlots_substSym_plain hpl (hvs u (.head _))).1,
          ih (fun v hv => hvs v (.tail _ hv))]
    have hin : (A.substSym σ w).inSlotData = A.inSlotData := by
      simp only [RegionAbs.inSlotData, RegionAbs.substSym, RegionAbs.loansMutData, RegionAbs.projLoansData,
        hls A.vals (hty_abs A hA)]
    rw [hin]; exact hproj.inSlotNodup A hA
  · intro A' hA'
    simp only [State.substSym, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    have hbs : ∀ vs : List Val, (∀ u ∈ vs, ValHasSymTy σ w.ty u) →
        (vs.map (Val.substSym σ w)).flatMap Val.activeBorrowsMutData = vs.flatMap Val.activeBorrowsMutData := by
      intro vs hvs
      induction vs with
      | nil => rfl
      | cons u us ih =>
        simp only [List.map_cons, List.flatMap_cons,
          (pw_activeSlots_substSym_plain hpl (hvs u (.head _))).2,
          ih (fun v hv => hvs v (.tail _ hv))]
    have hout : (A.substSym σ w).outSlotData = A.outSlotData := by
      simp only [RegionAbs.outSlotData, RegionAbs.substSym, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        hbs A.vals (hty_abs A hA)]
    rw [hout]; exact hproj.outSlotNodup A hA
  · intro σ' hm
    rcases mem_stateValSymBs_iff.mp hm with ⟨id, u, hg, hc⟩ | ⟨A', hA', u, hu, hc⟩
    · rw [State.substSym_apply] at hg
      cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v =>
        rw [hget] at hg; cases hg
        exact mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hget, pw_valContainsSymB_substSym_plain hpl hc⟩)
    · simp only [State.substSym, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      simp only [RegionAbs.substSym, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      exact mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, v, hv, pw_valContainsSymB_substSym_plain hpl hc⟩)
  · intro σ' τ' hc
    rcases hc with ⟨id, u, hg, hct⟩ | ⟨A', hA', u, hu, hct⟩
    · rw [State.substSym_apply] at hg
      cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v =>
        rw [hget] at hg; cases hg
        rcases pw_valContainsAnySymWithTy_substSym hct with hv | hw
        · exact .inl (.inl ⟨id, v, hget, hv⟩)
        · exact .inr fun A hA ℓ τ'' hkp =>
            (hw_fr σ' τ' hw) (.inr ⟨A, hA, by simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ σ' τ'', hkp, rfl⟩⟩)
    · simp only [State.substSym, List.mem_map] at hA'
      obtain ⟨A, hA, rfl⟩ := hA'
      simp only [RegionAbs.substSym, List.mem_map] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      rcases pw_valContainsAnySymWithTy_substSym hct with hv' | hw
      · exact .inl (.inr ⟨A, hA, v, hv, hv'⟩)
      · exact .inr fun B hB ℓ τ'' hkp =>
          (hw_fr σ' τ' hw) (.inr ⟨B, hB, by simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ σ' τ'', hkp, rfl⟩⟩)
  · intro σ' τ'; constructor
    · rintro (⟨id, u, hg, hct⟩ | ⟨A', hA', u, hu, hct⟩)
      · rw [State.substSym_apply] at hg
        cases hget : Ω id with
        | none => rw [hget] at hg; cases hg
        | some v =>
          rw [hget] at hg; cases hg
          have hno : valContainsSymB σ v = Bool.false := by
            cases hc : valContainsSymB σ v
            · rfl
            · exact absurd (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hget, hc⟩)) hnsb
          rw [pw_valContainsSymBWithTy_substSym_plain hpl hno] at hct
          exact .inl ⟨id, v, hget, hct⟩
      · simp only [State.substSym, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'
        simp only [RegionAbs.substSym, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        have hno : valContainsSymB σ v = Bool.false := by
          cases hc : valContainsSymB σ v
          · rfl
          · exact absurd (mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, v, hv, hc⟩)) hnsb
        rw [pw_valContainsSymBWithTy_substSym_plain hpl hno] at hct
        exact .inr ⟨A, hA, v, hv, hct⟩
    · rintro (⟨id, v, hg, hct⟩ | ⟨A, hA, v, hv, hct⟩)
      · have hno : valContainsSymB σ v = Bool.false := by
          cases hc : valContainsSymB σ v
          · rfl
          · exact absurd (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hc⟩)) hnsb
        exact .inl ⟨id, Val.substSym σ w v, by rw [State.substSym_apply, hg]; rfl,
          by rw [pw_valContainsSymBWithTy_substSym_plain hpl hno]; exact hct⟩
      · have hno : valContainsSymB σ v = Bool.false := by
          cases hc : valContainsSymB σ v
          · rfl
          · exact absurd (mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, v, hv, hc⟩)) hnsb
        exact .inr ⟨A.substSym σ w, by simp only [State.substSym, List.mem_map]; exact ⟨A, hA, rfl⟩,
          Val.substSym σ w v, by simp only [RegionAbs.substSym, List.mem_map]; exact ⟨v, hv, rfl⟩,
          by rw [pw_valContainsSymBWithTy_substSym_plain hpl hno]; exact hct⟩

private def pw_countSymBTy (σ : SymId) (τ : Ty) : Val → Nat
  | .symB σ' τ' => if σ' == σ && τ' == τ then 1 else 0
  | .pair a b => pw_countSymBTy σ τ a + pw_countSymBTy σ τ b
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => pw_countSymBTy σ τ v
  | _ => 0

private theorem pw_valContainsSymBWithTy_iff_pos (σ : SymId) (τ : Ty) (v : Val) :
    valContainsSymBWithTy v σ τ = Bool.true ↔ 1 ≤ pw_countSymBTy σ τ v := by
  induction v with
  | symB σ' τ' =>
    simp only [valContainsSymBWithTy, pw_countSymBTy]; split <;> simp [*]
  | pair a b ih₀ ih₁ =>
    simp only [valContainsSymBWithTy, Bool.or_eq_true, pw_countSymBTy]
    constructor
    · rintro (h | h)
      · have := ih₀.mp h; omega
      · have := ih₁.mp h; omega
    · intro h
      rcases (show 1 ≤ pw_countSymBTy σ τ a ∨ 1 ≤ pw_countSymBTy σ τ b by omega) with h₀ | h₁
      · exact .inl (ih₀.mpr h₀)
      · exact .inr (ih₁.mpr h₁)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy, pw_countSymBTy]

private theorem pw_valUpdate_countSymBTy_add {v : Val} {vh : ValHole} :
    ∀ {u w v' : Val}, v.lookup vh = some u → v.update vh w = some v' →
      ∀ σ τ, pw_countSymBTy σ τ v' + pw_countSymBTy σ τ u = pw_countSymBTy σ τ v + pw_countSymBTy σ τ w := by
  induction vh with
  | here =>
    intro u w v' hl hupd σ τ
    simp only [Val.lookup, Option.some.injEq] at hl
    simp only [Val.update, Option.some.injEq] at hupd
    subst hl hupd; omega
  | step vh δ ih =>
    intro u w v' hl hupd σ τ
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hupd <;>
      cases hp : v.lookup vh with
      | none => rw [hp] at hl; cases hl
      | some par =>
        rw [hp] at hl hupd
        cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hl <;> try contradiction
        all_goals
          subst hl
          have hih := ih hp hupd σ τ
          simp only [pw_countSymBTy] at hih ⊢
          omega

private theorem pw_valUpdate_symBWithTy_iff {v : Val} {vh : ValHole}
    {u w v' : Val} (hl : v.lookup vh = some u) (hupd : v.update vh w = some v')
    (σ : SymId) (τ : Ty) :
    (valContainsSymBWithTy v' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true) ↔
      (valContainsSymBWithTy v σ τ = Bool.true ∨ valContainsSymBWithTy w σ τ = Bool.true) := by
  have hadd := pw_valUpdate_countSymBTy_add hl hupd σ τ
  simp only [pw_valContainsSymBWithTy_iff_pos]; omega

private theorem pw_stateUpdate_symBWithTy_iff {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (hnotAbs : h.insideAbs = Bool.false)
    (σ : SymId) (τ : Ty) :
    (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy u σ τ = Bool.true) ↔
      (stateContainsSymBWithTy Ω σ τ ∨ valContainsSymBWithTy w σ τ = Bool.true) := by
  obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hlook hupd
  subst hΩ'
  have hval := pw_valUpdate_symBWithTy_iff hv_lk hv_upd σ τ
  constructor
  · rintro ((⟨id', u', hg, hcu⟩ | ⟨A, hA, u', hu', hcu⟩) | hu)
    · by_cases heq : id' = id_r
      · subst heq; rw [State.set_self] at hg; cases hg
        rcases hval.mp (.inl hcu) with hvr | hw
        · exact .inl (.inl ⟨id', v_root, hid, hvr⟩)
        · exact .inr hw
      · exact .inl (.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hcu⟩)
    · exact .inl (.inr ⟨A, hA, u', hu', hcu⟩)
    · rcases hval.mp (.inr hu) with hvr | hw
      · exact .inl (.inl ⟨id_r, v_root, hid, hvr⟩)
      · exact .inr hw
  · rintro ((⟨id', u', hg, hcu⟩ | ⟨A, hA, u', hu', hcu⟩) | hw)
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hg; cases hg
        rcases hval.mpr (.inl hcu) with hvr' | hu
        · exact .inl (.inl ⟨id', v_root', State.set_self .., hvr'⟩)
        · exact .inr hu
      · exact .inl (.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hcu⟩)
    · exact .inl (.inr ⟨A, hA, u', hu', hcu⟩)
    · rcases hval.mpr (.inr hw) with hvr' | hu
      · exact .inl (.inl ⟨id_r, v_root', State.set_self .., hvr'⟩)
      · exact .inr hu

private def pw_countSymB (σ : SymId) : Val → Nat
  | .symB σ' _ => if σ == σ' then 1 else 0
  | .pair a b => pw_countSymB σ a + pw_countSymB σ b
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => pw_countSymB σ v
  | _ => 0

private theorem pw_countSymB_le_countSym (σ : SymId) (v : Val) : pw_countSymB σ v ≤ v.countSym σ := by
  induction v with
  | symB σ' _ => simp [pw_countSymB, Val.countSym]
  | pair _ _ ih₀ ih₁ => simp only [pw_countSymB, Val.countSym]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [pw_countSymB, Val.countSym]; exact ih
  | _ => simp [pw_countSymB, Val.countSym]

private theorem pw_valContainsSymB_iff_countSymB_pos (σ : SymId) (v : Val) :
    valContainsSymB σ v = Bool.true ↔ 1 ≤ pw_countSymB σ v := by
  induction v with
  | symB σ' _ => simp only [valContainsSymB, pw_countSymB]; split <;> simp [*]
  | pair a b ih₀ ih₁ =>
    simp only [valContainsSymB, Bool.or_eq_true, pw_countSymB]
    constructor
    · rintro (h | h)
      · have := ih₀.mp h; omega
      · have := ih₁.mp h; omega
    · intro h
      rcases (show 1 ≤ pw_countSymB σ a ∨ 1 ≤ pw_countSymB σ b by omega) with h₀ | h₁
      · exact .inl (ih₀.mpr h₀)
      · exact .inr (ih₁.mpr h₁)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymB, pw_countSymB]

private theorem pw_valLookup_countSym_diff {w_r : Val} {vh : ValHole} {u : Val} {σ : SymId}
    (hlk : w_r.lookup vh = some u) :
    u.countSym σ + pw_countSymB σ w_r ≤ w_r.countSym σ + pw_countSymB σ u := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hlk; subst hlk; exact Nat.le_refl _
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlk <;>
      cases hp : w_r.lookup vh with
      | none => rw [hp] at hlk; cases hlk
      | some par =>
        rw [hp] at hlk
        have hih := ih hp
        cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hlk <;> try contradiction
        all_goals subst hlk
        all_goals simp only [Val.countSym, pw_countSymB] at hih ⊢
        all_goals try exact hih
        all_goals
          rename_i a b
          have := pw_countSymB_le_countSym σ a
          have := pw_countSymB_le_countSym σ b
          omega

private theorem pw_not_mem_stateValSymBs_of_readPlace_sym {Ω : State} {p : Place} {v : Val}
    {σ : SymId} {τ : Ty} (hΩ : PartialStateWF Ω) (hrd : ReadPlace Ω .imm p v)
    (hsym : v.stripLoans = .sym σ τ) : σ ∉ stateValSymBs Ω := by
  cases hrd with | @mk h _ hl _ =>
  have hv_props : ∀ u : Val, u.stripLoans = .sym σ τ → 1 ≤ u.countSym σ ∧ valContainsSymB σ u = Bool.false := by
    intro u hu; induction u with
    | sym σ' τ' =>
      simp only [Val.stripLoans, Val.sym.injEq] at hu; rcases hu with ⟨rfl, rfl⟩
      exact ⟨by simp [Val.countSym], rfl⟩
    | loanShr _ u ih =>
      obtain ⟨h1, h2⟩ := ih hu
      exact ⟨by simp [Val.countSym, h1], by simp [valContainsSymB, h2]⟩
    | _ => simp [Val.stripLoans] at hu
  obtain ⟨hv_cnt, hv_nsb⟩ := hv_props v hsym
  have hv_cbz : pw_countSymB σ v = 0 := by
    cases h0 : pw_countSymB σ v with
    | zero => rfl
    | succ n =>
      have := (pw_valContainsSymB_iff_countSymB_pos σ v).mpr (by omega)
      rw [this] at hv_nsb; cases hv_nsb
  intro hm
  obtain ⟨ha1, ha2, ha3, ha4⟩ := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
  have hroot_le : ∀ w_r : Val, (∃ id, Ω id = some w_r) ∨ (∃ A ∈ Ω.abs, w_r ∈ A.vals) →
      w_r.countSym σ ≤ 1 := by
    rintro w_r (⟨id, hg⟩ | ⟨A, hA, hw⟩)
    · exact ha1 id w_r hg
    · exact Nat.le_trans (pw_le_listSumCnt_of_mem hw) (Nat.le_trans (pw_le_absSumCnt_of_mem hA) ha3)
  have hdiff_state : ∀ (h₀ : Hole) (u₀ : Val), Ω.lookup h₀ = some u₀ →
      1 ≤ u₀.countSym σ → pw_countSymB σ u₀ = 0 → σ ∉ stateValSymBs Ω := by
    intro h₀ u₀ hl₀ hu_pos hu_cbz hm₀
    have hlookup_root : ∀ (h₁ : Hole) (u₁ : Val), Ω.lookup h₁ = some u₁ →
        ∃ w_r, ((∃ id, Ω id = some w_r) ∨ (∃ A ∈ Ω.abs, w_r ∈ A.vals)) ∧
          u₁.countSym σ + pw_countSymB σ w_r ≤ w_r.countSym σ + pw_countSymB σ u₁ := by
      intro h₁ u₁ hl₁
      induction h₁ generalizing u₁ with
      | id i => exact ⟨u₁, .inl ⟨i, hl₁⟩, Nat.le_refl _⟩
      | abs a idx =>
        dsimp only [State.lookup] at hl₁
        cases hf : Ω.findAbs? a with
        | none => rw [hf] at hl₁; cases hl₁
        | some A =>
          rw [hf] at hl₁
          exact ⟨u₁, .inr ⟨A, List.mem_of_find?_eq_some hf, List.mem_of_getElem? hl₁⟩, Nat.le_refl _⟩
      | step h₁' δ ih =>
        cases δ <;> dsimp only [State.lookup] at hl₁ <;>
          cases hp : Ω.lookup h₁' with
          | none => rw [hp] at hl₁; cases hl₁
          | some par =>
            rw [hp] at hl₁
            obtain ⟨w_r, hw_root, hle_p⟩ := ih _ hp
            have hstep : u₁.countSym σ + pw_countSymB σ par ≤ par.countSym σ + pw_countSymB σ u₁ := by
              cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hl₁ <;> try contradiction
              all_goals subst hl₁
              all_goals simp only [Val.countSym, pw_countSymB]
              all_goals try exact Nat.le_refl _
              all_goals
                rename_i a b
                have := pw_countSymB_le_countSym σ a
                have := pw_countSymB_le_countSym σ b
                omega
            exact ⟨w_r, hw_root, by omega⟩
    obtain ⟨w_r₀, hw_r₀, hdiff₀⟩ := hlookup_root h₀ u₀ hl₀
    have hw_r₀_pos : 1 ≤ w_r₀.countSym σ := by have := pw_countSymB_le_countSym σ w_r₀; omega
    have hw_r₀_cbz : valContainsSymB σ w_r₀ = Bool.false := by
      have h1 := hroot_le w_r₀ hw_r₀
      have h2 : pw_countSymB σ w_r₀ = 0 := by omega
      cases hc : valContainsSymB σ w_r₀ with
      | false => rfl
      | true => have := (pw_valContainsSymB_iff_countSymB_pos σ w_r₀).mp hc; omega
    rcases mem_stateValSymBs_iff.mp hm₀ with ⟨id₁, w₁, hg₁, hcb₁⟩ | ⟨A₁, hA₁, w₁, hw₁, hcb₁⟩
    · have hw₁_pos : 1 ≤ w₁.countSym σ :=
        Nat.le_trans (by exact (pw_valContainsSymB_iff_countSymB_pos σ w₁).mp hcb₁) (pw_countSymB_le_countSym σ w₁)
      rcases hw_r₀ with ⟨id₀, hg₀⟩ | ⟨A₀, hA₀, hw₀⟩
      · by_cases heq : id₀ = id₁
        · subst heq; rw [hg₀] at hg₁; cases hg₁; rw [hw_r₀_cbz] at hcb₁; cases hcb₁
        · have := ha2 id₀ id₁ w_r₀ w₁ heq hg₀ hg₁ hw_r₀_pos; omega
      · exact ha4 ⟨⟨id₁, w₁, hg₁, hw₁_pos⟩,
          Nat.le_trans hw_r₀_pos (Nat.le_trans (pw_le_listSumCnt_of_mem hw₀) (pw_le_absSumCnt_of_mem hA₀))⟩
    · have hw₁_pos : 1 ≤ w₁.countSym σ :=
        Nat.le_trans (by exact (pw_valContainsSymB_iff_countSymB_pos σ w₁).mp hcb₁) (pw_countSymB_le_countSym σ w₁)
      rcases hw_r₀ with ⟨id₀, hg₀⟩ | ⟨A₀, hA₀, hw₀⟩
      · exact ha4 ⟨⟨id₀, w_r₀, hg₀, hw_r₀_pos⟩,
          Nat.le_trans hw₁_pos (Nat.le_trans (pw_le_listSumCnt_of_mem hw₁) (pw_le_absSumCnt_of_mem hA₁))⟩
      · have heq := pw_absSumCnt_eq_of_pos ha3 hA₀ hw₀ hA₁ hw₁ hw_r₀_pos hw₁_pos
        subst heq; rw [hw_r₀_cbz] at hcb₁; cases hcb₁
  exact hdiff_state h v hl hv_cnt hv_cbz hm

private theorem pw_valContainsSymB_of_valContainsSymBWithTy {v : Val} {σ : SymId} {τ : Ty}
    (h : valContainsSymBWithTy v σ τ = Bool.true) : valContainsSymB σ v = Bool.true := by
  induction v with
  | symB σ' τ' => simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h; simp [valContainsSymB, h.1]
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymBWithTy, Bool.or_eq_true] at h
    simp only [valContainsSymB, Bool.or_eq_true]; exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymBWithTy] at h

private theorem pw_stateUpdate_mem_valSymBs {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hupd : Ω.update h w = some Ω') (hm : σ ∈ stateValSymBs Ω') :
    σ ∈ stateValSymBs Ω ∨ valContainsSymB σ w = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd; subst hupd
    rcases mem_stateValSymBs_iff.mp hm with ⟨id', v', hg, hc⟩ | ⟨A, hA, v', hv, hc⟩
    · by_cases heq : id' = i
      · subst heq; rw [State.set_self] at hg; cases hg; exact .inr hc
      · exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', v', by simpa [State.set_ne _ _ heq] using hg, hc⟩))
    · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, v', hv, hc⟩))
  | abs absId idx =>
    cases hf : Ω.findAbs? absId with
    | none => simp [State.update, hf] at hupd
    | some A₀ =>
      simp only [State.update, hf] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      have hA₀ := List.mem_of_find?_eq_some hf
      rcases mem_stateValSymBs_iff.mp hm with ⟨id', v', hg, hc⟩ | ⟨A', hA', v', hv', hc⟩
      · exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', v', hg, hc⟩))
      · simp only [State.updateAbsVals, List.mem_map] at hA'
        rcases hA' with ⟨B, hB, rfl⟩
        by_cases hbeq : B.absId == absId
        · simp only [hbeq, ↓reduceIte] at hv'
          rcases List.mem_or_eq_of_mem_set hv' with hv'' | rfl
          · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨A₀, hA₀, v', hv'', hc⟩))
          · exact .inr hc
        · simp only [hbeq] at hv'
          exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, v', hv', hc⟩))
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i u_par hlook_par
      rcases ih hupd hm with hm₀ | hcb
      · exact .inl hm₀
      · simp only [valContainsSymB, Bool.or_eq_true] at hcb
        first
        | exact .inr hcb
        | (rcases hcb with h₀ | h₁
           · exact .inl (mem_stateValSymBs_of_lookup hlook_par (by simp [valContainsSymB, h₀]))
           · exact .inr h₁)
        | (rcases hcb with h₀ | h₁
           · exact .inr h₀
           · exact .inl (mem_stateValSymBs_of_lookup hlook_par (by simp [valContainsSymB, h₁])))

private theorem pw_stateUpdate_containsAnySymWithTy {Ω Ω' : State} {h : Hole} {w : Val}
    {σ : SymId} {τ : Ty} (hupd : Ω.update h w = some Ω')
    (hm : stateContainsAnySymWithTy Ω' σ τ) :
    stateContainsAnySymWithTy Ω σ τ ∨ valContainsAnySymWithTy w σ τ = Bool.true := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd; subst hupd
    rcases hm with ⟨id', v', hg, hc⟩ | ⟨A, hA, v', hv, hc⟩
    · by_cases heq : id' = i
      · subst heq; rw [State.set_self] at hg; cases hg; exact .inr hc
      · exact .inl (.inl ⟨id', v', by simpa [State.set_ne _ _ heq] using hg, hc⟩)
    · exact .inl (.inr ⟨A, hA, v', hv, hc⟩)
  | abs absId idx =>
    cases hf : Ω.findAbs? absId with
    | none => simp [State.update, hf] at hupd
    | some A₀ =>
      simp only [State.update, hf] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      have hA₀ := List.mem_of_find?_eq_some hf
      rcases hm with ⟨id', v', hg, hc⟩ | ⟨A', hA', v', hv', hc⟩
      · exact .inl (.inl ⟨id', v', hg, hc⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hA'
        rcases hA' with ⟨B, hB, rfl⟩
        by_cases hbeq : B.absId == absId
        · simp only [hbeq, ↓reduceIte] at hv'
          rcases List.mem_or_eq_of_mem_set hv' with hv'' | rfl
          · exact .inl (.inr ⟨A₀, hA₀, v', hv'', hc⟩)
          · exact .inr hc
        · simp only [hbeq] at hv'
          exact .inl (.inr ⟨B, hB, v', hv', hc⟩)
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals
      rename_i u_par hlook_par
      rcases ih hupd hm with hm₀ | hcb
      · exact .inl hm₀
      · simp only [valContainsAnySymWithTy, Bool.or_eq_true] at hcb
        first
        | exact .inr hcb
        | (rcases hcb with h₀ | h₁
           · exact .inl (stateContainsAnySymWithTy_of_lookup hlook_par (by simp [valContainsAnySymWithTy, h₀]))
           · exact .inr h₁)
        | (rcases hcb with h₀ | h₁
           · exact .inr h₀
           · exact .inl (stateContainsAnySymWithTy_of_lookup hlook_par (by simp [valContainsAnySymWithTy, h₁])))

private theorem pw_copyVal_proj_props {m : SymMode} {Ω : State} {v v' : Val}
    (hc : CopyVal m Ω v v') :
    (∀ σ, σ ∉ valAllSymBs v') ∧
    (∀ σ τ, valContainsSymBWithTy v' σ τ = Bool.false) ∧
    (∀ σ τ, valContainsAnySymWithTy v' σ τ = Bool.true →
      ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) := by
  induction hc with
  | scalar _ | rawPtr _ _ _ | sharedBorrow _ _ =>
    exact ⟨fun _ hm => by simp [valAllSymBs] at hm, fun _ _ => rfl, fun _ _ ht => by cases ht⟩
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ hm => ?_, fun σ τ => ?_, fun σ τ ht => ?_⟩
    · simp only [valAllSymBs, List.mem_append] at hm
      exact hm.elim (ih₀.1 σ) (ih₁.1 σ)
    · simp [valContainsSymBWithTy, ih₀.2.1 σ τ, ih₁.2.1 σ τ]
    · simp only [valContainsAnySymWithTy, Bool.or_eq_true] at ht
      exact ht.elim (ih₀.2.2 σ τ) (ih₁.2.2 σ τ)
  | @sym σ σ' τ _ hfr _ =>
    refine ⟨fun _ hm => by simp [valAllSymBs] at hm, fun _ _ => rfl, fun σ₀ τ₀ ht A hA ℓ τ' hkp => ?_⟩
    simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨rfl, rfl⟩
    exact hfr (.inr ⟨A, hA, by simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)

private theorem pw_evalOp_proj_props {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') :
    Ω'.abs = Ω.abs ∧
    (∀ σ, (σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧ (σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω)) ∧
    (∀ σ τ, (stateContainsAnySymWithTy Ω' σ τ →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) ∧
      (valContainsAnySymWithTy v σ τ = Bool.true →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs)) ∧
    (∀ σ τ, (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy v σ τ = Bool.true) ↔
      stateContainsSymBWithTy Ω σ τ) := by
  induction heval with
  | @move Ω_c Ω_c' p h u hr hl _ hu =>
    have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have habs : Ω_c'.abs = Ω_c.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hu
    refine ⟨habs, fun σ => ⟨fun hm => ?_, fun hm => mem_stateValSymBs_of_lookup hl (mem_valAllSymBs_iff.mp hm)⟩,
      fun σ τ => ⟨fun hm => ?_, fun ht => .inl (stateContainsAnySymWithTy_of_lookup hl ht)⟩,
      fun σ τ => ?_⟩
    · rcases pw_stateUpdate_mem_valSymBs hu hm with h₀ | hb
      · exact h₀
      · simp [valContainsSymB] at hb
    · rcases pw_stateUpdate_containsAnySymWithTy hu hm with h₀ | ht
      · exact .inl h₀
      · simp [valContainsAnySymWithTy] at ht
    · have hupd_iff := pw_stateUpdate_symBWithTy_iff hl hu hnotAbs σ τ
      simpa [valContainsSymBWithTy] using hupd_iff
  | @copy Ω_c p v₀ v' hr hc =>
    obtain ⟨h1, h2, h3⟩ := pw_copyVal_proj_props hc
    exact ⟨rfl, fun σ => ⟨id, fun hm => absurd hm (h1 σ)⟩,
      fun σ τ => ⟨.inl, fun ht => .inr (h3 σ τ ht)⟩,
      fun σ τ => by simp [h2 σ τ]⟩
  | const l =>
    exact ⟨rfl, fun _ => ⟨id, fun hm => by simp [valAllSymBs] at hm⟩,
      fun _ _ => ⟨.inl, fun ht => by cases ht⟩, fun _ _ => by simp [valContainsSymBWithTy]⟩
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair h₀ h₁ _ ih₀ ih₁ =>
    rcases ih₀ with ⟨habs₀, hsb₀, hany₀, hiff₀⟩
    rcases ih₁ with ⟨habs₁, hsb₁, hany₁, hiff₁⟩
    refine ⟨habs₁.trans habs₀, fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => ?_⟩,
      fun σ τ => ⟨fun hm => ?_, fun ht => ?_⟩, fun σ τ => ?_⟩
    · simp only [valAllSymBs, List.mem_append] at hm
      exact hm.elim (hsb₀ σ).2 (fun hm₁ => (hsb₀ σ).1 ((hsb₁ σ).2 hm₁))
    · rcases (hany₁ σ τ).1 hm with h₁' | hkp
      · exact (hany₀ σ τ).1 h₁'
      · exact .inr (habs₀ ▸ hkp)
    · simp only [valContainsAnySymWithTy, Bool.or_eq_true] at ht
      rcases ht with ht₀ | ht₁
      · exact (hany₀ σ τ).2 ht₀
      · rcases (hany₁ σ τ).2 ht₁ with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp)
    · simp only [valContainsSymBWithTy, Bool.or_eq_true]
      rw [← hiff₀ σ τ, ← hiff₁ σ τ]
      simp only [or_assoc, or_comm]

private theorem pw_stateProjWF_of_evalOp_noSymB {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hproj : StateProjWF Ω) (heval : EvalOp m Ω op v Ω')
    (hv : ∀ σ τ, valContainsSymBWithTy v σ τ = Bool.false) :
    StateProjWF Ω' := by
  obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props heval
  refine StateProjWF.of_projs_preserved hproj (by rw [habs])
    (fun A hA => hproj.inSlotNodup A (habs ▸ hA)) (fun A hA => hproj.outSlotNodup A (habs ▸ hA))
    (fun σ hm => (hsb σ).1 hm) (fun σ τ hc => (hany σ τ).1 hc)
    (fun σ τ => by simpa [hv σ τ] using hiff σ τ)

private theorem pw_stateUpdate_countSymBTy_eq {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ τ, pw_countSymBTy σ τ w = pw_countSymBTy σ τ u)
    (σ : SymId) (τ : Ty) :
    stateContainsSymBWithTy Ω' σ τ ↔ stateContainsSymBWithTy Ω σ τ := by
  induction h generalizing u w Ω' with
  | id i =>
    simp only [State.lookup] at hlook
    simp only [State.update, Option.some.injEq] at hupd; subst hupd
    have hcw : valContainsSymBWithTy w σ τ = valContainsSymBWithTy u σ τ :=
      Bool.eq_iff_iff.mpr (by rw [pw_valContainsSymBWithTy_iff_pos, pw_valContainsSymBWithTy_iff_pos, hw σ τ])
    constructor
    · rintro (⟨id', v', hg, hct⟩ | ⟨A, hA, v', hv, hct⟩)
      · by_cases heq : id' = i
        · subst heq; rw [State.set_self] at hg; cases hg
          exact .inl ⟨id', u, hlook, hcw ▸ hct⟩
        · exact .inl ⟨id', v', by simpa [State.set_ne _ _ heq] using hg, hct⟩
      · exact .inr ⟨A, hA, v', hv, hct⟩
    · rintro (⟨id', v', hg, hct⟩ | ⟨A, hA, v', hv, hct⟩)
      · by_cases heq : id' = i
        · subst heq; rw [hlook] at hg; cases hg
          exact .inl ⟨id', w, State.set_self .., hcw ▸ hct⟩
        · exact .inl ⟨id', v', by simpa [State.set_ne _ _ heq] using hg, hct⟩
      · exact .inr ⟨A, hA, v', hv, hct⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hlook; cases hlook
    | some A₀ =>
      rw [hf] at hlook
      simp only [State.update, hf] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      have hA₀ := List.mem_of_find?_eq_some hf
      have hcw : valContainsSymBWithTy w σ τ = valContainsSymBWithTy u σ τ :=
        Bool.eq_iff_iff.mpr (by rw [pw_valContainsSymBWithTy_iff_pos, pw_valContainsSymBWithTy_iff_pos, hw σ τ])
      have huniq_abs : ∀ {As : List RegionAbs} {A₁ A₂ : RegionAbs},
          (As.map RegionAbs.absId).Nodup → A₁ ∈ As → A₂ ∈ As → A₁.absId = A₂.absId → A₁ = A₂ := by
        intro As A₁ A₂ hnd h1 h2 heq
        induction As with
        | nil => cases h1
        | cons B Bs ih =>
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
          rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
          · rfl
          · exact absurd ⟨A₂, h2', heq.symm⟩ hnd.1
          · exact absurd ⟨A₁, h1', heq⟩ hnd.1
          · exact ih hnd.2 h1' h2'
      have hA₀_id : A₀.absId = absId :=
        (beq_iff_eq (a := A₀.absId) (b := absId)).mp
          (List.find?_some (p := fun A : RegionAbs => A.absId == absId) hf)
      constructor
      · rintro (⟨id', v', hg, hct⟩ | ⟨A', hA', v', hv', hct⟩)
        · exact .inl ⟨id', v', hg, hct⟩
        · simp only [State.updateAbsVals, List.mem_map] at hA'
          rcases hA' with ⟨A, hA, rfl⟩
          by_cases hbeq : A.absId == absId
          · simp only [hbeq, ↓reduceIte] at hv'
            rcases List.mem_or_eq_of_mem_set hv' with hv | rfl
            · exact .inr ⟨A₀, hA₀, v', hv, hct⟩
            · exact .inr ⟨A₀, hA₀, u, List.mem_of_getElem? hlook, hcw ▸ hct⟩
          · simp only [hbeq] at hv'
            exact .inr ⟨A, hA, v', hv', hct⟩
      · rintro (⟨id', v', hg, hct⟩ | ⟨A, hA, v', hv, hct⟩)
        · exact .inl ⟨id', v', hg, hct⟩
        · by_cases hbeq : A.absId == absId
          · have heqA : A = A₀ := huniq_abs hall hA hA₀ ((beq_iff_eq.mp hbeq).trans hA₀_id.symm)
            subst heqA
            have hA' : { A with vals := A.vals.set idx w } ∈ (Ω.updateAbsVals absId (A.vals.set idx w)).abs := by
              simp only [State.updateAbsVals, List.mem_map]
              exact ⟨A, hA, by simp [hA₀_id]⟩
            rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
            by_cases hji : j = idx
            · subst hji
              have hju : A.vals[j] = u := by simpa [hj] using hlook
              have hw_set : w ∈ A.vals.set j w := by
                rw [List.mem_iff_getElem]; exact ⟨j, by simpa using hj, by simp⟩
              exact .inr ⟨{ A with vals := A.vals.set j w }, hA', w, hw_set, by rwa [hcw, ← hju]⟩
            · have hmem_set : A.vals[j] ∈ A.vals.set idx w := by
                rw [List.mem_iff_getElem]
                exact ⟨j, by simpa using hj, by simp [List.getElem_set_ne (Ne.symm hji)]⟩
              exact .inr ⟨{ A with vals := A.vals.set idx w }, hA', A.vals[j], hmem_set, hct⟩
          · refine .inr ⟨A, ?_, v', hv, hct⟩
            simp only [State.updateAbsVals, List.mem_map]
            exact ⟨A, hA, by simp [hbeq]⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> simp only [State.update] at hupd <;>
      cases hp : Ω.lookup h with
      | none => rw [hp] at hlook; cases hlook
      | some par =>
        rw [hp] at hlook hupd
        cases par <;> simp only [Option.some.injEq, reduceCtorEq] at hlook <;> try contradiction
        all_goals
          subst hlook
          refine ih hp hupd (fun σ' τ' => ?_)
          simp only [pw_countSymBTy, hw σ' τ']

private theorem pw_stateProjWF_abs_nodup_of_update_loanShr {Ω Ω' : State} {h : Hole} {u v' : Val} {ℓ : Loan}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω) (hlook : Ω.lookup h = some u)
    (hloan : SharedLoanStep Ω u v' ℓ) (hupd : Ω.update h v' = some Ω') :
    (Ω'.abs.map fun A => (A.absId, A.projs)) = (Ω.abs.map fun A => (A.absId, A.projs)) ∧
    (∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup) ∧
    (∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup) ∧
    (∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧
    (∀ σ τ, stateContainsAnySymWithTy Ω' σ τ →
      stateContainsAnySymWithTy Ω σ τ) ∧
    (∀ σ τ, stateContainsSymBWithTy Ω' σ τ ↔
      stateContainsSymBWithTy Ω σ τ) := by
  have hva : ∀ σ, valContainsSymB σ v' = valContainsSymB σ u := fun σ => by
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hv_any : ∀ σ τ, valContainsAnySymWithTy v' σ τ = valContainsAnySymWithTy u σ τ := fun σ τ => by
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hv_cnt : ∀ σ τ, pw_countSymBTy σ τ v' = pw_countSymBTy σ τ u := fun σ τ => by
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hslots : v'.activeLoansMutData = u.activeLoansMutData ∧
      v'.activeBorrowsMutData = u.activeBorrowsMutData := by
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hty_eq : eraseTyData v'.ty = eraseTyData u.ty := by
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hmap : Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
    clear hall hproj hlook hloan hslots hty_eq hva hv_any hv_cnt
    induction h generalizing v' Ω' with
    | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
    | abs absId idx =>
      simp only [State.update] at hupd
      split at hupd <;> try contradiction
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      simp only [State.updateAbsVals, List.map_map, Function.comp_def]
      exact List.map_congr_left fun B _ => by split <;> rfl
    | step _ δ ih =>
      cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
      all_goals exact ih hupd
  refine ⟨hmap, ?_, ?_, ?_, ?_, ?_⟩
  · exact RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by rw [hslots.1]; exact List.Sublist.refl _) hproj.inSlotNodup
  · exact RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd hty_eq
      (by rw [hslots.2]; exact List.Sublist.refl _) hproj.outSlotNodup
  · intro σ hm
    rcases pw_stateUpdate_mem_valSymBs hupd hm with h₀ | hb
    · exact h₀
    · exact mem_stateValSymBs_of_lookup hlook (by rwa [← hva σ])
  · intro σ τ hm
    rcases pw_stateUpdate_containsAnySymWithTy hupd hm with h₀ | ht
    · exact h₀
    · exact stateContainsAnySymWithTy_of_lookup hlook (by rwa [← hv_any σ τ])
  · intro σ τ
    exact pw_stateUpdate_countSymBTy_eq hall hlook hupd hv_cnt σ τ

private theorem pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt {v : Val} {σ : SymId} {τ : Ty}
    (h : v.isIntOrSymInt = Bool.true) : valContainsSymBWithTy v σ τ = Bool.false := by
  cases v <;> simp [Val.isIntOrSymInt] at h <;> rfl

private theorem pw_evalRval_proj_props {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω) (hrv : EvalRval m Ω rv v Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) ∧
    (∀ A' ∈ Ω'.abs, A'.inSlotData.Nodup) ∧
    (∀ A' ∈ Ω'.abs, A'.outSlotData.Nodup) ∧
    (∀ σ, (σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω) ∧ (σ ∈ valAllSymBs v → σ ∈ stateValSymBs Ω)) ∧
    (∀ σ τ, (stateContainsAnySymWithTy Ω' σ τ →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) ∧
      (valContainsAnySymWithTy v σ τ = Bool.true →
        stateContainsAnySymWithTy Ω σ τ ∨
          ∀ A ∈ Ω.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs)) ∧
    (∀ σ τ, (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy v σ τ = Bool.true) ↔
      stateContainsSymBWithTy Ω σ τ) := by
  cases hrv with
  | op hev =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props hev
    exact ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA), hsb, hany, hiff⟩
  | mutBorrow hr hl _ _ hu _ _ =>
    have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    have habs : Ω'.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hu
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨fun hm => ?_, fun hm => mem_stateValSymBs_of_lookup hl (mem_valAllSymBs_iff.mp hm)⟩,
      fun σ τ => ⟨fun hm => ?_, fun ht => .inl (stateContainsAnySymWithTy_of_lookup hl ht)⟩,
      fun σ τ => ?_⟩
    · rcases pw_stateUpdate_mem_valSymBs hu hm with h₀ | hb
      · exact h₀
      · simp [valContainsSymB] at hb
    · rcases pw_stateUpdate_containsAnySymWithTy hu hm with h₀ | ht
      · exact .inl h₀
      · simp [valContainsAnySymWithTy] at ht
    · have hupd_iff := pw_stateUpdate_symBWithTy_iff hl hu hnotAbs σ τ
      simpa [valContainsSymBWithTy] using hupd_iff
  | sharedBorrow _ hl _ hloan hu _ =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pw_stateProjWF_abs_nodup_of_update_loanShr hall hproj hl hloan hu
    exact ⟨h1, h2, h3, fun σ => ⟨h4 σ, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => .inl (h5 σ τ hm), fun ht => by cases ht⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using h6 σ τ⟩
  | reservedBorrow _ hl _ hloan hu =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pw_stateProjWF_abs_nodup_of_update_loanShr hall hproj hl hloan hu
    exact ⟨h1, h2, h3, fun σ => ⟨h4 σ, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => .inl (h5 σ τ hm), fun ht => by cases ht⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using h6 σ τ⟩
  | unOpNeg hev =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props hev
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨(hsb σ).1, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨(hany σ τ).1, fun ht => by cases ht⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using hiff σ τ⟩
  | unOpNot hev =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props hev
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨(hsb σ).1, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨(hany σ τ).1, fun ht => by cases ht⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using hiff σ τ⟩
  | unOpNegSym _ hev hfr =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props hev
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨(hsb σ).1, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨(hany σ τ).1, fun ht => .inr fun A hA ℓ τ' hkp => ?_⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using hiff σ τ⟩
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, _⟩
      exact hfr (.inr ⟨A, habs ▸ hA, by simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)
  | unOpNotSym _ hev hfr =>
    obtain ⟨habs, hsb, hany, hiff⟩ := pw_evalOp_proj_props hev
    refine ⟨by rw [habs], fun A hA => hproj.inSlotNodup A (habs ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs ▸ hA),
      fun σ => ⟨(hsb σ).1, fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨(hany σ τ).1, fun ht => .inr fun A hA ℓ τ' hkp => ?_⟩,
      fun σ τ => by simpa [valContainsSymBWithTy] using hiff σ τ⟩
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, _⟩
      exact hfr (.inr ⟨A, habs ▸ hA, by simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)
  | binOpAdd hev₀ hev₁ | binOpSub hev₀ hev₁ | binOpMul hev₀ hev₁ =>
    obtain ⟨habs₀, hsb₀, hany₀, hiff₀⟩ := pw_evalOp_proj_props hev₀
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := pw_evalOp_proj_props hev₁
    refine ⟨by rw [habs₁, habs₀], fun A hA => hproj.inSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => by
        rcases (hany₁ σ τ).1 hm with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp),
        fun ht => by cases ht⟩,
      fun σ τ => by
        have h0 := hiff₀ σ τ; have h1 := hiff₁ σ τ
        simp only [valContainsSymBWithTy, Bool.false_eq_true, _root_.or_false] at h0 h1 ⊢
        exact h1.trans h0⟩
  | binOpLe hev₀ hev₁ | binOpEq hev₀ hev₁ =>
    obtain ⟨habs₀, hsb₀, hany₀, hiff₀⟩ := pw_evalOp_proj_props hev₀
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := pw_evalOp_proj_props hev₁
    refine ⟨by rw [habs₁, habs₀], fun A hA => hproj.inSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => by
        rcases (hany₁ σ τ).1 hm with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp),
        fun ht => by cases ht⟩,
      fun σ τ => by
        have h0 := hiff₀ σ τ; have h1 := hiff₁ σ τ
        simp only [valContainsSymBWithTy, Bool.false_eq_true, _root_.or_false] at h0 h1 ⊢
        exact h1.trans h0⟩
  | binOpArithSym _ _ hev₀ hev₁ hv₀ hv₁ _ hfr =>
    obtain ⟨habs₀, hsb₀, hany₀, hiff₀⟩ := pw_evalOp_proj_props hev₀
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := pw_evalOp_proj_props hev₁
    refine ⟨by rw [habs₁, habs₀], fun A hA => hproj.inSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => by
        rcases (hany₁ σ τ).1 hm with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp),
        fun ht => .inr fun A hA ℓ τ' hkp => ?_⟩,
      fun σ τ => by
        have h0 := hiff₀ σ τ; have h1 := hiff₁ σ τ
        rw [pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt hv₀] at h0
        rw [pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt hv₁] at h1
        simp only [valContainsSymBWithTy, Bool.false_eq_true, _root_.or_false] at h0 h1 ⊢
        exact h1.trans h0⟩
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, _⟩
      exact hfr (.inr ⟨A, by rw [habs₁, habs₀]; exact hA, by simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)
  | binOpCmpSym _ _ hev₀ hev₁ hv₀ hv₁ _ hfr =>
    obtain ⟨habs₀, hsb₀, hany₀, hiff₀⟩ := pw_evalOp_proj_props hev₀
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := pw_evalOp_proj_props hev₁
    refine ⟨by rw [habs₁, habs₀], fun A hA => hproj.inSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun A hA => hproj.outSlotNodup A (habs₀ ▸ habs₁ ▸ hA),
      fun σ => ⟨fun hm => (hsb₀ σ).1 ((hsb₁ σ).1 hm), fun hm => by simp [valAllSymBs] at hm⟩,
      fun σ τ => ⟨fun hm => by
        rcases (hany₁ σ τ).1 hm with h₁' | hkp
        · exact (hany₀ σ τ).1 h₁'
        · exact .inr (habs₀ ▸ hkp),
        fun ht => .inr fun A hA ℓ τ' hkp => ?_⟩,
      fun σ τ => by
        have h0 := hiff₀ σ τ; have h1 := hiff₁ σ τ
        rw [pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt hv₀] at h0
        rw [pw_valContainsSymBWithTy_eq_false_of_isIntOrSymInt hv₁] at h1
        simp only [valContainsSymBWithTy, Bool.false_eq_true, _root_.or_false] at h0 h1 ⊢
        exact h1.trans h0⟩
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, _⟩
      exact hfr (.inr ⟨A, by rw [habs₁, habs₀]; exact hA, by simp [RegionAbs.containsSym, RegionAbs.containsProjsSym]; exact .inr ⟨.keyPres ℓ _ τ', hkp, rfl⟩⟩)

private theorem pw_stateProjWF_of_assign {m : SymMode} {Ω Ω' Ω'' : State} {rv : Rval} {p : Place} {h : Hole}
    {v v_p : Val} {u : Unnamed}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hrv : EvalRval m Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω''.get? (.unnamed u) = none) :
    StateProjWF (Ω''.set (.unnamed u) v_p) := by
  have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have habs_eq : (Ω''.set (.unnamed u) v_p).abs = Ω'.abs := by
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]
  obtain ⟨hmap, hin_nd, hout_nd, hsb_rv, hany_rv, hiff_rv⟩ := pw_evalRval_proj_props hall hproj hrv
  refine StateProjWF.of_projs_preserved hproj (by rw [habs_eq]; exact hmap)
    (fun A hA => hin_nd A (habs_eq ▸ hA)) (fun A hA => hout_nd A (habs_eq ▸ hA)) ?_ ?_ ?_
  · intro σ hm
    rcases mem_stateValSymBs_iff.mp hm with ⟨id', u', hg, hc⟩ | ⟨A, hA, u', hu, hc⟩
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [State.set_self] at hg; cases hg
        exact (hsb_rv σ).1 (mem_stateValSymBs_of_lookup hlook hc)
      · have hgm : σ ∈ stateValSymBs Ω'' :=
          mem_stateValSymBs_iff.mpr (.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hc⟩)
        rcases pw_stateUpdate_mem_valSymBs hupd hgm with h₀ | hv
        · exact (hsb_rv σ).1 h₀
        · exact (hsb_rv σ).2 (mem_valAllSymBs_iff.mpr hv)
    · have hgm : σ ∈ stateValSymBs Ω'' :=
        mem_stateValSymBs_iff.mpr (.inr ⟨A, by simpa [State.set_abs] using hA, u', hu, hc⟩)
      rcases pw_stateUpdate_mem_valSymBs hupd hgm with h₀ | hv
      · exact (hsb_rv σ).1 h₀
      · exact (hsb_rv σ).2 (mem_valAllSymBs_iff.mpr hv)
  · intro σ τ hc
    have hcm : stateContainsAnySymWithTy Ω'' σ τ ∨ valContainsAnySymWithTy v_p σ τ = Bool.true := by
      rcases hc with ⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu, hct⟩
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hg; cases hg; exact .inr hct
        · exact .inl (.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hct⟩)
      · exact .inl (.inr ⟨A, by simpa [State.set_abs] using hA, u', hu, hct⟩)
    rcases hcm with h'' | hvp
    · rcases pw_stateUpdate_containsAnySymWithTy hupd h'' with h' | hv
      · exact (hany_rv σ τ).1 h'
      · exact (hany_rv σ τ).2 hv
    · exact (hany_rv σ τ).1 (stateContainsAnySymWithTy_of_lookup hlook hvp)
  · intro σ τ
    have hset_iff : stateContainsSymBWithTy (Ω''.set (.unnamed u) v_p) σ τ ↔
        (stateContainsSymBWithTy Ω'' σ τ ∨ valContainsSymBWithTy v_p σ τ = Bool.true) := by
      constructor
      · rintro (⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu, hct⟩)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [State.set_self] at hg; cases hg; exact .inr hct
          · exact .inl (Or.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hct⟩)
        · exact .inl (Or.inr ⟨A, by simpa [State.set_abs] using hA, u', hu, hct⟩)
      · rintro ((⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu, hct⟩) | hvp)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hfresh] at hg; cases hg
          · exact Or.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hct⟩
        · exact Or.inr ⟨A, by rw [State.set_abs]; exact hA, u', hu, hct⟩
        · exact Or.inl ⟨.unnamed u, v_p, State.set_self .., hvp⟩
    rw [hset_iff, pw_stateUpdate_symBWithTy_iff hlook hupd hnotAbs σ τ, hiff_rv σ τ]

private theorem reorgWF_of_evalOpEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx} {m : SymMode}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {S₁ : EnvStateITree Eff} {op : Operand} {v : Val}
    (hwf : ReorgWF Ω ρ) (hev : EvalOpEnvI m { Ω := Ω, ρ := ρ } op v S₁)
    (hv_nsb : ∀ σ τ, valContainsSymBWithTy v σ τ = Bool.false) :
    OwnStateFrameAt (hlc := hlc) (GF := GF) γt E bMap qTargets L_ext S_ext S₁.Ω S₁.ρ S_sym_ext ⊢
      ⌜ReorgWF S₁.Ω S₁.ρ⌝ ∗ OwnStateFrameAt γt E bMap qTargets L_ext S_ext S₁.Ω S₁.ρ S_sym_ext := by
  have hev_op : EvalOp m Ω op v S₁.Ω := hev.toEvalOp
  have hpwf' := (EvalOp.preserves_partialWF hwf.wf hev_op).1
  obtain ⟨hu', hclean', _⟩ :=
    EvalOp.preserves_loanShr hev_op hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨henv_bor', hshr_bor', _, _⟩ :=
    EvalOp.preserves_borrowsHaveLoan hev_op hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have habs_eq : S₁.Ω.abs = Ω.abs := (EvalOpEnvI.envStepRel_and_abs hev).2
  refine ReorgWF.of_frame_and_abs hpwf' hu' hclean' (Or.inr henv_bor') hshr_bor'
    (fun σ τ ⟨A, hA, w, hw, hct⟩ => ?_) (by rw [habs_eq]; exact hwf.noNestedRef.2)
    (pw_stateProjWF_of_evalOp_noSymB hwf.projWF hev_op hv_nsb)
    (habs_eq ▸ hwf.noPendingProjs) (habs_eq ▸ hwf.noWaitsOn)
  · have hA_old : A ∈ Ω.abs := habs_eq ▸ hA
    obtain ⟨hv, hlk, hty⟩ := hwf.symWT σ τ (Or.inr ⟨A, hA_old, w, hw, hct⟩)
    have hcon : Ω.containsSym σ :=
      Or.inr ⟨A, hA_old, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨w, hw, valContainsSym_of_valContainsSymWithTy hct⟩⟩
    rw [EvalOpEnvI.lookup?_symVar_eq_of_containsSym hev hcon]
    exact ⟨hv, hlk, hty⟩

private theorem EvalOp.containsLoan_sub {m : SymMode} {Ω₀ Ω₁ : LLBCSharp.State}
    {op : Operand} {v : Val} (hev : EvalOp m Ω₀ op v Ω₁)
    {ℓ : Loan} (hc : Ω₀.containsLoan ℓ) :
    Ω₁.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  induction hev with
  | const _ | copy _ _ => exact Or.inl hc
  | @move Ω Ω' p h u hr hl _ hu =>
    have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)
    obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hl hu
    subst hΩ'
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        cases huc : u.containsLoan ℓ with
        | true => exact Or.inr rfl
        | false =>
          exact Or.inl (Or.inl ⟨id', v_root', by simp [State.set_apply],
            containsLoan_of_val_lookup_update_false hv_lk hv_upd huc hwc⟩)
      · exact Or.inl (Or.inl ⟨id', w, by simpa [State.set_apply, beq_false_of_ne heq] using hw, hwc⟩)
    · exact Or.inl (Or.inr habs)
  | sumLeft _ ih | sumRight _ ih => exact (ih hc).imp_right (by simp [Val.containsLoan])
  | pair _ _ _ ih₀ ih₁ =>
    rcases ih₀ hc with h1 | h2
    · exact (ih₁ h1).imp_right fun h2' => by simp [Val.containsLoan, h2']
    · exact Or.inr (by simp [Val.containsLoan, h2])

private theorem OwnStateWith.keep_pure_dom {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜(∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ) ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ)⌝ := by
  have h : OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜(∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ) ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ)⌝ := by
    unfold OwnStateWith; iintro ⟨%hp, _⟩; ipureintro
    rcases hp with ⟨_, _, _, _, _, _, _, _, _, h10, _, _, _, h14, _⟩
    exact ⟨fun ℓ q hq => (h10 ℓ q hq).1, fun ℓ ℓ_pl hL => (h14 ℓ ℓ_pl hL).1⟩
  exact (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp

private theorem lwp_ite_concrete_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S₀ S₁ : EnvStateITree Eff}
    {op : Operand} {b : Bool} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hop : EvalOpEnvI .llbcSharp S₀ op (.lit (.bool b)) S₁)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (hwf : S₀.SemWF) (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ fracsEnv' f_pool',
        OwnStateWith γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (if b = true then s₀ else s₁)) s E Φ) -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.ite (ofSymbolicOperand op) s₀ s₁)) s E Φ := by
  iintro Hown Hcont
  icases OwnStateWith.keep_pure_dom $$ Hown with ⟨Hown, _, %hL_ext_dom⟩
  iapply LLBC.Iris.lwp_ite
  iapply LLBC.Iris.ltwp_to_lwp
  ihave Hinterm := OwnStateWith.to_interm $$ Hown
  iapply (evalOp_sound hall huniq hop hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hinterm
  iintro %u_anon %v_llbc %vs %hv %f_pool' %f_res %fracsEnv' ⟨_, _, _, _⟩ Hconc _ Hov _ Hinterm'
  irevert Hov; unfold OwnValFrac OwnValLoanFrac; iintro ⟨%_, %hv_llbc, _, %hf_emp⟩
  subst hv_llbc
  irevert Hconc; dsimp only [toLLBCLit, evalLitData]; iintro Hconc
  ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hconc
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOp.containsLoan_sub hop.toEvalOp (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right (by simp [Val.containsLoan])
  ihave Hown' : OwnStateWith γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hinterm']
  · irevert Hinterm'; dsimp only [valAllSymBs]; rw [List.append_nil]; iintro Hinterm'
    rw [hf_emp.1, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hinterm'
  iexists (if b then 1 else 0)
  isplitl []
  · ipureintro; exact congrArg PL.Iris.RtVal.val hvs
  · cases b <;> simp <;> (imodintro; iapply Hcont $$ %fracsEnv' %f_pool' Hown')

private theorem lwp_ite_sym_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S₀ S₁ : EnvStateITree Eff}
    {op : Operand} {σ : SymId} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hop : EvalOpEnvI .llbcSharp S₀ op (.sym σ .bool) S₁)
    (habs_sym : ∀ (A : RegionAbs), A ∈ S₁.Ω.abs → ∀ (w : Val), w ∈ A.vals → ValHasSymTy σ .bool w)
    (hnsymB : σ ∉ stateValSymBs S₁.Ω)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (hwf : S₀.SemWF) (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ b fracsEnv' f_pool',
        ⌜translateOperandITree S₀.Ω op S₀.ρ = LeanDev.ITree.ITree.ret (.lit (.bool b))⌝ -∗
        OwnStateWith γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool L_ext S_ext (S₁.Ω.substSym σ (.lit (.bool b))) S₁.ρ -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (if b = true then s₀ else s₁)) s E Φ) -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.ite (ofSymbolicOperand op) s₀ s₁)) s E Φ := by
  iintro Hown Hcont
  icases OwnStateWith.keep_pure_dom $$ Hown with ⟨Hown, _, %hL_ext_dom⟩
  iapply LLBC.Iris.lwp_ite
  iapply LLBC.Iris.ltwp_to_lwp
  ihave Hinterm := OwnStateWith.to_interm $$ Hown
  iapply (evalOp_sound hall huniq hop hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hinterm
  iintro %u_anon %v_llbc %vs %hv %f_pool' %f_res %fracsEnv' ⟨_, _, _, %hwp_op⟩ Hconc _ Hov _ Hinterm'
  irevert Hov; unfold OwnValFrac OwnValLoanFrac; iintro ⟨%_, %hlu, %hpt, _, %hf_emp⟩
  rcases OwnPlainValTy.inv_bool hpt with ⟨b, hv_llbc, hhv⟩
  subst hv_llbc
  ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hconc
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOp.containsLoan_sub hop.toEvalOp (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right (by simp [Val.containsLoan])
  ihave Hown' : OwnStateWith γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hinterm']
  · irevert Hinterm'; dsimp only [valAllSymBs]; rw [List.append_nil]; iintro Hinterm'
    rw [hf_emp.1, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hinterm'
  have hlu' : S₁.ρ.getVar (.sym σ) = some (.lit (.bool b)) := by simpa [SemEnv.getVar, hhv] using hlu
  ihave Hsub_own := OwnStateWith.substSym_bool hlu' habs_sym hnsymB $$ Hown'
  have hwp_op' : translateOperandITree S₀.Ω op S₀.ρ = LeanDev.ITree.ITree.ret (.lit (.bool b)) := by
    simpa [hhv] using hwp_op
  iexists (if b then 1 else 0)
  isplitl []
  · ipureintro; exact congrArg PL.Iris.RtVal.val hvs
  · cases b
    · simp; imodintro; let bf := false; ihave Hc := Hcont $$ %bf %fracsEnv' %f_pool'
      irevert Hc; simp only [bf, Bool.false_eq_true, ↓reduceIte]; iintro Hc
      iapply Hc $$ [] Hsub_own; ipureintro; exact hwp_op'
    · simp; imodintro; let bt := true; ihave Hc := Hcont $$ %bt %fracsEnv' %f_pool'
      irevert Hc; simp only [bt, ↓reduceIte]; iintro Hc
      iapply Hc $$ [] Hsub_own; ipureintro; exact hwp_op'

private theorem case_ite_concrete {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {b : Bool} {Ω Ω' : LLBCSharp.State} {op : Operand} {s₀ s₁ s_br : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List (ContITree Eff R)} {k : ContITree Eff R}
    (hbr : s_br = (if b then s₀ else s₁))
    (hcond : EvalOp .llbcSharp Ω op (.lit (.bool b)) Ω') :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω' s_br S K k -∗
      StmtGoal (γt := γt) (st := st) (E := E) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.ite op s₀ s₁) S K k := by
  subst hbr
  istart
  iintro Hih
  irevert Hih; unfold StmtGoal
  iintro Hih #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  icases OwnStateFrameAt.extract_semWF hwf $$ Hfr with ⟨%hrho, Hfr⟩
  obtain ⟨ρ', hop_env⟩ := EvalOp.exists_envI (S₀ := { Ω := Ω, ρ := ρ }) hcond hrho
  simp only [EnvStateITree.stepTo] at hop_env
  have hρ_eq : ρ' = ρ := evalOpEnv_rho_eq_of_lit hop_env
  subst hρ_eq
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  have hpin' : ExtSymCtxPin S_sym_ext S_sym Ω' := (evalOp_preserves_extSymCtxPin hpin hop_env.toEvalOp).1
  dsimp only [ofSymbolicStmt]
  iapply (lwp_ite_concrete_sound hop_env hwf.wf.allUniqueAbs hwf.uniqueLoanShr
    hwf.loanShrClean hwf.sharedLoansBorrowsHaveLoan hrho henv) $$ Hown
  iintro %fracsEnv' %f_pool' Hown'
  rw [show (if b = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
    ofSymbolicStmt (if b = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
  ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω' ρ' S_sym_ext $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L, S_ctx, S_sym, uMap, fracsEnv', loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool', ls_pool
    isplitl []; · ipureintro; exact hpin'
    · iexact Hown'
  icases (reorgWF_of_evalOpEnv hwf hop_env (fun _ _ => rfl)) $$ Hfr' with ⟨%hwf', Hfr'⟩
  irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
  ihave Hres := Hih $$ HAll %ρ' %Φ_panic %Ψ %hwf' Hfr' Hwp
  iexact Hres

private theorem case_ifTrue {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' : LLBCSharp.State} {op : Operand} {s₀ s₁ : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List (ContITree Eff R)} {k : ContITree Eff R}
    (hcond : EvalOp .llbcSharp Ω op Val.true Ω') :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω' s₀ S K k -∗
      StmtGoal (γt := γt) (st := st) (E := E) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.ite op s₀ s₁) S K k :=
  case_ite_concrete henv (b := true) rfl hcond

private theorem case_ifFalse {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' : LLBCSharp.State} {op : Operand} {s₀ s₁ : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List (ContITree Eff R)} {k : ContITree Eff R}
    (hcond : EvalOp .llbcSharp Ω op Val.false Ω') :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω' s₁ S K k -∗
      StmtGoal (γt := γt) (st := st) (E := E) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.ite op s₀ s₁) S K k :=
  case_ite_concrete henv (b := false) rfl hcond

private theorem case_ifSymbolic {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × LLBCSharp.State)} {K₀ K₁ : List (ContITree Eff R)} {k₀ k₁ : ContITree Eff R}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ K₀ k₀) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω'.substSym σ .true) s₀ S₀ K₀ k₀ -∗
      StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω'.substSym σ .false) s₁ S₁ K₁ k₁ -∗
      StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (fun ρ => LeanDev.ITree.ITree.bind (translateOperandITree Ω op ρ) fun
          | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => LeanDev.ITree.ITree.ub) := by
  istart
  iintro Hih₀ Hih₁
  irevert Hih₀ Hih₁; unfold StmtGoal
  iintro Hih₀ Hih₁ #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  obtain ⟨hv_eq, hzero_σ⟩ := EvalOp.isZeroOf_countSym_of_stripLoans_sym hwf.wf hcond hsym
  subst hv_eq
  have hnv_σ : ¬ Ω'.containsValsSym σ := not_containsValsSym_of_isZeroOf_countSym hzero_σ
  have hnsymB : σ ∉ stateValSymBs Ω' := fun hm => hnv_σ (by
    rcases mem_stateValSymBs_iff.mp hm with ⟨id', v', hg, hc⟩ | ⟨A, hA, v', hv, hc⟩
    · exact Or.inl ⟨id', v', hg, valContainsSym_of_valContainsSymB hc⟩
    · exact Or.inr ⟨A, hA, by
        simp only [RegionAbs.containsValsSym, List.any_eq_true]
        exact ⟨v', hv, valContainsSym_of_valContainsSymB hc⟩⟩)
  have habs_sym : ∀ (A : RegionAbs), A ∈ Ω'.abs → ∀ (w : Val), w ∈ A.vals → ValHasSymTy σ .bool w := by
    intro A hA w hw τ' hm
    exfalso; apply hnv_σ
    exact Or.inr ⟨A, hA, by
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      exact ⟨w, hw, valContainsSym_of_valContainsSymWithTy ((pw_mem_valAllSymTys_iff_valContainsSymWithTy).mp hm)⟩⟩
  icases OwnStateFrameAt.extract_semWF hwf $$ Hfr with ⟨%hrho, Hfr⟩
  obtain ⟨ρ', hop_env⟩ := EvalOp.exists_envI (S₀ := { Ω := Ω, ρ := ρ }) hcond hrho
  simp only [EnvStateITree.stepTo] at hop_env
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  have hpin_op : ExtSymCtxPin S_sym_ext S_sym Ω' := (evalOp_preserves_extSymCtxPin hpin hop_env.toEvalOp).1
  dsimp only [ofSymbolicStmt]
  iapply (lwp_ite_sym_sound hop_env habs_sym hnsymB hwf.wf.allUniqueAbs hwf.uniqueLoanShr
    hwf.loanShrClean hwf.sharedLoansBorrowsHaveLoan hrho henv) $$ Hown
  iintro %b %fracsEnv' %f_pool' %hwp_ite Hown'
  ihave Hown_ρ : OwnStateWith γt E L S_ctx S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext (Ω'.substSym σ (.lit (.bool b))) ρ $$ [Hown']
  · iapply (OwnStateWith.congr_env
        (fun σ' hnf' => Classical.byContradiction fun hne => by
          obtain ⟨hc, _⟩ := EvalOpEnvI.lookup?_symVar_of_changed hop_env (fun e => hne e.symm)
          simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
          have hfr_full := evalOpEnv_freshSym_of_changed_sym hop_env (fun e => hne e.symm)
          exact hnf' (state_freshSym_substSym_lit hfr_full))
        (fun id _ _ _ => (EvalOpEnvI.lookup?_eq_of_ne_sym hop_env (fun σ' he => by cases id <;> simp [identKey] at he)).symm)
        (fun A _ => (EvalOpEnvI.getBack_eq hop_env A.absId).symm))
    iexact Hown'
  have hpin' : ExtSymCtxPin S_sym_ext S_sym (Ω'.substSym σ (.lit (.bool b))) :=
    extSymCtxPin_of_substSym hpin_op (fun _ _ _ => rfl)
  ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω'.substSym σ (.lit (.bool b))) ρ S_sym_ext $$ [Hown_ρ]
  · unfold OwnStateFrameAt
    iexists L, S_ctx, S_sym, uMap, fracsEnv', loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool', ls_pool
    isplitl []; · ipureintro; exact hpin'
    · iexact Hown_ρ
  have hspec : SubstPlainSpec Ω' σ (.lit (.bool b)) :=
    SubstPlainSpec.of_isZeroOf_countSym hzero_σ rfl rfl (by simp [Val.countSym])
      (fun _ => ⟨by simp [Val.countSym], fun h => by simp [Val.countSym] at h⟩)
  have hpwf' := (EvalOp.preserves_partialWF hwf.wf hcond).1
  obtain ⟨hu', hclean', _⟩ :=
    EvalOp.preserves_loanShr hcond hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨henv_bor', hshr_bor', _, _⟩ :=
    EvalOp.preserves_borrowsHaveLoan hcond hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨hpwf_s, hu_s, hclean_s, habs_s, _⟩ := State.substSym_wf hpwf' hu' hclean' hspec
  obtain ⟨henv_bor_s, hshr_bor_s⟩ :=
    State.substSym_preserves_borrowsHaveLoan (σ := σ) (w := .lit (.bool b)) hu' henv_bor' hshr_bor' rfl
  have hproj' : StateProjWF (Ω'.substSym σ (.lit (.bool b))) :=
    pw_stateProjWF_of_substSym_plain (pw_stateProjWF_of_evalOp_noSymB hwf.projWF hcond (fun _ _ => rfl))
      rfl hnsymB habs_sym (fun _ _ ht => by cases ht)
  icases (ReorgWF.of_frame_and_abs hpwf_s hu_s hclean_s (Or.inr henv_bor_s) hshr_bor_s
    (fun σ' τ' ⟨A, hA, w, hw, hct⟩ => by
      rw [habs_s, EvalOp.abs_eq hcond] at hA
      exact hwf.symWT σ' τ' (Or.inr ⟨A, hA, w, hw, hct⟩))
    (by rw [habs_s, EvalOp.abs_eq hcond]; exact hwf.noNestedRef.2) hproj'
    (by rw [habs_s, EvalOp.abs_eq hcond]; exact hwf.noPendingProjs)
    (by rw [habs_s, EvalOp.abs_eq hcond]; exact hwf.noWaitsOn)) $$ Hfr' with ⟨%hwf', Hfr'⟩
  rw [show (if b = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
    ofSymbolicStmt (if b = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hvf : Val.lit (Lit.bool false) = Val.false := rfl
    irevert Hfr'; unfold OwnStateFrameAt; rw [hvf]; iintro Hfr'
    irevert Hwp; rw [hwp_ite, LeanDev.ITree.bind_ret]; dsimp only; iintro Hwp
    have hwf_f : ReorgWF (Ω'.substSym σ Val.false) ρ := by rw [← hvf]; exact hwf'
    ihave Hw := Hih₁ $$ HAll %ρ %Φ_panic %Ψ %hwf_f Hfr' Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hbr; iapply (BranchPost.mono_append_right heval₀.length_eq); iexact Hbr
  · simp only [↓reduceIte]
    have hvt : Val.lit (Lit.bool true) = Val.true := rfl
    irevert Hfr'; unfold OwnStateFrameAt; rw [hvt]; iintro Hfr'
    irevert Hwp; rw [hwp_ite, LeanDev.ITree.bind_ret]; dsimp only; iintro Hwp
    have hwf_t : ReorgWF (Ω'.substSym σ Val.true) ρ := by rw [← hvt]; exact hwf'
    ihave Hw := Hih₀ $$ HAll %ρ %Φ_panic %Ψ %hwf_t Hfr' Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr

private theorem stmt_val_containsSym_of_stripLoans_sym {σ : SymId} {τ : LLBCSharp.Ty} :
    ∀ (v : Val), v.stripLoans = .sym σ τ → v.containsSym σ = Bool.true
  | .loanShr _ w, h => by
    simp only [Val.stripLoans] at h
    simpa [Val.containsSym] using stmt_val_containsSym_of_stripLoans_sym w h
  | .sym σ' τ', h => by
    simp only [Val.stripLoans, Val.sym.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [Val.containsSym]
  | .lit _, h | .rawPtr _ _ _, h | .pair _ _, h | .left _ _, h | .right _ _, h | .bot _, h | .loanMut _ _, h
  | .borrowMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .symB _ _, h | .ignored _, h => by
    simp [Val.stripLoans] at h

private theorem valMatchesLLBCShr_stripLoans_sym' {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal}
    {σ : SymId} {τ : LLBCSharp.Ty}
    (hm : ValMatchesLLBCShr L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ w ih =>
    simp only [Val.stripLoans] at hstrip; exact ih hm.2 hstrip
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ =>
    simp [Val.stripLoans] at hstrip

private theorem valMatchesLLBCOwn_stripLoans_sym' {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {u : Val} {u_pl : LLBC.Val} {hu : DataVal}
    {σ : SymId} {τ : LLBCSharp.Ty}
    (hm : ValMatchesLLBCOwn L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' =>
    simp only [Val.stripLoans, Val.sym.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ w _ =>
    simp only [Val.stripLoans] at hstrip; exact valMatchesLLBCShr_stripLoans_sym' hm.2 hstrip
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ =>
    simp [Val.stripLoans] at hstrip

private theorem stmt_matchSum_sym_translate {Eff : LeanDev.ITree.Effect}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {Ω : LLBCSharp.State} {ρ : SemEnv Eff}
    {p : Place} {v : Val} {σ : SymId} {τ : LLBCSharp.Ty} {hu : DataVal}
    (hrd : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ τ)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hrf : ReadRootFacts L S S_sym ρ.vars Ω p.rootVar)
    (hρσ : ρ.getVar (.sym σ) = some hu) :
    translatePlaceITree Ω p ρ = LeanDev.ITree.ITree.ret hu := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨v_root, u_root, hv_root, hroot, hρ_root, hm_root, hval⟩ := hrf
  have hnb : v.stripLoans.isBot = Bool.false := by rw [hsym]; rfl
  have hnm : ∀ ℓ τ', v.stripLoans ≠ .loanMut ℓ τ' := by rw [hsym]; intro _ _ h; cases h
  obtain ⟨u_tr, hu_tr, hm_tr, hwp⟩ := translatePlace_of_valMatches
    (EnvStepRel.refl Ω) (fun _ => rfl) hall huniq hall huniq (fun _ _ => rfl) hval hr hl hnb hnm
    hroot (hρ_root (ResolvePlace.root_isBot_false hr hl hnb hroot)) hm_root
  have hlu : ρ.getVar (.sym σ) = some hu_tr := by
    by_cases hsh : (holeToValHole h).insideSharedValue = Bool.true
    · simp only [hsh, ↓reduceIte] at hm_tr
      exact valMatchesLLBCShr_stripLoans_sym' hm_tr hsym
    · simp only [hsh] at hm_tr
      exact valMatchesLLBCOwn_stripLoans_sym' hm_tr hsym
  cases hlu.symm.trans hρσ; exact hwp

private theorem lwp_ite_true {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset} {n : Int} (hn : n ≠ 0)
    {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → Iris.IProp GF} :
    ▷ LLBC.Iris.LWP γt e₀ s E Φ ⊢ LLBC.Iris.LWP γt (.ite (.val (.val (.int n))) e₀ e₁) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro H Hth
  iapply (PL.Iris.wp_ite_true hn)
  iintro !>
  iapply H $$ Hth

private theorem lwp_ite_false {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → Iris.IProp GF} :
    ▷ LLBC.Iris.LWP γt e₁ s E Φ ⊢ LLBC.Iris.LWP γt (.ite (.val (.val (.int 0))) e₀ e₁) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro H Hth
  iapply PL.Iris.wp_ite_false
  iintro !>
  iapply H $$ Hth

private theorem lwp_matchSum_tag_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {p : Place} {v : Val} (isLeft : Bool) {v' : Val}
    {τ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hrd : ReadPlace Ω .imm p v)
    (htag : v.stripLoans = if isLeft then .left v' τ else .right v' τ)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (if isLeft then s₀ else s₁)) s E Φ) -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.matchSum (ofSymbolicPlace p) s₀ s₁)) s E Φ := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at htag ⊢
  all_goals
    iintro Hst Hcont
    rw [LLBC.Iris.toRuntimeStmt_matchSum]
    rw [show (((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1).ite
        (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
        (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
          ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1) from rfl]
    iapply LLBC.Iris.lwp_bind_fillItem
    iapply LLBC.Iris.ltwp_to_lwp
    rw [show (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1 =
        (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) from rfl]
    iapply LLBC.Iris.ltwp_bind_fillItem
    iapply (ltwp_readPlace_focus_cps hrd hall huniq henv) $$ Hst
    iintro %a _ Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
    icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hha, Hpt, Hclose⟩ |
      ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
    all_goals rw [htag] at hm; rcases hm with ⟨w_llbc, τ', hv₀, rfl, _, rfl, _⟩
  · iapply (LLBC.Iris.ltwp_sum_tag_right hlu hns) $$ Hha Hpt
    iintro Hpt; iapply (lwp_ite_true (n := 1) (by decide)); imodintro
    iapply Hcont; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.ltwp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply (lwp_ite_true (n := 1) (by decide)); imodintro
    iapply Hcont; iapply Hclose $$ Hshr
  · iapply (LLBC.Iris.ltwp_sum_tag_left hlu hns) $$ Hha Hpt
    iintro Hpt; iapply lwp_ite_false; imodintro
    iapply Hcont; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.ltwp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply lwp_ite_false; imodintro
    iapply Hcont; iapply Hclose $$ Hshr

private theorem lwp_matchSum_sym_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} {p : Place} {v : Val}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hrd : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (τ₀.sum τ₁))
    (hfr₀ : Ω.FreshSym σ₀) (hfr₁ : Ω.FreshSym σ₁) (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁))
    (hnsymB : σ ∉ stateValSymBs Ω)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((∀ (dv₀ : DataVal),
        ⌜ρ.getVar (.sym σ) = some (.inl dv₀) ∧
          translatePlaceITree Ω p ρ = LeanDev.ITree.ITree.ret (.inl dv₀)⌝ -∗
        OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) (ρ.setVar (.sym σ₀) dv₀) -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₀) s E Φ) ∧
      (∀ (dv₁ : DataVal),
        ⌜ρ.getVar (.sym σ) = some (.inr dv₁) ∧
          translatePlaceITree Ω p ρ = LeanDev.ITree.ITree.ret (.inr dv₁)⌝ -∗
        OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) (ρ.setVar (.sym σ₁) dv₁) -∗
        LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₁) s E Φ)) -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.matchSum (ofSymbolicPlace p) s₀ s₁)) s E Φ := by
  have hnotfr : ¬ Ω.FreshSym σ := by
    cases hrd with | @mk h _ hl _ =>
    exact fun hfr => hfr (EnvStateITree.containsSym_of_lookup hl (stmt_val_containsSym_of_stripLoans_sym v hsym))
  have hne₀ : σ ≠ σ₀ := fun heq => hnotfr (heq ▸ hfr₀)
  have hne₁ : σ ≠ σ₁ := fun heq => hnotfr (heq ▸ hfr₁)
  iintro Hst Hcont
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1) from rfl]
  iapply LLBC.Iris.lwp_bind_fillItem
  iapply LLBC.Iris.ltwp_to_lwp
  rw [show (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) from rfl]
  iapply LLBC.Iris.ltwp_bind_fillItem
  iapply (ltwp_readPlace_focus_cps hrd hall huniq henv) $$ Hst
  iintro %a %hrf Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
  ihave Hk : (∀ dv₀, ⌜ρ.getVar (.sym σ) = some (.inl dv₀)⌝ -∗
      OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₀) s E Φ) ∧
    (∀ dv₁, ⌜ρ.getVar (.sym σ) = some (.inr dv₁)⌝ -∗
      OwnStateWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env s₁) s E Φ) $$ [Hcont]
  · isplit
    · iintro %dv₀ %hρσ Hst'
      icases Hcont with ⟨Hcont₀, -⟩
      ihave Hst_l := (OwnStateWith.substSym_sum_left hρσ hfr₀ hne₀ hsym_ty hnsymB) $$ Hst'
      iapply Hcont₀ $$ %dv₀ [] Hst_l
      ipureintro; exact ⟨hρσ, stmt_matchSum_sym_translate hrd hsym hall huniq hrf hρσ⟩
    · iintro %dv₁ %hρσ Hst'
      icases Hcont with ⟨-, Hcont₁⟩
      ihave Hst_r := (OwnStateWith.substSym_sum_right hρσ hfr₁ hne₁ hsym_ty hnsymB) $$ Hst'
      iapply Hcont₁ $$ %dv₁ [] Hst_r
      ipureintro; exact ⟨hρσ, stmt_matchSum_sym_translate hrd hsym hall huniq hrf hρσ⟩
  icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hha, Hpt, Hclose⟩ |
    ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
  · rw [hsym] at hm; rcases hm with ⟨hρσ, hpt, _⟩
    rcases OwnPlainValTy.inv_sum hpt with
      ⟨u_llbc₀, τ₁_llbc, dv₀, rfl, rfl, _, _, _⟩ | ⟨u_llbc₁, τ₀_llbc, dv₁, rfl, rfl, _, _, _⟩
    · iapply (LLBC.Iris.ltwp_sum_tag_left hlu hns) $$ Hha Hpt
      iintro Hpt; iapply lwp_ite_false; imodintro; icases Hk with ⟨Hleft, -⟩
      iapply Hleft $$ %dv₀ %hρσ; iapply Hclose $$ Hpt
    · iapply (LLBC.Iris.ltwp_sum_tag_right hlu hns) $$ Hha Hpt
      iintro Hpt; iapply (lwp_ite_true (n := 1) (by decide)); imodintro; icases Hk with ⟨-, Hright⟩
      iapply Hright $$ %dv₁ %hρσ; iapply Hclose $$ Hpt
  · rw [hsym] at hm; rcases hm with ⟨hρσ, hpt, _⟩
    rcases ShrPlainValTy.inv_sum hpt with
      ⟨u_llbc₀, τ₁_llbc, dv₀, rfl, rfl, _, _, _⟩ | ⟨u_llbc₁, τ₀_llbc, dv₁, rfl, rfl, _, _, _⟩
    · iapply (LLBC.Iris.ltwp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
      iintro Hshr; iapply lwp_ite_false; imodintro; icases Hk with ⟨Hleft, -⟩
      iapply Hleft $$ %dv₀ %hρσ; iapply Hclose $$ Hshr
    · iapply (LLBC.Iris.ltwp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
      iintro Hshr; iapply (lwp_ite_true (n := 1) (by decide)); imodintro; icases Hk with ⟨-, Hright⟩
      iapply Hright $$ %dv₁ %hρσ; iapply Hclose $$ Hshr

private theorem case_matchSum {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω : LLBCSharp.State} {p : Place} {s₀ s₁ s : Stmt} {v : Val}
    {S : List (Outcome × LLBCSharp.State)} {K : List (ContITree Eff R)} {k : ContITree Eff R}
    (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K k -∗
      StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.matchSum p s₀ s₁) S K k := by
  obtain ⟨isLeft, v', τ, htag, hs⟩ : ∃ (isLeft : Bool) (v' : Val) (τ : LLBCSharp.Ty),
      v.stripLoans = (if isLeft then .left v' τ else .right v' τ) ∧ s = if isLeft then s₀ else s₁ := by
    rcases hbranch with ⟨v', τ₁, h1, h2⟩ | ⟨v', τ₀, h1, h2⟩
    · exact ⟨true, v', τ₁, h1, h2⟩
    · exact ⟨false, v', τ₀, h1, h2⟩
  subst hs
  istart
  iintro Hih
  irevert Hih; unfold StmtGoal
  iintro Hih #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply (lwp_matchSum_tag_sound isLeft hread htag hwf.wf.allUniqueAbs hwf.uniqueLoanShr henv) $$ Hown
  iintro Hown'
  rw [show (if isLeft = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
    ofSymbolicStmt (if isLeft = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
  ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L, S_ctx, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    · iexact Hown'
  irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
  ihave Hres_wp := Hih $$ HAll %ρ %Φ_panic %Ψ %hwf Hfr' Hwp
  iexact Hres_wp

private theorem case_matchSymbolic {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω : LLBCSharp.State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × LLBCSharp.State)} {K₀ K₁ : List (ContITree Eff R)}
    {k₀ k₁ : ContITree Eff R}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ k₀) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ k₀ -∗
      StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) s₁ S₁ K₁ k₁ -∗
      StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (fun ρ => LeanDev.ITree.ITree.bind (translatePlaceITree Ω p ρ) fun
          | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
          | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
          | _ => LeanDev.ITree.ITree.ub) := by
  have hnf : ¬ Ω.FreshSym σ := by
    cases hread with | @mk h _ hl _ =>
    exact fun hfr => hfr (EnvStateITree.containsSym_of_lookup hl (stmt_val_containsSym_of_stripLoans_sym v hsym))
  have hne₀ : σ₀ ≠ σ := fun e => hnf (e ▸ hfresh₀)
  have hne₁ : σ₁ ≠ σ := fun e => hnf (e ▸ hfresh₁)
  have hle_w : ∀ (σ₂ : SymId) (τ₂ τ₃ : LLBCSharp.Ty) (w : Val), Ω.FreshSym σ₂ →
      (w = (Val.sym σ₂ τ₂).left τ₃ ∨ w = (Val.sym σ₂ τ₂).right τ₃) →
      ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ') := by
    intro σ₂ τ₂ τ₃ w hfr hw σ'
    by_cases heq : σ' = σ₂
    · subst heq; rcases hw with rfl | rfl <;> exact ⟨by simp [Val.countSym], fun _ => hfr⟩
    · rcases hw with rfl | rfl <;>
        exact ⟨by simp [Val.countSym, beq_false_of_ne heq], fun hc => by simp [Val.countSym, beq_false_of_ne heq] at hc⟩
  istart
  iintro Hih₀ Hih₁
  irevert Hih₀ Hih₁; unfold StmtGoal
  iintro Hih₀ Hih₁ #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  have hsym_ty := stateHasSymTy_of_readPlace_sym hwf.wf hread hsym
  have hnsymB : σ ∉ stateValSymBs Ω := pw_not_mem_stateValSymBs_of_readPlace_sym hwf.wf hread hsym
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply (lwp_matchSum_sym_sound hread hsym hfresh₀ hfresh₁ hsym_ty hnsymB hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr henv) $$ Hown
  isplit
  · iintro %dv₀ ⟨%hρσ, %hwp_eq⟩ Hown'
    let ρ₀ := ρ.setVar (.sym σ₀) dv₀
    have hpin₀ : ExtSymCtxPin S_sym_ext S_sym (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) :=
      extSymCtxPin_of_substSym hpin fun σ' sr hs => by
        obtain ⟨⟨A, hA, _, _, hp⟩, _, _, _⟩ := hpin σ' sr hs
        have hne : σ' ≠ σ₀ := fun e => hfresh₀ (e ▸ state_containsSym_of_projBorrows hA hp)
        simp [Val.containsSym, beq_false_of_ne hne]
    ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext
        (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) ρ₀ S_sym_ext $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L, S_ctx, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
      isplitl []; · ipureintro; exact hpin₀
      · iexact Hown'
    obtain ⟨hpwf, hu, hclean, hnr, _⟩ := State.substSym_wf_gen (w := (Val.sym σ₀ τ₀).left τ₁)
      hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hsym_ty rfl (by simp [Val.sizeof, Val.ty, Ty.sizeof])
      (by simp [Val.countSym, beq_false_of_ne hne₀.symm]) (hle_w σ₀ τ₀ τ₁ _ hfresh₀ (.inl rfl))
    obtain ⟨henv_bor, hshr_bor⟩ := State.substSym_preserves_borrowsHaveLoan
      (σ := σ) (w := (Val.sym σ₀ τ₀).left τ₁) hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan rfl
    have hproj₀ : StateProjWF (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) :=
      pw_stateProjWF_of_substSym_plain hwf.projWF rfl hnsymB hsym_ty.2 (fun σ' τ' ht => by
        simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
        rcases ht with ⟨rfl, rfl⟩; exact hfresh₀)
    icases (ReorgWF.of_frame_and_abs hpwf hu hclean (Or.inr henv_bor) hshr_bor
      (absSymWT_substSym_left hwf hρσ hfresh₀ hsym_ty) (hnr hwf.noNestedRef.2) hproj₀
      (fun A' hA' => by
        obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
        exact hwf.noPendingProjs A hA)
      (fun A' hA' => by
        obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
        exact hwf.noWaitsOn A hA)) $$ Hfr' with ⟨%hwf₀, Hfr'⟩
    irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
    irevert Hwp; rw [hwp_eq, LeanDev.ITree.bind_ret]; dsimp only; iintro Hwp
    ihave Hw := Hih₀ $$ HAll %ρ₀ %Φ_panic %Ψ %hwf₀ Hfr' Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr
  · iintro %dv₁ ⟨%hρσ, %hwp_eq⟩ Hown'
    let ρ₁ := ρ.setVar (.sym σ₁) dv₁
    have hpin₁ : ExtSymCtxPin S_sym_ext S_sym (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) :=
      extSymCtxPin_of_substSym hpin fun σ' sr hs => by
        obtain ⟨⟨A, hA, _, _, hp⟩, _, _, _⟩ := hpin σ' sr hs
        have hne : σ' ≠ σ₁ := fun e => hfresh₁ (e ▸ state_containsSym_of_projBorrows hA hp)
        simp [Val.containsSym, beq_false_of_ne hne]
    ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext
        (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) ρ₁ S_sym_ext $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L, S_ctx, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
      isplitl []; · ipureintro; exact hpin₁
      · iexact Hown'
    obtain ⟨hpwf, hu, hclean, hnr, _⟩ := State.substSym_wf_gen (w := (Val.sym σ₁ τ₁).right τ₀)
      hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hsym_ty rfl (by simp [Val.sizeof, Val.ty, Ty.sizeof])
      (by simp [Val.countSym, beq_false_of_ne hne₁.symm]) (hle_w σ₁ τ₁ τ₀ _ hfresh₁ (.inr rfl))
    obtain ⟨henv_bor, hshr_bor⟩ := State.substSym_preserves_borrowsHaveLoan
      (σ := σ) (w := (Val.sym σ₁ τ₁).right τ₀) hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan rfl
    have hproj₁ : StateProjWF (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) :=
      pw_stateProjWF_of_substSym_plain hwf.projWF rfl hnsymB hsym_ty.2 (fun σ' τ' ht => by
        simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at ht
        rcases ht with ⟨rfl, rfl⟩; exact hfresh₁)
    icases (ReorgWF.of_frame_and_abs hpwf hu hclean (Or.inr henv_bor) hshr_bor
      (absSymWT_substSym_right hwf hρσ hfresh₁ hsym_ty) (hnr hwf.noNestedRef.2) hproj₁
      (fun A' hA' => by
        obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
        exact hwf.noPendingProjs A hA)
      (fun A' hA' => by
        obtain ⟨A, hA, rfl⟩ := State.mem_substSym_abs.mp hA'
        exact hwf.noWaitsOn A hA)) $$ Hfr' with ⟨%hwf₁, Hfr'⟩
    irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
    irevert Hwp; rw [hwp_eq, LeanDev.ITree.bind_ret]; dsimp only; iintro Hwp
    ihave Hw := Hih₁ $$ HAll %ρ₁ %Φ_panic %Ψ %hwf₁ Hfr' Hwp
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hbr; iapply (BranchPost.mono_append_right heval₀.length_eq); iexact Hbr

private theorem case_output {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω : LLBCSharp.State} {p : Place} {v v' : Val} {k : ContITree Eff R}
    (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω (.output p) [(.unit, Ω)] [k] k := by
  istart; unfold StmtGoal
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.ltwp_to_lwp
  iapply (stmt_output_sound hread hcopy hwf.wf.allUniqueAbs hwf.uniqueLoanShr henv) $$ Hown
  iintro Hown'
  ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L, S_ctx, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    · iexact Hown'
  unfold BranchPost; iright; iexists 0, (by simp), (by simp), ρ
  simp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, by simp, hwf⟩
  isplitl [Hfr']; · iexact Hfr'
  iexact Hwp

private theorem case_assign {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' Ω'' : LLBCSharp.State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val}
    {u : Unnamed} {k : ContITree Eff R}
    (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p) (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω'.update h v = some Ω'') (hfresh : Ω''.get? (.unnamed u) = none)
    (hsize_p : v_p.sizeof = p.ty.sizeof) (hsize_v : v.sizeof = p.ty.sizeof) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω (.assign p rv)
        [(.unit, Ω''.set (.unnamed u) v_p)] [k] (applyAssignITree Ω p rv v v_p u k) := by
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have habs_fin_eq : (Ω''.set (.unnamed u) v_p).abs = Ω'.abs := by
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]
  have hnone' : Ω' (.unnamed u) = none := State.update_get?_none_of_none hupd hfresh
  have habs_facts := assign_abs_facts (v_p := v_p) (u := u) hrv hres hupd
  istart; unfold StmtGoal
  iintro #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  obtain ⟨hu', _⟩ := EvalRval.preserves_loanShr hrv hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hpwf_fin, hu_fin, hclean_fin⟩ :=
    assign_wf_gen hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hrv hres hlook hupd hfresh
  obtain ⟨henv_bor', hshr_bor', _, hv_bor⟩ :=
    EvalRval.preserves_borrowsHaveLoan hrv hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨henv_bor_fin, hshr_bor_fin⟩ :=
    assign_write_borrowsHaveLoan hu' henv_bor' hshr_bor' hlook hupd hfresh hnotAbs hv_bor
  icases OwnStateFrameAt.extract_semWF hwf $$ Hfr with ⟨%hrho, Hfr⟩
  obtain ⟨ρ', hrv_env⟩ := EvalRval.exists_envI (S₀ := { Ω := Ω, ρ := ρ }) hrv hrho
  simp only [EnvStateITree.stepTo] at hrv_env
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  icases OwnStateWith.keep_pure_dom $$ Hown with ⟨Hown, %hq_bor, _⟩
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.lwp_fupd
  iapply LLBC.Iris.ltwp_to_lwp
  iapply (stmt_assign_sound hrv_env hres hlook hoverwrite hupd hfresh hsize_p hsize_v
    hrho henv hu' (fun hL_ext_dom0 Φ' => by
      iintro Hint HΦ'
      ihave Hst := OwnIntermWith.to_state hL_ext_dom0 $$ Hint
      icases OwnStateWith.absAddrAgree $$ Hst with ⟨Habs, Hst⟩
      ihave Hint := OwnStateWith.to_interm $$ Hst
      iapply (evalRval_sound hrv_env hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
        hwf.sharedLoansBorrowsHaveLoan hrho henv hq_bor
        (fun id w ℓ' hid hc => Or.inr (hwf.envBorrowsHaveLoan id w ℓ' hid hc)) hL_ext_dom0
        hwf.projWF.noKeyPresInValSymBs) $$ Habs Hint HΦ')) $$ Hown
  iintro %L' %S' %S_sym' %uMap' %fracsEnv' %loanFracsEnv' %fracsAbsReq' %fracsAbsOut' %f_pool' %ls_pool' %ρ_final
    ⟨%_, _, %heq_wp, %hS_sym_fin, %habs_projs_eq, %habs_nv_fin⟩ Hown'
  have hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω''.set (.unnamed u) v_p) := by
    intro σ_ext sr hs
    obtain ⟨⟨A, hA, τ, R, hp⟩, hnl, hnv, hss⟩ := hpin σ_ext sr hs
    have hA_sym : A.containsSym σ_ext = Bool.true := by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨.projBorrows σ_ext τ R, hp, by simp [AbsProj.containsSym]⟩
    refine ⟨?_, ?_, habs_nv_fin σ_ext ⟨A, hA, hA_sym⟩ hnv, (hS_sym_fin σ_ext hnv).trans hss⟩
    · obtain ⟨A', hA', hp'⟩ := List.mem_map.mp (habs_projs_eq ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
      exact ⟨A', hA', τ, R, hp' ▸ hp⟩
    · intro A' hA' p hp' hpl hpid
      obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (habs_projs_eq.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA')
      exact hnl B hB p (hpB ▸ hp') hpl hpid
  ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω''.set (.unnamed u) v_p) ρ_final S_sym_ext $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L', S', S_sym', uMap', fracsEnv', loanFracsEnv', fracsAbsReq', fracsAbsOut', f_pool', ls_pool'
    isplitl []; · ipureintro; exact hpin'
    · iexact Hown'
  ihave Hrec := applyAssignITree_recover_abs_symWT habs_facts.1
    (fun σ τ hex => hwf.symWT σ τ (Or.inr hex))
    (fun σ habs => evalRval_abs_disjoint_sym hwf.wf hrv hnone' (by rwa [← habs_fin_eq]))
    heq_wp
  imod Hrec with %habs_sym
  have hproj_fin : StateProjWF (Ω''.set (.unnamed u) v_p) :=
    pw_stateProjWF_of_assign hwf.wf.allUniqueAbs hwf.projWF hrv hres hlook hupd hfresh
  have hnp_fin : ∀ A ∈ (Ω''.set (.unnamed u) v_p).abs, ∀ p ∈ A.projs, p.isPending = Bool.false := by
    intro A hA p hp
    obtain ⟨B, hB, hpB⟩ := List.mem_map.mp (habs_projs_eq.symm ▸ List.mem_map_of_mem (f := RegionAbs.projs) hA)
    exact hwf.noPendingProjs B hB p (hpB ▸ hp)
  have hnw_fin : ∀ A ∈ (Ω''.set (.unnamed u) v_p).abs, A.waitsOn = [] := by
    intro A hA
    have hwaits_eq : (Ω''.set (.unnamed u) v_p).abs.map RegionAbs.waitsOn = Ω.abs.map RegionAbs.waitsOn := by
      rw [habs_fin_eq]; exact evalRval_abs_map_waitsOn hrv
    obtain ⟨B, hB, hwB⟩ := List.mem_map.mp (hwaits_eq.symm ▸ List.mem_map_of_mem (f := RegionAbs.waitsOn) hA)
    rw [← hwB]; exact hwf.noWaitsOn B hB
  icases (ReorgWF.of_frame_and_abs hpwf_fin hu_fin hclean_fin (Or.inr henv_bor_fin) hshr_bor_fin
    habs_sym (habs_facts.2 hwf.noNestedRef.2) hproj_fin hnp_fin hnw_fin) $$ Hfr' with ⟨%hwf_fin, Hfr'⟩
  imodintro
  unfold BranchPost; iright; iexists 0, (by simp), (by simp), ρ_final
  simp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, by simp, hwf_fin⟩
  isplitl [Hfr']; · iexact Hfr'
  irevert Hwp; rw [heq_wp k Φ_panic Ψ]; iintro Hwp; iexact Hwp






private theorem OwnStateFrameAt.restrictToState {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} (hwf : ReorgWF Ω ρ) :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω ρ S_sym_ext ⊢
      ⌜ReorgWF Ω (ρ.restrictToState Ω)⌝ ∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω (ρ.restrictToState Ω) S_sym_ext := by
  iintro Hfr
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  ihave Hown' : OwnStateWith γt E L S_ctx S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool
      qTargets ls_pool L_ext S_ext Ω (ρ.restrictToState Ω) $$ [Hown]
  · iapply (OwnStateWith.congr_env
      (fun _ hnf => SemEnv.getVar_restrictToState_sym Ω ρ (Classical.not_not.mp hnf))
      (fun _ _ hid hnb => SemEnv.getVar_restrictToState_ident Ω ρ hid hnb)
      (fun _ hA => SemEnv.getBack_restrictToState Ω ρ hA))
    iexact Hown
  ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω (ρ.restrictToState Ω) S_sym_ext $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L, S_ctx, S_sym, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin
    · iexact Hown'
  icases (ReorgWF.of_frame_and_abs hwf.wf hwf.uniqueLoanShr hwf.loanShrClean
    (Or.inr hwf.envBorrowsHaveLoan) hwf.sharedLoansBorrowsHaveLoan
    (fun σ τ ⟨A, hA, w, hw, hct⟩ => by
      have hnf : ¬ Ω.FreshSym σ := fun hfr =>
        hfr (Or.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨w, hw, valContainsSym_of_valContainsSymWithTy hct⟩⟩)
      rw [SemEnv.getVar_restrictToState_sym Ω ρ (Classical.not_not.mp hnf)]
      exact hwf.symWT σ τ (Or.inr ⟨A, hA, w, hw, hct⟩))
    hwf.noNestedRef.2 hwf.projWF hwf.noPendingProjs hwf.noWaitsOn) $$ Hfr' with ⟨%hwf_r, Hfr_r⟩
  isplitl []
  · ipureintro; exact hwf_r
  · irevert Hfr_r; unfold OwnStateFrameAt; iintro Hfr_r; iexact Hfr_r

private theorem wp_loop_fupd {hlc : HasLC} {s : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {env : PL.Iris.VarEnv} {body : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (LLBC.Iris.toRuntimeStmt env body) @ s; E {{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (LLBC.Iris.toRuntimeStmt env body)) @ s; E {{ Φ }}
      | .eff (.brk 0) => ▷ Φ .unit
      | .eff (.brk (i + 1)) => ▷ Φ (.eff (.brk i))
      | .eff (.cont 0) => |={E}=> ▷ WP (LLBC.Iris.toRuntimeStmt env (.loop body)) @ s; E {{ Φ }}
      | .eff (.cont (i + 1)) => ▷ Φ (.eff (.cont i))
      | .eff .panic => ▷ Φ (.eff .panic)
      | .eff .ret => ▷ Φ (.eff .ret) }} ⊢
      WP (LLBC.Iris.toRuntimeStmt env (.loop body)) @ s; E {{ Φ }} := by
  simp only [LLBC.Iris.toRuntimeStmt_loop]
  rw [← show (PL.Iris.EctxItem.loop (LLBC.Iris.toRuntimeStmt env body)).fillItem
      (LLBC.Iris.toRuntimeStmt env body) =
      .loop (LLBC.Iris.toRuntimeStmt env body) (LLBC.Iris.toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.wp_bind_fillItem (.loop (LLBC.Iris.toRuntimeStmt env body)))
  iapply wp_wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.wp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.wp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero =>
        iapply (ProgramLogic.wp_pure_step_fupd (s := s) (E := E) E (n := 1)
          (e₁ := PL.Iris.Expr.loop (.val (.eff (.cont 0))) (LLBC.Iris.toRuntimeStmt env body))
          (e₂ := PL.Iris.Expr.loop (LLBC.Iris.toRuntimeStmt env body) (LLBC.Iris.toRuntimeStmt env body)) trivial)
        simp only [step_fupdN]
        imod Hw; imodintro; iintro !>; imodintro; iintro _; iexact Hw
      | succ i => iapply PL.Iris.wp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.wp_loop_panic $$ Hw
    | ret => iapply PL.Iris.wp_loop_ret $$ Hw

private theorem lwp_loop_fupd {hlc : HasLC} {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {env : PL.Iris.VarEnv} {body : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env body) s E (fun w =>
      match w with
      | .val v => LLBC.Iris.LWP γt (PL.Iris.Expr.loop (.val (.val v)) (LLBC.Iris.toRuntimeStmt env body)) s E Φ
      | .eff (.brk 0) => iprop(▷ Φ .unit)
      | .eff (.brk (i + 1)) => iprop(▷ Φ (.eff (.brk i)))
      | .eff (.cont 0) => LLBC.Iris.LUpd γt E iprop(|={E}=> ▷ LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.loop body)) s E Φ)
      | .eff (.cont (i + 1)) => iprop(▷ Φ (.eff (.cont i)))
      | .eff .panic => iprop(▷ Φ (.eff .panic))
      | .eff .ret => iprop(▷ Φ (.eff .ret))) ⊢
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.loop body)) s E Φ := by
  unfold LLBC.Iris.LWP LLBC.Iris.LUpd
  iintro Hbody Hth
  iapply wp_loop_fupd
  iapply wp_wand $$ (Hbody $$ Hth)
  iintro %w ⟨Hth, Hw⟩
  cases w with
  | val v => iapply Hw $$ Hth
  | eff eff =>
    cases eff with
    | brk i => cases i <;> (iintro !>; iframe Hth Hw)
    | cont i =>
      cases i with
      | zero =>
        ihave Hupd := Hw $$ Hth
        imod Hupd with ⟨Hth, Hloop⟩
        imod Hloop with Hloop
        imodintro; iintro !>; iapply Hloop $$ Hth
      | succ i => iintro !>; iframe Hth Hw
    | panic => iintro !>; iframe Hth Hw
    | ret => iintro !>; iframe Hth Hw

private theorem case_loopFixpoint {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {P_rel : ∀ {R : Type} {Ω_l Ω_r : LLBCSharp.State} {k_r k_l : ContITree Eff R},
      StateRelITree Ω_l Ω_r k_r k_l → Prop}
    (hStateRel : StateRelSoundProp GF Eff P_rel)
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω_inv : LLBCSharp.State} {s : Stmt} {S_body S_exit S : List (Outcome × LLBCSharp.State)}
    {K_body : List (ContITree Eff (SemEnv Eff ⊕ (Nat × SemEnv Eff)))}
    {K_exit K : List (ContITree Eff R)}
    {k_body : ContITree Eff (SemEnv Eff ⊕ (Nat × SemEnv Eff))} {k_loop : ContITree Eff R}
    (hinit : StateRelITree Ω₀ Ω_inv (fun ρ => buildLoopITree k_body K_exit (ρ.restrictToState Ω_inv)) k_loop)
    (hinit_nn : P_rel hinit)
    (_hlen_body : S_body.length = K_body.length)
    (hinv : ∀ (i : Nat) (hi : i < S_body.length),
      (∃ (_hs_c : (S_body[i]'hi).1 = .cont 0)
        (hrel : StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv)))
          (K_body[i]'(by omega))), P_rel hrel) ∨
      (∃ (j : Nat) (hj : j < S_exit.length),
        S_body[i]'hi = S_exit[j]'hj ∧
        K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2))))
    (hcont : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit)
    (ih_b : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
      Ω_inv s S_body K_body k_body)
    (ih_c : ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
      S_exit s S K K_exit) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
      Ω₀ (.loop s) S K k_loop := by
  unfold StmtGoal at ih_b ⊢; unfold LoopContGoal at ih_c
  iintro #HAll %ρ₀ %Φ_panic %Ψ %hwf₀ Hfr₀ Hwp₀
  have hlen_exit := (SymEvalLoopContITree.length_eq hcont).1
  iapply LLBC.Iris.LUpd_lwp
  imod (hStateRel hsub hinit hinit_nn hwf₀) $$ Hfr₀ Hwp₀ with ⟨%ρ_inv, %hwf_inv, Hfr_inv, Hwp_inv⟩
  iapply LLBC.Iris.LUpd_intro
  let Φ_step : (SemEnv Eff ⊕ (Nat × SemEnv Eff)) → IProp GF := fun
    | .inl ρ' => iprop(▷ LeanDev.ITree.Iris.wpMWith E Φ_panic (buildLoopITree k_body K_exit ρ') Ψ)
    | .inr (j, ρ_exit) =>
      match K_exit[j]? with
      | some k_j => LeanDev.ITree.Iris.wpMWith E Φ_panic (k_j ρ_exit) Ψ
      | none => iprop(|={E}=> Φ_panic)
  ihave Hloop : ∀ (ρ_cur : SemEnv Eff),
      ⌜ReorgWF Ω_inv ρ_cur⌝ -∗
      OwnStateFrameAt γt E bMap qTargets L_ext S_ext Ω_inv ρ_cur S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic (buildLoopITree k_body K_exit ρ_cur) Ψ -∗
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.loop (ofSymbolicStmt s))) st E
        (fun w => BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext S K Φ_panic Ψ w) $$ []
  · iloeb as IH
    iintro %ρ_cur %hwf_cur Hfr_cur Hwp_cur
    iapply LLBC.Iris.lwp_fupd; iapply lwp_loop_fupd
    irevert Hwp_cur
    rw [show LeanDev.ITree.Iris.wpMWith E Φ_panic (buildLoopITree k_body K_exit ρ_cur) Ψ =
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_body ρ_cur) Φ_step from
      wpWith_buildLoopITree_unfold _ E Φ_panic k_body K_exit ρ_cur Ψ]
    iintro Hwp_cur
    ihave Hb := ih_b $$ HAll %ρ_cur %Φ_panic %Φ_step %hwf_cur Hfr_cur Hwp_cur
    iapply LLBC.Iris.lwp_wand $$ Hb
    iintro %w Hbr
    icases BranchPost.to_or $$ Hbr with
      (⟨%hw, HΦ⟩ | ⟨%i, %hi, %hk_b, %ρ', ⟨%hw, %hne_p, %hwf'⟩, Hfr', Hwp'⟩)
    · subst hw; iintro !> !>
      unfold BranchPost; ileft; isplitl []
      · ipureintro; rfl
      · iexact HΦ
    · rcases hinv i hi with ⟨hs_c, hrel, hrel_nn⟩ | ⟨j, hj, hs_eq, hk_eq⟩
      · rw [hs_c] at hw; subst hw; dsimp only [outcomeToRtVal]
        imod (hStateRel hsub hrel hrel_nn hwf') $$ Hfr' Hwp' with ⟨%ρ'', %hwf'', Hfr'', Hwp''⟩
        iapply LLBC.Iris.LUpd_intro
        irevert Hwp''
        dsimp only [LeanDev.ITree.Iris.wpMWith]
        rw [LeanDev.ITree.Iris.wpWith_ret]
        iintro Hwp''
        imod Hwp''
        icases OwnStateFrameAt.restrictToState hwf'' $$ Hfr'' with ⟨%hwf_r, Hfr_r⟩
        imodintro; iintro !>
        ihave Hn := IH $$ %(ρ''.restrictToState Ω_inv) %hwf_r Hfr_r Hwp''
        iapply LLBC.Iris.lwp_wand $$ Hn
        iintro %w' H; imodintro; iexact H
      · have hne_u : (S_exit[j]'hj).1 ≠ .unit := loopCont_ne_unit hcont j hj
        have hout_eq := congrArg Prod.fst hs_eq
        have hres_eq := congrArg Prod.snd hs_eq
        rw [hout_eq] at hw hne_p; rw [hres_eq] at hwf'
        irevert Hfr' Hwp'; rw [hres_eq, hk_eq]; iintro Hfr' Hwp'
        have hjK : j < K_exit.length := by omega
        irevert Hwp'
        dsimp only [LeanDev.ITree.Iris.wpMWith]
        rw [LeanDev.ITree.Iris.wpWith_ret]
        dsimp only [Φ_step]
        rw [List.getElem?_eq_getElem hjK]
        iintro Hwp'
        icases OwnStateFrameAt.restrictToState hwf' $$ Hfr' with ⟨%hwf_e, Hfr_e⟩
        let ρ_e := ρ'.restrictToState (S_exit[j]'hj).2
        cases hr_j : (S_exit[j]'hj).1 with
        | unit => exact absurd hr_j hne_u
        | panic => exact absurd hr_j hne_p
        | cont k_idx => cases k_idx with
          | zero =>
            rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
            iapply LLBC.Iris.LUpd_intro
            imod Hwp'; imodintro; iintro !>
            ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %Φ_panic %Ψ
              %(⟨by simp [hr_j], by simp [hr_j], hwf_e⟩) Hfr_e Hwp'
            irevert Hc; rw [hr_j]; dsimp only; iintro Hc
            iapply LLBC.Iris.lwp_wand $$ Hc
            iintro %w' H; imodintro; iexact H
          | succ k_idx =>
            rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
            iintro !>; imod Hwp'; imodintro
            ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %Φ_panic %Ψ
              %(⟨by simp [hr_j], by simp [hr_j], hwf_e⟩) Hfr_e Hwp'
            irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc
        | ret =>
          rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
          iintro !>; imod Hwp'; imodintro
          ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %Φ_panic %Ψ
            %(⟨by simp [hr_j], by simp [hr_j], hwf_e⟩) Hfr_e Hwp'
          irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc
        | brk k_idx => cases k_idx <;> (
          rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
          iintro !>; imod Hwp'; imodintro
          ihave Hc := ih_c $$ HAll %j %hj %hjK %ρ_e %Φ_panic %Ψ
            %(⟨by simp [hr_j], by simp [hr_j], hwf_e⟩) Hfr_e Hwp'
          irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc)
  · dsimp only [ofSymbolicStmt]
    icases OwnStateFrameAt.restrictToState hwf_inv $$ Hfr_inv with ⟨%hwf_r, Hfr_r⟩
    ihave Hres := Hloop $$ %(ρ_inv.restrictToState Ω_inv) %hwf_r Hfr_r Hwp_inv
    iexact Hres

private def overrideLoanMap (L : LLBCSharp.Loan → LLBC.Loan)
    (pairs : List (LLBCSharp.Loan × LLBC.Loan)) (ℓ : LLBCSharp.Loan) : LLBC.Loan :=
  match pairs.find? (fun p => p.1 == ℓ) with
  | some p => p.2
  | none => L ℓ

private theorem overrideLoanMap_mem {L : LLBCSharp.Loan → LLBC.Loan}
    {pairs : List (LLBCSharp.Loan × LLBC.Loan)} (hnd : (pairs.map Prod.fst).Nodup)
    {p : LLBCSharp.Loan × LLBC.Loan} (hp : p ∈ pairs) :
    overrideLoanMap L pairs p.1 = p.2 := by
  induction pairs with
  | nil => cases hp
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [overrideLoanMap]
    · have hne : q.1 ≠ p.1 := fun h => hnd.1 ⟨p, hp', h.symm⟩
      simp only [overrideLoanMap, List.find?_cons, beq_false_of_ne hne]
      exact ih hnd.2 hp'

private theorem overrideLoanMap_not_mem {L : LLBCSharp.Loan → LLBC.Loan}
    {pairs : List (LLBCSharp.Loan × LLBC.Loan)} {ℓ : LLBCSharp.Loan}
    (hnot : ℓ ∉ pairs.map Prod.fst) : overrideLoanMap L pairs ℓ = L ℓ := by
  induction pairs with
  | nil => rfl
  | cons q rest ih =>
    have hne : q.1 ≠ ℓ := fun h => hnot (by simp [h])
    simp only [overrideLoanMap, List.find?_cons, beq_false_of_ne hne]
    exact ih (fun hm => hnot (by simp [hm]))

private theorem absMutLoanInputs_map {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ (slots : List (LLBCSharp.Loan × Ty)) (hvs : List DataVal),
      absMutLoanInputs (GF := GF) γt id (slots.map fun p => (L p.1, p.2)) hvs =
        absMutLoanInputs γt L slots hvs
  | [], [] => rfl
  | _ :: _, [] | [], _ :: _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    simp only [List.map_cons, absMutLoanInputs, id_eq, absMutLoanInputs_map rest hvs]

private theorem absMutBorrowOutputs_map {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ (slots : List (LLBCSharp.Loan × Ty)) (hvs : List DataVal),
      absMutBorrowOutputs (GF := GF) γt id (slots.map fun p => (L p.1, p.2)) hvs =
        absMutBorrowOutputs γt L slots hvs
  | [], [] => rfl
  | _ :: _, [] | [], _ :: _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    simp only [List.map_cons, absMutBorrowOutputs, id_eq, absMutBorrowOutputs_map rest hvs]

private theorem wp_call_cps_or_panic {hlc : HasLC} {s : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {env : PL.Iris.VarEnv} {dest : LLBC.Place} {fnName : FunName} {args : List LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    WP (PL.Iris.Expr.call fnName (args.map (LLBC.Iris.toRuntimeOperand env))) @ s ; E
      {{ w_call,
        (⌜w_call = .eff .panic⌝ ∗ Φ (.eff .panic)) ∨
        (∃ vs : PL.PLVal, ⌜w_call = .val vs⌝ ∗
          WP ((LLBC.Iris.toRuntimePlace env dest).store (.val (.val vs))) @ s ; E {{ Φ }}) }} ⊢
      WP (LLBC.Iris.toRuntimeStmt env (.call dest fnName args)) @ s ; E {{ Φ }} := by
  iintro Hwp
  rw [LLBC.Iris.toRuntimeStmt_call,
    ← show (PL.Iris.EctxItem.storeR (LLBC.Iris.toRuntimePlace env dest)).fillItem
        (PL.Iris.Expr.call fnName (args.map (LLBC.Iris.toRuntimeOperand env))) =
      (LLBC.Iris.toRuntimePlace env dest).store
        (PL.Iris.Expr.call fnName (args.map (LLBC.Iris.toRuntimeOperand env))) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (LLBC.Iris.toRuntimePlace env dest)))
  iapply wp_wand $$ Hwp
  iintro %w_call (⟨%hw, HΦ⟩ | ⟨%vs, %hw, Hst⟩)
  · subst hw; dsimp only [PL.Iris.EctxItem.fillItem]
    rw [← show (PL.Iris.EctxItem.storeR (LLBC.Iris.toRuntimePlace env dest)).fillItem (.val (.eff .panic)) =
        (LLBC.Iris.toRuntimePlace env dest).store (.val (.eff .panic)) from rfl]
    iapply (PL.Iris.wp_bubble_eff (Ki := .storeR _) rfl)
    iintro !>; iexact HΦ
  · subst hw; dsimp only [PL.Iris.EctxItem.fillItem]; iexact Hst

private theorem lwp_call_cps_or_panic {hlc : HasLC} {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {env : PL.Iris.VarEnv} {dest : LLBC.Place} {fnName : FunName} {args : List LLBC.Operand}
    {Φ : PL.Iris.RtVal → IProp GF} :
    LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (args.map (LLBC.Iris.toRuntimeOperand env))) s E
      (fun w_call => iprop(
        (⌜w_call = .eff .panic⌝ ∗ Φ (.eff .panic)) ∨
        (∃ vs : PL.PLVal, ⌜w_call = .val vs⌝ ∗
          LLBC.Iris.LWP γt ((LLBC.Iris.toRuntimePlace env dest).store (.val (.val vs))) s E Φ))) ⊢
      LLBC.Iris.LWP γt (LLBC.Iris.toRuntimeStmt env (.call dest fnName args)) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro Hwp Hth
  iapply wp_call_cps_or_panic
  iapply wp_wand $$ (Hwp $$ Hth)
  iintro %w_call ⟨Hth, (⟨%hw, HΦ⟩ | ⟨%vs, %hw, Hst⟩)⟩
  · ileft; isplitl []; · ipureintro; exact hw
    · iframe Hth HΦ
  · iright; iexists vs; isplitl []; · ipureintro; exact hw
    · iapply Hst $$ Hth

private theorem forall₂_map_eq_of_fst_snd {L' : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {xs ys : List (LLBCSharp.Loan × Ty)},
      List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2) xs ys →
      xs.map (fun p => (L' p.1, p.2)) = ys
  | _, _, .nil => rfl
  | _, _, .cons ⟨h1, h2⟩ hrest => by simp [h1, h2, forall₂_map_eq_of_fst_snd hrest]

private theorem callSymbolic_zip_borrowMut_match {L' : LLBCSharp.Loan → LLBC.Loan} {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {argVals : List Val} {params : List (Var × Ty)} {A_in_r : List Val}
      {projs_in_r : List AbsProj} {arg_llbcs : List LLBC.Val},
      ProjInputs r paramKP idx argVals (params.map Prod.snd) A_in_r projs_in_r →
      List.Forall₂ (fun v_τ v_l => ∀ u_in ps, ProjInput r v_τ.2.1 v_τ.1 v_τ.2.2 u_in ps →
        List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2)
          ((u_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2.2 v_l))
        (argVals.zip ((params.map Prod.snd).mapIdx fun off τ => (keyPresRegionsFor paramKP (idx + off), τ)))
        arg_llbcs →
      List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2)
        ((A_in_r.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
        ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
  | _, [], [], _, _, _, hin, .nil => by cases hin; exact .nil
  | _, [], _ :: _, _, _, _, hin, _ => by cases hin
  | _, _ :: _, [], _, _, _, hin, _ => by cases hin
  | _, _ :: _, _ :: _, _, _, [], _, hfa => by
    simp only [List.map_cons, List.mapIdx_cons, List.zip_cons_cons] at hfa; cases hfa
  | idx, v :: vs, p :: ps, _, _, vl :: vls, .cons hpi_hd hpi_tl, hfa => by
    simp only [List.map_cons, List.mapIdx_cons, Nat.add_zero, List.zip_cons_cons] at hfa
    cases hfa with
    | cons hfa_hd hfa_tl =>
      have hfa_tl' : List.Forall₂ (fun v_τ v_l => ∀ u_in ps, ProjInput r v_τ.2.1 v_τ.1 v_τ.2.2 u_in ps →
          List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2)
            ((u_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2.2 v_l))
          (vs.zip ((ps.map Prod.snd).mapIdx fun off τ => (keyPresRegionsFor paramKP ((idx + 1) + off), τ)))
          vls := by
        simpa only [Nat.add_assoc, Nat.add_comm 1] using hfa_tl
      simp only [List.flatMap_append, List.zip_cons_cons, List.flatMap_cons]
      exact List.Forall₂.append (hfa_hd _ _ hpi_hd) (callSymbolic_zip_borrowMut_match hpi_tl hfa_tl')

private theorem callSymbolic_resolvePlace_here_eq_var {Ω : LLBCSharp.State} {p : Place} {h : Hole}
    (hr : ResolvePlace Ω .mut p h) (hh : holeToValHole h = .here) :
    ∃ τp, p = .var p.rootVar τp ∧ h = .id (.var p.rootVar) := by
  cases hr with
  | base _ => exact ⟨_, rfl, rfl⟩
  | projPairFst | projPairSnd | projSumLeft | projSumRight | derefMutBorrow => cases hh

private theorem ProjOutput.valHasNoLoanShr_and_noLoanMut {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} (h : ProjOutput Ω τ v_out A_out) :
    valHasNoLoanShr v_out = Bool.true ∧ ∀ ℓ, v_out.containsLoanMut ℓ = Bool.false := by
  induction h with
  | symbolic => exact ⟨rfl, fun _ => rfl⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨by simp [valHasNoLoanShr, ih₀.1, ih₁.1],
      fun ℓ => by simp [Val.containsLoanMut, ih₀.2 ℓ, ih₁.2 ℓ]⟩
  | shared => exact ⟨rfl, fun _ => rfl⟩
  | «mut» | symProj => exact ⟨rfl, fun _ => rfl⟩




private theorem state_lookup_pushAbsList_of_insideAbs_false (Ω : LLBCSharp.State) (As : List RegionAbs) :
    ∀ {h : Hole}, h.insideAbs = Bool.false → (Ω.pushAbsList As).lookup h = Ω.lookup h
  | .id _, _ => rfl
  | .abs _ _, habs => by simp [Hole.insideAbs] at habs
  | .step h' δ, habs => by
    simp only [Hole.insideAbs] at habs
    cases δ <;> simp only [State.lookup, state_lookup_pushAbsList_of_insideAbs_false Ω As habs]

private theorem resolvePlace_pushAbsList_of_ne_imm {Ω : LLBCSharp.State} {As : List RegionAbs}
    {k : Cap} {p : Place} {h : Hole} (hk : k ≠ .imm) (hr : ResolvePlace (Ω.pushAbsList As) k p h) :
    ResolvePlace Ω k p h := by
  refine (@ResolvePlace.rec (Ω.pushAbsList As)
    (fun k p h _ => k ≠ .imm → h.insideAbs = Bool.false ∧ ResolvePlace Ω k p h)
    (fun k p h _ => k ≠ .imm → h.insideAbs = Bool.false ∧ ResolvePlaceIn Ω k p h)
    (fun {k' x τ} hdom _ => ⟨rfl, .base (by simpa [State.inDom, State.pushAbsList, State.get?] using hdom)⟩)
    (fun _ hlook ih hk' => ⟨(ih hk').1, .projPairFst (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false Ω As (ih hk').1])⟩)
    (fun _ hlook hfst ih hk' => ⟨(ih hk').1, .projPairSnd (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false Ω As (ih hk').1]) hfst⟩)
    (fun _ hlook ih hk' => ⟨(ih hk').1, .projSumLeft (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false Ω As (ih hk').1])⟩)
    (fun _ hlook ih hk' => ⟨(ih hk').1, .projSumRight (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false Ω As (ih hk').1])⟩)
    (fun hkm _ hlook ih hk' => ⟨(ih hk').1, .derefMutBorrow hkm (ih hk').2
      (by rwa [← state_lookup_pushAbsList_of_insideAbs_false Ω As (ih hk').1])⟩)
    (fun _ _ _ _ hk' => absurd rfl hk')
    (fun _ ih hk' => ⟨(ih hk').1, .sub (ih hk').2⟩)
    (fun _ _ _ hk' => absurd rfl hk') _ _ _ hr hk).2

private theorem ProjInput.containsLoan_of_borrowMut {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {u_in : List Val} {projs : List AbsProj},
      ProjInput r kpRegions v τ u_in projs →
      ∀ q ∈ (u_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys, v.containsLoan q.1 = Bool.true
  | _, _, _, _, .ignore _, _, hq => by cases hq
  | _, _, _, _, .pair h₀ h₁, q, hq => by
    simp only [List.flatMap_append, List.mem_append] at hq
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact hq.elim (fun h => .inl (ProjInput.containsLoan_of_borrowMut h₀ q h))
      (fun h => .inr (ProjInput.containsLoan_of_borrowMut h₁ q h))
  | _, _, _, _, .sumLeft h₀ _ _, q, hq => by
    simpa [Val.containsLoan] using ProjInput.containsLoan_of_borrowMut h₀ q hq
  | _, _, _, _, .sumRight h₁ _ _, q, hq => by
    simpa [Val.containsLoan] using ProjInput.containsLoan_of_borrowMut h₁ q hq
  | _, _, _, _, .shared _, _, hq => by cases hq
  | _, _, _, _, .sharedOpaque _ _ _ _, _, hq => by
    split at hq <;> cases hq
  | _, _, _, _, .mut _, q, hq => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Val.flattenProjInput, activeBorrowMutTys, List.mem_singleton] at hq
    subst hq; simp [Val.containsLoan]
  | _, _, _, _, .mutKeyPres _ _ _ _ _ _ _ _, q, hq => by
    split at hq
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Val.flattenProjInput, activeBorrowMutTys, List.mem_singleton] at hq
      subst hq; simp [Val.containsLoan]
    · cases hq
  | _, _, _, _, .symProj _ _ _ _ _, _, hq => by cases hq

private theorem ProjInput.projBorrowsData_eq_nil_of_hasMutBorrows_false {r : RegionVar}
    {kpRegions : List RegionVar} {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInput r kpRegions v τ vals projs) (hnoMut : τ.hasMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | ignore | shared | sharedOpaque => rfl
  | «mut» | mutKeyPres => simp [Ty.hasMutBorrows] at hnoMut
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    simp [List.filterMap_append, ih₀ hnoMut.1, ih₁ hnoMut.2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnoMut
    exact ih hnoMut.2
  | @symProj σ τ_sv τ₀ _ _ _ hhead _ =>
    have hproj_nil := Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false r hnoMut
    have hnone : giveBackDataTy? [r] τ₀ = none := by
      cases τ₀ with
      | adt s =>
        dsimp only [Ty.projMutDataTysAt] at hproj_nil
        cases hgb : giveBackDataTy? [r] (.adt s) with
        | none => rfl
        | some d => rw [hgb] at hproj_nil; cases hproj_nil
      | sum τa τb =>
        dsimp only [Ty.projMutDataTysAt] at hproj_nil
        cases hgb : giveBackDataTy? [r] (.sum τa τb) with
        | none => rfl
        | some d => rw [hgb] at hproj_nil; cases hproj_nil
      | _ => simp [Ty.isSymProjHead] at hhead
    simp [AbsProj.projBorrowsSlotData?, hnone]

private theorem ProjInputs.projBorrowsData_eq_nil_of_hasMutBorrows_false
    {r : RegionVar} {paramKP : List (Nat × List RegionVar)} {idx : Nat}
    {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj}
    (h : ProjInputs r paramKP idx vs τs vals projs)
    (hnoMut : ∀ τ ∈ τs, τ.hasMutBorrows = Bool.false) :
    projs.filterMap AbsProj.projBorrowsSlotData? = [] := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    simp [List.filterMap_append,
      ProjInput.projBorrowsData_eq_nil_of_hasMutBorrows_false hh (hnoMut _ (.head _)),
      ih (fun τ hτ => hnoMut τ (.tail _ hτ))]

private theorem callSymbolic_borrowMutTys_eq_nil_of_hasMut_false {Ω_n : LLBCSharp.State}
    {regions : List RegionVar} {params : List (Var × Ty)} {argVals : List Val}
    {retTy : Ty} {paramKP : List (Nat × List RegionVar)} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions (params.map Prod.snd) argVals retTy paramKP As v_out)
    (hnested : nestedInnerRegionsOf regions (params.map Prod.snd) retTy = [])
    (hm : params.any (fun p => p.2.hasMutBorrows) = Bool.false) :
    ∀ A ∈ As, A.borrowMutDataTys = [] := by
  rcases InstSig.abs_spec hinst hnested with ⟨absIds, A_in, A_out, _, _, _, _, hin, hout, _, _, _, _, rfl⟩
  intro A hA
  rcases List.mem_map.mp hA with ⟨⟨absId, r⟩, hz, rfl⟩
  have hr : r ∈ regions := (List.of_mem_zip hz).2
  have hnoMut : ∀ τ ∈ params.map Prod.snd, τ.hasMutBorrows = Bool.false := by
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨p, hp, rfl⟩
    simp only [List.any_eq_false] at hm
    exact Bool.eq_false_iff.mpr (hm p hp)
  have hbm_in := ProjInputs.activeBorrowsMutData_eq_nil_of_hasMutBorrows_false (hin r hr) hnoMut
  have hbm_out := ProjOutput.activeBorrowsMutData_nil hout r
  have hpb_in := ProjInputs.projBorrowsData_eq_nil_of_hasMutBorrows_false (hin r hr) hnoMut
  have hpb_out := ProjOutput.projBorrowsData_nil hout r
  simp [RegionAbs.borrowMutDataTys, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
    RegionAbs.projBorrowsData, List.flatMap_append, List.filterMap_append,
    hbm_in, hbm_out, hpb_in, hpb_out]

private theorem val_containsSym_expandShrLoans_of_containsSym (As : List RegionAbs) :
    ∀ {v : Val} {σ : SymId}, v.containsSym σ = Bool.true →
      (v.expandShrLoans As).containsSym σ = Bool.true
  | .sym _ _, _, hc | .symB _ _, _, hc => hc
  | .pair _ _, _, hc => by
    simp only [Val.containsSym, Bool.or_eq_true, Val.expandShrLoans] at hc ⊢
    exact hc.imp (val_containsSym_expandShrLoans_of_containsSym As)
      (val_containsSym_expandShrLoans_of_containsSym As)
  | .left _ _, _, hc | .right _ _, _, hc | .borrowMut _ _, _, hc | .loanShr _ _, _, hc => by
    simp only [Val.containsSym, Val.expandShrLoans] at hc ⊢
    exact val_containsSym_expandShrLoans_of_containsSym As hc
  | .lit _, _, hc | .rawPtr _ _ _, _, hc | .bot _, _, hc | .loanMut _ _, _, hc
  | .borrowShr _ _, _, hc | .borrowRes _ _, _, hc | .ignored _, _, hc => by
    simp [Val.containsSym] at hc

private theorem OwnIntermWith.fresh_none_all {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    ∀ ls : List LLBCSharp.Loan, (∀ ℓ ∈ ls, Ω.FreshLoan ℓ) → (∀ ℓ ∈ ls, qTargets ℓ = none) →
      OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
        OwnIntermWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ∗
        ⌜∀ ℓ ∈ ls, f_held ℓ = none ∧ f_pool ℓ = none ∧
          foldEnvFrac Ω.env fracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsOut ℓ = none ∧
          foldEnvFrac Ω.env loanFracsEnv ℓ = none⌝
  | [], _, _ => by
    iintro H; isplitl [H]; · iexact H
    · ipureintro; intro _ h; cases h
  | ℓ :: rest, hfr, hq => by
    iintro H
    icases OwnIntermWith.fresh_none (hfr ℓ (.head _)) (hq ℓ (.head _)) $$ H with ⟨H, %hℓ⟩
    icases OwnIntermWith.fresh_none_all rest (fun ℓ' hm => hfr ℓ' (.tail _ hm))
      (fun ℓ' hm => hq ℓ' (.tail _ hm)) $$ H with ⟨H, %hrest⟩
    isplitl [H]; · iexact H
    · ipureintro; intro ℓ' hm
      exact (List.mem_cons.mp hm).elim (fun heq => heq ▸ hℓ) (fun hm' => hrest ℓ' hm')

private theorem forall₂_overrideLoanMap_aux {L : LLBCSharp.Loan → LLBC.Loan}
    {pairs : List (LLBCSharp.Loan × LLBC.Loan)} {v : Val}
    (hdisj : ∀ ℓ ∈ pairs.map Prod.fst, v.containsLoan ℓ = Bool.false) :
    ∀ {xs : List (LLBCSharp.Loan × Ty)} {ys : List (LLBC.Loan × Ty)},
      (∀ p ∈ xs, v.containsLoan p.1 = Bool.true) →
      List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2) xs ys →
      List.Forall₂ (fun p q => overrideLoanMap L pairs p.1 = q.1 ∧ p.2 = q.2) xs ys
  | [], [], _, .nil => .nil
  | p :: _, q :: _, hmem, .cons ⟨h1, h2⟩ htl =>
    .cons ⟨by
      rw [overrideLoanMap_not_mem (fun hm => by
        have h1' := hmem p (.head _)
        have h2' := hdisj p.1 hm
        rw [h1'] at h2'; cases h2')]
      exact h1, h2⟩
      (forall₂_overrideLoanMap_aux hdisj (fun r hr => hmem r (.tail _ hr)) htl)

private theorem callSymbolic_borrowMut_override {L : LLBCSharp.Loan → LLBC.Loan}
    {pairs : List (LLBCSharp.Loan × LLBC.Loan)} {r : RegionVar} :
    ∀ {argVals : List Val} {paramKP_τs : List (List RegionVar × Ty)} {arg_llbcs : List LLBC.Val},
      (∀ v ∈ argVals, ∀ ℓ ∈ pairs.map Prod.fst, v.containsLoan ℓ = Bool.false) →
      List.Forall₂ (fun v_τ v_l => ∀ u_in ps, ProjInput r v_τ.2.1 v_τ.1 v_τ.2.2 u_in ps →
        List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
          ((u_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2.2 v_l))
        (argVals.zip paramKP_τs) arg_llbcs →
      List.Forall₂ (fun v_τ v_l => ∀ u_in ps, ProjInput r v_τ.2.1 v_τ.1 v_τ.2.2 u_in ps →
        List.Forall₂ (fun p q => overrideLoanMap L pairs p.1 = q.1 ∧ p.2 = q.2)
          ((u_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2.2 v_l))
        (argVals.zip paramKP_τs) arg_llbcs
  | [], _, _, _, .nil => .nil
  | _ :: _, [], _, _, .nil => .nil
  | _ :: _, _ :: _, [], _, h => by cases h
  | v :: vs, τ :: τs, vl :: vls, hdisj, .cons hhd htl =>
    .cons (fun u_in ps hpi => forall₂_overrideLoanMap_aux (hdisj v (.head _))
      (fun q hq => ProjInput.containsLoan_of_borrowMut hpi q hq) (hhd u_in ps hpi))
      (callSymbolic_borrowMut_override (fun w hw => hdisj w (.tail _ hw)) htl)

private theorem exists_mem_zip_of_mem_right {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → ∀ y ∈ ys, ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _, _, hy => by cases hy
  | x :: xs, y :: ys, hlen, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨x, .head _⟩
    · obtain ⟨a, ha⟩ := exists_mem_zip_of_mem_right (Nat.succ.inj hlen) b hb'
      exact ⟨a, .tail _ ha⟩

private theorem callSymbolic_translate_upd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {γt : LLBC.ThreadId} {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {f f_loan : FracMap}
    {Ω₀ Ω_n : LLBCSharp.State} {dest : Place} {h : Hole} {v_root v_p : Val}
    {v_llbc : LLBC.Val} {hv_root hv_ret : DataVal} {ρ_tr : SemEnv Eff} {ρ_abs : DataEnv}
    (hstep : EnvStepRel Ω₀ Ω_n) (hres : ResolvePlace Ω_n .mut dest h)
    (hroot : Ω_n (.var dest.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hρ_root : v_root.isBot = Bool.false → ρ_abs.lookup? (.prog dest.rootVar) = some hv_root)
    (hρ_tr_prog : ρ_tr.getVar (.prog dest.rootVar) = ρ_abs.lookup? (.prog dest.rootVar))
    (hρ_tr_sym : ∀ σ, Ω_n.containsSym σ → ρ_tr.getVar (.sym σ) = ρ_abs.lookup? (.sym σ)) :
    OwnValLoanFrac (GF := GF) γt L' S ρ_abs f f_loan v_root v_llbc hv_root S_sym ⊢
      OwnValLoanFrac γt L' S ρ_abs f f_loan v_root v_llbc hv_root S_sym ∗
      ⌜∃ hv_upd : DataVal, dataValUpdate? hv_root (holeToValHole h) hv_ret = some hv_upd ∧
        translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_tr =
          LeanDev.ITree.ITree.ret hv_upd⌝ := by
  by_cases hrbot : v_root.isBot = Bool.true
  · have hh_here : holeToValHole h = .here := by
      cases hvh : holeToValHole h with
      | here => rfl
      | step vh' δ => cases v_root with
        | bot _ => rw [hvh, val_lookup_bot_step] at hv_look; cases hv_look
        | _ => cases hrbot
    obtain ⟨τp, hp_var, _⟩ := callSymbolic_resolvePlace_here_eq_var hres hh_here
    iintro Hv; isplitl [Hv]; · iexact Hv
    · ipureintro; refine ⟨hv_ret, by rw [hh_here]; rfl, ?_⟩
      rw [hp_var]; rfl
  · have hnb := Bool.eq_false_iff.mpr hrbot
    have hρ_a := hρ_root hnb
    exact (BI.and_intro .rfl ((BI.exists_intro f_loan).trans
      (OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
        ValMatchesLLBC.translatePlaceUpdate_of_envStepRel hm hstep hres
          (by decide) hroot (hρ_tr_prog.trans hρ_a) hρ_a hρ_tr_sym rfl)))).trans
      BI.persistent_and_sep_mp

/-! ### General (shared-reference) call: argument extraction -/

private theorem valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy {L : Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hp : v.hasPlainTy τ = Bool.true) (hm : ValMatchesLLBCShr L S ρ v v_llbc hv S_sym) :
    ShrPlainValTy τ v_llbc hv := by
  induction v generalizing τ v_llbc hv with
  | lit l =>
    obtain ⟨rfl, rfl⟩ := hm
    cases l <;> cases τ <;> simp [Val.hasPlainTy] at hp
    · exact .bool _
    · exact .int _
    · exact .unit
  | rawPtr bi off τ' =>
    obtain ⟨rfl, rfl⟩ := hm
    cases τ <;> simp [Val.hasPlainTy] at hp
    exact .rawPtr bi off _
  | sym _ τ' => simp only [Val.hasPlainTy, beq_iff_eq] at hp; subst hp; exact hm.2.1
  | symB _ _ => simp [Val.hasPlainTy] at hp
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Val.hasPlainTy, Bool.and_eq_true] at hp
      obtain ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩ := hm
      exact .pair (ih₀ hp.1 h₀) (ih₁ hp.2 h₁)
    | _ => simp [Val.hasPlainTy] at hp
  | left v τ₁' ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hp₀⟩ := hp
      obtain ⟨_, _, _, rfl, hsz, rfl, h⟩ := hm
      exact .left (ih hp₀ h) hsz
    | _ => simp [Val.hasPlainTy] at hp
  | right v τ₀' ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Val.hasPlainTy, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨rfl, hp₁⟩ := hp
      obtain ⟨_, _, _, rfl, hsz, rfl, h⟩ := hm
      exact .right (ih hp₁ h) hsz
    | _ => simp [Val.hasPlainTy] at hp
  | bot _ | loanMut _ _ | borrowMut _ _ _ | loanShr _ _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.hasPlainTy] at hp

/-- Sum of the fractions attached to a list of shared leaves. -/
def shrFold (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)) : FracMap :=
  xs.foldr (fun x acc => FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) acc) FracMap.empty

private theorem shrFold_append (xs ys : List (RegionVar × Loan × PosFrac × LLBC.Val)) :
    shrFold (xs ++ ys) = FracMap.add (shrFold xs) (shrFold ys) := by
  induction xs with
  | nil => simp [shrFold, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add _ (shrFold (xs ++ ys)) = FracMap.add (FracMap.add _ (shrFold xs)) _
    rw [ih, FracMap.add_assoc]

private theorem projInput_nil_of_hasBorrows_false {r : RegionVar} {kpRegions : List RegionVar}
    {v : Val} {τ : Ty} {u_in : List Val} {ps : List AbsProj}
    (hpi : ProjInput r kpRegions v τ u_in ps) (h : τ.hasBorrows = Bool.false) :
    u_in = [] ∧ ps = [] := by
  induction hpi with
  | ignore _ => exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [(ih₀ h.1).1, (ih₀ h.1).2, (ih₁ h.2).1, (ih₁ h.2).2]
  | sumLeft _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h; exact ih h.1
  | sumRight _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h; exact ih h.2
  | shared _ | sharedOpaque _ _ _ _ | «mut» _ | mutKeyPres _ _ _ _ _ _ _ =>
    simp [Ty.hasBorrows] at h
  | @symProj _ _ τ₀ hreg _ _ _ _ =>
    rw [Ty.containsRegion_false_of_hasBorrows_false r h] at hreg; cases hreg

private theorem forall₂_nil_left_eq {α β : Type} {R : α → β → Prop} {ys : List β}
    (h : List.Forall₂ R [] ys) : ys = [] := by cases h; rfl

/-- Per-argument extraction for a general call: a well-typed argument's ownership splits into
    its signature matching facts and the raw shared-borrow tokens of its shared leaves. -/
private theorem absProjKeyPresFor?_append_left {ℓ : Loan} {ps₀ ps₁ : List AbsProj} :
    (absProjKeyPresFor? ℓ ps₀ = none → absProjKeyPresFor? ℓ ps₁ = none →
      absProjKeyPresFor? ℓ (ps₀ ++ ps₁) = none) ∧
    (∀ x, absProjKeyPresFor? ℓ ps₀ = some x →
      absProjKeyPresFor? ℓ (ps₀ ++ ps₁) = some x) := by
  induction ps₀ with
  | nil => exact ⟨fun _ h => h, fun _ hx => by simp [absProjKeyPresFor?] at hx⟩
  | cons p ps ih =>
    cases p with
    | projBorrows _ _ _ | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
    | keyPres ℓ' σ' τ' =>
      simp only [List.cons_append, absProjKeyPresFor?]
      by_cases h : (ℓ' == ℓ) = Bool.true
      · simp [h]
      · simp [h]; exact ⟨fun h1 h2 => ih.1 h1 h2, fun a b hx => ih.2 (a, b) hx⟩

private theorem projInput_containsBorrowMut_of_borrowMut {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {u_in : List Val} {ps : List AbsProj},
      ProjInput r kpRegions v τ u_in ps →
      ∀ q ∈ u_in.flatMap (fun w => w.flattenProjInput.flatMap activeBorrowMutTys),
        v.containsBorrowMut q.1 = Bool.true
  | _, _, _, _, .ignore _, _, hq => by cases hq
  | _, _, _, _, .pair h₀ h₁, q, hq => by
    simp only [List.flatMap_append, List.mem_append] at hq
    simp only [Val.containsBorrowMut, Bool.or_eq_true]
    exact hq.elim (fun h => .inl (projInput_containsBorrowMut_of_borrowMut h₀ q h))
      (fun h => .inr (projInput_containsBorrowMut_of_borrowMut h₁ q h))
  | _, _, _, _, .sumLeft h₀ _ _, q, hq => by
    simpa [Val.containsBorrowMut] using projInput_containsBorrowMut_of_borrowMut h₀ q hq
  | _, _, _, _, .sumRight h₁ _ _, q, hq => by
    simpa [Val.containsBorrowMut] using projInput_containsBorrowMut_of_borrowMut h₁ q hq
  | _, _, _, _, .shared _, _, hq => by cases hq
  | _, _, _, _, .sharedOpaque _ _ _ _, _, hq => by split at hq <;> cases hq
  | _, _, _, _, .mut _, q, hq => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.flattenProjInput,
      activeBorrowMutTys, List.mem_singleton] at hq
    subst hq; simp [Val.containsBorrowMut]
  | _, _, _, _, .mutKeyPres _ _ _ _ _ _ _ _, q, hq => by
    split at hq
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.flattenProjInput,
        activeBorrowMutTys, List.mem_singleton] at hq
      subst hq; simp [Val.containsBorrowMut]
    · cases hq
  | _, _, _, _, .symProj _ _ _ _ _, _, hq => by cases hq

private theorem projInput_containsBorrowMut_of_keyPres {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {u_in : List Val} {ps : List AbsProj},
      ProjInput r kpRegions v τ u_in ps →
      ∀ ℓ σ' τ', AbsProj.keyPres ℓ σ' τ' ∈ ps → v.containsBorrowMut ℓ = Bool.true
  | _, _, _, _, .ignore _, _, _, _, hp => by cases hp
  | _, _, _, _, .pair h₀ h₁, ℓ, σ', τ', hp => by
    simp only [List.mem_append] at hp
    simp only [Val.containsBorrowMut, Bool.or_eq_true]
    exact hp.elim (fun h => .inl (projInput_containsBorrowMut_of_keyPres h₀ ℓ σ' τ' h))
      (fun h => .inr (projInput_containsBorrowMut_of_keyPres h₁ ℓ σ' τ' h))
  | _, _, _, _, .sumLeft h₀ _ _, ℓ, σ', τ', hp => by
    simpa [Val.containsBorrowMut] using projInput_containsBorrowMut_of_keyPres h₀ ℓ σ' τ' hp
  | _, _, _, _, .sumRight h₁ _ _, ℓ, σ', τ', hp => by
    simpa [Val.containsBorrowMut] using projInput_containsBorrowMut_of_keyPres h₁ ℓ σ' τ' hp
  | _, _, _, _, .shared _, _, _, _, hp => by cases hp
  | _, _, _, _, .sharedOpaque _ _ _ _, _, _, _, hp => by cases hp
  | _, _, _, _, .mut _, _, _, _, hp => by cases hp
  | _, _, _, _, .mutKeyPres _ _ _ _ _ _ _ _, ℓ, σ', τ', hp => by
    split at hp
    · simp only [List.mem_singleton] at hp; injection hp with h1; subst h1
      simp [Val.containsBorrowMut]
    · cases hp
  | _, _, _, _, .symProj _ _ _ _ _, _, _, _, hp => by cases hp with | tail _ hp => cases hp

private theorem absProjKeyPresFor?_none_of_not_containsBorrowMut {r : RegionVar}
    {kpRegions : List RegionVar} {v : Val} {τ : Ty} {u_in : List Val} {ps : List AbsProj}
    (hpi : ProjInput r kpRegions v τ u_in ps) {ℓ : Loan}
    (hnc : v.containsBorrowMut ℓ = Bool.false) :
    absProjKeyPresFor? ℓ ps = none :=
  absProjKeyPresFor?_eq_none_of_noKeyPres fun ℓ' s t hm hne => by
    subst hne
    have := projInput_containsBorrowMut_of_keyPres hpi ℓ' s t hm
    rw [hnc] at this; cases this

private theorem llbcLoansAt_eq_nil_of_giveBackDataTy?_none {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      giveBackDataTy? [r] τ = none → llbcLoansAt r τ v_llbc = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    dsimp only [giveBackDataTy?] at h
    have hnone : giveBackDataTy? [r] τ₀ = none ∧ giveBackDataTy? [r] τ₁ = none := by
      cases h₀ : giveBackDataTy? [r] τ₀ <;> cases h₁ : giveBackDataTy? [r] τ₁ <;>
        simp [h₀, h₁, combinePairBackTy] at h
      exact ⟨rfl, rfl⟩
    simp [llbcLoansAt, llbcLoansAt_eq_nil_of_giveBackDataTy?_none hnone.1,
      llbcLoansAt_eq_nil_of_giveBackDataTy?_none hnone.2]
  | .refMut ρ' _, .borrowMut _ _, h => by
    dsimp only [giveBackDataTy?] at h
    by_cases hr : ρ' = r
    · subst hr; simp at h
    · simp [llbcLoansAt, beq_false_of_ne hr]
  | .bool, v_llbc, _ | .int, v_llbc, _ | .unit, v_llbc, _ | .rawPtr _, v_llbc, _
  | .unsafeCell _, v_llbc, _ | .adt _, v_llbc, _ | .sum _ _, v_llbc, _ | .ref _ _, v_llbc, _ => by
    cases v_llbc <;> rfl
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .unsafeCell _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _ | .pair _ _, .adtShr _ _ _, _
  | .pair _ _, .unsafeCellShr _ _ _, _ | .pair _ _, .loanMut _ _, _ | .pair _ _, .loanShr _ _, _
  | .pair _ _, .borrowRes _, _ | .pair _ _, .bot _, _
  | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _ => rfl
  | .refMut _ _, .lit _, _ | .refMut _ _, .rawPtr _ _, _ | .refMut _ _, .unsafeCell _ _ _, _
  | .refMut _ _, .adt _ _ _ _, _ | .refMut _ _, .borrowShr _, _ | .refMut _ _, .pair _ _, _
  | .refMut _ _, .left _ _, _ | .refMut _ _, .right _ _, _ | .refMut _ _, .adtShr _ _ _, _
  | .refMut _ _, .unsafeCellShr _ _ _, _ | .refMut _ _, .loanMut _ _, _ | .refMut _ _, .loanShr _ _, _
  | .refMut _ _, .borrowRes _, _ | .refMut _ _, .bot _, _
  | .refMut _ _, .loc _ _, _ | .refMut _ _, .ptr _, _ => rfl

private theorem llbcBorrowsOutKPAt_eq_nil_of_giveBackDataTy?_none {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      giveBackDataTy? [r] τ = none → llbcBorrowsOutKPAt r paramKP idx τ v_llbc = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    dsimp only [giveBackDataTy?] at h
    have hnone : giveBackDataTy? [r] τ₀ = none ∧ giveBackDataTy? [r] τ₁ = none := by
      cases h₀ : giveBackDataTy? [r] τ₀ <;> cases h₁ : giveBackDataTy? [r] τ₁ <;>
        simp [h₀, h₁, combinePairBackTy] at h
      exact ⟨rfl, rfl⟩
    simp [llbcBorrowsOutKPAt, llbcBorrowsOutKPAt_eq_nil_of_giveBackDataTy?_none hnone.1,
      llbcBorrowsOutKPAt_eq_nil_of_giveBackDataTy?_none hnone.2]
  | .refMut ρ' _, .borrowMut _ _, h => by
    dsimp only [giveBackDataTy?] at h
    by_cases hr : ρ' = r
    · subst hr; simp at h
    · simp [llbcBorrowsOutKPAt, beq_false_of_ne hr]
  | .bool, v_llbc, _ | .int, v_llbc, _ | .unit, v_llbc, _ | .rawPtr _, v_llbc, _
  | .unsafeCell _, v_llbc, _ | .adt _, v_llbc, _ | .sum _ _, v_llbc, _ | .ref _ _, v_llbc, _ => by
    cases v_llbc <;> rfl
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .unsafeCell _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _ | .pair _ _, .adtShr _ _ _, _
  | .pair _ _, .unsafeCellShr _ _ _, _ | .pair _ _, .loanMut _ _, _ | .pair _ _, .loanShr _ _, _
  | .pair _ _, .borrowRes _, _ | .pair _ _, .bot _, _
  | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _ => rfl
  | .refMut _ _, .lit _, _ | .refMut _ _, .rawPtr _ _, _ | .refMut _ _, .unsafeCell _ _ _, _
  | .refMut _ _, .adt _ _ _ _, _ | .refMut _ _, .borrowShr _, _ | .refMut _ _, .pair _ _, _
  | .refMut _ _, .left _ _, _ | .refMut _ _, .right _ _, _ | .refMut _ _, .adtShr _ _ _, _
  | .refMut _ _, .unsafeCellShr _ _ _, _ | .refMut _ _, .loanMut _ _, _ | .refMut _ _, .loanShr _ _, _
  | .refMut _ _, .borrowRes _, _ | .refMut _ _, .bot _, _
  | .refMut _ _, .loc _ _, _ | .refMut _ _, .ptr _, _ => rfl

private theorem llbcBorrowsOutKPAt_eq_nil_of_hasBorrows_false {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      τ.hasBorrows = Bool.false → llbcBorrowsOutKPAt r paramKP idx τ v_llbc = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [llbcBorrowsOutKPAt, llbcBorrowsOutKPAt_eq_nil_of_hasBorrows_false h.1,
      llbcBorrowsOutKPAt_eq_nil_of_hasBorrows_false h.2]
  | .refMut _ _, _, h => by simp [Ty.hasBorrows] at h
  | .bool, v_llbc, _ | .int, v_llbc, _ | .unit, v_llbc, _ | .rawPtr _, v_llbc, _
  | .unsafeCell _, v_llbc, _ | .adt _, v_llbc, _ | .sum _ _, v_llbc, _ | .ref _ _, v_llbc, _ => by
    cases v_llbc <;> rfl
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .unsafeCell _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _ | .pair _ _, .adtShr _ _ _, _
  | .pair _ _, .unsafeCellShr _ _ _, _ | .pair _ _, .loanMut _ _, _ | .pair _ _, .loanShr _ _, _
  | .pair _ _, .borrowRes _, _ | .pair _ _, .bot _, _
  | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _ => rfl

private theorem llbcLoansAt_eq_nil_of_isSymProjHead {r : RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} (h : τ.isSymProjHead = Bool.true) :
    llbcLoansAt r τ v_llbc = [] := by
  cases τ <;> simp [Ty.isSymProjHead] at h <;> cases v_llbc <;> rfl

private theorem llbc_hasBorrows_eq_of_eqUpToRegions_st :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.hasBorrows = τ₂.hasBorrows :=
  @LLBC.Ty.rec
    (motive_1 := fun τs₁ => ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.hasBorrows = τs₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun τ₁ => ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.hasBorrows = τ₂.hasBorrows)
    (fun _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl _ h => by
      cases h with | cons hhd htl =>
      simp only [LLBC.TyList.hasBorrows]; rw [ihhd _ hhd, ihtl _ htl])
    (fun n args szm1 m f rs bms iha _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      have hre : rs.isEmpty = rs'.isEmpty := Bool.eq_iff_iff.mpr (by
        simp only [List.isEmpty_iff, ← List.length_eq_zero_iff, hlen])
      rw [hre, iha _ hargs])
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [LLBC.Ty.hasBorrows]; rw [ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [LLBC.Ty.hasBorrows]; rw [ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ h => by cases h; rfl)
    (fun _ _ _ _ h => by cases h; rfl)
    (fun _ _ _ h => by cases h; rfl)
    (fun _ ih _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [LLBC.Ty.hasBorrows]; exact ih _ h₀)
    (fun _ ih _ h => by
      cases h with | adt ha =>
      simp only [LLBC.Ty.hasBorrows]; exact ih _ ha)

private theorem eqUpToRegions_hasBorrows_st :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .rawPtr _, .rawPtr _, _ | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp only [Ty.hasBorrows]; rw [eqUpToRegions_hasBorrows_st h₀, eqUpToRegions_hasBorrows_st h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows]; rw [eqUpToRegions_hasBorrows_st h₀, eqUpToRegions_hasBorrows_st h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows]; exact eqUpToRegions_hasBorrows_st h₀
  | .adt _, .adt _, .adt ha => llbc_hasBorrows_eq_of_eqUpToRegions_st (.adt ha)

private theorem llbcBorrowsOutKPListAt_append {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} :
    ∀ (ps : List (Var × Ty)) (vs : List LLBC.Val) (p : Var × Ty) (v : LLBC.Val),
      llbcBorrowsOutKPListAt r paramKP idx (p :: ps) (v :: vs) =
        llbcBorrowsOutKPAt r paramKP idx p.2 v ++ llbcBorrowsOutKPListAt r paramKP (idx + 1) ps vs :=
  fun _ _ _ _ => rfl

private theorem symShrLeaves_length_of_nil {τ : Ty} {v : LLBC.Val} {hv : DataVal}
    {shr : ShrList} (hnil : symShrLeaves τ v hv = [])
    (hsm : SymShrTokMatch shr (symShrLeaves τ v hv)) : shr = [] := by
  rw [hnil] at hsm; cases hsm; rfl

private theorem sum_giveBackDataTy?_none_left {r : RegionVar} {τ₀ τ₁ : Ty}
    (h : giveBackDataTy? [r] (.sum τ₀ τ₁) = none) :
    giveBackDataTy? [r] τ₀ = none := by
  dsimp only [giveBackDataTy?] at h
  cases h₀ : giveBackDataTy? [r] τ₀ <;> cases h₁ : giveBackDataTy? [r] τ₁ <;>
    simp [h₀, h₁] at h ⊢

private theorem forall₂_imp_mem {α β : Type _} {R S : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      (∀ x ∈ xs, ∀ y ∈ ys, R x y → S x y) → List.Forall₂ S xs ys
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hr, f =>
    .cons (f _ (.head _) _ (.head _) h)
      (forall₂_imp_mem hr (fun x hx y hy => f x (.tail _ hx) y (.tail _ hy)))

private theorem absProjKeyPresFor?_append_right {ℓ : Loan} :
    ∀ {ps₀ ps₁ : List AbsProj},
      absProjKeyPresFor? ℓ ps₀ = none →
      absProjKeyPresFor? ℓ (ps₀ ++ ps₁) = absProjKeyPresFor? ℓ ps₁ := by
  intro ps₀
  induction ps₀ with
  | nil => intro _ _; rfl
  | cons p ps₀ ih =>
    intro ps₁ h
    cases p with
    | projBorrows _ _ _ | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih h
    | keyPres ℓ' _ _ =>
      dsimp only [List.cons_append, absProjKeyPresFor?] at h ⊢
      by_cases he : (ℓ' == ℓ) = Bool.true
      · simp [he] at h
      · simp [he] at h ⊢; exact ih h

private theorem llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none {r : RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val},
      giveBackDataTy? [r] τ = none → llbcMutProjSlotsAt r τ v_llbc = []
  | .pair τ₀ τ₁, .pair v₀ v₁, h => by
    dsimp only [giveBackDataTy?] at h
    have hnone : giveBackDataTy? [r] τ₀ = none ∧ giveBackDataTy? [r] τ₁ = none := by
      cases h₀ : giveBackDataTy? [r] τ₀ <;> cases h₁ : giveBackDataTy? [r] τ₁ <;>
        simp [h₀, h₁, combinePairBackTy] at h
      exact ⟨rfl, rfl⟩
    simp [llbcMutProjSlotsAt, llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hnone.1,
      llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hnone.2]
  | .sum _ _, _, h => by simp [llbcMutProjSlotsAt, h]
  | .adt _, _, h => by simp [llbcMutProjSlotsAt, h]
  | .bool, v_llbc, _ | .int, v_llbc, _ | .unit, v_llbc, _ | .rawPtr _, v_llbc, _
  | .unsafeCell _, v_llbc, _ | .ref _ _, v_llbc, _ | .refMut _ _, v_llbc, _ => by
    cases v_llbc <;> rfl
  | .pair _ _, .lit _, _ | .pair _ _, .rawPtr _ _, _ | .pair _ _, .unsafeCell _ _ _, _
  | .pair _ _, .adt _ _ _ _, _ | .pair _ _, .borrowShr _, _ | .pair _ _, .borrowMut _ _, _
  | .pair _ _, .left _ _, _ | .pair _ _, .right _ _, _ | .pair _ _, .adtShr _ _ _, _
  | .pair _ _, .unsafeCellShr _ _ _, _ | .pair _ _, .loanMut _ _, _ | .pair _ _, .loanShr _ _, _
  | .pair _ _, .borrowRes _, _ | .pair _ _, .bot _, _
  | .pair _ _, .loc _ _, _ | .pair _ _, .ptr _, _ => rfl

private theorem projInputs_containsBorrowMut_of_borrowMut {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} :
    ∀ {vs : List Val} {τs : List Ty} {us_in : List Val} {ps : List AbsProj},
      ProjInputs r paramKP idx vs τs us_in ps →
      ∀ q ∈ us_in.flatMap (fun w => w.flattenProjInput.flatMap activeBorrowMutTys),
        ∃ v ∈ vs, v.containsBorrowMut q.1 = Bool.true
  | _, _, _, _, .nil _, _, hq => by cases hq
  | _, _, _, _, .cons hh ht, q, hq => by
    simp only [List.flatMap_append, List.mem_append] at hq
    rcases hq with h0 | h1
    · exact ⟨_, .head _, projInput_containsBorrowMut_of_borrowMut hh q h0⟩
    · obtain ⟨v, hv, hc⟩ := projInputs_containsBorrowMut_of_borrowMut ht q h1
      exact ⟨v, .tail _ hv, hc⟩

private theorem projInputs_containsBorrowMut_of_keyPres {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat} :
    ∀ {vs : List Val} {τs : List Ty} {us_in : List Val} {ps : List AbsProj},
      ProjInputs r paramKP idx vs τs us_in ps →
      ∀ ℓ σ' τ', AbsProj.keyPres ℓ σ' τ' ∈ ps → ∃ v ∈ vs, v.containsBorrowMut ℓ = Bool.true
  | _, _, _, _, .nil _, _, _, _, hp => by cases hp
  | _, _, _, _, .cons hh ht, ℓ, σ', τ', hp => by
    rcases List.mem_append.mp hp with h0 | h1
    · exact ⟨_, .head _, projInput_containsBorrowMut_of_keyPres hh ℓ σ' τ' h0⟩
    · obtain ⟨v, hv, hc⟩ := projInputs_containsBorrowMut_of_keyPres ht ℓ σ' τ' h1
      exact ⟨v, .tail _ hv, hc⟩

private theorem absProjKeyPresFor?_none_of_not_containsBorrowMut_list {r : RegionVar}
    {paramKP : List (Nat × List RegionVar)} {idx : Nat}
    {vs : List Val} {τs : List Ty} {us_in : List Val} {ps : List AbsProj}
    (hps : ProjInputs r paramKP idx vs τs us_in ps) {ℓ : Loan}
    (hnc : ∀ v ∈ vs, v.containsBorrowMut ℓ = Bool.false) :
    absProjKeyPresFor? ℓ ps = none :=
  absProjKeyPresFor?_eq_none_of_noKeyPres fun ℓ' s t hm hne => by
    subst hne
    obtain ⟨v, hv, hc⟩ := projInputs_containsBorrowMut_of_keyPres hps ℓ' s t hm
    rw [hnc v hv] at hc; cases hc

private theorem sum_giveBackDataTy?_none_right {r : RegionVar} {τ₀ τ₁ : Ty}
    (h : giveBackDataTy? [r] (.sum τ₀ τ₁) = none) :
    giveBackDataTy? [r] τ₁ = none := by
  dsimp only [giveBackDataTy?] at h
  cases h₀ : giveBackDataTy? [r] τ₀ <;> cases h₁ : giveBackDataTy? [r] τ₁ <;>
    simp [h₀, h₁] at h ⊢

private theorem forall₂_nil_right_eq {α β : Type _} {R : α → β → Prop} {xs : List α}
    (h : List.Forall₂ R xs []) : xs = [] := by cases h; rfl

private theorem eqUpToRegions_sizeof_eq_st {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : τ₁.sizeof = τ₂.sizeof := by
  induction h with
  | bool | int | unit | rawPtr _ | ref _ _ _ | refMut _ _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [Ty.sizeof, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [Ty.sizeof, ih₀, ih₁]
  | unsafeCell _ ih => simp [Ty.sizeof, ih]
  | adt h => cases h with | mk _ _ => rfl

private theorem eqUpToRegions_eraseTyData_st {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [eraseTyData, ih₀, ih₁]
  | ref _ _ _ ih | refMut _ _ _ ih | unsafeCell _ ih => simp [eraseTyData, ih]
  | adt h => cases h with | mk _ _ => rfl

private theorem eqUpToRegions_hasTopRef_st :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasTopRef = τ₂.hasTopRef
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .unsafeCell _, .unsafeCell _, _ | .adt _, .adt _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp only [Ty.hasTopRef]; rw [eqUpToRegions_hasTopRef_st h₀, eqUpToRegions_hasTopRef_st h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp only [Ty.hasTopRef]; rw [eqUpToRegions_hasTopRef_st h₀, eqUpToRegions_hasTopRef_st h₁]

/-- Per-argument extraction for a general call (Stage 1a): a well-typed argument's ownership
    splits into signature matching facts, `inShrs` (for `OwnShrPool`), `symShrs` (from `.symB`),
    and the combined `allShrs` shared tokens matching `llbcShrLeaves`. -/
private theorem ownValFrac_wellTypedArg_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions kpRegions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    {v : Val} {τ : Ty} (hwt : WellTypedArg Ω regions kpRegions v τ)
    (huniq_bm : ∀ ℓ, v.countBorrowMut ℓ ≤ 1) :
    ∀ {f : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      OwnValFrac (GF := GF) γt L S ρ f v v_llbc hv S_sym ∗
      symRawShrBagOf γt S_sym (valAllSymBs v) ⊢
        ∃ (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
          (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
          ⌜TyMatchesLLBC τ v_llbc hv ∧
            ShrTokMatch allShrs (llbcShrLeaves τ v_llbc hv) ∧
            allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
            f = shrFold inShrs ∧
            (∀ r u_in ps_in, ProjInput r kpRegions v τ u_in ps_in →
              List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
                ((u_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) (llbcLoansAt r τ v_llbc)) ∧
            (∀ r u_in ps_in, ProjInput r kpRegions v τ u_in ps_in →
              ∀ (paramKP : List (Nat × List RegionVar)) (idx : Nat),
                kpRegions = keyPresRegionsFor paramKP idx →
                List.Forall₂ (fun kp sl =>
                  kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
                  match kp.2.2 with
                  | none => absProjKeyPresFor? sl.1 ps_in = none
                  | some (v_in_l, shr_in) =>
                      ∃ σ_old r_old, absProjKeyPresFor? sl.1 ps_in = some (σ_old, sl.2) ∧
                        S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
                  (llbcBorrowsOutKPAt r paramKP idx τ v_llbc)
                  ((u_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)) ∧
            (∀ r u_in ps_in, ProjInput r kpRegions v τ u_in ps_in →
              ∀ ℓ, ((u_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
                ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
            (∀ x ∈ inShrs, x.1 ∈ regions ∧ Ω.containsLoanShr x.2.1 ∧
              ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
            (∀ x ∈ symShrs, τ.containsRegion x.1 = Bool.true ∧ x.1 ∈ regions) ∧
            (∀ r u_in ps_in, ProjInput r kpRegions v τ u_in ps_in →
              (ps_in.filterMap AbsProj.projBorrowsSlotData?).length = (llbcMutProjSlotsAt r τ v_llbc).length)⌝ ∗
          rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
          ⌜∀ r u_in ps_in, ProjInput r kpRegions v τ u_in ps_in →
            (∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc).length →
              concreteProjMut (GF := GF) γt r (llbcMutProjSlotsAt r τ v_llbc) hvs ⊢
                absProjMutOutputs γt S_sym ps_in hvs)⌝ ∗
          ⌜∀ r u_in ps_in, ProjInput r kpRegions v τ u_in ps_in →
            rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗ concreteProjShr γt r (adtShrSlotsAt r τ v_llbc) ⊢
              absProjShrOutputs γt S_sym ps_in⌝ := by
  induction hwt with
  | @symbolic v τ hnoBor hplain _ hty =>
    intro f v_llbc hv
    iintro ⟨H, _⟩
    icases OwnValFrac.ownPlainValTy_of_hasPlainTy (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) $$ H with
      ⟨%hpt, %hf⟩
    iexists [], [], []
    isplitl []
    · ipureintro
      refine ⟨.plain hnoBor hpt, ?_, .nil, hf, fun r u_in ps_in hpi => ?_,
        fun r u_in ps_in hpi _ _ _ => ?_, fun r u_in ps_in hpi ℓ => ?_,
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun _ hx => False.elim (List.not_mem_nil hx), fun r u_in ps_in hpi => ?_⟩
      · rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnoBor]; exact .nil
      · obtain ⟨rfl, _⟩ := projInput_nil_of_hasBorrows_false hpi hnoBor
        rw [llbcLoansAt_eq_nil_of_hasBorrows_false hnoBor]; exact .nil
      · obtain ⟨rfl, _⟩ := projInput_nil_of_hasBorrows_false hpi hnoBor
        rw [llbcBorrowsOutKPAt_eq_nil_of_hasBorrows_false hnoBor]; exact .nil
      · obtain ⟨rfl, _⟩ := projInput_nil_of_hasBorrows_false hpi hnoBor; simp
      · obtain ⟨_, rfl⟩ := projInput_nil_of_hasBorrows_false hpi hnoBor
        rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnoBor)]; rfl
    isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      obtain ⟨_, rfl⟩ := projInput_nil_of_hasBorrows_false hpi hnoBor
      rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnoBor)] at hlen ⊢
      cases hvs with
      | nil => exact BI.Affine.affine
      | cons _ _ => simp at hlen
    · ipureintro; intro r u_in ps_in hpi
      obtain ⟨_, rfl⟩ := projInput_nil_of_hasBorrows_false hpi hnoBor
      rw [adtShrSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnoBor)]
      dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
  | @pair v₀ v₁ τ₀ τ₁ hwt₀ hwt₁ ih₀ ih₁ =>
    intro f v_llbc hv
    have huniq₀ : ∀ ℓ, v₀.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq_bm ℓ; simp only [Val.countBorrowMut] at this; omega
    have huniq₁ : ∀ ℓ, v₁.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq_bm ℓ; simp only [Val.countBorrowMut] at this; omega
    have hdisj_bm : ∀ ℓ, v₀.containsBorrowMut ℓ = Bool.true → v₁.containsBorrowMut ℓ = Bool.false := fun ℓ hc₀ => by
      by_cases hc₁ : v₁.containsBorrowMut ℓ = Bool.true
      · have p₀ := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc₀
        have p₁ := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc₁
        have hsum := huniq_bm ℓ; simp only [Val.countBorrowMut] at hsum; omega
      · exact Bool.eq_false_iff.mpr hc₁
    have hdisj_bm' : ∀ ℓ, v₁.containsBorrowMut ℓ = Bool.true → v₀.containsBorrowMut ℓ = Bool.false := fun ℓ hc₁ => by
      by_cases hc₀ : v₀.containsBorrowMut ℓ = Bool.true
      · exact False.elim (by have := hdisj_bm ℓ hc₀; rw [hc₁] at this; cases this)
      · exact Bool.eq_false_iff.mpr hc₀
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %u₀, %u₁, %hv₀, %hv₁, %f₀, %f₁, %fl₀, %fl₁, ⟨%hveq, %hheq, %hfeq, _⟩, H₀, H₁⟩, Hsb⟩
    subst hveq hheq hfeq
    icases (symRawShrBagOf_append (GF := GF) (γt := γt) (valAllSymBs v₀) (valAllSymBs v₁)).mp $$ Hsb with ⟨Hsb₀, Hsb₁⟩
    ihave Hpack₀ : OwnValFrac (GF := GF) γt L S ρ f₀ v₀ u₀ hv₀ S_sym ∗ symRawShrBagOf γt S_sym (valAllSymBs v₀) $$ [H₀ Hsb₀]
    · isplitl [H₀]; · unfold OwnValFrac; iexists fl₀; iexact H₀
      · iexact Hsb₀
    ihave Hpack₁ : OwnValFrac (GF := GF) γt L S ρ f₁ v₁ u₁ hv₁ S_sym ∗ symRawShrBagOf γt S_sym (valAllSymBs v₁) $$ [H₁ Hsb₁]
    · isplitl [H₁]; · unfold OwnValFrac; iexists fl₁; iexact H₁
      · iexact Hsb₁
    icases (ih₀ huniq₀) $$ Hpack₀ with
      ⟨%in₀, %sym₀, %all₀, ⟨%ht₀, %hm₀, %hp₀, %hf₀, %hpi₀, %hkp₀, %hsh₀, %hmem₀, %hsym₀, %hpm_len₀⟩, Hb₀, %hpm_ent₀, %hps_ent₀⟩
    icases (ih₁ huniq₁) $$ Hpack₁ with
      ⟨%in₁, %sym₁, %all₁, ⟨%ht₁, %hm₁, %hp₁, %hf₁, %hpi₁, %hkp₁, %hsh₁, %hmem₁, %hsym₁, %hpm_len₁⟩, Hb₁, %hpm_ent₁, %hps_ent₁⟩
    iexists in₀ ++ in₁, sym₀ ++ sym₁, all₀ ++ all₁
    isplitl []
    · ipureintro
      refine ⟨.pair ht₀ ht₁, ?_, ?_, by rw [hf₀, hf₁, shrFold_append],
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi paramKP idx hkp => ?_,
        fun r u_in ps_in hpi ℓ => ?_, fun x hx => (List.mem_append.mp hx).elim (hmem₀ x) (hmem₁ x),
        fun x hx => ?_, fun r u_in ps_in hpi => ?_⟩
      · simp only [llbcShrLeaves]; exact List.Forall₂.append hm₀ hm₁
      · rw [List.map_append]
        refine (List.Perm.append hp₀ hp₁).trans ?_
        simp only [List.append_assoc]
        exact .append .rfl (List.perm_append_comm.trans
          (by simp only [List.append_assoc]; exact .append .rfl List.perm_append_comm))
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have e₀ := forall₂_nil_left_eq (hpi₀ r _ _ (.ignore hnoReg.1))
          have e₁ := forall₂_nil_left_eq (hpi₁ r _ _ (.ignore hnoReg.2))
          simp only [List.flatMap_nil, llbcLoansAt, e₀, e₁, List.append_nil]; exact .nil
        | pair hp₀' hp₁' =>
          simp only [List.flatMap_append, llbcLoansAt]
          exact List.Forall₂.append (hpi₀ r _ _ hp₀') (hpi₁ r _ _ hp₁')
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have e₀ := forall₂_nil_right_eq (hkp₀ r _ _ (.ignore hnoReg.1) paramKP idx hkp)
          have e₁ := forall₂_nil_right_eq (hkp₁ r _ _ (.ignore hnoReg.2) paramKP idx hkp)
          simp only [List.flatMap_nil, llbcBorrowsOutKPAt, e₀, e₁, List.append_nil]; exact .nil
        | @pair _ _ _ _ vals₀ vals₁ ps₀ ps₁ hp₀' hp₁' =>
          simp only [List.flatMap_append, llbcBorrowsOutKPAt]
          have hfa₀ : List.Forall₂ (fun kp sl =>
              kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
              match kp.2.2 with
              | none => absProjKeyPresFor? sl.1 (ps₀ ++ ps₁) = none
              | some (v_in_l, shr_in) =>
                  ∃ σ_old r_old, absProjKeyPresFor? sl.1 (ps₀ ++ ps₁) = some (σ_old, sl.2) ∧
                    S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
              (llbcBorrowsOutKPAt r paramKP idx τ₀ u₀)
              ((vals₀.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) := by
            have h_raw := hkp₀ r _ _ hp₀' paramKP idx hkp
            refine forall₂_imp_mem h_raw fun kp _ sl hsl h => ?_
            obtain ⟨h1, h2, hm_k⟩ := h
            refine ⟨h1, h2, ?_⟩
            cases hopt : kp.2.2 with
            | none =>
              rw [hopt] at hm_k
              have hnot₁ := absProjKeyPresFor?_none_of_not_containsBorrowMut hp₁'
                (hdisj_bm sl.1 (projInput_containsBorrowMut_of_borrowMut hp₀' sl (by simpa [List.flatMap_assoc] using hsl)))
              exact absProjKeyPresFor?_append_left.1 hm_k hnot₁
            | some _ =>
              rw [hopt] at hm_k
              obtain ⟨σ_old, r_old, hpk, hS, hlv, hsh⟩ := hm_k
              exact ⟨σ_old, r_old, absProjKeyPresFor?_append_left.2 _ hpk, hS, hlv, hsh⟩
          have hfa₁ : List.Forall₂ (fun kp sl =>
              kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
              match kp.2.2 with
              | none => absProjKeyPresFor? sl.1 (ps₀ ++ ps₁) = none
              | some (v_in_l, shr_in) =>
                  ∃ σ_old r_old, absProjKeyPresFor? sl.1 (ps₀ ++ ps₁) = some (σ_old, sl.2) ∧
                    S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
              (llbcBorrowsOutKPAt r paramKP idx τ₁ u₁)
              ((vals₁.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) := by
            have h_raw := hkp₁ r _ _ hp₁' paramKP idx hkp
            refine forall₂_imp_mem h_raw fun kp _ sl hsl h => ?_
            obtain ⟨h1, h2, hm_k⟩ := h
            refine ⟨h1, h2, ?_⟩
            have hnot₀ := absProjKeyPresFor?_none_of_not_containsBorrowMut hp₀'
              (hdisj_bm' sl.1 (projInput_containsBorrowMut_of_borrowMut hp₁' sl (by simpa [List.flatMap_assoc] using hsl)))
            rw [absProjKeyPresFor?_append_right hnot₀]; exact hm_k
          exact List.Forall₂.append hfa₀ hfa₁
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have e₀ := hsh₀ r _ _ (.ignore hnoReg.1) ℓ
          have e₁ := hsh₁ r _ _ (.ignore hnoReg.2) ℓ
          simp only [List.flatMap_nil, List.any_nil, Bool.false_eq_true, false_iff] at e₀ e₁ ⊢
          rintro ⟨x, hx, h1, h2⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact e₀ ⟨x, hx, h1, h2⟩
          · exact e₁ ⟨x, hx, h1, h2⟩
        | pair hp₀' hp₁' =>
          rw [List.flatMap_append, List.any_append, Bool.or_eq_true, hsh₀ r _ _ hp₀' ℓ, hsh₁ r _ _ hp₁' ℓ]
          constructor
          · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
            · exact ⟨x, List.mem_append_left _ hx, h⟩
            · exact ⟨x, List.mem_append_right _ hx, h⟩
          · rintro ⟨x, hx, h⟩
            rcases List.mem_append.mp hx with hx | hx
            · exact .inl ⟨x, hx, h⟩
            · exact .inr ⟨x, hx, h⟩
      · rcases List.mem_append.mp hx with h | h
        · exact ⟨by simp [Ty.containsRegion, (hsym₀ x h).1], (hsym₀ x h).2⟩
        · exact ⟨by simp [Ty.containsRegion, (hsym₁ x h).1], (hsym₁ x h).2⟩
      · cases hpi with
        | ignore hnoReg =>
          rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg]; rfl
        | pair hp₀' hp₁' =>
          simp [List.filterMap_append, llbcMutProjSlotsAt, hpm_len₀ r _ _ hp₀', hpm_len₁ r _ _ hp₁']
    isplitl [Hb₀ Hb₁]
    · rw [List.map_append]; iapply (rawShrTokBag_append _ _).mpr; iframe Hb₀ Hb₁
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hpi with
      | ignore hnoReg =>
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg] at hlen ⊢
        cases hvs with | nil => exact BI.Affine.affine | cons _ _ => simp at hlen
      | pair hp₀' hp₁' =>
        exact concreteProjMut_append_ent_absProjMutOutputs (hpm_len₀ r _ _ hp₀')
          (hpm_ent₀ r _ _ hp₀') (hpm_ent₁ r _ _ hp₁') hvs hlen
    · ipureintro; intro r u_in ps_in hpi
      cases hpi with
      | ignore hnoReg =>
        rw [adtShrSlotsAt_eq_nil_of_containsRegion_false hnoReg]
        dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
      | pair hp₀' hp₁' =>
        dsimp only [adtShrSlotsAt]
        rw [show shrTokAt r (sym₀ ++ sym₁) = shrTokAt r sym₀ ++ shrTokAt r sym₁ from by simp [shrTokAt]]
        iintro ⟨Hshr, Hproj⟩
        icases (rawShrTokBag_append _ _).mp $$ Hshr with ⟨Hs₀, Hs₁⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hproj with ⟨Hp₀, Hp₁⟩
        iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
        isplitl [Hs₀ Hp₀]
        · iapply (hps_ent₀ r _ _ hp₀'); iframe Hs₀ Hp₀
        · iapply (hps_ent₁ r _ _ hp₁'); iframe Hs₁ Hp₁
  | @sumLeft v₀ τ₁' τ₀ τ₁ hwt₀ heq₁ ih₀ =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, H₀'⟩, Hsb⟩
    icases H₀' with ⟨%u₀, %τ₁_llbc, %hv₀, ⟨%hveq, %hsz₁, %hheq⟩, H₀⟩
    subst hveq hheq
    ihave Hpack₀ : OwnValFrac (GF := GF) γt L S ρ f v₀ u₀ hv₀ S_sym ∗ symRawShrBagOf γt S_sym (valAllSymBs v₀) $$ [H₀ Hsb]
    · isplitl [H₀]; · unfold OwnValFrac; iexists fl; iexact H₀
      · iexact Hsb
    icases (ih₀ huniq_bm) $$ Hpack₀ with
      ⟨%in₀, %sym₀, %all₀, ⟨%ht₀, %hm₀, %hp₀, %hf₀, %hpi₀, %hkp₀, %hsh₀, %hmem₀, %hsym₀, %hpm_len₀⟩, Hb₀, %hpm_ent₀, %hps_ent₀⟩
    iexists in₀, sym₀, all₀
    isplitl []
    · ipureintro
      refine ⟨.left ht₀ (hsz₁.trans (eqUpToRegions_sizeof_eq_st heq₁)), hm₀, hp₀, hf₀,
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi paramKP idx hkp => ?_,
        fun r u_in ps_in hpi ℓ => ?_, hmem₀, fun x hx => ⟨by simp [Ty.containsRegion, (hsym₀ x hx).1], (hsym₀ x hx).2⟩,
        fun r u_in ps_in hpi => ?_⟩
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have _ := hpi₀ r _ _ (.ignore hnoReg.1)
          dsimp only [List.flatMap_nil, llbcLoansAt]; exact .nil
        | sumLeft hp₀' _ hnoMut =>
          have hgb := sum_giveBackDataTy?_none_left hnoMut
          have he := forall₂_nil_right_eq ((llbcLoansAt_eq_nil_of_giveBackDataTy?_none hgb) ▸ hpi₀ r _ _ hp₀')
          simp only [he, llbcLoansAt_eq_nil_of_giveBackDataTy?_none hnoMut]; exact .nil
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have _ := hkp₀ r _ _ (.ignore hnoReg.1) paramKP idx hkp
          dsimp only [List.flatMap_nil, llbcBorrowsOutKPAt]; exact .nil
        | sumLeft hp₀' _ hnoMut =>
          have hgb := sum_giveBackDataTy?_none_left hnoMut
          have he := forall₂_nil_left_eq ((llbcBorrowsOutKPAt_eq_nil_of_giveBackDataTy?_none hgb) ▸ hkp₀ r _ _ hp₀' paramKP idx hkp)
          simp only [he, llbcBorrowsOutKPAt_eq_nil_of_giveBackDataTy?_none hnoMut]; exact .nil
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          exact hsh₀ r _ _ (.ignore hnoReg.1) ℓ
        | sumLeft hp₀' _ _ => exact hsh₀ r _ _ hp₀' ℓ
      · cases hpi with
        | ignore hnoReg =>
          rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg]; rfl
        | sumLeft hp₀' _ hnoMut =>
          have hlen := hpm_len₀ r _ _ hp₀'
          have hgb := sum_giveBackDataTy?_none_left hnoMut
          rw [llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hgb] at hlen
          simp only [llbcMutProjSlotsAt, hnoMut, Option.isSome_none, Bool.and_false,
            List.length_nil] at hlen ⊢
          exact hlen
    isplitl [Hb₀]; · iexact Hb₀
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hpi with
      | ignore hnoReg =>
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg] at hlen ⊢
        cases hvs with | nil => exact BI.Affine.affine | cons _ _ => simp at hlen
      | sumLeft hp₀' _ hnoMut =>
        simp only [llbcMutProjSlotsAt, hnoMut, Option.isSome_none, Bool.and_false] at hlen ⊢
        have hgb := sum_giveBackDataTy?_none_left hnoMut
        have he := hpm_ent₀ r _ _ hp₀' hvs (by rw [llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hgb]; exact hlen)
        rw [llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hgb] at he; exact he
    · ipureintro; intro r u_in ps_in hpi
      cases hpi with
      | ignore hnoReg =>
        simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
        rw [adtShrSlotsAt_eq_nil_of_containsRegion_false (by simp [Ty.containsRegion, hnoReg]),
          ← adtShrSlotsAt_eq_nil_of_containsRegion_false hnoReg.1]
        exact hps_ent₀ r _ _ (.ignore hnoReg.1)
      | sumLeft hp₀' _ _ => exact hps_ent₀ r _ _ hp₀'
  | @sumRight v₁ τ₀' τ₀ τ₁ hwt₁ heq₀ ih₁ =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, H₁'⟩, Hsb⟩
    icases H₁' with ⟨%u₁, %τ₀_llbc, %hv₁, ⟨%hveq, %hsz₀, %hheq⟩, H₁⟩
    subst hveq hheq
    ihave Hpack₁ : OwnValFrac (GF := GF) γt L S ρ f v₁ u₁ hv₁ S_sym ∗ symRawShrBagOf γt S_sym (valAllSymBs v₁) $$ [H₁ Hsb]
    · isplitl [H₁]; · unfold OwnValFrac; iexists fl; iexact H₁
      · iexact Hsb
    icases (ih₁ huniq_bm) $$ Hpack₁ with
      ⟨%in₁, %sym₁, %all₁, ⟨%ht₁, %hm₁, %hp₁, %hf₁, %hpi₁, %hkp₁, %hsh₁, %hmem₁, %hsym₁, %hpm_len₁⟩, Hb₁, %hpm_ent₁, %hps_ent₁⟩
    iexists in₁, sym₁, all₁
    isplitl []
    · ipureintro
      refine ⟨.right ht₁ (hsz₀.trans (eqUpToRegions_sizeof_eq_st heq₀)), hm₁, hp₁, hf₁,
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi paramKP idx hkp => ?_,
        fun r u_in ps_in hpi ℓ => ?_, hmem₁, fun x hx => ⟨by simp [Ty.containsRegion, (hsym₁ x hx).1], (hsym₁ x hx).2⟩,
        fun r u_in ps_in hpi => ?_⟩
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have _ := hpi₁ r _ _ (.ignore hnoReg.2)
          dsimp only [List.flatMap_nil, llbcLoansAt]; exact .nil
        | sumRight hp₁' _ hnoMut =>
          have hgb := sum_giveBackDataTy?_none_right hnoMut
          have he := forall₂_nil_right_eq ((llbcLoansAt_eq_nil_of_giveBackDataTy?_none hgb) ▸ hpi₁ r _ _ hp₁')
          simp only [he, llbcLoansAt_eq_nil_of_giveBackDataTy?_none hnoMut]; exact .nil
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have _ := hkp₁ r _ _ (.ignore hnoReg.2) paramKP idx hkp
          dsimp only [List.flatMap_nil, llbcBorrowsOutKPAt]; exact .nil
        | sumRight hp₁' _ hnoMut =>
          have hgb := sum_giveBackDataTy?_none_right hnoMut
          have he := forall₂_nil_left_eq ((llbcBorrowsOutKPAt_eq_nil_of_giveBackDataTy?_none hgb) ▸ hkp₁ r _ _ hp₁' paramKP idx hkp)
          simp only [he, llbcBorrowsOutKPAt_eq_nil_of_giveBackDataTy?_none hnoMut]; exact .nil
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          exact hsh₁ r _ _ (.ignore hnoReg.2) ℓ
        | sumRight hp₁' _ _ => exact hsh₁ r _ _ hp₁' ℓ
      · cases hpi with
        | ignore hnoReg =>
          rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg]; rfl
        | sumRight hp₁' _ hnoMut =>
          have hlen := hpm_len₁ r _ _ hp₁'
          have hgb := sum_giveBackDataTy?_none_right hnoMut
          rw [llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hgb] at hlen
          simp only [llbcMutProjSlotsAt, hnoMut, Option.isSome_none, Bool.and_false,
            List.length_nil] at hlen ⊢
          exact hlen
    isplitl [Hb₁]; · iexact Hb₁
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hpi with
      | ignore hnoReg =>
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg] at hlen ⊢
        cases hvs with | nil => exact BI.Affine.affine | cons _ _ => simp at hlen
      | sumRight hp₁' _ hnoMut =>
        simp only [llbcMutProjSlotsAt, hnoMut, Option.isSome_none, Bool.and_false] at hlen ⊢
        have hgb := sum_giveBackDataTy?_none_right hnoMut
        have he := hpm_ent₁ r _ _ hp₁' hvs (by rw [llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hgb]; exact hlen)
        rw [llbcMutProjSlotsAt_eq_nil_of_giveBackDataTy?_none hgb] at he; exact he
    · ipureintro; intro r u_in ps_in hpi
      cases hpi with
      | ignore hnoReg =>
        simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
        rw [adtShrSlotsAt_eq_nil_of_containsRegion_false (by simp [Ty.containsRegion, hnoReg]),
          ← adtShrSlotsAt_eq_nil_of_containsRegion_false hnoReg.2]
        exact hps_ent₁ r _ _ (.ignore hnoReg.2)
      | sumRight hp₁' _ _ => exact hps_ent₁ r _ _ hp₁'
  | @shared ℓ ρ' τ h_loan v_shr hmem_reg hnoBor hloan hplain _ hty =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩, _⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS] at hS'; cases hS'
    have hpt := valMatchesLLBCShr_shrPlainValTy_of_hasPlainTy (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    iexists [(ρ', ℓ, q, u_pl)], [], [(ρ', L ℓ, q, u_pl)]
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, List.Forall₂.cons ⟨rfl, rfl, by simp [hnoBor, hpt], hpt.sizeof_eq⟩ List.Forall₂.nil,
        by simp, by simp [shrFold, FracMap.add_empty],
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi _ _ _ => ?_,
        fun r u_in ps_in hpi ℓ' => ?_, fun x hx => ?_,
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun r u_in ps_in hpi => ?_⟩
      · cases hpi with
        | ignore _ => exact .nil
        | shared _ => dsimp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.flattenProjInput, activeBorrowMutTys, llbcLoansAt]; exact .nil
        | sharedOpaque _ _ _ _ => split <;> exact .nil
      · cases hpi with
        | ignore _ => exact .nil
        | shared _ => dsimp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.flattenProjInput, activeBorrowMutTys, llbcBorrowsOutKPAt]; exact .nil
        | sharedOpaque _ _ _ _ => split <;> exact .nil
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          simp only [List.flatMap_nil, List.any_nil, Bool.false_eq_true, false_iff]
          rintro ⟨x, hx, h1, -⟩
          rw [List.mem_singleton] at hx; subst hx; exact hnoReg.1 h1.symm
        | shared _ =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.flattenProjInput,
            List.any_cons, List.any_nil, Bool.or_false, Val.containsBorrowShrRes, beq_iff_eq, List.mem_singleton]
          exact ⟨fun h => ⟨_, rfl, rfl, h.symm⟩, fun ⟨_, rfl, _, h⟩ => h.symm⟩
        | sharedOpaque _ _ hbor' heq' =>
          have hb_eq := (eqUpToRegions_hasBorrows_st heq').symm.trans hbor'
          rw [hnoBor] at hb_eq; cases hb_eq
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨hmem_reg, state_containsLoanShr_of_findSharedLoanVal? hfind, _, hS⟩
      · cases hpi <;> rfl
    isplitl [Hshr Haddr]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hvs with
      | nil =>
        refine (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows fun p hp => ?_).2
        cases hpi with
        | ignore _ => cases hp
        | shared _ => cases hp
        | sharedOpaque _ _ hbor' heq' =>
          have hb_eq := (eqUpToRegions_hasBorrows_st heq').symm.trans hbor'
          rw [hnoBor] at hb_eq; cases hb_eq
      | cons _ _ => simp [llbcMutProjSlotsAt] at hlen
    · ipureintro; intro r u_in ps_in hpi
      cases hpi with
      | ignore _ | shared _ => dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
      | sharedOpaque _ _ hbor' heq' =>
        have hb_eq := (eqUpToRegions_hasBorrows_st heq').symm.trans hbor'
        rw [hnoBor] at hb_eq; cases hb_eq
  | @sharedOpaque ℓ ρ_b τ_b τ_in τ_sv h_loan σ hmem_reg hbor hflat hloan heq_b heq_sv hnoRawPtr =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩, _⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ (.symB σ τ_sv) hfind
    rw [hS] at hS'; cases hS'
    dsimp only [ValMatchesLLBCShr] at hm'
    obtain ⟨shrOrig, _, _, hsym_sv, _, hsz_sv⟩ := hm'
    have hsym_in := hsym_sv.of_eqUpToRegions_noRawPtr heq_sv hnoRawPtr
    have hsz_in : u_pl.sizeof = τ_in.sizeof := hsz_sv.trans (eqUpToRegions_sizeof_eq_st heq_sv)
    have hdt_in : DataValHasTy hv (eraseTyData τ_in) :=
      eqUpToRegions_eraseTyData_st heq_sv ▸ hsym_sv.valHasType
    iexists [(ρ_b, ℓ, q, u_pl)], [], [(ρ_b, L ℓ, q, u_pl)]
    isplitl []
    · ipureintro
      refine ⟨.shrProj hbor hflat hdt_in,
        List.Forall₂.cons ⟨rfl, rfl, by simp [hbor, hsym_in, hflat], hsz_in⟩ List.Forall₂.nil,
        by simp, by simp [shrFold, FracMap.add_empty],
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi _ _ _ => ?_,
        fun r u_in ps_in hpi ℓ' => ?_, fun x hx => ?_,
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun r u_in ps_in hpi => ?_⟩
      · cases hpi with | ignore _ => exact .nil | shared _ => exact .nil | sharedOpaque _ _ _ _ => split <;> exact .nil
      · cases hpi with | ignore _ => exact .nil | shared _ => exact .nil | sharedOpaque _ _ _ _ => split <;> exact .nil
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          simp only [List.flatMap_nil, List.any_nil, Bool.false_eq_true, false_iff]
          rintro ⟨x, hx, h1, -⟩
          rw [List.mem_singleton] at hx; subst hx; exact hnoReg.1 h1.symm
        | shared hnb =>
          have hb_eq : τ_b.hasBorrows = Bool.true := (eqUpToRegions_hasBorrows_st heq_b).trans hbor
          rw [hb_eq] at hnb; cases hnb
        | @sharedOpaque _ _ _ _ _ hr_mem _ _ =>
          by_cases hr : r == ρ_b
          · have hr_eq : r = ρ_b := beq_iff_eq.mp hr
            simp only [hr, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              Val.flattenProjInput, List.any_cons, List.any_nil, Bool.or_false,
              Val.containsBorrowShrRes, beq_iff_eq, List.mem_singleton]
            exact ⟨fun h => ⟨_, rfl, hr_eq.symm, h.symm⟩, fun ⟨_, rfl, _, h⟩ => h.symm⟩
          · have hr_ne : r ≠ ρ_b := fun h => hr (beq_iff_eq.mpr h)
            simp only [hr, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.any_nil,
              Bool.false_eq_true, false_iff, List.mem_singleton]
            rintro ⟨_, rfl, h1, -⟩; exact hr_ne h1.symm
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨hmem_reg, state_containsLoanShr_of_findSharedLoanVal? hfind, _, hS⟩
      · cases hpi with
        | ignore _ | shared _ | sharedOpaque _ _ _ _ => rfl
    isplitl [Hshr Haddr]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr Haddr]; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hvs with
      | nil =>
        refine (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows fun p hp => ?_).2
        cases hpi with
        | ignore _ | shared _ | sharedOpaque _ _ _ _ => cases hp
      | cons _ _ => simp [llbcMutProjSlotsAt] at hlen
    · ipureintro; intro r u_in ps_in hpi
      cases hpi with
      | ignore _ | shared _ | sharedOpaque _ _ _ _ =>
        dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
  | @«mut» ℓ v₀ ρ' τ _ hnoBor hplain _ hty =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_in, %hveq, H⟩, _⟩
    subst hveq
    icases ((BI.exists_intro fl).trans
      (OwnValFrac.ownPlainValTy_of_hasPlainTy (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩))) $$ H with
      ⟨%hpt, %hf⟩
    iexists [], [], []
    isplitl []
    · ipureintro
      refine ⟨.mut hnoBor hpt, List.Forall₂.nil, .nil, hf,
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi _ _ _ => ?_,
        fun r u_in ps_in hpi _ => ?_,
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun r u_in ps_in hpi => ?_⟩
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          have hne : (ρ' == r) = false := beq_eq_false_iff_ne.mpr (fun h => hnoReg.1 h.symm)
          simp [llbcLoansAt, hne]
        | «mut» _ =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.flattenProjInput,
            activeBorrowMutTys, llbcLoansAt, beq_self_eq_true, ↓reduceIte, Val.ty]
          exact .cons ⟨rfl, rfl⟩ .nil
        | mutKeyPres _ _ _ _ _ _ _ _ => simp [Val.isPlainVal] at hplain
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          have hne : (ρ' == r) = false := beq_eq_false_iff_ne.mpr (fun h => hnoReg.1 h.symm)
          simp [llbcBorrowsOutKPAt, hne]
        | «mut» _ =>
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.flattenProjInput,
            activeBorrowMutTys, llbcBorrowsOutKPAt, beq_self_eq_true, ↓reduceIte, hnoBor,
            Bool.and_false]
          exact .cons ⟨rfl, rfl, rfl⟩ .nil
        | mutKeyPres _ _ _ _ _ _ _ _ => simp [Val.isPlainVal] at hplain
      · cases hpi with
        | ignore _ | «mut» _ => simp [Val.flattenProjInput, Val.containsBorrowShrRes]
        | mutKeyPres _ _ _ _ _ _ _ _ => simp [Val.isPlainVal] at hplain
      · cases hpi with
        | ignore _ | «mut» _ => rfl
        | mutKeyPres _ _ _ _ _ _ _ _ => simp [Val.isPlainVal] at hplain
    isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hvs with
      | nil =>
        refine (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows fun p hp => ?_).2
        cases hpi with
        | ignore _ | «mut» _ => cases hp
        | mutKeyPres _ _ _ _ _ _ _ _ => simp [Val.isPlainVal] at hplain
      | cons _ _ => simp [llbcMutProjSlotsAt] at hlen
    · ipureintro; intro r u_in ps_in hpi
      cases hpi with
      | ignore _ | «mut» _ => dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
      | mutKeyPres _ _ _ _ _ _ _ _ => simp [Val.isPlainVal] at hplain
  | @mutKeyPres ℓ σ_old τ_sv τ_in ρ_b hmem_reg hkpNonEmpty hkpCov hinnerRegs hflat hbor heq heqRef hnoTopRef hnoInnerMut hnoRawPtr =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %v_in_l, %hveq, %shrOrig, ⟨_, %hS, %hsym, %hsm_s, _, %hfb, _⟩⟩, _⟩
    subst hveq hfb
    have htop_sv : τ_sv.hasTopRef = Bool.false := (eqUpToRegions_hasTopRef_st heq).trans hnoTopRef
    have hnil := symShrLeaves_eq_nil_of_hasTopRef_false (v_llbc := v_in_l) (hv := hv) htop_sv
    have hshr_nil : shrOrig = [] := symShrLeaves_length_of_nil hnil hsm_s
    subst hshr_nil
    have hsym_in := hsym.of_eqUpToRegions_noRawPtr heq hnoRawPtr
    iexists [], [], []
    isplitl []
    · ipureintro
      refine ⟨.mutProj hbor hflat hsym_in, .nil, .nil, rfl,
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi paramKP idx hkp => ?_,
        fun r u_in ps_in hpi _ => ?_,
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun r u_in ps_in hpi => ?_⟩
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          have hne : (ρ_b == r) = false := beq_eq_false_iff_ne.mpr (fun h => hnoReg.1 h.symm)
          simp [llbcLoansAt, hne]
        | «mut» hnb => simp [Val.hasNoBorrows] at hnb
        | mutKeyPres _ _ _ _ _ _ _ _ =>
          by_cases hr : r == ρ_b
          · have hr' : (ρ_b == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
            simp [hr, hr', Val.flattenProjInput, activeBorrowMutTys, llbcLoansAt, Val.ty]
          · have hr' : (ρ_b == r) = Bool.false := beq_false_of_ne (fun h => hr (beq_iff_eq.mpr h.symm))
            simp [hr, hr', llbcLoansAt]
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          have hne : (ρ_b == r) = false := beq_eq_false_iff_ne.mpr (fun h => hnoReg.1 h.symm)
          simp [llbcBorrowsOutKPAt, hne]
        | «mut» hnb => simp [Val.hasNoBorrows] at hnb
        | mutKeyPres _ _ _ _ _ _ _ _ =>
          have hne_kp : Bool.not (keyPresRegionsFor paramKP idx).isEmpty = Bool.true := by
            rw [← hkp]; cases hkp_eq : kpRegions with
            | nil => exact absurd hkp_eq hkpNonEmpty
            | cons _ _ => rfl
          by_cases hr : r == ρ_b
          · have hr' : (ρ_b == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
            simp only [hr, hr', ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              Val.flattenProjInput, activeBorrowMutTys, llbcBorrowsOutKPAt, hbor, Bool.and_true, Val.ty]
            rw [hne_kp]
            exact .cons ⟨rfl, rfl, σ_old, SymReal.owned v_in_l [], by simp [absProjKeyPresFor?], hS, rfl, rfl⟩ .nil
          · have hr' : (ρ_b == r) = Bool.false := beq_false_of_ne (fun h => hr (beq_iff_eq.mpr h.symm))
            simp [hr, hr', llbcBorrowsOutKPAt]
      · cases hpi with
        | ignore _ => simp
        | «mut» hnb => simp [Val.hasNoBorrows] at hnb
        | mutKeyPres _ _ _ _ _ _ _ _ => split <;> simp [Val.flattenProjInput, Val.containsBorrowShrRes]
      · cases hpi with
        | ignore _ => rfl
        | «mut» hnb => simp [Val.hasNoBorrows] at hnb
        | mutKeyPres _ _ _ _ _ _ _ _ =>
          split <;> simp [llbcMutProjSlotsAt, AbsProj.projBorrowsSlotData?]
    isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hvs with
      | nil =>
        refine (concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows fun p hp => ?_).2
        cases hpi with
        | ignore _ => cases hp
        | «mut» hnb => simp [Val.hasNoBorrows] at hnb
        | mutKeyPres _ _ _ _ _ _ _ _ =>
          split at hp
          · simp only [List.mem_singleton] at hp; subst hp; rfl
          · cases hp
      | cons _ _ => simp [llbcMutProjSlotsAt] at hlen
    · ipureintro; intro r u_in ps_in hpi
      cases hpi with
      | ignore _ => dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
      | «mut» hnb => simp [Val.hasNoBorrows] at hnb
      | mutKeyPres _ _ _ _ _ _ _ _ =>
        split <;> (dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial)
  | @symProj σ τ_sv τ_in hbor hflat hregs heq hhead hnoRefInRef hnoRawPtr =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac, valAllSymBs]
    iintro ⟨⟨%fl, %shrOrig, ⟨_, %hS, %hsym, %hsm_s, _, %hfb, _⟩⟩, Hsb⟩
    subst hfb
    have hsym_in := hsym.of_eqUpToRegions_noRawPtr heq hnoRawPtr
    have htm_in := hsym_in.to_tyMatchesLLBC_of_flatMut hflat
    obtain ⟨xs, hsm_in, hxs_map, hxs_reg⟩ :=
      symShrLeaves_to_shrTokMatch_of_eqUpToRegions heq hnoRawPtr hflat hsym hsm_s
    have hcon_noMut : ∀ r u_in ps_in, ProjInput r kpRegions (.symB σ τ_sv) τ_in u_in ps_in →
        u_in = [] ∧ (ps_in = [] ∨ ps_in = [.projBorrows σ τ_in [r]]) := by
      intro r u_in ps_in hpi
      cases hpi with
      | ignore _ => exact ⟨rfl, .inl rfl⟩
      | symProj _ _ _ _ _ => exact ⟨rfl, .inr rfl⟩
    iexists [], xs, xs
    isplitl []
    · ipureintro
      refine ⟨htm_in, hsm_in, by simp, rfl,
        fun r u_in ps_in hpi => ?_, fun r u_in ps_in hpi _ _ _ => ?_,
        fun r u_in ps_in hpi _ => ?_, fun _ hx => False.elim (List.not_mem_nil hx),
        fun x hx => ⟨hxs_reg x hx, hregs x.1 (hxs_reg x hx)⟩,
        fun r u_in ps_in hpi => ?_⟩
      · obtain ⟨rfl, _⟩ := hcon_noMut r u_in ps_in hpi
        rw [llbcLoansAt_eq_nil_of_isSymProjHead hhead]; exact .nil
      · obtain ⟨rfl, _⟩ := hcon_noMut r u_in ps_in hpi
        rw [llbcBorrowsOutKPAt_eq_nil_of_isSymProjHead hhead]; exact .nil
      · obtain ⟨rfl, _⟩ := hcon_noMut r u_in ps_in hpi; simp
      · cases hpi with
        | ignore hnoReg =>
          rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg]; rfl
        | symProj _ _ _ _ _ =>
          cases τ_in with
          | adt s =>
            have hsb : s.hasBorrows = Bool.true := hbor
            simp only [AbsProj.projBorrowsSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
              List.filterMap_cons, List.filterMap_nil]
            cases giveBackDataTy? [r] (.adt s) <;> rfl
          | sum τ₀ τ₁ =>
            have hsb : (τ₀.sum τ₁).hasBorrows = Bool.true := hbor
            simp only [AbsProj.projBorrowsSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
              List.filterMap_cons, List.filterMap_nil]
            cases giveBackDataTy? [r] (.sum τ₀ τ₁) <;> rfl
          | _ => simp [Ty.isSymProjHead] at hhead
    isplitl [Hsb]
    · dsimp only [symRawShrBagOf]
      rw [hS]; dsimp only [SymReal.shrOrig]
      icases Hsb with ⟨Hsb', _⟩
      rw [show (xs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          (xs.map fun x => (x.2.1, x.2.2.1, x.2.2.2)).map (fun y => (y.1, y.2.1.toShrFrac, y.2.2)) from by
        simp [List.map_map]]
      iapply (symRawShrTokBag_iff_rawShrTokBag _).mp
      rw [hxs_map]; iexact Hsb'
    isplitl []
    · ipureintro; intro r u_in ps_in hpi hvs hlen
      cases hpi with
      | ignore hnoReg =>
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hnoReg] at hlen ⊢
        cases hvs with | nil => exact BI.Affine.affine | cons _ _ => simp at hlen
      | symProj _ _ _ _ _ =>
        cases τ_in with
        | adt s =>
          have hsb : s.hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.adt s) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [absProjMutOutputs]; simp [hgb]; exact BI.Affine.affine
            | cons _ _ => simp at hlen
          | some dty =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [concreteProjMut, absProjMutOutputs, projMutAtom]
                rw [hgb, hS]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | sum τ₀ τ₁ =>
          have hsb : (τ₀.sum τ₁).hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.sum τ₀ τ₁) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [absProjMutOutputs]; simp [hgb]; exact BI.Affine.affine
            | cons _ _ => simp at hlen
          | some dty =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [concreteProjMut, absProjMutOutputs, projMutAtom]
                rw [hgb, hS]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | _ => simp [Ty.isSymProjHead] at hhead
    · ipureintro; intro r u_in ps_in hpi
      have hequiv := projResShr_iff_rawShrTokBag_concreteProjShr (GF := GF) (γt := γt)
        (r := r) htm_in hflat hsm_in
      cases hpi with
      | ignore _ => dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
      | symProj _ _ _ _ _ =>
        dsimp only [absProjShrOutputs, projShrAtom]; rw [hS]
        dsimp only [SymReal.shrOrig, SymReal.lv]
        rw [← hxs_map]
        iintro ⟨Hshr, Hproj⟩
        isplitl [Hshr Hproj]
        · iapply hequiv.mpr; iframe Hshr Hproj
        · ipureintro; trivial

private theorem borrowMut_sum_pos_of_mem {ℓ : Loan} {v : Val} :
    ∀ {vs : List Val}, v ∈ vs → 0 < v.countBorrowMut ℓ → 0 < (vs.map (·.countBorrowMut ℓ)).sum
  | [], hmem, _ => by cases hmem
  | _ :: tl, hmem, hp => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · omega
    · have := borrowMut_sum_pos_of_mem htl hp; omega

/-- List-level extraction for the arguments of a general call (Stage 1a, shape of `evalArgs_lwp_sound`). -/
private theorem callArgs_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω : LLBCSharp.State}
    {regions : List RegionVar} {paramKP : List (Nat × List RegionVar)}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ_s : DataEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ_s v_shr u_pl hv_s S_sym)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty},
      WellTypedArgs Ω regions paramKP idx vs τs →
      (∀ ℓ, (vs.map (·.countBorrowMut ℓ)).sum ≤ 1) →
    ∀ {fs : List FracMap} {llbcs : List LLBC.Val} {hvs : List DataVal} {pls : List PL.PLVal}
      {us : List LLBC.Unnamed},
      fs.length = vs.length → llbcs.length = vs.length → hvs.length = vs.length →
      pls.length = vs.length → us.length = vs.length →
      ([∗list] p ∈ vs.zip (fs.zip (llbcs.zip (hvs.zip (pls.zip us)))),
        LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
        symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
        (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ⊢
      ∃ (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
        (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
        ⌜List.Forall₂ (fun τ v_hv => TyMatchesLLBC τ v_hv.1 v_hv.2) τs (llbcs.zip hvs) ∧
          ShrTokMatch allShrs
            ((τs.zip (llbcs.zip hvs)).flatMap fun q => llbcShrLeaves q.1 q.2.1 q.2.2) ∧
          allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
          (∀ acc, fs.foldl FracMap.add acc = FracMap.add acc (shrFold inShrs)) ∧
          (∀ r us_in projs_in, ProjInputs r paramKP idx vs τs us_in projs_in →
            List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
              ((us_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
              ((τs.zip llbcs).flatMap fun q => llbcLoansAt r q.1 q.2)) ∧
          (∀ r ps_in_vals projs_in (ps : List (Var × Ty)),
            ps.map Prod.snd = τs →
            ProjInputs r paramKP idx vs τs ps_in_vals projs_in →
            List.Forall₂ (fun kp sl =>
              kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
              match kp.2.2 with
              | none => absProjKeyPresFor? sl.1 projs_in = none
              | some (v_in_l, shr_in) =>
                  ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
                    S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
              (llbcBorrowsOutKPListAt r paramKP idx ps llbcs)
              ((ps_in_vals.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)) ∧
          (∀ r us_in projs_in, ProjInputs r paramKP idx vs τs us_in projs_in → ∀ ℓ,
            ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
              ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
          (∀ x ∈ inShrs, x.1 ∈ regions ∧ Ω.containsLoanShr x.2.1 ∧
            ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
          (∀ x ∈ symShrs, x.1 ∈ regions) ∧
          (∀ r us_in projs_in (ps : List (Var × Ty)), ps.map Prod.snd = τs →
            ProjInputs r paramKP idx vs τs us_in projs_in →
            (projs_in.filterMap AbsProj.projBorrowsSlotData?).length =
              ((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)⌝ ∗
        ([∗list] p ∈ pls.zip (llbcs.zip us),
          LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ∗
        rawShrTokBag γt (allShrs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        ⌜∀ r us_in projs_in (ps : List (Var × Ty)), ps.map Prod.snd = τs →
          ProjInputs r paramKP idx vs τs us_in projs_in →
          ∀ hvs, hvs.length = ((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
            concreteProjMut (GF := GF) γt r ((ps.zip llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
              absProjMutOutputs γt S_sym projs_in hvs⌝ ∗
        ⌜∀ r us_in projs_in (ps : List (Var × Ty)), ps.map Prod.snd = τs →
          ProjInputs r paramKP idx vs τs us_in projs_in →
          rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
            concreteProjShr γt r ((ps.zip llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ⊢
            absProjShrOutputs γt S_sym projs_in⌝ := by
  intro idx vs τs hwts huniq_bms
  induction hwts with
  | nil idx₀ =>
    intro fs llbcs hvs pls us h1 h2 h3 h4 h5
    simp only [List.length_nil, List.length_eq_zero_iff] at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    iintro _
    iexists [], [], []
    isplitl []
    · ipureintro
      refine ⟨.nil, .nil, .nil, fun acc => by simp [shrFold], fun r _ _ hpi => ?_,
        fun r us_in projs_in ps hps hpi => ?_, fun r us_in projs_in hpi ℓ => ?_,
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun _ hx => False.elim (List.not_mem_nil hx),
        fun r us_in projs_in ps hps hpi => ?_⟩
      · cases hpi; exact .nil
      · cases hpi; cases ps <;> simp at hps ⊢; simp [llbcBorrowsOutKPListAt]
      · cases hpi; simp
      · cases hpi; cases ps <;> simp at hps ⊢
    isplitl []; · simp only [List.zip_nil_left]; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []; · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
    isplitl []
    · ipureintro; intro r us_in projs_in ps hps hpi hvs' hlen
      cases hpi; cases ps <;> simp at hps ⊢
      cases hvs' with | nil => exact BI.Affine.affine | cons _ _ => simp at hlen
    · ipureintro; intro r us_in projs_in ps hps hpi
      cases hpi; cases ps <;> simp at hps ⊢
      dsimp only [absProjShrOutputs]; iintro ⟨_, _⟩; ipureintro; trivial
  | @cons idx₀ v vs' τ τs' hwt hwts' ih =>
    intro fs llbcs hvs pls us h1 h2 h3 h4 h5
    cases fs with | nil => simp at h1 | cons f fs' =>
    cases llbcs with | nil => simp at h2 | cons l llbcs' =>
    cases hvs with | nil => simp at h3 | cons hv hvs' =>
    cases pls with | nil => simp at h4 | cons pl pls' =>
    cases us with | nil => simp at h5 | cons u us' =>
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3 h4 h5
    have huniq_head : ∀ ℓ, v.countBorrowMut ℓ ≤ 1 := fun ℓ => by
      have := huniq_bms ℓ; simp only [List.map_cons, List.sum_cons] at this; omega
    have huniq_tail : ∀ ℓ, (vs'.map (·.countBorrowMut ℓ)).sum ≤ 1 := fun ℓ => by
      have := huniq_bms ℓ; simp only [List.map_cons, List.sum_cons] at this; omega
    have hdisj_head : ∀ ℓ, v.containsBorrowMut ℓ = Bool.true →
        ∀ v' ∈ vs', v'.containsBorrowMut ℓ = Bool.false := fun ℓ hc v' hv' => by
      by_cases hc' : v'.containsBorrowMut ℓ = Bool.true
      · have p₀ := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc
        have p₁ := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hc'
        have hs := borrowMut_sum_pos_of_mem hv' p₁
        have hsum := huniq_bms ℓ; simp only [List.map_cons, List.sum_cons] at hsum; omega
      · exact Bool.eq_false_iff.mpr hc'
    have hdisj_tail : ∀ ℓ, (∃ v' ∈ vs', v'.containsBorrowMut ℓ = Bool.true) →
        v.containsBorrowMut ℓ = Bool.false := fun ℓ ⟨v', hv', hc'⟩ => by
      by_cases hc : v.containsBorrowMut ℓ = Bool.true
      · rw [hdisj_head ℓ hc v' hv'] at hc'; cases hc'
      · exact Bool.eq_false_iff.mpr hc
    simp only [List.zip_cons_cons]
    iintro ⟨⟨Hconc, Ha, Hsb, %ρ_arg, Hv⟩, Hrest⟩
    ihave Hpack₀ : OwnValFrac (GF := GF) γt L S ρ_arg f v l hv S_sym ∗ symRawShrBagOf γt S_sym (valAllSymBs v) $$ [Hv Hsb]
    · iframe Hv Hsb
    icases ownValFrac_wellTypedArg_extract hval hall huniq hwt huniq_head $$ Hpack₀ with
      ⟨%in₀, %sym₀, %all₀, ⟨%ht, %hm, %hp₀, %hf, %hpi, %hkp, %hsh, %hmem₀, %hsym₀, %hpm_len₀⟩, Hb₀, %hpm_ent₀, %hps_ent₀⟩
    icases ih huniq_tail h1 h2 h3 h4 h5 $$ Hrest with
      ⟨%in₁, %sym₁, %all₁, ⟨%ht', %hm', %hp₁, %hf', %hpi', %hkp', %hsh', %hmem₁, %hsym₁, %hpm_len₁⟩, Hl, Hb₁, %hpm_ent₁, %hps_ent₁⟩
    iexists in₀ ++ in₁, sym₀ ++ sym₁, all₀ ++ all₁
    isplitl []
    · ipureintro
      refine ⟨.cons ht ht', ?_, ?_, fun acc => ?_, fun r us_in projs_in hpi_s => ?_,
        fun r us_in projs_in ps hps hpi_s => ?_, fun r us_in projs_in hpi_s ℓ => ?_,
        fun x hx => (List.mem_append.mp hx).elim (hmem₀ x) (hmem₁ x),
        fun x hx => (List.mem_append.mp hx).elim (fun h => (hsym₀ x h).2) (hsym₁ x),
        fun r us_in projs_in ps hps hpi_s => ?_⟩
      · simp only [List.flatMap_cons]; exact List.Forall₂.append hm hm'
      · rw [List.map_append]
        refine (List.Perm.append hp₀ hp₁).trans ?_
        simp only [List.append_assoc]
        exact .append .rfl (List.perm_append_comm.trans
          (by simp only [List.append_assoc]; exact .append .rfl List.perm_append_comm))
      · rw [List.foldl_cons, hf' (FracMap.add acc f), hf, shrFold_append, FracMap.add_assoc]
      · cases hpi_s with | @cons _ _ _ _ _ vals₀ vals₁ projs₀ projs₁ hh ht_p =>
        simp only [List.flatMap_append, List.flatMap_cons]
        exact List.Forall₂.append (hpi r _ _ hh) (hpi' r _ _ ht_p)
      · cases ps with
        | nil => simp at hps
        | cons p ps' =>
          simp only [List.map_cons, List.cons.injEq] at hps
          cases hps.1
          cases hpi_s with | @cons _ _ _ _ _ vals₀ vals₁ projs₀ projs₁ hh ht_p =>
          simp only [llbcBorrowsOutKPListAt_append, List.flatMap_append]
          have hfa₀ : List.Forall₂ (fun kp sl =>
              kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
              match kp.2.2 with
              | none => absProjKeyPresFor? sl.1 (projs₀ ++ projs₁) = none
              | some (v_in_l, shr_in) =>
                  ∃ σ_old r_old, absProjKeyPresFor? sl.1 (projs₀ ++ projs₁) = some (σ_old, sl.2) ∧
                    S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
              (llbcBorrowsOutKPAt r paramKP idx₀ p.2 l)
              ((vals₀.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) := by
            have h_raw := hkp r _ _ hh paramKP idx₀ rfl
            refine forall₂_imp_mem h_raw fun kp _ sl hsl h => ?_
            obtain ⟨h1', h2', hm_k⟩ := h
            refine ⟨h1', h2', ?_⟩
            cases hopt : kp.2.2 with
            | none =>
              rw [hopt] at hm_k
              have hnot₁ := absProjKeyPresFor?_none_of_not_containsBorrowMut_list ht_p
                (hdisj_head sl.1 (projInput_containsBorrowMut_of_borrowMut hh sl (by simpa [List.flatMap_assoc] using hsl)))
              exact absProjKeyPresFor?_append_left.1 hm_k hnot₁
            | some _ =>
              rw [hopt] at hm_k
              obtain ⟨σ_old, r_old, hpk, hS, hlv, hsh⟩ := hm_k
              exact ⟨σ_old, r_old, absProjKeyPresFor?_append_left.2 _ hpk, hS, hlv, hsh⟩
          have hfa₁ : List.Forall₂ (fun kp sl =>
              kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
              match kp.2.2 with
              | none => absProjKeyPresFor? sl.1 (projs₀ ++ projs₁) = none
              | some (v_in_l, shr_in) =>
                  ∃ σ_old r_old, absProjKeyPresFor? sl.1 (projs₀ ++ projs₁) = some (σ_old, sl.2) ∧
                    S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
              (llbcBorrowsOutKPListAt r paramKP (idx₀ + 1) ps' llbcs')
              ((vals₁.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys) := by
            have h_raw := hkp' r _ _ ps' hps.2 ht_p
            refine forall₂_imp_mem h_raw fun kp _ sl hsl h => ?_
            obtain ⟨h1', h2', hm_k⟩ := h
            refine ⟨h1', h2', ?_⟩
            have hnot₀ := absProjKeyPresFor?_none_of_not_containsBorrowMut hh
              (hdisj_tail sl.1 (projInputs_containsBorrowMut_of_borrowMut ht_p sl (by simpa [List.flatMap_assoc] using hsl)))
            rw [absProjKeyPresFor?_append_right hnot₀]; exact hm_k
          exact List.Forall₂.append hfa₀ hfa₁
      · cases hpi_s with | @cons _ _ _ _ _ _ _ _ _ hh ht_p =>
        rw [List.flatMap_append, List.any_append, Bool.or_eq_true, hsh r _ _ hh ℓ, hsh' r _ _ ht_p ℓ]
        constructor
        · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
          · exact ⟨x, List.mem_append_left _ hx, h⟩
          · exact ⟨x, List.mem_append_right _ hx, h⟩
        · rintro ⟨x, hx, h⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact .inl ⟨x, hx, h⟩
          · exact .inr ⟨x, hx, h⟩
      · cases ps with
        | nil => simp at hps
        | cons p ps' =>
          simp only [List.map_cons, List.cons.injEq] at hps
          cases hps.1
          cases hpi_s with | @cons _ _ _ _ _ _ _ _ _ hh ht_p =>
          simp [List.filterMap_append, List.zip_cons_cons, List.flatMap_cons,
            hpm_len₀ r _ _ hh, hpm_len₁ r _ _ ps' hps.2 ht_p]
    isplitl [Hconc Ha Hl]
    · isplitl [Hconc Ha]; · iframe Hconc Ha
      · iexact Hl
    isplitl [Hb₀ Hb₁]
    · rw [List.map_append]; iapply (rawShrTokBag_append _ _).mpr; iframe Hb₀ Hb₁
    isplitl []
    · ipureintro; intro r us_in projs_in ps hps hpi_s hvs' hlen
      cases ps with
      | nil => simp at hps
      | cons p ps' =>
        simp only [List.map_cons, List.cons.injEq] at hps
        cases hps.1
        cases hpi_s with | @cons _ _ _ _ _ _ _ _ _ hh ht_p =>
        simp only [List.zip_cons_cons, List.flatMap_cons] at hlen ⊢
        exact concreteProjMut_append_ent_absProjMutOutputs (hpm_len₀ r _ _ hh)
          (hpm_ent₀ r _ _ hh) (hpm_ent₁ r _ _ ps' hps.2 ht_p) hvs' hlen
    · ipureintro; intro r us_in projs_in ps hps hpi_s
      cases ps with
      | nil => simp at hps
      | cons p ps' =>
        simp only [List.map_cons, List.cons.injEq] at hps
        cases hps.1
        cases hpi_s with | @cons _ _ _ _ _ _ _ _ _ hh ht_p =>
        simp only [List.zip_cons_cons, List.flatMap_cons]
        rw [show shrTokAt r (sym₀ ++ sym₁) = shrTokAt r sym₀ ++ shrTokAt r sym₁ from by simp [shrTokAt]]
        iintro ⟨Hshr, Hproj⟩
        icases (rawShrTokBag_append _ _).mp $$ Hshr with ⟨Hs₀, Hs₁⟩
        icases (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mp $$ Hproj with ⟨Hp₀, Hp₁⟩
        iapply (absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) _ _).mpr
        isplitl [Hs₀ Hp₀]
        · iapply (hps_ent₀ r _ _ hh); iframe Hs₀ Hp₀
        · iapply (hps_ent₁ r _ _ ps' hps.2 ht_p); iframe Hs₁ Hp₁

private theorem callSymbolic_peek_dest {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List Loan} {symBs_held : List SymId}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n : LLBCSharp.State} {ρ₀ ρ_n : SemEnv Eff} {dest : Place} {h : Hole} {v_p : Val}
    (henv : EnvMatchesBMap bMap env) (hstep_n : EnvStepRel Ω₀ Ω_n)
    (hchg_n : ∀ x, ρ_n.getVar x ≠ ρ₀.getVar x → ∃ σ, x = .sym σ ∧ Ω_n.FreshSym σ)
    (hres_n : ResolvePlace Ω_n .mut dest h) (hlook_n : Ω_n.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) :
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω_n ρ_n ⊢
      OwnIntermWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω_n ρ_n ∗
      ⌜v_p.isBot = Bool.false → ∃ hv_p : DataVal,
        (∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some hv_p) ∧
        translatePlaceITree Ω₀ dest ρ₀ = LeanDev.ITree.ITree.ret hv_p⌝ := by
  by_cases hbot : v_p.isBot = Bool.true
  · iintro Hown; isplitl [Hown]
    · iexact Hown
    · ipureintro; intro hnb; rw [hbot] at hnb; cases hnb
  · have hnb : v_p.isBot = Bool.false := Bool.eq_false_iff.mpr hbot
    have hroot_eq := ResolvePlace.root_of_ne_imm hres_n (by decide)
    have hlook_r := hlook_n
    rw [State.lookup_eq_root_valLookup, hroot_eq] at hlook_r
    dsimp only [Hole.ofRoot] at hlook_r
    cases hget : Ω_n.get? (.var dest.rootVar) with
    | none =>
      have hb : Ω_n.lookup (.id (.var dest.rootVar)) = none := hget
      rw [hb, Option.bind_none] at hlook_r; cases hlook_r
    | some v_root =>
      rw [show Ω_n.lookup (.id (.var dest.rootVar)) = some v_root from hget, Option.bind_some] at hlook_r
      have hvr_nb : v_root.isBot = Bool.false := val_isBot_false_of_lookup hlook_r hnb
      iintro Hown
      icases OwnIntermWith.focus_var_env henv hget $$ Hown with
        ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %he_bi, %hρ_n_r⟩, Hpt, Hv, Hclose⟩
      have hρ_n_eq : ρ_n.getVar (.prog dest.rootVar) = ρ₀.getVar (.prog dest.rootVar) :=
        Classical.byContradiction fun hne => by
          obtain ⟨σ, heq, _⟩ := hchg_n _ hne; cases heq
      have hρ₀_r : ρ₀.getVar (.prog dest.rootVar) = some hv_root := hρ_n_eq.symm.trans (hρ_n_r hvr_nb)
      have hv_strip : v_p.stripLoans = v_p := by cases v_p <;> first | rfl | cases hoverwrite
      have hv_nolm : ∀ ℓ τ, v_p.stripLoans ≠ .loanMut ℓ τ := fun ℓ τ heq => by
        rw [hv_strip] at heq; subst heq; cases hoverwrite
      have hsym_eq : ∀ σ, Ω_n.containsSym σ → ρ₀.getVar (.sym σ) = ρ_n.vars.lookup? (.sym σ) :=
        fun σ hc => Classical.byContradiction fun hne => by
          obtain ⟨σ', heq, hfr⟩ := hchg_n _ (Ne.symm hne)
          cases heq; exact hfr hc
      icases ((BI.and_intro .rfl
          (OwnValLoanFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
            ValMatchesLLBC.translatePlace_of_envStepRel hm hstep_n hres_n
              (by decide) hget hlook_n (by rw [hv_strip]; exact hnb) hv_nolm hρ₀_r (hρ_n_r hvr_nb)
              hsym_eq))).trans
          BI.persistent_and_sep_mp) $$ Hv with
        ⟨Hv, %hv_p, %hlu, %hwp_p⟩
      isplitl [Hpt Hv Hclose]
      · iapply Hclose; iframe Hpt Hv
      · ipureintro; intro _; exact ⟨hv_p, ⟨hv_root, hρ₀_r, hlu⟩, hwp_p⟩

private theorem evalArgsEnvI_props {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {S₀ S₁ : EnvStateITree Eff} {ops : List Operand} {vs : List Val}
    (h : EvalArgsEnvI m S₀ ops vs S₁) :
    EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs ∧
      (∀ y, (∀ σ, y ≠ .sym σ) → S₁.ρ.getVar y = S₀.ρ.getVar y) ∧
      (∀ a, S₁.ρ.getBack a = S₀.ρ.getBack a) ∧
      (∀ σ, S₁.Ω.containsSym σ → S₀.Ω.containsSym σ ∧
        S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ)) ∧
      (∀ x, S₁.ρ.getVar x ≠ S₀.ρ.getVar x → ∃ σ, x = .sym σ ∧ S₁.Ω.FreshSym σ) := by
  suffices hmain : EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs ∧
      (∀ y, (∀ σ, y ≠ .sym σ) → S₁.ρ.getVar y = S₀.ρ.getVar y) ∧
      (∀ a, S₁.ρ.getBack a = S₀.ρ.getBack a) ∧
      (∀ σ, S₁.Ω.containsSym σ → S₀.Ω.containsSym σ ∧
        S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ)) by
    refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, fun x hne => ?_⟩
    by_cases hex : ∃ σ, x = .sym σ
    · obtain ⟨σ, rfl⟩ := hex
      exact ⟨σ, rfl, fun hc => hne (hmain.2.2.2.2 σ hc).2⟩
    · exact absurd (hmain.2.2.1 x fun σ heq => hex ⟨σ, heq⟩) hne
  induction h with
  | nil S => exact ⟨EnvStepRel.refl S.Ω, rfl, fun _ _ => rfl, fun _ => rfl, fun _ hc => ⟨hc, rfl⟩⟩
  | @cons S_a S_b S_c _ _ _ _ he₀ _ ih =>
    obtain ⟨hstep₀, habs₀⟩ := EvalOpEnvI.envStepRel_and_abs he₀
    refine ⟨EnvStepRel.trans hstep₀ ih.1, ih.2.1.trans habs₀,
      fun y hy => (ih.2.2.1 y hy).trans (EvalOpEnvI.lookup?_eq_of_ne_sym he₀ hy),
      fun a => (ih.2.2.2.1 a).trans (EvalOpEnvI.getBack_eq he₀ a),
      fun σ hc => ?_⟩
    obtain ⟨hc_b, hρ_bc⟩ := ih.2.2.2.2 σ hc
    have hc_a := EvalOpEnvI.containsSym_mono_rev he₀ hc_b
    exact ⟨hc_a, hρ_bc.trans (EvalOpEnvI.lookup?_symVar_eq_of_containsSym he₀ hc_a)⟩

/-! ### General (shared-reference) call: return value and abstraction synthesis -/

private theorem shrTokMatch_mem_containsRegion :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
      {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)},
      ShrTokMatch xs (llbcShrLeaves τ v_llbc hv) →
      ∀ x ∈ xs, τ.containsRegion x.1 = Bool.true := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv xs hsm x hx
    cases v_llbc with
    | pair v₀ v₁ =>
      cases hv with
      | pair hv₀ hv₁ =>
        dsimp only [llbcShrLeaves] at hsm
        obtain ⟨xs₀, xs₁, rfl, h₀, h₁⟩ := hsm.split_append
        simp only [Ty.containsRegion, Bool.or_eq_true]
        rcases List.mem_append.mp hx with h | h
        · exact .inl (ih₀ h₀ x h)
        · exact .inr (ih₁ h₁ x h)
      | _ => cases hsm; cases hx
    | _ => cases hsm; cases hx
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv xs hsm x hx
    cases v_llbc with
    | left v₀ _ =>
      cases hv with
      | inl hv₀ =>
        dsimp only [llbcShrLeaves] at hsm
        simp only [Ty.containsRegion, Bool.or_eq_true]
        exact .inl (ih₀ hsm x hx)
      | _ => cases hsm; cases hx
    | right v₁ _ =>
      cases hv with
      | inr hv₁ =>
        dsimp only [llbcShrLeaves] at hsm
        simp only [Ty.containsRegion, Bool.or_eq_true]
        exact .inr (ih₁ hsm x hx)
      | _ => cases hsm; cases hx
    | _ => cases hsm; cases hx
  | ref ρ' τ' _ =>
    intro v_llbc hv xs hsm x hx
    cases v_llbc with
    | borrowShr _ =>
      dsimp only [llbcShrLeaves] at hsm
      cases hsm with | cons hhd htl =>
      cases htl
      simp only [List.mem_singleton] at hx; subst hx
      simp only [Ty.containsRegion, Bool.or_eq_true, beq_iff_eq]
      exact .inl hhd.1
    | _ => cases hsm; cases hx
  | bool | int | unit | rawPtr _ | unsafeCell _ _ | adt _ | refMut _ _ _ =>
    intro v_llbc hv xs hsm x hx
    cases hsm; cases hx

private theorem shrTokAt_eq_nil_of_containsRegion_false {r : RegionVar} {τ : Ty} {v_llbc : LLBC.Val}
    {hv : DataVal} {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hsm : ShrTokMatch xs (llbcShrLeaves τ v_llbc hv)) (h : τ.containsRegion r = Bool.false) :
    shrTokAt r xs = [] := by
  have hmem := shrTokMatch_mem_containsRegion hsm
  unfold shrTokAt
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro x hx heq
  rw [beq_iff_eq] at heq
  have := hmem x hx
  rw [heq, h] at this; cases this

private structure RetMutLeaf where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_pl : LLBC.Loan
  τ : Ty

private structure RetShrLeaf where
  ρ : RegionVar
  ℓ_out : Loan
  ℓ_pl : LLBC.Loan
  q : PosFrac
  u_pl : LLBC.Val
  hv : DataVal
  σ : SymId
  τ : Ty

private structure RetSymLeaf where
  σ : SymId
  τ : Ty
  hv : DataVal

private structure RetSymBLeaf where
  σ : SymId
  τ : Ty
  hv : DataVal
  real : SymReal
  shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  isOwned : Bool
  noRefInRef : τ.noRefInRef = Bool.true
  flatMut : τ.flatMut = Bool.true
  hasBorrows : τ.hasBorrows = Bool.true
  real_wf : match real with
    | .owned lv shrOrig =>
      SymTyMatchesOwn τ lv hv ∧ SymShrTokMatch shrOrig (symShrLeaves τ lv hv) ∧
        ShrTokMatch shrRets (llbcShrLeaves τ lv hv) ∧
        shrOrig = shrRets.map (fun x => (x.2.1, x.2.2.1, x.2.2.2)) ∧
        isOwned = Bool.true
    | .shared u_pl shrOrig =>
      τ.hasTopRef = Bool.false ∧ shrOrig = [] ∧ shrRets = [] ∧
        SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ isOwned = Bool.false

private theorem projOutput_valLiveAgree_expandShrLoans {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal} (As : List RegionAbs)
    (hout : ProjOutput Ω τ v_out A_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hshr_sym : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ σ τ', w = .sym σ τ' ∨ w = .symB σ τ') :
    ValLiveAgreeData (v_out.expandShrLoans As) hv hv := by
  induction hout generalizing v_llbc hv with
  | symbolic _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    exact .pair (ih₀ hm₀) (ih₁ hm₁)
  | @shared _ τ₀ _ ℓ₀ _ _ _ _ _ =>
    dsimp only [Val.expandShrLoans]
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => exact .borrowShr ℓ₀ τ₀ hv
    | some w =>
      rcases hshr_sym ℓ₀ w hfs with ⟨σ', τ', rfl | rfl⟩
      · exact .sym σ' τ' hv
      · exact .symB σ' τ' hv
  | «mut» _ _ _ => exact .borrowMut _ (.sym _ _ hv)
  | symProj _ _ _ _ _ => exact .symB _ _ hv

private structure RetOutBundle (τ : Ty) (v_out : Val) (A_out : RegionVar → List Val × List AbsProj)
    (v_llbc : LLBC.Val) (hv : DataVal)
    (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeaf) (shrs : List RetShrLeaf) (syms : List RetSymLeaf)
    (symBs : List RetSymBLeaf) : Prop where
  shrRets_perm : shrRets.Perm
    ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeaf.shrRets)
  shr_match : ∀ e ∈ shrs,
    e.τ.flatMut = Bool.true ∧ e.τ.noRefInRef = Bool.true ∧ e.u_pl.sizeof = e.τ.sizeof ∧
      (e.σ, e.τ, e.hv) ∈ syms.map (fun s => (s.σ, s.τ, s.hv)) ∧
      (if e.τ.hasBorrows = Bool.true then
        SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
          ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
      else ShrPlainValTy e.τ e.u_pl e.hv)
  sym_ty : ∀ s ∈ syms, DataValHasTy s.hv (eraseTyData s.τ)
  symB_sub_syms : ∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ syms.map fun s => (s.σ, s.τ, s.hv)
  mut_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false
  mut_out : ∀ r, (A_out r).1.flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ (A_out r).1 ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out (Val.mkSym e.σ e.τ)) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  out_projs_mem : ∀ r p, p ∈ (A_out r).2 ↔
    ∃ b ∈ symBs, b.isOwned = Bool.true ∧ b.τ.containsRegion r = Bool.true ∧ p = .projLoans b.σ b.τ [r]
  out_projs_wf : ∀ r p, p ∈ (A_out r).2 →
    ∃ σ_p τ_p, p = .projLoans σ_p τ_p [r] ∧ τ_p.containsRegion r = Bool.true ∧
      τ_p.noRefInRef = Bool.true ∧ τ_p.flatMut = Bool.true
  sym_occurs : ∀ s ∈ syms, v_out.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A_out s.σ
  muts_out_nodup : (muts.map RetMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (shrs.map RetShrLeaf.ℓ_out).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out
  syms_nodup : (syms.map RetSymLeaf.σ).Nodup
  symBs_nodup : (symBs.map RetSymBLeaf.σ).Nodup
  bind_syms : ∀ (As : List RegionAbs) (ρ : DataEnv),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (Val.mkSym e.σ e.τ)) →
    (∀ s ∈ syms, (bindValSymsData (v_out.expandShrLoans As) hv ρ).lookup? (.sym s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ .sym s.σ) →
      (bindValSymsData (v_out.expandShrLoans As) hv ρ).lookup? y = ρ.lookup? y)
  valAllSymBs_perm : ∀ (As : List RegionAbs),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (Val.mkSym e.σ e.τ)) →
    (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeaf.σ)
  projLoans_len : ∀ r, ((A_out r).2.filterMap AbsProj.projLoansSlotData?).length =
    (llbcMutProjSlotsAt r τ v_llbc).length

private theorem RetOutBundle.of_symbolic {τ : Ty} {σ : SymId} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves τ v_llbc hv)) :
    RetOutBundle τ (.sym σ τ) (fun _ => ([], [])) v_llbc hv shrRets [] [] [⟨σ, τ, hv⟩] [] := by
  have hp := htm.inv_plain hnb
  rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb] at hsm; cases hsm
  refine ⟨.nil, (by nofun), ?_, (by nofun), (by nofun), fun _ => rfl,
    fun _ => llbcLoansAt_eq_nil_of_hasBorrows_false hnb, fun _ _ => by simp,
    fun _ _ => by simp, (by nofun),
    fun s hs => ?_, .nil, .nil, (by nofun), by simp, by simp, fun As ρ _ => ?_, fun _ _ => .nil,
    fun _ => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hp.valHasType
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set, hne]
  · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)]; rfl

private theorem RetOutBundle.of_pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
    {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : DataVal}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List RetMutLeaf} {sh₀ sh₁ : List RetShrLeaf} {sy₀ sy₁ : List RetSymLeaf}
    {sb₀ sb₁ : List RetSymBLeaf}
    (hdisj_o : DisjProjOutput v₀ A₀ v₁ A₁)
    (hb₀ : RetOutBundle τ₀ v₀ A₀ v₀_l hv₀ xs₀ m₀ sh₀ sy₀ sb₀)
    (hb₁ : RetOutBundle τ₁ v₁ A₁ v₁_l hv₁ xs₁ m₁ sh₁ sy₁ sb₁) :
    RetOutBundle (.pair τ₀ τ₁) (.pair v₀ v₁) (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁) (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) (sb₀ ++ sb₁) := by
  have hso₀ : ∀ e ∈ sh₀, AbsMap.containsLoan A₀ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out (Val.mkSym e.σ e.τ), (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hmo₀ : ∀ m ∈ m₀, AbsMap.containsLoan A₀ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₀.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hso₁ : ∀ e ∈ sh₁, AbsMap.containsLoan A₁ e.ℓ_out := fun e he =>
    ⟨e.ρ, .inl ⟨.loanShr e.ℓ_out (Val.mkSym e.σ e.τ), (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hmo₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁ m.ℓ_out := fun m hm =>
    ⟨m.ρ, .inl ⟨.loanMut m.ℓ_out m.τ, (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩),
      by simp [Val.containsLoan]⟩⟩
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have hd := hdisj_o.1 s₀.σ (hb₀.sym_occurs s₀ hs₀)
    rcases hb₁.sym_occurs s₁ hs₁ with hc | ha
    · rw [← heq, hd.1] at hc; cases hc
    · exact hd.2 (heq ▸ ha)
  refine ⟨?_, ?_,
    fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_ty s) (hb₁.sym_ty s),
    fun b hb => (List.mem_append.mp hb).elim
      (fun h => by rw [List.map_append]; exact List.mem_append_left _ (hb₀.symB_sub_syms b h))
      (fun h => by rw [List.map_append]; exact List.mem_append_right _ (hb₁.symB_sub_syms b h)),
    fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_noBor m) (hb₁.mut_noBor m),
    fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
    fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
    ?_, ?_, ?_, fun s hs => ?_, ?_, ?_, ?_, ?_, ?_, fun As ρ hexp => ?_, fun As hexp => ?_, fun r => ?_⟩
  · refine (List.Perm.append hb₀.shrRets_perm hb₁.shrRets_perm).trans ?_
    rw [List.map_append, List.flatMap_append]
    simp only [List.append_assoc]
    exact .append .rfl (List.perm_append_comm.trans
      (by simp only [List.append_assoc]; exact .append .rfl List.perm_append_comm))
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨hf, hnr, hsz, hmem, hm⟩ := hb₀.shr_match e h
      refine ⟨hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_left _ hmem, ?_⟩
      cases htb : e.τ.hasBorrows
      · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm
      · simp only [htb, ↓reduceIte] at hm ⊢
        obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm
        exact ⟨hs, htr, b, List.mem_append_left _ hb, hb_rest⟩
    · obtain ⟨hf, hnr, hsz, hmem, hm⟩ := hb₁.shr_match e h
      refine ⟨hf, hnr, hsz, by rw [List.map_append]; exact List.mem_append_right _ hmem, ?_⟩
      cases htb : e.τ.hasBorrows
      · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hm ⊢; exact hm
      · simp only [htb, ↓reduceIte] at hm ⊢
        obtain ⟨hs, htr, b, hb, hb_rest⟩ := hm
        exact ⟨hs, htr, b, List.mem_append_right _ hb, hb_rest⟩
  · intro r w; rw [List.mem_append, hb₀.out_mem r w, hb₁.out_mem r w]
    constructor
    · rintro ((⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩) | (⟨e, h, hr, hw⟩ | ⟨m, h, hr, hw⟩))
      · exact .inl ⟨e, List.mem_append_left _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_left _ h, hr, hw⟩
      · exact .inl ⟨e, List.mem_append_right _ h, hr, hw⟩
      · exact .inr ⟨m, List.mem_append_right _ h, hr, hw⟩
    · rintro (⟨e, he, hr, hw⟩ | ⟨m, hm, hr, hw⟩)
      · exact (List.mem_append.mp he).elim (fun h => .inl (.inl ⟨e, h, hr, hw⟩)) (fun h => .inr (.inl ⟨e, h, hr, hw⟩))
      · exact (List.mem_append.mp hm).elim (fun h => .inl (.inr ⟨m, h, hr, hw⟩)) (fun h => .inr (.inr ⟨m, h, hr, hw⟩))
  · intro r p; rw [List.mem_append, hb₀.out_projs_mem r p, hb₁.out_projs_mem r p]
    constructor
    · rintro (⟨b, h, h1, h2, h3⟩ | ⟨b, h, h1, h2, h3⟩)
      · exact ⟨b, List.mem_append_left _ h, h1, h2, h3⟩
      · exact ⟨b, List.mem_append_right _ h, h1, h2, h3⟩
    · rintro ⟨b, hb, h1, h2, h3⟩
      exact (List.mem_append.mp hb).elim (fun h => .inl ⟨b, h, h1, h2, h3⟩) (fun h => .inr ⟨b, h, h1, h2, h3⟩)
  · intro r p hp
    exact (List.mem_append.mp hp).elim (hb₀.out_projs_wf r p) (hb₁.out_projs_wf r p)
  · rcases List.mem_append.mp hs with h₀ | h₁
    · exact (hb₀.sym_occurs s h₀).elim (fun hc => .inl (by simp [Val.containsSym, hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_left _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_left _ hp, hc⟩)⟩)
    · exact (hb₁.sym_occurs s h₁).elim (fun hc => .inl (by simp [Val.containsSym, hc]))
        (fun ⟨r, hr⟩ => .inr ⟨r, hr.elim
          (fun ⟨w, hw, hc⟩ => .inl ⟨w, List.mem_append_right _ hw, hc⟩)
          (fun ⟨p, hp, hc⟩ => .inr ⟨p, List.mem_append_right _ hp, hc⟩)⟩)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.muts_out_nodup, hb₁.muts_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hmo₀ a ha_m))).2 (heq ▸ hmo₁ b hb_m)
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.shrs_out_nodup, hb₁.shrs_out_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact (hdisj_o.2 a.ℓ_out (.inr (hso₀ a ha_m))).2 (heq ▸ hso₁ b hb_m)
  · intro m hm e he heq
    rcases List.mem_append.mp hm with hm₀ | hm₁ <;> rcases List.mem_append.mp he with he₀ | he₁
    · exact hb₀.out_mut_shr_disj m hm₀ e he₀ heq
    · exact (hdisj_o.2 m.ℓ_out (.inr (hmo₀ m hm₀))).2 (heq ▸ hso₁ e he₁)
    · exact (hdisj_o.2 e.ℓ_out (.inr (hso₀ e he₀))).2 (heq.symm ▸ hmo₁ m hm₁)
    · exact hb₁.out_mut_shr_disj m hm₁ e he₁ heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.syms_nodup, hb₁.syms_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    exact hsy_disj a ha_m b hb_m heq
  · rw [List.map_append, List.nodup_append]
    refine ⟨hb₀.symBs_nodup, hb₁.symBs_nodup, fun _ ha _ hb heq => ?_⟩
    obtain ⟨a, ha_m, rfl⟩ := List.mem_map.mp ha; obtain ⟨b, hb_m, rfl⟩ := List.mem_map.mp hb
    have hsa := hb₀.symB_sub_syms a ha_m
    have hsb := hb₁.symB_sub_syms b hb_m
    obtain ⟨sa, hsa_m, hsa_eq⟩ := List.mem_map.mp hsa
    obtain ⟨sb, hsb_m, hsb_eq⟩ := List.mem_map.mp hsb
    have h1 : sa.σ = a.σ := congrArg Prod.fst hsa_eq
    have h2 : sb.σ = b.σ := congrArg Prod.fst hsb_eq
    exact hsy_disj sa hsa_m sb hsb_m (h1.trans (heq.trans h2.symm))
  · have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (List.mem_append_left _ he))
    have hb_s₁ := hb₁.bind_syms As (bindValSymsData (v₀.expandShrLoans As) hv₀ ρ)
      (fun e he => hexp e (List.mem_append_right _ he))
    dsimp only [Val.expandShrLoans, bindValSymsData]
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · rw [hb_s₁.2 (.sym s.σ) (fun s₁ hs₁ h => hsy_disj s hs₀ s₁ hs₁ (VarKey.sym.inj h))]
        exact hb_s₀.1 s hs₀
      · exact hb_s₁.1 s hs₁
    · rw [hb_s₁.2 y (fun s₁ hs₁ => hy s₁ (List.mem_append_right _ hs₁)),
        hb_s₀.2 y (fun s₀ hs₀ => hy s₀ (List.mem_append_left _ hs₀))]
  · dsimp only [Val.expandShrLoans, valAllSymBs]
    rw [List.map_append]
    exact List.Perm.append (hb₀.valAllSymBs_perm As (fun e he => hexp e (List.mem_append_left _ he)))
      (hb₁.valAllSymBs_perm As (fun e he => hexp e (List.mem_append_right _ he)))
  · simp [List.filterMap_append, llbcMutProjSlotsAt, hb₀.projLoans_len r, hb₁.projLoans_len r]

private theorem RetOutBundle.of_mut {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {v_llbc : LLBC.Val} {hv : DataVal} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBC (.refMut ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves (.refMut ρ₀ τ) v_llbc hv)) :
    ∃ (ℓ_pl : LLBC.Loan) (_ : LLBC.Val),
      RetOutBundle (.refMut ρ₀ τ) (.borrowMut ℓ_out (.sym σ τ))
        (fun r => (if r == ρ₀ then [.loanMut ℓ_out τ] else [], [])) v_llbc hv shrRets
        [⟨ρ₀, ℓ_out, ℓ_pl, τ⟩] [] [⟨σ, τ, hv⟩] [] := by
  obtain ⟨ℓ_pl, v_in, rfl, hp⟩ := htm.inv_mut_plain hnb
  dsimp only [llbcShrLeaves] at hsm; cases hsm
  refine ⟨ℓ_pl, v_in, .nil, (by nofun), ?_, (by nofun), ?_, fun r => ?_, fun r => ?_, fun r w => ?_,
    fun _ _ => by simp, (by nofun),
    fun s hs => ?_, by simp, .nil, (by nofun), by simp, by simp, fun As ρ _ => ?_, fun _ _ => .nil, fun _ => rfl⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hp.valHasType
  · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact hnb
  · by_cases hr : r == ρ₀
    · have hr' : (ρ₀ == r) = Bool.true := beq_iff_eq.mpr (beq_iff_eq.mp hr).symm
      simp [hr, hr', activeLoanMutTys]
    · have hr' : (ρ₀ == r) = Bool.false := beq_false_of_ne fun heq => hr (beq_iff_eq.mpr heq.symm)
      simp [hr, hr']
  · by_cases hr : ρ₀ == r <;> simp [llbcLoansAt, hr]
  · by_cases hr : r == ρ₀
    · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
    · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set, hne]

private theorem RetOutBundle.of_shared_aux {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    (hflat : τ.flatMut = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true) (hnoTopRef : τ.hasTopRef = Bool.false)
    {v_llbc : LLBC.Val} {hv : DataVal} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC (.ref ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves (.ref ρ₀ τ) v_llbc hv)) :
    ∃ (ℓ_pl : LLBC.Loan) (q : PosFrac) (u_pl : LLBC.Val) (symBs : List RetSymBLeaf),
      (if τ.hasBorrows = Bool.true then
        SymTyMatchesShr τ u_pl hv ∧
          ∃ (hbor : τ.hasBorrows = Bool.true) (hsym_shr : SymTyMatchesShr τ u_pl hv) (hsz : u_pl.sizeof = τ.sizeof),
            symBs = [⟨σ, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
              ⟨hnoTopRef, rfl, rfl, hsym_shr, hsz, rfl⟩⟩]
      else ShrPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ symBs = []) ∧
      RetOutBundle (.ref ρ₀ τ) (.borrowShr ℓ_out τ)
        (fun r => (if r == ρ₀ then [.loanShr ℓ_out (Val.mkSym σ τ)] else [], [])) v_llbc hv shrRets
        [] [⟨ρ₀, ℓ_out, ℓ_pl, q, u_pl, hv, σ, τ⟩] [⟨σ, τ, hv⟩] symBs := by
  obtain ⟨ℓ_pl, rfl, _⟩ := htm.inv_shr_ref
  dsimp only [llbcShrLeaves] at hsm
  cases hsm with
  | @cons x _ _ _ hx hrest =>
    cases hrest
    rcases x with ⟨r_x, ℓ_x, q, u_pl⟩
    rcases hx with ⟨hr_eq, hℓ_eq, hp, hsz⟩
    cases hr_eq; cases hℓ_eq
    have hval_ty : DataValHasTy hv (eraseTyData τ) := by
      cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hp; exact hp.valHasType
      · simp only [hbor, ↓reduceIte] at hp; exact hp.1.valHasType
    have hspec : ∃ symBs : List RetSymBLeaf,
        (if τ.hasBorrows = Bool.true then
          SymTyMatchesShr τ u_pl hv ∧
            ∃ (hbor : τ.hasBorrows = Bool.true) (hsym_shr : SymTyMatchesShr τ u_pl hv) (hsz' : u_pl.sizeof = τ.sizeof),
              symBs = [⟨σ, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
                ⟨hnoTopRef, rfl, rfl, hsym_shr, hsz', rfl⟩⟩]
        else ShrPlainValTy τ u_pl hv ∧ u_pl.sizeof = τ.sizeof ∧ symBs = []) ∧
        symBs.flatMap RetSymBLeaf.shrRets = [] ∧
        (∀ b ∈ symBs, (b.σ, b.τ, b.hv) ∈ ([⟨σ, τ, hv⟩] : List RetSymLeaf).map fun s => (s.σ, s.τ, s.hv)) ∧
        (valAllSymBs (Val.mkSym σ τ)).Perm (symBs.map RetSymBLeaf.σ) := by
      by_cases hbor : τ.hasBorrows = Bool.true
      · simp only [hbor, ↓reduceIte] at hp ⊢
        refine ⟨[⟨σ, τ, hv, .shared u_pl [], [], false, hnoRefInRef, hflat, hbor,
            ⟨hnoTopRef, rfl, rfl, hp.1, hsz, rfl⟩⟩],
          ⟨hp.1, trivial, hp.1, hsz, rfl⟩, rfl, ?_, ?_⟩
        · intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp
        · simp [Val.mkSym, hbor, valAllSymBs]
      · have hbf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        refine ⟨[], ⟨hp, hsz, rfl⟩, rfl, (by nofun), ?_⟩
        simp [Val.mkSym, hbf, valAllSymBs]
    obtain ⟨symBs, hsb_spec, hsb_rets, hsb_sub, hsb_perm⟩ := hspec
    have hsb_not_owned : ∀ x ∈ symBs, x.isOwned = Bool.true → False := fun x hx hown => by
      by_cases hbor : τ.hasBorrows = Bool.true
      · simp only [hbor, ↓reduceIte] at hsb_spec
        rcases hsb_spec with ⟨_, _, _, _, rfl⟩
        simp only [List.mem_singleton] at hx; subst hx; cases hown
      · have hbf : τ.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbor
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hsb_spec
        rcases hsb_spec with ⟨_, _, rfl⟩; cases hx
    refine ⟨ℓ_pl, q, u_pl, symBs, hsb_spec, ?_, ?_, ?_, hsb_sub, (by nofun),
      fun r => by by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys, Val.mkSym] <;> split <;> rfl,
      fun _ => rfl, fun r w => ?_,
      fun _ _ => ⟨by nofun, fun ⟨x, hx, hown, _⟩ => False.elim (hsb_not_owned x hx hown)⟩,
      (by nofun), fun s hs => ?_, .nil, by simp, (by nofun),
      by simp, ?_, fun As ρ hexp => ?_, fun As hexp => ?_, fun _ => rfl⟩
    · rw [hsb_rets, List.append_nil]; exact .refl _
    · intro e he; simp only [List.mem_singleton] at he; subst he
      refine ⟨hflat, hnoRefInRef, hsz, .head _, ?_⟩
      cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hsb_spec ⊢; exact hsb_spec.1
      · simp only [hbor, ↓reduceIte] at hsb_spec ⊢
        obtain ⟨hs, hbor', hs', hsz', rfl⟩ := hsb_spec
        exact ⟨hs, hnoTopRef, ⟨_, .head _, rfl, rfl, rfl, rfl⟩⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hval_ty
    · by_cases hr : r == ρ₀
      · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
      · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
    · simp only [List.mem_singleton] at hs; subst hs
      refine .inr ⟨ρ₀, .inl ⟨.loanShr ℓ_out (Val.mkSym σ τ), by simp, ?_⟩⟩
      cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, Val.containsSym]
    · cases hbor : τ.hasBorrows
      · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hsb_spec
        obtain ⟨_, _, rfl⟩ := hsb_spec; simp
      · simp only [hbor, ↓reduceIte] at hsb_spec
        obtain ⟨_, _, _, _, rfl⟩ := hsb_spec; simp
    · have hfs := hexp _ (.head _)
      dsimp only [Val.expandShrLoans]; rw [hfs]
      refine ⟨fun s hs => ?_, fun y hy => ?_⟩
      · simp only [List.mem_singleton] at hs; subst hs
        cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, bindValSymsData, DataEnv.lookup?_set]
      · have hne : y ≠ .sym σ := hy _ (.head _)
        cases hbor : τ.hasBorrows <;> simp [Val.mkSym, hbor, bindValSymsData, DataEnv.lookup?_set, hne]
    · have hfs := hexp _ (.head _)
      dsimp only [Val.expandShrLoans]; rw [hfs]; exact hsb_perm

private theorem RetOutBundle.of_symProj {τ : Ty} {σ : SymId}
    (hbor : τ.hasBorrows = Bool.true) (hflat : τ.flatMut = Bool.true)
    (hhead : τ.isSymProjHead = Bool.true) (hnoRefInRef : τ.noRefInRef = Bool.true)
    {v_llbc : LLBC.Val} {hv : DataVal} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC τ v_llbc hv) (hsm : ShrTokMatch shrRets (llbcShrLeaves τ v_llbc hv)) :
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    RetOutBundle τ (.symB σ τ)
      (fun r => ([], if τ.containsRegion r then [.projLoans σ τ [r]] else []))
      v_llbc hv shrRets [] [] [⟨σ, τ, hv⟩]
      [⟨σ, τ, hv, .owned v_llbc shrOrig, shrRets, true, hnoRefInRef, hflat, hbor,
        ⟨htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm, hsm.to_symShrTokMatch hflat, hsm, rfl, rfl⟩⟩] := by
  intro shrOrig
  have hsym := htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm
  refine ⟨by simp, (by nofun), ?_, ?_, (by nofun), fun _ => rfl,
    fun _ => llbcLoansAt_eq_nil_of_isSymProjHead hhead, fun _ _ => by simp,
    fun r p => ?_, fun r p hp => ?_, fun s hs => ?_, .nil, .nil, (by nofun), by simp, by simp,
    fun As ρ _ => ?_, fun As _ => by simp [Val.expandShrLoans, valAllSymBs], fun r => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hsym.valHasType
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; simp
  · by_cases hcr : τ.containsRegion r = Bool.true
    · simp [hcr]
    · have hcf : τ.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp [hcf]
  · by_cases hcr : τ.containsRegion r = Bool.true
    · simp only [hcr, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨σ, τ, rfl, hcr, hnoRefInRef, hflat⟩
    · simp [hcr] at hp
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set]
    · have hne : y ≠ .sym σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsData, DataEnv.lookup?_set, hne]
  · by_cases hcr : τ.containsRegion r = Bool.true
    · cases τ with
      | adt s =>
        have hsb : s.hasBorrows = Bool.true := hbor
        simp only [hcr, ↓reduceIte, AbsProj.projLoansSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
          List.filterMap_cons, List.filterMap_nil]
        cases giveBackDataTy? [r] (.adt s) <;> rfl
      | sum τ₀ τ₁ =>
        have hsb : (τ₀.sum τ₁).hasBorrows = Bool.true := hbor
        simp only [hcr, ↓reduceIte, AbsProj.projLoansSlotData?, llbcMutProjSlotsAt, hsb, Bool.true_and,
          List.filterMap_cons, List.filterMap_nil]
        cases giveBackDataTy? [r] (.sum τ₀ τ₁) <;> rfl
      | _ => simp [Ty.isSymProjHead] at hhead
    · have hcf : τ.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.length_nil]
      rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf]; rfl

private theorem RetOutBundle.exists_of_projOutput {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {v_llbc : LLBC.Val} {hv : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hout : ProjOutput Ω τ v_out A_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves τ v_llbc hv)) :
    ∃ muts shrs syms symBs,
      RetOutBundle τ v_out A_out v_llbc hv shrRets muts shrs syms symBs ∧
      (∀ m ∈ muts, m.ρ ∈ τ.allRegions ∧ Ω.FreshLoan m.ℓ_out) ∧
      (∀ e ∈ shrs, e.ρ ∈ τ.allRegions ∧ Ω.FreshLoan e.ℓ_out) ∧
      (∀ s ∈ syms, Ω.FreshSym s.σ) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        ∀ hvs, hvs.length = (llbcMutProjSlotsAt r τ v_llbc).length →
          absProjMutInputs (GF := GF) γt S_sym' (A_out r).2 hvs ⊢
            concreteProjMut γt r (llbcMutProjSlotsAt r τ v_llbc) hvs) ∧
      (∀ r (S_sym' : SymCtx), (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        absProjShrInputs (GF := GF) γt S_sym' (A_out r).2 ⊢
          rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeaf.shrRets)) ∗
            concreteProjShr γt r (adtShrSlotsAt r τ v_llbc)) ∧
      (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx) (ρ_abs : DataEnv),
        (∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl ∧ S' e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ_abs.lookup? (.sym s.σ) = some s.hv) →
        (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
        rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ⊢
          OwnValFrac γt L' S' ρ_abs
            (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) v_out v_llbc hv S_sym') := by
  induction hout generalizing v_llbc hv shrRets with
  | @symbolic τ₀ σ hnb hfs =>
    have hb := RetOutBundle.of_symbolic (σ := σ) hnb htm hsm
    refine ⟨[], [], [⟨σ, τ₀, hv⟩], [], hb, (by nofun), (by nofun), ?_,
      fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L' S' S_sym' ρ_abs _ _ hsy _ => ?_⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · rw [llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)] at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · rw [adtShrSlotsAt_eq_nil_of_hasProjTy_false _ (Ty.hasProjTy_eq_false_of_hasBorrows_false hnb)]
      simp only [List.flatMap_nil, shrTokAt, List.filter_nil, List.map_nil]
      dsimp only [absProjShrInputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _; exact OwnValFrac.of_sym (hsy _ (.head _)) (htm.inv_plain hnb)
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, rfl, hs₀, hs₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, sb₀, hb₀, hm_r₀, he_r₀, hsy_f₀, hpm₀, hps₀, hval₀⟩ := ih₀ hm₀ hs₀
    obtain ⟨m₁, sh₁, sy₁, sb₁, hb₁, hm_r₁, he_r₁, hsy_f₁, hpm₁, hps₁, hval₁⟩ := ih₁ hm₁ hs₁
    refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁, sb₀ ++ sb₁,
      RetOutBundle.of_pair hdisj hb₀ hb₁, ?_, ?_, ?_,
      fun r S_sym' hSb hvs hlen => ?_,
      fun r S_sym' hSb => ?_,
      fun L' S' S_sym' ρ_abs hL_m hLS_e hsy hSb => ?_⟩
    · intro m hm; rcases List.mem_append.mp hm with h | h
      · exact ⟨List.mem_append_left _ (hm_r₀ m h).1, (hm_r₀ m h).2⟩
      · exact ⟨List.mem_append_right _ (hm_r₁ m h).1, (hm_r₁ m h).2⟩
    · intro e he; rcases List.mem_append.mp he with h | h
      · exact ⟨List.mem_append_left _ (he_r₀ e h).1, (he_r₀ e h).2⟩
      · exact ⟨List.mem_append_right _ (he_r₁ e h).1, (he_r₁ e h).2⟩
    · intro s hs; exact (List.mem_append.mp hs).elim (hsy_f₀ s) (hsy_f₁ s)
    · dsimp only [llbcMutProjSlotsAt] at hlen ⊢
      exact absProjMutInputs_append_ent_concreteProjMut (hb₀.projLoans_len r)
        (hpm₀ r S_sym' fun b hb => hSb b (List.mem_append_left _ hb))
        (hpm₁ r S_sym' fun b hb => hSb b (List.mem_append_right _ hb)) hvs hlen
    · dsimp only [adtShrSlotsAt]
      rw [List.flatMap_append, show shrTokAt r (sb₀.flatMap RetSymBLeaf.shrRets ++ sb₁.flatMap RetSymBLeaf.shrRets) =
        shrTokAt r (sb₀.flatMap RetSymBLeaf.shrRets) ++ shrTokAt r (sb₁.flatMap RetSymBLeaf.shrRets) from by simp [shrTokAt]]
      iintro H
      icases (absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym') _ _).mp $$ H with ⟨H₀, H₁⟩
      icases (hps₀ r S_sym' fun b hb => hSb b (List.mem_append_left _ hb)) $$ H₀ with ⟨Hs₀, Hp₀⟩
      icases (hps₁ r S_sym' fun b hb => hSb b (List.mem_append_right _ hb)) $$ H₁ with ⟨Hs₁, Hp₁⟩
      isplitl [Hs₀ Hs₁]
      · iapply (rawShrTokBag_append _ _).mpr; iframe Hs₀ Hs₁
      · iapply (concreteProjShr_append (GF := GF) (γt := γt) (r := r) _ _).mpr; iframe Hp₀ Hp₁
    · rw [List.map_append, List.map_append, shrFold_append]
      iintro Hbag; icases (rawShrTokBag_append _ _).mp $$ Hbag with ⟨Hb₀, Hb₁⟩
      ihave Hv₀' := (hval₀ L' S' S_sym' ρ_abs (fun m h => hL_m m (List.mem_append_left _ h))
        (fun e h => hLS_e e (List.mem_append_left _ h))
        (fun s h => hsy s (List.mem_append_left _ h))
        (fun b h => hSb b (List.mem_append_left _ h))) $$ Hb₀
      ihave Hv₁' := (hval₁ L' S' S_sym' ρ_abs (fun m h => hL_m m (List.mem_append_right _ h))
        (fun e h => hLS_e e (List.mem_append_right _ h))
        (fun s h => hsy s (List.mem_append_right _ h))
        (fun b h => hSb b (List.mem_append_right _ h))) $$ Hb₁
      irevert Hv₀' Hv₁'; unfold OwnValFrac; iintro ⟨%fl₀, Hv₀⟩ ⟨%fl₁, Hv₁⟩
      iexists (FracMap.add fl₀ fl₁); dsimp only [OwnValLoanFrac]
      iexists v₀_l, v₁_l, hv₀, hv₁, _, _, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      · iframe Hv₀ Hv₁
  | @shared ρ₀ τ₀ σ ℓ_out hflat hfs hfl hnoRefInRef hnoTopRef =>
    obtain ⟨ℓ_pl, q, u_pl, symBs, hspec, hb⟩ :=
      RetOutBundle.of_shared_aux (σ := σ) (ℓ_out := ℓ_out) hflat hnoRefInRef hnoTopRef htm hsm
    obtain ⟨ℓ_pl', rfl, _⟩ := htm.inv_shr_ref
    have hℓ_eq : ℓ_pl' = ℓ_pl := by
      have hperm := hb.shrRets_perm
      have hsr : symBs.flatMap RetSymBLeaf.shrRets = [] := by
        cases hbor : τ₀.hasBorrows
        · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hspec; obtain ⟨_, _, rfl⟩ := hspec; rfl
        · simp only [hbor, ↓reduceIte] at hspec; obtain ⟨_, _, _, _, rfl⟩ := hspec; rfl
      rw [hsr, List.append_nil] at hperm
      dsimp only [llbcShrLeaves] at hsm
      have hmem : (ρ₀, ℓ_pl, q, u_pl) ∈ shrRets := hperm.symm.mem_iff.mp (.head _)
      cases hsm with | cons hx hnil =>
      cases hnil; rw [List.mem_singleton] at hmem; cases hmem; exact hx.2.1.symm
    rw [hℓ_eq] at hb ⊢
    refine ⟨[], [⟨ρ₀, ℓ_out, ℓ_pl, q, u_pl, hv, σ, τ₀⟩], [⟨σ, τ₀, hv⟩], symBs, hb, (by nofun), ?_, ?_,
      fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L' S' S_sym' ρ_abs _ hLS_e _ _ => ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨.head _, hfl⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · dsimp only [llbcMutProjSlotsAt] at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · have hsr : symBs.flatMap RetSymBLeaf.shrRets = [] := by
        cases hbor : τ₀.hasBorrows
        · simp only [hbor, Bool.false_eq_true, ↓reduceIte] at hspec; obtain ⟨_, _, rfl⟩ := hspec; rfl
        · simp only [hbor, ↓reduceIte] at hspec; obtain ⟨_, _, _, _, rfl⟩ := hspec; rfl
      rw [hsr]
      simp only [shrTokAt, List.filter_nil, List.map_nil, adtShrSlotsAt]
      dsimp only [absProjShrInputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · obtain ⟨hL_e, hS_e⟩ := hLS_e _ (.head _)
      dsimp only [List.map, rawShrTokBag, rawShrTok, shrFold, List.foldr]
      rw [FracMap.add_empty]; unfold OwnValFrac
      iintro ⟨⟨%a_pl, Hshr, Haddr⟩, _⟩
      iexists FracMap.empty; dsimp only [OwnValLoanFrac]
      iexists q.half, a_pl, u_pl, hv
      isplitl []; · ipureintro; exact ⟨hL_e.symm ▸ rfl, hS_e, rfl, rfl, rfl⟩
      · rw [hL_e]; iframe Hshr Haddr
  | @«mut» ρ₀ τ₀ σ ℓ_out hnb hfs hfl =>
    obtain ⟨ℓ_pl, v_in, hb⟩ := RetOutBundle.of_mut (σ := σ) (ℓ_out := ℓ_out) hnb htm hsm
    obtain ⟨ℓ_pl', v_in', rfl, hp⟩ := htm.inv_mut_plain hnb
    have hℓ_eq : ℓ_pl' = ℓ_pl := by
      have hml := hb.mut_llbc ρ₀; simp [llbcLoansAt] at hml; exact hml
    rw [hℓ_eq] at hb ⊢
    refine ⟨[⟨ρ₀, ℓ_out, ℓ_pl, τ₀⟩], [], [⟨σ, τ₀, hv⟩], [], hb, ?_, (by nofun), ?_,
      fun r S_sym' _ hvs hlen => ?_, fun r S_sym' _ => ?_,
      fun L' S' S_sym' ρ_abs hL_m _ hsy _ => ?_⟩
    · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨.head _, hfl⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · dsimp only [llbcMutProjSlotsAt] at hlen ⊢
      cases hvs with
      | nil => dsimp only [absProjMutInputs, concreteProjMut]; iintro _; ipureintro; trivial
      | cons _ _ => simp at hlen
    · simp only [List.flatMap_nil, shrTokAt, List.filter_nil, List.map_nil, adtShrSlotsAt]
      dsimp only [absProjShrInputs, rawShrTokBag, concreteProjShr]
      iintro _; isplitl [] <;> (ipureintro; trivial)
    · unfold OwnValFrac; iintro _; iexists FracMap.empty
      dsimp only [OwnValLoanFrac, List.map, shrFold, List.foldr]
      iexists v_in'; isplitl []
      · ipureintro; rw [hL_m _ (.head _)]
      · exact OwnValLoanFrac.of_sym (γt := γt) (L := L') (S := S') (S_sym := S_sym') (hsy _ (.head _)) hp
  | @symProj τ₀ σ hbor hflat hfs hhead hnoRefInRef =>
    have hb := RetOutBundle.of_symProj (σ := σ) hbor hflat hhead hnoRefInRef htm hsm
    let shrOrig := shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)
    let b : RetSymBLeaf := ⟨σ, τ₀, hv, .owned v_llbc shrOrig, shrRets, true, hnoRefInRef, hflat, hbor,
      ⟨htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm, hsm.to_symShrTokMatch hflat, hsm, rfl, rfl⟩⟩
    have hA_eq : (fun ρ => if Ty.containsRegion ρ τ₀ = Bool.true then (([] : List Val), [AbsProj.projLoans σ τ₀ [ρ]]) else ([], [])) =
        (fun r => (([] : List Val), if Ty.containsRegion r τ₀ = Bool.true then [AbsProj.projLoans σ τ₀ [r]] else [])) :=
      funext fun ρ => by cases Ty.containsRegion ρ τ₀ <;> rfl
    rw [hA_eq]
    refine ⟨[], [], [⟨σ, τ₀, hv⟩], [b], hb, (by nofun), (by nofun), ?_,
      fun r S_sym' hSb hvs hlen => ?_, fun r S_sym' hSb => ?_,
      fun L' S' S_sym' ρ_abs _ _ hsy hSb => ?_⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · have hSb0 := hSb b (.head _)
      by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte]
        cases τ₀ with
        | adt s =>
          have hsb : s.hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.adt s) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [absProjMutInputs, projMutAtom, concreteProjMut]
                rw [hSb0, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | sum τ_l τ_r =>
          have hsb : (τ_l.sum τ_r).hasBorrows = Bool.true := hbor
          simp only [llbcMutProjSlotsAt, hsb, Bool.true_and] at hlen ⊢
          cases hgb : giveBackDataTy? [r] (.sum τ_l τ_r) with
          | none =>
            simp only [hgb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial
            | cons _ _ => simp at hlen
          | some _ =>
            simp only [hgb, Option.isSome_some, ↓reduceIte] at hlen ⊢
            cases hvs with
            | nil => simp at hlen
            | cons dv rest =>
              cases rest with
              | cons _ _ => simp at hlen
              | nil =>
                dsimp only [absProjMutInputs, projMutAtom, concreteProjMut]
                rw [hSb0, hgb]; dsimp only [SymReal.lv]
                iintro ⟨Hpm, _⟩; isplitl [Hpm]; · iexact Hpm
                · ipureintro; trivial
        | _ => simp [Ty.isSymProjHead] at hhead
      · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        rw [llbcMutProjSlotsAt_eq_nil_of_containsRegion_false hcf] at hlen ⊢
        cases hvs with | nil => dsimp only [concreteProjMut]; iintro _; ipureintro; trivial | cons _ _ => simp at hlen
    · have hSb0 := hSb b (.head _)
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte, absProjShrInputs, projShrAtom]
        rw [hSb0]; dsimp only [SymReal.shrOrig, SymReal.lv]
        iintro ⟨Hres, _⟩
        iapply (projResShr_iff_rawShrTokBag_concreteProjShr (γt := γt) (r := r) htm hflat hsm).mp
        iexact Hres
      · have hcf : τ₀.containsRegion r = Bool.false := Bool.eq_false_iff.mpr hcr
        rw [shrTokAt_eq_nil_of_containsRegion_false hsm hcf,
          adtShrSlotsAt_eq_nil_of_containsRegion_false hcf]
        dsimp only [rawShrTokBag, concreteProjShr]
        iintro _; isplitl [] <;> (ipureintro; trivial)
    · iintro _; unfold OwnValFrac; iexists FracMap.empty
      dsimp only [OwnValLoanFrac, List.map, shrFold, List.foldr]
      iexists shrOrig
      ipureintro
      exact ⟨hsy _ (.head _), hSb b (.head _),
        htm.to_symTyMatchesOwn_of_shrTokMatch hflat hsm, hsm.to_symShrTokMatch hflat,
        htm.sizeof_eq, rfl, rfl⟩

private def dedupLoans : List Loan → List Loan
  | [] => []
  | ℓ :: ls => if ℓ ∈ dedupLoans ls then dedupLoans ls else ℓ :: dedupLoans ls

private theorem mem_dedupLoans {ℓ : Loan} : ∀ {ls : List Loan}, ℓ ∈ dedupLoans ls ↔ ℓ ∈ ls
  | [] => Iff.rfl
  | x :: xs => by
    dsimp only [dedupLoans]
    by_cases h : x ∈ dedupLoans xs <;> simp only [h, ↓reduceIte, List.mem_cons, mem_dedupLoans]
    exact ⟨fun hm => .inr hm, fun hm => hm.elim (fun heq => heq ▸ mem_dedupLoans.mp h) id⟩

private theorem dedupLoans_nodup : ∀ (ls : List Loan), (dedupLoans ls).Nodup
  | [] => .nil
  | x :: xs => by
    dsimp only [dedupLoans]
    by_cases h : x ∈ dedupLoans xs <;> simp [h, List.nodup_cons, dedupLoans_nodup xs]

private theorem shrFold_isSome_iff (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)) (ℓ : Loan) :
    (shrFold xs ℓ).isSome = Bool.true ↔ ∃ x ∈ xs, x.2.1 = ℓ := by
  induction xs with
  | nil => simp [shrFold]
  | cons x xs ih =>
    change (optQpAdd (FracMap.single x.2.1 x.2.2.1.toShrFrac ℓ) (shrFold xs ℓ)).isSome = Bool.true ↔ _
    have hadd : ∀ a b : Option ShrFrac, (optQpAdd a b).isSome = (a.isSome || b.isSome) := by
      intro a b; cases a <;> cases b <;> rfl
    rw [hadd, Bool.or_eq_true, FracMap.isSome_single, beq_iff_eq, ih]
    exact ⟨fun h => h.elim (fun heq => ⟨x, .head _, heq.symm⟩) (fun ⟨y, hy, heq⟩ => ⟨y, .tail _ hy, heq⟩),
      fun ⟨y, hy, heq⟩ => (List.mem_cons.mp hy).elim (fun h => .inl (h ▸ heq).symm) (fun h => .inr ⟨y, h, heq⟩)⟩

private theorem shrFold_isPos_of_mem {xs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {x : RegionVar × Loan × PosFrac × LLBC.Val} (hx : x ∈ xs) :
    optFracIsPos (shrFold xs x.2.1) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · change optFracIsPos (optQpAdd (FracMap.single x.2.1 x.2.2.1.toShrFrac x.2.1) (shrFold ys x.2.1))
      simp only [FracMap.single_apply, beq_self_eq_true, ↓reduceIte]
      exact optFracIsPos_add_left (optFracIsPos_some_toShrFrac x.2.2.1)
    · change optFracIsPos (optQpAdd (FracMap.single y.2.1 y.2.2.1.toShrFrac x.2.1) (shrFold ys x.2.1))
      exact optFracIsPos_add_right (ih hmem)

private theorem rawShrTokBag_split_half {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} (shrs : List RetShrLeaf) :
    rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) := by
  induction shrs with
  | nil => dsimp only [List.map, rawShrTokBag]; iintro _; isplitl [] <;> (ipureintro; trivial)
  | cons e rest ih =>
    dsimp only [List.map, rawShrTokBag, rawShrTok]
    iintro ⟨⟨%a_pl, Hshr, #Haddr⟩, Hrest⟩
    icases (shrLoanTokFrac_half (GF := GF) (γt := γt) (ℓ := e.ℓ_pl) (f := e.q.toShrFrac) (v := e.u_pl)).mp $$ Hshr
      with ⟨H₁, H₂⟩
    icases ih $$ Hrest with ⟨Hr₁, Hr₂⟩
    isplitl [H₁ Hr₁]
    · isplitl [H₁]
      · iexists a_pl; rw [PosFrac.half_toShrFrac]; iframe H₁ Haddr
      · iexact Hr₁
    · isplitl [H₂]
      · iexists a_pl; rw [PosFrac.half_toShrFrac]; iframe H₂ Haddr
      · iexact Hr₂

private theorem shrTokBag_shrFold_iff_rawShrTokBag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {ls : List Loan}
    (hnodup : ls.Nodup) (xs : List (RegionVar × Loan × PosFrac × LLBC.Val))
    (hxs : ∀ x ∈ xs, x.2.1 ∈ ls ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) :
    shrTokBag (GF := GF) γt L S (shrFold xs) ls ⊣⊢
      rawShrTokBag γt (xs.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  induction xs with
  | nil => exact ⟨by iintro _; dsimp only [List.map, rawShrTokBag]; ipureintro; trivial,
      by iintro _; dsimp only [shrFold, List.foldr]; iapply shrTokBag_empty⟩
  | cons x rest ih =>
    obtain ⟨hmem, hv_s, hS⟩ := hxs x (.head _)
    have htl := ih fun y hy => hxs y (.tail _ hy)
    have hhd : shrTokBag (GF := GF) γt L S (FracMap.single x.2.1 x.2.2.1.toShrFrac) ls ⊣⊢
        rawShrTok γt (L x.2.1) x.2.2.1.toShrFrac x.2.2.2 := by
      refine (shrTokBag_single (γt := γt) hmem hnodup).trans ⟨?_, ?_⟩
      · dsimp only [optShrTok, rawShrTok]
        iintro ⟨%a_pl, %u_pl, %hv', %hS', Hshr, Haddr⟩
        rw [hS] at hS'; cases hS'; iexists a_pl; iframe Hshr Haddr
      · dsimp only [optShrTok, rawShrTok]
        iintro ⟨%a_pl, Hshr, Haddr⟩
        iexists a_pl, x.2.2.2, hv_s; iframe Hshr Haddr; ipureintro; exact hS
    change shrTokBag γt L S (FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFold rest)) ls ⊣⊢ _
    exact (shrTokBag_add γt L S _ _ ls).trans (BI.sep_congr hhd htl)

private def overrideShrCtx (S : ShrCtx) (shrs : List RetShrLeaf) (ℓ : Loan) :
    Option (LLBC.Val × DataVal) :=
  match shrs.find? (fun e => e.ℓ_out == ℓ) with
  | some e => some (e.u_pl, e.hv)
  | none => S ℓ

private theorem overrideShrCtx_mem {S : ShrCtx} {shrs : List RetShrLeaf}
    (hnd : (shrs.map RetShrLeaf.ℓ_out).Nodup) {e : RetShrLeaf} (he : e ∈ shrs) :
    overrideShrCtx S shrs e.ℓ_out = some (e.u_pl, e.hv) := by
  induction shrs with
  | nil => cases he
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · simp [overrideShrCtx]
    · have hne : a.ℓ_out ≠ e.ℓ_out := fun h => hnd.1 ⟨e, he', h.symm⟩
      simp only [overrideShrCtx, List.find?_cons, beq_false_of_ne hne]; exact ih hnd.2 he'

private theorem overrideShrCtx_not_mem {S : ShrCtx} {shrs : List RetShrLeaf} {ℓ : Loan}
    (hnot : ℓ ∉ shrs.map RetShrLeaf.ℓ_out) : overrideShrCtx S shrs ℓ = S ℓ := by
  induction shrs with
  | nil => rfl
  | cons a rest ih =>
    have hne : a.ℓ_out ≠ ℓ := fun h => hnot (by simp [h])
    simp only [overrideShrCtx, List.find?_cons, beq_false_of_ne hne]
    exact ih fun hm => hnot (by simp [hm])

@[simp] private theorem shrFold_nil : shrFold [] = FracMap.empty := rfl

@[simp] private theorem shrFold_cons (x : RegionVar × Loan × PosFrac × LLBC.Val)
    (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)) :
    shrFold (x :: xs) = FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFold xs) := rfl

private theorem shrFold_half_apply (shrs : List RetShrLeaf) (ℓ : Loan) :
    shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)) ℓ =
      (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).map ShrFrac.half := by
  induction shrs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, shrFold_cons, FracMap.add_apply, optQpAdd_map_half, ih]
    by_cases h : ℓ = e.ℓ_out <;> simp [FracMap.single_apply, h, PosFrac.half_toShrFrac]

private theorem shrFold_half_add_self (shrs : List RetShrLeaf) :
    FracMap.add (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
      (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) =
      shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) := by
  funext ℓ
  change optQpAdd _ _ = _
  rw [shrFold_half_apply, optQpAdd_half_self]

private theorem optQpLe_add_mono {a b c : Option ShrFrac} (h : optQpLe b c) :
    optQpLe (optQpAdd a b) (optQpAdd a c) := by
  rw [optQpLe_iff_nfrac, optToNFrac_add, optToNFrac_add]
  have hbc := (optQpLe_iff_nfrac b c).mp h
  intro p
  have h1 := hbc p
  simp only [NFrac.add_fn, Qnn.add_val]
  grind

private theorem shrFold_filter_le (shrs : List RetShrLeaf) (p : RetShrLeaf → Bool) (ℓ : Loan) :
    optQpLe (shrFold ((shrs.filter p).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ)
      (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) := by
  induction shrs with
  | nil => exact optQpLe_refl _
  | cons e rest ih =>
    by_cases hp : p e = Bool.true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons, shrFold_cons, FracMap.add_apply]
      exact optQpLe_add_mono ih
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, shrFold_cons, FracMap.add_apply]
      exact optQpLe_trans ih (optQpLe_add_right _ _)

private theorem llbcBorrowsOutKPListAt_nil_kp :
    ∀ {r : RegionVar} {idx : Nat} {ps : List (Var × Ty)} {vs : List LLBC.Val},
      ps.length = vs.length →
      llbcBorrowsOutKPListAt r [] idx ps vs =
        ((ps.zip vs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map fun p => (p.1, p.2, none)
  | _, _, [], [], _ => rfl
  | r, idx, p :: ps, v :: vs, hlen => by
    simp only [llbcBorrowsOutKPListAt, List.zip_cons_cons, List.flatMap_cons, List.map_append]
    have hk : keyPresRegionsFor [] idx = [] := rfl
    have heq : llbcBorrowsOutKPAt r [] idx p.2 v =
        (llbcLoansAt r p.2 v).map fun q => (q.1, q.2, none) := by
      clear hlen
      induction p.2 generalizing v with
      | pair τ₀ τ₁ ih₀ ih₁ => cases v <;> simp [llbcBorrowsOutKPAt, llbcLoansAt, ih₀, ih₁]
      | refMut ρ' _ => cases v <;> simp [llbcBorrowsOutKPAt, llbcLoansAt, hk]; split <;> rfl
      | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ | ref _ _ =>
        cases v <;> rfl
    rw [heq, llbcBorrowsOutKPListAt_nil_kp (Nat.succ.inj hlen)]
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by simp at h

private theorem funSpecPost_list_to_projG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {fd : FunDecl} {arg_llbcs : List LLBC.Val}
    {v_ret_llbc : LLBC.Val} {shrRets allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {backHVs : List (BackClosure Eff)}
    (hnproj : fd.hasProjSig = Bool.false)
    (hlen_p : fd.params.length = arg_llbcs.length) :
    ([∗list] p ∈ fd.regions.zip backHVs,
      ConcreteAbsInterpG (GF := GF) γt E
        (llbcLoansAt p.1 fd.retTy v_ret_llbc)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) ⊢
    ([∗list] p ∈ fd.regions.zip backHVs,
      ConcreteAbsInterpProjG (GF := GF) γt E p.1
        (llbcLoansAt p.1 fd.retTy v_ret_llbc)
        (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
        (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
        (llbcBorrowsOutKPListAt p.1 fd.paramKeyPreserving 0 fd.params arg_llbcs)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) := by
  simp only [FunDecl.hasProjSig, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnproj
  rcases hnproj with ⟨⟨hkp, hret⟩, hps⟩
  have hret_m : ∀ r, llbcMutProjSlotsAt r fd.retTy v_ret_llbc = [] := fun r =>
    llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret
  have hret_s : ∀ r, adtShrSlotsAt r fd.retTy v_ret_llbc = [] := fun r =>
    adtShrSlotsAt_eq_nil_of_hasProjTy_false v_ret_llbc hret
  have hp_m : ∀ r, ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := fun r => by
    rw [List.flatMap_eq_nil_iff]
    intro q hq
    have hq0 := (List.of_mem_zip hq).1
    have hnp : q.1.2.hasProjTy = Bool.false := Bool.eq_false_iff.mpr fun ht =>
      absurd (List.any_eq_true.mpr ⟨q.1, hq0, ht⟩) (by rw [hps]; decide)
    exact llbcMutProjSlotsAt_eq_nil_of_hasProjTy_false q.2 hnp
  have hp_s : ∀ r, ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) = [] := fun r => by
    rw [List.flatMap_eq_nil_iff]
    intro q hq
    have hq0 := (List.of_mem_zip hq).1
    have hnp : q.1.2.hasProjTy = Bool.false := Bool.eq_false_iff.mpr fun ht =>
      absurd (List.any_eq_true.mpr ⟨q.1, hq0, ht⟩) (by rw [hps]; decide)
    exact adtShrSlotsAt_eq_nil_of_hasProjTy_false q.2 hnp
  have hbor : ∀ r, llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 fd.params arg_llbcs =
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2).map fun p => (p.1, p.2, none) := by
    intro r; rw [hkp]; exact llbcBorrowsOutKPListAt_nil_kp hlen_p
  induction fd.regions generalizing backHVs with
  | nil =>
    simp only [List.zip_nil_left]
    exact BI.Affine.affine.trans (BI.BigSepL.bigSepL_nil).mpr
  | cons r rs ih =>
    cases backHVs with
    | nil =>
      simp only [List.zip_nil_right]
      exact BI.Affine.affine.trans (BI.BigSepL.bigSepL_nil).mpr
    | cons vb vbs =>
      dsimp only [List.zip_cons_cons]
      iintro H; icases (BI.BigSepL.bigSepL_cons).mp $$ H with ⟨H1, Htl⟩
      iapply (BI.BigSepL.bigSepL_cons).mpr
      isplitl [H1]
      · rw [hret_m r, hret_s r, hbor r, hp_m r, hp_s r]
        iapply (concreteAbsInterpG_iff_projG (GF := GF) γt E r _ _ _ _ vb (!fd.emitBack)).mp
        iexact H1
      · iapply ih $$ Htl

private def overrideAbsFrac (base : AbsId → FracMap) (pairs : List (AbsId × FracMap)) (a : AbsId) :
    FracMap :=
  match pairs.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => base a

private theorem overrideAbsFrac_mem {base : AbsId → FracMap} {pairs : List (AbsId × FracMap)}
    (hnd : (pairs.map Prod.fst).Nodup) {p : AbsId × FracMap} (hp : p ∈ pairs) :
    overrideAbsFrac base pairs p.1 = p.2 := by
  induction pairs with
  | nil => cases hp
  | cons q rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [overrideAbsFrac]
    · have hne : q.1 ≠ p.1 := fun h => hnd.1 ⟨p, hp', h.symm⟩
      simp only [overrideAbsFrac, List.find?_cons, beq_false_of_ne hne]; exact ih hnd.2 hp'

private theorem overrideAbsFrac_not_mem {base : AbsId → FracMap} {pairs : List (AbsId × FracMap)}
    {a : AbsId} (hnot : a ∉ pairs.map Prod.fst) : overrideAbsFrac base pairs a = base a := by
  induction pairs with
  | nil => rfl
  | cons q rest ih =>
    have hne : q.1 ≠ a := fun h => hnot (by simp [h])
    simp only [overrideAbsFrac, List.find?_cons, beq_false_of_ne hne]
    exact ih fun hm => hnot (by simp [hm])

private theorem foldr_pull_single_region {regions : List RegionVar} (hnd : regions.Nodup)
    {r₀ : RegionVar} (hr₀ : r₀ ∈ regions) (f₀ : FracMap) (g : RegionVar → FracMap) :
    regions.foldr (fun r acc => FracMap.add (if r₀ == r then FracMap.add f₀ (g r) else g r) acc) FracMap.empty =
      FracMap.add f₀ (regions.foldr (fun r acc => FracMap.add (g r) acc) FracMap.empty) := by
  induction regions with
  | nil => cases hr₀
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hr₀ with rfl | hrs
    · simp only [List.foldr_cons, beq_self_eq_true, ↓reduceIte, FracMap.add_assoc]
      congr 2
      have hcongr : ∀ (xs : List RegionVar), (∀ x ∈ xs, r₀ ≠ x) →
          xs.foldr (fun x acc => FracMap.add (if r₀ == x then FracMap.add f₀ (g x) else g x) acc) FracMap.empty =
            xs.foldr (fun x acc => FracMap.add (g x) acc) FracMap.empty := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons x xs' ihx =>
          simp only [List.foldr_cons, beq_false_of_ne (hxs x (.head _)), Bool.false_eq_true, ↓reduceIte,
            ihx fun y hy => hxs y (.tail _ hy)]
      exact hcongr rs fun x hx heq => hnd.1 (heq ▸ hx)
    · have hne : r₀ ≠ r := fun heq => hnd.1 (heq ▸ hrs)
      simp only [List.foldr_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, ih hnd.2 hrs]
      rw [← FracMap.add_assoc, FracMap.add_comm (g r) f₀, FracMap.add_assoc]

private theorem foldr_shrFold_filter_eq {regions : List RegionVar} (hnd : regions.Nodup)
    (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)) (hmem : ∀ x ∈ xs, x.1 ∈ regions) :
    regions.foldr (fun r acc => FracMap.add (shrFold (xs.filter fun x => x.1 == r)) acc) FracMap.empty =
      shrFold xs := by
  induction xs with
  | nil =>
    have hid : ∀ rs : List RegionVar,
        rs.foldr (fun r acc => FracMap.add (shrFold (([] : List (RegionVar × Loan × PosFrac × LLBC.Val)).filter fun x => x.1 == r)) acc)
          FracMap.empty = FracMap.empty := by
      intro rs; induction rs with
      | nil => rfl
      | cons _ rs' ih => rw [List.foldr_cons, List.filter_nil, shrFold_nil, FracMap.empty_add, ih]
    exact hid regions
  | cons x rest ih =>
    have hstep : (fun r => shrFold ((x :: rest).filter fun y => y.1 == r)) =
        fun r => if x.1 == r then FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac)
          (shrFold (rest.filter fun y => y.1 == r))
        else shrFold (rest.filter fun y => y.1 == r) := by
      funext r; by_cases hr : x.1 == r <;> simp [hr]
    rw [show (fun r acc => FracMap.add (shrFold ((x :: rest).filter fun y => y.1 == r)) acc) =
        fun r acc => FracMap.add ((fun r => if x.1 == r then FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac)
          (shrFold (rest.filter fun y => y.1 == r)) else shrFold (rest.filter fun y => y.1 == r)) r) acc
      from by rw [← hstep]]
    rw [foldr_pull_single_region hnd (hmem x (.head _)), ih fun y hy => hmem y (.tail _ hy), shrFold_cons]

private theorem shrTokAt_map_shrs (L' : Loan → LLBC.Loan) (r : RegionVar) (shrs : List RetShrLeaf)
    (hL : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl) :
    ((shrs.filter fun e => e.ρ == r).map fun e => (L' e.ℓ_out, e.q.toShrFrac, e.u_pl)) =
      shrTokAt r (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) := by
  induction shrs with
  | nil => rfl
  | cons e rest ih =>
    unfold shrTokAt at ih ⊢
    by_cases hr : e.ρ == r
    · simp only [List.filter_cons, List.map_cons, hr, ↓reduceIte, hL e (.head _),
        ih fun a ha => hL a (.tail _ ha)]
    · simp only [List.filter_cons, List.map_cons, hr, Bool.false_eq_true, ↓reduceIte,
        ih fun a ha => hL a (.tail _ ha)]

private theorem shrTokAt_map_inShrs (L' : Loan → LLBC.Loan) (r : RegionVar)
    (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)) :
    ((inShrs.filter fun x => x.1 == r).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
      shrTokAt r (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) := by
  induction inShrs with
  | nil => rfl
  | cons x rest ih =>
    unfold shrTokAt at ih ⊢
    by_cases hr : x.1 == r <;> simp [List.map_cons, hr, ih]

private theorem findSome?_eq_some_of_mem_unique {α β : Type} (f : α → Option β) {xs : List α}
    {v₀ : β} {x₀ : α} (hx₀ : x₀ ∈ xs) (hf₀ : f x₀ = some v₀)
    (huniq : ∀ x ∈ xs, f x = none ∨ f x = some v₀) :
    xs.findSome? f = some v₀ := by
  induction xs with
  | nil => cases hx₀
  | cons x rest ih =>
    rcases huniq x (.head _) with hnone | hsome
    · simp only [List.findSome?_cons, hnone]
      rcases List.mem_cons.mp hx₀ with rfl | hrest
      · rw [hf₀] at hnone; cases hnone
      · exact ih hrest fun y hy => huniq y (.tail _ hy)
    · simp [hsome]

private theorem nodup_eq_of_mem_map {α β : Type} (f : α → β) {xs : List α}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (heq : f a = f b) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', heq.symm⟩ hnd.1
    · exact absurd ⟨a, ha', heq⟩ hnd.1
    · exact ih hnd.2 ha' hb'

private theorem callSymbolic_abs_findSharedLoan? {Ω_n : LLBCSharp.State}
    {regions : List RegionVar} {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {paramKP : List (Nat × List RegionVar)}
    {absIds : List AbsId} {A_in A_out : RegionVar → List Val × List AbsProj} {v_out : Val}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeaf} {shrs : List RetShrLeaf} {syms : List RetSymLeaf}
    {symBs : List RetSymBLeaf}
    (hlen : absIds.length = regions.length)
    (hin : ∀ r ∈ regions, ProjInputs r paramKP 0 argVals paramTys (A_in r).1 (A_in r).2)
    (hb : RetOutBundle retTy v_out A_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (he_reg : ∀ e ∈ shrs, e.ρ ∈ regions)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out) :
    let As := (absIds.zip regions).map fun p =>
      RegionAbs.mk p.1 [p.2] ((A_in p.2).1.flatMap Val.flattenProjInput ++ (A_out p.2).1)
        ((A_in p.2).2 ++ (A_out p.2).2) [] []
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
        some (Val.mkSym e.σ e.τ) ∧
      (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some (Val.mkSym e.σ e.τ)) ∧
    (∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none ∧
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ) ∧
    (∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = Val.mkSym e.σ e.τ) := by
  intro As
  have hin_none : ∀ r ∈ regions, ∀ ℓ,
      ((A_in r).1.flatMap Val.flattenProjInput).findSome? (Val.findSharedLoan? ℓ) = none :=
    fun r hr ℓ => List.findSome?_eq_none_iff.mpr fun w hw => by
      obtain ⟨w₀, hw₀, hwm⟩ := List.mem_flatMap.mp hw
      rcases ProjInputs.vals_in_abs (hin r hr) w₀ hw₀ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
        simp only [Val.flattenProjInput, List.mem_singleton] at hwm <;> subst hwm <;> rfl
  have hout_char : ∀ r ℓ w, w ∈ (A_out r).1 →
      (w.findSharedLoan? ℓ = none) ∨
      (∃ e ∈ shrs, e.ρ = r ∧ e.ℓ_out = ℓ ∧ w.findSharedLoan? ℓ = some (Val.mkSym e.σ e.τ)) := fun r ℓ w hw => by
    rcases (hb.out_mem r w).mp hw with ⟨e, he, rfl, rfl⟩ | ⟨m, _, _, rfl⟩
    · by_cases hℓ : e.ℓ_out == ℓ
      · exact .inr ⟨e, he, rfl, beq_iff_eq.mp hℓ, by simp [Val.findSharedLoan?, hℓ]⟩
      · have hℓf : (e.ℓ_out == ℓ) = Bool.false := Bool.eq_false_iff.mpr hℓ
        exact .inl (by cases htb : e.τ.hasBorrows <;> simp [Val.findSharedLoan?, Val.mkSym, htb, hℓf])
    · exact .inl rfl
  have hpush_fsl : ∀ ℓ, (Ω_n.pushAbsList As).findSharedLoanVal? ℓ =
      (Ω_n.findSharedLoanVal? ℓ <|> As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ))) := fun ℓ => by
    simp only [State.findSharedLoanVal?, State.pushAbsList, List.findSome?_append, HOrElse.hOrElse, OrElse.orElse]
    cases (Iris.Std.FiniteMap.toList (M := StateF) Ω_n.env).findSome? _ <;>
    cases Ω_n.abs.findSome? _ <;> rfl
  have hnot_mem : ∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none := fun ℓ hnot =>
    List.findSome?_eq_none_iff.mpr fun A hA => by
      obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
      have hr := (List.of_mem_zip hz).2
      simp only [List.findSome?_append, hin_none r hr ℓ, Option.none_or]
      exact List.findSome?_eq_none_iff.mpr fun w hw => by
        rcases hout_char r ℓ w hw with hn | ⟨e, he, _, rfl, _⟩
        · exact hn
        · exact absurd (List.mem_map_of_mem he) hnot
  have hmem : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (Val.mkSym e.σ e.τ) := fun e he => by
    obtain ⟨a₀, hz₀⟩ := exists_mem_zip_of_mem_right hlen e.ρ (he_reg e he)
    let A₀ := RegionAbs.mk a₀ [e.ρ] ((A_in e.ρ).1.flatMap Val.flattenProjInput ++ (A_out e.ρ).1)
      ((A_in e.ρ).2 ++ (A_out e.ρ).2) [] []
    have hA₀ : A₀ ∈ As := List.mem_map_of_mem hz₀
    have hw₀ : Val.loanShr e.ℓ_out (Val.mkSym e.σ e.τ) ∈ (A_out e.ρ).1 :=
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    have hfA₀ : A₀.vals.findSome? (Val.findSharedLoan? e.ℓ_out) = some (Val.mkSym e.σ e.τ) := by
      simp only [A₀, List.findSome?_append, hin_none e.ρ (he_reg e he) e.ℓ_out, Option.none_or]
      refine findSome?_eq_some_of_mem_unique _ hw₀ (by simp [Val.findSharedLoan?]) fun w hw => ?_
      rcases hout_char e.ρ e.ℓ_out w hw with hn | ⟨e', he', _, hℓ, hfw⟩
      · exact .inl hn
      · have heq := nodup_eq_of_mem_map RetShrLeaf.ℓ_out hb.shrs_out_nodup he' he hℓ
        subst heq; exact .inr hfw
    refine findSome?_eq_some_of_mem_unique _ hA₀ hfA₀ fun A hA => ?_
    obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    simp only [List.findSome?_append, hin_none r (List.of_mem_zip hz).2 e.ℓ_out, Option.none_or]
    cases hf : (A_out r).1.findSome? (Val.findSharedLoan? e.ℓ_out) with
    | none => exact .inl rfl
    | some u =>
      obtain ⟨w, hw, hfw⟩ := List.exists_of_findSome?_eq_some hf
      rcases hout_char r e.ℓ_out w hw with hn | ⟨e', he', _, hℓ, hfw'⟩
      · rw [hn] at hfw; cases hfw
      · have heq := nodup_eq_of_mem_map RetShrLeaf.ℓ_out hb.shrs_out_nodup he' he hℓ
        subst heq; rw [hfw'] at hfw; exact .inr hfw.symm
  refine ⟨fun e he => ⟨hmem e he, ?_⟩, fun ℓ hnot => ⟨hnot_mem ℓ hnot, ?_⟩, fun ℓ w hfs => ?_⟩
  · have hnone_n : Ω_n.findSharedLoanVal? e.ℓ_out = none := by
      cases hf : Ω_n.findSharedLoanVal? e.ℓ_out with
      | none => rfl
      | some u => exact False.elim (he_fl e he (containsLoan_of_findSharedLoanVal? hf (.inl rfl)))
    rw [hpush_fsl, hnone_n, hmem e he]; rfl
  · rw [hpush_fsl, hnot_mem ℓ hnot]
    cases Ω_n.findSharedLoanVal? ℓ <;> rfl
  · by_cases hm : ℓ ∈ shrs.map RetShrLeaf.ℓ_out
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      rw [hmem e he] at hfs; cases hfs; exact ⟨e, he, rfl, rfl⟩
    · rw [hnot_mem ℓ hm] at hfs; cases hfs

private theorem val_allSymBs_count_le_countSym (σ : SymId) :
    ∀ v : Val, (valAllSymBs v).count σ ≤ v.countSym σ
  | .symB σ' _ => by
    by_cases heq : σ' = σ
    · subst heq; simp [valAllSymBs, Val.countSym]
    · simp [valAllSymBs, Val.countSym, List.count_cons, beq_false_of_ne (Ne.symm heq), beq_false_of_ne heq]
  | .pair v₀ v₁ => by
    simp only [valAllSymBs, List.count_append, Val.countSym]
    exact Nat.add_le_add (val_allSymBs_count_le_countSym σ v₀) (val_allSymBs_count_le_countSym σ v₁)
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v =>
    val_allSymBs_count_le_countSym σ v
  | .lit _ | .rawPtr _ _ _ | .sym _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => by
    simp [valAllSymBs]

private theorem projOutput_valAllSymBs_expandShrLoans_perm {Ω : LLBCSharp.State}
    {regions : List RegionVar} {As : List RegionAbs} (hnodupR : regions.Nodup) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v_out A_out →
      (∀ r ∈ τ.allRegions, r ∈ regions) →
      (∀ r ∈ regions, ∀ ℓ w, .loanShr ℓ w ∈ (A_out r).1 →
        As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) →
      (valAllSymBs (v_out.expandShrLoans As)).Perm
        (valAllSymBs v_out ++ regions.flatMap fun r => (A_out r).1.flatMap valAllSymBs)
  | _, _, _, .symbolic _ _, _, _ => by
    simp [Val.expandShrLoans, valAllSymBs]
  | _, _, _, .symProj _ _ _ _ _, _, _ => by
    simp [Val.expandShrLoans, valAllSymBs]
    intro r _ w hw; split at hw <;> cases hw
  | _, _, _, .«mut» _ _ _, _, _ => by
    simp [Val.expandShrLoans, valAllSymBs]
  | _, _, _, @ProjOutput.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ _, hregs, hfsl => by
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) = some (Val.mkSym σ τ₀) :=
      hfsl ρ₀ hρ₀ ℓ₀ _ (by simp)
    have hflat_eq : ∀ (rs : List RegionVar), rs.Nodup → ρ₀ ∈ rs →
        (rs.flatMap fun r => (if r == ρ₀ then [Val.loanShr ℓ₀ (Val.mkSym σ τ₀)] else []).flatMap valAllSymBs) =
          valAllSymBs (Val.mkSym σ τ₀) := by
      intro rs hnd_rs hmem_rs
      induction rs with
      | nil => cases hmem_rs
      | cons r rs ih =>
        rw [List.nodup_cons] at hnd_rs
        rw [List.flatMap_cons]
        rcases List.mem_cons.mp hmem_rs with rfl | hrs
        · have hnil : (rs.flatMap fun r' =>
              (if r' == ρ₀ then [Val.loanShr ℓ₀ (Val.mkSym σ τ₀)] else []).flatMap valAllSymBs) = [] := by
            rw [List.flatMap_eq_nil_iff]; intro r' hr'
            have hne : r' ≠ ρ₀ := fun h => hnd_rs.1 (h ▸ hr')
            simp [beq_false_of_ne hne]
          simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            valAllSymBs]
          rw [hnil, List.append_nil]
        · have hne : r ≠ ρ₀ := fun h => hnd_rs.1 (h ▸ hrs)
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]
          exact ih hnd_rs.2 hrs
    rw [hflat_eq regions hnodupR hρ₀]
    simp [Val.expandShrLoans, hf, valAllSymBs]
  | _, _, _, .pair h₀ h₁ hdisj, hregs, hfsl => by
    have hp₀ := projOutput_valAllSymBs_expandShrLoans_perm hnodupR h₀
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      (fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_left _ hw))
    have hp₁ := projOutput_valAllSymBs_expandShrLoans_perm hnodupR h₁
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      (fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw))
    dsimp only [Val.expandShrLoans, valAllSymBs]
    have hperm_mid : ∀ (a b c d : List SymId),
        ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := fun a b c d => by
      rw [List.append_assoc, List.append_assoc]
      refine List.Perm.append .rfl ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append List.perm_append_comm .rfl
    have hsplit_r : ∀ (rs : List RegionVar) (f₀ f₁ : RegionVar → List Val),
        (rs.flatMap fun r => (f₀ r ++ f₁ r).flatMap valAllSymBs).Perm
          ((rs.flatMap fun r => (f₀ r).flatMap valAllSymBs) ++
            (rs.flatMap fun r => (f₁ r).flatMap valAllSymBs)) := by
      intro rs f₀ f₁
      induction rs with
      | nil => exact .rfl
      | cons r rs ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_append]
        exact (List.Perm.append .rfl ih).trans
          (hperm_mid ((f₀ r).flatMap valAllSymBs) ((f₁ r).flatMap valAllSymBs) _ _)
    exact ((hp₀.append hp₁).trans (hperm_mid _ _ _ _)).trans
      (List.Perm.append .rfl (hsplit_r regions _ _).symm)

private theorem val_containsLoan_false_of_isPlainVal {v : Val} {ℓ : Loan}
    (hp : v.isPlainVal = Bool.true) : v.containsLoan ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoan]

private theorem ownPlainValTy_hasNoLoanShr {τ : Ty} {u_pl : LLBC.Val} {hv : DataVal}
    (hp : OwnPlainValTy τ u_pl hv) : u_pl.hasNoLoanShr = Bool.true := by
  induction hp <;> simp_all [LLBC.Val.hasNoLoanShr]

private theorem wellTypedArg_projInput_containsLoan {Ω : LLBCSharp.State} {regions kpRegions : List RegionVar}
    {v : Val} {τ : Ty} {ℓ : Loan} (hwt : WellTypedArg Ω regions kpRegions v τ)
    (hc : v.containsLoan ℓ = Bool.true) :
    ∃ r ∈ regions, τ.containsRegion r = Bool.true ∧ ∀ u_in p_in, ProjInput r kpRegions v τ u_in p_in →
      ∃ w ∈ u_in.flatMap Val.flattenProjInput, w.containsLoan ℓ = Bool.true := by
  induction hwt with
  | symbolic _ hp _ _ => rw [val_containsLoan_false_of_isPlainVal hp] at hc; cases hc
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · obtain ⟨r, hr, hreg₀, h₀⟩ := ih₀ hc₀
      refine ⟨r, hr, by simp [Ty.containsRegion, hreg₀], fun u_in p_in hpi => ?_⟩
      cases hpi with
      | ignore hno => simp [Ty.containsRegion, hreg₀] at hno
      | pair hp₀ _ =>
        obtain ⟨w, hw, hwc⟩ := h₀ _ _ hp₀
        exact ⟨w, by rw [List.flatMap_append]; exact List.mem_append_left _ hw, hwc⟩
    · obtain ⟨r, hr, hreg₁, h₁⟩ := ih₁ hc₁
      refine ⟨r, hr, by simp [Ty.containsRegion, hreg₁], fun u_in p_in hpi => ?_⟩
      cases hpi with
      | ignore hno => simp [Ty.containsRegion, hreg₁] at hno
      | pair _ hp₁ =>
        obtain ⟨w, hw, hwc⟩ := h₁ _ _ hp₁
        exact ⟨w, by rw [List.flatMap_append]; exact List.mem_append_right _ hw, hwc⟩
  | @sumLeft v₀ τ₁' τ₀ τ₁ hinner heq₁ ih =>
    simp only [Val.containsLoan] at hc
    obtain ⟨r, hr, hreg₀, h₀⟩ := ih hc
    refine ⟨r, hr, by simp [Ty.containsRegion, hreg₀], fun u_in p_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion, hreg₀] at hno
    | sumLeft hpi₀ _ _ => exact h₀ _ _ hpi₀
  | @sumRight v₁ τ₀' τ₀ τ₁ hinner heq₀ ih =>
    simp only [Val.containsLoan] at hc
    obtain ⟨r, hr, hreg₁, h₁⟩ := ih hc
    refine ⟨r, hr, by simp [Ty.containsRegion, hreg₁], fun u_in p_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion, hreg₁] at hno
    | sumRight hpi₁ _ _ => exact h₁ _ _ hpi₁
  | @shared ℓ' r τ₀ _ _ hr hnb _ _ _ _ =>
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    refine ⟨r, hr, by simp [Ty.containsRegion], fun u_in p_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | shared _ => exact ⟨.borrowShr ℓ τ₀, by simp [Val.flattenProjInput], by simp [Val.containsLoan]⟩
    | sharedOpaque _ _ hbor _ => rw [hnb] at hbor; cases hbor
  | @sharedOpaque ℓ' ρ_b τ_b τ_in τ_sv _ σ hr hbor hflat hloan heq_b heq_sv _ =>
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    refine ⟨ρ_b, hr, by simp [Ty.containsRegion], fun u_in p_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | shared hnb => rw [hbor] at hnb; cases hnb
    | sharedOpaque _ _ _ _ => exact ⟨.borrowShr ℓ τ_in, by simp [Val.flattenProjInput], by simp [Val.containsLoan]⟩
  | @«mut» ℓ' v₀ r τ₀ hr _ hp _ _ =>
    simp only [Val.containsLoan, val_containsLoan_false_of_isPlainVal hp, Bool.or_false, beq_iff_eq] at hc
    subst hc
    refine ⟨r, hr, by simp [Ty.containsRegion], fun u_in p_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | «mut» _ => exact ⟨.borrowMut ℓ (.ignored τ₀), by simp [Val.flattenProjInput], by simp [Val.containsLoan]⟩
    | mutKeyPres _ _ _ _ _ _ _ _ => cases hp
  | @mutKeyPres ℓ' σ_old τ_sv τ_in ρ_b hr _ _ _ _ _ _ _ _ _ _ =>
    simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hc
    subst hc
    refine ⟨ρ_b, hr, by simp [Ty.containsRegion], fun u_in p_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | «mut» hnb => simp [Val.hasNoBorrows] at hnb
    | mutKeyPres _ _ _ _ _ _ _ _ => exact ⟨.borrowMut ℓ (.ignored τ_in), by simp [Val.flattenProjInput], by simp [Val.containsLoan]⟩
  | symProj _ _ _ _ _ _ _ => simp [Val.containsLoan] at hc

private theorem projInputs_containsLoan_of_wellTypedArgs {Ω : LLBCSharp.State}
    {regions : List RegionVar} {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty},
      WellTypedArgs Ω regions paramKP idx vs τs →
      ∀ {v : Val}, v ∈ vs → ∀ {ℓ : Loan}, v.containsLoan ℓ = Bool.true →
        ∃ r ∈ regions, ∀ us_in ps_in, ProjInputs r paramKP idx vs τs us_in ps_in →
          ∃ w ∈ us_in.flatMap Val.flattenProjInput, w.containsLoan ℓ = Bool.true
  | _, _, _, .nil _, _, hv, _, _ => by cases hv
  | _, v₀ :: vs, τ₀ :: τs, .cons hwt htl, v, hv, ℓ, hc => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · obtain ⟨r, hr, _, h₀⟩ := wellTypedArg_projInput_containsLoan hwt hc
      refine ⟨r, hr, fun us_in ps_in hps => ?_⟩
      cases hps with | cons hp₀ _ =>
        obtain ⟨w, hw, hwc⟩ := h₀ _ _ hp₀
        exact ⟨w, by rw [List.flatMap_append]; exact List.mem_append_left _ hw, hwc⟩
    · obtain ⟨r, hr, hrest⟩ := projInputs_containsLoan_of_wellTypedArgs htl hv' hc
      refine ⟨r, hr, fun us_in ps_in hps => ?_⟩
      cases hps with | cons _ hp_tl =>
        obtain ⟨w, hw, hwc⟩ := hrest _ _ hp_tl
        exact ⟨w, by rw [List.flatMap_append]; exact List.mem_append_right _ hw, hwc⟩

private theorem callSymbolic_containsLoan_abs {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {regions : List RegionVar} {paramTys : List Ty}
    {retTy : Ty} {paramKP : List (Nat × List RegionVar)} {As : List RegionAbs} {v_out : Val} {ℓ : Loan}
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy paramKP As v_out)
    (hnested : nestedInnerRegionsOf regions paramTys retTy = [])
    (hcl : Ω₀.containsLoan ℓ) :
    (Ω_n.pushAbsList As).containsLoan ℓ := by
  have hor_fn : ∀ {Ω_a Ω_b : LLBCSharp.State} {ops : List Operand} {vs : List Val},
      EvalArgs m Ω_a ops vs Ω_b → Ω_a.containsLoan ℓ →
        Ω_b.containsLoan ℓ ∨ ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
    intro _ _ _ _ ha hc₀; induction ha with
    | nil _ => exact .inl hc₀
    | cons hop _ ih =>
      rcases EvalOp.containsLoan_sub hop hc₀ with h₁ | hv
      · exact (ih h₁).imp id fun ⟨v', hm, hc⟩ => ⟨v', .tail _ hm, hc⟩
      · exact .inr ⟨_, .head _, hv⟩
  rcases hor_fn hargs hcl with hn | ⟨v, hv, hvc⟩
  · exact hn.imp id fun ⟨A, hA, hc⟩ => ⟨A, List.mem_append_left _ hA, hc⟩
  · rcases InstSig.abs_spec hinst hnested with ⟨absIds, A_in, A_out, hlen, _, _, hwt, hin, _, _, _, _, _, rfl⟩
    obtain ⟨r, hr, hex⟩ := projInputs_containsLoan_of_wellTypedArgs hwt hv hvc
    obtain ⟨w, hw, hwc⟩ := hex _ _ (hin r hr)
    obtain ⟨w₀, hw₀, hwm⟩ := List.mem_flatMap.mp hw
    have hw_eq : w₀.flattenProjInput = [w₀] := by
      rcases ProjInputs.vals_in_abs (hin r hr) w₀ hw₀ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
    rw [hw_eq, List.mem_singleton] at hwm; subst hwm
    obtain ⟨a, hz⟩ := exists_mem_zip_of_mem_right hlen r hr
    exact .inr ⟨RegionAbs.mk a [r] ((A_in r).1 ++ (A_out r).1)
        ((A_in r).2 ++ (A_out r).2) [] [],
      List.mem_append_right _ (List.mem_map_of_mem hz),
      by
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true]
        exact .inl (List.any_eq_true.mpr ⟨w, List.mem_append_left _ hw₀, hwc⟩)⟩

private def overrideSymCtx (S_sym : SymCtx) : List RetSymBLeaf → SymCtx
  | [] => S_sym
  | b :: bs => (overrideSymCtx S_sym bs).put b.σ b.real

private theorem overrideSymCtx_mem {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeaf}, (bs.map RetSymBLeaf.σ).Nodup →
      ∀ {b : RetSymBLeaf}, b ∈ bs → overrideSymCtx S_sym bs b.σ = some b.real
  | _ :: _, hnd, _, .head _ => by
    simp only [overrideSymCtx, SymCtx.put_self]
  | b₀ :: bs, hnd, b, .tail _ hb => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : b.σ ≠ b₀.σ := fun h => hnd.1 (h ▸ List.mem_map_of_mem hb)
    simp only [overrideSymCtx, SymCtx.put_ne _ hne]
    exact overrideSymCtx_mem hnd.2 hb

private theorem overrideSymCtx_not_mem {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeaf} {σ : SymId}, σ ∉ bs.map RetSymBLeaf.σ →
      overrideSymCtx S_sym bs σ = S_sym σ
  | [], _, _ => rfl
  | b :: bs, σ, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [overrideSymCtx, SymCtx.put_ne _ hnot.1]
    exact overrideSymCtx_not_mem hnot.2

private theorem rawShrTokBag_symBs_to_symRawShrBagOf_aux {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} :
    ∀ (xs : ShrList),
      rawShrTokBag (GF := GF) γt (xs.map fun x => (x.1, x.2.1.toShrFrac, x.2.2)) ⊢
        symRawShrTokBag γt xs
  | [] => .rfl
  | (_, _, _) :: rest => BI.sep_mono .rfl (rawShrTokBag_symBs_to_symRawShrBagOf_aux rest)

private theorem rawShrTokBag_symBs_to_symRawShrBagOf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeaf}, (bs.map RetSymBLeaf.σ).Nodup →
      rawShrTokBag (GF := GF) γt ((bs.flatMap RetSymBLeaf.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        symRawShrBagOf γt (overrideSymCtx S_sym bs) (bs.map RetSymBLeaf.σ)
  | [], _ => .rfl
  | b :: bs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.map_append, List.map_cons, symRawShrBagOf, overrideSymCtx,
      SymCtx.put_self]
    iintro Hraw
    icases (rawShrTokBag_append _ _).mp $$ Hraw with ⟨Hb, Hrest⟩
    isplitl [Hb]
    · cases hreal : b.real with
      | owned lv shrOrig =>
        have hwf := b.real_wf; simp only [hreal] at hwf
        rcases hwf with ⟨_, _, _, hshr_eq, _⟩
        dsimp only [SymReal.shrOrig]; rw [hshr_eq]
        have heq_map : (b.shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
            (b.shrRets.map fun x => (x.2.1, x.2.2.1, x.2.2.2)).map fun x => (x.1, x.2.1.toShrFrac, x.2.2) := by
          rw [List.map_map]; rfl
        irevert Hb; rw [heq_map]; iintro Hb
        iapply rawShrTokBag_symBs_to_symRawShrBagOf_aux; iexact Hb
      | shared u_pl shrOrig =>
        have hwf := b.real_wf; simp only [hreal] at hwf
        rcases hwf with ⟨_, hshr_eq, _, _⟩
        rw [hshr_eq]; exact BI.Affine.affine
    · iapply (symRawShrBagOf_put_ne (S_sym := overrideSymCtx S_sym bs) (r := b.real) hnd.1).mp
      iapply (rawShrTokBag_symBs_to_symRawShrBagOf hnd.2) $$ Hrest

private theorem OwnIntermWith.pushAbsList_call {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool' qTargets : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_n : LLBCSharp.State} {ρ_n ρ_abs : SemEnv Eff}
    {As : List RegionAbs} {v_out : Val} {muts : List RetMutLeaf} {shrs : List RetShrLeaf}
    {symBs : List RetSymBLeaf}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hsym_eq : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hid_eq : ∀ id v, Ω_n id = some v → v.isBot = Bool.false →
      ρ_abs.getVar (identKey id) = ρ_n.getVar (identKey id))
    (hback_eq : ∀ A ∈ Ω_n.abs, ρ_abs.getBack A.absId = ρ_n.getBack A.absId)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hsymBs_nd : (symBs.map RetSymBLeaf.σ).Nodup)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeaf.σ))
    (hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)))
    (hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.symId ∈ inSymBs ∨ p.symId ∈ symBs.map RetSymBLeaf.σ)
    (hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId)
    (hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId)
    (hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ))
    (hfold_As : foldAbsFrac As fracsOut' = shrFold inShrs)
    (hm_fl : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hin_shr : ∀ x ∈ inShrs, Ω_n.containsLoanShr x.2.1)
    (hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeaf.ℓ_out)
    (hAs_lm : ∀ A ∈ As, ∀ ℓ, A.containsLoanMut ℓ = Bool.true → ℓ ∈ muts.map RetMutLeaf.ℓ_out)
    (hfsl_mem : ∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some (Val.mkSym e.σ e.τ))
    (hfsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out →
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ)
    (he_sym : ∀ e ∈ shrs, ρ_abs.getVar (.sym e.σ) = some e.hv ∧
      (if e.τ.hasBorrows = Bool.true then
        SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
          ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
      else ShrPlainValTy e.τ e.u_pl e.hv) ∧ e.u_pl.sizeof = e.τ.sizeof)
    (hshrs_nd : (shrs.map RetShrLeaf.ℓ_out).Nodup)
    (hmuts_nd : (muts.map RetMutLeaf.ℓ_out).Nodup)
    (hms_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ℓ ∉ muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out)
    (hnp_n : ∀ A ∈ Ω_n.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    let pairs := (muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))
    let L' := overrideLoanMap L pairs
    let S' := overrideShrCtx S shrs
    let S_sym' := overrideSymCtx S_sym symBs
    let f_half := shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))
    let ls_pool' := dedupLoans (ls_pool ++ shrs.map RetShrLeaf.ℓ_out)
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFold inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      OwnAbsList γt E L' S' S_sym' ρ_abs fracsReq' fracsOut' As -∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) -∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeaf.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      symRawShrBagOf γt S_sym' (valAllSymBs v_out) ∗
      OwnIntermWith γt E L' S' S_sym' uMap bMap fracsEnv' loanFracsEnv fracsReq' fracsOut'
        (FracMap.add f_half f_pool') f_half qTargets ls_pool' (valAllSymBs v_out) L_ext S_ext
        (Ω_n.pushAbsList As) ρ_abs := by
  intro pairs L' S' S_sym' f_half ls_pool'
  have hS_sym_old : ∀ σ, ¬ Ω_n.FreshSym σ → S_sym' σ = S_sym σ := fun σ hnf =>
    overrideSymCtx_not_mem fun hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm; exact hnf (hsymBs_fresh b hb)
  have hpairs_fst : pairs.map Prod.fst = muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out := by
    simp [pairs, List.map_append, List.map_map, Function.comp_def]
  have hpairs_nd : (pairs.map Prod.fst).Nodup := by
    rw [hpairs_fst, List.nodup_append]
    refine ⟨hmuts_nd, hshrs_nd, fun _ ha _ hb heq => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact hms_disj m hm e he heq
  have hpairs_fl : ∀ ℓ ∈ pairs.map Prod.fst, Ω_n.FreshLoan ℓ := fun ℓ hℓ => by
    rw [hpairs_fst] at hℓ
    rcases List.mem_append.mp hℓ with hm | he
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm; exact hm_fl m hm'
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp he; exact he_fl e he'
  have hLS_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ ∧ S' ℓ = S ℓ := fun ℓ hcl =>
    ⟨overrideLoanMap_not_mem fun hm => hpairs_fl ℓ hm hcl,
      overrideShrCtx_not_mem fun hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact he_fl e he hcl⟩
  iintro Hint Habs_As Hraw_half Hraw_sb
  ihave Hint := OwnIntermWith.congr_env hsym_eq hid_eq hback_eq $$ Hint
  have hqt_fresh : OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' (shrFold inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_abs ⊢
      ⌜∀ ℓ ∈ pairs.map Prod.fst, qTargets ℓ = none⌝ ∗
      OwnIntermWith γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFold inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_abs := by
    unfold OwnIntermWith
    iintro ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %hqt, %h11, %h12, %h13, %h14, %h15⟩, Hrest⟩
    isplitl []
    · ipureintro; intro ℓ hmem
      cases hq : qTargets ℓ with
      | none => rfl
      | some q =>
        rcases hqt ℓ q hq with ⟨hbor | hin, hnshr, _⟩
        · exact False.elim (hpairs_fl ℓ hmem (containsLoan_of_containsBorrowShrRes_state hbor))
        · obtain ⟨x, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hin
          exact False.elim (hnshr (hin_shr x hx))
    · isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hqt, h11, h12, h13, h14, h15⟩
      · iexact Hrest
  icases hqt_fresh $$ Hint with ⟨%hq_fr, Hint⟩
  icases OwnIntermWith.fresh_none_all (pairs.map Prod.fst) hpairs_fl hq_fr $$ Hint with ⟨Hint, %hnone_fr⟩
  unfold OwnIntermWith
  icases Hint with ⟨⟨%hnd_n, %hsb_nd_n, %hsb_some_n, %hprojs_some_n, %hls_nd, %hcov_p, %hpool_ls,
      %henv_ls, %habs_ls, %hqt, %hS_dom, %hfsl_n, %hagree_n, %hL_ext, %hS_ext⟩,
    Henv, Habs_n, Hpool, Hsb_n⟩
  let f_full := shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))
  let f_total_n := FracMap.add (shrFold inShrs)
    (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_n.env fracsEnv') (foldAbsFrac Ω_n.abs fracsAbsOut)))
  have hft_eq : FracMap.add f_half
      (FracMap.add (FracMap.add f_half f_pool')
        (FracMap.add (foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv')
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) =
      FracMap.add f_full f_total_n := by
    dsimp only [State.pushAbsList]
    rw [foldAbsFrac_append, foldAbsFrac_congr hout_old, hfold_As]
    calc FracMap.add f_half (FracMap.add (FracMap.add f_half f_pool')
          (FracMap.add (foldEnvFrac Ω_n.env fracsEnv') (FracMap.add (foldAbsFrac Ω_n.abs fracsAbsOut) (shrFold inShrs))))
      _ = FracMap.add (FracMap.add f_half f_half) f_total_n := by dsimp only [f_total_n]; ac_rfl
      _ = FracMap.add f_full f_total_n := by rw [shrFold_half_add_self]
  have hf_full_none : ∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out → f_full ℓ = none := fun ℓ hnot => by
    cases hf : f_full ℓ with
    | none => rfl
    | some q =>
      obtain ⟨_, hx, rfl⟩ := (shrFold_isSome_iff (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).mp
        (by dsimp only [f_full] at hf; simp [hf])
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact absurd (List.mem_map_of_mem he) hnot
  have hsb_state_eq : stateValSymBs (Ω_n.pushAbsList As) =
      stateValSymBs Ω_n ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
    dsimp only [stateValSymBs, State.pushAbsList]; simp [List.flatMap_append, List.append_assoc]
  have hAs_sb_nd : (As.flatMap (fun A => A.vals.flatMap valAllSymBs)).Nodup :=
    ((List.nodup_append.mp ((hval_split_perm.symm.trans hval_exp_perm).nodup_iff.mpr hsymBs_nd)).2).1
  have hAs_sb_sub : ∀ σ ∈ As.flatMap (fun A => A.vals.flatMap valAllSymBs), σ ∈ symBs.map RetSymBLeaf.σ :=
    fun σ hm => hval_exp_perm.mem_iff.mp (hval_split_perm.mem_iff.mpr (List.mem_append_right _ hm))
  ihave Hsb_exp : symRawShrBagOf γt S_sym' (valAllSymBs (v_out.expandShrLoans As)) $$ [Hraw_sb]
  · iapply (symRawShrBagOf_perm hval_exp_perm).mpr
    iapply (rawShrTokBag_symBs_to_symRawShrBagOf hsymBs_nd) $$ Hraw_sb
  icases (symRawShrBagOf_perm hval_split_perm |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb_exp with
    ⟨Hsb_vout, Hsb_As⟩
  isplitl [Hsb_vout]; · iexact Hsb_vout
  dsimp only [State.pushAbsList]
  isplitl []
  · ipureintro
    refine ⟨?_, ?_, ?_, ?_, dedupLoans_nodup _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨hnd_n, hAs_nd, fun _ ha _ hb heq => ?_⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hb
      exact hAs_fresh A hA (heq ▸ ha)
    · have hperm_held : (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Perm
          (stateValSymBs Ω_n ++ symBs.map RetSymBLeaf.σ) := by
        rw [hsb_state_eq, List.append_assoc]
        exact .append .rfl (List.perm_append_comm.trans (hval_split_perm.symm.trans hval_exp_perm))
      change (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Nodup
      rw [hperm_held.nodup_iff, List.nodup_append]
      refine ⟨(List.nodup_append.mp hsb_nd_n).1, hsymBs_nd, fun σ h1 σ₂ h2 heq => ?_⟩
      subst heq
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
      exact hsymBs_fresh b hb (mem_stateValSymBs_imp_containsSym h1)
    · have hperm_held : (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Perm
          (stateValSymBs Ω_n ++ symBs.map RetSymBLeaf.σ) := by
        rw [hsb_state_eq, List.append_assoc]
        exact .append .rfl (List.perm_append_comm.trans (hval_split_perm.symm.trans hval_exp_perm))
      change ∀ σ ∈ stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out, (S_sym' σ).isSome = Bool.true
      intro σ hmem
      rcases List.mem_append.mp (hperm_held.mem_iff.mp hmem) with h1 | h2
      · rw [hS_sym_old σ fun hf => hf (mem_stateValSymBs_imp_containsSym h1)]
        exact hsb_some_n σ (List.mem_append_left _ h1)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
        dsimp only [S_sym']; rw [overrideSymCtx_mem hsymBs_nd hb]; rfl
    · intro A hA p hp
      rcases List.mem_append.mp hA with hA_n | hA_As
      · rw [hS_sym_old p.symId fun hf => hf (.inr ⟨A, hA_n, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p, hp,
            (AbsProj.containsSym_iff_symId_of_not_pending (hnp_n A hA_n p hp)).mpr rfl⟩⟩)]
        exact hprojs_some_n A hA_n p hp
      · rcases hAs_projs_some A hA_As p hp with hin_sb | hret_sb
        · by_cases hm : p.symId ∈ symBs.map RetSymBLeaf.σ
          · obtain ⟨b, hb, hb_eq⟩ := List.mem_map.mp hm
            dsimp only [S_sym']; rw [← hb_eq, overrideSymCtx_mem hsymBs_nd hb]; rfl
          · dsimp only [S_sym']; rw [overrideSymCtx_not_mem hm]
            exact hsb_some_n p.symId (List.mem_append_right _ hin_sb)
        · obtain ⟨b, hb, hb_eq⟩ := List.mem_map.mp hret_sb
          dsimp only [S_sym']; rw [← hb_eq, overrideSymCtx_mem hsymBs_nd hb]; rfl
    · intro ℓ hs
      rw [FracMap.add_apply] at hs
      cases hh : f_half ℓ with
      | some _ =>
        obtain ⟨_, hx, rfl⟩ := (shrFold_isSome_iff (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)) ℓ).mp
          (by dsimp only [f_half] at hh; simp [hh])
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact mem_dedupLoans.mpr (List.mem_append_right _ (List.mem_map_of_mem he))
      | none =>
        rw [hh, optQpAdd_none_left] at hs
        exact mem_dedupLoans.mpr (List.mem_append_left _ (hcov_p ℓ hs))
    · intro ℓ hcls
      rw [FracMap.add_apply]
      rcases hcls with hE | ⟨A, hA, hc⟩
      · exact optFracIsPos_add_right (hpool_ls ℓ (.inl hE))
      · rcases List.mem_append.mp hA with hA_n | hA_As
        · exact optFracIsPos_add_right (hpool_ls ℓ (.inr ⟨A, hA_n, hc⟩))
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hAs_ls_iff ℓ).mp ⟨A, hA_As, hc⟩)
          exact optFracIsPos_add_left
            (shrFold_isPos_of_mem (x := (e.ρ, e.ℓ_out, e.q.half, e.u_pl)) (List.mem_map_of_mem he))
    · intro ℓ ⟨id, v, hg, hc⟩
      rw [show f_half.add ((f_half.add f_pool').add ((foldEnvFrac Ω_n.env fracsEnv').add
          (foldAbsFrac (Ω_n.abs ++ As) fracsOut'))) =
        f_half.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) from rfl, hft_eq]
      have hcl : Ω_n.containsLoan ℓ := State.containsLoan_of_containsLoanShr (.inl ⟨id, v, hg, hc⟩)
      have hnot : ℓ ∉ shrs.map RetShrLeaf.ℓ_out := fun hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact he_fl e he hcl
      rw [FracMap.add_apply, hf_full_none ℓ hnot, optQpAdd_none_left]
      exact henv_ls ℓ ⟨id, v, hg, hc⟩
    · intro ℓ A hA hc
      rw [show f_half.add ((f_half.add f_pool').add ((foldEnvFrac Ω_n.env fracsEnv').add
          (foldAbsFrac (Ω_n.abs ++ As) fracsOut'))) =
        f_half.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) from rfl, hft_eq]
      rcases List.mem_append.mp hA with hA_n | hA_As
      · rw [hreq_old A hA_n, FracMap.add_apply]
        exact optQpLe_trans (habs_ls ℓ A hA_n hc) (optQpLe_add_right _ _)
      · rw [FracMap.add_apply]
        exact optQpLe_trans (hreq_new A hA_As ℓ) (optQpLe_add_left _ _)
    · intro ℓ q hq
      obtain ⟨hbor_or, hnshr, hft_q⟩ := hqt ℓ q hq
      have hbor_n : Ω_n.containsBorrowShrRes ℓ :=
        hbor_or.elim id fun hin => by
          obtain ⟨x, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hin
          exact absurd (hin_shr x hx) hnshr
      have hcl : Ω_n.containsLoan ℓ := containsLoan_of_containsBorrowShrRes_state hbor_n
      have hnot : ℓ ∉ shrs.map RetShrLeaf.ℓ_out := fun hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact he_fl e he hcl
      refine ⟨.inl (hbor_n.imp id fun ⟨B, hB, hc⟩ => ⟨B, List.mem_append_left _ hB, hc⟩), ?_, ?_⟩
      · rintro (hE | ⟨A, hA, hc⟩)
        · exact hnshr (.inl hE)
        · rcases List.mem_append.mp hA with hA_n | hA_As
          · exact hnshr (.inr ⟨A, hA_n, hc⟩)
          · exact hnot ((hAs_ls_iff ℓ).mp ⟨A, hA_As, hc⟩)
      · change (f_half.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut')))) ℓ = some q
        rw [hft_eq, FracMap.add_apply, hf_full_none ℓ hnot, optQpAdd_none_left]; exact hft_q
    · intro ℓ hs
      change ((f_half.add ((f_half.add f_pool').add ((foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv').add
          (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut')))) ℓ).isSome = Bool.true at hs
      rw [hft_eq, FracMap.add_apply] at hs
      by_cases hm : ℓ ∈ shrs.map RetShrLeaf.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        simp [S', overrideShrCtx_mem hshrs_nd he]
      · rw [hf_full_none ℓ hm, optQpAdd_none_left] at hs
        simp [S', overrideShrCtx_not_mem hm, hS_dom ℓ hs]
    · intro ℓ v_shr hf
      by_cases hm : ℓ ∈ shrs.map RetShrLeaf.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        change (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some v_shr at hf
        rw [hfsl_mem e he] at hf; cases hf
        obtain ⟨hρ_s, hp_s, hsz_s⟩ := he_sym e he
        cases htb : e.τ.hasBorrows
        · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hp_s
          refine ⟨e.u_pl, e.hv, overrideShrCtx_mem hshrs_nd he, hp_s.hasNoLoanShr, ?_⟩
          simp only [Val.mkSym, htb, Bool.false_eq_true, ↓reduceIte, ValMatchesLLBCShr]
          exact ⟨hρ_s, hp_s, hsz_s⟩
        · simp only [htb, ↓reduceIte] at hp_s
          obtain ⟨hs_s, htop_s, b, hb, hb_σ, hb_τ, hb_hv, hb_real⟩ := hp_s
          refine ⟨e.u_pl, e.hv, overrideShrCtx_mem hshrs_nd he, hs_s.hasNoLoanShr, ?_⟩
          simp only [Val.mkSym, htb, ↓reduceIte, ValMatchesLLBCShr]
          refine ⟨[], hρ_s, ?_, hs_s, ?_, hsz_s⟩
          · dsimp only [S_sym']; rw [← hb_σ, overrideSymCtx_mem hsymBs_nd hb, hb_real]
          · rw [symShrLeaves_eq_nil_of_hasTopRef_false htop_s]; exact .nil
      · change (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = some v_shr at hf
        rw [hfsl_not ℓ hm] at hf
        obtain ⟨u_pl, hv_s, hSℓ, hns, hvm⟩ := hfsl_n ℓ v_shr hf
        refine ⟨u_pl, hv_s, (overrideShrCtx_not_mem hm).trans hSℓ, hns,
          ValMatchesLLBCShr.congr_symCtx (fun σ hc => (hS_sym_old σ (not_freshSym_of_findSharedLoanVal? hf (valContainsSym_of_valContainsSymB hc))).symm)
            (ValMatchesLLBCShr.congr_LS ?_ ?_ hvm)⟩
        · intro ℓ' hc; exact (hLS_old ℓ' (containsLoan_of_findSharedLoanVal? hf (.inr hc))).1.symm
        · intro ℓ' hc; exact (hLS_old ℓ' (containsLoan_of_findSharedLoanVal? hf (.inr hc))).2.symm
    · intro ℓ u_pl hv_s hq0 hSℓ
      dsimp only [S'] at hSℓ
      by_cases hm : ℓ ∈ shrs.map RetShrLeaf.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rw [overrideShrCtx_mem hshrs_nd he] at hSℓ; cases hSℓ
        refine ⟨Val.mkSym e.σ e.τ, hfsl_mem e he, ?_⟩
        rw [← (he_sym e he).1]
        cases htb : e.τ.hasBorrows
        · simp only [Val.mkSym, htb, Bool.false_eq_true, ↓reduceIte]; exact .sym e.σ e.τ
        · simp only [Val.mkSym, htb, ↓reduceIte]; exact .symB e.σ e.τ
      · rw [overrideShrCtx_not_mem hm] at hSℓ
        obtain ⟨w, hf_n, heval⟩ := hagree_n ℓ u_pl hv_s hq0 hSℓ
        refine ⟨w, (hfsl_not ℓ hm).trans hf_n,
          evalVal_congr_findSharedLoanVal? heval (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf_n hb) ?_⟩
        intro ℓ' hbor'
        exact hfsl_not ℓ' fun hm' => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm'
          exact he_fl e he (containsLoan_of_containsBorrowShrRes_state hbor')
    · intro ℓ ℓ_pl hLe
      obtain ⟨hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      have hnot_p : ℓ ∉ pairs.map Prod.fst := by rw [hpairs_fst]; exact hL_ext_not ℓ ℓ_pl hLe
      refine ⟨?_, ?_, ?_⟩
      · rintro (hE | ⟨A, hA, hc⟩)
        · exact hnshr (.inl hE)
        · rcases List.mem_append.mp hA with hA_n | hA_As
          · exact hnshr (.inr ⟨A, hA_n, hc⟩)
          · exact hnot_p (by rw [hpairs_fst]; exact List.mem_append_right _ ((hAs_ls_iff ℓ).mp ⟨A, hA_As, hc⟩))
      · rintro (hE | ⟨A, hA, hc⟩)
        · exact hnmut (.inl hE)
        · rcases List.mem_append.mp hA with hA_n | hA_As
          · exact hnmut (.inr ⟨A, hA_n, hc⟩)
          · exact hnot_p (by rw [hpairs_fst]; exact List.mem_append_left _ (hAs_lm A hA_As ℓ hc))
      · dsimp only [L']; rw [overrideLoanMap_not_mem hnot_p]; exact heqL
    · intro ℓ us hSe
      obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ us hSe
      have hnot : ℓ ∉ shrs.map RetShrLeaf.ℓ_out := fun hm => by
        have hmp : ℓ ∈ pairs.map Prod.fst := by rw [hpairs_fst]; exact List.mem_append_right _ hm
        rw [hq_fr ℓ hmp] at hq_some; cases hq_some
      exact ⟨hq_some, (overrideShrCtx_not_mem hnot).trans hSℓ⟩
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_n.env) fun {id v} hget =>
      (OwnIdEntry.congr_symCtx fun σ hc =>
        (hS_sym_old σ fun hf => hf (.inl ⟨id, v, hget, hc⟩)).symm).trans
        ((OwnIdEntry.congr_loanMap fun ℓ hc => (hLS_old ℓ (.inl ⟨id, v, hget, hc⟩)).1).trans
          (OwnIdEntry.congr_shrCtx fun ℓ hc => (hLS_old ℓ (.inl ⟨id, v, hget, hc⟩)).2))) $$ Henv
  isplitl [Habs_n Habs_As]
  · iapply (OwnAbsList.pushAbsList Ω_n.abs As).mpr
    isplitl [Habs_n]
    · iapply ((OwnAbsList.congr_symCtx fun B hB σ hc => hS_sym_old σ fun hf => hf (.inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, hc, Bool.or_true]⟩)).trans
        ((OwnAbsList.congr_loanMap fun B hB ℓ hc => (hLS_old ℓ (.inr ⟨B, hB, hc⟩)).1).trans
          ((OwnAbsList.congr_shrCtx fun B hB ℓ hc => (hLS_old ℓ (.inr ⟨B, hB, hc⟩)).2).trans
            (OwnAbsList.congr_fracs hreq_old hout_old)))) $$ Habs_n
    · iexact Habs_As
  isplitl [Hraw_half Hpool]
  · iapply (shrTokBag_add (GF := GF) γt L' S' f_half f_pool' ls_pool').mpr
    isplitl [Hraw_half]
    · have hmap_eq : (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) =
          (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2) := by
        rw [List.map_map]
        refine List.map_congr_left fun e he => ?_
        have hL_e : L' e.ℓ_out = e.ℓ_pl :=
          overrideLoanMap_mem hpairs_nd (List.mem_append_right _ (List.mem_map_of_mem (f := fun x : RetShrLeaf => (x.ℓ_out, x.ℓ_pl)) he))
        simp [hL_e]
      irevert Hraw_half; rw [hmap_eq]; iintro Hraw_half
      iapply (shrTokBag_shrFold_iff_rawShrTokBag (GF := GF) (γt := γt) (L := L') (S := S')
        (dedupLoans_nodup _) _ (fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact ⟨mem_dedupLoans.mpr (List.mem_append_right _ (List.mem_map_of_mem he)),
            e.hv, overrideShrCtx_mem hshrs_nd he⟩)).mpr $$ Hraw_half
    · have hpool_not : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∉ pairs.map Prod.fst :=
        fun ℓ hs hm => by rw [(hnone_fr ℓ hm).2.1] at hs; cases hs
      ihave Hpool1 := (shrTokBag_congr_loanMap (GF := GF) (γt := γt) fun ℓ _ hs =>
        (overrideLoanMap_not_mem (hpool_not ℓ hs)).symm) $$ Hpool
      ihave Hpool2 := (shrTokBag_congr_shrCtx (GF := GF) (γt := γt) fun ℓ _ hs =>
        (overrideShrCtx_not_mem fun hm => hpool_not ℓ hs
          (by rw [hpairs_fst]; exact List.mem_append_right _ hm)).symm) $$ Hpool1
      iapply (shrTokBag_relist (GF := GF) (γt := γt) (L := L') (S := S') hls_nd (dedupLoans_nodup _) hcov_p
        fun ℓ hs => mem_dedupLoans.mpr (List.mem_append_left _ (hcov_p ℓ hs))).1 $$ Hpool2
  · rw [show stateValSymBs { env := Ω_n.env, abs := Ω_n.abs ++ As } = stateValSymBs (Ω_n.pushAbsList As) from rfl,
      hsb_state_eq]
    iapply (symRawShrBagOf_append _ _).mpr
    isplitl [Hsb_n]
    · iapply (symRawShrBagOf_congr_symCtx fun σ hm =>
        hS_sym_old σ fun hf => hf (mem_stateValSymBs_imp_containsSym hm)) $$ Hsb_n
    · iexact Hsb_As

private theorem absProjMutInputs_congr_symCtx_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx} :
    ∀ {ps : List AbsProj} {hvs : List DataVal},
      (∀ σ τ R, AbsProj.projLoans σ τ R ∈ ps → S₁ σ = S₀ σ) →
      absProjMutInputs (GF := GF) γt S₀ ps hvs ⊢ absProjMutInputs γt S₁ ps hvs :=
  fun h => absProjMutInputs_congr_symCtx (fun σ τ R hp _ => h σ τ R hp)

private theorem projInput_flatten_containsLoan {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {u_in : List Val} {p_in : List AbsProj},
      ProjInput r kpRegions v τ u_in p_in →
      ∀ {w : Val} {ℓ : Loan}, w ∈ u_in.flatMap Val.flattenProjInput → w.containsLoan ℓ = Bool.true →
        v.containsLoan ℓ = Bool.true
  | _, _, _, _, .ignore _, _, _, hw, _ => by simp at hw
  | _, _, _, _, .pair h₀ h₁, w, ℓ, hw, hc => by
    simp only [List.flatMap_append, List.mem_append] at hw
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact hw.elim (fun h => .inl (projInput_flatten_containsLoan h₀ h hc))
      (fun h => .inr (projInput_flatten_containsLoan h₁ h hc))
  | _, _, _, _, .sumLeft h₀ _ _, w, ℓ, hw, hc => projInput_flatten_containsLoan h₀ hw hc
  | _, _, _, _, .sumRight h₁ _ _, w, ℓ, hw, hc => projInput_flatten_containsLoan h₁ hw hc
  | _, _, _, _, .shared _, w, ℓ, hw, hc => by
    simp only [Val.flattenProjInput, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton] at hw; subst hw; exact hc
  | _, _, _, _, @ProjInput.sharedOpaque _ _ ℓ₀ ρ_b _ _ _ _ _ _, w, ℓ, hw, hc => by
    by_cases hr : r == ρ_b
    · simp only [hr, ↓reduceIte, Val.flattenProjInput, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_singleton] at hw
      subst hw; exact hc
    · simp [hr] at hw
  | _, _, _, _, .«mut» _, w, ℓ, hw, hc => by
    simp only [Val.flattenProjInput, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton] at hw; subst hw
    simp only [Val.containsLoan, Bool.or_false] at hc
    simp [Val.containsLoan, hc]
  | _, _, _, _, @ProjInput.mutKeyPres _ _ ℓ₀ _ _ _ ρ_b _ _ _ _ _ _ _ _, w, ℓ, hw, hc => by
    by_cases hr : r == ρ_b
    · simp only [hr, ↓reduceIte, Val.flattenProjInput, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_singleton] at hw
      subst hw
      simp only [Val.containsLoan, Bool.or_false] at hc
      simp [Val.containsLoan, hc]
    · simp [hr] at hw
  | _, _, _, _, .symProj _ _ _ _ _, w, ℓ, hw, _ => by simp at hw

private theorem projInputs_flatten_containsLoan {r : RegionVar} {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty} {us_in : List Val} {ps_in : List AbsProj},
      ProjInputs r paramKP idx vs τs us_in ps_in →
      ∀ {w : Val} {ℓ : Loan}, w ∈ us_in.flatMap Val.flattenProjInput → w.containsLoan ℓ = Bool.true →
        ∃ v ∈ vs, v.containsLoan ℓ = Bool.true
  | _, _, _, _, _, .nil _, _, _, hw, _ => by cases hw
  | _, _, _, _, _, .cons h₀ htl, w, ℓ, hw, hc => by
    rw [List.flatMap_append, List.mem_append] at hw
    rcases hw with hw₀ | hw₁
    · exact ⟨_, .head _, projInput_flatten_containsLoan h₀ hw₀ hc⟩
    · obtain ⟨v, hv, hvc⟩ := projInputs_flatten_containsLoan htl hw₁ hc
      exact ⟨v, .tail _ hv, hvc⟩

private theorem callSymbolic_abs_entry_facts {Ω_n : LLBCSharp.State} {fd : FunDecl}
    {argVals : List Val} {absIds : List AbsId} {A_in A_out : RegionVar → List Val × List AbsProj}
    {v_out : Val} {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeaf} {shrs : List RetShrLeaf} {syms : List RetSymLeaf}
    {symBs : List RetSymBLeaf}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)} {L : Loan → LLBC.Loan}
    {S_sym : SymCtx}
    (hlen_a : absIds.length = fd.regions.length)
    (hin : ∀ r ∈ fd.regions, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd)
      (A_in r).1 (A_in r).2)
    (hout : ProjOutput Ω_n fd.retTy v_out A_out)
    (hdisj : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false)
    (hb : RetOutBundle fd.retTy v_out A_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (he_reg : ∀ e ∈ shrs, e.ρ ∈ fd.regions)
    (hfa_pi : ∀ r us_in projs_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in projs_in →
      List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
        ((us_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
        (((fd.params.map Prod.snd).zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1 q.2))
    (hfa_kp : ∀ r ps_in_vals projs_in (ps : List (Var × Ty)),
      ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) ps_in_vals projs_in →
      List.Forall₂ (fun kp sl =>
        kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
        match kp.2.2 with
        | none => absProjKeyPresFor? sl.1 projs_in = none
        | some (v_in_l, shr_in) =>
            ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
              S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
        (llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 ps arg_llbcs)
        ((ps_in_vals.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys))
    (hin_bshr : ∀ r us_in ps_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ ℓ, ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hlen_projB : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      (ps_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)
    (hS_sym_in : ∀ r ∈ fd.regions, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ (A_in r).2 →
      overrideSymCtx S_sym symBs σ = S_sym σ) :
    let pairs := (muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))
    let L' := overrideLoanMap L pairs
    let S_sym' := overrideSymCtx S_sym symBs
    let As := (absIds.zip fd.regions).map fun p =>
      RegionAbs.mk p.1 [p.2] ((A_in p.2).1.flatMap Val.flattenProjInput ++ (A_out p.2).1)
        ((A_in p.2).2 ++ (A_out p.2).2) [] []
    (∀ r ∈ fd.regions,
      let A_vals := (A_in r).1.flatMap Val.flattenProjInput ++ (A_out r).1
      let A_projs := (A_in r).2 ++ (A_out r).2
      (A_vals.flatMap activeLoanMutTys).map (fun p => (L' p.1, p.2)) = llbcLoansAt r fd.retTy v_ret_llbc ∧
      (A_vals.flatMap activeBorrowMutTys).map (fun p => (L' p.1, p.2)) =
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) ∧
      List.Forall₂ (fun kp sl =>
        kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
        match kp.2.2 with
        | none => absProjKeyPresFor? sl.1 A_projs = none
        | some (v_in_l, shr_in) =>
            ∃ σ_old r_old, absProjKeyPresFor? sl.1 A_projs = some (σ_old, sl.2) ∧
              S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
        (llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 fd.params arg_llbcs)
        (A_vals.flatMap activeBorrowMutTys) ∧
      (A_projs.filterMap AbsProj.projLoansSlotData?).length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length ∧
      (A_projs.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length ∧
      (∀ ℓ, (shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).isSome =
        Bool.true → A_vals.any (Val.containsLoanShr ℓ) = Bool.true) ∧
      (∀ ℓ, (shrFold (inShrs.filter fun x => x.1 == r) ℓ).isSome = A_vals.any (Val.containsBorrowShrRes ℓ))) ∧
    (∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeaf.ℓ_out) ∧
    (∀ A ∈ As, ∀ ℓ, A.containsLoanMut ℓ = Bool.true → ℓ ∈ muts.map RetMutLeaf.ℓ_out) := by
  intro pairs L' S_sym' As
  have hpairs_nd : (pairs.map Prod.fst).Nodup := by
    rw [show pairs.map Prod.fst = muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out from by
      simp [pairs, List.map_append, List.map_map, Function.comp_def], List.nodup_append]
    refine ⟨hb.muts_out_nodup, hb.shrs_out_nodup, fun _ ha _ hb' heq => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb'
    exact hb.out_mut_shr_disj m hm e he heq
  have hdisj_p : ∀ v ∈ argVals, ∀ ℓ ∈ pairs.map Prod.fst, v.containsLoan ℓ = Bool.false := fun v hv ℓ hℓ => by
    simp only [pairs, List.map_append, List.mem_append, List.mem_map] at hℓ
    rcases hℓ with ⟨_, ⟨m, hm, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · exact hdisj v hv m.ℓ_out ((ProjOutput.containsLoan_abs_iff hout m.ℓ_out).mp
        ⟨m.ρ, .inl ⟨_, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩)
    · exact hdisj v hv e.ℓ_out ((ProjOutput.containsLoan_abs_iff hout e.ℓ_out).mp
        ⟨e.ρ, .inl ⟨_, (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩)
  have hin_no_lm : ∀ r ∈ fd.regions, ((A_in r).1.flatMap Val.flattenProjInput).flatMap activeLoanMutTys = [] :=
    fun r hr => List.flatMap_eq_nil_iff.mpr fun w hw => by
      obtain ⟨w₀, hw₀, hwm⟩ := List.mem_flatMap.mp hw
      rcases ProjInputs.vals_in_abs (hin r hr) w₀ hw₀ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
        (simp only [Val.flattenProjInput, List.mem_singleton] at hwm; subst hwm; rfl)
  have hout_no_bm : ∀ r, (A_out r).1.flatMap activeBorrowMutTys = [] :=
    fun r => List.flatMap_eq_nil_iff.mpr fun w hw => by
      rcases (hb.out_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [activeBorrowMutTys, Val.mkSym]; split <;> rfl
      · rfl
  have hout_no_bs : ∀ r ℓ, (A_out r).1.any (Val.containsBorrowShrRes ℓ) = Bool.false :=
    fun r ℓ => List.any_eq_false.mpr fun w hw => Bool.eq_false_iff.mp (by
      rcases (hb.out_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [Val.containsBorrowShrRes, Val.mkSym]; split <;> rfl
      · rfl)
  have hin_no_ls : ∀ r ∈ fd.regions, ∀ ℓ,
      ((A_in r).1.flatMap Val.flattenProjInput).any (Val.containsLoanShr ℓ) = Bool.false :=
    fun r hr ℓ => List.any_eq_false.mpr fun w hw => Bool.eq_false_iff.mp (by
      obtain ⟨w₀, hw₀, hwm⟩ := List.mem_flatMap.mp hw
      rcases ProjInputs.vals_in_abs (hin r hr) w₀ hw₀ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
        (simp only [Val.flattenProjInput, List.mem_singleton] at hwm; subst hwm; rfl))
  have hin_no_projL : ∀ r ∈ fd.regions, ((A_in r).2.filterMap AbsProj.projLoansSlotData?) = [] :=
    fun r hr => List.filterMap_eq_nil_iff.mpr fun p hp => by
      rcases ProjInputs.projs_in_abs (hin r hr) p hp with ⟨_, _, rfl, _⟩ | ⟨_, _, _, hpeq, _⟩
      · rfl
      · subst hpeq; rfl
  have hout_no_projB : ∀ r, ((A_out r).2.filterMap AbsProj.projBorrowsSlotData?) = [] :=
    fun r => List.filterMap_eq_nil_iff.mpr fun p hp => by
      obtain ⟨_, _, rfl, _⟩ := hb.out_projs_wf r p hp; rfl
  have hout_no_kp : ∀ r ℓ, absProjKeyPresFor? ℓ (A_out r).2 = none := fun r ℓ => by
    apply absProjKeyPresFor?_eq_none_of_noKeyPres
    intro ℓ' σ' τ' hp; obtain ⟨_, _, h, _⟩ := hb.out_projs_wf r _ hp; cases h
  refine ⟨fun r hr => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun ℓ => ⟨?_, ?_⟩, fun A hA ℓ hc => ?_⟩
  · rw [List.flatMap_append, hin_no_lm r hr, List.nil_append, hb.mut_out r, hb.mut_llbc r, List.map_map]
    refine List.map_congr_left fun m hm => ?_
    have hL_m : L' m.ℓ_out = m.ℓ_pl := overrideLoanMap_mem hpairs_nd
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun x : RetMutLeaf => (x.ℓ_out, x.ℓ_pl)) (List.mem_filter.mp hm).1))
    simp [hL_m]
  · rw [List.flatMap_append, hout_no_bm r, List.append_nil]
    have hbm_sub : ∀ sl ∈ ((A_in r).1.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys,
        sl.1 ∉ pairs.map Prod.fst := by
      intro sl hsl hmem
      obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hsl
      have hwc : w.containsLoan sl.1 = Bool.true := by
        obtain ⟨w₀, hw₀, hwm'⟩ := List.mem_flatMap.mp hw
        rcases ProjInputs.vals_in_abs (hin r hr) w₀ hw₀ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩
        · simp only [Val.flattenProjInput, List.mem_singleton] at hwm'; subst hwm'
          simp [activeBorrowMutTys] at hwm
        · simp only [Val.flattenProjInput, List.mem_singleton] at hwm'; subst hwm'
          simp only [activeBorrowMutTys, List.mem_singleton] at hwm
          cases hwm; simp [Val.containsLoan]
      obtain ⟨v, hv, hvc⟩ := projInputs_flatten_containsLoan (hin r hr) hw hwc
      rw [hdisj_p v hv sl.1 hmem] at hvc; cases hvc
    have hll_eq : ((fd.params.map Prod.snd).zip arg_llbcs).flatMap (fun q => llbcLoansAt r q.1 q.2) =
        (fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2 := by
      let rec go_ll : ∀ (ps : List (Var × Ty)) (ls : List LLBC.Val),
          ((ps.map Prod.snd).zip ls).flatMap (fun q => llbcLoansAt r q.1 q.2) =
            (ps.zip ls).flatMap fun q => llbcLoansAt r q.1.2 q.2
        | [], _ => rfl
        | _ :: _, [] => rfl
        | _ :: ps, _ :: ls => by simp [go_ll ps ls]
      exact go_ll fd.params arg_llbcs
    have hfa₀ := hfa_pi r (A_in r).1 (A_in r).2 (hin r hr)
    rw [hll_eq] at hfa₀
    have hfa₁ : List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2)
        (((A_in r).1.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) := by
      generalize ((A_in r).1.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys = xs at hbm_sub hfa₀
      generalize ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) = ys at hfa₀
      revert hbm_sub
      induction hfa₀ with
      | nil => intro _; exact .nil
      | @cons p q xs ys hhd _ ih =>
        intro hnot
        exact .cons ⟨by rw [show L' p.1 = L p.1 from overrideLoanMap_not_mem (hnot p (.head _))]; exact hhd.1, hhd.2⟩
          (ih fun sl hsl => hnot sl (.tail _ hsl))
    exact forall₂_map_eq_of_fst_snd hfa₁
  · rw [List.flatMap_append, hout_no_bm r, List.append_nil]
    have hkp₀ := hfa_kp r (A_in r).1 (A_in r).2 fd.params rfl (hin r hr)
    have hbm_sub : ∀ sl ∈ ((A_in r).1.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys,
        sl.1 ∉ pairs.map Prod.fst := by
      intro sl hsl hmem
      obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hsl
      have hwc : w.containsLoan sl.1 = Bool.true := by
        obtain ⟨w₀, hw₀, hwm'⟩ := List.mem_flatMap.mp hw
        rcases ProjInputs.vals_in_abs (hin r hr) w₀ hw₀ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩
        · simp only [Val.flattenProjInput, List.mem_singleton] at hwm'; subst hwm'
          simp [activeBorrowMutTys] at hwm
        · simp only [Val.flattenProjInput, List.mem_singleton] at hwm'; subst hwm'
          simp only [activeBorrowMutTys, List.mem_singleton] at hwm
          cases hwm; simp [Val.containsLoan]
      obtain ⟨v, hv, hvc⟩ := projInputs_flatten_containsLoan (hin r hr) hw hwc
      rw [hdisj_p v hv sl.1 hmem] at hvc; cases hvc
    let rec go : ∀ {xs : List (LLBC.Loan × Ty × Option (LLBC.Val × ShrList))} {ys : List (Loan × Ty)},
        List.Forall₂ (fun kp sl =>
          kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
          match kp.2.2 with
          | none => absProjKeyPresFor? sl.1 (A_in r).2 = none
          | some (v_in_l, shr_in) =>
              ∃ σ_old r_old, absProjKeyPresFor? sl.1 (A_in r).2 = some (σ_old, sl.2) ∧
                S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
          xs ys →
        (∀ y ∈ ys, y.1 ∉ pairs.map Prod.fst) →
        List.Forall₂ (fun kp sl =>
          kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
          match kp.2.2 with
          | none => absProjKeyPresFor? sl.1 ((A_in r).2 ++ (A_out r).2) = none
          | some (v_in_l, shr_in) =>
              ∃ σ_old r_old, absProjKeyPresFor? sl.1 ((A_in r).2 ++ (A_out r).2) = some (σ_old, sl.2) ∧
                S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
          xs ys
      | [], [], .nil, _ => .nil
      | kp :: kps, sl :: sls, .cons ⟨h1, h2, hm⟩ htl, hsub => by
        refine .cons ⟨h1.trans (overrideLoanMap_not_mem (hsub sl (.head _))).symm, h2, ?_⟩
          (go htl fun y hy => hsub y (.tail _ hy))
        cases hkp2 : kp.2.2 with
        | none =>
          simp only [hkp2] at hm ⊢
          exact absProjKeyPresFor?_append_left.1 hm (hout_no_kp r sl.1)
        | some p_in =>
          simp only [hkp2] at hm ⊢
          obtain ⟨σ_old, r_old, hfor, hS, hlv, hshr⟩ := hm
          have hmem_kp := absProjKeyPresFor?_mem hfor
          exact ⟨σ_old, r_old, absProjKeyPresFor?_append_left.2 _ hfor,
            (hS_sym_in r hr sl.1 σ_old sl.2 hmem_kp).trans hS, hlv, hshr⟩
    exact go hkp₀ hbm_sub
  · rw [List.filterMap_append, hin_no_projL r hr, List.nil_append, hb.projLoans_len r]
  · rw [List.filterMap_append, hout_no_projB r, List.append_nil]
    exact hlen_projB r _ _ fd.params rfl (hin r hr)
  · intro ℓ hs
    obtain ⟨_, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    rw [List.any_append, Bool.or_eq_true]; right
    exact List.any_eq_true.mpr ⟨.loanShr e.ℓ_out (Val.mkSym e.σ e.τ),
      (hb.out_mem r _).mpr (.inl ⟨e, he_m, beq_iff_eq.mp he_r, rfl⟩), by simp [Val.containsLoanShr]⟩
  · intro ℓ
    rw [List.any_append, hout_no_bs r ℓ, Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    rw [shrFold_isSome_iff, hin_bshr r _ _ (hin r hr) ℓ]
    exact ⟨fun ⟨x, hx, hℓ⟩ => ⟨x, (List.mem_filter.mp hx).1, beq_iff_eq.mp (List.mem_filter.mp hx).2, hℓ⟩,
      fun ⟨x, hx, hr', hℓ⟩ => ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hr'⟩, hℓ⟩⟩
  · rintro ⟨A, hA, hc⟩
    obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    simp only [RegionAbs.containsLoanShr, List.any_append, hin_no_ls r (List.of_mem_zip hz).2 ℓ,
      Bool.false_or, List.any_eq_true] at hc
    obtain ⟨w, hw, hwc⟩ := hc
    rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · simp only [Val.containsLoanShr, Val.mkSym_containsLoanShr, Bool.or_false, beq_iff_eq] at hwc
      subst hwc; exact List.mem_map_of_mem he
    · simp [Val.containsLoanShr] at hwc
  · intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, hz⟩ := exists_mem_zip_of_mem_right hlen_a e.ρ (he_reg e he)
    exact ⟨RegionAbs.mk a [e.ρ] ((A_in e.ρ).1.flatMap Val.flattenProjInput ++ (A_out e.ρ).1)
        ((A_in e.ρ).2 ++ (A_out e.ρ).2) [] [],
      List.mem_map_of_mem hz, List.any_eq_true.mpr ⟨.loanShr e.ℓ_out (Val.mkSym e.σ e.τ),
        List.mem_append_right _ ((hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)),
        by simp [Val.containsLoanShr, Val.mkSym_containsLoanShr]⟩⟩
  · obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    have hr := (List.of_mem_zip hz).2
    simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
    obtain ⟨w, hw, hwc⟩ := hc
    rcases List.mem_append.mp hw with hw_in | hw_out
    · obtain ⟨w₀, hw₀, hwm⟩ := List.mem_flatMap.mp hw_in
      rcases ProjInputs.vals_in_abs (hin r hr) w₀ hw₀ with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
        (simp only [Val.flattenProjInput, List.mem_singleton] at hwm; subst hwm; simp [Val.containsLoanMut] at hwc)
    · rcases (hb.out_mem r w).mp hw_out with ⟨_, _, _, rfl⟩ | ⟨m, hm, _, rfl⟩
      · simp [Val.containsLoanMut] at hwc
      · simp only [Val.containsLoanMut, beq_iff_eq] at hwc; subst hwc; exact List.mem_map_of_mem hm

private theorem state_lookup_var_root_call {Ω : LLBCSharp.State} {p : Place} {h : Hole}
    {u : Val} (hr : ResolvePlace Ω .mut p h) (hlook : Ω.lookup h = some u) :
    ∃ v_root, Ω.get? (.var p.rootVar) = some v_root ∧
      v_root.lookup (holeToValHole h) = some u ∧
      (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
  have hf := resolvePlace_owned_hole_facts hr (by decide)
  have hroot_id : Hole.ofRoot h.root = .id (.var p.rootVar) := by rw [hf.1]; rfl
  rw [State.lookup_eq_root_valLookup, hroot_id] at hlook
  cases hget : Ω.get? (.var p.rootVar) with
  | none =>
    have hb : Ω.lookup (.id (.var p.rootVar)) = none := hget
    rw [hb, Option.bind_none] at hlook; cases hlook
  | some v_root =>
    have hb : Ω.lookup (.id (.var p.rootVar)) = some v_root := hget
    rw [hb, Option.bind_some] at hlook
    exact ⟨v_root, rfl, hlook, (toLLBCValHole_insideSharedValue _).trans hf.2⟩

private theorem val_containsSym_expandShrLoans_of_borrowShr {As : List RegionAbs}
    {ℓ : Loan} {τ τ' : Ty} {σ : SymId}
    (hf : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some (Val.mkSym σ τ')) :
    ∀ {v : Val}, valHasBorrowShrWithTy ℓ τ v = Bool.true → (v.expandShrLoans As).containsSym σ = Bool.true
  | .borrowShr ℓ₀ τ₀, h => by
    simp only [valHasBorrowShrWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.expandShrLoans, h.1, hf, Val.mkSym_containsSym]
  | .pair v₀ v₁, h => by
    simp only [valHasBorrowShrWithTy, Bool.or_eq_true, Val.expandShrLoans, Val.containsSym] at h ⊢
    exact h.imp (val_containsSym_expandShrLoans_of_borrowShr hf) (val_containsSym_expandShrLoans_of_borrowShr hf)
  | .left _ _, h | .right _ _, h | .borrowMut _ _, h | .loanShr _ _, h => by
    simp only [valHasBorrowShrWithTy, Val.expandShrLoans, Val.containsSym] at h ⊢
    exact val_containsSym_expandShrLoans_of_borrowShr hf h
  | .lit _, h | .rawPtr _ _ _, h | .sym _ _, h | .symB _ _, h | .bot _, h | .loanMut _ _, h
  | .borrowRes _ _, h | .ignored _, h => by
    simp [valHasBorrowShrWithTy] at h

private theorem projOutput_expandShrLoans_freshSym {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {As : List RegionAbs} {shrs : List RetShrLeaf}
    (hout : ProjOutput Ω τ v_out A_out)
    (hfsl_inv : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = Val.mkSym e.σ e.τ)
    (he_fs : ∀ e ∈ shrs, Ω.FreshSym e.σ) :
    ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω.FreshSym σ := by
  induction hout with
  | symbolic _ hfs =>
    intro σ hc; simp only [Val.expandShrLoans, Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
  | symProj _ _ hfs _ _ =>
    intro σ hc; simp only [Val.expandShrLoans, Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
  | pair _ _ _ ih₀ ih₁ =>
    intro σ hc; simp only [Val.expandShrLoans, Val.containsSym, Bool.or_eq_true] at hc
    exact hc.elim (ih₀ σ) (ih₁ σ)
  | @shared _ _ _ ℓ₀ _ _ _ _ _ =>
    intro σ hc; dsimp only [Val.expandShrLoans] at hc
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => rw [hfs] at hc; simp [Val.containsSym] at hc
    | some w =>
      rw [hfs] at hc; obtain ⟨e, he, _, rfl⟩ := hfsl_inv ℓ₀ w hfs
      rw [Val.mkSym_containsSym, beq_iff_eq] at hc; exact hc ▸ he_fs e he
  | «mut» _ hfs _ =>
    intro σ hc; simp only [Val.expandShrLoans, Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs

private theorem map_fst_zip_eq_of_length_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (_ :: ·) (map_fst_zip_eq_of_length_eq (Nat.succ.inj h))

private theorem callSymbolic_effBackHVs_eq {Eff : LeanDev.ITree.Effect} {Ω_n : LLBCSharp.State}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    {backHVs : List (BackClosure Eff)}
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    (if fd.hasMutSignature then backHVs
     else As.map fun A => fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy)) =
    (if fd.hasMutSignature then backHVs
     else fd.regions.map fun _ => unitBackITree) := by
  cases hm : fd.hasMutSignature
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_params : fd.params.any (fun p => p.2.hasMutBorrows) = Bool.false := by
      simp only [FunDecl.hasMutSignature, Bool.or_eq_false_iff] at hm; exact hm.1.2
    have hnil := callSymbolic_borrowMutTys_eq_nil_of_hasMut_false hinst hnested hm_params
    obtain ⟨absIds, _, _, hlen_a, _, _, _, _, _, _, _, _, _, rfl⟩ := InstSig.abs_spec hinst hnested
    have h1 : ∀ l : List RegionAbs, (∀ A ∈ l, A.borrowMutDataTys = []) →
        (l.map fun A => (fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy) : BackClosure Eff)) =
        List.replicate l.length unitBackITree := by
      intro l hl
      induction l with
      | nil => rfl
      | cons A tl ih =>
        rw [List.map_cons, hl A (.head _), ih (fun B hB => hl B (.tail _ hB)), List.length_cons,
          List.replicate_succ]
        rfl
    have h2 : ∀ rs : List RegionVar, (rs.map fun _ => (unitBackITree : BackClosure Eff)) =
        List.replicate rs.length unitBackITree := by
      intro rs; induction rs with
      | nil => rfl
      | cons _ tl ih => rw [List.map_cons, ih, List.length_cons, List.replicate_succ]
    rw [h1 _ hnil, h2]; simp [hlen_a]
  · simp only [↓reduceIte]

private theorem callSymbolic_L_ext_dom_final {Ω₀ Ω_n Ω_abs : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {fd : FunDecl} {As : List RegionAbs}
    {v_out v_p v_root w_root : Val} {dest : Place} {h : Hole} {u : Unnamed}
    {L_ext : Loan → Option LLBC.Loan}
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hroot : Ω_abs.get? (.var dest.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hv_upd : v_root.update (holeToValHole h) v_out = some w_root)
    (hu_abs : Ω_abs.get? (.unnamed u) = none)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ) :
    ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p).containsLoan ℓ := by
  intro ℓ ℓ_pl hLe
  have hc_abs : Ω_abs.containsLoan ℓ := habs ▸ callSymbolic_containsLoan_abs hargs hinst hnested (hL_ext_dom0 ℓ ℓ_pl hLe)
  rcases hc_abs with ⟨id', val', hg', hval_c⟩ | ⟨A, hA, hAs⟩
  · by_cases hvar : id' = .var dest.rootVar
    · subst hvar; rw [hroot] at hg'; cases hg'
      have hbal := Val.treeSum_update_add (fLoanAny ℓ) hv_look hv_upd
      have hpos := (Val.containsLoan_iff_treeSum_fLoanAny v_root ℓ).mp hval_c
      by_cases hw : 1 ≤ w_root.treeSum (fLoanAny ℓ)
      · exact .inl ⟨.var dest.rootVar, w_root,
          by rw [State.set_ne _ _ (fun hh => by cases hh), State.set_self],
          (Val.containsLoan_iff_treeSum_fLoanAny w_root ℓ).mpr hw⟩
      · exact .inl ⟨.unnamed u, v_p, State.set_self _ _ _,
          (Val.containsLoan_iff_treeSum_fLoanAny v_p ℓ).mpr (by omega)⟩
    · have hne_u : id' ≠ .unnamed u := fun hh => by subst hh; rw [hu_abs] at hg'; cases hg'
      exact .inl ⟨id', val', (state_get?_move_of_ne_ag hne_u hvar).trans hg', hval_c⟩
  · exact .inr ⟨A, hA, hAs⟩

private theorem callSymbolic_final_abs_symWT {Eff : LeanDev.ITree.Effect}
    {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State}
    {As : List RegionAbs} {v_out v_p : Val} {u : Unnamed} {h : Hole}
    {ρ₀ ρ_abs ρ_final : SemEnv Eff} {shrs : List RetShrLeaf}
    (habs : Ω_abs = Ω_n.pushAbsList As) (habs_n_eq : Ω_n.abs = Ω₀.abs)
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω_abs.update h v_out = some Ω')
    (hsymWT₀ : ∀ σ τ, (∃ A ∈ Ω₀.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ₀.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (hρ_abs_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ₀.getVar (.sym σ))
    (hρ_fin_nf : ∀ σ, ¬ Ω_abs.FreshSym σ → ρ_final.getVar (.sym σ) = ρ_abs.getVar (.sym σ))
    (hρ_fin_exp : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true →
      ρ_final.getVar (.sym σ) = ρ_abs.getVar (.sym σ))
    (hAs_new : ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.true →
      ∃ e ∈ shrs, σ = e.σ ∧ τ = e.τ ∧ (v_out.expandShrLoans As).containsSym e.σ = Bool.true)
    (he_sym : ∀ e ∈ shrs, ρ_abs.getVar (.sym e.σ) = some e.hv ∧ DataValHasTy e.hv (eraseTyData e.τ)) :
    ∀ σ τ, (∃ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_final.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
  intro σ τ ⟨A, hA, w, hw, hc⟩
  rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs] at hA
  change A ∈ Ω_n.abs ++ As at hA
  rcases List.mem_append.mp hA with hA_n | hA_As
  · have hcs := valContainsSym_of_valContainsSymWithTy hc
    have hnf_n : ¬ Ω_n.FreshSym σ := fun hf => hf (.inr ⟨A, hA_n, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨w, hw, hcs⟩⟩)
    have hnf_abs : ¬ Ω_abs.FreshSym σ := fun hf => hf (habs ▸ .inr ⟨A, List.mem_append_left _ hA_n, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨w, hw, hcs⟩⟩)
    rw [hρ_fin_nf σ hnf_abs, hρ_abs_nf σ hnf_n]
    exact hsymWT₀ σ τ ⟨A, habs_n_eq ▸ hA_n, w, hw, hc⟩
  · obtain ⟨e, he, rfl, rfl, hexp⟩ := hAs_new A hA_As w hw σ τ hc
    obtain ⟨hρ_e, hty_e⟩ := he_sym e he
    exact ⟨e.hv, (hρ_fin_exp e.σ hexp).trans hρ_e, hty_e⟩

private theorem mem_zip_map_abs_of_mem_zip3 {Eff : LeanDev.ITree.Effect}
    {A_in A_out : RegionVar → List Val × List AbsProj} :
    ∀ {ids : List AbsId} {rs : List RegionVar} {vbs : List (BackClosure Eff)}
      {q : AbsId × RegionVar × BackClosure Eff},
      q ∈ ids.zip (rs.zip vbs) →
      (RegionAbs.mk q.1 [q.2.1] ((A_in q.2.1).1.flatMap Val.flattenProjInput ++ (A_out q.2.1).1)
        ((A_in q.2.1).2 ++ (A_out q.2.1).2) [] [], q.2.2) ∈
        ((ids.zip rs).map fun p =>
          RegionAbs.mk p.1 [p.2] ((A_in p.2).1.flatMap Val.flattenProjInput ++ (A_out p.2).1)
            ((A_in p.2).2 ++ (A_out p.2).2) [] []).zip vbs
  | _ :: _, _ :: _, _ :: _, _, .head _ => .head _
  | _ :: _, _ :: _, _ :: _, _, .tail _ h => .tail _ (mem_zip_map_abs_of_mem_zip3 h)

private theorem pw_evalArgs_proj_props {m : SymMode} :
    ∀ {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand} {vs : List Val},
      EvalArgs m Ω₀ args vs Ω_n →
      Ω_n.abs = Ω₀.abs ∧
      (∀ σ, (σ ∈ stateValSymBs Ω_n → σ ∈ stateValSymBs Ω₀) ∧
        (σ ∈ vs.flatMap valAllSymBs → σ ∈ stateValSymBs Ω₀)) ∧
      (∀ σ τ, (stateContainsAnySymWithTy Ω_n σ τ →
          stateContainsAnySymWithTy Ω₀ σ τ ∨
            ∀ A ∈ Ω₀.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs) ∧
        (vs.any (fun v => valContainsAnySymWithTy v σ τ) = Bool.true →
          stateContainsAnySymWithTy Ω₀ σ τ ∨
            ∀ A ∈ Ω₀.abs, ∀ ℓ τ', AbsProj.keyPres ℓ σ τ' ∉ A.projs)) ∧
      (∀ σ τ, (stateContainsSymBWithTy Ω_n σ τ ∨
        vs.any (fun v => valContainsSymBWithTy v σ τ) = Bool.true) ↔ stateContainsSymBWithTy Ω₀ σ τ)
  | Ω, _, _, _, .nil _ => ⟨rfl, fun _ => ⟨id, by simp⟩,
      fun _ _ => ⟨.inl, fun h => by simp at h⟩, fun _ _ => by simp⟩
  | Ω₀, Ω_n, _, _, .cons hop hrest => by
    obtain ⟨habs₁, hsb₁, hany₁, hiff₁⟩ := pw_evalOp_proj_props hop
    obtain ⟨habs₂, hsb₂, hany₂, hiff₂⟩ := pw_evalArgs_proj_props hrest
    refine ⟨habs₂.trans habs₁, fun σ => ⟨fun hm => (hsb₁ σ).1 ((hsb₂ σ).1 hm), fun hm => ?_⟩,
      fun σ τ => ⟨fun hm => ?_, fun ht => ?_⟩, fun σ τ => ?_⟩
    · simp only [List.flatMap_cons, List.mem_append] at hm
      exact hm.elim (hsb₁ σ).2 (fun hm' => (hsb₁ σ).1 ((hsb₂ σ).2 hm'))
    · rcases (hany₂ σ τ).1 hm with h' | hkp
      · exact (hany₁ σ τ).1 h'
      · exact .inr (habs₁ ▸ hkp)
    · simp only [List.any_cons, Bool.or_eq_true] at ht
      rcases ht with ht₀ | htl
      · exact (hany₁ σ τ).2 ht₀
      · rcases (hany₂ σ τ).2 htl with h' | hkp
        · exact (hany₁ σ τ).1 h'
        · exact .inr (habs₁ ▸ hkp)
    · simp only [List.any_cons, Bool.or_eq_true]
      rw [← hiff₁ σ τ, ← hiff₂ σ τ]
      simp only [or_assoc, or_comm]

private theorem instSig_proj_checks {Ω : LLBCSharp.State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {paramKP : List (Nat × List RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy paramKP As v_out)
    (hnested : nestedInnerRegionsOf regions paramTys retTy = []) :
    ∃ (absIds : List AbsId) (A_in A_out : RegionVar → List Val × List AbsProj),
      absIds.length = regions.length ∧
      absIds.Nodup ∧
      (∀ id ∈ absIds, Ω.FreshAbsId id) ∧
      WellTypedArgs Ω regions paramKP 0 argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputs ρ paramKP 0 argVals paramTys (A_in ρ).1 (A_in ρ).2) ∧
      ProjOutput Ω retTy v_out A_out ∧
      (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr)) ∧
      (∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) ∧
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      opaqueSharedRetOk argVals paramTys retTy = Bool.true ∧
      InstSig.keyPresOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      As = (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := (A_in ρ).2 ++ (A_out ρ).2 }) := by
  cases hinst with
  | @mk A_in A_out absIds _ hlen hnd hf hwt hin hout hshr hdisj hpart hopq hkp =>
    exact ⟨absIds, A_in, A_out, hlen, hnd, hf, hwt, hin, hout, hshr, hdisj, hpart, hopq, hkp, rfl⟩
  | @mkNested _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact False.elim (hne hnested)

private theorem list_flatMap_congr_left {α β : Type _} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (.head _),
      list_flatMap_congr_left fun y hy => h y (.tail _ hy)]

private theorem exists_mem_of_flatMap_ne_nil {α β : Type _} {f : α → List β} :
    ∀ {xs : List α}, xs.flatMap f ≠ [] → ∃ x ∈ xs, f x ≠ []
  | [], h => absurd rfl h
  | x :: xs, h => by
    by_cases hx : f x = []
    · simp only [List.flatMap_cons, hx, List.nil_append] at h
      obtain ⟨y, hy, hne⟩ := exists_mem_of_flatMap_ne_nil h
      exact ⟨y, .tail _ hy, hne⟩
    · exact ⟨x, .head _, hx⟩

private theorem flatMap_flattenProjInput_eq_of_mem :
    ∀ {xs : List Val}, (∀ w ∈ xs, w.flattenProjInput = [w]) → xs.flatMap Val.flattenProjInput = xs
  | [], _ => rfl
  | w :: ws, h => by
    rw [List.flatMap_cons, h w (.head _), List.singleton_append,
      flatMap_flattenProjInput_eq_of_mem fun u hu => h u (.tail _ hu)]

private theorem exists_mem_of_sum_map_pos {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, 0 < (xs.map f).sum → ∃ x ∈ xs, 0 < f x
  | [], h => by simp at h
  | x :: xs, h => by
    rw [List.map_cons, List.sum_cons] at h
    by_cases hx : 0 < f x
    · exact ⟨x, .head _, hx⟩
    · have hxs : 0 < (xs.map f).sum := by omega
      obtain ⟨y, hy, hfy⟩ := exists_mem_of_sum_map_pos hxs
      exact ⟨y, .tail _ hy, hfy⟩

private theorem eqUpToRegions_noRefInRef {τ₀ τ₁ : Ty} (h : EqUpToRegions τ₀ τ₁) :
    τ₀.noRefInRef = τ₁.noRefInRef := by
  induction h with
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [Ty.noRefInRef, ih₀, ih₁]
  | @ref _ _ a b hab ih =>
    have ht : a.hasTopRef = b.hasTopRef := by
      rw [← tyHasTopRef_eq, ← tyHasTopRef_eq]
      clear ih
      induction hab <;> simp_all [tyHasTopRef]
    simp [Ty.noRefInRef, ht, ih]
  | refMut _ => simp [Ty.noRefInRef, *]
  | unsafeCell _ => simp [Ty.noRefInRef, *]
  | bool | int | unit | rawPtr _ | adt _ => rfl

private theorem tyRefRegionsMatch_refl (R : List RegionVar) (τ : Ty) : tyRefRegionsMatch R τ τ := by
  induction τ <;> simp [tyRefRegionsMatch, *]

private theorem projInput_projs_mem_valAllSymBs {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput r kpRegions v τ vals projs →
      ∀ p ∈ projs, p.symId ∈ valAllSymBs v
  | _, _, _, _, .ignore _, _, hp => by cases hp
  | _, _, _, _, .pair h₀ h₁, p, hp => by
    simp only [valAllSymBs, List.mem_append]
    exact (List.mem_append.mp hp).imp (projInput_projs_mem_valAllSymBs h₀ p)
      (projInput_projs_mem_valAllSymBs h₁ p)
  | _, _, _, _, .sumLeft h₀ _ _, p, hp => projInput_projs_mem_valAllSymBs h₀ p hp
  | _, _, _, _, .sumRight h₀ _ _, p, hp => projInput_projs_mem_valAllSymBs h₀ p hp
  | _, _, _, _, .shared _, _, hp => by cases hp
  | _, _, _, _, .sharedOpaque _ _ _ _, _, hp => by cases hp
  | _, _, _, _, .«mut» _, _, hp => by cases hp
  | _, _, _, _, .mutKeyPres _ _ _ _ _ _ _ _, p, hp => by
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; simp [valAllSymBs, AbsProj.symId]
    · cases hp
  | _, _, _, _, .symProj _ _ _ _ _, p, hp => by
    simp only [List.mem_singleton] at hp; subst hp; simp [valAllSymBs, AbsProj.symId]

private theorem projInputs_projs_mem_valAllSymBs {r : RegionVar} {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj},
      ProjInputs r paramKP idx vs τs vals projs →
      ∀ p ∈ projs, p.symId ∈ vs.flatMap valAllSymBs
  | _, _, _, _, _, .nil _, _, hp => by cases hp
  | _, _, _, _, _, .cons h₀ h₁, p, hp => by
    simp only [List.flatMap_cons, List.mem_append]
    exact (List.mem_append.mp hp).imp (projInput_projs_mem_valAllSymBs h₀ p)
      (projInputs_projs_mem_valAllSymBs h₁ p)

private theorem projInput_projBorrows_count_le {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {u_in : List Val} {p_in : List AbsProj},
      ProjInput r kpRegions v τ u_in p_in →
      ∀ σ, (p_in.filterMap AbsProj.projBorrowsSlotData?).countP (fun s => s.1 == SlotKey.symProj σ [r]) ≤
        (valAllSymBs v).count σ
  | _, _, _, _, .ignore _, _ => by simp
  | _, _, _, _, .pair hp₀ hp₁, σ => by
    simp only [List.filterMap_append, List.countP_append, valAllSymBs, List.count_append]
    exact Nat.add_le_add (projInput_projBorrows_count_le hp₀ σ) (projInput_projBorrows_count_le hp₁ σ)
  | _, _, _, _, .sumLeft hp₀ _ _, σ => projInput_projBorrows_count_le hp₀ σ
  | _, _, _, _, .sumRight hp₁ _ _, σ => projInput_projBorrows_count_le hp₁ σ
  | _, _, _, _, .shared _, _ => by simp
  | _, _, _, _, .sharedOpaque _ _ _ _, _ => by simp
  | _, _, _, _, .«mut» _, _ => by simp
  | _, _, _, _, @ProjInput.mutKeyPres _ _ ℓ₀ σ₀ _ τ_in ρ_b _ _ _ _ _ _ _ _, _ => by
    by_cases hrr : (r == ρ_b) = Bool.true
    · simp only [hrr, ↓reduceIte]
      rw [show List.filterMap AbsProj.projBorrowsSlotData? [AbsProj.keyPres ℓ₀ σ₀ τ_in] = [] from rfl]
      simp
    · simp [hrr]
  | _, _, _, _, @ProjInput.symProj _ _ σ₀ _ τ₀ _ _ _ _ _, σ => by
    by_cases hs : σ = σ₀
    · subst hs; simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?, List.filterMap_nil,
        valAllSymBs, List.count_cons_self]
      cases giveBackDataTy? [r] τ₀ <;> simp
    · simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?, List.filterMap_nil, valAllSymBs]
      rw [List.count_cons_of_ne (Ne.symm hs)]
      cases giveBackDataTy? [r] τ₀
      · simp
      · simp [Ne.symm hs]

private theorem projInput_projs_eq_nil_of_hasBorrows_false {r : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {u_in : List Val} {p_in : List AbsProj},
      ProjInput r kpRegions v τ u_in p_in → τ.hasBorrows = Bool.false → p_in = []
  | _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, .pair hp₀ hp₁, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    rw [projInput_projs_eq_nil_of_hasBorrows_false hp₀ hb.1,
        projInput_projs_eq_nil_of_hasBorrows_false hp₁ hb.2]; rfl
  | _, _, _, _, .sumLeft hp₀ _ _, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact projInput_projs_eq_nil_of_hasBorrows_false hp₀ hb.1
  | _, _, _, _, .sumRight hp₁ _ _, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact projInput_projs_eq_nil_of_hasBorrows_false hp₁ hb.2
  | _, _, _, _, .shared _, _ => rfl
  | _, _, _, _, .sharedOpaque _ _ hbor _, hb => by simp [Ty.hasBorrows] at hb
  | _, _, _, _, .«mut» _, _ => rfl
  | _, _, _, _, .mutKeyPres _ _ _ _ _ _ _ _, hb => by simp [Ty.hasBorrows] at hb
  | _, _, _, _, @ProjInput.symProj _ _ _ _ τ₀ _ _ _ _ _, hb => by
    have hcr := ‹τ₀.containsRegion r = Bool.true›
    rw [Ty.containsRegion_false_of_hasBorrows_false r hb] at hcr; cases hcr

private theorem projInput_keyPres_facts {Ω : LLBCSharp.State} {regions kpRegions : List RegionVar}
    {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {u_in : List Val} {p_in : List AbsProj},
      ProjInput r kpRegions v τ u_in p_in →
      WellTypedArg Ω regions kpRegions v τ →
      ∀ ℓ σ τ_kp, AbsProj.keyPres ℓ σ τ_kp ∈ p_in →
        ∃ τ_sv, valContainsSymBWithTy v σ τ_sv = Bool.true ∧
          EqUpToRegions τ_sv τ_kp ∧ Ty.eqRefRegions τ_sv τ_kp = Bool.true
  | _, _, _, _, .ignore _, _, _, _, _, hk => by cases hk
  | _, _, _, _, .shared _, _, _, _, _, hk => by cases hk
  | _, _, _, _, .sharedOpaque _ _ _ _, _, _, _, _, hk => by cases hk
  | _, _, _, _, .«mut» _, _, _, _, _, hk => by cases hk
  | _, _, _, _, .symProj _ _ _ _ _, _, _, _, _, hk => by
    simp only [List.mem_singleton] at hk; cases hk
  | _, _, _, _, .pair hp₀ hp₁, hwt, ℓ, σ, τ_kp, hk => by
    cases hwt with
    | symbolic hnb _ _ _ =>
      rw [projInput_projs_eq_nil_of_hasBorrows_false hp₀ (Bool.or_eq_false_iff.mp hnb).1,
          projInput_projs_eq_nil_of_hasBorrows_false hp₁ (Bool.or_eq_false_iff.mp hnb).2] at hk
      cases hk
    | pair h₀ h₁ =>
      rcases List.mem_append.mp hk with h | h
      · obtain ⟨τ_sv, hcb, heq, href⟩ := projInput_keyPres_facts hp₀ h₀ ℓ σ τ_kp h
        exact ⟨τ_sv, by simp [valContainsSymBWithTy, hcb], heq, href⟩
      · obtain ⟨τ_sv, hcb, heq, href⟩ := projInput_keyPres_facts hp₁ h₁ ℓ σ τ_kp h
        exact ⟨τ_sv, by simp [valContainsSymBWithTy, hcb], heq, href⟩
  | _, _, _, _, .sumLeft hp₀ _ _, hwt, ℓ, σ, τ_kp, hk => by
    cases hwt with
    | symbolic hnb _ _ _ =>
      rw [projInput_projs_eq_nil_of_hasBorrows_false hp₀ (Bool.or_eq_false_iff.mp hnb).1] at hk
      cases hk
    | sumLeft h₀ _ => exact projInput_keyPres_facts hp₀ h₀ ℓ σ τ_kp hk
  | _, _, _, _, .sumRight hp₁ _ _, hwt, ℓ, σ, τ_kp, hk => by
    cases hwt with
    | symbolic hnb _ _ _ =>
      rw [projInput_projs_eq_nil_of_hasBorrows_false hp₁ (Bool.or_eq_false_iff.mp hnb).2] at hk
      cases hk
    | sumRight h₁ _ => exact projInput_keyPres_facts hp₁ h₁ ℓ σ τ_kp hk
  | _, _, _, _, @ProjInput.mutKeyPres _ _ ℓ₀ σ_old τ_sv τ_in ρ_b _ _ _ _ _ _ _ _, hwt, ℓ, σ, τ_kp, hk => by
    cases hwt with
    | symbolic hnb _ _ _ => simp [Ty.hasBorrows] at hnb
    | «mut» _ _ hp _ _ => cases hp
    | mutKeyPres _ _ _ _ _ _ heq href _ _ _ =>
      by_cases hrb : (r == ρ_b) = Bool.true
      · simp only [hrb, ↓reduceIte, List.mem_singleton] at hk; cases hk
        exact ⟨τ_sv, by simp [valContainsSymBWithTy], heq, href⟩
      · simp [hrb] at hk

private theorem projInput_projs_facts {Ω : LLBCSharp.State} {regions kpRegions : List RegionVar}
    {r : RegionVar} {v : Val} {τ : Ty} {u_in : List Val} {p_in : List AbsProj}
    (hwt : WellTypedArg Ω regions kpRegions v τ) (hpi : ProjInput r kpRegions v τ u_in p_in) :
    (∀ p ∈ p_in, p.symId ∈ valAllSymBs v) ∧
    (∀ σ, (p_in.filterMap AbsProj.projBorrowsSlotData?).countP (fun s => s.1 == SlotKey.symProj σ [r]) ≤
      (valAllSymBs v).count σ) ∧
    (∀ ℓ σ τ_kp, AbsProj.keyPres ℓ σ τ_kp ∈ p_in →
      ∃ τ_sv, valContainsSymBWithTy v σ τ_sv = Bool.true ∧
        EqUpToRegions τ_sv τ_kp ∧ Ty.eqRefRegions τ_sv τ_kp = Bool.true) :=
  ⟨projInput_projs_mem_valAllSymBs hpi, projInput_projBorrows_count_le hpi,
    projInput_keyPres_facts hpi hwt⟩

private theorem projInputs_projs_facts {Ω : LLBCSharp.State} {regions : List RegionVar}
    {paramKP : List (Nat × List RegionVar)} {r : RegionVar} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty} {us_in : List Val} {ps_in : List AbsProj},
      WellTypedArgs Ω regions paramKP idx vs τs →
      ProjInputs r paramKP idx vs τs us_in ps_in →
      (∀ p ∈ ps_in, p.symId ∈ vs.flatMap valAllSymBs) ∧
      (∀ σ, (ps_in.filterMap AbsProj.projBorrowsSlotData?).countP (fun s => s.1 == SlotKey.symProj σ [r]) ≤
        (vs.flatMap valAllSymBs).count σ) ∧
      (∀ ℓ σ τ_kp, AbsProj.keyPres ℓ σ τ_kp ∈ ps_in →
        ∃ τ_sv, vs.any (fun v => valContainsSymBWithTy v σ τ_sv) = Bool.true ∧
          EqUpToRegions τ_sv τ_kp ∧ Ty.eqRefRegions τ_sv τ_kp = Bool.true)
  | _, _, _, _, _, .nil _, .nil _ => ⟨by nofun, fun _ => by simp, by nofun⟩
  | _, _, _, _, _, .cons h₀ htl, .cons hp₀ hpt => by
    obtain ⟨hs₀, hc₀, hk₀⟩ := projInput_projs_facts h₀ hp₀
    obtain ⟨hs₁, hc₁, hk₁⟩ := projInputs_projs_facts htl hpt
    refine ⟨fun p hp => ?_, fun σ => ?_, fun ℓ σ τ_kp hk => ?_⟩
    · rcases List.mem_append.mp hp with h | h
      · exact List.mem_append_left _ (hs₀ p h)
      · exact List.mem_append_right _ (hs₁ p h)
    · simp only [List.filterMap_append, List.countP_append, List.flatMap_cons, List.count_append]
      exact Nat.add_le_add (hc₀ σ) (hc₁ σ)
    · rcases List.mem_append.mp hk with h | h
      · obtain ⟨τ_sv, hcb, heq, href⟩ := hk₀ ℓ σ τ_kp h
        exact ⟨τ_sv, by simp [hcb], heq, href⟩
      · obtain ⟨τ_sv, hcb, heq, href⟩ := hk₁ ℓ σ τ_kp h
        exact ⟨τ_sv, by simp [hcb], heq, href⟩

private theorem projOutput_symB_projLoans_props {Ω : LLBCSharp.State} {regions : List RegionVar}
    (hnodupR : regions.Nodup) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v_out A_out →
      (∀ r ∈ τ.allRegions, r ∈ regions) →
      (∀ σ τ', valContainsSymBWithTy v_out σ τ' = Bool.true →
        Ω.FreshSym σ ∧ tyNoRefInRef τ' = Bool.true ∧
        ∀ r τ'' R, AbsProj.projLoans σ τ'' R ∈ (A_out r).2 → τ'' = τ') ∧
      (∀ r w σ τ', w ∈ (A_out r).1 → valContainsSymBWithTy w σ τ' = Bool.true →
        Ω.FreshSym σ ∧ tyNoRefInRef τ' = Bool.true ∧
        ∀ r' τ'' R, AbsProj.projLoans σ τ'' R ∉ (A_out r').2) ∧
      (∀ r p, p ∈ (A_out r).2 → ∃ σ τ', p = .projLoans σ τ' [r] ∧ Ω.FreshSym σ ∧
        (valContainsSymBWithTy v_out σ τ' = Bool.true)) ∧
      (∀ r, ((A_out r).2.filterMap AbsProj.projLoansSlotData?).Nodup) ∧
      (∀ σ, (regions.flatMap fun r =>
        ((A_out r).2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Nodup)
  | _, _, _, .symbolic _ _, _ =>
    ⟨fun _ _ h => by simp [valContainsSymBWithTy] at h,
      (fun _ _ _ _ hw => by cases hw),
      (fun _ _ hp => by cases hp),
      fun _ => List.nodup_nil, fun _ => by
        rw [show (regions.flatMap fun r => ((fun _ => ([], [])) r).2.filter _ |>.flatMap _) = [] from
          List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]
        exact List.nodup_nil⟩
  | _, _, _, .«mut» _ _ _, _ =>
    ⟨fun _ _ h => by simp [valContainsSymBWithTy] at h,
      (fun r w _ _ hw hc => by simp only at hw; split at hw <;> simp at hw; subst hw; cases hc),
      (fun _ _ hp => by simp at hp),
      fun _ => by dsimp only; exact List.nodup_nil, fun _ => by
        rw [show (regions.flatMap fun r => ((fun ρ' => (if ρ' == _ then [_] else [], [])) r).2.filter _ |>.flatMap _) = [] from
          List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]
        exact List.nodup_nil⟩
  | _, _, _, @ProjOutput.shared _ ρ₀ τ₀ σ₀ ℓ_out _ hfs _ hnoRef _, _ => by
    have hnr : tyNoRefInRef τ₀ = Bool.true := by rw [tyNoRefInRef_eq]; exact hnoRef
    refine ⟨fun _ _ h => by simp [valContainsSymBWithTy] at h,
      fun r w σ τ' hw hc => ?_,
      (fun _ _ hp => by simp at hp),
      fun _ => by dsimp only; exact List.nodup_nil,
      fun _ => by
        dsimp only; simp only [List.filter_nil, List.flatMap_nil]
        rw [List.flatMap_eq_nil_iff.mpr fun _ _ => rfl]; exact List.nodup_nil⟩
    by_cases hr : (r == ρ₀) = Bool.true
    · simp only [hr, ↓reduceIte, List.mem_singleton] at hw; subst hw
      cases htb : τ₀.hasBorrows
      · simp [Val.mkSym, htb, valContainsSymBWithTy] at hc
      · simp only [Val.mkSym, htb, ↓reduceIte, valContainsSymBWithTy] at hc
        cases hs : (σ₀ == σ) <;> cases ht : (τ₀ == τ') <;> simp_all
    · simp [hr] at hw
  | _, _, _, @ProjOutput.symProj _ τ₀ σ₀ _ _ hfs _ hnoRef, hregs => by
    have hnr : tyNoRefInRef τ₀ = Bool.true := by rw [tyNoRefInRef_eq]; exact hnoRef
    refine ⟨fun σ τ' hc => ?_, fun r w _ _ hw => by simp only at hw; split at hw <;> simp at hw,
      fun r p hp => ?_, fun r => ?_, fun σ => ?_⟩
    · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      refine ⟨hfs, hnr, fun r τ'' R hp => ?_⟩
      by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte, List.mem_singleton] at hp; cases hp; rfl
      · simp [hcr] at hp
    · by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte, List.mem_singleton] at hp; subst hp
        exact ⟨σ₀, τ₀, rfl, hfs, by simp [valContainsSymBWithTy]⟩
      · simp [hcr] at hp
    · by_cases hcr : τ₀.containsRegion r = Bool.true
      · simp only [hcr, ↓reduceIte, List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?]
        cases giveBackDataTy? [r] τ₀ <;> simp
      · simp [hcr]
    · by_cases hs : σ = σ₀
      · subst hs
        have hsub : (regions.flatMap fun r =>
            ((if τ₀.containsRegion r = Bool.true then [AbsProj.projLoans σ τ₀ [r]] else []).filter
              fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Sublist regions := by
          clear hregs hnr hfs
          induction regions with
          | nil => simp
          | cons r rs ih =>
            rw [List.nodup_cons] at hnodupR
            rw [List.flatMap_cons]
            by_cases hcr : τ₀.containsRegion r = Bool.true
            · simp only [hcr, ↓reduceIte, List.filter_cons, AbsProj.isProjLoans, AbsProj.symId,
                beq_self_eq_true, Bool.and_self, List.filter_nil, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, AbsProj.regions, List.singleton_append]
              exact .cons_cons r (ih hnodupR.2)
            · simp only [hcr, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_nil,
                List.nil_append]
              exact .cons r (ih hnodupR.2)
        have hsub' := hnodupR.sublist hsub
        have heq_f : (regions.flatMap fun r =>
            ((if τ₀.containsRegion r = Bool.true then (([] : List Val), [AbsProj.projLoans σ τ₀ [r]]) else ([], [])).2.filter
              fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
            (regions.flatMap fun r =>
            ((if τ₀.containsRegion r = Bool.true then [AbsProj.projLoans σ τ₀ [r]] else []).filter
              fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) :=
          list_flatMap_congr_left fun r _ => by by_cases hcr : τ₀.containsRegion r = Bool.true <;> simp [hcr]
        rw [heq_f]; exact hsub'
      · have heq : (regions.flatMap fun r =>
            ((if τ₀.containsRegion r = Bool.true then (([] : List Val), [AbsProj.projLoans σ₀ τ₀ [r]]) else ([], [])).2.filter
              fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) = [] := by
          refine List.flatMap_eq_nil_iff.mpr fun r _ => ?_
          by_cases hcr : τ₀.containsRegion r = Bool.true
          · simp [hcr, AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs)]
          · simp [hcr]
        rw [heq]; exact List.nodup_nil
  | _, _, _, @ProjOutput.pair _ _ _ v₀ v₁ A₀ A₁ h₀ h₁ hdisj, hregs => by
    obtain ⟨hv₀, ha₀, hp₀, hnd₀, hr₀⟩ := projOutput_symB_projLoans_props hnodupR h₀
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
    obtain ⟨hv₁, ha₁, hp₁, hnd₁, hr₁⟩ := projOutput_symB_projLoans_props hnodupR h₁
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
    refine ⟨fun σ τ' hc => ?_, fun r w σ τ' hw hc => ?_, fun r p hp => ?_, fun r => ?_, fun σ => ?_⟩
    · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
      rcases hc with hc₀ | hc₁
      · obtain ⟨hfs, hnr, hpl⟩ := hv₀ σ τ' hc₀
        refine ⟨hfs, hnr, fun r τ'' R hp => ?_⟩
        rcases List.mem_append.mp hp with h | h
        · exact hpl r τ'' R h
        · obtain ⟨_, _, hp_eq, _⟩ := hp₁ r _ h
          have hd := hdisj.1 σ (.inl (valContainsSym_of_valContainsSymB (valContainsSymB_of_valContainsSymBWithTy hc₀)))
          exfalso; exact hd.2 ⟨r, .inr ⟨_, h, by simp [AbsProj.containsSym]⟩⟩
      · obtain ⟨hfs, hnr, hpl⟩ := hv₁ σ τ' hc₁
        refine ⟨hfs, hnr, fun r τ'' R hp => ?_⟩
        rcases List.mem_append.mp hp with h | h
        · obtain ⟨_, _, hp_eq, _⟩ := hp₀ r _ h
          have hd := hdisj.1 σ (.inr ⟨r, .inr ⟨_, h, by simp [AbsProj.containsSym]⟩⟩)
          exfalso; have := hd.1; simp [valContainsSym_of_valContainsSymB (valContainsSymB_of_valContainsSymBWithTy hc₁)] at this
        · exact hpl r τ'' R h
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · obtain ⟨hfs, hnr, hpl⟩ := ha₀ r w σ τ' hw₀ hc
        refine ⟨hfs, hnr, fun r' τ'' R hp => ?_⟩
        rcases List.mem_append.mp hp with h | h
        · exact hpl r' τ'' R h
        · obtain ⟨_, _, hp_eq, _⟩ := hp₁ r' _ h
          have hd := hdisj.1 σ (.inr ⟨r, .inl ⟨w, hw₀, valContainsSym_of_valContainsSymB (valContainsSymB_of_valContainsSymBWithTy hc)⟩⟩)
          exact hd.2 ⟨r', .inr ⟨_, h, by simp [AbsProj.containsSym]⟩⟩
      · obtain ⟨hfs, hnr, hpl⟩ := ha₁ r w σ τ' hw₁ hc
        refine ⟨hfs, hnr, fun r' τ'' R hp => ?_⟩
        rcases List.mem_append.mp hp with h | h
        · obtain ⟨_, _, hp_eq, _⟩ := hp₀ r' _ h
          have hd := hdisj.1 σ (.inr ⟨r', .inr ⟨_, h, by simp [AbsProj.containsSym]⟩⟩)
          exact hd.2 ⟨r, .inl ⟨w, hw₁, valContainsSym_of_valContainsSymB (valContainsSymB_of_valContainsSymBWithTy hc)⟩⟩
        · exact hpl r' τ'' R h
    · rcases List.mem_append.mp hp with h | h
      · obtain ⟨σ, τ', hp_eq, hfs, hc₀⟩ := hp₀ r p h
        exact ⟨σ, τ', hp_eq, hfs, by simp [valContainsSymBWithTy, hc₀]⟩
      · obtain ⟨σ, τ', hp_eq, hfs, hc₁⟩ := hp₁ r p h
        exact ⟨σ, τ', hp_eq, hfs, by simp [valContainsSymBWithTy, hc₁]⟩
    · rw [List.filterMap_append, List.nodup_append]
      refine ⟨hnd₀ r, hnd₁ r, fun x hx y hy heq => ?_⟩
      obtain ⟨p₀, hp₀_m, hp₀_d⟩ := List.mem_filterMap.mp hx
      obtain ⟨p₁, hp₁_m, hp₁_d⟩ := List.mem_filterMap.mp hy
      obtain ⟨σ₀, τ₀', hp₀_eq, _⟩ := hp₀ r p₀ hp₀_m
      obtain ⟨σ₁, τ₁', hp₁_eq, _⟩ := hp₁ r p₁ hp₁_m
      subst hp₀_eq hp₁_eq
      simp only [AbsProj.projLoansSlotData?] at hp₀_d hp₁_d
      obtain ⟨d₀, _, rfl⟩ := Option.map_eq_some_iff.mp hp₀_d
      obtain ⟨d₁, _, rfl⟩ := Option.map_eq_some_iff.mp hp₁_d
      cases heq
      have hd := hdisj.1 σ₀ (.inr ⟨r, .inr ⟨_, hp₀_m, by simp [AbsProj.containsSym]⟩⟩)
      exact hd.2 ⟨r, .inr ⟨_, hp₁_m, by simp [AbsProj.containsSym]⟩⟩
    · by_cases h0 : (regions.flatMap fun r => ((A₀ r).2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) = []
      · have heq : (regions.flatMap fun r => (((A₀ r).2 ++ (A₁ r).2).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
            (regions.flatMap fun r => ((A₁ r).2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
          clear hr₀ hr₁ hnd₀ hnd₁
          have h0' : ∀ r ∈ regions, ((A₀ r).2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions = [] := by
            intro r hr; exact List.flatMap_eq_nil_iff.mp h0 r hr
          refine list_flatMap_congr_left fun r hr => ?_
          simp [List.filter_append, List.flatMap_append, h0' r hr]
        rw [heq]; exact hr₁ σ
      · obtain ⟨r₀, _, hne⟩ := exists_mem_of_flatMap_ne_nil h0
        obtain ⟨p₀, hp₀_m, _⟩ := exists_mem_of_flatMap_ne_nil hne
        obtain ⟨hp₀_mem, hp₀_b⟩ := List.mem_filter.mp hp₀_m
        obtain ⟨σ₀, τ₀', hp₀_eq, _⟩ := hp₀ r₀ p₀ hp₀_mem
        subst hp₀_eq
        simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hp₀_b
        subst hp₀_b
        have hd := hdisj.1 σ₀ (.inr ⟨r₀, .inr ⟨_, hp₀_mem, by simp [AbsProj.containsSym]⟩⟩)
        have h1' : ∀ r, ((A₁ r).2.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions = [] := fun r => by
          rw [List.flatMap_eq_nil_iff]; intro p₁ hp₁_m
          obtain ⟨hp₁_mem, hp₁_b⟩ := List.mem_filter.mp hp₁_m
          obtain ⟨σ₁, τ₁', rfl, _⟩ := hp₁ r p₁ hp₁_mem
          simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, beq_iff_eq] at hp₁_b
          subst hp₁_b
          exact absurd ⟨r, .inr ⟨_, hp₁_mem, by simp [AbsProj.containsSym]⟩⟩ hd.2
        have heq : (regions.flatMap fun r => (((A₀ r).2 ++ (A₁ r).2).filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions) =
            (regions.flatMap fun r => ((A₀ r).2.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions) := by
          refine list_flatMap_congr_left fun r _ => ?_
          simp [List.filter_append, List.flatMap_append, h1' r]
        rw [heq]; exact hr₀ σ₀

mutual
private theorem llbc_adt_exists_region_of_hasBorrows :
    ∀ (s : LLBC.AdtSpec), s.hasBorrows = Bool.true → ∃ r, s.containsRegion r = Bool.true
  | .mk _ args _ _ _ rs _, hb => by
    simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_true, Bool.not_eq_true'] at hb
    rcases hb with hne | hargs_b
    · cases rs with
      | nil => simp at hne
      | cons r _ => exact ⟨r, by simp [LLBC.AdtSpec.containsRegion]⟩
    · obtain ⟨r, hr⟩ := llbc_tyList_exists_region_of_hasBorrows args hargs_b
      exact ⟨r, by simp [LLBC.AdtSpec.containsRegion, hr]⟩
private theorem llbc_tyList_exists_region_of_hasBorrows :
    ∀ (l : LLBC.TyList), l.hasBorrows = Bool.true → ∃ r, l.containsRegion r = Bool.true
  | .nil, h => by cases h
  | .cons t ts, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with ht | hts
    · obtain ⟨r, hr⟩ := llbc_ty_exists_region_of_hasBorrows t ht
      exact ⟨r, by simp [LLBC.TyList.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := llbc_tyList_exists_region_of_hasBorrows ts hts
      exact ⟨r, by simp [LLBC.TyList.containsRegion, hr]⟩
private theorem llbc_ty_exists_region_of_hasBorrows :
    ∀ (t : LLBC.Ty), t.hasBorrows = Bool.true → ∃ r, t.containsRegion r = Bool.true
  | .pair a b, h | .sum a b, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with ha | hb
    · obtain ⟨r, hr⟩ := llbc_ty_exists_region_of_hasBorrows a ha
      exact ⟨r, by simp [LLBC.Ty.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := llbc_ty_exists_region_of_hasBorrows b hb
      exact ⟨r, by simp [LLBC.Ty.containsRegion, hr]⟩
  | .ref r _, _ | .refMut r _, _ => ⟨r, by simp [LLBC.Ty.containsRegion]⟩
  | .unsafeCell a, h => llbc_ty_exists_region_of_hasBorrows a h
  | .adt s, h => llbc_adt_exists_region_of_hasBorrows s h
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by cases h
end

private theorem valContainsSymBWithTy_eq_false_of_isPlainVal {σ : SymId} {τ : Ty}
    {v : Val} (hp : v.isPlainVal = Bool.true) : valContainsSymBWithTy v σ τ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ => cases hp
  | pair a b iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [valContainsSymBWithTy, iha hp.1, ihb hp.2]
  | left a _ ih | right a _ ih => exact ih hp

private theorem callSymbolic_stateProjWF {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {fd : FunDecl} {As : List RegionAbs}
    {v_out v_p : Val} {h : Hole} {u : Unnamed}
    (hwf₀ : ReorgWF Ω₀ ρ₀)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hnd_sym : (stateValSymBs Ω_n ++ argVals.flatMap valAllSymBs).Nodup)
    (hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1) :
    StateProjWF (Ω'.set (.unnamed u) v_p) := by
  have hproj₀ := hwf₀.projWF
  have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have habs_fin_eq : (Ω'.set (.unnamed u) v_p).abs = Ω₀.abs ++ As := by
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs]
    change Ω_n.abs ++ As = Ω₀.abs ++ As
    rw [(pw_evalArgs_proj_props hargs).1]
  obtain ⟨habs_n_eq, hsb_args, hany_args, hiff_args⟩ := pw_evalArgs_proj_props hargs
  obtain ⟨absIds, A_in, A_out, hlen_a, _, _, htyped, hin, hout, _, _, hpart, _, hkpOk, hAs_eq⟩ :=
    instSig_proj_checks hinst hnested
  have hAs_eq'' : As = (absIds.zip fd.regions).map fun p =>
      RegionAbs.mk p.1 [p.2] ((A_in p.2).1 ++ (A_out p.2).1)
        ((A_in p.2).2 ++ (A_out p.2).2) [] [] := hAs_eq
  obtain ⟨hpo_v, hpo_a, hpo_p, hpo_nd, hpo_rnd⟩ := projOutput_symB_projLoans_props hnodupR hout hret_regs
  obtain ⟨hAs_vals, _, hAs_lm, hAs_ls, hAs_sym, _⟩ := instSig_gen_abs_props hinst hnodupR hnested
  have hv_fresh_any : ∀ σ τ, valContainsAnySymWithTy v_out σ τ = Bool.true → Ω_n.FreshSym σ := by
    intro σ τ hc
    have hc_sym := valContainsSym_of_valContainsAnySymWithTy hc
    rcases (cw_PO_basic hout).2.2.1 σ with ⟨_, h1⟩
    exact (h1 (Val.containsSym_iff_countSym_pos.mp hc_sym)).1
  have hAs_fresh_any : ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ τ, valContainsAnySymWithTy w σ τ = Bool.true →
      Ω_n.FreshSym σ := by
    intro A hA w hw σ τ hc
    have hc_sym := valContainsSym_of_valContainsAnySymWithTy hc
    rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
        ⟨_, σ', τ', rfl, _, _, hfs, _⟩
    · simp [valContainsAnySymWithTy] at hc
    · simp [valContainsAnySymWithTy] at hc
    · simp [valContainsAnySymWithTy] at hc
    · cases htb : τ'.hasBorrows <;> simp [Val.mkSym, htb, Val.containsSym] at hc_sym
      · exact hc_sym ▸ hfs
      · exact hc_sym ▸ hfs
  have hfin_sb_sub : ∀ σ, σ ∈ stateValSymBs (Ω'.set (.unnamed u) v_p) →
      σ ∈ stateValSymBs Ω_n ∨ valContainsSymB σ v_out = Bool.true ∨
        ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymB σ w = Bool.true := by
    intro σ hm
    have hcm : σ ∈ stateValSymBs Ω' ∨ valContainsSymB σ v_p = Bool.true := by
      rcases mem_stateValSymBs_iff.mp hm with ⟨id', u', hg, hc⟩ | ⟨A, hA, u', hu', hc⟩
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hg; cases hg; exact .inr hc
        · exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hc⟩))
      · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨A, by simpa [State.set_abs] using hA, u', hu', hc⟩))
    have habs_m : σ ∈ stateValSymBs Ω_abs ∨ valContainsSymB σ v_out = Bool.true :=
      hcm.elim (fun h' => pw_stateUpdate_mem_valSymBs hupd h')
        (fun hv => .inl (habs ▸ mem_stateValSymBs_of_lookup (habs ▸ hlook) hv))
    rcases habs_m with h_a | hv
    · rw [habs] at h_a
      rcases mem_stateValSymBs_iff.mp h_a with ⟨id', u', hg, hc⟩ | ⟨A, hA, u', hu', hc⟩
      · exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id', u', hg, hc⟩))
      · rcases List.mem_append.mp hA with h₁ | h₂
        · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨A, h₁, u', hu', hc⟩))
        · exact .inr (.inr ⟨A, h₂, u', hu', hc⟩)
    · exact .inr (.inl hv)
  have hfin_any_sub : ∀ σ τ, stateContainsAnySymWithTy (Ω'.set (.unnamed u) v_p) σ τ →
      stateContainsAnySymWithTy Ω_n σ τ ∨ valContainsAnySymWithTy v_out σ τ = Bool.true ∨
        ∃ A ∈ As, ∃ w ∈ A.vals, valContainsAnySymWithTy w σ τ = Bool.true := by
    intro σ τ hc
    have hcm : stateContainsAnySymWithTy Ω' σ τ ∨ valContainsAnySymWithTy v_p σ τ = Bool.true := by
      rcases hc with ⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu', hct⟩
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hg; cases hg; exact .inr hct
        · exact .inl (.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hct⟩)
      · exact .inl (.inr ⟨A, by simpa [State.set_abs] using hA, u', hu', hct⟩)
    have habs_m : stateContainsAnySymWithTy Ω_abs σ τ ∨ valContainsAnySymWithTy v_out σ τ = Bool.true :=
      hcm.elim (fun h' => pw_stateUpdate_containsAnySymWithTy hupd h')
        (fun hv => .inl (stateContainsAnySymWithTy_of_lookup hlook hv))
    rcases habs_m with h_a | hv
    · rw [habs] at h_a
      rcases h_a with ⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu', hct⟩
      · exact .inl (.inl ⟨id', u', hg, hct⟩)
      · rcases List.mem_append.mp hA with h₁ | h₂
        · exact .inl (.inr ⟨A, h₁, u', hu', hct⟩)
        · exact .inr (.inr ⟨A, h₂, u', hu', hct⟩)
    · exact .inr (.inl hv)
  have hfin_symB_iff : ∀ σ τ, stateContainsSymBWithTy (Ω'.set (.unnamed u) v_p) σ τ ↔
      (stateContainsSymBWithTy Ω_n σ τ ∨ valContainsSymBWithTy v_out σ τ = Bool.true ∨
        ∃ A ∈ As, ∃ w ∈ A.vals, valContainsSymBWithTy w σ τ = Bool.true) := by
    intro σ τ
    have hset_iff : stateContainsSymBWithTy (Ω'.set (.unnamed u) v_p) σ τ ↔
        (stateContainsSymBWithTy Ω' σ τ ∨ valContainsSymBWithTy v_p σ τ = Bool.true) := by
      constructor
      · rintro (⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu', hct⟩)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [State.set_self] at hg; cases hg; exact .inr hct
          · exact .inl (.inl ⟨id', u', by simpa [State.set_ne _ _ heq] using hg, hct⟩)
        · exact .inl (.inr ⟨A, by simpa [State.set_abs] using hA, u', hu', hct⟩)
      · rintro ((⟨id', u', hg, hct⟩ | ⟨A, hA, u', hu', hct⟩) | hvp)
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [hfresh] at hg; cases hg
          · exact .inl ⟨id', u', by rw [State.set_ne _ _ heq]; exact hg, hct⟩
        · exact .inr ⟨A, by simp [State.set_abs, hA], u', hu', hct⟩
        · exact .inl ⟨.unnamed u, v_p, State.set_self _ _ _, hvp⟩
    rw [hset_iff, pw_stateUpdate_symBWithTy_iff hlook hupd hnotAbs σ τ, habs]
    simp only [stateContainsSymBWithTy, State.pushAbsList, List.mem_append]
    constructor
    · rintro ((h | ⟨A, hA_n | hA_As, u', hu', hct⟩) | hv)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨A, hA_n, u', hu', hct⟩)
      · exact .inr (.inr ⟨A, hA_As, u', hu', hct⟩)
      · exact .inr (.inl hv)
    · rintro ((h | ⟨A, hA_n, u', hu', hct⟩) | hv | ⟨A, hA_As, u', hu', hct⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨A, .inl hA_n, u', hu', hct⟩)
      · exact .inr hv
      · exact .inl (.inr ⟨A, .inr hA_As, u', hu', hct⟩)
  have hkpOk_prop : ∀ ρ ∈ fd.regions, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ (A_in ρ).2 →
      (∀ B ∈ Ω₀.abs, ∀ ℓ' s t, AbsProj.keyPres ℓ' s t ∈ B.projs → s ≠ σ) ∧
      ((fd.regions.flatMap fun r' => (A_in r').2).countP
        (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤ 1) ∧
      (∀ id v, Ω_n id = some v → v.containsSym σ = Bool.false) ∧
      (∀ B ∈ Ω_n.abs, ∀ v ∈ B.vals, v.containsSym σ = Bool.false) ∧
      ((Ω_n.abs.map fun B => B.projs.countP fun q => q.isProjBorrows && (q.symId == σ)).sum +
        ((fd.regions.flatMap fun r' => (A_in r').2).countP fun q => q.isProjBorrows && (q.symId == σ)) <
        (Ω_n.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum) := by
    intro ρ hρ ℓ σ τ hkp
    have hall := List.all_eq_true.mp hkpOk (.keyPres ℓ σ τ) (List.mem_flatMap.mpr ⟨ρ, hρ, hkp⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
    rcases hall with ⟨⟨⟨⟨hno_old, hcnt1⟩, hnot_env⟩, hnot_abs⟩, hlt⟩
    refine ⟨fun B hB ℓ' s t hq => ?_, hcnt1, fun id v hg => ?_, fun B hB v hv => ?_, hlt⟩
    · have hq' := List.all_eq_true.mp (List.all_eq_true.mp hno_old B (habs_n_eq ▸ hB)) _ hq
      simp only [bne_iff_ne, ne_eq] at hq'; exact hq'
    · exact Bool.eq_false_iff.mpr fun hc => by
        have htrue : ((Iris.Std.FiniteMap.toList (M := StateF) Ω_n.env).any fun kv => kv.2.containsSym σ) = Bool.true :=
          List.any_eq_true.mpr ⟨(id, v), (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mpr hg, hc⟩
        rw [htrue] at hnot_env; cases hnot_env
    · exact Bool.eq_false_iff.mpr fun hc => by
        have htrue : (Ω_n.abs.any fun B => B.vals.any fun v => v.containsSym σ) = Bool.true :=
          List.any_eq_true.mpr ⟨B, hB, List.any_eq_true.mpr ⟨v, hv, hc⟩⟩
        rw [htrue] at hnot_abs; cases hnot_abs
  have hkp_not_fresh : ∀ ρ ∈ fd.regions, ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∈ (A_in ρ).2 → ¬ Ω_n.FreshSym σ := by
    intro ρ hρ ℓ σ τ hkp hf
    have hlt := (hkpOk_prop ρ hρ ℓ σ τ hkp).2.2.2.2
    have hpos : 0 < (Ω_n.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum := by omega
    obtain ⟨B, hB, hp_pos⟩ := exists_mem_of_sum_map_pos hpos
    obtain ⟨q, hq, hqb⟩ := List.countP_pos_iff.mp hp_pos
    simp only [Bool.and_eq_true, beq_iff_eq] at hqb
    exact hf (.inr ⟨B, hB, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      refine .inr ⟨q, hq, ?_⟩
      cases q with
      | projLoans _ _ _ =>
        simp only [AbsProj.isProjLoans, AbsProj.symId] at hqb
        obtain ⟨_, hsq⟩ := hqb; subst hsq; simp [AbsProj.containsSym]
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.isProjLoans] at hqb⟩)
  have hpb_not_fresh : ∀ {σ : SymId}, ∀ r ∈ fd.regions, ∀ τ' R',
      AbsProj.projBorrows σ τ' R' ∈ (A_in r).2 → ¬ Ω_n.FreshSym σ := by
    intro σ r hr τ' R' hp hf
    have hmem_in : AbsProj.projBorrows σ τ' R' ∈ fd.regions.flatMap (fun ρ => (A_in ρ).2) :=
      List.mem_flatMap.mpr ⟨r, hr, hp⟩
    have hbor_mem : σ ∈ dedupSymsAux [] ((fd.regions.flatMap fun ρ => (A_in ρ).2).filterMap fun
        | .projBorrows σ' _ _ => some σ'
        | _ => none) := by
      rw [mem_dedupSymsAux]
      refine ⟨List.mem_filterMap.mpr ⟨_, hmem_in, rfl⟩, by simp⟩
    have hm_ok := List.all_eq_true.mp hpart σ hbor_mem
    dsimp only at hm_ok
    let bs := (fd.regions.flatMap fun ρ => (A_in ρ).2).filterMap fun
      | .projBorrows σ' τ'' R'' => if σ' == σ then some (τ'', R'') else none
      | _ => none
    let ls := Ω_n.abs.flatMap fun A => A.projs.filterMap fun
      | .projLoans σ' τ'' R'' => if σ' == σ then some (τ'', R'') else none
      | _ => none
    have hbs_ne : bs ≠ [] := by
      intro hnil
      have hmem_bs : (τ', R') ∈ bs := List.mem_filterMap.mpr ⟨_, hmem_in, by simp⟩
      rw [hnil] at hmem_bs; cases hmem_bs
    have hls_ne : ls ≠ [] := by
      intro hnil
      cases hbs : bs with
      | nil => exact hbs_ne hbs
      | cons b bs' =>
        have hm_ok' : matchProjLists bs ls = Bool.true := hm_ok
        rw [hbs, hnil] at hm_ok'; cases hm_ok'
    obtain ⟨p_l, hp_l⟩ := List.exists_mem_of_ne_nil ls hls_ne
    obtain ⟨B, hB, hpl'⟩ := List.mem_flatMap.mp hp_l
    obtain ⟨q, hq, hqb⟩ := List.mem_filterMap.mp hpl'
    cases q with
    | projLoans σ' τ'' R'' =>
      simp only at hqb; split at hqb <;> cases hqb
      rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      exact hf (.inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hq, by simp [AbsProj.containsSym]⟩⟩)
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp at hqb
  have harg_symB_not_fresh : ∀ {σ : SymId} {τ : Ty},
      argVals.any (fun v => valContainsSymBWithTy v σ τ) = Bool.true → ¬ Ω_n.FreshSym σ := by
    have hex_reg_hb : ∀ (τ : Ty), τ.hasBorrows = Bool.true → ∃ r, τ.containsRegion r = Bool.true := by
      intro τ hb; induction τ with
      | pair a b iha ihb | sum a b iha ihb =>
        simp only [Ty.hasBorrows, Bool.or_eq_true] at hb
        rcases hb with ha | hb'
        · obtain ⟨r, hr⟩ := iha ha; exact ⟨r, by simp [Ty.containsRegion, hr]⟩
        · obtain ⟨r, hr⟩ := ihb hb'; exact ⟨r, by simp [Ty.containsRegion, hr]⟩
      | ref r _ | refMut r _ => exact ⟨r, by simp [Ty.containsRegion]⟩
      | unsafeCell a ih => exact ih hb
      | adt s => exact llbc_adt_exists_region_of_hasBorrows s hb
      | bool | int | unit | rawPtr _ => cases hb
    have hwt_one : ∀ {kpRegions : List RegionVar} {v : Val} {τ₀ : Ty} {σ : SymId} {τ : Ty},
        WellTypedArg Ω_n fd.regions kpRegions v τ₀ →
        valContainsSymBWithTy v σ τ = Bool.true →
        (∃ r ∈ fd.regions, ∀ u_in p_in, ProjInput r kpRegions v τ₀ u_in p_in →
          (∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ p_in) ∨
          (∃ ℓ τ', AbsProj.keyPres ℓ σ τ' ∈ p_in)) := by
      intro kpRegions v τ₀ σ τ hwt hc
      induction hwt with
      | symbolic _ hp _ _ => rw [valContainsSymBWithTy_eq_false_of_isPlainVal hp] at hc; cases hc
      | shared _ _ _ _ _ _ | sharedOpaque _ _ _ _ _ _ _ => simp [valContainsSymBWithTy] at hc
      | «mut» _ _ hp _ _ =>
        simp only [valContainsSymBWithTy] at hc
        rw [valContainsSymBWithTy_eq_false_of_isPlainVal hp] at hc; cases hc
      | @mutKeyPres ℓ₀ σ_old τ_sv τ_in ρ_b hmem _ _ _ _ _ _ _ _ _ _ =>
        simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, _⟩
        refine ⟨ρ_b, hmem, fun u_in p_in hpi => ?_⟩
        cases hpi with
        | ignore hno => simp [Ty.containsRegion] at hno
        | «mut» hnoBor => simp [Val.hasNoBorrows] at hnoBor
        | mutKeyPres _ _ _ _ _ _ _ _ => exact .inr ⟨ℓ₀, τ_in, by simp⟩
      | @symProj σ₀ τ_sv τ₁ hbor _ hregs _ _ _ _ =>
        simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, _⟩
        obtain ⟨r, hr⟩ := hex_reg_hb τ₁ hbor
        refine ⟨r, hregs r hr, fun u_in p_in hpi => ?_⟩
        cases hpi with
        | ignore hno => rw [hr] at hno; cases hno
        | symProj _ _ _ _ _ => exact .inl ⟨τ₁, [r], by simp⟩
      | pair _ _ iha ihb =>
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc
        rcases hc with h₀ | h₁
        · obtain ⟨r, hr, h₀'⟩ := iha h₀
          exact ⟨r, hr, fun u_in p_in hpi => by
            cases hpi with
            | ignore hno =>
              simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
              exact absurd (h₀' [] [] (.ignore hno.1)) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)
            | pair hp₀ _ =>
              exact (h₀' _ _ hp₀).imp (fun ⟨t, R, hm⟩ => ⟨t, R, List.mem_append_left _ hm⟩)
                (fun ⟨ℓ, t, hm⟩ => ⟨ℓ, t, List.mem_append_left _ hm⟩)⟩
        · obtain ⟨r, hr, h₁'⟩ := ihb h₁
          exact ⟨r, hr, fun u_in p_in hpi => by
            cases hpi with
            | ignore hno =>
              simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
              exact absurd (h₁' [] [] (.ignore hno.2)) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)
            | pair _ hp₁ =>
              exact (h₁' _ _ hp₁).imp (fun ⟨t, R, hm⟩ => ⟨t, R, List.mem_append_right _ hm⟩)
                (fun ⟨ℓ, t, hm⟩ => ⟨ℓ, t, List.mem_append_right _ hm⟩)⟩
      | sumLeft _ _ ih =>
        obtain ⟨r, hr, h₀⟩ := ih hc
        exact ⟨r, hr, fun u_in p_in hpi => by
          cases hpi with
          | ignore hno =>
            simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
            exact absurd (h₀ [] [] (.ignore hno.1)) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)
          | sumLeft hp₀ _ _ => exact h₀ _ _ hp₀⟩
      | sumRight _ _ ih =>
        obtain ⟨r, hr, h₁⟩ := ih hc
        exact ⟨r, hr, fun u_in p_in hpi => by
          cases hpi with
          | ignore hno =>
            simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hno
            exact absurd (h₁ [] [] (.ignore hno.2)) (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h)
          | sumRight hp₁ _ _ => exact h₁ _ _ hp₁⟩
    have hwt_list : ∀ {idx : Nat} {vs : List Val} {τs : List Ty} {σ : SymId} {τ : Ty},
        WellTypedArgs Ω_n fd.regions fd.paramKeyPreserving idx vs τs →
        vs.any (fun v => valContainsSymBWithTy v σ τ) = Bool.true →
        (∃ r ∈ fd.regions, ∀ us_in ps_in, ProjInputs r fd.paramKeyPreserving idx vs τs us_in ps_in →
          (∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ ps_in) ∨
          (∃ ℓ τ', AbsProj.keyPres ℓ σ τ' ∈ ps_in)) := by
      intro idx vs τs σ τ hwt hc
      induction hwt with
      | nil _ => simp at hc
      | cons h₀ _ ih =>
        simp only [List.any_cons, Bool.or_eq_true] at hc
        rcases hc with hc₀ | htl
        · obtain ⟨r, hr, h₀'⟩ := hwt_one h₀ hc₀
          exact ⟨r, hr, fun us_in ps_in hpi => by
            cases hpi with | cons hp₀ _ =>
              exact (h₀' _ _ hp₀).imp (fun ⟨t, R, hm⟩ => ⟨t, R, List.mem_append_left _ hm⟩)
                (fun ⟨ℓ, t, hm⟩ => ⟨ℓ, t, List.mem_append_left _ hm⟩)⟩
        · obtain ⟨r, hr, htl'⟩ := ih htl
          exact ⟨r, hr, fun us_in ps_in hpi => by
            cases hpi with | cons _ hpt =>
              exact (htl' _ _ hpt).imp (fun ⟨t, R, hm⟩ => ⟨t, R, List.mem_append_right _ hm⟩)
                (fun ⟨ℓ, t, hm⟩ => ⟨ℓ, t, List.mem_append_right _ hm⟩)⟩
    intro σ τ hany
    obtain ⟨r, hr, hpi⟩ := hwt_list htyped hany
    rcases hpi _ _ (hin r hr) with ⟨τ', R', hpb⟩ | ⟨ℓ, τ', hkp⟩
    · exact hpb_not_fresh r hr τ' R' hpb
    · exact hkp_not_fresh r hr ℓ σ τ' hkp
  have hfin_st_cases : ∀ {σ : SymId} {τ : Ty}, StateSymBType (Ω'.set (.unnamed u) v_p) σ τ →
      (StateSymBType Ω₀ σ τ ∧ ¬ Ω_n.FreshSym σ) ∨
      (valContainsSymBWithTy v_out σ τ = Bool.true) ∨
      (∃ B_a ∈ As, ∃ w ∈ B_a.vals, valContainsSymBWithTy w σ τ = Bool.true) ∨
      (∃ τ_sv, StateSymBType Ω₀ σ τ_sv ∧ EqUpToRegions τ_sv τ ∧ Ty.eqRefRegions τ_sv τ = Bool.true ∧ ¬ Ω_n.FreshSym σ) := by
    intro σ τ hst
    rcases hst with hsb | ⟨B_kp, hB_kp, ℓ, hkp⟩
    · rcases (hfin_symB_iff σ τ).mp hsb with hn | hv | ⟨B_a, hB_a, w, hw, hcw⟩
      · have hnf : ¬ Ω_n.FreshSym σ := by
          rcases hn with ⟨id, u', hg, hct⟩ | ⟨B_k, hB_k, u', hu', hct⟩
          · exact fun hf => hf (.inl ⟨id, u', hg, valContainsSym_of_valContainsSymB (valContainsSymB_of_valContainsSymBWithTy hct)⟩)
          · exact fun hf => hf (.inr ⟨B_k, hB_k, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨u', hu', valContainsSym_of_valContainsSymB (valContainsSymB_of_valContainsSymBWithTy hct)⟩⟩)
        exact .inl ⟨.inl ((hiff_args σ τ).mp (.inl hn)), hnf⟩
      · exact .inr (.inl hv)
      · exact .inr (.inr (.inl ⟨B_a, hB_a, w, hw, hcw⟩))
    · rw [habs_fin_eq] at hB_kp
      rcases List.mem_append.mp hB_kp with h₀ | hAs
      · have hnf : ¬ Ω_n.FreshSym σ := fun hf => hf (.inr ⟨B_kp, habs_n_eq ▸ h₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp, by simp [AbsProj.containsSym]⟩⟩)
        exact .inl ⟨.inr ⟨B_kp, h₀, ℓ, hkp⟩, hnf⟩
      · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
        have hr := (List.of_mem_zip hz).2
        rcases List.mem_append.mp hkp with h_in | h_out
        · obtain ⟨τ_sv, hany_sv, heq, href⟩ := (projInputs_projs_facts htyped (hin r hr)).2.2 ℓ σ τ h_in
          exact .inr (.inr (.inr ⟨τ_sv, .inl ((hiff_args σ τ_sv).mp (.inr hany_sv)),
            heq, href, hkp_not_fresh r hr ℓ σ τ h_in⟩))
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h_out; cases hp_eq
  have h_no_As_pl_of_nf : ∀ {B : RegionAbs} {σ : SymId} {τ' : Ty} {R : List RegionVar},
      AbsProj.projLoans σ τ' R ∈ B.projs → ¬ Ω_n.FreshSym σ → B ∈ As → False := by
    intro B σ τ' R hpl hnf hBs
    rw [hAs_eq''] at hBs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hBs
    have hr := (List.of_mem_zip hz).2
    rcases List.mem_append.mp hpl with h_in | h_out
    · rcases ProjInputs.projs_in_abs (hin r hr) _ h_in with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
    · obtain ⟨_, _, hp_eq, hfs, _⟩ := hpo_p r _ h_out; cases hp_eq; exact hnf hfs
  have h_no_old_of_fs : ∀ {B : RegionAbs} {σ : SymId} {τ' : Ty} {R : List RegionVar},
      AbsProj.projLoans σ τ' R ∈ B.projs → Ω_n.FreshSym σ → B ∈ Ω₀.abs → False := by
    intro B σ τ' R hpl hfs hB₀
    exact hfs (.inr ⟨B, habs_n_eq ▸ hB₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨_, hpl, by simp [AbsProj.containsSym]⟩⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- inSlotNodup
    intro A hA; rw [habs_fin_eq] at hA
    rcases List.mem_append.mp hA with hA₀ | hAs
    · exact hproj₀.inSlotNodup A hA₀
    · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
      have hr := (List.of_mem_zip hz).2
      dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
      have hin_lm : (A_in r).1.flatMap Val.activeLoansMutData = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases ProjInputs.vals_in_abs (hin r hr) w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
      have hin_pl : ((A_in r).2.filterMap AbsProj.projLoansSlotData?) = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          rcases ProjInputs.projs_in_abs (hin r hr) p hp with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
      rw [List.flatMap_append, hin_lm, List.nil_append, List.filterMap_append, hin_pl, List.nil_append]
      rw [List.nodup_append]
      refine ⟨?_, hpo_nd r, ?_⟩
      · have hlm_le : ∀ ℓ, listSumCnt (Val.countLoanMut ℓ) (A_out r).1 ≤ 1 := fun ℓ => by
          have hmemA : RegionAbs.mk a [r] ((A_in r).1 ++ (A_out r).1)
              ((A_in r).2 ++ (A_out r).2) [] [] ∈ As := by rw [hAs_eq'']; exact List.mem_map_of_mem hz
          have := Nat.le_trans (cw_le_absSumCnt_of_mem hmemA) (hAs_lm ℓ).1
          have hin_zero : listSumCnt (Val.countLoanMut ℓ) (A_in r).1 = 0 := by
            clear hin_lm hin_pl hpo_nd hpo_rnd hmemA this
            have hinv : ∀ w ∈ (A_in r).1, w.countLoanMut ℓ = 0 := fun w hw => by
              rcases ProjInputs.vals_in_abs (hin r hr) w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
            revert hinv
            generalize (A_in r).1 = ws
            intro hinv
            induction ws with
            | nil => rfl
            | cons w ws ih =>
              have hih := ih fun u hu => hinv u (.tail _ hu)
              dsimp only [listSumCnt] at hih ⊢
              simp [hinv w (.head _), hih]
          rw [listSumCnt, List.map_append, List.sum_append] at this
          change listSumCnt (Val.countLoanMut ℓ) (A_in r).1 + listSumCnt (Val.countLoanMut ℓ) (A_out r).1 ≤ 1 at this
          omega
        have hpo_vals : ∀ w ∈ (A_out r).1,
            (∃ ℓ τ', w = .loanMut ℓ τ') ∨ (∃ ℓ σ τ', w = .loanShr ℓ (Val.mkSym σ τ')) := fun w hw => by
          rcases ProjOutput.vals_in_abs hout r w hw with ⟨ℓ, σ, τ', rfl, _⟩ | ⟨ℓ, τ', rfl, _⟩
          · exact .inr ⟨ℓ, σ, τ', rfl⟩
          · exact .inl ⟨ℓ, τ', rfl⟩
        clear hin_lm hin_pl hpo_nd hpo_rnd
        revert hlm_le hpo_vals
        generalize (A_out r).1 = out_ws
        intro hlm_le hpo_vals
        induction out_ws with
        | nil => simp
        | cons w ws ih =>
          have hih := ih
            (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hlm_le ℓ))
            (fun u hu => hpo_vals u (.tail _ hu))
          rcases hpo_vals w (.head _) with ⟨ℓ₀, τ', rfl⟩ | ⟨ℓ₀, σ₀, τ₀', rfl⟩
          · simp only [List.flatMap_cons, Val.activeLoansMutData, List.singleton_append,
              List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hih⟩
            obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
            simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq
            obtain ⟨rfl, _⟩ := heq
            obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
            have huc : 1 ≤ u.countLoanMut ℓ' := by
              rcases hpo_vals u (.tail _ hu) with ⟨ℓ₁, τ₁, rfl⟩ | ⟨ℓ₁, σ₁, τ₁, rfl⟩
              · simp only [Val.activeLoansMutData, List.mem_singleton] at hum; cases hum
                simp [Val.countLoanMut]
              · cases htb : τ₁.hasBorrows <;> simp [Val.mkSym, htb, Val.activeLoansMutData] at hum
            have hle := hlm_le ℓ'
            have hus : 1 ≤ listSumCnt (Val.countLoanMut ℓ') ws :=
              Nat.le_trans huc (cw_le_listSumCnt_of_mem hu)
            dsimp only [listSumCnt] at hus hle
            simp only [List.map_cons, List.sum_cons, Val.countLoanMut, beq_self_eq_true, ↓reduceIte] at hle
            omega
          · cases htb : τ₀'.hasBorrows <;>
              simp [List.flatMap_cons, Val.mkSym, htb, Val.activeLoansMutData, hih]
      · intro x hx y hy heq
        obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
        obtain ⟨σ, τ', rfl, _⟩ := hpo_p r p hp_m
        simp only [AbsProj.projLoansSlotData?] at hp_d
        obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d
        cases heq
  · -- outSlotNodup
    intro A hA; rw [habs_fin_eq] at hA
    rcases List.mem_append.mp hA with hA₀ | hAs
    · exact hproj₀.outSlotNodup A hA₀
    · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
      have hr := (List.of_mem_zip hz).2
      dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
      have hout_bm : (A_out r).1.flatMap Val.activeBorrowsMutData = [] :=
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases ProjOutput.vals_in_abs hout r w hw with ⟨_, _, τ', rfl, _⟩ | ⟨_, _, rfl, _⟩
          · cases htb : τ'.hasBorrows <;> simp [Val.mkSym, htb, Val.activeBorrowsMutData]
          · rfl
      have hout_pb : (A_out r).2.filterMap AbsProj.projBorrowsSlotData? = [] :=
        List.filterMap_eq_nil_iff.mpr fun p hp => by
          obtain ⟨_, _, rfl, _⟩ := hpo_p r p hp; rfl
      rw [List.flatMap_append, hout_bm, List.append_nil, List.filterMap_append, hout_pb, List.append_nil]
      rw [List.nodup_append]
      have hin_vals : ∀ w ∈ (A_in r).1,
          (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.flatMut = Bool.true) ∨
          (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) := fun w hw =>
        ProjInputs.vals_in_abs (hin r hr) w hw
      have hbm_le : ∀ ℓ, listSumCnt (Val.countBorrowMut ℓ) (A_in r).1 ≤ 1 := fun ℓ => by
        have hmem_sum : ∀ {rs : List RegionVar} {f : RegionVar → Nat},
            r ∈ rs → f r ≤ (rs.map f).sum := by
          intro rs f hm
          induction rs with
          | nil => cases hm
          | cons r' rs ih =>
            rcases List.mem_cons.mp hm with rfl | htl
            · exact Nat.le_add_right _ _
            · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)
        exact Nat.le_trans (hmem_sum (f := fun ρ => listSumCnt (Val.countBorrowMut ℓ) (A_in ρ).1) hr)
          (Nat.le_trans
            (cw_PIs_flatten_countBorrowMut_le hnodupR ℓ (cw_WTAs_length_eq htyped) hin)
            (hnd_bms ℓ))
      refine ⟨?_, ?_, ?_⟩
      · clear hout_bm hout_pb hpo_p hpo_nd hpo_rnd
        revert hin_vals hbm_le
        generalize (A_in r).1 = in_ws
        intro hin_vals hbm_le
        induction in_ws with
        | nil => simp
        | cons w ws ih =>
          have hih := ih
            (fun u hu => hin_vals u (.tail _ hu))
            (fun ℓ => Nat.le_trans (Nat.le_add_left _ _) (by simpa [listSumCnt] using hbm_le ℓ))
          rcases hin_vals w (.head _) with ⟨ℓ, τ', rfl, _⟩ | ⟨ℓ, τ', rfl⟩
          · simp only [List.flatMap_cons, Val.activeBorrowsMutData, List.nil_append]
            exact hih
          · simp only [List.flatMap_cons, Val.activeBorrowsMutData, List.singleton_append,
              List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, hih⟩
            obtain ⟨⟨ℓ', τ''⟩, hm', heq⟩ := List.mem_map.mp hm
            simp only [Prod.mk.injEq, SlotKey.loan.injEq] at heq
            obtain ⟨rfl, _⟩ := heq
            obtain ⟨u, hu, hum⟩ := List.mem_flatMap.mp hm'
            have huc : 1 ≤ u.countBorrowMut ℓ' := by
              rcases hin_vals u (.tail _ hu) with ⟨ℓ₀, τ₀, rfl, _⟩ | ⟨ℓ₀, τ₀, rfl⟩
              · simp [Val.activeBorrowsMutData] at hum
              · simp only [Val.activeBorrowsMutData, List.mem_singleton] at hum; cases hum
                simp [Val.countBorrowMut]
            have hle := hbm_le ℓ'
            have hus : 1 ≤ listSumCnt (Val.countBorrowMut ℓ') ws :=
              Nat.le_trans huc (cw_le_listSumCnt_of_mem hu)
            dsimp only [listSumCnt] at hus hle
            simp only [List.map_cons, List.sum_cons, Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hle
            omega
      · obtain ⟨_, hc_pb, _⟩ := projInputs_projs_facts htyped (hin r hr)
        have hnd_arg : (argVals.flatMap valAllSymBs).Nodup := (List.nodup_append.mp hnd_sym).2.1
        have hp_char : ∀ p ∈ (A_in r).2, ∀ s ∈ Option.toList (AbsProj.projBorrowsSlotData? p),
            ∃ σ, s.1 = SlotKey.symProj σ [r] := fun p hp s hs => by
          rcases ProjInputs.projs_in_abs (hin r hr) p hp with ⟨σ, τ, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
          · cases hgb : giveBackDataTy? [r] τ <;> simp [AbsProj.projBorrowsSlotData?, hgb] at hs
            subst hs; exact ⟨σ, rfl⟩
          · simp [AbsProj.projBorrowsSlotData?] at hs
        have hfm_nd : ∀ (ps : List AbsProj),
            (∀ p ∈ ps, ∀ s ∈ Option.toList (AbsProj.projBorrowsSlotData? p),
              ∃ σ, s.1 = SlotKey.symProj σ [r]) →
            (∀ σ, (ps.filterMap AbsProj.projBorrowsSlotData?).countP
              (fun s => s.1 == SlotKey.symProj σ [r]) ≤ 1) →
            (ps.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
          intro ps hch hcnt
          induction ps with
          | nil => simp
          | cons p ps ih =>
            have hih := ih
              (fun q hq s hs => hch q (.tail _ hq) s hs)
              (fun σ => by
                have hc := hcnt σ
                cases hp_d : AbsProj.projBorrowsSlotData? p with
                | none => simp only [List.filterMap_cons, hp_d] at hc; exact hc
                | some b =>
                  simp only [List.filterMap_cons, hp_d, List.countP_cons] at hc
                  split at hc <;> omega)
            cases hfm : AbsProj.projBorrowsSlotData? p with
            | none => simp [hfm, hih]
            | some s =>
              simp only [List.filterMap_cons, hfm, List.nodup_cons]
              refine ⟨fun hm => ?_, hih⟩
              obtain ⟨σ, hσ⟩ := hch p (.head _) s (by simp [hfm])
              have hc := hcnt σ
              simp only [List.filterMap_cons, hfm, List.countP_cons, hσ, beq_self_eq_true, ↓reduceIte] at hc
              have hp1 : 0 < (ps.filterMap AbsProj.projBorrowsSlotData?).countP
                  (fun s' => s'.1 == SlotKey.symProj σ [r]) :=
                List.countP_pos_iff.mpr ⟨s, hm, by simp [hσ]⟩
              omega
        have hnd_cnt : ∀ (xs : List SymId) (σ : SymId), xs.Nodup → xs.count σ ≤ 1 := by
          intro xs σ hnd_x
          induction xs with
          | nil => simp
          | cons x xs ih =>
            rw [List.nodup_cons] at hnd_x
            by_cases hx : σ = x
            · subst hx; rw [List.count_cons_self, List.count_eq_zero.mpr hnd_x.1]; simp
            · rw [List.count_cons_of_ne (Ne.symm hx)]; exact ih hnd_x.2
        exact hfm_nd _ hp_char fun σ => Nat.le_trans (hc_pb σ) (hnd_cnt _ σ hnd_arg)
      · intro x hx y hy heq
        obtain ⟨⟨ℓ, τ_l⟩, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp_m, hp_d⟩ := List.mem_filterMap.mp hy
        rcases ProjInputs.projs_in_abs (hin r hr) p hp_m with ⟨σ, τ', rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · simp only [AbsProj.projBorrowsSlotData?] at hp_d
          obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hp_d
          cases heq
        · simp [AbsProj.projBorrowsSlotData?] at hp_d
  · -- noKeyPresInValSymBs
    intro A hA ℓ σ τ hkp hm
    rw [habs_fin_eq] at hA
    have hnf : ¬ Ω_n.FreshSym σ := by
      rcases List.mem_append.mp hA with hA₀ | hAs
      · exact fun hf => hf (.inr ⟨A, habs_n_eq ▸ hA₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp, by simp [AbsProj.containsSym]⟩⟩)
      · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
        have hr := (List.of_mem_zip hz).2
        rcases List.mem_append.mp hkp with h_in | h_out
        · exact hkp_not_fresh r hr ℓ σ τ h_in
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h_out; cases hp_eq
    rcases hfin_sb_sub σ hm with hn | hv | ⟨B, hB, w, hw, hcw⟩
    · rcases List.mem_append.mp hA with hA₀ | hAs
      · exact hproj₀.noKeyPresInValSymBs A hA₀ ℓ σ τ hkp ((hsb_args σ).1 hn)
      · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
        have hr := (List.of_mem_zip hz).2
        rcases List.mem_append.mp hkp with h_in | h_out
        · have hnot := (hkpOk_prop r hr ℓ σ τ h_in).2.2.1
          rcases mem_stateValSymBs_iff.mp hn with ⟨id', u', hg', hcu'⟩ | ⟨B', hB', u', hu', hcu'⟩
          · have hcs := valContainsSym_of_valContainsSymB hcu'
            rw [hnot id' u' hg'] at hcs; cases hcs
          · have hcs := valContainsSym_of_valContainsSymB hcu'
            rw [(hkpOk_prop r hr ℓ σ τ h_in).2.2.2.1 B' hB' u' hu'] at hcs; cases hcs
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h_out; cases hp_eq
    · exact hnf (by
        have hcs := valContainsSym_of_valContainsSymB hv
        exact ((cw_PO_basic hout).2.2.1 σ).2 (Val.containsSym_iff_countSym_pos.mp hcs) |>.1)
    · exact hnf (by
        have hcs := valContainsSym_of_valContainsSymB hcw
        rcases hAs_vals B hB w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
            ⟨_, σ', τ', rfl, _, _, hfs, _⟩
        · simp [Val.containsSym] at hcs
        · simp [Val.containsSym] at hcs
        · simp [Val.containsSym] at hcs
        · cases htb : τ'.hasBorrows <;> simp [Val.mkSym, htb, Val.containsSym] at hcs
          · exact hcs ▸ hfs
          · exact hcs ▸ hfs)
  · -- noKeyPresInValSyms
    intro A hA ℓ σ τ hkp ⟨τ', hm⟩
    rw [habs_fin_eq] at hA
    have hnf : ¬ Ω_n.FreshSym σ := by
      rcases List.mem_append.mp hA with hA₀ | hAs
      · exact fun hf => hf (.inr ⟨A, habs_n_eq ▸ hA₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp, by simp [AbsProj.containsSym]⟩⟩)
      · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
        have hr := (List.of_mem_zip hz).2
        rcases List.mem_append.mp hkp with h_in | h_out
        · exact hkp_not_fresh r hr ℓ σ τ h_in
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h_out; cases hp_eq
    rcases hfin_any_sub σ τ' hm with hn | hv | ⟨B, hB, w, hw, hcw⟩
    · rcases List.mem_append.mp hA with hA₀ | hAs
      · rcases (hany_args σ τ').1 hn with h₀ | hno
        · exact hproj₀.noKeyPresInValSyms A hA₀ ℓ σ τ hkp ⟨τ', h₀⟩
        · exact hno A hA₀ ℓ τ hkp
      · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
        have hr := (List.of_mem_zip hz).2
        rcases List.mem_append.mp hkp with h_in | h_out
        · have hnot := (hkpOk_prop r hr ℓ σ τ h_in).2.2.1
          have hnot_abs := (hkpOk_prop r hr ℓ σ τ h_in).2.2.2.1
          rcases hn with ⟨id', u', hg', hcu'⟩ | ⟨B', hB', u', hu', hcu'⟩
          · have hcs := valContainsSym_of_valContainsAnySymWithTy hcu'
            rw [hnot id' u' hg'] at hcs; cases hcs
          · have hcs := valContainsSym_of_valContainsAnySymWithTy hcu'
            rw [hnot_abs B' hB' u' hu'] at hcs; cases hcs
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h_out; cases hp_eq
    · exact hnf (hv_fresh_any σ τ' hv)
    · exact hnf (hAs_fresh_any B hB w hw σ τ' hcw)
  · -- keyPresUnique
    intro A₁ hA₁ ℓ₁ σ τ₁ hkp₁ A₂ hA₂ ℓ₂ τ₂ hkp₂
    rw [habs_fin_eq] at hA₁ hA₂
    have hkp_As_char : ∀ {A : RegionAbs} {ℓ : Loan} {σ' : SymId} {τ : Ty},
        A ∈ As → AbsProj.keyPres ℓ σ' τ ∈ A.projs →
        ∃ r ∈ fd.regions, AbsProj.keyPres ℓ σ' τ ∈ (A_in r).2 := by
      intro A ℓ σ' τ hA hkp
      rw [hAs_eq''] at hA; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hkp with h | h
      · exact ⟨r, (List.of_mem_zip hz).2, h⟩
      · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h; cases hp_eq
    rcases List.mem_append.mp hA₁ with hA₁₀ | hA₁s <;> rcases List.mem_append.mp hA₂ with hA₂₀ | hA₂s
    · exact hproj₀.keyPresUnique A₁ hA₁₀ ℓ₁ σ τ₁ hkp₁ A₂ hA₂₀ ℓ₂ τ₂ hkp₂
    · obtain ⟨r₂, hr₂, hk₂⟩ := hkp_As_char hA₂s hkp₂
      exact absurd rfl ((hkpOk_prop r₂ hr₂ ℓ₂ σ τ₂ hk₂).1 A₁ hA₁₀ ℓ₁ σ τ₁ hkp₁)
    · obtain ⟨r₁, hr₁, hk₁⟩ := hkp_As_char hA₁s hkp₁
      exact absurd rfl ((hkpOk_prop r₁ hr₁ ℓ₁ σ τ₁ hk₁).1 A₂ hA₂₀ ℓ₂ σ τ₂ hkp₂)
    · have hflat_kp : ∀ (ids : List AbsId) (rs : List RegionVar), ids.length = rs.length →
          ∀ {σ' : SymId},
          ((ids.zip rs).flatMap fun p => (A_in p.2).2 ++ (A_out p.2).2).countP
            (fun q => match q with | .keyPres _ s _ => s == σ' | _ => Bool.false) =
          (rs.flatMap fun r => (A_in r).2).countP
            (fun q => match q with | .keyPres _ s _ => s == σ' | _ => Bool.false) := by
        intro ids rs hlen σ'
        induction ids generalizing rs with
        | nil => cases rs with | nil => rfl | cons _ _ => simp at hlen
        | cons id ids ih =>
          cases rs with
          | nil => simp at hlen
          | cons r rs =>
            simp only [List.zip_cons_cons, List.flatMap_cons, List.countP_append]
            have ho : ((A_out r).2).countP
                (fun q => match q with | .keyPres _ s _ => s == σ' | _ => Bool.false) = 0 :=
              List.countP_eq_zero.mpr fun q hq => by
                obtain ⟨_, _, hp_eq, _⟩ := hpo_p r q hq; simp [hp_eq]
            rw [ho, Nat.add_zero, ih rs (Nat.succ.inj hlen)]
      have hcnt1 : (As.flatMap RegionAbs.projs).countP
          (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤ 1 := by
        obtain ⟨r₁, hr₁, hk₁⟩ := hkp_As_char hA₁s hkp₁
        have hfl := hflat_kp absIds fd.regions hlen_a (σ' := σ)
        rw [hAs_eq'', List.flatMap_map]
        dsimp only [Function.comp_def] at hfl ⊢
        rw [hfl]
        exact (hkpOk_prop r₁ hr₁ ℓ₁ σ τ₁ hk₁).2.1
      have hk_eq : ∀ {l : List AbsProj} {a b : AbsProj},
          l.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤ 1 →
          a ∈ l → b ∈ l → (match a with | .keyPres _ s _ => s == σ | _ => Bool.false) = Bool.true →
          (match b with | .keyPres _ s _ => s == σ | _ => Bool.false) = Bool.true → a = b := by
        intro l a b hc ha hb hpa hpb
        induction l with
        | nil => cases ha
        | cons x xs ih =>
          simp only [List.countP_cons] at hc
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; simp only [hpa, ↓reduceIte] at hc
            have hp : 0 < xs.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
            omega
          · exfalso; simp only [hpb, ↓reduceIte] at hc
            have hp : 0 < xs.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
            omega
          · exact ih (by split at hc <;> omega) ha' hb'
      have heq := hk_eq hcnt1 (List.mem_flatMap.mpr ⟨A₁, hA₁s, hkp₁⟩)
        (List.mem_flatMap.mpr ⟨A₂, hA₂s, hkp₂⟩) (by simp) (by simp)
      cases heq; rfl
  · -- keyPresUniqueAbs
    intro A₁ hA₁ ℓ₁ σ τ₁ hkp₁ A₂ hA₂ ℓ₂ τ₂ hkp₂
    rw [habs_fin_eq] at hA₁ hA₂
    have hkp_As_char : ∀ {A : RegionAbs} {ℓ : Loan} {σ' : SymId} {τ : Ty},
        A ∈ As → AbsProj.keyPres ℓ σ' τ ∈ A.projs →
        ∃ r ∈ fd.regions, AbsProj.keyPres ℓ σ' τ ∈ (A_in r).2 := by
      intro A ℓ σ' τ hA hkp
      rw [hAs_eq''] at hA; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_append.mp hkp with h | h
      · exact ⟨r, (List.of_mem_zip hz).2, h⟩
      · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h; cases hp_eq
    rcases List.mem_append.mp hA₁ with hA₁₀ | hA₁s <;> rcases List.mem_append.mp hA₂ with hA₂₀ | hA₂s
    · exact hproj₀.keyPresUniqueAbs A₁ hA₁₀ ℓ₁ σ τ₁ hkp₁ A₂ hA₂₀ ℓ₂ τ₂ hkp₂
    · obtain ⟨r₂, hr₂, hk₂⟩ := hkp_As_char hA₂s hkp₂
      exact absurd rfl ((hkpOk_prop r₂ hr₂ ℓ₂ σ τ₂ hk₂).1 A₁ hA₁₀ ℓ₁ σ τ₁ hkp₁)
    · obtain ⟨r₁, hr₁, hk₁⟩ := hkp_As_char hA₁s hkp₁
      exact absurd rfl ((hkpOk_prop r₁ hr₁ ℓ₁ σ τ₁ hk₁).1 A₂ hA₂₀ ℓ₂ σ τ₂ hkp₂)
    · obtain ⟨r₁, hr₁, hk₁⟩ := hkp_As_char hA₁s hkp₁
      have hcnt1 := (hkpOk_prop r₁ hr₁ ℓ₁ σ τ₁ hk₁).2.1
      clear hproj₀ hkpOk_prop hkp_not_fresh hpo_v hpo_a hpo_rnd hAs_vals hAs_sym hv_fresh_any hAs_fresh_any
      have hc_eq : ∀ {l : List RegionAbs},
          (l.flatMap RegionAbs.projs).countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤ 1 →
          ∀ {B₁ B₂}, B₁ ∈ l → B₂ ∈ l → AbsProj.keyPres ℓ₁ σ τ₁ ∈ B₁.projs → AbsProj.keyPres ℓ₂ σ τ₂ ∈ B₂.projs →
            B₁ = B₂ := by
        intro l hc B₁ B₂ hB₁ hB₂ hk₁' hk₂'
        induction l with
        | nil => cases hB₁
        | cons B Bs ih =>
          rw [List.flatMap_cons, List.countP_append] at hc
          rcases List.mem_cons.mp hB₁ with rfl | hB₁' <;> rcases List.mem_cons.mp hB₂ with rfl | hB₂'
          · rfl
          · exfalso
            have p1 : 0 < B₁.projs.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨_, hk₁', by simp⟩
            have p2 : 0 < (Bs.flatMap RegionAbs.projs).countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨_, List.mem_flatMap.mpr ⟨B₂, hB₂', hk₂'⟩, by simp⟩
            omega
          · exfalso
            have p1 : 0 < B₂.projs.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨_, hk₂', by simp⟩
            have p2 : 0 < (Bs.flatMap RegionAbs.projs).countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨_, List.mem_flatMap.mpr ⟨B₁, hB₁', hk₁'⟩, by simp⟩
            omega
          · exact ih (by omega) hB₁' hB₂'
      have hflat_kp : ∀ (ids : List AbsId) (rs : List RegionVar), ids.length = rs.length →
          ((ids.zip rs).flatMap fun p => (A_in p.2).2 ++ (A_out p.2).2).countP
            (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) =
          (rs.flatMap fun r => (A_in r).2).countP
            (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) := by
        intro ids rs hlen
        induction ids generalizing rs with
        | nil => cases rs with | nil => rfl | cons _ _ => simp at hlen
        | cons id ids ih =>
          cases rs with
          | nil => simp at hlen
          | cons r rs =>
            simp only [List.zip_cons_cons, List.flatMap_cons, List.countP_append]
            have ho : ((A_out r).2).countP
                (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) = 0 :=
              List.countP_eq_zero.mpr fun q hq => by
                obtain ⟨_, _, hp_eq, _⟩ := hpo_p r q hq; simp [hp_eq]
            rw [ho, Nat.add_zero, ih rs (Nat.succ.inj hlen)]
      have hc_As : (As.flatMap RegionAbs.projs).countP
          (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤ 1 := by
        have hfl := hflat_kp absIds fd.regions hlen_a
        rw [hAs_eq'', List.flatMap_map]
        dsimp only [Function.comp_def] at hfl ⊢
        rw [hfl]
        exact hcnt1
      exact congrArg RegionAbs.absId (hc_eq hc_As hA₁s hA₂s hkp₁ hkp₂)
  · -- keyPresUniqueLoan
    intro A hA ℓ σ τ hkp ℓ' τ' hkp'
    rw [habs_fin_eq] at hA
    rcases List.mem_append.mp hA with hA₀ | hAs
    · exact hproj₀.keyPresUniqueLoan A hA₀ ℓ σ τ hkp ℓ' τ' hkp'
    · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
      have hr := (List.of_mem_zip hz).2
      have h_in : AbsProj.keyPres ℓ σ τ ∈ (A_in r).2 := by
        rcases List.mem_append.mp hkp with h | h
        · exact h
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h; cases hp_eq
      have h_in' : AbsProj.keyPres ℓ' σ τ' ∈ (A_in r).2 := by
        rcases List.mem_append.mp hkp' with h | h
        · exact h
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h; cases hp_eq
      have hcnt1 := (hkpOk_prop r hr ℓ σ τ h_in).2.1
      have hsub : ((A_in r).2).countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤ 1 := by
        clear h_in h_in' hkp hkp'
        have hmem_le : ∀ {r' : RegionVar} {rs : List RegionVar} {f : RegionVar → List AbsProj},
            r' ∈ rs → (f r').countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤
              (rs.flatMap f).countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) := by
          intro r' rs f hm
          induction rs with
          | nil => cases hm
          | cons hd tl ih =>
            rw [List.flatMap_cons, List.countP_append]
            rcases List.mem_cons.mp hm with rfl | htl
            · omega
            · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)
        exact Nat.le_trans (hmem_le (f := fun r' => (A_in r').2) hr) hcnt1
      clear hkpOk_prop hcnt1 hkp hkp'
      have h_eq : ∀ {l : List AbsProj} {a b : AbsProj},
          l.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) ≤ 1 →
          a ∈ l → b ∈ l → (match a with | .keyPres _ s _ => s == σ | _ => Bool.false) = Bool.true →
          (match b with | .keyPres _ s _ => s == σ | _ => Bool.false) = Bool.true → a = b := by
        intro l a b hc ha hb hpa hpb
        induction l with
        | nil => cases ha
        | cons x xs ih =>
          simp only [List.countP_cons] at hc
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; simp only [hpa, ↓reduceIte] at hc
            have hp : 0 < xs.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
            omega
          · exfalso; simp only [hpb, ↓reduceIte] at hc
            have hp : 0 < xs.countP (fun q => match q with | .keyPres _ s _ => s == σ | _ => Bool.false) :=
              List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
            omega
          · exact ih (by split at hc <;> omega) ha' hb'
      cases h_eq hsub h_in' h_in (by simp) (by simp); rfl
  · -- keyPresHasMoreProjLoans
    intro A hA ℓ σ τ hkp
    rw [habs_fin_eq] at hA ⊢
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hsum_pb_eq : ∀ {ids : List AbsId} {rs : List RegionVar}, ids.length = rs.length →
        ((ids.zip rs).map fun p => ((A_in p.2).2 ++ (A_out p.2).2).countP
          fun q => q.isProjBorrows && (q.symId == σ)).sum =
        (rs.flatMap fun r => (A_in r).2).countP fun q => q.isProjBorrows && (q.symId == σ) := by
      intro ids rs hlen
      induction ids generalizing rs with
      | nil => cases rs with | nil => rfl | cons _ _ => simp at hlen
      | cons id ids ih =>
        cases rs with
        | nil => simp at hlen
        | cons r rs =>
          rw [List.zip_cons_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
            List.countP_append, List.countP_append]
          have ho : ((A_out r).2.countP fun q => q.isProjBorrows && (q.symId == σ)) = 0 :=
            List.countP_eq_zero.mpr fun q hq => by
              obtain ⟨_, _, rfl, _⟩ := hpo_p r q hq; simp [AbsProj.isProjBorrows]
          rw [ho, Nat.add_zero, ih (Nat.succ.inj hlen)]
    have hAs_pb_eq : (As.map fun B => B.projs.countP fun p => p.isProjBorrows && (p.symId == σ)).sum =
        (fd.regions.flatMap fun r => (A_in r).2).countP fun q => q.isProjBorrows && (q.symId == σ) := by
      rw [hAs_eq'', List.map_map]; exact hsum_pb_eq hlen_a
    rcases List.mem_append.mp hA with hA₀ | hAs
    · have hno_pb : (fd.regions.flatMap fun r => (A_in r).2).countP
          (fun q => q.isProjBorrows && (q.symId == σ)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp hpb
        obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hpb
        rcases ProjInputs.projs_in_abs (hin r hr) p hpr with ⟨σ', τ', rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · obtain ⟨_, hpb⟩ := hpb; subst hpb
          have hm := (projInputs_projs_facts htyped (hin r hr)).1 (.projBorrows σ' τ' [r]) hpr
          simp only [AbsProj.symId] at hm
          have hmem_s := (hsb_args σ').2 hm
          have hval_any : ∀ {v : Val}, valContainsSymB σ' v = Bool.true →
              ∃ t, valContainsAnySymWithTy v σ' t = Bool.true := by
            intro v hv; induction v with
            | symB s t => simp only [valContainsSymB, beq_iff_eq] at hv; exact ⟨t, by simp [valContainsAnySymWithTy, hv]⟩
            | pair a b iha ihb =>
              simp only [valContainsSymB, Bool.or_eq_true] at hv
              rcases hv with ha | hb
              · obtain ⟨t, ht⟩ := iha ha; exact ⟨t, by simp [valContainsAnySymWithTy, ht]⟩
              · obtain ⟨t, ht⟩ := ihb hb; exact ⟨t, by simp [valContainsAnySymWithTy, ht]⟩
            | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
              obtain ⟨t, ht⟩ := ih hv; exact ⟨t, by simpa [valContainsAnySymWithTy] using ht⟩
            | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
            | sym _ _ | ignored _ => simp [valContainsSymB] at hv
          have ⟨τ_any, hany⟩ : ∃ t, stateContainsAnySymWithTy Ω₀ σ' t := by
            rcases mem_stateValSymBs_iff.mp hmem_s with ⟨id, u, hg, hcb⟩ | ⟨B, hB, u, hu, hcb⟩
            · obtain ⟨t, ht⟩ := hval_any hcb; exact ⟨t, .inl ⟨id, u, hg, ht⟩⟩
            · obtain ⟨t, ht⟩ := hval_any hcb; exact ⟨t, .inr ⟨B, hB, u, hu, ht⟩⟩
          exact hproj₀.noKeyPresInValSyms A hA₀ ℓ σ' τ hkp ⟨τ_any, hany⟩
        · simp [AbsProj.isProjBorrows] at hpb
      rw [hAs_pb_eq, hno_pb, Nat.add_zero]
      have h0 := hproj₀.keyPresHasMoreProjLoans A hA₀ ℓ σ τ hkp
      omega
    · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
      have hr := (List.of_mem_zip hz).2
      have h_in : AbsProj.keyPres ℓ σ τ ∈ (A_in r).2 := by
        rcases List.mem_append.mp hkp with h | h
        · exact h
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h; cases hp_eq
      have hlt := (hkpOk_prop r hr ℓ σ τ h_in).2.2.2.2
      rw [habs_n_eq] at hlt
      rw [hAs_pb_eq]
      omega
  · -- noProjBorrowsInValSymBs
    intro A hA σ τ R hpb hm
    rw [habs_fin_eq] at hA
    have hnf : ¬ Ω_n.FreshSym σ := by
      rcases List.mem_append.mp hA with hA₀ | hAs
      · exact fun hf => hf (.inr ⟨A, habs_n_eq ▸ hA₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hpb, by simp [AbsProj.containsSym]⟩⟩)
      · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
        have hr := (List.of_mem_zip hz).2
        rcases List.mem_append.mp hpb with h_in | h_out
        · exact hpb_not_fresh r hr τ R h_in
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h_out; cases hp_eq
    rcases hfin_sb_sub σ hm with hn | hv | ⟨B, hB, w, hw, hcw⟩
    · rcases List.mem_append.mp hA with hA₀ | hAs
      · exact hproj₀.noProjBorrowsInValSymBs A hA₀ σ τ R hpb ((hsb_args σ).1 hn)
      · rw [hAs_eq''] at hAs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hAs
        have hr := (List.of_mem_zip hz).2
        rcases List.mem_append.mp hpb with h_in | h_out
        · have hmem_args := (projInputs_projs_facts htyped (hin r hr)).1 (.projBorrows σ τ R) h_in
          simp only [AbsProj.symId] at hmem_args
          have hnd_p := List.nodup_append.mp hnd_sym
          exact absurd rfl (hnd_p.2.2 σ hn σ hmem_args)
        · obtain ⟨_, _, hp_eq, _⟩ := hpo_p r _ h_out; cases hp_eq
    · exact hnf (by
        have hcs := valContainsSym_of_valContainsSymB hv
        exact ((cw_PO_basic hout).2.2.1 σ).2 (Val.containsSym_iff_countSym_pos.mp hcs) |>.1)
    · exact hnf (by
        have hcs := valContainsSym_of_valContainsSymB hcw
        rcases hAs_vals B hB w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
            ⟨_, σ', τ', rfl, _, _, hfs, _⟩
        · simp [Val.containsSym] at hcs
        · simp [Val.containsSym] at hcs
        · simp [Val.containsSym] at hcs
        · cases htb : τ'.hasBorrows <;> simp [Val.mkSym, htb, Val.containsSym] at hcs <;> exact hcs ▸ hfs)
  · -- projLoansEqUpToRegions
    intro B hB σ τ hst τ' R hpl
    rw [habs_fin_eq] at hB
    rcases hfin_st_cases hst with ⟨hst₀, hnf⟩ | hv | ⟨B_a, hB_a, w, hw, hcw⟩ | ⟨τ_sv, hst₀, heq, _, hnf⟩
    · rcases List.mem_append.mp hB with hB₀ | hBs
      · exact hproj₀.projLoansEqUpToRegions B hB₀ σ τ hst₀ τ' R hpl
      · exact absurd hBs (h_no_As_pl_of_nf hpl hnf)
    · obtain ⟨hfs, _, hpl_eq⟩ := hpo_v σ τ hv
      rcases List.mem_append.mp hB with hB₀ | hBs
      · exact absurd hB₀ (h_no_old_of_fs hpl hfs)
      · rw [hAs_eq''] at hBs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hBs
        rcases List.mem_append.mp hpl with h_in | h_out
        · rcases ProjInputs.projs_in_abs (hin r (List.of_mem_zip hz).2) _ h_in with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        · rw [hpl_eq r τ' R h_out]
    · rw [hAs_eq''] at hB_a; obtain ⟨⟨a_a, r_a⟩, hz_a, rfl⟩ := List.mem_map.mp hB_a
      have hr_a := (List.of_mem_zip hz_a).2
      rcases List.mem_append.mp hw with hw_in | hw_out
      · rcases ProjInputs.vals_in_abs (hin r_a hr_a) w hw_in with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
          simp [valContainsSymBWithTy] at hcw
      · obtain ⟨hfs, _, hno_pl⟩ := hpo_a r_a w σ τ hw_out hcw
        rcases List.mem_append.mp hB with hB₀ | hBs
        · exact absurd hB₀ (h_no_old_of_fs hpl hfs)
        · rw [hAs_eq''] at hBs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hBs
          rcases List.mem_append.mp hpl with h_in | h_out
          · rcases ProjInputs.projs_in_abs (hin r (List.of_mem_zip hz).2) _ h_in with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
          · exact absurd h_out (hno_pl r τ' R)
    · rcases List.mem_append.mp hB with hB₀ | hBs
      · exact (hproj₀.projLoansEqUpToRegions B hB₀ σ τ_sv hst₀ τ' R hpl).trans heq
      · exact absurd hBs (h_no_As_pl_of_nf hpl hnf)
  · -- projLoansRefRegionMatch
    intro B hB σ τ hst τ' R hpl
    rw [habs_fin_eq] at hB
    rcases hfin_st_cases hst with ⟨hst₀, hnf⟩ | hv | ⟨B_a, hB_a, w, hw, hcw⟩ | ⟨τ_sv, hst₀, heq, href, hnf⟩
    · rcases List.mem_append.mp hB with hB₀ | hBs
      · exact hproj₀.projLoansRefRegionMatch B hB₀ σ τ hst₀ τ' R hpl
      · exact absurd hBs (h_no_As_pl_of_nf hpl hnf)
    · obtain ⟨hfs, _, hpl_eq⟩ := hpo_v σ τ hv
      rcases List.mem_append.mp hB with hB₀ | hBs
      · exact absurd hB₀ (h_no_old_of_fs hpl hfs)
      · rw [hAs_eq''] at hBs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hBs
        rcases List.mem_append.mp hpl with h_in | h_out
        · rcases ProjInputs.projs_in_abs (hin r (List.of_mem_zip hz).2) _ h_in with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        · rw [hpl_eq r τ' R h_out]; exact tyRefRegionsMatch_refl R τ
    · rw [hAs_eq''] at hB_a; obtain ⟨⟨a_a, r_a⟩, hz_a, rfl⟩ := List.mem_map.mp hB_a
      have hr_a := (List.of_mem_zip hz_a).2
      rcases List.mem_append.mp hw with hw_in | hw_out
      · rcases ProjInputs.vals_in_abs (hin r_a hr_a) w hw_in with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
          simp [valContainsSymBWithTy] at hcw
      · obtain ⟨hfs, _, hno_pl⟩ := hpo_a r_a w σ τ hw_out hcw
        rcases List.mem_append.mp hB with hB₀ | hBs
        · exact absurd hB₀ (h_no_old_of_fs hpl hfs)
        · rw [hAs_eq''] at hBs; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hBs
          rcases List.mem_append.mp hpl with h_in | h_out
          · rcases ProjInputs.projs_in_abs (hin r (List.of_mem_zip hz).2) _ h_in with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h
          · exact absurd h_out (hno_pl r τ' R)
    · rcases List.mem_append.mp hB with hB₀ | hBs
      · exact tyRefRegionsMatch_of_eqRefRegions heq href
          (hproj₀.projLoansRefRegionMatch B hB₀ σ τ_sv hst₀ τ' R hpl)
      · exact absurd hBs (h_no_As_pl_of_nf hpl hnf)
  · -- noRefInRef
    intro σ τ hst
    rcases hfin_st_cases hst with ⟨hst₀, _⟩ | hv | ⟨B_a, hB_a, w, hw, hcw⟩ | ⟨τ_sv, hst₀, heq, _, _⟩
    · exact hproj₀.noRefInRef σ τ hst₀
    · exact (hpo_v σ τ hv).2.1
    · rw [hAs_eq''] at hB_a; obtain ⟨⟨a_a, r_a⟩, hz_a, rfl⟩ := List.mem_map.mp hB_a
      have hr_a := (List.of_mem_zip hz_a).2
      rcases List.mem_append.mp hw with hw_in | hw_out
      · rcases ProjInputs.vals_in_abs (hin r_a hr_a) w hw_in with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
          simp [valContainsSymBWithTy] at hcw
      · exact (hpo_a r_a w σ τ hw_out hcw).2.1
    · have hnr_sv := hproj₀.noRefInRef σ τ_sv hst₀
      rw [tyNoRefInRef_eq] at hnr_sv ⊢
      exact (eqUpToRegions_noRefInRef heq).symm.trans hnr_sv
  · -- projLoanRegionsNodup
    intro σ
    rw [habs_fin_eq, List.flatMap_append]
    have hAs_flat : (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
        fd.regions.flatMap fun r => ((A_out r).2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions := by
      rw [hAs_eq'']
      clear hproj₀ hkpOk_prop hkp_not_fresh hpb_not_fresh harg_symB_not_fresh hfin_st_cases
      have go_flat : ∀ (ids : List AbsId) (rs : List RegionVar), ids.length = rs.length →
          (∀ r ∈ rs, r ∈ fd.regions) →
          (((ids.zip rs).map fun p => RegionAbs.mk p.1 [p.2] ((A_in p.2).1 ++ (A_out p.2).1)
            ((A_in p.2).2 ++ (A_out p.2).2) [] []).flatMap fun A =>
              (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          rs.flatMap fun r => ((A_out r).2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions := by
        intro ids rs hlen hsub
        induction ids generalizing rs with
        | nil => cases rs with | nil => rfl | cons _ _ => simp at hlen
        | cons id ids ih =>
          cases rs with
          | nil => simp at hlen
          | cons r rs =>
            simp only [List.zip_cons_cons, List.map_cons, List.flatMap_cons, List.filter_append,
              List.flatMap_append]
            have hin_z : ((A_in r).2.filter fun p => p.isProjLoans && (p.symId == σ)) = [] :=
              List.filter_eq_nil_iff.mpr fun p hp => by
                rcases ProjInputs.projs_in_abs (hin r (hsub r (.head _))) p hp with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;>
                  simp [AbsProj.isProjLoans]
            rw [hin_z, List.flatMap_nil, List.nil_append, ih rs (Nat.succ.inj hlen) (fun r' hr' => hsub r' (.tail _ hr'))]
      exact go_flat absIds fd.regions hlen_a (fun _ h => h)
    rw [hAs_flat, List.nodup_append]
    refine ⟨hproj₀.projLoanRegionsNodup σ, hpo_rnd σ, fun r₀ hr₀ r₁ hr₁ heq => ?_⟩
    subst heq
    obtain ⟨A₀, hA₀, hA₀_r⟩ := List.mem_flatMap.mp hr₀
    obtain ⟨p₀, hp₀, hp₀_r⟩ := List.mem_flatMap.mp hA₀_r
    obtain ⟨hp₀_m, hp₀_b⟩ := List.mem_filter.mp hp₀
    simp only [Bool.and_eq_true, beq_iff_eq] at hp₀_b
    obtain ⟨r', hr', h_out⟩ := List.mem_flatMap.mp hr₁
    obtain ⟨p₁, hp₁, _⟩ := List.mem_flatMap.mp h_out
    obtain ⟨hp₁_m, hp₁_b⟩ := List.mem_filter.mp hp₁
    simp only [Bool.and_eq_true, beq_iff_eq] at hp₁_b
    obtain ⟨σ₁, τ₁, rfl, hfs₁, _⟩ := hpo_p r' p₁ hp₁_m
    simp only [AbsProj.symId] at hp₁_b
    obtain ⟨_, hσ₁⟩ := hp₁_b; subst hσ₁
    have hnf : ¬ Ω_n.FreshSym σ₁ := fun hf => hf (.inr ⟨A₀, habs_n_eq ▸ hA₀, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      refine .inr ⟨p₀, hp₀_m, ?_⟩
      cases p₀ with
      | projLoans _ _ _ =>
        simp only [AbsProj.isProjLoans, AbsProj.symId] at hp₀_b
        obtain ⟨_, hσ₀⟩ := hp₀_b; subst hσ₀; simp [AbsProj.containsSym]
      | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        simp [AbsProj.isProjLoans] at hp₀_b⟩)
    exact hnf hfs₁

private theorem instSig_inProjs_containsSym {Ω : LLBCSharp.State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {paramKP : List (Nat × List RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (_hinst : InstSig Ω regions paramTys argVals retTy paramKP As v_out) :
    ∀ (A_in A_out : RegionVar → List Val × List AbsProj) (absIds : List AbsId),
      As = (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1, projs := (A_in ρ).2 ++ (A_out ρ).2 }) →
      (∀ r ∈ regions, ProjInputs r paramKP 0 argVals paramTys (A_in r).1 (A_in r).2) →
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true →
      InstSig.keyPresOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true →
      ∀ r ∈ regions, ∀ p ∈ (A_in r).2, Ω.containsSym p.symId := by
  intro A_in A_out absIds _ hin hpart hkpOk r hr p hp
  let inProjs := regions.flatMap (fun ρ => (A_in ρ).2)
  have hinP : p ∈ inProjs := List.mem_flatMap.mpr ⟨r, hr, hp⟩
  rcases ProjInputs.projs_in_abs (hin r hr) p hp with ⟨σ, τ, rfl, _⟩ | ⟨ℓ, σ, τ, rfl, _⟩
  · dsimp only [AbsProj.symId]
    have hfm : σ ∈ inProjs.filterMap (fun | .projBorrows s _ _ => some s | _ => none) :=
      List.mem_filterMap.mpr ⟨.projBorrows σ τ [r], hinP, rfl⟩
    have hmem_bs : σ ∈ dedupSymsAux [] (inProjs.filterMap fun | .projBorrows s _ _ => some s | _ => none) :=
      mem_dedupSymsAux.mpr ⟨hfm, by simp⟩
    have hall_p := List.all_eq_true.mp hpart σ hmem_bs
    let bs := inProjs.filterMap fun
      | .projBorrows σ' τ' R' => if σ' == σ then some (τ', R') else none | _ => none
    let ls := Ω.abs.flatMap fun A => A.projs.filterMap fun
      | .projLoans σ' τ' R' => if σ' == σ then some (τ', R') else none | _ => none
    have hmem_b : (τ, [r]) ∈ bs := List.mem_filterMap.mpr ⟨.projBorrows σ τ [r], hinP, by simp⟩
    have hne_ls : ls ≠ [] := fun hls_nil => by
      cases hbs : bs with
      | nil => rw [hbs] at hmem_b; cases hmem_b
      | cons b bs' =>
        change matchProjLists bs ls = Bool.true at hall_p
        rw [hbs, hls_nil] at hall_p
        cases hall_p
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ls hne_ls
    obtain ⟨B, hB, hfm_x⟩ := List.mem_flatMap.mp hx
    obtain ⟨q, hq, hq_eq⟩ := List.mem_filterMap.mp hfm_x
    cases q with
    | projLoans σ' τ' R' =>
      by_cases heq : σ' = σ
      · subst heq
        exact .inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.projLoans σ' τ' R', hq, by simp [AbsProj.containsSym]⟩⟩
      · simp [beq_false_of_ne heq] at hq_eq
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hq_eq
  · dsimp only [AbsProj.symId]
    have hall_k := List.all_eq_true.mp hkpOk (.keyPres ℓ σ τ) hinP
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall_k
    have hpos : 0 < (Ω.abs.map fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum := by
      omega
    obtain ⟨B, hB, hcnt⟩ := exists_mem_of_sum_map_pos hpos
    obtain ⟨q, hq, hqp⟩ := List.countP_pos_iff.mp hcnt
    simp only [Bool.and_eq_true, beq_iff_eq] at hqp
    cases q with
    | projLoans σ' τ' R' =>
      obtain ⟨_, hqp2⟩ := hqp
      dsimp only [AbsProj.symId] at hqp2; subst hqp2
      exact .inr ⟨B, hB, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨.projLoans σ' τ' R', hq, by simp [AbsProj.containsSym]⟩⟩
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.isProjLoans] at hqp

private theorem absMutLoanInputs_eq_map_id {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L' : Loan → LLBC.Loan} :
    ∀ {xs : List (Loan × Ty)} {hvs : List DataVal},
      absMutLoanInputs (GF := GF) γt L' xs hvs =
        absMutLoanInputs (GF := GF) γt id (xs.map fun p => (L' p.1, p.2)) hvs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [List.map_cons, absMutLoanInputs]
    rw [absMutLoanInputs_eq_map_id (xs := rest) (hvs := hvs)]; rfl

private theorem shrTokAt_perm (r : RegionVar)
    {xs ys : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} (hp : xs.Perm ys) :
    (shrTokAt r xs).Perm (shrTokAt r ys) :=
  List.Perm.map _ (List.Perm.filter _ hp)

private theorem absProjShrInputs_of_noProjLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isProjLoans = Bool.false) →
      absProjShrInputs (hlc := hlc) (GF := GF) γt S_sym ps ⊣⊢ (emp : IProp GF)
  | [], _ => .rfl
  | p :: ps, hn => by
    have ih := absProjShrInputs_of_noProjLoans (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps) fun q hq => hn q (.tail _ hq)
    cases p with
    | projLoans _ _ _ => have := hn _ (.head _); simp [AbsProj.isProjLoans] at this
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih

private theorem absProjShrOutputs_of_noProjBorrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj}, (∀ p ∈ ps, p.isProjBorrows = Bool.false) →
      absProjShrOutputs (hlc := hlc) (GF := GF) γt S_sym ps ⊣⊢ (emp : IProp GF)
  | [], _ => .rfl
  | p :: ps, hn => by
    have ih := absProjShrOutputs_of_noProjBorrows (hlc := hlc) (GF := GF) (γt := γt) (S_sym := S_sym) (ps := ps) fun q hq => hn q (.tail _ hq)
    cases p with
    | projBorrows _ _ _ => have := hn _ (.head _); simp [AbsProj.isProjBorrows] at this
    | projLoans _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih

private theorem OwnIntermWith.symBs_nodup {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List Loan} {symBs_held : List SymId}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
    ⌜(stateValSymBs Ω ++ symBs_held).Nodup⌝ ∗
      OwnIntermWith γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ := by
  unfold OwnIntermWith
  iintro ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %h8, %h9, %h10, %h11, %h12, %h13, %h14, %h15⟩, Hrest⟩
  isplitl []; · ipureintro; exact h2
  isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  iexact Hrest

private theorem callSymbolic_ownAbsList {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {fracsReq' fracsOut' : AbsId → FracMap} {ρ_abs : SemEnv Eff}
    {Ω_n : LLBCSharp.State} {fd : FunDecl} {argVals : List Val}
    {v_out : Val} {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {absIds : List AbsId} {A_in A_out : RegionVar → List Val × List AbsProj}
    {effBackHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeaf} {shrs : List RetShrLeaf} {syms : List RetSymLeaf} {symBs : List RetSymBLeaf}
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → (!fd.emitBack) = Bool.true)
    (hlen_a : absIds.length = fd.regions.length)
    (hlen_eff : effBackHVs.length = fd.regions.length)
    (hperm_all : allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin : ∀ r ∈ fd.regions, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd)
      (A_in r).1 (A_in r).2)
    (hb : RetOutBundle fd.retTy v_out A_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hflat_in : ∀ r ∈ fd.regions, (A_in r).1.flatMap Val.flattenProjInput = (A_in r).1)
    (hgetBack_q : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2)
    (hS_sym_in_all : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, S_sym' p.symId = S_sym p.symId)
    (hS_sym'_b : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hL_e : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_e : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hLS_in : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1 ∧ S' x.2.1 = S x.2.1)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hreq_q_all : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), fracsReq' q.1 =
      shrFold ((shrs.filter fun e => e.ρ == q.2.1).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
    (hout_q_all : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), fracsOut' q.1 =
      shrFold (inShrs.filter fun x => x.1 == q.2.1))
    (hpm_out : ∀ r (S_sym1 : SymCtx), (∀ b ∈ symBs, S_sym1 b.σ = some b.real) →
      ∀ hvs, hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length →
        absProjMutInputs (GF := GF) γt S_sym1 (A_out r).2 hvs ⊢
          concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc) hvs)
    (hps_out : ∀ r (S_sym1 : SymCtx), (∀ b ∈ symBs, S_sym1 b.σ = some b.real) →
      absProjShrInputs (GF := GF) γt S_sym1 (A_out r).2 ⊢
        rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeaf.shrRets)) ∗
          concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc))
    (h_projMutOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ hvs, hvs.length = ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        concreteProjMut (GF := GF) γt r ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
          absProjMutOutputs γt S_sym ps_in hvs)
    (h_projShrOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((ps.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs γt S_sym ps_in)
    (hent1 : ∀ r ∈ fd.regions,
      let A_vals := (A_in r).1.flatMap Val.flattenProjInput ++ (A_out r).1
      let A_projs := (A_in r).2 ++ (A_out r).2
      (A_vals.flatMap activeLoanMutTys).map (fun p => (L' p.1, p.2)) = llbcLoansAt r fd.retTy v_ret_llbc ∧
      (A_vals.flatMap activeBorrowMutTys).map (fun p => (L' p.1, p.2)) =
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) ∧
      List.Forall₂ (fun kp sl =>
        kp.1 = L' sl.1 ∧ kp.2.1 = sl.2 ∧
        match kp.2.2 with
        | none => absProjKeyPresFor? sl.1 A_projs = none
        | some (v_in_l, shr_in) =>
            ∃ σ_old r_old, absProjKeyPresFor? sl.1 A_projs = some (σ_old, sl.2) ∧
              S_sym' σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
        (llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 fd.params arg_llbcs)
        (A_vals.flatMap activeBorrowMutTys) ∧
      (A_projs.filterMap AbsProj.projLoansSlotData?).length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length ∧
      (A_projs.filterMap AbsProj.projBorrowsSlotData?).length =
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length ∧
      (∀ ℓ, (shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).isSome =
        Bool.true → A_vals.any (Val.containsLoanShr ℓ) = Bool.true) ∧
      (∀ ℓ, (shrFold (inShrs.filter fun x => x.1 == r) ℓ).isSome = A_vals.any (Val.containsBorrowShrRes ℓ))) :
    ([∗list] p ∈ fd.regions.zip effBackHVs,
      ConcreteAbsInterpProjG (GF := GF) γt E p.1
        (llbcLoansAt p.1 fd.retTy v_ret_llbc)
        (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
        (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
        (llbcBorrowsOutKPListAt p.1 fd.paramKeyPreserving 0 fd.params arg_llbcs)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) ⊢
      OwnAbsList γt E L' S' S_sym' ρ_abs fracsReq' fracsOut'
        ((absIds.zip fd.regions).map fun p =>
          { absId := p.1, regions := [p.2], vals := (A_in p.2).1 ++ (A_out p.2).1,
            projs := (A_in p.2).2 ++ (A_out p.2).2 }) := by
  let absMk : RegionVar → RegionAbs := fun r =>
    RegionAbs.mk 0 [r] ((A_in r).1 ++ (A_out r).1) ((A_in r).2 ++ (A_out r).2) [] []
  let loansInFn := fun r => llbcLoansAt r fd.retTy v_ret_llbc
  let projMutInFn := fun r => llbcMutProjSlotsAt r fd.retTy v_ret_llbc
  let projShrInFn := fun r => adtShrSlotsAt r fd.retTy v_ret_llbc
  let borrowsOutKPFn := fun r => llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 fd.params arg_llbcs
  let projMutOutFn := fun r => (fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2
  let projShrOutFn := fun r => (fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2
  let shrInFn := fun r => shrTokAt r shrRets
  let shrOutFn := fun r => shrTokAt r allShrs
  suffices hlist : ([∗list] p ∈ fd.regions.zip effBackHVs,
      ConcreteAbsInterpProjG (GF := GF) γt E p.1
        (loansInFn p.1) (projMutInFn p.1) (projShrInFn p.1)
        (borrowsOutKPFn p.1) (projMutOutFn p.1) (projShrOutFn p.1)
        (shrInFn p.1) (shrOutFn p.1) p.2 (!fd.emitBack)) ⊢
      OwnAbsList γt E L' S' S_sym' ρ_abs fracsReq' fracsOut'
        ((absIds.zip fd.regions).map fun p => { absMk p.2 with absId := p.1 }) by
    have heq_as : ((absIds.zip fd.regions).map fun p => { absMk p.2 with absId := p.1 }) =
        ((absIds.zip fd.regions).map fun p =>
          { absId := p.1, regions := [p.2], vals := (A_in p.2).1 ++ (A_out p.2).1,
            projs := (A_in p.2).2 ++ (A_out p.2).2 }) :=
      List.map_congr_left fun _ _ => rfl
    dsimp only [loansInFn, projMutInFn, projShrInFn, borrowsOutKPFn, projMutOutFn, projShrOutFn,
      shrInFn, shrOutFn] at hlist
    rw [heq_as] at hlist
    exact hlist
  refine concreteAbsInterpProjG_list_to_ownAbsList (hlc := hlc) (GF := GF) (Eff := Eff)
    (γt := γt) (E := E) (L' := L') (S' := S') (S_sym := S_sym')
    (ρ_abs := ρ_abs) (fracsReq' := fracsReq') (fracsOut' := fracsOut')
    (loansInFn := loansInFn) (projMutInFn := projMutInFn) (projShrInFn := projShrInFn)
    (borrowsOutKPFn := borrowsOutKPFn) (projMutOutFn := projMutOutFn) (projShrOutFn := projShrOutFn)
    (shrInFn := shrInFn) (shrOutFn := shrOutFn)
    (absMk := absMk) (calleePureShr := !fd.emitBack) hpure hlen_a hlen_eff ?_
  intro q hq
  let A : RegionAbs := { absMk q.2.1 with absId := q.1 }
  have hr : q.2.1 ∈ fd.regions := (List.of_mem_zip (List.of_mem_zip hq).2).1
  have hflat_r := hflat_in q.2.1 hr
  have hA_vals_eq : A.vals = (A_in q.2.1).1.flatMap Val.flattenProjInput ++ (A_out q.2.1).1 := by
    dsimp only [A, absMk]; rw [hflat_r]
  have hA_projs_eq : A.projs = (A_in q.2.1).2 ++ (A_out q.2.1).2 := rfl
  obtain ⟨hm_eq, _, hkp_eq, hprojL_eq, hprojB_eq, hqd_r, hfd_r⟩ := hent1 q.2.1 hr
  have hreq_q := hreq_q_all q hq
  have hout_q := hout_q_all q hq
  have hin_noPL : ∀ p ∈ (A_in q.2.1).2, p.isProjLoans = Bool.false := fun p hp => by
    rcases ProjInputs.projs_in_abs (hin q.2.1 hr) p hp with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have hout_noPB : ∀ p ∈ (A_out q.2.1).2, p.isProjBorrows = Bool.false := fun p hp => by
    obtain ⟨_, _, rfl, _⟩ := hb.out_projs_wf q.2.1 p hp; rfl
  have hm_eq' : (regionAbsLoanMutTys A).map (fun p => (L' p.1, p.2)) = llbcLoansAt q.2.1 fd.retTy v_ret_llbc := by
    dsimp only [regionAbsLoanMutTys]; rw [hA_vals_eq]; exact hm_eq
  have hml : (llbcLoansAt q.2.1 fd.retTy v_ret_llbc).length = A.numLoansMut := by
    rw [← hm_eq', List.length_map, regionAbsLoanMutTys_length A]
  have hbl : A.numBorrowsMut = (llbcBorrowsOutKPListAt q.2.1 fd.paramKeyPreserving 0 fd.params arg_llbcs).length := by
    rw [← regionAbsBorrowMutTys_length A]
    dsimp only [regionAbsBorrowMutTys]; rw [hA_vals_eq]; exact hkp_eq.length_eq.symm
  refine ⟨hgetBack_q q hq, ?_, ?_, ?_, hml, hbl, hprojL_eq, hprojB_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hs; rw [hreq_q] at hs
    dsimp only [RegionAbs.containsLoanShr, absMk]; rw [← hflat_r]; exact hqd_r ℓ hs
  · intro ℓ; rw [hout_q]
    dsimp only [RegionAbs.containsBorrowShrRes, absMk]; rw [← hflat_r]; exact hfd_r ℓ
  · intro hvs
    rw [absMutLoanInputs_eq_map_id, hm_eq']
  · intro hvs _
    dsimp only [regionAbsBorrowMutTys]; rw [hA_vals_eq, hA_projs_eq]
    exact concreteAbsMutOutputsKP_ent_absMutBorrowOutputsWithKP hkp_eq
  · intro hvs hlen
    rw [hA_projs_eq]
    have h_noPL := absProjMutInputs_of_noProjLoans (GF := GF) (γt := γt) (S_sym := S_sym') hin_noPL
    have happ := absProjMutInputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := (A_in q.2.1).2) (ps₁ := (A_out q.2.1).2) (hvs₀ := []) (hvs₁ := hvs)
      (by rw [h_noPL.1]; rfl)
    rw [List.nil_append] at happ
    refine happ.mp.trans ?_
    refine ((BI.sep_mono h_noPL.2.mp (hpm_out q.2.1 S_sym' hS_sym'_b hvs hlen)).trans BI.emp_sep.mp)
  · intro hvs hlen
    rw [hA_projs_eq]
    have h_in : concreteProjMut (GF := GF) γt q.2.1
        ((fd.params.zip arg_llbcs).flatMap fun q_1 => llbcMutProjSlotsAt q.2.1 q_1.1.2 q_1.2) hvs ⊢
        absProjMutOutputs γt S_sym' (A_in q.2.1).2 hvs := by
      refine (h_projMutOut q.2.1 _ _ fd.params rfl (hin q.2.1 hr) hvs hlen).trans ?_
      exact absProjMutOutputs_congr_symCtx fun σ τ R hp _ =>
        hS_sym_in_all q.2.1 hr _ hp
    have h_out := concreteProjMut_nil_ent_absProjMutOutputs_of_noProjBorrows
      (GF := GF) (γt := γt) (S_sym := S_sym') (r := q.2.1) hout_noPB
    have hout_pb_nil : ((A_out q.2.1).2.filterMap AbsProj.projBorrowsSlotData?) = [] :=
      List.filterMap_eq_nil_iff.mpr fun p hp => by
        obtain ⟨_, _, rfl, _⟩ := hb.out_projs_wf q.2.1 p hp; rfl
    have hlen_in : hvs.length = ((A_in q.2.1).2.filterMap AbsProj.projBorrowsSlotData?).length := by
      rw [hlen, ← hprojB_eq, List.filterMap_append, hout_pb_nil, List.append_nil]
    have happ := absProjMutOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym')
      (ps₀ := (A_in q.2.1).2) (ps₁ := (A_out q.2.1).2) (hvs₀ := hvs) (hvs₁ := []) hlen_in
    rw [List.append_nil] at happ
    iintro Hc
    iapply happ.mpr
    isplitl [Hc]
    · iapply h_in; iexact Hc
    · iapply h_out.2; dsimp only [concreteProjMut]; ipureintro; trivial
  · intro ls_in
    rw [hA_projs_eq, hreq_q]
    iintro ⟨⟨%hls_nd, %hls_cov⟩, Htok, Hpin⟩
    icases (absProjShrInputs_append _ _).mp $$ Hpin with ⟨Hpin_in, Hpin_out⟩
    ihave Hraw_out := hps_out q.2.1 S_sym' hS_sym'_b $$ Hpin_out
    icases Hraw_out with ⟨Hraw_sb, Hproj_ret⟩
    have htok_eq : ((shrs.filter fun e => e.ρ == q.2.1).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)).map
        (fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
        shrTokAt q.2.1 (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) := by
      simp only [shrTokAt, List.filter_map, List.map_map, Function.comp_def]
      refine List.map_congr_left fun e he => ?_
      rw [hL_e e (List.mem_filter.mp he).1]
    ihave Hraw_shrs : rawShrTokBag γt (shrTokAt q.2.1 (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl))) $$ [Htok]
    · rw [← htok_eq]
      iapply (shrTokBag_shrFold_iff_rawShrTokBag hls_nd _ (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have he_m := (List.mem_filter.mp he).1
        have hmem_l : e.ℓ_out ∈ ls_in := hls_cov e.ℓ_out (by
          rw [shrFold_isSome_iff]
          exact ⟨(e.ρ, e.ℓ_out, e.q, e.u_pl), List.mem_map_of_mem he, rfl⟩)
        exact ⟨hmem_l, e.hv, hS_e e he_m⟩)).mp $$ Htok
    isplitl [Hraw_shrs Hraw_sb]
    · iapply (rawShrTokBag_perm (shrTokAt_perm q.2.1 hb.shrRets_perm).symm).mp
      have hshr_at_app : shrTokAt q.2.1 ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
          symBs.flatMap RetSymBLeaf.shrRets) =
          shrTokAt q.2.1 (shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++
          shrTokAt q.2.1 (symBs.flatMap RetSymBLeaf.shrRets) := by
        simp [shrTokAt, List.filter_append, List.map_append]
      rw [hshr_at_app]
      iapply (rawShrTokBag_append _ _).mpr
      iframe Hraw_shrs Hraw_sb
    · iexact Hproj_ret
  · rw [hA_projs_eq, hout_q]
    iintro ⟨Hraw_all, Hproj_in⟩
    have hperm_r := shrTokAt_perm q.2.1 hperm_all
    have hshr_at_app : shrTokAt q.2.1 (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) =
        shrTokAt q.2.1 (inShrs.map fun x => (x.1, L x.2.1, x.2.2)) ++ shrTokAt q.2.1 symShrs := by
      simp [shrTokAt, List.filter_append, List.map_append]
    ihave Hraw_app := (rawShrTokBag_perm hperm_r).mp $$ Hraw_all
    irevert Hraw_app; rw [hshr_at_app]; iintro Hraw_app
    icases (rawShrTokBag_append _ _).mp $$ Hraw_app with ⟨Hraw_in_r, Hraw_sym_r⟩
    let ls_out := dedupLoans ((inShrs.filter fun x => x.1 == q.2.1).map fun x => x.2.1)
    have htok_in_eq : shrTokAt q.2.1 (inShrs.map fun x => (x.1, L x.2.1, x.2.2)) =
        (inShrs.filter fun x => x.1 == q.2.1).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2) := by
      simp only [shrTokAt, List.filter_map, List.map_map, Function.comp_def]
      refine List.map_congr_left fun x hx => ?_
      rw [(hLS_in x (List.mem_filter.mp hx).1).1]
    ihave Hbag_out : shrTokBag γt L' S' (shrFold (inShrs.filter fun x => x.1 == q.2.1)) ls_out $$ [Hraw_in_r]
    · irevert Hraw_in_r; rw [htok_in_eq]; iintro Hraw_in_r
      iapply (shrTokBag_shrFold_iff_rawShrTokBag (dedupLoans_nodup _) _ (fun x hx => by
        have hx_m := (List.mem_filter.mp hx).1
        obtain ⟨hv_s, hS⟩ := (hin_mem x hx_m).2.2
        exact ⟨mem_dedupLoans.mpr (List.mem_map_of_mem hx), hv_s, by rw [(hLS_in x hx_m).2]; exact hS⟩)).mpr $$ Hraw_in_r
    ihave Hpout_in : absProjShrOutputs γt S_sym' (A_in q.2.1).2 $$ [Hraw_sym_r Hproj_in]
    · iapply (absProjShrOutputs_congr_symCtx (S₀ := S_sym) (S₁ := S_sym')
        fun σ τ R hp => hS_sym_in_all q.2.1 hr (.projBorrows σ τ R) hp)
      iapply (h_projShrOut q.2.1 _ _ fd.params rfl (hin q.2.1 hr))
      iframe Hraw_sym_r Hproj_in
    ihave Hpout_out : absProjShrOutputs (GF := GF) γt S_sym' (A_out q.2.1).2 $$ []
    · iapply (absProjShrOutputs_of_noProjBorrows hout_noPB).mpr; ipureintro; trivial
    iexists ls_out
    isplitl []
    · ipureintro
      refine ⟨dedupLoans_nodup _, fun ℓ hℓ => ?_⟩
      obtain ⟨x, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hℓ
      exact mem_dedupLoans.mpr (List.mem_map_of_mem hx)
    isplitl [Hbag_out]; · iexact Hbag_out
    iapply (absProjShrOutputs_append _ _).mpr
    iframe Hpout_in Hpout_out
  · intro w hw
    rcases List.mem_append.mp (show w ∈ (A_in q.2.1).1 ++ (A_out q.2.1).1 from hw) with hw_in | hw_out
    · rcases ProjInputs.vals_in_abs (hin q.2.1 hr) w hw_in with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
    · rcases (hb.out_mem q.2.1 w).mp hw_out with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp only [valNoNestedLoanShr, Val.mkSym]; split <;> rfl
      · rfl

private theorem callSymbolic_push_abs_inst {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv₁ loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool₁ qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_n : LLBCSharp.State} {ρ_n ρ_abs : SemEnv Eff}
    {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeaf} {shrs : List RetShrLeaf} {symBs : List RetSymBLeaf}
    (hρ_sym_eq : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hρ_id_eq : ∀ id v, Ω_n.get? id = some v → v.isBot = Bool.false →
      ρ_abs.getVar (identKey id) = ρ_n.getVar (identKey id))
    (hρ_back_eq : ∀ B ∈ Ω_n.abs, ρ_abs.getBack B.absId = ρ_n.getBack B.absId)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hsymBs_nd : (symBs.map RetSymBLeaf.σ).Nodup)
    (hsb_fs : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeaf.σ))
    (hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)))
    (hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs,
      p.symId ∈ argVals.flatMap valAllSymBs ∨ p.symId ∈ symBs.map RetSymBLeaf.σ)
    (hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId)
    (hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId)
    (hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ))
    (hfold_eq : foldAbsFrac As fracsOut' = shrFold inShrs)
    (hm_fl : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hin_shr : ∀ x ∈ inShrs, Ω_n.containsLoanShr x.2.1)
    (hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeaf.ℓ_out)
    (hAs_lm : ∀ A ∈ As, ∀ ℓ, A.containsLoanMut ℓ = Bool.true → ℓ ∈ muts.map RetMutLeaf.ℓ_out)
    (hfsl_mem : ∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some (Val.mkSym e.σ e.τ))
    (hfsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out →
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ)
    (he_sym_full : ∀ e ∈ shrs, ρ_abs.getVar (.sym e.σ) = some e.hv ∧
      (if e.τ.hasBorrows = Bool.true then
        SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
          ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
      else ShrPlainValTy e.τ e.u_pl e.hv) ∧ e.u_pl.sizeof = e.τ.sizeof)
    (hshrs_nd : (shrs.map RetShrLeaf.ℓ_out).Nodup)
    (hmuts_nd : (muts.map RetMutLeaf.ℓ_out).Nodup)
    (hms_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ℓ ∉ muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out)
    (hnp_n : ∀ A ∈ Ω_n.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv₁ loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool₁ (shrFold inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_n -∗
      OwnAbsList γt E
        (overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
        (overrideShrCtx S shrs) (overrideSymCtx S_sym symBs) ρ_abs fracsReq' fracsOut' As -∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) -∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeaf.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      symRawShrBagOf γt (overrideSymCtx S_sym symBs) (valAllSymBs v_out) ∗
      OwnIntermWith γt E
        (overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
        (overrideShrCtx S shrs) (overrideSymCtx S_sym symBs) uMap bMap fracsEnv₁ loanFracsEnv fracsReq' fracsOut'
        (FracMap.add (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) f_pool₁)
        (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
        qTargets (dedupLoans (ls_pool ++ shrs.map RetShrLeaf.ℓ_out)) (valAllSymBs v_out) L_ext S_ext
        (Ω_n.pushAbsList As) ρ_abs :=
  OwnIntermWith.pushAbsList_call
    (hlc := hlc) (GF := GF) (Eff := Eff) (γt := γt) (E := E) (L := L) (S := S) (S_sym := S_sym)
    (uMap := uMap) (bMap := bMap) (fracsEnv' := fracsEnv₁) (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut) (fracsReq' := fracsReq')
    (fracsOut' := fracsOut') (f_pool' := f_pool₁) (qTargets := qTargets) (ls_pool := ls_pool)
    (inSymBs := argVals.flatMap valAllSymBs) (L_ext := L_ext) (S_ext := S_ext)
    (Ω_n := Ω_n) (ρ_n := ρ_n) (ρ_abs := ρ_abs) (As := As) (v_out := v_out)
    (muts := muts) (shrs := shrs) (symBs := symBs) (inShrs := inShrs)
    hρ_sym_eq hρ_id_eq hρ_back_eq hAs_nd hAs_fresh hsymBs_nd hsb_fs hval_exp_perm hval_split_perm
    hAs_projs_some hreq_old hout_old hreq_new hfold_eq hm_fl he_fl hin_shr hAs_ls_iff hAs_lm
    hfsl_mem hfsl_not he_sym_full hshrs_nd hmuts_nd hms_disj hL_ext_not hnp_n

private theorem callSymbolic_combine3 {GF : BundledGFunctors}
    {I R C B Rv Rp Rs V Q : IProp GF}
    (h1 : C ⊢ B)
    (h2 : R ⊢ Rv ∗ Rp ∗ Rs)
    (h3 : Rv ⊢ V)
    (h4 : ⊢ I -∗ B -∗ Rp -∗ Rs -∗ Q) :
    ⊢ I -∗ R -∗ C -∗ (V ∗ Q) := by
  iintro HI HR HC
  ihave HB := h1 $$ HC
  icases h2 $$ HR with ⟨HRv, HRp, HRs⟩
  ihave HV := h3 $$ HRv
  ihave HQ := h4 $$ HI HB HRp HRs
  iframe HV HQ

private theorem rawShrTokBag_split3 {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {shrs : List RetShrLeaf} {symBs : List RetSymBLeaf}
    (hperm : shrRets.Perm ((shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)) ++ symBs.flatMap RetSymBLeaf.shrRets)) :
    rawShrTokBag (GF := GF) γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeaf.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  iintro Hraw
  ihave Hsplit := (rawShrTokBag_perm (hperm.map _)).mp $$ Hraw
  irevert Hsplit; rw [List.map_append]; iintro Hsplit
  icases (rawShrTokBag_append _ _).mp $$ Hsplit with ⟨Hshrs, HsymBs⟩
  irevert Hshrs; rw [List.map_map]; dsimp only [Function.comp_def]; iintro Hshrs
  icases rawShrTokBag_split_half $$ Hshrs with ⟨Hv, Hp⟩
  iframe Hv Hp HsymBs

private theorem callSymbolic_getBack_zip {Eff : LeanDev.ITree.Effect}
    {Ω_n : LLBCSharp.State} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    {hv_ret : DataVal} {backHVs : List (BackClosure Eff)} {ρ_anon : SemEnv Eff}
    {absIds : List AbsId} {A_in A_out : RegionVar → List Val × List AbsProj}
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hlen_a : absIds.length = fd.regions.length)
    (had_nd : absIds.Nodup)
    (hAs_eq : As = (absIds.zip fd.regions).map fun p =>
      { absId := p.1, regions := [p.2], vals := (A_in p.2).1 ++ (A_out p.2).1,
        projs := (A_in p.2).2 ++ (A_out p.2).2 })
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0)) :
    let hasMut := fd.hasMutSignature
    let ρ_backs := if hasMut then
      match bindCallBacks As backHVs ρ_anon with | some ρb => ρb | none => ρ_anon
      else bindDefaultCallBacks As ρ_anon
    let ρ_abs := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
    let effBackHVs : List (BackClosure Eff) := if hasMut then backHVs else
      As.map fun A => fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy)
    ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2 := by
  intro hasMut ρ_backs ρ_abs effBackHVs q hq
  have hAs_ids : As.map RegionAbs.absId = absIds := by
    rw [hAs_eq, List.map_map]; exact map_fst_zip_eq_of_length_eq hlen_a
  have hAs_nd : (As.map RegionAbs.absId).Nodup := hAs_ids ▸ had_nd
  have hlen_r : As.length = fd.regions.length := by
    rw [hAs_eq, List.length_map, List.length_zip, hlen_a, Nat.min_self]
  have hlen_eff : effBackHVs.length = fd.regions.length := by
    dsimp only [effBackHVs, hasMut]; rw [callSymbolic_effBackHVs_eq hinst hnested]
    cases hm : fd.hasMutSignature
    · simp
    · simp only [hm, ↓reduceIte] at hlen_b ⊢; exact hlen_b
  rw [getBack_bindValSyms]
  obtain ⟨k, hk, hq_eq⟩ := List.mem_iff_getElem.mp hq
  simp only [List.length_zip, hlen_a, hlen_eff, Nat.min_self] at hk
  have hk_a : k < absIds.length := by omega
  have hk_r : k < fd.regions.length := by omega
  have hk_e : k < effBackHVs.length := by omega
  have hk_As : k < As.length := by rw [hlen_r]; exact hk_r
  have hA_abs : (As[k]'hk_As).absId = absIds[k]'hk_a := by simp [hAs_eq]
  rw [← hq_eq, List.getElem_zip, List.getElem_zip]
  dsimp only [ρ_backs]
  split
  · rename_i hm
    have hlen_ab : As.length = backHVs.length := by
      dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte] at hlen_b; exact hlen_r.trans hlen_b.symm
    obtain ⟨ρb, hbind⟩ := bindCallBacks_exists_of_length_eq As backHVs ρ_anon hlen_ab
    rw [hbind]
    have hcb := getBack_bindCallBacks_of_nodup hbind hAs_nd
      (k := k) (A := As[k]'hk_As) (b := backHVs[k]'(by omega))
      (List.getElem?_eq_some_iff.mpr ⟨hk_As, rfl⟩) (List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩)
    rw [hA_abs] at hcb
    dsimp only [effBackHVs]; simp only [hm, ↓reduceIte]; exact hcb
  · rename_i hm
    have hcb := getBack_bindDefaultCallBacks_of_nodup As ρ_anon hAs_nd
      (k := k) (A := As[k]'hk_As) (List.getElem?_eq_some_iff.mpr ⟨hk_As, rfl⟩)
    rw [hA_abs] at hcb
    have hrb : effBackHVs[k]'hk_e = fun _ => .ret ((As[k]'hk_As).borrowMutDataTys.map defaultValOfDataTy) := by
      simp [effBackHVs, hm]
    simpa only [hrb] using hcb

private theorem callSymbolic_foldAbsFrac_out
    {fracsAbsOut : AbsId → FracMap} {regions : List RegionVar} {absIds : List AbsId}
    {As : List RegionAbs} {A_in A_out : RegionVar → List Val × List AbsProj}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hlen_a : absIds.length = regions.length)
    (hnodupR : regions.Nodup)
    (had_nd : absIds.Nodup)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ regions)
    (hAs_eq : As = (absIds.zip regions).map fun p =>
      { absId := p.1, regions := [p.2], vals := (A_in p.2).1 ++ (A_out p.2).1,
        projs := (A_in p.2).2 ++ (A_out p.2).2 }) :
    let outPairs := (absIds.zip regions).map fun p => (p.1, shrFold (inShrs.filter fun x => x.1 == p.2))
    let fracsOut' := overrideAbsFrac fracsAbsOut outPairs
    foldAbsFrac As fracsOut' = shrFold inShrs := by
  intro outPairs fracsOut'
  have hout_fst : outPairs.map Prod.fst = absIds := by
    simp only [outPairs, List.map_map]; exact map_fst_zip_eq_of_length_eq hlen_a
  have hout_nd : (outPairs.map Prod.fst).Nodup := by rw [hout_fst]; exact had_nd
  have hcongr : ∀ l : List (AbsId × RegionVar),
      (∀ p ∈ l, (p.1, shrFold (inShrs.filter fun x => x.1 == p.2)) ∈ outPairs) →
      l.foldr (fun p acc => FracMap.add (fracsOut' p.1) acc) FracMap.empty =
        (l.map Prod.snd).foldr (fun r acc => FracMap.add (shrFold (inShrs.filter fun x => x.1 == r)) acc) FracMap.empty := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.foldr_cons, List.map_cons, fracsOut']
      rw [overrideAbsFrac_mem hout_nd (hl p (.head _)), ih (fun q hq => hl q (.tail _ hq))]
  rw [hAs_eq]; dsimp only [foldAbsFrac]; rw [List.foldr_map]
  rw [hcongr (absIds.zip regions) (fun p hp => List.mem_map_of_mem hp)]
  rw [List.map_snd_zip (by omega)]
  exact foldr_shrFold_filter_eq hnodupR inShrs hin_mem

private theorem callSymbolic_L_ext_not {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {A_out : RegionVar → List Val × List AbsProj}
    {v_out : Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeaf} {shrs : List RetShrLeaf} {syms : List RetSymLeaf} {symBs : List RetSymBLeaf}
    {L_ext : Loan → Option LLBC.Loan}
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hout : ProjOutput Ω_n fd.retTy v_out A_out)
    (hb : RetOutBundle fd.retTy v_out A_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hm_fl : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hdisj : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false) :
    ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ℓ ∉ muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out := fun ℓ ℓ_pl hLe hm => by
  have hor : ∀ {Ω_a Ω_b : LLBCSharp.State} {ops : List Operand} {vs : List Val},
      EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_a.containsLoan ℓ →
        Ω_b.containsLoan ℓ ∨ ∃ v ∈ vs, v.containsLoan ℓ = Bool.true := by
    intro _ _ _ _ ha hc₀; induction ha with
    | nil _ => exact .inl hc₀
    | cons hop _ ih =>
      exact (EvalOp.containsLoan_sub hop hc₀).elim
        (fun h₁ => (ih h₁).imp id fun ⟨v', hm', hc⟩ => ⟨v', .tail _ hm', hc⟩)
        (fun hv => .inr ⟨_, .head _, hv⟩)
  have hvo : v_out.containsLoan ℓ = Bool.true ∧ Ω_n.FreshLoan ℓ := by
    rcases List.mem_append.mp hm with hm_m | hm_e
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm_m
      exact ⟨(ProjOutput.containsLoan_abs_iff hout m.ℓ_out).mp
        ⟨m.ρ, .inl ⟨_, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm', rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩, hm_fl m hm'⟩
    · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hm_e
      exact ⟨(ProjOutput.containsLoan_abs_iff hout e.ℓ_out).mp
        ⟨e.ρ, .inl ⟨_, (hb.out_mem e.ρ _).mpr (.inl ⟨e, he', rfl, rfl⟩), by simp [Val.containsLoan]⟩⟩, he_fl e he'⟩
  rcases hor hargs (hL_ext_dom0 ℓ ℓ_pl hLe) with hn | ⟨v, hv, hvc⟩
  · exact hvo.2 hn
  · rw [hdisj v hv ℓ hvo.1] at hvc; cases hvc

private structure CallPushPure {hlc : HasLC} (γt : LLBC.ThreadId) (GF : BundledGFunctors)
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx)
    (Ω_n : LLBCSharp.State) (ρ₀ ρ_n : SemEnv Eff)
    (fd : FunDecl) (argVals : List Val) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) (hv_p : DataVal)
    (arg_llbcs : List LLBC.Val) (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
    (backHVs effBackHVs : List (BackClosure Eff))
    (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
    (ρ_abs : SemEnv Eff) where
  absIds : List AbsId
  A_in : RegionVar → List Val × List AbsProj
  A_out : RegionVar → List Val × List AbsProj
  muts : List RetMutLeaf
  shrs : List RetShrLeaf
  syms : List RetSymLeaf
  symBs : List RetSymBLeaf
  hlen_a : absIds.length = fd.regions.length
  had_nd : absIds.Nodup
  had_fr : ∀ a ∈ absIds, ¬∃ B ∈ Ω_n.abs, B.absId = a
  hin : ∀ r ∈ fd.regions, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) (A_in r).1 (A_in r).2
  hout : ProjOutput Ω_n fd.retTy v_out A_out
  hdisj : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false
  hAs_eq : As = (absIds.zip fd.regions).map fun p =>
    { absId := p.1, regions := [p.2], vals := (A_in p.2).1 ++ (A_out p.2).1,
      projs := (A_in p.2).2 ++ (A_out p.2).2 }
  hb : RetOutBundle fd.retTy v_out A_out v_ret_llbc hv_ret shrRets muts shrs syms symBs
  hm_fl : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out
  he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out
  hsb_fs : ∀ b ∈ symBs, Ω_n.FreshSym b.σ
  hpm_out : ∀ r (S_sym1 : SymCtx), (∀ b ∈ symBs, S_sym1 b.σ = some b.real) →
    ∀ hvs, hvs.length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length →
      absProjMutInputs (GF := GF) γt S_sym1 (A_out r).2 hvs ⊢
        concreteProjMut γt r (llbcMutProjSlotsAt r fd.retTy v_ret_llbc) hvs
  hps_out : ∀ r (S_sym1 : SymCtx), (∀ b ∈ symBs, S_sym1 b.σ = some b.real) →
    absProjShrInputs (GF := GF) γt S_sym1 (A_out r).2 ⊢
      rawShrTokBag γt (shrTokAt r (symBs.flatMap RetSymBLeaf.shrRets)) ∗
        concreteProjShr γt r (adtShrSlotsAt r fd.retTy v_ret_llbc)
  hval_synth : ∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx) (ρ_abs1 : DataEnv),
    (∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl) →
    (∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl ∧ S' e.ℓ_out = some (e.u_pl, e.hv)) →
    (∀ s ∈ syms, ρ_abs1.lookup? (.sym s.σ) = some s.hv) →
    (∀ b ∈ symBs, S_sym' b.σ = some b.real) →
    rawShrTokBag (GF := GF) γt (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ⊢
      OwnValFrac γt L' S' ρ_abs1
        (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) v_out v_ret_llbc hv_ret S_sym'
  hflat_in : ∀ r ∈ fd.regions, (A_in r).1.flatMap Val.flattenProjInput = (A_in r).1
  hS_sym_in_all : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, overrideSymCtx S_sym symBs p.symId = S_sym p.symId
  habs_fsl_mem : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
    some (Val.mkSym e.σ e.τ) ∧
    (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some (Val.mkSym e.σ e.τ)
  habs_fsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out →
    (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ
  hv_exp_sym : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ
  hent_1 : ∀ r ∈ fd.regions,
    let A_vals := (A_in r).1.flatMap Val.flattenProjInput ++ (A_out r).1
    let A_projs := (A_in r).2 ++ (A_out r).2
    (A_vals.flatMap activeLoanMutTys).map (fun p => (overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) p.1, p.2)) = llbcLoansAt r fd.retTy v_ret_llbc ∧
    (A_vals.flatMap activeBorrowMutTys).map (fun p => (overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) p.1, p.2)) =
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) ∧
    List.Forall₂ (fun kp sl =>
      kp.1 = overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) sl.1 ∧ kp.2.1 = sl.2 ∧
      match kp.2.2 with
      | none => absProjKeyPresFor? sl.1 A_projs = none
      | some (v_in_l, shr_in) =>
          ∃ σ_old r_old, absProjKeyPresFor? sl.1 A_projs = some (σ_old, sl.2) ∧
            overrideSymCtx S_sym symBs σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
      (llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 fd.params arg_llbcs)
      (A_vals.flatMap activeBorrowMutTys) ∧
    (A_projs.filterMap AbsProj.projLoansSlotData?).length = (llbcMutProjSlotsAt r fd.retTy v_ret_llbc).length ∧
    (A_projs.filterMap AbsProj.projBorrowsSlotData?).length =
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length ∧
    (∀ ℓ, (shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).isSome =
      Bool.true → A_vals.any (Val.containsLoanShr ℓ) = Bool.true) ∧
    (∀ ℓ, (shrFold (inShrs.filter fun x => x.1 == r) ℓ).isSome = A_vals.any (Val.containsBorrowShrRes ℓ))
  hent_21 : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeaf.ℓ_out
  hent_22 : ∀ A ∈ As, ∀ ℓ, A.containsLoanMut ℓ = Bool.true → ℓ ∈ muts.map RetMutLeaf.ℓ_out
  hAs_nd : (As.map RegionAbs.absId).Nodup
  hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId
  hlen_r : As.length = fd.regions.length
  hlen_eff : effBackHVs.length = fd.regions.length
  hρ_abs_prog : ∀ x, ρ_abs.getVar (.prog x) = ρ₀.getVar (.prog x)
  hρ_abs_anon_ne : ∀ u', u' ≠ u → ρ_abs.getVar (.anon u') = ρ₀.getVar (.anon u')
  hρ_abs_anon_u : v_p.isBot = Bool.false → ρ_abs.getVar (.anon u) = some hv_p
  hρ_abs_sym_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ₀.getVar (.sym σ)
  hρ_n_sym_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_n.getVar (.sym σ) = ρ₀.getVar (.sym σ)
  hgetBack_q : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2
  hS_sym'_b : ∀ b ∈ symBs, overrideSymCtx S_sym symBs b.σ = some b.real
  hL_m : ∀ m ∈ muts, overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) m.ℓ_out = m.ℓ_pl
  hL_e : ∀ e ∈ shrs, overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) e.ℓ_out = e.ℓ_pl
  hS_e : ∀ e ∈ shrs, overrideShrCtx S shrs e.ℓ_out = some (e.u_pl, e.hv)
  hsy_bind : ∀ s ∈ syms, ρ_abs.getVar (.sym s.σ) = some s.hv
  he_sym_full : ∀ e ∈ shrs, ρ_abs.getVar (.sym e.σ) = some e.hv ∧
    (if e.τ.hasBorrows = Bool.true then
      SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
        ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
    else ShrPlainValTy e.τ e.u_pl e.hv) ∧ e.u_pl.sizeof = e.τ.sizeof
  he_sym_ty : ∀ e ∈ shrs, DataValHasTy e.hv (eraseTyData e.τ)
  hLS_in : ∀ x ∈ inShrs,
    overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) x.2.1 = L x.2.1 ∧
    overrideShrCtx S shrs x.2.1 = S x.2.1
  hAs_ls_inv : ∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ A.vals →
    ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.σ = σ ∧ e.τ = τ'
  hfsl_inv : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
    ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = Val.mkSym e.σ e.τ
  hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeaf.σ)
  hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
    (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs))
  hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs,
    p.symId ∈ argVals.flatMap valAllSymBs ∨ p.symId ∈ symBs.map RetSymBLeaf.σ

private theorem callSymbolic_push_abs_pure {hlc : HasLC} {γt : LLBC.ThreadId}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω_n : LLBCSharp.State} {ρ₀ ρ_n : SemEnv Eff}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {u : Unnamed} {hv_p : DataVal}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {backHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hchg_n : ∀ x, ρ_n.getVar x ≠ ρ₀.getVar x → ∃ σ, x = .sym σ ∧ Ω_n.FreshSym σ)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hty_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hsm_ret : ShrTokMatch shrRets (llbcShrLeaves fd.retTy v_ret_llbc hv_ret))
    (hfa_pi : ∀ r us_in projs_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in projs_in →
      List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
        ((us_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
        (((fd.params.map Prod.snd).zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1 q.2))
    (hfa_kp : ∀ r ps_in_vals projs_in (ps : List (Var × Ty)),
      ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) ps_in_vals projs_in →
      List.Forall₂ (fun kp sl =>
        kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
        match kp.2.2 with
        | none => absProjKeyPresFor? sl.1 projs_in = none
        | some (v_in_l, shr_in) =>
            ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
              S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
        (llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 ps arg_llbcs)
        ((ps_in_vals.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys))
    (hin_bshr : ∀ r us_in ps_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ ℓ, ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hlen_projB : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      (ps_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0)) :
    let hasMut := fd.hasMutSignature
    let ρ_anon := if v_p.isBot = Bool.true then ρ₀ else ρ₀.setVar (.anon u) hv_p
    let ρ_backs := if hasMut then
      match bindCallBacks As backHVs ρ_anon with | some ρb => ρb | none => ρ_anon
      else bindDefaultCallBacks As ρ_anon
    let ρ_abs := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
    let effBackHVs : List (BackClosure Eff) := if hasMut then backHVs else
      As.map fun A => fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy)
    Nonempty (CallPushPure γt GF L S S_sym Ω_n ρ₀ ρ_n fd argVals As v_out v_p u hv_p
      arg_llbcs v_ret_llbc hv_ret backHVs effBackHVs shrRets inShrs ρ_abs) := by
  intro hasMut ρ_anon ρ_backs ρ_abs effBackHVs
  obtain ⟨absIds, A_in, A_out, hlen_a, had_nd, had_fr, _, hin, hout, _, hdisj, hpart, _, hkpOk, hAs_eq⟩ :=
    instSig_proj_checks hinst hnested
  obtain ⟨muts, shrs, syms, symBs, hb, hm_rf, he_rf, hsy_fr, hpm_out, hps_out, hval_synth⟩ :=
    RetOutBundle.exists_of_projOutput (GF := GF) hout hty_ret hsm_ret
  have he_reg : ∀ e ∈ shrs, e.ρ ∈ fd.regions := fun e he => hret_regs e.ρ (he_rf e he).1
  have he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out := fun e he => (he_rf e he).2
  have hm_fl : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out := fun m hm => (hm_rf m hm).2
  have hsb_fs : ∀ b ∈ symBs, Ω_n.FreshSym b.σ := fun b hb_m => by
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp (hb.symB_sub_syms b hb_m)
    injection hsq with h1; exact h1 ▸ hsy_fr s hs
  have he_fs : ∀ e ∈ shrs, Ω_n.FreshSym e.σ := fun e he => by
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp (hb.shr_match e he).2.2.2.1
    injection hsq with h1; exact h1 ▸ hsy_fr s hs
  have hflat_in : ∀ r ∈ fd.regions, (A_in r).1.flatMap Val.flattenProjInput = (A_in r).1 := fun r hr =>
    flatMap_flattenProjInput_eq_of_mem fun w hw => by
      rcases ProjInputs.vals_in_abs (hin r hr) w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hAs_eq_flat : As = (absIds.zip fd.regions).map fun p =>
      RegionAbs.mk p.1 [p.2] ((A_in p.2).1.flatMap Val.flattenProjInput ++ (A_out p.2).1)
        ((A_in p.2).2 ++ (A_out p.2).2) [] [] := by
    rw [hAs_eq]
    refine List.map_congr_left fun p hp => ?_
    rw [hflat_in p.2 (List.of_mem_zip hp).2]
  have hS_sym_in_all : ∀ r ∈ fd.regions, ∀ p ∈ (A_in r).2, overrideSymCtx S_sym symBs p.symId = S_sym p.symId := by
    intro r hr p hp
    have hcon := instSig_inProjs_containsSym hinst A_in A_out absIds hAs_eq hin hpart hkpOk r hr p hp
    exact overrideSymCtx_not_mem fun hm => by
      obtain ⟨b, hb_m, hb_eq⟩ := List.mem_map.mp hm
      exact hsb_fs b hb_m (hb_eq ▸ hcon)
  have habs_fsl := callSymbolic_abs_findSharedLoan? hlen_a hin hb he_reg he_fl
  have hent := callSymbolic_abs_entry_facts hlen_a hin hout hdisj hb he_reg hfa_pi hfa_kp hin_bshr hlen_projB
    (fun r hr ℓ σ τ hp => hS_sym_in_all r hr _ hp)
  have hAs_ids : As.map RegionAbs.absId = absIds := by
    rw [hAs_eq, List.map_map]; exact map_fst_zip_eq_of_length_eq hlen_a
  have hAs_nd : (As.map RegionAbs.absId).Nodup := hAs_ids ▸ had_nd
  have hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact had_fr A.absId (hAs_ids ▸ List.mem_map_of_mem hA) ⟨B, hB, hBid⟩
  have hv_exp_sym := projOutput_expandShrLoans_freshSym hout (hAs_eq_flat ▸ habs_fsl.2.2) he_fs
  have hlen_r : As.length = fd.regions.length := by
    rw [hAs_eq, List.length_map, List.length_zip, hlen_a, Nat.min_self]
  have hlen_eff : effBackHVs.length = fd.regions.length := by
    dsimp only [effBackHVs, hasMut]; rw [callSymbolic_effBackHVs_eq hinst hnested]
    cases hm : fd.hasMutSignature
    · simp
    · simp only [hm, ↓reduceIte] at hlen_b ⊢; exact hlen_b
  have hρ_backs_var : ∀ key, ρ_backs.getVar key = ρ_anon.getVar key := fun key => by
    dsimp only [ρ_backs]
    split
    · rename_i hm
      have hlen_ab : As.length = backHVs.length := by
        dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte] at hlen_b; exact hlen_r.trans hlen_b.symm
      obtain ⟨ρb, hbind⟩ := bindCallBacks_exists_of_length_eq As backHVs ρ_anon hlen_ab
      rw [hbind]; exact getVar_bindCallBacks hbind key
    · exact getVar_bindDefaultCallBacks As ρ_anon key
  have hρ_abs_prog : ∀ x, ρ_abs.getVar (.prog x) = ρ₀.getVar (.prog x) := fun x => by
    rw [getVar_bindValSyms_prog, hρ_backs_var]
    dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
  have hρ_abs_anon_ne : ∀ u', u' ≠ u → ρ_abs.getVar (.anon u') = ρ₀.getVar (.anon u') := fun u' hne => by
    rw [getVar_bindValSyms_anon, hρ_backs_var]
    dsimp only [ρ_anon]; split
    · rfl
    · simp [SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ_abs_anon_u : v_p.isBot = Bool.false → ρ_abs.getVar (.anon u) = some hv_p := fun hnb => by
    rw [getVar_bindValSyms_anon, hρ_backs_var]
    dsimp only [ρ_anon]; simp [hnb, SemEnv.getVar, SemEnv.setVar]
  have hρ_abs_sym_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ₀.getVar (.sym σ) := fun σ hnf => by
    have hnot : (v_out.expandShrLoans As).containsSym σ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hnf (hv_exp_sym σ hc)
    rw [getVar_bindValSyms_sym_of_containsSym_false _ _ _ hnot, hρ_backs_var]
    dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
  have hρ_n_sym_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_n.getVar (.sym σ) = ρ₀.getVar (.sym σ) := fun σ hnf => by
    by_cases heq : ρ_n.getVar (.sym σ) = ρ₀.getVar (.sym σ)
    · exact heq
    · obtain ⟨σ', h1, h2⟩ := hchg_n (.sym σ) heq; cases h1; exact False.elim (hnf h2)
  have hgetBack_q : ∀ q ∈ absIds.zip (fd.regions.zip effBackHVs), ρ_abs.getBack q.1 = some q.2.2 :=
    callSymbolic_getBack_zip hinst hnested hlen_a had_nd hAs_eq hlen_b
  have hS_sym'_b : ∀ b ∈ symBs, overrideSymCtx S_sym symBs b.σ = some b.real := fun b hb_m =>
    overrideSymCtx_mem hb.symBs_nodup hb_m
  have hpairs_nd : (((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))).map Prod.fst).Nodup := by
    rw [show ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))).map Prod.fst =
        muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out from by
      simp [List.map_append, List.map_map, Function.comp_def], List.nodup_append]
    refine ⟨hb.muts_out_nodup, hb.shrs_out_nodup, fun _ ha _ hb' heq => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb'
    exact hb.out_mut_shr_disj m hm e he heq
  have hL_m : ∀ m ∈ muts, overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) m.ℓ_out = m.ℓ_pl :=
    fun m hm => overrideLoanMap_mem hpairs_nd
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun x : RetMutLeaf => (x.ℓ_out, x.ℓ_pl)) hm))
  have hL_e : ∀ e ∈ shrs, overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) e.ℓ_out = e.ℓ_pl :=
    fun e he => overrideLoanMap_mem hpairs_nd
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun x : RetShrLeaf => (x.ℓ_out, x.ℓ_pl)) he))
  have hS_e : ∀ e ∈ shrs, overrideShrCtx S shrs e.ℓ_out = some (e.u_pl, e.hv) :=
    fun e he => overrideShrCtx_mem hb.shrs_out_nodup he
  have hsy_bind : ∀ s ∈ syms, ρ_abs.getVar (.sym s.σ) = some s.hv :=
    (hb.bind_syms As _ fun e he => hAs_eq_flat ▸ (habs_fsl.1 e he).1).1
  have he_sym_full : ∀ e ∈ shrs, ρ_abs.getVar (.sym e.σ) = some e.hv ∧
      (if e.τ.hasBorrows = Bool.true then
        SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
          ∃ b ∈ symBs, b.σ = e.σ ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
      else ShrPlainValTy e.τ e.u_pl e.hv) ∧ e.u_pl.sizeof = e.τ.sizeof := fun e he => by
    obtain ⟨_, _, hsz, hsm, hm⟩ := hb.shr_match e he
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hsm
    injection hsq with h1 hsq; injection hsq with _ h4
    exact ⟨h1 ▸ h4 ▸ hsy_bind s hs, hm, hsz⟩
  have he_sym_ty : ∀ e ∈ shrs, DataValHasTy e.hv (eraseTyData e.τ) := fun e he => by
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp (hb.shr_match e he).2.2.2.1
    injection hsq with _ hsq; injection hsq with h2 h3
    exact h2 ▸ h3 ▸ hb.sym_ty s hs
  have hLS_in : ∀ x ∈ inShrs,
      overrideLoanMap L ((muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))) x.2.1 = L x.2.1 ∧
      overrideShrCtx S shrs x.2.1 = S x.2.1 := fun x hx => by
    have hcl := State.containsLoan_of_containsLoanShr (hin_mem x hx).2.1
    refine ⟨overrideLoanMap_not_mem fun hm => ?_, overrideShrCtx_not_mem fun hm => ?_⟩
    · simp only [List.map_append, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨_, ⟨m, hm', rfl⟩, hm_eq⟩ | ⟨_, ⟨e, he', rfl⟩, he_eq⟩
      · dsimp only at hm_eq; rw [← hm_eq] at hcl; exact hm_fl m hm' hcl
      · dsimp only at he_eq; rw [← he_eq] at hcl; exact he_fl e he' hcl
    · obtain ⟨e, he', he_eq⟩ := List.mem_map.mp hm; rw [← he_eq] at hcl; exact he_fl e he' hcl
  have hAs_ls_inv : ∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ A.vals →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.σ = σ ∧ e.τ = τ' := by
    intro A hA ℓ σ τ' hw
    rw [hAs_eq] at hA; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    rcases List.mem_append.mp hw with hw_in | hw_out
    · rcases ProjInputs.vals_in_abs (hin r (List.of_mem_zip hz).2) _ hw_in with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases (hb.out_mem r _).mp hw_out with ⟨e, he, _, heq⟩ | ⟨_, _, _, heq⟩
      · injection heq with hℓ hv; subst hℓ
        by_cases hb1 : e.τ.hasBorrows <;> by_cases hb2 : τ'.hasBorrows <;>
          simp only [Val.mkSym, hb1, hb2, ↓reduceIte, Bool.false_eq_true] at hv <;>
          cases hv <;> exact ⟨e, he, rfl, rfl, rfl⟩
      · cases heq
  have hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeaf.σ) :=
    hb.valAllSymBs_perm As fun e he => hAs_eq_flat ▸ (habs_fsl.1 e he).1
  have hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)) := by
    have hsplit0 := projOutput_valAllSymBs_expandShrLoans_perm hnodupR hout hret_regs fun r _ ℓ w hw => by
      rcases (hb.out_mem r _).mp hw with ⟨e, he, _, heq⟩ | ⟨_, _, _, heq⟩
      · cases heq; exact hAs_eq_flat ▸ (habs_fsl.1 e he).1
      · cases heq
    have hflat_eq : As.flatMap (fun A => A.vals.flatMap valAllSymBs) =
        fd.regions.flatMap fun r => (A_out r).1.flatMap valAllSymBs := by
      have h_in_nil : ∀ r ∈ fd.regions, (A_in r).1.flatMap valAllSymBs = [] := fun r hr =>
        List.flatMap_eq_nil_iff.mpr fun w hw => by
          rcases ProjInputs.vals_in_abs (hin r hr) w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
      rw [hAs_eq, List.flatMap_map]
      have hcongr : ∀ (ids : List AbsId) (rs : List RegionVar),
          ids.length = rs.length → (∀ r ∈ rs, (A_in r).1.flatMap valAllSymBs = []) →
          ((ids.zip rs).flatMap fun p => ((A_in p.2).1 ++ (A_out p.2).1).flatMap valAllSymBs) =
            rs.flatMap fun r => (A_out r).1.flatMap valAllSymBs := by
        intro ids; induction ids with
        | nil => intro rs hlen _; cases rs with | nil => rfl | cons _ _ => simp at hlen
        | cons a ids ih =>
          intro rs hlen hnil; cases rs with
          | nil => simp at hlen
          | cons r rs =>
            simp only [List.zip_cons_cons, List.flatMap_cons]
            rw [List.flatMap_append, hnil r (.head _), List.nil_append]
            congr 1
            exact ih rs (Nat.succ.inj hlen) fun r' hr' => hnil r' (.tail _ hr')
      exact hcongr absIds fd.regions hlen_a h_in_nil
    rw [hflat_eq]; exact hsplit0
  have hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs,
      p.symId ∈ argVals.flatMap valAllSymBs ∨ p.symId ∈ symBs.map RetSymBLeaf.σ := by
    intro A hA p hp
    rw [hAs_eq] at hA; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
    have hr := (List.of_mem_zip hq).2
    rcases List.mem_append.mp hp with hp_in | hp_out
    · exact .inl (projInputs_projs_mem_valAllSymBs (hin q.2 hr) p hp_in)
    · obtain ⟨b, hb_m, _, _, rfl⟩ := (hb.out_projs_mem q.2 p).mp hp_out
      exact .inr (List.mem_map_of_mem hb_m)
  exact ⟨⟨absIds, A_in, A_out, muts, shrs, syms, symBs,
    hlen_a, had_nd, had_fr, hin, hout, hdisj, hAs_eq, hb, hm_fl, he_fl, hsb_fs,
    hpm_out, hps_out, hval_synth, hflat_in, hS_sym_in_all,
    fun e he => ⟨hAs_eq_flat ▸ (habs_fsl.1 e he).1, hAs_eq_flat ▸ (habs_fsl.1 e he).2⟩,
    fun ℓ hnot => hAs_eq_flat ▸ (habs_fsl.2.1 ℓ hnot).2,
    hv_exp_sym, hent.1, hAs_eq_flat ▸ hent.2.1, hAs_eq_flat ▸ hent.2.2,
    hAs_nd, hAs_fresh, hlen_r, hlen_eff, hρ_abs_prog, hρ_abs_anon_ne, hρ_abs_anon_u,
    hρ_abs_sym_nf, hρ_n_sym_nf, hgetBack_q, hS_sym'_b, hL_m, hL_e, hS_e, hsy_bind,
    he_sym_full, he_sym_ty, hLS_in, hAs_ls_inv, hAs_eq_flat ▸ habs_fsl.2.2,
    hval_exp_perm, hval_split_perm, hAs_projs_some⟩⟩

private def callConcreteAbsPost {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (fd : FunDecl) (arg_llbcs : List LLBC.Val)
    (v_ret_llbc : LLBC.Val) (shrRets allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backHVs : List (BackClosure Eff)) : IProp GF :=
  [∗list] p ∈ fd.regions.zip (if fd.hasMutSignature then backHVs else fd.regions.map fun _ => unitBackITree),
    if fd.hasProjSig then
      ConcreteAbsInterpProjG (GF := GF) (Eff := Eff) γt E p.1
        (llbcLoansAt p.1 fd.retTy v_ret_llbc)
        (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
        (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
        (llbcBorrowsOutKPListAt p.1 fd.paramKeyPreserving 0 fd.params arg_llbcs)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)
    else
      ConcreteAbsInterpG (GF := GF) (Eff := Eff) γt E (llbcLoansAt p.1 fd.retTy v_ret_llbc)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)

private theorem callConcreteAbsPost_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset) (fd : FunDecl) (arg_llbcs : List LLBC.Val)
    (v_ret_llbc : LLBC.Val) (shrRets allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backHVs : List (BackClosure Eff)) :
    callConcreteAbsPost (hlc := hlc) (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs backHVs =
      ([∗list] p ∈ fd.regions.zip (if fd.hasMutSignature then backHVs else fd.regions.map fun _ => unitBackITree),
        if fd.hasProjSig then
          ConcreteAbsInterpProjG (GF := GF) (Eff := Eff) γt E p.1
            (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
            (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
            (llbcBorrowsOutKPListAt p.1 fd.paramKeyPreserving 0 fd.params arg_llbcs)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)
        else
          ConcreteAbsInterpG (GF := GF) (Eff := Eff) γt E (llbcLoansAt p.1 fd.retTy v_ret_llbc)
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) := rfl

private theorem funSpecPost_to_effProjG {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {Ω_n : LLBCSharp.State}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val}
    {shrRets allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {backHVs effBackHVs : List (BackClosure Eff)}
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hlen_p : fd.params.length = arg_llbcs.length)
    (heff : effBackHVs = (if fd.hasMutSignature then backHVs else
      As.map fun A => fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy))) :
    ([∗list] p ∈ fd.regions.zip (if fd.hasMutSignature then backHVs else fd.regions.map fun _ => unitBackITree),
      if fd.hasProjSig then
        ConcreteAbsInterpProjG (GF := GF) (Eff := Eff) γt E p.1
          (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
          (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
          (llbcBorrowsOutKPListAt p.1 fd.paramKeyPreserving 0 fd.params arg_llbcs)
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)
      else
        ConcreteAbsInterpG (GF := GF) (Eff := Eff) γt E (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) ⊢
    ([∗list] p ∈ fd.regions.zip effBackHVs,
      ConcreteAbsInterpProjG (GF := GF) γt E p.1
        (llbcLoansAt p.1 fd.retTy v_ret_llbc)
        (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
        (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
        (llbcBorrowsOutKPListAt p.1 fd.paramKeyPreserving 0 fd.params arg_llbcs)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) := by
  rw [heff, ← callSymbolic_effBackHVs_eq hinst hnested (backHVs := backHVs)]
  cases hpsig : fd.hasProjSig
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact funSpecPost_list_to_projG hpsig hlen_p
  · simp only [↓reduceIte]
    iintro H; iexact H

private theorem callSymbolic_finish_comb {GF : BundledGFunctors}
    {I R C0 C B Rv Rp Rs S_out : IProp GF}
    {P : List RetShrLeaf → Prop}
    {V : (Loan → LLBC.Loan) → ShrCtx → SymCtx → FracMap → IProp GF}
    {Q : (Loan → LLBC.Loan) → ShrCtx → SymCtx → (AbsId → FracMap) → (AbsId → FracMap) →
         FracMap → FracMap → List Loan → IProp GF}
    {L_val : Loan → LLBC.Loan} {S_val : ShrCtx} {S_sym_val : SymCtx}
    {fracsReq_val fracsOut_val : AbsId → FracMap}
    {f_pool_val f_half_val : FracMap} {ls_pool_val : List Loan} {shrs_val : List RetShrLeaf}
    (hC : C0 ⊢ C)
    (h1 : C ⊢ B)
    (h2 : R ⊢ Rv ∗ Rp ∗ Rs)
    (h3 : Rv ⊢ V L_val S_val S_sym_val f_half_val)
    (h4 : ⊢ I -∗ B -∗ Rp -∗ Rs -∗
      (S_out ∗ Q L_val S_val S_sym_val fracsReq_val fracsOut_val f_pool_val f_half_val ls_pool_val))
    (hp : P shrs_val) :
    ⊢ I -∗ R -∗ C0 -∗
      ∃ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx)
        (fracsReq' fracsOut' : AbsId → FracMap)
        (f_pool_abs f_half : FracMap) (ls_pool' : List Loan) (shrs : List RetShrLeaf),
        ⌜P shrs⌝ ∗ V L' S' S_sym' f_half ∗ S_out ∗
          Q L' S' S_sym' fracsReq' fracsOut' f_pool_abs f_half ls_pool' := by
  iintro HI HR HC0
  ihave HC := hC $$ HC0
  ihave HB := h1 $$ HC
  icases h2 $$ HR with ⟨HRv, HRp, HRs⟩
  ihave HV := h3 $$ HRv
  icases h4 $$ HI HB HRp HRs with ⟨HS, HQ⟩
  iexists L_val, S_val, S_sym_val, fracsReq_val, fracsOut_val, f_pool_val, f_half_val, ls_pool_val, shrs_val
  isplitl []; · ipureintro; exact hp
  isplitl [HV]; · iexact HV
  isplitl [HS]; · iexact HS
  iexact HQ

private theorem callSymbolic_push_abs_ownAs {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {Ω_n : LLBCSharp.State} {ρ₀ ρ_n ρ_abs : SemEnv Eff}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {u : Unnamed} {hv_p : DataVal}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {backHVs effBackHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (d : CallPushPure γt GF L S S_sym Ω_n ρ₀ ρ_n fd argVals As v_out v_p u hv_p
      arg_llbcs v_ret_llbc hv_ret backHVs effBackHVs shrRets inShrs ρ_abs)
    (hreq_eq : fracsReq' = overrideAbsFrac fracsAbsReq ((d.absIds.zip fd.regions).map fun p =>
      (p.1, shrFold ((d.shrs.filter fun e => e.ρ == p.2).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))))
    (hout_eq : fracsOut' = overrideAbsFrac fracsAbsOut ((d.absIds.zip fd.regions).map fun p =>
      (p.1, shrFold (inShrs.filter fun x => x.1 == p.2))))
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → (!fd.emitBack) = Bool.true)
    (hperm_all : allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (h_projMutOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ hvs, hvs.length = ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        concreteProjMut (GF := GF) γt r ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
          absProjMutOutputs γt S_sym ps_in hvs)
    (h_projShrOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((ps.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs γt S_sym ps_in) :
    ([∗list] p ∈ fd.regions.zip effBackHVs,
      ConcreteAbsInterpProjG (GF := GF) γt E p.1
        (llbcLoansAt p.1 fd.retTy v_ret_llbc)
        (llbcMutProjSlotsAt p.1 fd.retTy v_ret_llbc)
        (adtShrSlotsAt p.1 fd.retTy v_ret_llbc)
        (llbcBorrowsOutKPListAt p.1 fd.paramKeyPreserving 0 fd.params arg_llbcs)
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
        ((fd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
        (shrTokAt p.1 shrRets) (shrTokAt p.1 allShrs) p.2 (!fd.emitBack)) ⊢
      OwnAbsList γt E
        (overrideLoanMap L ((d.muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (d.shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
        (overrideShrCtx S d.shrs) (overrideSymCtx S_sym d.symBs) ρ_abs fracsReq' fracsOut' As := by
  let reqPairs := (d.absIds.zip fd.regions).map fun p =>
    (p.1, shrFold ((d.shrs.filter fun e => e.ρ == p.2).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
  let outPairs := (d.absIds.zip fd.regions).map fun p => (p.1, shrFold (inShrs.filter fun x => x.1 == p.2))
  have hreq_fst : reqPairs.map Prod.fst = d.absIds := by
    simp only [reqPairs, List.map_map]; exact map_fst_zip_eq_of_length_eq d.hlen_a
  have hout_fst : outPairs.map Prod.fst = d.absIds := by
    simp only [outPairs, List.map_map]; exact map_fst_zip_eq_of_length_eq d.hlen_a
  have hreq_nd : (reqPairs.map Prod.fst).Nodup := by rw [hreq_fst]; exact d.had_nd
  have hout_nd : (outPairs.map Prod.fst).Nodup := by rw [hout_fst]; exact d.had_nd
  have hown_As := callSymbolic_ownAbsList (hlc := hlc) (GF := GF) (γt := γt) (E := E) (L := L)
    (L' := overrideLoanMap L ((d.muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (d.shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
    (S := S) (S' := overrideShrCtx S d.shrs) (S_sym := S_sym) (S_sym' := overrideSymCtx S_sym d.symBs)
    (fracsReq' := fracsReq') (fracsOut' := fracsOut') (ρ_abs := ρ_abs) (Ω_n := Ω_n) (fd := fd)
    hpure d.hlen_a d.hlen_eff hperm_all d.hin d.hb d.hflat_in d.hgetBack_q d.hS_sym_in_all d.hS_sym'_b
    d.hL_e d.hS_e d.hLS_in hin_mem
    (fun q hq => by
      have hp_mem : (q.1, shrFold ((d.shrs.filter fun e => e.ρ == q.2.1).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) ∈ reqPairs :=
        List.mem_map.mpr ⟨(q.1, q.2.1), List.mem_iff_getElem.mpr (by
          obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq
          simp only [List.length_zip, d.hlen_a, d.hlen_eff, Nat.min_self] at hk
          have hlen_a := d.hlen_a; have hlen_eff := d.hlen_eff
          have hka : k < d.absIds.length := by omega
          have hke : k < effBackHVs.length := by omega
          refine ⟨k, by rw [List.length_zip, d.hlen_a]; omega, ?_⟩
          rw [← hqk, List.getElem_zip, List.getElem_zip]; simp [List.getElem_zip]), rfl⟩
      rw [hreq_eq]
      exact overrideAbsFrac_mem hreq_nd hp_mem)
    (fun q hq => by
      have hp_mem : (q.1, shrFold (inShrs.filter fun x => x.1 == q.2.1)) ∈ outPairs :=
        List.mem_map.mpr ⟨(q.1, q.2.1), List.mem_iff_getElem.mpr (by
          obtain ⟨k, hk, hqk⟩ := List.mem_iff_getElem.mp hq
          simp only [List.length_zip, d.hlen_a, d.hlen_eff, Nat.min_self] at hk
          have hlen_a := d.hlen_a; have hlen_eff := d.hlen_eff
          have hka : k < d.absIds.length := by omega
          have hke : k < effBackHVs.length := by omega
          refine ⟨k, by rw [List.length_zip, d.hlen_a]; omega, ?_⟩
          rw [← hqk, List.getElem_zip, List.getElem_zip]; simp [List.getElem_zip]), rfl⟩
      rw [hout_eq]
      exact overrideAbsFrac_mem hout_nd hp_mem)
    d.hpm_out d.hps_out h_projMutOut h_projShrOut d.hent_1
  rw [← d.hAs_eq] at hown_As
  exact hown_As

private theorem callSymbolic_push_abs_hpush {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv₁ loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool₁ qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n : LLBCSharp.State} {ρ₀ ρ_n ρ_abs : SemEnv Eff}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {u : Unnamed} {hv_p : DataVal}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {backHVs effBackHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hρ_ne_n : ∀ y, (∀ σ, y ≠ .sym σ) → ρ_n.getVar y = ρ₀.getVar y)
    (hnodupR : fd.regions.Nodup)
    (hu_n : Ω_n.get? (.unnamed u) = none)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (d : CallPushPure γt GF L S S_sym Ω_n ρ₀ ρ_n fd argVals As v_out v_p u hv_p
      arg_llbcs v_ret_llbc hv_ret backHVs effBackHVs shrRets inShrs ρ_abs)
    (hreq_eq : fracsReq' = overrideAbsFrac fracsAbsReq ((d.absIds.zip fd.regions).map fun p =>
      (p.1, shrFold ((d.shrs.filter fun e => e.ρ == p.2).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))))
    (hout_eq : fracsOut' = overrideAbsFrac fracsAbsOut ((d.absIds.zip fd.regions).map fun p =>
      (p.1, shrFold (inShrs.filter fun x => x.1 == p.2))))
    (hρ_back : ∀ B ∈ Ω_n.abs, ρ_abs.getBack B.absId = ρ_n.getBack B.absId)
    (hnp_n : ∀ A ∈ Ω_n.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv₁ loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool₁ (shrFold inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_n -∗
      OwnAbsList γt E
        (overrideLoanMap L ((d.muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (d.shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
        (overrideShrCtx S d.shrs) (overrideSymCtx S_sym d.symBs) ρ_abs fracsReq' fracsOut' As -∗
      rawShrTokBag γt (d.shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) -∗
      rawShrTokBag γt ((d.symBs.flatMap RetSymBLeaf.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      symRawShrBagOf γt (overrideSymCtx S_sym d.symBs) (valAllSymBs v_out) ∗
      OwnIntermWith γt E
        (overrideLoanMap L ((d.muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (d.shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
        (overrideShrCtx S d.shrs) (overrideSymCtx S_sym d.symBs) uMap bMap fracsEnv₁ loanFracsEnv fracsReq' fracsOut'
        (FracMap.add (shrFold (d.shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) f_pool₁)
        (shrFold (d.shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
        qTargets (dedupLoans (ls_pool ++ d.shrs.map RetShrLeaf.ℓ_out)) (valAllSymBs v_out) L_ext S_ext
        (Ω_n.pushAbsList As) ρ_abs := by
  let reqPairs := (d.absIds.zip fd.regions).map fun p =>
    (p.1, shrFold ((d.shrs.filter fun e => e.ρ == p.2).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
  let outPairs := (d.absIds.zip fd.regions).map fun p => (p.1, shrFold (inShrs.filter fun x => x.1 == p.2))
  have hreq_fst : reqPairs.map Prod.fst = d.absIds := by
    simp only [reqPairs, List.map_map]; exact map_fst_zip_eq_of_length_eq d.hlen_a
  have hout_fst : outPairs.map Prod.fst = d.absIds := by
    simp only [outPairs, List.map_map]; exact map_fst_zip_eq_of_length_eq d.hlen_a
  have hreq_nd : (reqPairs.map Prod.fst).Nodup := by rw [hreq_fst]; exact d.had_nd
  have hout_nd : (outPairs.map Prod.fst).Nodup := by rw [hout_fst]; exact d.had_nd
  have hfold_eq : foldAbsFrac As fracsOut' = shrFold inShrs := by
    rw [hout_eq]; exact callSymbolic_foldAbsFrac_out d.hlen_a hnodupR d.had_nd (fun x hx => (hin_mem x hx).1) d.hAs_eq
  have hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ℓ ∉ d.muts.map RetMutLeaf.ℓ_out ++ d.shrs.map RetShrLeaf.ℓ_out :=
    callSymbolic_L_ext_not hargs hL_ext_dom0 d.hout d.hb d.hm_fl d.he_fl d.hdisj
  exact callSymbolic_push_abs_inst
    (fun σ hnf => (d.hρ_abs_sym_nf σ hnf).trans (d.hρ_n_sym_nf σ hnf).symm)
    (fun id v hget _ => by
      cases id with
      | var x => exact (d.hρ_abs_prog x).trans (hρ_ne_n (.prog x) fun _ h => by cases h).symm
      | unnamed u' =>
        have hne : u' ≠ u := fun h => by rw [h, show Ω_n (.unnamed u) = none from hu_n] at hget; cases hget
        exact (d.hρ_abs_anon_ne u' hne).trans (hρ_ne_n (.anon u') fun _ h => by cases h).symm)
    hρ_back
    d.hAs_nd d.hAs_fresh d.hb.symBs_nodup d.hsb_fs d.hval_exp_perm d.hval_split_perm d.hAs_projs_some
    (fun B hB => by rw [hreq_eq]; exact overrideAbsFrac_not_mem fun hm => d.had_fr B.absId (hreq_fst ▸ hm) ⟨B, hB, rfl⟩)
    (fun B hB => by rw [hout_eq]; exact overrideAbsFrac_not_mem fun hm => d.had_fr B.absId (hout_fst ▸ hm) ⟨B, hB, rfl⟩)
    (fun A hA ℓ => by
      rw [d.hAs_eq] at hA; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
      rw [hreq_eq, overrideAbsFrac_mem hreq_nd (List.mem_map_of_mem hp)]
      exact shrFold_filter_le d.shrs _ ℓ)
    hfold_eq d.hm_fl d.he_fl (fun x hx => (hin_mem x hx).2.1)
    d.hent_21 d.hent_22
    (fun e he => (d.habs_fsl_mem e he).2) d.habs_fsl_not
    d.he_sym_full d.hb.shrs_out_nodup d.hb.muts_out_nodup d.hb.out_mut_shr_disj hL_ext_not hnp_n
    (hlc := hlc) (GF := GF) (Eff := Eff) (γt := γt) (E := E) (L := L) (S := S) (S_sym := S_sym)
    (uMap := uMap) (bMap := bMap) (fracsEnv₁ := fracsEnv₁) (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut) (fracsReq' := fracsReq')
    (fracsOut' := fracsOut') (f_pool₁ := f_pool₁) (qTargets := qTargets) (ls_pool := ls_pool)
    (argVals := argVals) (L_ext := L_ext) (S_ext := S_ext)
    (Ω_n := Ω_n) (ρ_n := ρ_n) (ρ_abs := ρ_abs) (As := As) (v_out := v_out)
    (muts := d.muts) (shrs := d.shrs) (symBs := d.symBs) (inShrs := inShrs)

private def callAbsSynthPost {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (uMap : Unnamed → Option LLBC.Unnamed) (bMap : Var → Option PL.BlockId)
    (fracsEnv₁ loanFracsEnv : Ident → FracMap) (qTargets : FracMap)
    (L_ext : Loan → Option LLBC.Loan) (S_ext : ShrCtx) (S_sym : SymCtx)
    (Ω_n Ω_abs : LLBCSharp.State) (ρ₀ ρ_abs : SemEnv Eff) (dest : Place)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (hv_p : DataVal)
    (v_ret_llbc : LLBC.Val) (hv_ret : DataVal) : IProp GF := iprop(
  ∃ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx)
    (fracsReq' fracsOut' : AbsId → FracMap)
    (f_pool_abs f_half : FracMap) (ls_pool' : List Loan) (shrs : List RetShrLeaf),
    ⌜(ρ_abs.getVar (.prog dest.rootVar) = ρ₀.getVar (.prog dest.rootVar)) ∧
      (∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ₀.getVar (.sym σ)) ∧
      (∀ σ, ¬ Ω_n.FreshSym σ → S_sym' σ = S_sym σ) ∧
      (v_p.isBot = Bool.false → ρ_abs.getVar (.anon u) = some hv_p) ∧
      (∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ) ∧
      (∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ A.vals →
        ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.σ = σ ∧ e.τ = τ') ∧
      (∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
        ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = Val.mkSym e.σ e.τ) ∧
      (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
        some (Val.mkSym e.σ e.τ) ∧ ρ_abs.getVar (.sym e.σ) = some e.hv ∧ DataValHasTy e.hv (eraseTyData e.τ))⌝ ∗
    OwnValFrac γt L' S' ρ_abs.vars f_half v_out v_ret_llbc hv_ret S_sym' ∗
    symRawShrBagOf γt S_sym' (valAllSymBs v_out) ∗
    OwnIntermWith γt E L' S' S_sym' uMap bMap fracsEnv₁ loanFracsEnv fracsReq' fracsOut'
      f_pool_abs f_half qTargets ls_pool' (valAllSymBs v_out) L_ext S_ext Ω_abs ρ_abs)

private theorem callAbsSynthPost_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv₁ loanFracsEnv : Ident → FracMap} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym : SymCtx}
    {Ω_n Ω_abs : LLBCSharp.State} {ρ₀ ρ_abs : SemEnv Eff} {dest : Place}
    {As : List RegionAbs} {v_out v_p : Val} {u : Unnamed} {hv_p : DataVal}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    (L' : Loan → LLBC.Loan) (S' : ShrCtx) (S_sym' : SymCtx)
    (fracsReq' fracsOut' : AbsId → FracMap)
    (f_pool_abs f_half : FracMap) (ls_pool' : List Loan) (shrs : List RetShrLeaf)
    (hp : (ρ_abs.getVar (.prog dest.rootVar) = ρ₀.getVar (.prog dest.rootVar)) ∧
      (∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ₀.getVar (.sym σ)) ∧
      (∀ σ, ¬ Ω_n.FreshSym σ → S_sym' σ = S_sym σ) ∧
      (v_p.isBot = Bool.false → ρ_abs.getVar (.anon u) = some hv_p) ∧
      (∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ) ∧
      (∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ A.vals →
        ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.σ = σ ∧ e.τ = τ') ∧
      (∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
        ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = Val.mkSym e.σ e.τ) ∧
      (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
        some (Val.mkSym e.σ e.τ) ∧ ρ_abs.getVar (.sym e.σ) = some e.hv ∧ DataValHasTy e.hv (eraseTyData e.τ))) :
    OwnValFrac γt L' S' ρ_abs.vars f_half v_out v_ret_llbc hv_ret S_sym' -∗
      symRawShrBagOf γt S_sym' (valAllSymBs v_out) -∗
      OwnIntermWith γt E L' S' S_sym' uMap bMap fracsEnv₁ loanFracsEnv fracsReq' fracsOut'
        f_pool_abs f_half qTargets ls_pool' (valAllSymBs v_out) L_ext S_ext Ω_abs ρ_abs -∗
      callAbsSynthPost (GF := GF) γt E uMap bMap fracsEnv₁ loanFracsEnv qTargets L_ext S_ext S_sym
        Ω_n Ω_abs ρ₀ ρ_abs dest As v_out v_p u hv_p v_ret_llbc hv_ret := by
  iintro Hv Hsb Hint
  unfold callAbsSynthPost
  iexists L', S', S_sym', fracsReq', fracsOut', f_pool_abs, f_half, ls_pool', shrs
  isplitl []; · ipureintro; exact hp
  isplitl [Hv]; · iexact Hv
  isplitl [Hsb]; · iexact Hsb
  iexact Hint

private theorem callSymbolic_push_abs_body {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv₁ loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool₁ qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n Ω_abs : LLBCSharp.State} {ρ₀ ρ_n ρ_abs : SemEnv Eff} {dest : Place}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {u : Unnamed} {hv_p : DataVal}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {backHVs effBackHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (d : CallPushPure γt GF L S S_sym Ω_n ρ₀ ρ_n fd argVals As v_out v_p u hv_p
      arg_llbcs v_ret_llbc hv_ret backHVs effBackHVs shrRets inShrs ρ_abs)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hρ_ne_n : ∀ y, (∀ σ, y ≠ .sym σ) → ρ_n.getVar y = ρ₀.getVar y)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hu_n : Ω_n.get? (.unnamed u) = none)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hlen_p : fd.params.length = arg_llbcs.length)
    (hperm_all : allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (h_projMutOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ hvs, hvs.length = ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        concreteProjMut (GF := GF) γt r ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
          absProjMutOutputs γt S_sym ps_in hvs)
    (h_projShrOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((ps.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs γt S_sym ps_in)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → (!fd.emitBack) = Bool.true)
    (heff : effBackHVs = if fd.hasMutSignature then backHVs else
      As.map fun A => fun _ => .ret (A.borrowMutDataTys.map defaultValOfDataTy))
    (hreq_eq : fracsReq' = overrideAbsFrac fracsAbsReq ((d.absIds.zip fd.regions).map fun p =>
      (p.1, shrFold ((d.shrs.filter fun e => e.ρ == p.2).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))))
    (hout_eq : fracsOut' = overrideAbsFrac fracsAbsOut ((d.absIds.zip fd.regions).map fun p =>
      (p.1, shrFold (inShrs.filter fun x => x.1 == p.2))))
    (hρ_abs_back : ∀ B ∈ Ω_n.abs, ρ_abs.getBack B.absId = ρ_n.getBack B.absId)
    (hnp_n : ∀ A ∈ Ω_n.abs, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv₁ loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool₁ (shrFold inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_n -∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      callConcreteAbsPost (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs backHVs -∗
      callAbsSynthPost (GF := GF) γt E uMap bMap fracsEnv₁ loanFracsEnv qTargets L_ext S_ext S_sym
        Ω_n Ω_abs ρ₀ ρ_abs dest As v_out v_p u hv_p v_ret_llbc hv_ret := by
  have hown_As := callSymbolic_push_abs_ownAs (E := E) (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
    (fracsReq' := fracsReq') (fracsOut' := fracsOut')
    d hreq_eq hout_eq hpure hperm_all hin_mem h_projMutOut h_projShrOut
  have hpush_call := callSymbolic_push_abs_hpush (E := E) (uMap := uMap) (bMap := bMap)
    (fracsEnv₁ := fracsEnv₁) (loanFracsEnv := loanFracsEnv)
    (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
    (fracsReq' := fracsReq') (fracsOut' := fracsOut') (f_pool₁ := f_pool₁)
    (qTargets := qTargets) (ls_pool := ls_pool) (L_ext := L_ext) (S_ext := S_ext)
    hargs hρ_ne_n hnodupR hu_n hL_ext_dom0 hin_mem d hreq_eq hout_eq (fun B hB => hρ_abs_back B hB) hnp_n
  have hval_sub := d.hval_synth
    (overrideLoanMap L ((d.muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (d.shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
    (overrideShrCtx S d.shrs) (overrideSymCtx S_sym d.symBs)
    ρ_abs.vars d.hL_m (fun e he => ⟨d.hL_e e he, d.hS_e e he⟩) d.hsy_bind d.hS_sym'_b
  have hraw_sub := rawShrTokBag_split3 (hlc := hlc) (GF := GF) (γt := γt) d.hb.shrRets_perm
  have h_step : callConcreteAbsPost (hlc := hlc) (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs backHVs ⊢
      OwnAbsList γt E
        (overrideLoanMap L ((d.muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (d.shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
        (overrideShrCtx S d.shrs) (overrideSymCtx S_sym d.symBs) ρ_abs fracsReq' fracsOut' As :=
    (funSpecPost_to_effProjG hinst hnested hlen_p heff).trans hown_As
  rw [← habs] at hpush_call
  iintro Hint Hraw Habs_conc
  icases h_step $$ Habs_conc with Has
  icases hraw_sub $$ Hraw with ⟨Hraw_v, Hraw_ab, Hraw_call⟩
  icases hpush_call $$ Hint Has Hraw_ab Hraw_call with ⟨Hsb, Hint'⟩
  icases hval_sub $$ Hraw_v with Hv_out
  iapply (callAbsSynthPost_intro
    (overrideLoanMap L ((d.muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (d.shrs.map fun e => (e.ℓ_out, e.ℓ_pl))))
    (overrideShrCtx S d.shrs) (overrideSymCtx S_sym d.symBs) fracsReq' fracsOut'
    (FracMap.add (shrFold (d.shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) f_pool₁)
    (shrFold (d.shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)))
    (dedupLoans (ls_pool ++ d.shrs.map RetShrLeaf.ℓ_out)) d.shrs
    ⟨d.hρ_abs_prog dest.rootVar, d.hρ_abs_sym_nf,
      fun σ hnf => overrideSymCtx_not_mem fun hm => by
        obtain ⟨b, hb_m, hb_eq⟩ := List.mem_map.mp hm
        exact hnf (hb_eq ▸ d.hsb_fs b hb_m),
      d.hρ_abs_anon_u,
      d.hv_exp_sym, d.hAs_ls_inv, d.hfsl_inv,
      fun e he => ⟨(d.habs_fsl_mem e he).1, (d.he_sym_full e he).1, d.he_sym_ty e he⟩⟩) $$ Hv_out Hsb Hint'

private theorem callSymbolic_push_abs_and_synth {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv₁ loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool₁ qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n Ω_abs : LLBCSharp.State} {ρ₀ ρ_n : SemEnv Eff} {dest : Place}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {u : Unnamed} {hv_p : DataVal}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {backHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hback_n : ∀ a, ρ_n.getBack a = ρ₀.getBack a)
    (hchg_n : ∀ x, ρ_n.getVar x ≠ ρ₀.getVar x → ∃ σ, x = .sym σ ∧ Ω_n.FreshSym σ)
    (hρ_ne_n : ∀ y, (∀ σ, y ≠ .sym σ) → ρ_n.getVar y = ρ₀.getVar y)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hnp_n : ∀ A ∈ Ω_n.abs, ∀ p ∈ A.projs, p.isPending = Bool.false)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hu_n : Ω_n.get? (.unnamed u) = none)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hlen_p : fd.params.length = arg_llbcs.length)
    (hty_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hsm_ret : ShrTokMatch shrRets (llbcShrLeaves fd.retTy v_ret_llbc hv_ret))
    (hperm_all : allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hfa_pi : ∀ r us_in projs_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in projs_in →
      List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
        ((us_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
        (((fd.params.map Prod.snd).zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1 q.2))
    (hfa_kp : ∀ r ps_in_vals projs_in (ps : List (Var × Ty)),
      ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) ps_in_vals projs_in →
      List.Forall₂ (fun kp sl =>
        kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
        match kp.2.2 with
        | none => absProjKeyPresFor? sl.1 projs_in = none
        | some (v_in_l, shr_in) =>
            ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
              S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
        (llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 ps arg_llbcs)
        ((ps_in_vals.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys))
    (hin_bshr : ∀ r us_in ps_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ ℓ, ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hlen_projB : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      (ps_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)
    (h_projMutOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ hvs, hvs.length = ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        concreteProjMut (GF := GF) γt r ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
          absProjMutOutputs γt S_sym ps_in hvs)
    (h_projShrOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((ps.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs γt S_sym ps_in)
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0))
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → (!fd.emitBack) = Bool.true) :
    let hasMut := fd.hasMutSignature
    let ρ_anon := if v_p.isBot = Bool.true then ρ₀ else ρ₀.setVar (.anon u) hv_p
    let ρ_backs := if hasMut then
      match bindCallBacks As backHVs ρ_anon with | some ρb => ρb | none => ρ_anon
      else bindDefaultCallBacks As ρ_anon
    let ρ_abs := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv₁ loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool₁ (shrFold inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_n -∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      callConcreteAbsPost (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs backHVs -∗
      callAbsSynthPost (GF := GF) γt E uMap bMap fracsEnv₁ loanFracsEnv qTargets L_ext S_ext S_sym
        Ω_n Ω_abs ρ₀ ρ_abs dest As v_out v_p u hv_p v_ret_llbc hv_ret := by
  intro hasMut ρ_anon ρ_backs ρ_abs
  obtain ⟨d⟩ :=
    callSymbolic_push_abs_pure (GF := GF) (γt := γt) (v_p := v_p) (u := u) (hv_p := hv_p)
      hchg_n hinst hnodupR hret_regs hnested hty_ret hsm_ret hfa_pi hfa_kp hin_bshr hin_mem hlen_projB hlen_b
  have hρ_abs_back : ∀ B ∈ Ω_n.abs, ρ_abs.getBack B.absId = ρ_n.getBack B.absId := fun B hB => by
    rw [getBack_bindValSyms, hback_n B.absId]
    have hnot : B.absId ∉ As.map RegionAbs.absId := fun hm => by
      obtain ⟨A, hA, hid⟩ := List.mem_map.mp hm
      exact d.hAs_fresh A hA (hid ▸ List.mem_map_of_mem hB)
    dsimp only [ρ_backs]
    split
    · rename_i hm
      have hlen_ab : As.length = backHVs.length := by
        dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte] at hlen_b; exact d.hlen_r.trans hlen_b.symm
      obtain ⟨ρb, hbind⟩ := bindCallBacks_exists_of_length_eq As backHVs ρ_anon hlen_ab
      rw [hbind, getBack_bindCallBacks_of_not_mem hbind hnot]
      dsimp only [ρ_anon]; split <;> rfl
    · rw [getBack_bindDefaultCallBacks_of_not_mem As ρ_anon hnot]
      dsimp only [ρ_anon]; split <;> rfl
  exact callSymbolic_push_abs_body d hargs hρ_ne_n hinst hnodupR hnested habs hu_n hL_ext_dom0 hlen_p
    hperm_all hin_mem h_projMutOut h_projShrOut hpure rfl rfl rfl hρ_abs_back hnp_n

private structure CallPostPure
    (Ω_n Ω_abs Ω' : LLBCSharp.State) (dest : Place) (h : Hole) (u : Unnamed)
    (fd : FunDecl) (v_p v_out : Val) (As : List RegionAbs) where
  hpwf_fin : PartialStateWF (Ω'.set (.unnamed u) v_p)
  hu_fin : (Ω'.set (.unnamed u) v_p).UniqueLoanShr
  hclean_fin : (Ω'.set (.unnamed u) v_p).LoanShrClean
  hAs_wf : ∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true ∧
    ∀ σ, w.containsSym σ = Bool.true → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false ∧
      ∃ ℓ τ, w = .loanShr ℓ (Val.mkSym σ τ) ∧ valHasBorrowShrWithTy ℓ τ v_out = Bool.true
  hu_abs : Ω_abs.UniqueLoanShr
  hnotAbs : h.insideAbs = Bool.false
  henv_bor_fin : (Ω'.set (.unnamed u) v_p).EnvBorrowsHaveLoan
  hshr_bor_fin : (Ω'.set (.unnamed u) v_p).SharedLoansBorrowsHaveLoan
  A_out : RegionVar → List Val × List AbsProj
  hout : ProjOutput Ω_n fd.retTy v_out A_out
  hv_nosh : valHasNoLoanShr v_out = Bool.true
  hv_lmut : ∀ ℓ, v_out.containsLoanMut ℓ = Bool.false
  hlen_r : As.length = fd.regions.length
  v_root : Val
  hroot_abs : Ω_abs (.var dest.rootVar) = some v_root
  hv_look : v_root.lookup (holeToValHole h) = some v_p
  hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false
  w_root : Val
  hv_upd_sharp : v_root.update (holeToValHole h) v_out = some w_root
  hΩ'_eq : Ω' = Ω_abs.set (.var dest.rootVar) w_root
  hu_abs_none : Ω_abs.get? (.unnamed u) = none
  hres_n : ResolvePlace Ω_n .mut dest h
  hroot_n : Ω_n (.var dest.rootVar) = some v_root
  hu_n : Ω_n.get? (.unnamed u) = none

private theorem callSymbolic_post_assign_pure {Eff : LeanDev.ITree.Effect}
    {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {ρ₀ : SemEnv Eff}
    {dest : Place} {args : List Operand} {fd : FunDecl} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    (hwf₀ : ReorgWF Ω₀ ρ₀) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    Nonempty (CallPostPure Ω_n Ω_abs Ω' dest h u fd v_p v_out As) := by
  obtain ⟨hpwf_fin, hu_fin, hclean_fin, _, _, hAs_wf⟩ :=
    call_assign_wf_gen hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hargs hinst hnodupR hnested habs hres hlook hupd hfresh
  obtain ⟨henv_bor_n, hshr_bor_n, _, _⟩ :=
    EvalArgs.preserves_borrowsHaveLoan hargs hwf₀.uniqueLoanShr hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan
  obtain ⟨henv_bor_abs, hshr_bor_abs, _, hv_bor_out⟩ :=
    InstSig.preserves_borrowsHaveLoan hinst hret_regs henv_bor_n hshr_bor_n
  have hu_abs : Ω_abs.UniqueLoanShr :=
    habs ▸ (call_pushAbsList_wf_gen hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hargs hinst hnodupR hnested).2.1
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  obtain ⟨henv_bor_fin, hshr_bor_fin⟩ :=
    assign_write_borrowsHaveLoan hu_abs (habs ▸ henv_bor_abs) (habs ▸ hshr_bor_abs) hlook hupd hfresh hnotAbs (habs ▸ hv_bor_out)
  obtain ⟨absIds, _, A_out, hlen_a, _, _, _, _, hout, _, _, _, _, hAs_eq⟩ := InstSig.abs_spec hinst hnested
  obtain ⟨hv_nosh, hv_lmut⟩ := ProjOutput.valHasNoLoanShr_and_noLoanMut hout
  have hlen_r : As.length = fd.regions.length := by
    rw [hAs_eq, List.length_map, List.length_zip, hlen_a, Nat.min_self]
  obtain ⟨v_root, hroot_abs, hv_look, hns_vh⟩ := state_lookup_var_root_call hres hlook
  have hroot_hole : Ω_abs.lookup (Hole.ofRoot h.root) = some v_root := by
    rw [ResolvePlace.root_of_ne_imm hres (by decide)]; exact hroot_abs
  obtain ⟨w_root, hv_upd_sharp, hΩ'_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_hole).mp hupd
  have hΩ'_eq : Ω' = Ω_abs.set (.var dest.rootVar) w_root := by
    rw [ResolvePlace.root_of_ne_imm hres (by decide)] at hΩ'_pre
    change some (Ω_abs.set (.var dest.rootVar) w_root) = some Ω' at hΩ'_pre; cases hΩ'_pre; rfl
  have hu_abs_none : Ω_abs.get? (.unnamed u) = none := State.update_get?_none_of_none hupd hfresh
  have hres_n := resolvePlace_pushAbsList_of_ne_imm (by decide) (habs ▸ hres)
  have hroot_n : Ω_n (.var dest.rootVar) = some v_root := by rw [← hroot_abs, habs]; rfl
  have hu_n : Ω_n.get? (.unnamed u) = none := by
    rw [← show Ω_abs.get? (.unnamed u) = Ω_n.get? (.unnamed u) from by rw [habs]; rfl]
    exact hu_abs_none
  exact ⟨⟨hpwf_fin, hu_fin, hclean_fin, hAs_wf, hu_abs, hnotAbs, henv_bor_fin, hshr_bor_fin,
    A_out, hout, hv_nosh, hv_lmut, hlen_r, v_root, hroot_abs, hv_look, hns_vh,
    w_root, hv_upd_sharp, hΩ'_eq, hu_abs_none, hres_n, hroot_n, hu_n⟩⟩

private theorem projInput_no_projLoans {ρ : RegionVar} {kpRegions : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj},
      ProjInput ρ kpRegions v τ vals projs →
      ∀ p ∈ projs, p.isProjLoans = Bool.true → False := by
  intro v τ vals projs hpi
  induction hpi with
  | ignore _ | shared _ | sharedOpaque _ _ _ _ | «mut» _ => intro p hp; cases hp
  | pair _ _ ih₀ ih₁ =>
    intro p hp hpl
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ p hp₀ hpl
    · exact ih₁ p hp₁ hpl
  | sumLeft _ _ _ ih | sumRight _ _ _ ih => exact ih
  | mutKeyPres _ _ _ _ _ _ _ _ =>
    intro p hp hpl
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; cases hpl
    · cases hp
  | symProj _ _ _ _ _ =>
    intro p hp hpl
    simp only [List.mem_singleton] at hp; subst hp; cases hpl

private theorem projInputs_no_projLoans {ρ : RegionVar} {paramKP : List (Nat × List RegionVar)} :
    ∀ {idx : Nat} {vs : List Val} {τs : List Ty} {vals : List Val} {projs : List AbsProj},
      ProjInputs ρ paramKP idx vs τs vals projs →
      ∀ p ∈ projs, p.isProjLoans = Bool.true → False := by
  intro idx vs τs vals projs hpis
  induction hpis with
  | nil _ => intro p hp; cases hp
  | cons hh _ iht =>
    intro p hp hpl
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact projInput_no_projLoans hh p hp₀ hpl
    · exact iht p hp₁ hpl

private theorem projOutput_freshSym {Ω : LLBCSharp.State} :
    ∀ {τ : Ty} {v : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A_out →
      ∀ σ, v.containsSym σ = Bool.true → Ω.FreshSym σ := by
  intro τ v A_out hout
  induction hout with
  | symbolic _ hfr =>
    intro σ hc; simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfr
  | pair _ _ _ ih₀ ih₁ =>
    intro σ hc; simp only [Val.containsSym, Bool.or_eq_true] at hc; exact hc.elim (ih₀ σ) (ih₁ σ)
  | shared _ _ _ _ _ => intro σ hc; simp [Val.containsSym] at hc
  | «mut» _ hfr _ =>
    intro σ hc; simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfr
  | symProj _ _ hfr _ _ =>
    intro σ hc; simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfr

private theorem projOutput_projLoans_freshSym {Ω : LLBCSharp.State} :
    ∀ {τ : Ty} {v : Val} {A_out : RegionVar → List Val × List AbsProj},
      ProjOutput Ω τ v A_out →
      ∀ r p, p ∈ (A_out r).2 → p.isProjLoans = Bool.true → Ω.FreshSym p.symId := by
  intro τ v A_out hout
  induction hout with
  | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ => intro r p hp; cases hp
  | pair _ _ _ ih₀ ih₁ =>
    intro r p hp hpl
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ r p hp₀ hpl
    · exact ih₁ r p hp₁ hpl
  | symProj _ _ hfr _ _ =>
    intro r p hp _
    dsimp only at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; exact hfr
    · cases hp

private theorem extSymCtxPin_of_callSymbolic {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω_n Ω_abs Ω' : LLBCSharp.State} {dest : Place} {h : Hole} {u : Unnamed}
    {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out v_p w_root v_root : Val}
    (hpin_n : ExtSymCtxPin S_sym_ext S_sym Ω_n)
    (hS_sym_nf : ∀ σ, ¬ Ω_n.FreshSym σ → S_sym' σ = S_sym σ)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres_n : ResolvePlace Ω_n .mut dest h)
    (hroot_n : Ω_n (.var dest.rootVar) = some v_root)
    (hlook_n : Ω_n.lookup h = some v_p)
    (hv_upd_sharp : v_root.update (holeToValHole h) v_out = some w_root)
    (hΩ'_eq : Ω' = Ω_abs.set (.var dest.rootVar) w_root)
    (hAs_wf : ∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true ∧
      ∀ σ, w.containsSym σ = Bool.true → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false ∧
        ∃ ℓ τ, w = .loanShr ℓ (Val.mkSym σ τ) ∧ valHasBorrowShrWithTy ℓ τ v_out = Bool.true) :
    ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) := by
  obtain ⟨absIds, A_in, A_out, _, _, _, _, hin, hout, _, _, _, _, hAs_eq⟩ := InstSig.abs_spec hinst hnested
  have hroot_hole : Ω_n.lookup (Hole.ofRoot h.root) = some v_root := by
    rw [ResolvePlace.root_of_ne_imm hres_n (by decide)]; exact hroot_n
  have hupd_n : Ω_n.update h v_out = some (Ω_n.set (.var dest.rootVar) w_root) :=
    (State.update_eq_root_valUpdate_of_lookup hroot_hole).mpr ⟨w_root, hv_upd_sharp, by
      rw [ResolvePlace.root_of_ne_imm hres_n (by decide)]; rfl⟩
  have hnfr_ext : ∀ σ sr, S_sym_ext σ = some sr → ¬ Ω_n.FreshSym σ := fun σ sr hs hfr => by
    obtain ⟨⟨A, hA, _, _, hp⟩, _, _, _⟩ := hpin_n σ sr hs
    exact hfr (state_containsSym_of_projBorrows hA hp)
  have hpin_upd : ExtSymCtxPin S_sym_ext S_sym (Ω_n.set (.var dest.rootVar) w_root) :=
    extSymCtxPin_of_update_same hpin_n hupd_n
      (fun σ sr hs => Bool.eq_false_iff.mpr fun hc => hnfr_ext σ sr hs (projOutput_freshSym hout σ hc))
      (fun _ _ _ => rfl)
  have hpin_base : ExtSymCtxPin S_sym_ext S_sym' ((Ω_n.set (.var dest.rootVar) w_root).set (.unnamed u) v_p) :=
    extSymCtxPin_of_set hpin_upd
      (fun σ sr hs => Bool.eq_false_iff.mpr fun hc =>
        (hpin_n σ sr hs).2.2.1 (EnvStateITree.containsValsSym_of_lookup hlook_n hc))
      (fun σ sr hs => hS_sym_nf σ (hnfr_ext σ sr hs))
  have habs_fin : (Ω'.set (.unnamed u) v_p).abs = Ω_n.abs ++ As := by
    rw [State.set_abs, hΩ'_eq, State.set_abs, habs]; rfl
  intro σ sr hs
  obtain ⟨⟨A₀, hA₀, τ₀, R₀, hp₀⟩, hnl₀, hnv₀, hss₀⟩ := hpin_base σ sr hs
  have hA₀_n : A₀ ∈ Ω_n.abs := by
    simpa [State.set_abs] using hA₀
  refine ⟨⟨A₀, habs_fin ▸ List.mem_append_left As hA₀_n, τ₀, R₀, hp₀⟩, ?_, ?_, hss₀⟩
  · intro A hA p hp hpl
    rw [habs_fin] at hA
    rcases List.mem_append.mp hA with hA_n | hA_As
    · exact hnl₀ A (by simpa [State.set_abs] using hA_n) p hp hpl
    · rw [hAs_eq] at hA_As
      obtain ⟨⟨aid, r⟩, hmem_zip, rfl⟩ := List.mem_map.mp hA_As
      have hr : r ∈ fd.regions := (List.of_mem_zip hmem_zip).2
      dsimp only at hp
      rcases List.mem_append.mp hp with hp_in | hp_out
      · exact False.elim (projInputs_no_projLoans (hin r hr) p hp_in hpl)
      · exact fun hpid => hnfr_ext σ sr hs (hpid ▸ projOutput_projLoans_freshSym hout r p hp_out hpl)
  · intro hc
    rcases hc with ⟨id, w, hw, hwc⟩ | ⟨A, hA, hAc⟩
    · apply hnv₀; refine Or.inl ⟨id, w, ?_, hwc⟩
      have heq_id : (Ω'.set (.unnamed u) v_p) id =
          ((Ω_n.set (.var dest.rootVar) w_root).set (.unnamed u) v_p) id := by
        rw [hΩ'_eq, habs]; rfl
      exact heq_id ▸ hw
    · rw [habs_fin] at hA
      rcases List.mem_append.mp hA with hA_n | hA_As
      · exact hnv₀ (Or.inr ⟨A, by simpa [State.set_abs] using hA_n, hAc⟩)
      · simp only [RegionAbs.containsValsSym, List.any_eq_true] at hAc
        obtain ⟨w, hw, hwc⟩ := hAc
        exact hnfr_ext σ sr hs ((hAs_wf A hA_As w hw).2 σ hwc).1

private theorem callSymbolic_post_assign_tail {hlc : HasLC} {γt : LLBC.ThreadId} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {R : Type}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {S_sym' : SymCtx}
    {uMap' : Unnamed → Option LLBC.Unnamed} {fracsEnv' loanFracsEnv' : Ident → FracMap}
    {fracsReq' fracsOut' : AbsId → FracMap} {f_pool_abs qTargets : FracMap} {ls_pool' : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {ρ₀ ρ_anon ρ_backs ρ_abs ρ_final : SemEnv Eff}
    {dest : Place} {args : List Operand} {fd : FunDecl} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    {k : ContITree Eff R} {Φ_panic : IProp GF} {Ψ : R → IProp GF}
    {v_ret_llbc : LLBC.Val} {hv_ret hv_upd : DataVal} {backHVs : List (BackClosure Eff)}
    {shrs : List RetShrLeaf} {k_if : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    (hwf₀ : ReorgWF Ω₀ ρ₀)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (habs_n_eq : Ω_n.abs = Ω₀.abs)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none)
    (hnd_sym : (stateValSymBs Ω_n ++ argVals.flatMap valAllSymBs).Nodup)
    (hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1)
    (hty_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0))
    (pp : CallPostPure Ω_n Ω_abs Ω' dest h u fd v_p v_out As)
    (hpin_fin : ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p))
    (hρ_abs_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ₀.getVar (.sym σ))
    (hAs_ls_inv : ∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (Val.mkSym σ τ') ∈ A.vals →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.σ = σ ∧ e.τ = τ')
    (hfsl_inv : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = Val.mkSym e.σ e.τ)
    (he_sym : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (Val.mkSym e.σ e.τ) ∧ ρ_abs.getVar (.sym e.σ) = some e.hv ∧ DataValHasTy e.hv (eraseTyData e.τ))
    (hρ_backs_var : ∀ key, ρ_backs.getVar key = ρ_anon.getVar key)
    (hwp_upd : translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret)
      (SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_anon) = LeanDev.ITree.ITree.ret hv_upd)
    (hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs)
    (hρ_backs_eq : ρ_backs = if fd.hasMutSignature then
      match bindCallBacks As backHVs ρ_anon with | some ρb => ρb | none => ρ_anon
      else bindDefaultCallBacks As ρ_anon)
    (hρ_final_eq : ρ_final = ρ_abs.setVar (.prog dest.rootVar) hv_upd)
    (hk_if : k_if = if fd.hasMutSignature then
      match bindCallBacks As (if fd.hasMutSignature then backHVs else []) ρ_anon with
      | some ρb => bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd)) ρb
      | none => LeanDev.ITree.ITree.panic
    else
      bindValSymsValITree (v_out.expandShrLoans As) hv_ret
        (fun ρ_sym => LeanDev.ITree.ITree.bind (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
          fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd)) (bindDefaultCallBacks As ρ_anon)) :
    (|={E}=> LeanDev.ITree.Iris.wpMWith E Φ_panic k_if Ψ) -∗
      OwnStateWith (GF := GF) γt E L' S' S_sym' uMap' bMap fracsEnv' loanFracsEnv' fracsReq' fracsOut'
        f_pool_abs qTargets ls_pool' L_ext S_ext
        ((Ω_abs.set (.var dest.rootVar) pp.w_root).set (.unnamed u) v_p) ρ_final -∗
      |={E}=> BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext [(.unit, Ω'.set (.unnamed u) v_p)] [k] Φ_panic Ψ
        PL.Iris.RtVal.unit := by
  iintro Hfupd_tup Hown_fin
  imod Hfupd_tup
  have hag : ValLiveAgreeData (v_out.expandShrLoans As) hv_ret hv_ret :=
    projOutput_valLiveAgree_expandShrLoans As pp.hout hty_ret fun ℓ w hf => by
      obtain ⟨e, _, _, rfl⟩ := hfsl_inv ℓ w hf
      cases hbor : e.τ.hasBorrows
      · exact ⟨e.σ, e.τ, .inl (by simp [Val.mkSym, hbor])⟩
      · exact ⟨e.σ, e.τ, .inr (by simp [Val.mkSym, hbor])⟩
  have hexit : k_if = k ρ_final := by
    have hrc := callRunContITree_eq Ω₀ dest As v_out k ρ_anon ρ_backs hag
      (fun x => hρ_backs_var (.prog x)) (fun σ => hρ_backs_var (.sym σ)) hwp_upd
    rw [hρ_backs_eq] at hrc
    rw [hk_if, hρ_final_eq, hρ_abs_eq, hρ_backs_eq]
    by_cases hm : fd.hasMutSignature = true
    · have hlen_ab : As.length = backHVs.length := by
        simp only [hm, ↓reduceIte] at hlen_b; exact pp.hlen_r.trans hlen_b.symm
      obtain ⟨ρb, hbind⟩ := bindCallBacks_exists_of_length_eq As backHVs ρ_anon hlen_ab
      simp only [hm, ↓reduceIte, hbind] at hrc ⊢; exact hrc
    · have hhm : fd.hasMutSignature = false := Bool.eq_false_iff.mpr hm
      simp only [hhm, Bool.false_eq_true, ↓reduceIte] at hrc ⊢; exact hrc
  irevert Hfupd_tup; rw [hexit]; iintro Hwp_k
  irevert Hown_fin; rw [← pp.hΩ'_eq]; iintro Hown_fin
  ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω'.set (.unnamed u) v_p) ρ_final S_sym_ext $$ [Hown_fin]
  · unfold OwnStateFrameAt
    iexists L', S', S_sym', uMap', fracsEnv', loanFracsEnv', fracsReq', fracsOut', f_pool_abs, ls_pool'
    isplitl []; · ipureintro; exact hpin_fin
    · iexact Hown_fin
  have habs_sym := callSymbolic_final_abs_symWT (v_p := v_p) (u := u)
    (ρ_abs := ρ_abs) (ρ_final := ρ_final) habs habs_n_eq pp.hnotAbs hupd
    (fun σ τ hex => hwf₀.symWT σ τ (.inr hex)) hρ_abs_nf
    (fun σ _ => by rw [hρ_final_eq]; simp [SemEnv.getVar, SemEnv.setVar])
    (fun σ _ => by rw [hρ_final_eq]; simp [SemEnv.getVar, SemEnv.setVar])
    (fun A hA w hw σ τ hc => by
      have hcs := valContainsSym_of_valContainsSymWithTy hc
      obtain ⟨_, _, ⟨ℓ', τ', hw_eq, hbshr⟩⟩ := (pp.hAs_wf A hA w hw).2 σ hcs
      obtain ⟨e, he, rfl, rfl, rfl⟩ := hAs_ls_inv A hA ℓ' σ τ' (hw_eq ▸ hw)
      rw [hw_eq] at hc
      have hτ : τ = e.τ := by
        cases hbor : e.τ.hasBorrows <;>
          simp [valContainsSymWithTy, Val.mkSym, hbor] at hc <;>
          exact hc.symm
      exact ⟨e, he, rfl, hτ, val_containsSym_expandShrLoans_of_borrowShr (he_sym e he).1 hbshr⟩)
    (fun e he => (he_sym e he).2)
  have habs_nr : ∀ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true :=
    fun A hA w hw => by
      rw [State.set_abs, State.update_abs_eq_of_not_insideAbs pp.hnotAbs hupd, habs] at hA
      change A ∈ Ω_n.abs ++ As at hA
      exact (List.mem_append.mp hA).elim (fun h₁ => hwf₀.noNestedRef.2 A (habs_n_eq ▸ h₁) w hw)
        (fun h₂ => (pp.hAs_wf A h₂ w hw).1)
  have hproj_fin := callSymbolic_stateProjWF hwf₀ hargs hinst hnodupR hret_regs hnested habs hres hlook hupd hfresh
    hnd_sym hnd_bms
  obtain ⟨_, A_in, A_out, _, _, _, _, hin, hout, _, _, _, _, hAs_eq⟩ := InstSig.abs_spec hinst hnested
  have hnp_fin : ∀ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∀ p ∈ A.projs, p.isPending = Bool.false := by
    intro A hA p hp
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs pp.hnotAbs hupd, habs] at hA
    change A ∈ Ω_n.abs ++ As at hA
    rcases List.mem_append.mp hA with h₁ | h₂
    · exact hwf₀.noPendingProjs A (habs_n_eq ▸ h₁) p hp
    · rw [hAs_eq] at h₂
      obtain ⟨⟨_, r⟩, hz, rfl⟩ := List.mem_map.mp h₂
      have hr : r ∈ fd.regions := (List.of_mem_zip hz).2
      rcases List.mem_append.mp hp with hp_in | hp_out
      · rcases ProjInputs.projs_in_abs (hin r hr) p hp_in with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
      · obtain ⟨_, _, rfl, _⟩ := ProjOutput.projs_in_abs hout r p hp_out; rfl
  have hnw_fin : ∀ A ∈ (Ω'.set (.unnamed u) v_p).abs, A.waitsOn = [] := by
    intro A hA
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs pp.hnotAbs hupd, habs] at hA
    change A ∈ Ω_n.abs ++ As at hA
    rcases List.mem_append.mp hA with h₁ | h₂
    · exact hwf₀.noWaitsOn A (habs_n_eq ▸ h₁)
    · rw [hAs_eq] at h₂
      obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp h₂; rfl
  icases ReorgWF.of_frame_and_abs pp.hpwf_fin pp.hu_fin pp.hclean_fin (.inr pp.henv_bor_fin) pp.hshr_bor_fin
    habs_sym habs_nr hproj_fin hnp_fin hnw_fin $$ Hfr' with ⟨%hwf_fin, Hfr'⟩
  imodintro
  unfold BranchPost; iright; iexists 0, (by simp), (by simp), ρ_final
  simp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, by simp, hwf_fin⟩
  isplitl [Hfr']; · iexact Hfr'
  iexact Hwp_k

private theorem callSymbolic_post_assign {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {R : Type}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {fracsEnv₁ loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool₁ qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {ρ₀ ρ_n : SemEnv Eff}
    {dest : Place} {args : List Operand} {fd : FunDecl} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : ContITree Eff R}
    {Φ_panic : IProp GF} {Ψ : R → IProp GF} {arg_llbcs : List LLBC.Val} {vs_ret : PL.PLVal}
    {v_ret_llbc : LLBC.Val} {hv_ret hv_p : DataVal}
    {backHVs : List (BackClosure Eff)}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hwf₀ : ReorgWF Ω₀ ρ₀)
    (hpin_n : ExtSymCtxPin S_sym_ext S_sym Ω_n)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hstep_n : EnvStepRel Ω₀ Ω_n) (habs_n_eq : Ω_n.abs = Ω₀.abs)
    (hback_n : ∀ a, ρ_n.getBack a = ρ₀.getBack a)
    (hchg_n : ∀ x, ρ_n.getVar x ≠ ρ₀.getVar x → ∃ σ, x = .sym σ ∧ Ω_n.FreshSym σ)
    (hρ_ne_n : ∀ y, (∀ σ, y ≠ .sym σ) → ρ_n.getVar y = ρ₀.getVar y)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hnd_sym : (stateValSymBs Ω_n ++ argVals.flatMap valAllSymBs).Nodup)
    (hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hlen_p : fd.params.length = arg_llbcs.length)
    (his_ret : v_ret_llbc.isLLBC = Bool.true)
    (hty_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hsm_ret : ShrTokMatch shrRets (llbcShrLeaves fd.retTy v_ret_llbc hv_ret))
    (hperm_all : allShrs.Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs))
    (hfa_pi : ∀ r us_in projs_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in projs_in →
      List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
        ((us_in.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
        (((fd.params.map Prod.snd).zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1 q.2))
    (hfa_kp : ∀ r ps_in_vals projs_in (ps : List (Var × Ty)),
      ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) ps_in_vals projs_in →
      List.Forall₂ (fun kp sl =>
        kp.1 = L sl.1 ∧ kp.2.1 = sl.2 ∧
        match kp.2.2 with
        | none => absProjKeyPresFor? sl.1 projs_in = none
        | some (v_in_l, shr_in) =>
            ∃ σ_old r_old, absProjKeyPresFor? sl.1 projs_in = some (σ_old, sl.2) ∧
              S_sym σ_old = some r_old ∧ r_old.lv = v_in_l ∧ r_old.shrOrig = shr_in)
        (llbcBorrowsOutKPListAt r fd.paramKeyPreserving 0 ps arg_llbcs)
        ((ps_in_vals.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys))
    (hin_bshr : ∀ r us_in ps_in, ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ ℓ, ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hlen_projB : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      (ps_in.filterMap AbsProj.projBorrowsSlotData?).length =
        ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length)
    (h_projMutOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      ∀ hvs, hvs.length = ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2).length →
        concreteProjMut (GF := GF) γt r ((ps.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) hvs ⊢
          absProjMutOutputs γt S_sym ps_in hvs)
    (h_projShrOut : ∀ r us_in ps_in (ps : List (Var × Ty)), ps.map Prod.snd = fd.params.map Prod.snd →
      ProjInputs r fd.paramKeyPreserving 0 argVals (fd.params.map Prod.snd) us_in ps_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((ps.zip arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs γt S_sym ps_in)
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0))
    (hpeek_lu : v_p.isBot = Bool.false → ∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
      dataValLookup? hv_r (holeToValHole h) = some hv_p)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → (!fd.emitBack) = Bool.true) :
    let hasMut := fd.hasMutSignature
    let ρ_anon := if v_p.isBot = Bool.true then ρ₀ else ρ₀.setVar (.anon u) hv_p
    let runCont (ρ_backs : SemEnv Eff) :=
      bindValSymsValITree (v_out.expandShrLoans As) hv_ret
        (fun ρ_sym =>
          LeanDev.ITree.ITree.bind (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
        ρ_backs
    let Ψ_itree := LeanDev.ITree.Iris.wpMWith E Φ_panic
      (if hasMut then
        match bindCallBacks As (if hasMut then backHVs else []) ρ_anon with
        | some ρ_backs => runCont ρ_backs
        | none => LeanDev.ITree.ITree.panic
      else
        runCont (bindDefaultCallBacks As ρ_anon)) Ψ
    OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv₁ loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool₁ (shrFold inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_n -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      (|={E}=> Ψ_itree) -∗
      callConcreteAbsPost (GF := GF) γt E fd arg_llbcs v_ret_llbc shrRets allShrs backHVs -∗
      LLBC.Iris.LWP γt ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
        (fun w => iprop(|={E}=> BranchPost γt E bMap qTargets L_ext S_ext S_sym_ext [(.unit, Ω'.set (.unnamed u) v_p)] [k] Φ_panic Ψ w)) := by
  intro hasMut ρ_anon runCont Ψ_itree
  obtain ⟨pp⟩ := callSymbolic_post_assign_pure hwf₀ hargs hinst hnodupR hret_regs hnested habs hres hlook hupd hfresh
  let ρ_backs := if hasMut then
    match bindCallBacks As backHVs ρ_anon with | some ρb => ρb | none => ρ_anon
    else bindDefaultCallBacks As ρ_anon
  let ρ_abs := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs
  iintro Hint Hown_ret Hraw Hfupd_tup Habs_conc
  icases (callSymbolic_push_abs_and_synth (dest := dest) hargs hback_n hchg_n hρ_ne_n hinst hnodupR
    hret_regs hnested (habs_n_eq ▸ hwf₀.noPendingProjs) habs pp.hu_n hL_ext_dom0 hlen_p hty_ret hsm_ret hperm_all hfa_pi hfa_kp hin_bshr hin_mem
    hlen_projB h_projMutOut h_projShrOut hlen_b hpure) $$
    Hint Hraw Habs_conc with Hsynth
  irevert Hsynth; unfold callAbsSynthPost
  iintro ⟨%L', %S', %S_sym', %fracsReq', %fracsOut', %f_pool_abs, %f_half, %ls_pool', %shrs,
    ⟨%hρ_abs_dest, %hρ_abs_nf, %hS_sym_nf, %hρ_abs_anon, %hv_exp_sym, %hAs_ls_inv, %hfsl_inv, %he_sym⟩,
    Hv_out, Hsb_vout, Hint_abs⟩
  have hlook_n : Ω_n.lookup h = some v_p :=
    (state_lookup_pushAbsList_of_insideAbs_false Ω_n As pp.hnotAbs).symm.trans (habs ▸ hlook)
  have hpin_fin : ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p) :=
    extSymCtxPin_of_callSymbolic hpin_n hS_sym_nf hinst hnested habs pp.hres_n pp.hroot_n hlook_n
      pp.hv_upd_sharp pp.hΩ'_eq pp.hAs_wf
  have hρ_backs_var : ∀ key, ρ_backs.getVar key = ρ_anon.getVar key := fun key => by
    dsimp only [ρ_backs]
    split
    · rename_i hm
      have hlen_ab : As.length = backHVs.length := by
        dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte] at hlen_b; exact pp.hlen_r.trans hlen_b.symm
      obtain ⟨ρb, hbind⟩ := bindCallBacks_exists_of_length_eq As backHVs ρ_anon hlen_ab
      rw [hbind]; exact getVar_bindCallBacks hbind key
    · exact getVar_bindDefaultCallBacks As ρ_anon key
  icases OwnIntermWith.move_root_to_unnamed_ag pp.hroot_abs pp.hu_abs_none $$ Hint_abs with ⟨Hx, Hclose⟩
  ihave Hx' : (∃ bi v_llbc hv_root,
      ⌜bMap dest.rootVar = some bi ∧ (pp.v_root.isBot = Bool.false → ρ_abs.vars.lookup? (.prog dest.rootVar) = some hv_root)⌝ ∗
      (LLBC.Iris.RtLoc.block bi ↦llbc[γt]{Iris.DFrac.own 1} v_llbc) ∗
      OwnValLoanFrac γt L' S' ρ_abs.vars (fracsEnv₁ (.var dest.rootVar)) (loanFracsEnv (.var dest.rootVar))
        pp.v_root v_llbc hv_root S_sym') $$ [Hx]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexact Hx
  icases Hx' with ⟨%bi, %v_llbc, %hv_root, ⟨%hb_bi, %hρ_root⟩, Hpt, Hv_root⟩
  let ρ_tr := SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_anon
  have hρ_tr_prog : ρ_tr.getVar (.prog dest.rootVar) = ρ_abs.vars.lookup? (.prog dest.rootVar) := by
    change ρ_tr.getVar (.prog dest.rootVar) = ρ_abs.getVar (.prog dest.rootVar)
    rw [getVar_bindValSyms_prog, getVar_bindValSyms_prog, hρ_backs_var]
  have hρ_tr_sym : ∀ σ, Ω_n.containsSym σ → ρ_tr.getVar (.sym σ) = ρ_abs.vars.lookup? (.sym σ) := by
    intro σ hcon
    have hnot : (v_out.expandShrLoans As).containsSym σ = Bool.false :=
      Bool.eq_false_iff.mpr fun hc => hv_exp_sym σ hc hcon
    change ρ_tr.getVar (.sym σ) = ρ_abs.getVar (.sym σ)
    rw [getVar_bindValSyms_sym_of_containsSym_false _ _ _ hnot,
      getVar_bindValSyms_sym_of_containsSym_false _ _ _ hnot, hρ_backs_var]
  icases callSymbolic_translate_upd hstep_n pp.hres_n pp.hroot_n pp.hv_look
    hρ_root hρ_tr_prog hρ_tr_sym $$ Hv_root with ⟨Hv_root, %hv_upd_ex⟩
  obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := hv_upd_ex
  have hhu_p : v_p.isBot = Bool.false → dataValLookup? hv_root (holeToValHole h) = some hv_p := fun hnb => by
    obtain ⟨hv_r, hρ₀_r, hlu⟩ := hpeek_lu hnb
    have hρ_a : ρ_abs.getVar (.prog dest.rootVar) = some hv_root := hρ_root (val_isBot_false_of_lookup pp.hv_look hnb)
    rw [hρ_abs_dest, hρ₀_r] at hρ_a; cases hρ_a; exact hlu
  let ρ_final := ρ_abs.setVar (.prog dest.rootVar) hv_upd
  iapply LLBC.Iris.ltwp_to_lwp
  imod (LLBC.Iris.llbcThread_pack_anon_ownVal his_ret) $$ Hown_ret with ⟨%u_ret, #Hvc_ret, Hanon_ret⟩
  iapply (stmt_assign_finish_ag (S₁ := { Ω := Ω_abs, ρ := ρ_abs }) (ρ_final := ρ_final)
    hres hlook (by rw [← pp.hΩ'_eq]; exact hupd) pp.hu_abs pp.hroot_abs pp.hv_look pp.hns_vh hoverwrite
    pp.hv_nosh pp.hv_lmut pp.hv_upd_sharp (by rw [← pp.hΩ'_eq]; exact hfresh) hsize_p hsize_v hb_bi
    (henv dest.rootVar bi hb_bi) hhu_upd hhu_p
    (fun hnb => by
      rw [show ρ_final.getVar (.anon u) = ρ_abs.getVar (.anon u) from by
        simp [ρ_final, SemEnv.getVar, SemEnv.setVar]]
      exact hρ_abs_anon hnb)
    (by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun σ _ => by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun σ _ => by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun id' _ _ hne _ => by
      cases id' with
      | var x =>
        have hkx : VarKey.prog x ≠ VarKey.prog dest.rootVar := fun h => hne (congrArg Ident.var (VarKey.prog.inj h))
        simp [ρ_final, identKey, SemEnv.getVar, SemEnv.setVar, hkx]
      | unnamed _ => simp [ρ_final, identKey, SemEnv.getVar, SemEnv.setVar])
    (fun _ _ => rfl)
    (callSymbolic_L_ext_dom_final hargs hinst hnested habs pp.hroot_abs pp.hv_look pp.hv_upd_sharp pp.hu_abs_none hL_ext_dom0)) $$
    [Hfupd_tup] Hvc_ret Hanon_ret Hv_out Hsb_vout Hpt Hv_root Hclose
  iintro %uMap' %fracsEnv' %loanFracsEnv' Hown_fin
  irevert Hfupd_tup; dsimp only [Ψ_itree, runCont, hasMut]; iintro Hfupd_tup
  iapply (callSymbolic_post_assign_tail hwf₀ hargs habs_n_eq hinst hnodupR hret_regs hnested habs hres hlook
    hupd hfresh hnd_sym hnd_bms hty_ret hlen_b pp hpin_fin hρ_abs_nf hAs_ls_inv hfsl_inv he_sym
    hρ_backs_var hwp_upd rfl rfl rfl rfl) $$ Hfupd_tup Hown_fin

private theorem unpack_anon_ownVal_list {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset} :
    ∀ {pls : List PL.PLVal} {llbcs : List LLBC.Val} {us : List LLBC.Unnamed},
      pls.length = llbcs.length → us.length = llbcs.length →
      iprop([∗list] p ∈ pls.zip (llbcs.zip us),
        LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon[γt] p.2.1)) ⊢@{IProp GF}
      LLBC.Iris.LUpd (GF := GF) γt E
        iprop([∗list] p ∈ pls.zip llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1)
  | [], [], [], _, _ => by
    iintro _; iapply LLBC.Iris.LUpd_intro; simp only [List.zip_nil_right]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | pl :: pls, v :: llbcs, u :: us, hp, hu => by
    simp only [List.length_cons, Nat.succ.injEq] at hp hu
    simp only [List.zip_cons_cons]
    iintro ⟨⟨Hvc, Hanon⟩, Hrest⟩
    imod (LLBC.Iris.llbcThread_unpack_anon_ownVal (γt := γt) (E := E)) $$ Hvc Hanon with ⟨%his, Hown⟩
    imod (unpack_anon_ownVal_list hp hu) $$ Hrest with Hrest'
    iapply LLBC.Iris.LUpd_intro
    isplitl [Hown]
    · isplitl []; · ipureintro; exact his
      · iexact Hown
    · iexact Hrest'

private theorem evalArgs_lwp_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {Ω_tr : LLBCSharp.State} {fnName : LLBCSharp.FunName}
    {Φ : PL.Iris.RtVal → IProp GF}
    (henv : EnvMatchesBMap bMap env)
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr) :
    ∀ {S_cur S_fin : LLBCSharp.EnvStateITree Eff} {ops : List LLBCSharp.Operand} {vs : List LLBCSharp.Val}
      {fracsEnv : LLBCSharp.Ident → FracMap} {f_pool f_held : FracMap}
      {symBs_held : List LLBCSharp.SymId}
      {ρ_tr : SemEnv Eff} {before : List PL.PLVal},
      LLBCSharp.EvalArgsEnvI m S_cur ops vs S_fin →
      S_cur.Ω.AllUniqueAbs →
      S_cur.Ω.UniqueLoanShr →
      S_cur.Ω.LoanShrClean →
      State.SharedLoansBorrowsHaveLoan S_cur.Ω →
      S_cur.SemWF →
      EnvStepRel Ω_tr S_cur.Ω →
      (∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_cur.Ω.findSharedLoanVal? ℓ) →
      (∀ x, ρ_tr.getVar (.prog x) = S_cur.ρ.getVar (.prog x)) →
      (∀ σ, S_cur.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_cur.ρ.getVar (.sym σ)) →
      OwnIntermWith (GF := GF) γt E L S S_sym uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool symBs_held L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (arg_llbcs : List LLBC.Val) (arg_hvs : List DataVal)
         (arg_pls : List PL.PLVal) (u_anons : List LLBC.Unnamed) (arg_fs : List FracMap)
         (f_pool' : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜arg_llbcs.length = vs.length ∧ arg_hvs.length = vs.length ∧
          arg_pls.length = vs.length ∧ u_anons.length = vs.length ∧ arg_fs.length = vs.length ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          List.Forall₂ (fun op hv =>
            translateOperandITree Ω_tr op ρ_tr = LeanDev.ITree.ITree.ret hv) ops arg_hvs⌝ -∗
        ([∗list] p ∈ vs.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))),
          LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗
          (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
          symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
          (∃ ρ_arg, OwnValFrac γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) -∗
        OwnIntermWith γt E L S S_sym uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (arg_fs.foldl FracMap.add f_held) qTargets ls_pool
          (symBs_held ++ vs.flatMap valAllSymBs) L_ext S_ext S_fin.Ω S_fin.ρ -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs (before ++ arg_pls))) s E Φ) -∗
      CallArgsLWP (s := s) (E := E) γt fnName Φ before
        (ops.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)) := by
  intro S_cur S_fin ops vs fracsEnv f_pool f_held symBs_held ρ_tr before heval hall huniq hclean hshr_bor
    hwf hstep_tr hfind_tr hprog_tr hsym_tr
  induction heval generalizing fracsEnv f_pool f_held symBs_held before with
  | nil S_e =>
    simp only [List.map_nil]; dsimp only [CallArgsLWP]
    iintro Hst Hcont
    ihave Hcall := Hcont $$ %([] : List LLBC.Val) %([] : List DataVal) %([] : List PL.PLVal)
      %([] : List LLBC.Unnamed) %([] : List FracMap) %f_pool %fracsEnv
    irevert Hcall; dsimp only [List.foldl]
    rw [List.flatMap_nil, List.append_nil, List.append_nil]; iintro Hcall
    iapply Hcall $$ [] [] Hst
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .nil⟩
    · simp; ipureintro; trivial
  | @cons S_a S_b S_c op ops' v vs' he₀ hrest ih =>
    simp only [List.map_cons, Function.comp_apply]; dsimp only [CallArgsLWP]
    iintro Hst Hcont
    iapply LLBC.Iris.ltwp_to_lwp
    iapply (evalOp_sound hall_tr huniq_tr he₀ hall huniq hclean hshr_bor hwf
      hstep_tr hfind_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u_anon %v_llbc %vs_pl %hv %f_pool₁ %f_res %fracsEnv₁ ⟨%hsz, %hv_len, %hsome₀, %hev_hv⟩
      #Hconc Hanon Hvf Hsb_v Hst₁
    iexists vs_pl; isplitl []; · ipureintro; rfl
    have he₀_op := he₀.toEvalOp
    have he₀_rel := EvalOpEnvI.envStepRel_and_abs he₀
    have hall₁ : S_b.Ω.AllUniqueAbs := by unfold LLBCSharp.State.AllUniqueAbs; rw [he₀_rel.2]; exact hall
    obtain ⟨huniq₁, hclean₁, hf₀⟩ := he₀_op.preserves_loanShr hall huniq hclean
    have hshr_bor₁ := EvalOp.preserves_sharedLoansBorrowsHaveLoan he₀_op hall huniq hclean hshr_bor
    have hwf₁ := he₀.preserves_semWF hwf
    have hstep₁ := EnvStepRel.trans hstep_tr he₀_rel.1
    have hfind₁ : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_b.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (hfind_tr ℓ).trans (hf₀ ℓ).symm
    have hprog₁ : ∀ x, ρ_tr.getVar (.prog x) = S_b.ρ.getVar (.prog x) := fun x =>
      (hprog_tr x).trans (EvalOpEnvI.lookup?_eq_of_ne_sym he₀ (fun σ => identKey_ne_sym (.var x) σ)).symm
    have hsym₁ : ∀ σ, S_b.Ω.containsSym σ → ρ_tr.getVar (.sym σ) = S_b.ρ.getVar (.sym σ) := fun σ hcon =>
      (hsym_tr σ (EvalOpEnvI.containsSym_mono_rev he₀ hcon)).trans
        (EvalOpEnvI.lookup?_symVar_eq_of_containsSym he₀ (EvalOpEnvI.containsSym_mono_rev he₀ hcon)).symm
    iapply (ih hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁ hfind₁ hprog₁ hsym₁) $$ Hst₁
    iintro %r_llbcs %r_hvs %r_pls %r_anons %r_fs %f_pool₂ %fracsEnv_fin
      ⟨%hl1, %hl2, %hl3, %hl4, %hl5, %hsome₁, %hfa_op⟩ Hlist Hst_fin
    have heq_b : (before ++ [vs_pl]) ++ r_pls = before ++ vs_pl :: r_pls := by simp
    rw [heq_b]
    have heq_sb : (symBs_held ++ valAllSymBs v) ++ vs'.flatMap valAllSymBs =
        symBs_held ++ (v :: vs').flatMap valAllSymBs := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [heq_sb]
    ihave Hres := Hcont $$ %(v_llbc :: r_llbcs) %(hv :: r_hvs) %(vs_pl :: r_pls)
      %(u_anon :: r_anons) %(f_res :: r_fs) %f_pool₂ %fracsEnv_fin
    irevert Hres; dsimp only [List.foldl]; iintro Hres
    iapply Hres $$ [] [Hanon Hvf Hsb_v Hlist] Hst_fin
    · ipureintro; exact ⟨by simp [hl1], by simp [hl2], by simp [hl3], by simp [hl4],
        by simp [hl5], fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ), .cons hev_hv hfa_op⟩
    · simp only [List.zip_cons_cons]
      isplitl [Hanon Hvf Hsb_v]
      · isplitl []; · iexact Hconc
        isplitl [Hanon]; · iexact Hanon
        isplitl [Hsb_v]; · iexact Hsb_v
        · iexists S_b.ρ.vars; iexact Hvf
      · iexact Hlist

private theorem case_callSymbolic {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {dest : Place} {fnName : FunName}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : ContITree Eff R}
    (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → (!fd.emitBack) = Bool.true) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀
        (.call dest fnName args) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k) := by
  istart; unfold StmtGoal
  iintro #HAll %ρ %Φ_panic %Ψ %hwf₀ Hfr Hwp
  icases OwnStateFrameAt.extract_semWF hwf₀ $$ Hfr with ⟨%hsem₀, Hfr⟩
  obtain ⟨ρ_n, hargs_env⟩ := EvalArgs.exists_envI (S₀ := { Ω := Ω₀, ρ := ρ }) hargs hsem₀
  simp only [EnvStateITree.stepTo] at hargs_env
  obtain ⟨hstep_n, habs_n_eq, hρ_ne_n, hback_n, _, hchg_n⟩ := evalArgsEnvI_props hargs_env
  obtain ⟨hall_n, hu_n, _, _⟩ :=
    hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown₀⟩
  have hpin_n : ExtSymCtxPin S_sym_ext S_sym Ω_n := (evalArgs_preserves_extSymCtxPin hpin hargs).1
  icases OwnStateWith.keep_pure_dom $$ Hown₀ with ⟨Hown₀, _, %hL_ext_dom0⟩
  ihave Hown_n := OwnStateWith.to_interm $$ Hown₀
  dsimp only [ofSymbolicStmt]; iapply LLBC.Iris.lwp_fupd
  iapply (lwp_call_cps_or_panic (dest := ofSymbolicPlace dest))
  rw [List.map_map, ← List.nil_append (args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)),
    show ([] : List PL.Iris.Expr) = PL.Iris.EctxItem.valExprs [] from rfl]
  iapply (lwp_call_eval_args fnName _ _ [])
  obtain ⟨_, _, _, _, _, _, htyped, _, _, _, _, _, _, _⟩ := InstSig.abs_spec hinst hnested
  iapply (evalArgs_lwp_sound (Ω_tr := Ω₀) (ρ_tr := ρ) (before := []) henv
    hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hargs_env
    hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.sharedLoansBorrowsHaveLoan
    hsem₀ (EnvStepRel.refl Ω₀) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) $$ Hown_n
  iintro %arg_llbcs %arg_hvs %arg_pls %u_anons %arg_fs %f_pool₁ %fracsEnv₁
    ⟨%hl1, %hl2, %hl3, %hl4, %hl5, _, %hfa_op⟩ Hlist Hown_n
  rw [List.nil_append, List.nil_append]
  have hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := fun ℓ =>
    (EvalArgs.borrowMut_inv_cw hwf₀.wf hargs ℓ).1.elim And.right fun ⟨_, h⟩ => by omega
  icases OwnIntermWith.symBs_nodup $$ Hown_n with ⟨%hnd_sym, Hown_n⟩
  icases OwnIntermWith.pool_facts $$ Hown_n with ⟨⟨_, _, _, %hval_n⟩, Hown_n⟩
  icases callArgs_extract hval_n hall_n hu_n htyped hnd_bms hl5 hl1 hl2 hl3 hl4 $$ Hlist with
    ⟨%inShrs, %symShrs, %allShrs,
      ⟨%hfa_m, %hsm_in, %hperm_all, %hf_held_eq, %hfa_pi, %hfa_kp, %hin_bshr, %hin_mem, _, %hlen_projB⟩,
      Hlist, Hraw_in, %h_projMutOut, %h_projShrOut⟩
  irevert Hown_n; rw [hf_held_eq FracMap.empty, FracMap.empty_add]; iintro Hown_n
  have hres_n := resolvePlace_pushAbsList_of_ne_imm (by decide) (habs ▸ hres)
  have hlook_n := (state_lookup_pushAbsList_of_insideAbs_false Ω_n As
    (ResolvePlace.insideAbs_false_of_ne_imm hres (by decide))).symm.trans (habs ▸ hlook)
  icases callSymbolic_peek_dest henv hstep_n hchg_n hres_n hlook_n hoverwrite $$ Hown_n with ⟨Hown_n, %hpeek⟩
  have hargs_itree : EvalArgsListITree Ω₀ args ρ = LeanDev.ITree.ITree.ret arg_hvs :=
    EvalArgsListITree_eq_ret_of_forall2 Ω₀ ρ hfa_op
  have hex_p : ∃ hv_p : DataVal, (v_p.isBot = Bool.false →
      (∃ hv_r, ρ.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some hv_p) ∧
      translatePlaceITree Ω₀ dest ρ = LeanDev.ITree.ITree.ret hv_p) := by
    by_cases hbot : v_p.isBot = Bool.true
    · exact ⟨.lit .unit, fun hnb => by rw [hbot] at hnb; cases hnb⟩
    · obtain ⟨hv_p, h1, h2⟩ := hpeek (Bool.eq_false_iff.mpr hbot)
      exact ⟨hv_p, fun _ => ⟨h1, h2⟩⟩
  obtain ⟨hv_p, hpeek'⟩ := hex_p
  cases hfn : fnEnv fnName with
  | none =>
    irevert Hwp
    rw [show LeanDev.ITree.Iris.wpMWith E Φ_panic
          (applyCallSymbolicITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k ρ) Ψ =
        iprop(|={E}=> False) from
      wpWith_applyCallSymbolicITree_none _ E Φ_panic fnEnv Ω₀ dest fnName args fd As v_out v_p u k ρ
        hv_p (fun hnb => (hpeek' hnb).2) hargs_itree hfn Ψ]
    iintro Hwp; imod Hwp; icases Hwp with %hf; exact False.elim hf
  | some f_sem =>
    let ρ_anon := if v_p.isBot = Bool.true then ρ else ρ.setVar (.anon u) hv_p
    let Φ_post : FnRetData Eff → IProp GF := fun (dv_ret, backs) =>
      let runCont (ρ_backs : SemEnv Eff) :=
        bindValSymsValITree (v_out.expandShrLoans As) dv_ret
          (fun ρ_sym =>
            LeanDev.ITree.ITree.bind (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret dv_ret) ρ_sym)
              fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (if fd.hasMutSignature then
          match bindCallBacks As backs ρ_anon with
          | some ρ_backs => runCont ρ_backs
          | none => LeanDev.ITree.ITree.panic
        else
          runCont (bindDefaultCallBacks As ρ_anon)) Ψ
    irevert Hwp
    rw [show LeanDev.ITree.Iris.wpMWith E Φ_panic
          (applyCallSymbolicITree fnEnv Ω₀ dest fnName args fd As v_out v_p u k ρ) Ψ =
        iprop(|={E}=> ▷ LeanDev.ITree.Iris.wpMWith E Φ_panic (f_sem arg_hvs) Φ_post) from
      wpWith_applyCallSymbolicITree _ E Φ_panic fnEnv Ω₀ dest fnName args fd As v_out v_p u k ρ
        hv_p (fun hnb => (hpeek' hnb).2) hargs_itree hfn Ψ]
    iintro Hwp; imod Hwp
    have hlen_m := hfa_m.length_eq; rw [List.length_map, List.length_zip] at hlen_m
    have hlen_p : arg_pls.length = fd.params.length := by
      have hlen_z : (arg_llbcs.zip arg_hvs).length = argVals.length := by simp [hl1, hl2]
      omega
    let idx : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
      ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, allShrs, hlen_p, Φ_panic, Φ_post⟩
    have hfa_fd : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        fd.params (arg_llbcs.zip arg_hvs) := by
      let rec go : ∀ {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)},
          List.Forall₂ (fun τ p => TyMatchesLLBC τ p.1 p.2) (ps.map Prod.snd) zs →
          List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps zs
        | [], _, h => by cases h; exact .nil
        | _ :: _, _, h => by cases h with | cons h1 h2 => exact .cons h1 (go h2)
      exact go hfa_m
    have hleaves_eq : ∀ (ps : List (Var × Ty)) (zs : List (LLBC.Val × DataVal)),
        ((ps.map Prod.snd).zip zs).flatMap (fun q => llbcShrLeaves q.1 q.2.1 q.2.2) =
        (ps.zip zs).flatMap (fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
      intro ps; induction ps with
      | nil => intro _; rfl
      | cons _ tl ih => intro zs; cases zs with | nil => rfl | cons _ ztl => simp [ih ztl]
    imod (unpack_anon_ownVal_list (γt := γt) (E := E) (pls := arg_pls) (llbcs := arg_llbcs)
      (us := u_anons) (hl3.trans hl1.symm) (hl4.trans hl1.symm)) $$ Hlist with Hown_list
    ihave Hpre : funSpecPre γt E fnEnv idx $$ [Hown_list Hraw_in Hwp]
    · unfold funSpecPre; dsimp only [idx]; iexists f_sem
      isplitl []
      · ipureintro; exact ⟨hfn, by omega, by omega, hfa_fd, by rw [← hleaves_eq]; exact hsm_in⟩
      · isplitl [Hown_list]; · iexact Hown_list
        isplitl [Hraw_in]
        · iexact Hraw_in
        · iexact Hwp
    ihave HAll_f : (∀ i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog,
        funSpecPre γt E fnEnv i -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.call (funSpecFn i) (PL.Iris.EctxItem.valExprs (funSpecArgs i))) st E
          (funSpecPost γt E i)) $$ []
    · unfold ProgFnSpecs LLBC.Iris.LAllFnSpecs; iexact HAll
    ihave Hcall := HAll_f $$ %idx Hpre
    irevert Hcall; dsimp only [funSpecFn, funSpecArgs]; iintro Hcall
    iapply LLBC.Iris.lwp_wand $$ Hcall
    iintro %w_call Hpost
    cases w_call with
    | eff eff =>
      cases eff with
      | panic =>
        ileft; isplitl []
        · ipureintro; rfl
        · irevert Hpost; dsimp only [funSpecPost, idx]; iintro Hpost
          imod Hpost; imodintro; unfold BranchPost; ileft; isplitl []
          · ipureintro; rfl
          · iexact Hpost
      | ret | brk _ | cont _ =>
        irevert Hpost; dsimp only [funSpecPost]; iintro Hpost; iexfalso; iexact Hpost
    | val vs_ret =>
      irevert Hpost; dsimp only [funSpecPost, idx]; iintro Hpost
      icases Hpost with ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
        ⟨_, %his_ret, _, _, %hty_ret, %hlen_b, %hsm_ret⟩, Hown_ret, Hraw_ret, Hfupd_tup, Habs_conc⟩
      iright; iexists vs_ret; isplitl []
      · ipureintro; rfl
      · irevert Habs_conc; rw [← callConcreteAbsPost_eq]; iintro Habs_conc
        iapply (callSymbolic_post_assign henv hwf₀ hpin_n hargs hstep_n habs_n_eq hback_n hchg_n
          hρ_ne_n hinst (hregions fnName fd hfd) hret_regs hnested habs hres hlook hoverwrite hupd hfresh
          hsize_p hsize_v hnd_sym hnd_bms hL_ext_dom0 (by omega) his_ret hty_ret hsm_ret hperm_all
          hfa_pi hfa_kp hin_bshr hin_mem hlen_projB h_projMutOut h_projShrOut hlen_b
          (fun hnb => (hpeek' hnb).1) hpure) $$
          Hown_n Hown_ret Hraw_ret Hfupd_tup Habs_conc

private theorem iris_mp₂ {GF : BundledGFunctors} {P Q R : IProp GF}
    (hp : ⊢ P) (hq : ⊢ Q) (hw : ⊢ P -∗ Q -∗ R) : ⊢ R := by
  istart
  ihave Hw := hw
  iapply Hw
  · iclear Hw; exact hp
  · iclear Hw; exact hq

private theorem case_ifSymbolic_app {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × LLBCSharp.State)} {K₀ K₁ : List (ContITree Eff R)}
    {k₀ k₁ k : ContITree Eff R}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ K₀ k₀)
    (hk : ∀ ρ, k ρ = LeanDev.ITree.ITree.bind (translateOperandITree Ω op ρ) fun
      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => LeanDev.ITree.ITree.ub)
    (ih₀ : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω'.substSym σ .true) s₀ S₀ K₀ k₀)
    (ih₁ : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω'.substSym σ .false) s₁ S₁ K₁ k₁) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁) k :=
  case_congr hk (iris_mp₂ ih₀ ih₁ (case_ifSymbolic henv hcond hsym heval₀))

private theorem case_matchSymbolic_app {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω : LLBCSharp.State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × LLBCSharp.State)} {K₀ K₁ : List (ContITree Eff R)}
    {k₀ k₁ k : ContITree Eff R}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ k₀)
    (hk : ∀ ρ, k ρ = LeanDev.ITree.ITree.bind (translatePlaceITree Ω p ρ) fun
      | .inl dv => k₀ (ρ.setVar (.sym σ₀) dv)
      | .inr dv => k₁ (ρ.setVar (.sym σ₁) dv)
      | _ => LeanDev.ITree.ITree.ub)
    (ih₀ : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ k₀)
    (ih₁ : ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) s₁ S₁ K₁ k₁) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁) k :=
  case_congr hk (iris_mp₂ ih₀ ih₁ (case_matchSymbolic henv hread hsym hfresh₀ hfresh₁ heval₀))

private theorem extSymCtxPin_expandSymSumLeftProjs {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω_mid : LLBCSharp.State} {h : Hole} {σ σ₀ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh : Ω.FreshSym σ₀)
    (hupd : Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid)
    (hS : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ExtSymCtxPin S_sym_ext S_sym' (Ω_mid.expandSymSumLeftProjs σ σ₀ τ₀) := by
  have hnfr : ∀ σ_e sr, S_sym_ext σ_e = some sr → ¬ Ω.FreshSym σ_e := fun σ_e sr hs hfr =>
    let ⟨⟨A, hA, _, _, hp⟩, _, _, _⟩ := hpin σ_e sr hs
    hfr (state_containsSym_of_projBorrows hA hp)
  have hpin_mid : ExtSymCtxPin S_sym_ext S_sym' Ω_mid :=
    extSymCtxPin_of_update_same hpin hupd
      (fun σ_e sr hs => by
        have hne : σ_e ≠ σ₀ := fun e => hfresh (e ▸
          let ⟨⟨A, hA, _, _, hp⟩, _, _, _⟩ := hpin σ_e sr hs
          state_containsSym_of_projBorrows hA hp)
        cases hbor : τ₀.hasBorrows <;> simp [Val.containsSym, Val.mkSym, hbor, beq_false_of_ne hne])
      (fun σ_e sr hs => hS σ_e (hnfr σ_e sr hs))
  intro σ_e sr hs
  obtain ⟨⟨A₀, hA₀, τ₂, R₂, hp₀⟩, hnl₀, hnv₀, hss₀⟩ := hpin_mid σ_e sr hs
  refine ⟨⟨A₀.expandSymSumLeft σ σ₀ τ₀,
      by simp only [State.expandSymSumLeftProjs, List.mem_map]; exact ⟨A₀, hA₀, rfl⟩,
      τ₂, R₂, by simp only [RegionAbs.expandSymSumLeft, List.mem_flatMap]
                 exact ⟨.projBorrows σ_e τ₂ R₂, hp₀, by simp [AbsProj.expandSymSumLeft]⟩⟩,
    ?_, ?_, hss₀⟩
  · intro A' hA' p hp hpl
    simp only [State.expandSymSumLeftProjs, List.mem_map] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    simp only [RegionAbs.expandSymSumLeft, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    cases q with
    | projLoans σ' τ' R' =>
      cases τ' with
      | sum τ₀' τ₁' =>
        dsimp only [AbsProj.expandSymSumLeft] at hpq
        split at hpq
        · split at hpq
          · simp only [List.mem_singleton] at hpq; subst hpq
            exact fun he => hnfr σ_e sr hs (he ▸ hfresh)
          · cases hpq
        · simp only [List.mem_singleton] at hpq; subst hpq
          exact hnl₀ B hB _ hq rfl
      | _ =>
        dsimp only [AbsProj.expandSymSumLeft] at hpq
        simp only [List.mem_singleton] at hpq; subst hpq
        exact hnl₀ B hB _ hq rfl
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [AbsProj.expandSymSumLeft] at hpq
      simp only [List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    apply hnv₀
    rcases hc with ⟨id, w, hw, hwc⟩ | ⟨A', hA', hAc⟩
    · exact Or.inl ⟨id, w, hw, hwc⟩
    · simp only [State.expandSymSumLeftProjs, List.mem_map] at hA'
      obtain ⟨B, hB, rfl⟩ := hA'
      exact Or.inr ⟨B, hB, hAc⟩

private theorem extSymCtxPin_expandSymSumRightProjs {S_sym_ext S_sym S_sym' : SymCtx}
    {Ω Ω_mid : LLBCSharp.State} {h : Hole} {σ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω)
    (hfresh : Ω.FreshSym σ₁)
    (hupd : Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid)
    (hS : ∀ σ', ¬ Ω.FreshSym σ' → S_sym' σ' = S_sym σ') :
    ExtSymCtxPin S_sym_ext S_sym' (Ω_mid.expandSymSumRightProjs σ σ₁ τ₁) := by
  have hnfr : ∀ σ_e sr, S_sym_ext σ_e = some sr → ¬ Ω.FreshSym σ_e := fun σ_e sr hs hfr =>
    let ⟨⟨A, hA, _, _, hp⟩, _, _, _⟩ := hpin σ_e sr hs
    hfr (state_containsSym_of_projBorrows hA hp)
  have hpin_mid : ExtSymCtxPin S_sym_ext S_sym' Ω_mid :=
    extSymCtxPin_of_update_same hpin hupd
      (fun σ_e sr hs => by
        have hne : σ_e ≠ σ₁ := fun e => hfresh (e ▸
          let ⟨⟨A, hA, _, _, hp⟩, _, _, _⟩ := hpin σ_e sr hs
          state_containsSym_of_projBorrows hA hp)
        cases hbor : τ₁.hasBorrows <;> simp [Val.containsSym, Val.mkSym, hbor, beq_false_of_ne hne])
      (fun σ_e sr hs => hS σ_e (hnfr σ_e sr hs))
  intro σ_e sr hs
  obtain ⟨⟨A₀, hA₀, τ₂, R₂, hp₀⟩, hnl₀, hnv₀, hss₀⟩ := hpin_mid σ_e sr hs
  refine ⟨⟨A₀.expandSymSumRight σ σ₁ τ₁,
      by simp only [State.expandSymSumRightProjs, List.mem_map]; exact ⟨A₀, hA₀, rfl⟩,
      τ₂, R₂, by simp only [RegionAbs.expandSymSumRight, List.mem_flatMap]
                 exact ⟨.projBorrows σ_e τ₂ R₂, hp₀, by simp [AbsProj.expandSymSumRight]⟩⟩,
    ?_, ?_, hss₀⟩
  · intro A' hA' p hp hpl
    simp only [State.expandSymSumRightProjs, List.mem_map] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    simp only [RegionAbs.expandSymSumRight, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    cases q with
    | projLoans σ' τ' R' =>
      cases τ' with
      | sum τ₀' τ₁' =>
        dsimp only [AbsProj.expandSymSumRight] at hpq
        split at hpq
        · split at hpq
          · simp only [List.mem_singleton] at hpq; subst hpq
            exact fun he => hnfr σ_e sr hs (he ▸ hfresh)
          · cases hpq
        · simp only [List.mem_singleton] at hpq; subst hpq
          exact hnl₀ B hB _ hq rfl
      | _ =>
        dsimp only [AbsProj.expandSymSumRight] at hpq
        simp only [List.mem_singleton] at hpq; subst hpq
        exact hnl₀ B hB _ hq rfl
    | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [AbsProj.expandSymSumRight] at hpq
      simp only [List.mem_singleton] at hpq; subst hpq; cases hpl
  · intro hc
    apply hnv₀
    rcases hc with ⟨id, w, hw, hwc⟩ | ⟨A', hA', hAc⟩
    · exact Or.inl ⟨id, w, hw, hwc⟩
    · simp only [State.expandSymSumRightProjs, List.mem_map] at hA'
      obtain ⟨B, hB, rfl⟩ := hA'
      exact Or.inr ⟨B, hB, hAc⟩

private theorem case_matchSymBSum {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω Ω_mid₀ Ω_mid₁ : LLBCSharp.State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {s : Stmt} {S₀ S₁ : List (Outcome × LLBCSharp.State)} {K₀ K₁ : List (ContITree Eff R)}
    {k₀ k₁ : ContITree Eff R}
    (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (hupd₀ : Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid₀)
    (hupd₁ : Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid₁)
    (huniq : h.UniqueAbsIn Ω)
    (heval₀ : SymEvalStmtITree prog fnEnv (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀)
    (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀ -∗
      StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁ -∗
      StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext
        Ω s (S₀ ++ S₁) (K₀ ++ K₁) (applyExpandSymSumITree Ω h σ σ₀ σ₁ τ₀ τ₁ k₀ k₁) := by
  istart
  iintro Hih₀ Hih₁
  irevert Hih₀ Hih₁; unfold StmtGoal
  iintro Hih₀ Hih₁ #HAll %ρ %Φ_panic %Ψ %hwf Hfr Hwp
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, %hpin, Hown⟩
  icases (ownStateWith_expandSymSum hwf hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq habsShr) $$ Hown Hwp
    with ⟨%isLeft, Hbr⟩
  cases isLeft
  · irevert Hbr; simp only [Bool.false_eq_true, ↓reduceIte]; iintro Hbr
    icases Hbr with ⟨%S_sym', %ρ₂, ⟨%hwf₂, %hS_sym_nf⟩, Hown', Hwp'⟩
    have hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) :=
      extSymCtxPin_expandSymSumRightProjs hpin hfresh₁ hupd₁ hS_sym_nf
    ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext
        (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) ρ₂ S_sym_ext $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L, S_ctx, S_sym', uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
      isplitl []; · ipureintro; exact hpin'
      · iexact Hown'
    irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
    ihave Hw := Hih₁ $$ HAll %ρ₂ %Φ_panic %Ψ %hwf₂ Hfr' Hwp'
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hpost; iapply (BranchPost.mono_append_right heval₀.length_eq); iexact Hpost
  · irevert Hbr; simp only [↓reduceIte]; iintro Hbr
    icases Hbr with ⟨%S_sym', %ρ₂, ⟨%hwf₂, %hS_sym_nf⟩, Hown', Hwp'⟩
    have hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) :=
      extSymCtxPin_expandSymSumLeftProjs hpin hfresh₀ hupd₀ hS_sym_nf
    ihave Hfr' : OwnStateFrameAt γt E bMap qTargets L_ext S_ext
        (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) ρ₂ S_sym_ext $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L, S_ctx, S_sym', uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
      isplitl []; · ipureintro; exact hpin'
      · iexact Hown'
    irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
    ihave Hw := Hih₀ $$ HAll %ρ₂ %Φ_panic %Ψ %hwf₂ Hfr' Hwp'
    iapply LLBC.Iris.lwp_wand $$ Hw
    iintro %w Hpost; iapply BranchPost.mono_append_left; iexact Hpost

end StmtSoundCases

end LeanDev.LLBCSharp.IrisWP

namespace LeanDev.LLBCSharp

section NonNested

variable {E : LeanDev.ITree.Effect} {prog : Prog} {fnEnv : FnEnv E}
  (P_rel : ∀ {R : Type} {Ω_l Ω_r : State} {k_r k_l : ContITree E R},
    StateRelITree Ω_l Ω_r k_r k_l → Prop)

mutual

/-- Non-nested fragment of `SymEvalStmtITree` (requiring non-nested reorgs, `P_rel` on `StateRelITree`,
    and `nestedInnerRegionsOf = []` on `callSymbolic`). -/
inductive SymEvalStmtITree.IsNonNested :
    ∀ {R : Type} {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List (ContITree E R)} {k : ContITree E R},
      SymEvalStmtITree prog fnEnv Ω s S K k → Prop where
  | reorg {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      {hreorg : ReorgITree Ω₀ Ω₁ k₁ k₀} {heval : SymEvalStmtITree prog fnEnv Ω₁ s S K k₁}
      (hnn : hreorg.IsNonNested) (ihe : SymEvalStmtITree.IsNonNested heval) :
      SymEvalStmtITree.IsNonNested (.reorg hreorg heval)
  | skip {R : Type} (Ω : State) (k : ContITree E R) :
      SymEvalStmtITree.IsNonNested (.skip Ω k)
  | seq {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {R : Type}
      {K₀ K : List (ContITree E R)} {k₀ : ContITree E R}
      {heval₀ : SymEvalStmtITree prog fnEnv Ω s₀ S₀ K₀ k₀}
      {hcont : SymEvalContITree prog fnEnv S₀ s₁ S K K₀}
      (ihe₀ : SymEvalStmtITree.IsNonNested heval₀)
      (ihc : SymEvalContITree.IsNonNested hcont) :
      SymEvalStmtITree.IsNonNested (.seq heval₀ hcont)
  | ifTrue {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω' s₀ S K k}
      (hcond : EvalOp .llbcSharp Ω op .true Ω')
      (ihe : SymEvalStmtITree.IsNonNested heval)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree.IsNonNested (.ifTrue hcond heval htys)
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω' s₁ S K k}
      (hcond : EvalOp .llbcSharp Ω op .false Ω')
      (ihe : SymEvalStmtITree.IsNonNested heval)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree.IsNonNested (.ifFalse hcond heval htys)
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {R : Type} {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      {heval₀ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .true) s₀ S₀ K₀ k₀}
      {heval₁ : SymEvalStmtITree prog fnEnv (Ω'.substSym σ .false) s₁ S₁ K₁ k₁}
      (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (ihe₀ : SymEvalStmtITree.IsNonNested heval₀)
      (ihe₁ : SymEvalStmtITree.IsNonNested heval₁)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtITree.IsNonNested (.ifSymbolic hcond hsym heval₀ heval₁ htys)
  | matchSum {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {R : Type}
      {K : List (ContITree E R)} {k : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω s S K k}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s)
      (ihe : SymEvalStmtITree.IsNonNested heval) :
      SymEvalStmtITree.IsNonNested (.matchSum hread hbranch heval)
  | matchSymbolic {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {R : Type} {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      {heval₀ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ k₀}
      {heval₁ : SymEvalStmtITree prog fnEnv (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ k₁}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (ihe₀ : SymEvalStmtITree.IsNonNested heval₀)
      (ihe₁ : SymEvalStmtITree.IsNonNested heval₁) :
      SymEvalStmtITree.IsNonNested (.matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁)
  | output {Ω : State} {p : Place} {v v' : Val} {R : Type} {k : ContITree E R}
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
      SymEvalStmtITree.IsNonNested (.output hread hcopy (k := k))
  | assign {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {R : Type} {k : ContITree E R}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof)
      (hsize_v : v.sizeof = p.ty.sizeof) (htys_rv : Ω.envTypesPreserved Ω' = Bool.true)
      (hty_v : EqUpToRegions (stateValTy Ω' v) p.ty)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω' v_p) = eraseTyData p.ty)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty) :
      SymEvalStmtITree.IsNonNested
        (.assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor (k := k))
  | ret {R : Type} (Ω : State) (k : ContITree E R) :
      SymEvalStmtITree.IsNonNested (.ret Ω k)
  | panic {R : Type} (Ω : State) (k : ContITree E R) :
      SymEvalStmtITree.IsNonNested (.panic Ω k)
  | brk {R : Type} (Ω : State) (i : Nat) (k : ContITree E R) :
      SymEvalStmtITree.IsNonNested (.brk Ω i k)
  | cont {R : Type} (Ω : State) (i : Nat) (k : ContITree E R) :
      SymEvalStmtITree.IsNonNested (.cont Ω i k)
  | loop {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {R : Type}
      {K_body K : List (ContITree E R)} {k_body : ContITree E R}
      {hbody : SymEvalStmtITree prog fnEnv Ω s S_body K_body k_body}
      {hcont : SymEvalLoopContITree prog fnEnv S_body s S K K_body}
      (ihb : SymEvalStmtITree.IsNonNested hbody)
      (ihc : SymEvalLoopContITree.IsNonNested hcont) :
      SymEvalStmtITree.IsNonNested (.loop hbody hcont)
  | callSymbolic {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {R : Type} {k : ContITree E R}
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.paramKeyPreserving As v_out)
      (hnested : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
      (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof)
      (hsize_v : v_out.sizeof = dest.ty.sizeof) (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true)
      (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
      (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty)
      (hchild_call : As.map RegionAbs.childOutTys = fd.callExpectedChildTys) :
      SymEvalStmtITree.IsNonNested
        (.callSymbolic hfd hargs hinst habs hres hlook hoverwrite hupd hfresh hsize_p hsize_v
          htys_args hret_regs hty_out hty_p hty_bor hchild_call (k := k))
  | expandSymSum {Ω Ω_mid₀ Ω_mid₁ : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      {s : Stmt} {S₀ S₁ : List (Outcome × State)} {R : Type}
      {K₀ K₁ : List (ContITree E R)} {k₀ k₁ : ContITree E R}
      {heval₀ : SymEvalStmtITree prog fnEnv (Ω_mid₀.expandSymSumLeftProjs σ σ₀ τ₀) s S₀ K₀ k₀}
      {heval₁ : SymEvalStmtITree prog fnEnv (Ω_mid₁.expandSymSumRightProjs σ σ₁ τ₁) s S₁ K₁ k₁}
      (hlook : Ω.lookup h = some (.symB σ (.sum τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (hupd₀ : Ω.update h (.left (Val.mkSym σ₀ τ₀) τ₁) = some Ω_mid₀)
      (hupd₁ : Ω.update h (.right (Val.mkSym σ₁ τ₁) τ₀) = some Ω_mid₁)
      (huniq : h.UniqueAbsIn Ω)
      (ihe₀ : SymEvalStmtITree.IsNonNested heval₀)
      (ihe₁ : SymEvalStmtITree.IsNonNested heval₁)
      (habsShr : h.insideAbs = Bool.true → h.insideSharedValue = Bool.true) :
      SymEvalStmtITree.IsNonNested (.expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr)
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {R : Type} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k}
      (ihe : SymEvalStmtITree.IsNonNested heval)
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      {hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))}
      (hjoin_nn : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ∃ (hsr : StateRelITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))), P_rel hsr)
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ StateRelITree Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtITree.IsNonNested (.join heval hlen₀ hlen hjoin hback)
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {K_body : List (ContITree E (SemEnv E ⊕ (Nat × SemEnv E)))} {R : Type} {K_exit K : List (ContITree E R)}
      {k_body : ContITree E (SemEnv E ⊕ (Nat × SemEnv E))} {k_loop : ContITree E R}
      {hinit : StateRelITree Ω₀ Ω_inv (fun ρ => buildLoopITree k_body K_exit (ρ.restrictToState Ω_inv)) k_loop}
      {hbody : SymEvalStmtITree prog fnEnv Ω_inv s S_body K_body k_body}
      {hcont : SymEvalLoopContITree prog fnEnv S_exit s S K K_exit}
      (hinit_nn : P_rel hinit)
      (ihb : SymEvalStmtITree.IsNonNested hbody)
      (hlen_body : S_body.length = K_body.length)
      {hinv : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv))) (K_body[i]'(by omega))) ∨
        (∃ (j : Nat) (hj : j < S_exit.length), S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2)))}
      (hinv_nn : ∀ (i : Nat) (hi : i < S_body.length),
        (∃ (_hs_c : (S_body[i]'hi).1 = .cont 0)
          (hrel : StateRelITree (S_body[i]'hi).2 Ω_inv (fun ρ => .ret (.inl (ρ.restrictToState Ω_inv)))
            (K_body[i]'(by omega))), P_rel hrel) ∨
        (∃ (j : Nat) (hj : j < S_exit.length), S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = fun ρ => .ret (.inr (j, ρ.restrictToState (S_exit[j]'hj).2))))
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      (ihc : SymEvalLoopContITree.IsNonNested hcont) :
      SymEvalStmtITree.IsNonNested (.loopFixpoint hinit hbody hlen_body hinv hexit hcont)
  | postReorg {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {R : Type} {K₀ K : List (ContITree E R)} {k : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω s S₀ K₀ k}
      (ihe : SymEvalStmtITree.IsNonNested heval)
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      {hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧ ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))}
      (hreorg_nn : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ∃ (hre : ReorgITree (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega))), hre.IsNonNested)
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', ∃ k₁ k₀ : ContITree E R, (r, Ω₀') ∈ S₀ ∧ ReorgITree Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtITree.IsNonNested (.postReorg heval hlen₀ hlen hreorg hback)
  | congr {Ω : State} {s : Stmt} {S : List (Outcome × State)} {R : Type} {K : List (ContITree E R)} {k k' : ContITree E R}
      {heval : SymEvalStmtITree prog fnEnv Ω s S K k}
      (ihe : SymEvalStmtITree.IsNonNested heval)
      (heq : ∀ ρ, k' ρ = k ρ) :
      SymEvalStmtITree.IsNonNested (.congr heval heq)

inductive SymEvalContITree.IsNonNested :
    ∀ {R : Type} {S₀ : List (Outcome × State)} {s₁ : Stmt} {S : List (Outcome × State)}
      {K K₀ : List (ContITree E R)},
      SymEvalContITree prog fnEnv S₀ s₁ S K K₀ → Prop where
  | nil {R : Type} (s₁ : Stmt) :
      SymEvalContITree.IsNonNested (.nil (R := R) s₁)
  | consUnit {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt} {R : Type}
      {K₁ K_rest K₀_rest : List (ContITree E R)} {k_unit : ContITree E R}
      {heval₁ : SymEvalStmtITree prog fnEnv Ω s₁ S₁ K₁ k_unit}
      {hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest}
      (ih₁ : SymEvalStmtITree.IsNonNested heval₁)
      (ihr : SymEvalContITree.IsNonNested hrest) :
      SymEvalContITree.IsNonNested (.consUnit heval₁ hrest)
  | consNonUnit {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt} {R : Type}
      {K_rest K₀_rest : List (ContITree E R)} {k : ContITree E R}
      {hrest : SymEvalContITree prog fnEnv rest s₁ S_rest K_rest K₀_rest}
      (hr : r ≠ .unit)
      (ihr : SymEvalContITree.IsNonNested hrest) :
      SymEvalContITree.IsNonNested (.consNonUnit (k := k) hr hrest)

inductive SymEvalLoopContITree.IsNonNested :
    ∀ {R : Type} {S_body : List (Outcome × State)} {s : Stmt} {S : List (Outcome × State)}
      {K K_exit : List (ContITree E R)},
      SymEvalLoopContITree prog fnEnv S_body s S K K_exit → Prop where
  | nil {R : Type} (s : Stmt) :
      SymEvalLoopContITree.IsNonNested (.nil (R := R) s)
  | consBreakInner {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest}
      (ihr : SymEvalLoopContITree.IsNonNested hrest) :
      SymEvalLoopContITree.IsNonNested (.consBreakInner (k := k) hrest)
  | consBreakOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest}
      (ihr : SymEvalLoopContITree.IsNonNested hrest) :
      SymEvalLoopContITree.IsNonNested (.consBreakOuter (i := i) (k := k) hrest)
  | consContinueInner {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_loop K_rest K_exit_rest : List (ContITree E R)} {k_loop : ContITree E R}
      {hloop : SymEvalStmtITree prog fnEnv Ω (.loop s) S_loop K_loop k_loop}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest}
      (ihl : SymEvalStmtITree.IsNonNested hloop)
      (ihr : SymEvalLoopContITree.IsNonNested hrest) :
      SymEvalLoopContITree.IsNonNested (.consContinueInner hloop hrest)
  | consContinueOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest}
      (ihr : SymEvalLoopContITree.IsNonNested hrest) :
      SymEvalLoopContITree.IsNonNested (.consContinueOuter (i := i) (k := k) hrest)
  | consPanic {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest}
      (ihr : SymEvalLoopContITree.IsNonNested hrest) :
      SymEvalLoopContITree.IsNonNested (.consPanic (k := k) hrest)
  | consReturn {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt} {R : Type}
      {K_rest K_exit_rest : List (ContITree E R)} {k : ContITree E R}
      {hrest : SymEvalLoopContITree prog fnEnv rest s S_rest K_rest K_exit_rest}
      (ihr : SymEvalLoopContITree.IsNonNested hrest) :
      SymEvalLoopContITree.IsNonNested (.consReturn (k := k) hrest)

end

end NonNested

end LeanDev.LLBCSharp

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section StmtSoundScaffold

local macro "solve_sym_rec_cases" hsub:term "," hStateRel:term "," hregions:term "," henv:term : tactic =>
  `(tactic| (
    · exact fun hnn _ ih hs => case_reorg $hsub _ hnn (ih hs)
    · exact fun Ω k _ => case_skip Ω k
    · exact fun _ _ ih₀ ihc hs => case_seq
        (ih₀ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1)
        (ihc fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2)
    · exact fun hcond _ _ ih hs => by
        istart; iapply (case_ifTrue $henv hcond)
        exact ih fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1
    · exact fun hcond _ _ ih hs => by
        istart; iapply (case_ifFalse $henv hcond)
        exact ih fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2
    · exact fun hcond hsym _ _ _ ih₀ ih₁ hs =>
        case_ifSymbolic_app $henv hcond hsym (by assumption) (fun _ => rfl)
          (ih₀ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1)
          (ih₁ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2)
    · exact fun hr hb _ ih hs => by
        istart; iapply (case_matchSum $henv hr hb)
        exact ih fun hp => by
          rcases hb with ⟨_, _, _, hs_eq⟩ | ⟨_, _, _, hs_eq⟩
          · rw [hs_eq]; exact (Bool.and_eq_true _ _).mp (hs hp) |>.1
          · rw [hs_eq]; exact (Bool.and_eq_true _ _).mp (hs hp) |>.2
    · exact fun hr hsym hf₀ hf₁ _ _ ih₀ ih₁ hs =>
        case_matchSymbolic_app $henv hr hsym hf₀ hf₁ (by assumption) (fun _ => rfl)
          (ih₀ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1)
          (ih₁ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2)
    · exact fun hr hc _ => case_output $henv hr hc
    · exact fun hrv hres hl how hu hfr hsp hsv _ _ _ _ _ => case_assign $henv hrv hres hl how hu hfr hsp hsv
    · exact fun Ω k _ => case_ret Ω k
    · exact fun Ω k _ => case_panic Ω k
    · exact fun Ω i k _ => case_brk Ω i k
    · exact fun Ω i k _ => case_cont Ω i k
    · exact fun _ _ ihb ihc hs => case_loop (by assumption) (ihb hs) (ihc hs)
    · exact fun hfd ha hi hnested habs hr hl how hu hfr hsp hsv _ hrr _ _ _ _ hs =>
        case_callSymbolic $hregions $henv hfd ha hi habs hr hl how hu hfr hsp hsv hrr hnested
          (fun hp => by have h := hs hp; simpa [Stmt.noEmitBackCalls, hfd] using h)
    · exact fun hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq _ _ habsShr ih₀ ih₁ hs =>
        iris_mp₂ (ih₀ hs) (ih₁ hs) (case_matchSymBSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq (by assumption) habsShr)
    · exact fun _ hl₀ hl _ hj_nn _ ih hs => case_join $hsub $hStateRel hl₀ hl hj_nn (ih hs)
    · exact fun hinit_nn _ hlb _ hinv_nn _ _ ihb ihc hs =>
        case_loopFixpoint $hStateRel $hsub _ hinit_nn hlb hinv_nn (by assumption) (ihb hs) (ihc hs)
    · exact fun _ hl₀ hl _ hr_nn _ ih hs => case_postReorg $hsub hl₀ hl hr_nn (ih hs)
    · exact fun _ heq ih hs => case_congr heq (ih hs)
    · exact fun s₁ _ => case_cont_nil s₁
    · exact fun _ _ ih1 ihr hs => case_cont_consUnit (by assumption) (ih1 hs) (ihr hs)
    · exact fun hne _ ihr hs => case_cont_consNonUnit hne (ihr hs)
    · exact fun s _ => case_loopCont_nil s
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
    · exact fun _ _ ihl ihr hs => case_loopCont_consContinueInner (by assumption) (ihl hs) (ihr hs)
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ hnp => False.elim (hnp rfl))
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
  ))

theorem stmt_sound_mutual {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {prog : Prog} {fnEnv : FnEnv Eff}
    {P_rel : ∀ {R : Type} {Ω_l Ω_r : LLBCSharp.State} {k_r k_l : ContITree Eff R},
      StateRelITree Ω_l Ω_r k_r k_l → Prop}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hStateRel : StateRelSoundProp GF Eff P_rel)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    (henv : EnvMatchesBMap bMap env) :
    (∀ {R : Type} {Ω s S K} {e : ContITree Eff R} {h : SymEvalStmtITree prog fnEnv Ω s S K e},
      h.IsNonNested P_rel →
      (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
      ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e) ∧
    (∀ {R : Type} {S₀ s₁ S} {K K₀ : List (ContITree Eff R)} {h : SymEvalContITree prog fnEnv S₀ s₁ S K K₀},
      h.IsNonNested P_rel →
      (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
      ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀) ∧
    (∀ {R : Type} {S_body s S} {K K_exit : List (ContITree Eff R)} {h : SymEvalLoopContITree prog fnEnv S_body s S K K_exit},
      h.IsNonNested P_rel →
      (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
      ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_exit) := by
  refine ⟨fun hnn => ?_, fun hnn => ?_, fun hnn => ?_⟩
  · refine @SymEvalStmtITree.IsNonNested.rec Eff prog fnEnv P_rel
      (fun {R} Ω s S K e _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e)
      (fun {R} S₀ s₁ S K K₀ _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
        ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀)
      (fun {R} S_body s S K K_exit _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_exit)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ hnn
    solve_sym_rec_cases hsub, hStateRel, hregions, henv
  · refine @SymEvalContITree.IsNonNested.rec Eff prog fnEnv P_rel
      (fun {R} Ω s S K e _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e)
      (fun {R} S₀ s₁ S K K₀ _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
        ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀)
      (fun {R} S_body s S K K_exit _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_exit)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ hnn
    solve_sym_rec_cases hsub, hStateRel, hregions, henv
  · refine @SymEvalLoopContITree.IsNonNested.rec Eff prog fnEnv P_rel
      (fun {R} Ω s S K e _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e)
      (fun {R} S₀ s₁ S K K₀ _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
        ⊢ ContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S₀ s₁ S K K₀)
      (fun {R} S_body s S K K_exit _ _ => (LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ LoopContGoal (γt := γt) (st := st) (E := E) (GF := GF) (R := R) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext S_body s S K K_exit)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ hnn
    solve_sym_rec_cases hsub, hStateRel, hregions, henv

theorem stmt_sound {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {R : Type} {prog : Prog} {fnEnv : FnEnv Eff}
    {P_rel : ∀ {R : Type} {Ω_l Ω_r : LLBCSharp.State} {k_r k_l : ContITree Eff R},
      StateRelITree Ω_l Ω_r k_r k_l → Prop}
    (hsub : ↑LLBC.Iris.syncN ⊆ E) (hStateRel : StateRelSoundProp GF Eff P_rel)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    (henv : EnvMatchesBMap bMap env) {Ω : LLBCSharp.State} {s : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List (ContITree Eff R)} {e : ContITree Eff R}
    {h : SymEvalStmtITree prog fnEnv Ω s S K e} (hnn : h.IsNonNested P_rel)
    (hs : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true → s.noEmitBackCalls prog = Bool.true) :
    ⊢ StmtGoal (γt := γt) (st := st) (E := E) (GF := GF) prog fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω s S K e :=
  (stmt_sound_mutual hsub hStateRel hregions henv).1 hnn hs

end StmtSoundScaffold

end LeanDev.LLBCSharp.IrisWP
