import LeanDev.LLBCSharp.IrisWP.OwnState
import LeanDev.LLBCSharp.IrisWP.LLBCBridgeRules
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.IrisWP.ITreeSemRules
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Evaluation & Primitive Statement Soundness (`EvalAssignSound`)

Bridges `OwnStateWith` + `LLBCBridgeRules` + `ITreeSemRules`/`ITreeRefRules`:
1. Environment / block-map matching (`EnvMatchesBMap`), variable focusing, and owned place
   resolution (`twp_resolvePlace_owned_loanFrac`).
2. Runtime anonymous-value repackaging (`llbcInv_alloc_anon_copy`, `llbcInv_anon_left`,
   `llbcInv_anon_right`, `llbcInv_anon_pair`).
3. `EvalOp` and `EvalRval` ITree + LLBC/PL Iris WP soundness (`evalOp_sound`, `evalRval_sound`, `evalArgs_sound`).
4. Single-step `Stmt` soundness helpers (`stmt_assign_sound`, `stmt_output_sound`, `stmt_skip_sound`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Block-Map Matching, Variable Focusing, and Owned Place Resolution -/

section FocusAndPlace

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Runtime PL environment `env : PL.Iris.VarEnv` maps every allocated LLBC# variable
    in `bMap` to the same `PL.BlockId`. -/
def EnvMatchesBMap (bMap : LLBCSharp.Var → Option PL.BlockId)
    (env : PL.Iris.VarEnv) : Prop :=
  ∀ x bi, bMap x = some bi → env x = some bi

theorem EnvMatchesBMap.lookup {bMap : LLBCSharp.Var → Option PL.BlockId}
    {env : PL.Iris.VarEnv} (hm : EnvMatchesBMap bMap env) {x : LLBCSharp.Var}
    {bi : PL.BlockId} (hb : bMap x = some bi) :
    env x = some bi :=
  hm x bi hb

end FocusAndPlace

/-! ## Section 2: Runtime Anonymous-Value Allocation & Repackaging (`LLBCThread γt` / `LUpd`) -/

section AnonRepack

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Shared helper: allocate a fresh anonymous LLBC location `u ↦anon[γt] v` given a guard `P`
    discharging `ownValCellsNoAddr γt v`. -/
theorem llbcThread_alloc_anon_with {γt : LLBC.ThreadId} {E : CoPset} {v : LLBC.Val}
    {P : IProp GF} (his : v.isLLBC = Bool.true)
    (hcells : P ⊢@{IProp GF} LLBC.Iris.ownValCellsNoAddr γt v) :
    ⊢@{IProp GF} P -∗ LLBC.Iris.LUpd γt E iprop(∃ (u : LLBC.Unnamed), (u ↦anon[γt] v)) :=
  LLBC.Iris.LUpd_bupd (by
    iintro Hth HP
    iapply (LLBC.Iris.llbcThread_pack_anon his) $$ Hth
    iapply hcells $$ HP)

/-- Allocate a fresh anonymous LLBC location `u ↦anon[γt] v` for any copyable value `v` backed by
    `HasValConcretizes v vs`. -/
theorem llbcThread_alloc_anon_copy {γt : LLBC.ThreadId} {E : CoPset} {v : LLBC.Val} {vs : PL.PLVal}
    (his : v.isLLBC = Bool.true) (hcopy : LLBC.CopyVal v v) :
    ⊢@{IProp GF} LLBC.Iris.HasValConcretizes v vs -∗
      LLBC.Iris.LUpd γt E iprop(∃ (u : LLBC.Unnamed), (u ↦anon[γt] v)) :=
  llbcThread_alloc_anon_with his (LLBC.Iris.ownValCellsNoAddr_of_hasValConcretizes his hcopy)

/-- Allocate a fresh anonymous LLBC location `u ↦anon[γt] (.lit l)` for any literal `l`. -/
theorem llbcThread_alloc_anon_copy_lit {γt : LLBC.ThreadId} {E : CoPset} (l : LLBC.Lit) :
    ⊢@{IProp GF} LLBC.Iris.LUpd γt E iprop(∃ (u : LLBC.Unnamed), (u ↦anon[γt] (.lit l))) := by
  unfold LLBC.Iris.LUpd
  iintro Hth
  imod (LLBC.Iris.llbcThread_pack_anon (v := .lit l) rfl) $$ Hth [] with ⟨Hth', %u, Hu⟩
  · dsimp only [LLBC.Iris.ownValCellsNoAddr]; ipureintro; trivial
  · imodintro; iframe Hth'; iexists u; iexact Hu

/-- Repackage an anonymous value `u ↦anon[γt] v` into `∃ u', (u' ↦anon[γt] (.left v τ₁))`. -/
theorem llbcThread_anon_left {γt : LLBC.ThreadId} {E : CoPset}
    {u : LLBC.Unnamed} {v : LLBC.Val} (τ₁ : LLBC.Ty) :
    ⊢@{IProp GF} (u ↦anon[γt] v) -∗
      LLBC.Iris.LUpd γt E iprop(∃ u' : LLBC.Unnamed, (u' ↦anon[γt] (.left v τ₁))) :=
  LLBC.Iris.LUpd_bupd (by
    iintro Hth Hu
    imod LLBC.Iris.llbcThread_unpack_anon $$ Hth Hu with ⟨Hth₁, %his, Hno⟩
    have his' : (LLBC.Val.left v τ₁).isLLBC = Bool.true := by simpa [LLBC.Val.isLLBC] using his
    iapply (LLBC.Iris.llbcThread_pack_anon his') $$ Hth₁
    dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexact Hno)

/-- Repackage an anonymous value `u ↦anon[γt] v` into `∃ u', (u' ↦anon[γt] (.right v τ₀))`. -/
theorem llbcThread_anon_right {γt : LLBC.ThreadId} {E : CoPset}
    {u : LLBC.Unnamed} {v : LLBC.Val} (τ₀ : LLBC.Ty) :
    ⊢@{IProp GF} (u ↦anon[γt] v) -∗
      LLBC.Iris.LUpd γt E iprop(∃ u' : LLBC.Unnamed, (u' ↦anon[γt] (.right v τ₀))) :=
  LLBC.Iris.LUpd_bupd (by
    iintro Hth Hu
    imod LLBC.Iris.llbcThread_unpack_anon $$ Hth Hu with ⟨Hth₁, %his, Hno⟩
    have his' : (LLBC.Val.right v τ₀).isLLBC = Bool.true := by simpa [LLBC.Val.isLLBC] using his
    iapply (LLBC.Iris.llbcThread_pack_anon his') $$ Hth₁
    dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexact Hno)

/-- Combine two anonymous values `u₀ ↦anon[γt] v₀` and `u₁ ↦anon[γt] v₁` into `∃ u', (u' ↦anon[γt] (.pair v₀ v₁))`. -/
theorem llbcThread_anon_pair {γt : LLBC.ThreadId} {E : CoPset}
    {u₀ u₁ : LLBC.Unnamed} {v₀ v₁ : LLBC.Val} :
    ⊢@{IProp GF} (u₀ ↦anon[γt] v₀) -∗ (u₁ ↦anon[γt] v₁) -∗
      LLBC.Iris.LUpd γt E iprop(∃ u' : LLBC.Unnamed, (u' ↦anon[γt] (.pair v₀ v₁))) :=
  LLBC.Iris.LUpd_bupd₂ (by
    iintro Hth Hu₀ Hu₁
    imod LLBC.Iris.llbcThread_unpack_anon $$ Hth Hu₀ with ⟨Hth₁, %his₀, Hno₀⟩
    imod LLBC.Iris.llbcThread_unpack_anon $$ Hth₁ Hu₁ with ⟨Hth₂, %his₁, Hno₁⟩
    have his' : (LLBC.Val.pair v₀ v₁).isLLBC = Bool.true := by simp [LLBC.Val.isLLBC, his₀, his₁]
    iapply (LLBC.Iris.llbcThread_pack_anon his') $$ Hth₂
    dsimp only [LLBC.Iris.ownValCellsNoAddr]; iframe Hno₀ Hno₁)

end AnonRepack

/-! ## Section 3: Owned Place Resolution in `OwnStateWith` -/

section OwnedPlace

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem ltwp_resolvePlace_owned_loanFrac {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : DataVal} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv} {f_bor f_loan : FracMap} {Φ : PL.Iris.RtVal → IProp GF}
    (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      ((.block bi) ↦llbc[γt]{dq} v_loc) -∗
      OwnValLoanFrac γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym -∗
      (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc[γt]{dq} v_loc) -∗
        OwnValLoanFrac γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym -∗
        Φ (.val [.ptr a])) -∗
      LTWP γt (toRuntimePlace env (ofSymbolicPlace p)) s E Φ := by
  have haux := (@LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm →
      h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false ∧
      ∀ {Φ : PL.Iris.RtVal → IProp GF},
        Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
        ⊢@{IProp GF} ((.block bi) ↦llbc[γt]{dq} v_loc) -∗
          OwnValLoanFrac γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym -∗
          (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
            ((.block bi) ↦llbc[γt]{dq} v_loc) -∗
            OwnValLoanFrac γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym -∗ Φ (.val [.ptr a])) -∗
          LTWP γt (toRuntimePlace env (ofSymbolicPlace p)) s E Φ)
    (fun k p h _ => k ≠ .imm →
      h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false ∧
      ∀ {Φ : PL.Iris.RtVal → IProp GF},
        Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
        ⊢@{IProp GF} ((.block bi) ↦llbc[γt]{dq} v_loc) -∗
          OwnValLoanFrac γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym -∗
          (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
            ((.block bi) ↦llbc[γt]{dq} v_loc) -∗
            OwnValLoanFrac γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym -∗ Φ (.val [.ptr a])) -∗
          LTWP γt (toRuntimePlace env (ofSymbolicPlace p)) s E Φ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hres hk
  · exact haux.2.2 hroot henv
  · intro _ x τ _ _
    refine ⟨rfl, rfl, fun _ he => ?_⟩
    dsimp only [LLBCSharp.Place.rootVar] at he
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole]
    iintro Hloc Hv HΦ; iapply (ltwp_place_var he); iapply HΦ $$ [] Hloc Hv; iapply HasHoleAddr.block_here
  · intro _ p₀ h₀ _ _ _ _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro Hloc Hv HΦ; iapply LLBC.Iris.ltwp_place_proj
    iapply (ih_wp hr₀ he) $$ Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv; iexists a₀; isplit; · ipureintro; rfl
    rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p₀.ty .fst, PL.Addr.shift_zero]
    iapply HΦ $$ [] Hloc Hv; iapply HasHoleAddr.step_fst $$ Hha₀
  · intro _ p₀ h₀ v₀ v₁ _ hlook hfst ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    dsimp only [LLBCSharp.Place.rootVar] at hr₀
    rw [State.lookup_eq_root_valLookup, hr] at hlook
    simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hr₀, Option.bind_some] at hlook
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro Hloc Hv HΦ
    have hp_peek : OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym ⊢
        ⌜∃ v₀_llbc v₁_llbc, v_loc.lookup (toLLBCValHole (holeToValHole h₀)) = some (.pair v₀_llbc v₁_llbc) ∧
          v₀_llbc.sizeof = v₀.sizeof⌝ := by
      iintro Hv0
      icases OwnValLoanFrac.lookup_update_acc hlook hns $$ Hv0 with
        ⟨%u_llbc, %_, %_, %_, %_, %_, ⟨%hlu, _⟩, Hu, _⟩
      dsimp only [OwnValLoanFrac]
      icases Hu with ⟨%w₀, %w₁, %_, %_, %_, %_, %_, %_, ⟨%hw, _⟩, H₀, _⟩
      icases OwnValLoanFrac.sizeof_eq $$ H₀ with %hsz₀
      ipureintro; subst hw; exact ⟨w₀, w₁, hlu, hsz₀⟩
    icases ((BI.and_intro hp_peek .rfl).trans BI.persistent_and_sep_mp) $$ Hv with ⟨%hp, Hv⟩
    rcases hp with ⟨v₀_llbc, v₁_llbc, hlu, hsz₀⟩
    have hv₀_fst : v₀_llbc.sizeof = p₀.ty.fstSize := hsz₀.trans hfst
    iapply LLBC.Iris.ltwp_place_proj; iapply (ih_wp hr₀ he) $$ Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv; iexists a₀; isplit; · ipureintro; rfl
    rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p₀.ty .snd, ← hv₀_fst]
    iapply HΦ $$ [] Hloc Hv; iapply (HasHoleAddr.step_snd hlu) $$ Hha₀
  · intro _ p₀ h₀ _ _ _ _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro Hloc Hv HΦ; iapply LLBC.Iris.ltwp_place_proj
    iapply (ih_wp hr₀ he) $$ Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv; iexists a₀; isplit; · ipureintro; rfl
    rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p₀.ty .left]
    iapply HΦ $$ [] Hloc Hv; iapply HasHoleAddr.step_left $$ Hha₀
  · intro _ p₀ h₀ _ _ _ _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro Hloc Hv HΦ; iapply LLBC.Iris.ltwp_place_proj
    iapply (ih_wp hr₀ he) $$ Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv; iexists a₀; isplit; · ipureintro; rfl
    rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p₀.ty .right]
    iapply HΦ $$ [] Hloc Hv; iapply HasHoleAddr.step_right $$ Hha₀
  · intro _ p₀ h₀ ℓ v _ _ hlook ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    dsimp only [LLBCSharp.Place.rootVar] at hr₀
    rw [State.lookup_eq_root_valLookup, hr] at hlook
    simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hr₀, Option.bind_some] at hlook
    have hns_llbc : (toLLBCValHole (holeToValHole h₀)).insideSharedValue = Bool.false := by simpa using hns
    simp only [ofSymbolicPlace, toRuntimePlace_deref, holeToValHole, toLLBCValHole, toLLBCValStep]
    rw [← show (PL.Iris.EctxItem.load 1).fillItem (toRuntimePlace env (ofSymbolicPlace p₀)) =
        .load (toRuntimePlace env (ofSymbolicPlace p₀)) 1 from rfl]
    iintro Hloc Hv HΦ
    have hp_peek : OwnValLoanFrac (GF := GF) γt L S ρ f_bor f_loan v_root v_loc hv_root S_sym ⊢
        ⌜∃ v_in, v_loc.lookup (toLLBCValHole (holeToValHole h₀)) = some (.borrowMut (L ℓ) v_in)⌝ := by
      iintro Hv0
      icases OwnValLoanFrac.lookup_update_acc hlook hns $$ Hv0 with
        ⟨%u_llbc, %_, %_, %_, %_, %_, ⟨%hlu, _⟩, Hu, _⟩
      dsimp only [OwnValLoanFrac]
      icases Hu with ⟨%v_in, %heq, _⟩
      ipureintro; subst heq; exact ⟨v_in, hlu⟩
    icases ((BI.and_intro hp_peek .rfl).trans BI.persistent_and_sep_mp) $$ Hv with ⟨%hp, Hv⟩
    rcases hp with ⟨v_in, hlu⟩
    iapply (LLBC.Iris.ltwp_bind_fillItem (.load 1))
    iapply (ih_wp hr₀ he) $$ Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (ltwp_deref_mut_load hlu hns_llbc) $$ Hha₀ Hloc
    iintro %a' Hloc _ #Hha'; iapply HΦ $$ Hha' Hloc Hv
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

end OwnedPlace

/-! ## Section 4: Pure & ITree Place / Update Translation Helpers -/

section ITreePlaceHelpers

theorem ResolvePlaceIn.eq_resolvePlace_of_ne_imm {Ω : LLBCSharp.State} {k : LLBCSharp.Cap}
    {p : LLBCSharp.Place} {h : LLBCSharp.Hole} (hk : k ≠ .imm)
    (hres : LLBCSharp.ResolvePlaceIn Ω k p h) : LLBCSharp.ResolvePlace Ω k p h := by
  cases hres with
  | sub h => exact h
  | sharedLoan => exact False.elim (hk rfl)

private theorem resolvePlaceIn_imm_eq_or_loanShr {Ω : LLBCSharp.State} {k : LLBCSharp.Cap}
    {p : LLBCSharp.Place}
    (ih : ∀ {h₁ h₂ : LLBCSharp.Hole},
      LLBCSharp.ResolvePlace Ω k p h₁ → LLBCSharp.ResolvePlace Ω .imm p h₂ → h₂ = h₁)
    {h₁ : LLBCSharp.Hole} (hres₁ : LLBCSharp.ResolvePlace Ω k p h₁) :
    ∀ {h₂ : LLBCSharp.Hole}, LLBCSharp.ResolvePlaceIn Ω .imm p h₂ →
      h₂ = h₁ ∨ ∃ ℓ w, Ω.lookup h₁ = some (.loanShr ℓ w)
  | _, .sub hr₂ => Or.inl (ih hres₁ hr₂)
  | _, @LLBCSharp.ResolvePlaceIn.sharedLoan _ _ _ ℓ w hp₀ hl₀ =>
    match resolvePlaceIn_imm_eq_or_loanShr ih hres₁ hp₀ with
    | Or.inl heq => Or.inr ⟨ℓ, w, heq ▸ hl₀⟩
    | Or.inr hls => Or.inr hls

/-- Uniqueness of `.imm` resolution when a non-`.imm` (`mut`/`mov`) resolution exists. -/
theorem ResolvePlace.imm_eq_of_ne_imm {Ω : LLBCSharp.State} {k : LLBCSharp.Cap} (hk : k ≠ .imm) :
    ∀ {p : LLBCSharp.Place} {h₁ h₂ : LLBCSharp.Hole},
      LLBCSharp.ResolvePlace Ω k p h₁ → LLBCSharp.ResolvePlace Ω .imm p h₂ → h₂ = h₁
  | .var _ _, _, _, r₁, r₂ => by cases r₁; cases r₂; rfl
  | .proj _ .fst, _, _, r₁, r₂ => by
    cases r₁ with | projPairFst hp₁ hl₁ =>
    cases r₂ with | projPairFst hp₂ _ =>
    rcases resolvePlaceIn_imm_eq_or_loanShr (fun a b => ResolvePlace.imm_eq_of_ne_imm hk a b)
        (ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp₁) hp₂ with rfl | ⟨_, _, hls⟩
    · rfl
    · rw [hl₁] at hls; cases hls
  | .proj _ .snd, _, _, r₁, r₂ => by
    cases r₁ with | projPairSnd hp₁ hl₁ _ =>
    cases r₂ with | projPairSnd hp₂ _ _ =>
    rcases resolvePlaceIn_imm_eq_or_loanShr (fun a b => ResolvePlace.imm_eq_of_ne_imm hk a b)
        (ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp₁) hp₂ with rfl | ⟨_, _, hls⟩
    · rfl
    · rw [hl₁] at hls; cases hls
  | .proj _ .left, _, _, r₁, r₂ => by
    cases r₁ with | projSumLeft hp₁ hl₁ =>
    cases r₂ with | projSumLeft hp₂ _ =>
    rcases resolvePlaceIn_imm_eq_or_loanShr (fun a b => ResolvePlace.imm_eq_of_ne_imm hk a b)
        (ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp₁) hp₂ with rfl | ⟨_, _, hls⟩
    · rfl
    · rw [hl₁] at hls; cases hls
  | .proj _ .right, _, _, r₁, r₂ => by
    cases r₁ with | projSumRight hp₁ hl₁ =>
    cases r₂ with | projSumRight hp₂ _ =>
    rcases resolvePlaceIn_imm_eq_or_loanShr (fun a b => ResolvePlace.imm_eq_of_ne_imm hk a b)
        (ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp₁) hp₂ with rfl | ⟨_, _, hls⟩
    · rfl
    · rw [hl₁] at hls; cases hls
  | .deref _, _, _, r₁, r₂ => by
    rcases r₁ with _ | _ | _ | _ | _ | ⟨_, hp₁, hl₁⟩ | _
    · rcases r₂ with _ | _ | _ | _ | _ | ⟨_, hp₂, _⟩ | ⟨hp₂, hl₂, _⟩
      · rcases resolvePlaceIn_imm_eq_or_loanShr (fun a b => ResolvePlace.imm_eq_of_ne_imm hk a b)
            (ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp₁) hp₂ with rfl | ⟨_, _, hls⟩
        · rfl
        · rw [hl₁] at hls; cases hls
      · rcases resolvePlaceIn_imm_eq_or_loanShr (fun a b => ResolvePlace.imm_eq_of_ne_imm hk a b)
            (ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp₁) hp₂ with rfl | ⟨_, _, hls⟩
        · rw [hl₁] at hl₂; cases hl₂
        · rw [hl₁] at hls; cases hls
    · exact False.elim (hk rfl)

theorem stateLookup_eq_valLookup_of_ne_imm {Ω : LLBCSharp.State} {k : LLBCSharp.Cap}
    {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {v_root u : LLBCSharp.Val}
    (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (hlook : Ω.lookup h = some u) :
    v_root.lookup (holeToValHole h) = some u := by
  have hr := ResolvePlace.root_of_ne_imm hres hk
  rw [State.lookup_eq_root_valLookup, hr] at hlook
  simpa [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot] using hlook

private theorem valMatchesLLBC_stripLoans_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {u : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : DataVal}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    (hm : ValMatchesLLBCOwn L S ρ u u_pl hu S_sym) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (.sym σ) = some hu :=
  ValMatchesLLBCOwn.stripLoans_sym hm hstrip

theorem dataValLookup?_step_fst (hv : DataVal) (vh : LLBCSharp.ValHole) :
    dataValLookup? hv (vh.step .fst) =
      match dataValLookup? hv vh with | some (.pair a _) => some a | _ => none := rfl

theorem dataValLookup?_step_snd (hv : DataVal) (vh : LLBCSharp.ValHole) :
    dataValLookup? hv (vh.step .snd) =
      match dataValLookup? hv vh with | some (.pair _ b) => some b | _ => none := rfl

theorem dataValLookup?_step_left (hv : DataVal) (vh : LLBCSharp.ValHole) :
    dataValLookup? hv (vh.step .left) =
      match dataValLookup? hv vh with | some (.inl a) => some a | _ => none := rfl

theorem dataValLookup?_step_right (hv : DataVal) (vh : LLBCSharp.ValHole) :
    dataValLookup? hv (vh.step .right) =
      match dataValLookup? hv vh with | some (.inr b) => some b | _ => none := rfl

theorem dataValLookup?_step_borrowMut (hv : DataVal) (vh : LLBCSharp.ValHole) :
    dataValLookup? hv (vh.step .borrowMut) = dataValLookup? hv vh := rfl

theorem dataValUpdate?_step_fst (hv : DataVal) (vh : LLBCSharp.ValHole) (hw : DataVal) :
    dataValUpdate? hv (vh.step .fst) hw =
      match dataValLookup? hv vh with
      | some (.pair _ b) => dataValUpdate? hv vh (.pair hw b)
      | _ => none := rfl

theorem dataValUpdate?_step_snd (hv : DataVal) (vh : LLBCSharp.ValHole) (hw : DataVal) :
    dataValUpdate? hv (vh.step .snd) hw =
      match dataValLookup? hv vh with
      | some (.pair a _) => dataValUpdate? hv vh (.pair a hw)
      | _ => none := rfl

theorem dataValUpdate?_step_left (hv : DataVal) (vh : LLBCSharp.ValHole) (hw : DataVal) :
    dataValUpdate? hv (vh.step .left) hw =
      match dataValLookup? hv vh with
      | some (.inl _) => dataValUpdate? hv vh (.inl hw)
      | _ => none := rfl

theorem dataValUpdate?_step_right (hv : DataVal) (vh : LLBCSharp.ValHole) (hw : DataVal) :
    dataValUpdate? hv (vh.step .right) hw =
      match dataValLookup? hv vh with
      | some (.inr _) => dataValUpdate? hv vh (.inr hw)
      | _ => none := rfl

theorem dataValUpdate?_step_borrowMut (hv : DataVal) (vh : LLBCSharp.ValHole) (hw : DataVal) :
    dataValUpdate? hv (vh.step .borrowMut) hw = dataValUpdate? hv vh hw := rfl

end ITreePlaceHelpers

/-! ## Section 5: Intermediate Fractional State (`OwnIntermWith`) -/

section IntermState

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem OwnIdEntry.frac_isSome_iff_keep {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      OwnIdEntry γt L S S_sym ρ uMap bMap fracs loanFracs id v ∗
      ⌜∀ ℓ, (fracs id ℓ).isSome = v.containsBorrowShrRes ℓ⌝ := by
  have h : OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ⌜∀ ℓ, (fracs id ℓ).isSome = v.containsBorrowShrRes ℓ⌝ := by
    cases id with
    | var x =>
      dsimp only [OwnIdEntry, OwnVarEntry]; iintro ⟨%_, %_, %_, _, _, Hv⟩
      icases OwnValLoanFrac.frac_bor_isSome_iff $$ Hv with %hiff
      ipureintro; intro ℓ; rw [hiff ℓ, valContainsBorrowShrRes_eq]
    | unnamed u =>
      dsimp only [OwnIdEntry, OwnAnonEntry]; cases uMap u with
      | some _ =>
        iintro ⟨%_, %_, _, _, Hv⟩; icases OwnValLoanFrac.frac_bor_isSome_iff $$ Hv with %hiff
        ipureintro; intro ℓ; rw [hiff ℓ, valContainsBorrowShrRes_eq]
      | none =>
        iintro ⟨%_, %_, _, Hv⟩; icases OwnValLoanFrac.frac_bor_isSome_iff $$ Hv with %hiff
        ipureintro; intro ℓ; rw [hiff ℓ, valContainsBorrowShrRes_eq]
  exact (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp

end IntermState

/-! ## Section 6: State Step Invariance for `translatePlace` / `translatePlaceUpdate` -/

section StepRel

/-- Preorder on `LLBCSharp.Val` capturing all in-place updates performed by `EvalOp` and
    non-nested-shared `EvalRval` (`.bot`, `.loanMut`, `.loanShr` wrapping, and structural updates). -/
inductive ValUpdateStepRel : LLBCSharp.Val → LLBCSharp.Val → Prop where
  | refl (v : LLBCSharp.Val) : ValUpdateStepRel v v
  | mkBot {u : LLBCSharp.Val} {τ : LLBCSharp.Ty} (hsz : u.sizeof = τ.sizeof) :
      ValUpdateStepRel u (.bot τ)
  | mkLoanMut {u : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty}
      (hsz : u.sizeof = τ.sizeof) :
      ValUpdateStepRel u (.loanMut ℓ τ)
  | mkLoanShr (u : LLBCSharp.Val) (ℓ : LLBCSharp.Loan) :
      ValUpdateStepRel u (.loanShr ℓ u)
  | pair {a₀ a₁ b₀ b₁ : LLBCSharp.Val}
      (ha : ValUpdateStepRel a₀ a₁) (hb : ValUpdateStepRel b₀ b₁) :
      ValUpdateStepRel (.pair a₀ b₀) (.pair a₁ b₁)
  | left {a₀ a₁ : LLBCSharp.Val} (τ₁ : LLBCSharp.Ty) (ha : ValUpdateStepRel a₀ a₁) :
      ValUpdateStepRel (.left a₀ τ₁) (.left a₁ τ₁)
  | right {b₀ b₁ : LLBCSharp.Val} (τ₀ : LLBCSharp.Ty) (hb : ValUpdateStepRel b₀ b₁) :
      ValUpdateStepRel (.right b₀ τ₀) (.right b₁ τ₀)
  | borrowMut (ℓ : LLBCSharp.Loan) {a₀ a₁ : LLBCSharp.Val} (ha : ValUpdateStepRel a₀ a₁) :
      ValUpdateStepRel (.borrowMut ℓ a₀) (.borrowMut ℓ a₁)
  | loanShr (ℓ : LLBCSharp.Loan) {a₀ a₁ : LLBCSharp.Val} (ha : ValUpdateStepRel a₀ a₁) :
      ValUpdateStepRel (.loanShr ℓ a₀) (.loanShr ℓ a₁)
  | trans {a b c : LLBCSharp.Val} (h₁ : ValUpdateStepRel a b) (h₂ : ValUpdateStepRel b c) :
      ValUpdateStepRel a c

theorem ValUpdateStepRel.sizeof_eq {v₀ v₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel v₀ v₁) : v₀.sizeof = v₁.sizeof := by
  induction h with
  | refl _ => rfl
  | mkBot hsz | mkLoanMut hsz => simp [LLBCSharp.Val.sizeof, hsz]
  | mkLoanShr _ _ => rfl
  | pair _ _ iha ihb => simp [LLBCSharp.Val.sizeof, iha, ihb]
  | left _ _ iha | right _ _ iha => simp [LLBCSharp.Val.sizeof, iha]
  | borrowMut _ _ iha | loanShr _ _ iha => simp [LLBCSharp.Val.sizeof, iha]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ValUpdateStepRel.of_valUpdate {v₀ v₁ u w : LLBCSharp.Val} :
    ∀ {vh : LLBCSharp.ValHole},
      v₀.lookup vh = some u → v₀.update vh w = some v₁ →
      ValUpdateStepRel u w → ValUpdateStepRel v₀ v₁
  | .here, hlook, hupd, hrel => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hlook; subst hupd; exact hrel
  | .step vh δ, hlook, hupd, hrel => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook <;> simp only [LLBCSharp.Val.update] at hupd
    all_goals
      rcases hm : v₀.lookup vh with _ | p
      · rw [hm] at hlook; cases hlook
      rw [hm] at hlook hupd
    · cases p <;> try contradiction
      rename_i a b; cases hlook
      exact ValUpdateStepRel.of_valUpdate hm hupd (.pair hrel (.refl b))
    · cases p <;> try contradiction
      rename_i a b; cases hlook
      exact ValUpdateStepRel.of_valUpdate hm hupd (.pair (.refl a) hrel)
    · cases p <;> try contradiction
      rename_i a τ₁; cases hlook
      exact ValUpdateStepRel.of_valUpdate hm hupd (.left τ₁ hrel)
    · cases p <;> try contradiction
      rename_i b τ₀; cases hlook
      exact ValUpdateStepRel.of_valUpdate hm hupd (.right τ₀ hrel)
    · cases p <;> try contradiction
      rename_i ℓ a; cases hlook
      exact ValUpdateStepRel.of_valUpdate hm hupd (.borrowMut ℓ hrel)
    · cases p <;> try contradiction
      rename_i ℓ a; cases hlook
      exact ValUpdateStepRel.of_valUpdate hm hupd (.loanShr ℓ hrel)

/-- Environment-wise `ValUpdateStepRel` between states `Ω₀` and `Ω₁`. -/
def EnvStepRel (Ω₀ Ω₁ : LLBCSharp.State) : Prop :=
  ∀ id w₁, Ω₁ id = some w₁ → ∃ w₀, Ω₀ id = some w₀ ∧ ValUpdateStepRel w₀ w₁

theorem EnvStepRel.refl (Ω : LLBCSharp.State) : EnvStepRel Ω Ω := fun _ w h =>
  ⟨w, h, .refl w⟩

theorem EnvStepRel.trans {Ω₀ Ω₁ Ω₂ : LLBCSharp.State}
    (h₀₁ : EnvStepRel Ω₀ Ω₁) (h₁₂ : EnvStepRel Ω₁ Ω₂) : EnvStepRel Ω₀ Ω₂ := by
  intro id w₂ h₂
  obtain ⟨w₁, h₁, r₁₂⟩ := h₁₂ id w₂ h₂
  obtain ⟨w₀, h₀, r₀₁⟩ := h₀₁ id w₁ h₁
  exact ⟨w₀, h₀, .trans r₀₁ r₁₂⟩

theorem hole_root_eq_id_of_insideAbs_false :
    ∀ {h : LLBCSharp.Hole}, h.insideAbs = false → ∃ i, h.root = .id i
  | .id i, _ => ⟨i, rfl⟩
  | .step h _, hnot =>
    hole_root_eq_id_of_insideAbs_false (h := h) hnot

theorem EnvStepRel.of_set {Ω : LLBCSharp.State} {i : LLBCSharp.Ident} {v u : LLBCSharp.Val}
    (hlook : Ω i = some v) (hrel : ValUpdateStepRel v u) :
    EnvStepRel Ω (Ω.set i u) := by
  intro id w₁ h₁
  change (Ω.set i u).get? id = some w₁ at h₁
  rw [LLBCSharp.State.set_apply] at h₁
  by_cases heq : id = i
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h₁
    subst h₁; exact ⟨v, hlook, hrel⟩
  · have hbeq : (id == i) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h₁
    exact ⟨w₁, h₁, .refl w₁⟩

theorem EnvStepRel.of_update_not_insideAbs {Ω₀ Ω₁ : LLBCSharp.State}
    {h : LLBCSharp.Hole} {w u : LLBCSharp.Val}
    (hnotAbs : h.insideAbs = false) (hlook : Ω₀.lookup h = some w)
    (hupd : Ω₀.update h u = some Ω₁) (hrel : ValUpdateStepRel w u) :
    EnvStepRel Ω₀ Ω₁ := by
  obtain ⟨i, hi⟩ := hole_root_eq_id_of_insideAbs_false hnotAbs
  have hcases := State.update_eq_root_cases hupd
  rcases hcases with ⟨i', rfl, _, rfl⟩ | ⟨v_r, v_r', hlr, hvu, hur⟩
  · simp only [LLBCSharp.State.lookup] at hlook
    exact EnvStepRel.of_set hlook hrel
  · rw [hi, LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hlr
    have hlook_root := State.lookup_eq_root_valLookup Ω₀ h
    rw [hi, LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hlook_root
    rw [hlook, hlr, Option.bind_some] at hlook_root
    have hvrel := ValUpdateStepRel.of_valUpdate hlook_root.symm hvu hrel
    rw [hi, LLBCSharp.Hole.ofRoot] at hur
    simp only [LLBCSharp.State.update, Option.some.injEq] at hur
    subst hur
    exact EnvStepRel.of_set hlr hvrel

private theorem ValUpdateStepRel.eq_pair_of_pair_aux {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    ∀ {a₁ b₁}, w₁ = .pair a₁ b₁ →
      ∃ a₀ b₀, w₀ = .pair a₀ b₀ ∧ ValUpdateStepRel a₀ a₁ ∧ ValUpdateStepRel b₀ b₁ := by
  induction h with
  | refl _ => intro a₁ b₁ heq; subst heq; exact ⟨a₁, b₁, rfl, .refl _, .refl _⟩
  | mkBot _ | mkLoanMut _ | mkLoanShr _ _ => intro _ _ heq; cases heq
  | pair ha hb _ _ =>
    intro _ _ heq; cases heq; exact ⟨_, _, rfl, ha, hb⟩
  | left _ _ _ | right _ _ _ | borrowMut _ _ _ | loanShr _ _ _ =>
    intro _ _ heq; cases heq
  | trans _ _ ih₁ ih₂ =>
    intro a₁ b₁ heq
    obtain ⟨am, bm, rfl, ham, hbm⟩ := ih₂ heq
    obtain ⟨a₀, b₀, rfl, ha₀, hb₀⟩ := ih₁ rfl
    exact ⟨a₀, b₀, rfl, .trans ha₀ ham, .trans hb₀ hbm⟩

theorem ValUpdateStepRel.eq_pair_of_pair {w₀ a₁ b₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ (.pair a₁ b₁)) :
    ∃ a₀ b₀, w₀ = .pair a₀ b₀ ∧ ValUpdateStepRel a₀ a₁ ∧ ValUpdateStepRel b₀ b₁ :=
  h.eq_pair_of_pair_aux rfl

private theorem ValUpdateStepRel.eq_left_of_left_aux {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    ∀ {a₁ τ₁}, w₁ = .left a₁ τ₁ → ∃ a₀, w₀ = .left a₀ τ₁ ∧ ValUpdateStepRel a₀ a₁ := by
  induction h with
  | refl _ => intro a₁ τ₁ heq; subst heq; exact ⟨a₁, rfl, .refl _⟩
  | mkBot _ | mkLoanMut _ | mkLoanShr _ _ | pair _ _ _ _ | right _ _ _ | borrowMut _ _ _ | loanShr _ _ _ =>
    intro _ _ heq; cases heq
  | left τ₁ ha _ => intro _ _ heq; cases heq; exact ⟨_, rfl, ha⟩
  | trans _ _ ih₁ ih₂ =>
    intro a₁ τ₁ heq
    obtain ⟨am, rfl, ham⟩ := ih₂ heq
    obtain ⟨a₀, rfl, ha₀⟩ := ih₁ rfl
    exact ⟨a₀, rfl, .trans ha₀ ham⟩

theorem ValUpdateStepRel.eq_left_of_left {w₀ a₁ : LLBCSharp.Val} {τ₁ : LLBCSharp.Ty}
    (h : ValUpdateStepRel w₀ (.left a₁ τ₁)) :
    ∃ a₀, w₀ = .left a₀ τ₁ ∧ ValUpdateStepRel a₀ a₁ :=
  h.eq_left_of_left_aux rfl

private theorem ValUpdateStepRel.eq_right_of_right_aux {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    ∀ {b₁ τ₀}, w₁ = .right b₁ τ₀ → ∃ b₀, w₀ = .right b₀ τ₀ ∧ ValUpdateStepRel b₀ b₁ := by
  induction h with
  | refl _ => intro b₁ τ₀ heq; subst heq; exact ⟨b₁, rfl, .refl _⟩
  | mkBot _ | mkLoanMut _ | mkLoanShr _ _ | pair _ _ _ _ | left _ _ _ | borrowMut _ _ _ | loanShr _ _ _ =>
    intro _ _ heq; cases heq
  | right τ₀ hb _ => intro _ _ heq; cases heq; exact ⟨_, rfl, hb⟩
  | trans _ _ ih₁ ih₂ =>
    intro b₁ τ₀ heq
    obtain ⟨bm, rfl, hbm⟩ := ih₂ heq
    obtain ⟨b₀, rfl, hb₀⟩ := ih₁ rfl
    exact ⟨b₀, rfl, .trans hb₀ hbm⟩

theorem ValUpdateStepRel.eq_right_of_right {w₀ b₁ : LLBCSharp.Val} {τ₀ : LLBCSharp.Ty}
    (h : ValUpdateStepRel w₀ (.right b₁ τ₀)) :
    ∃ b₀, w₀ = .right b₀ τ₀ ∧ ValUpdateStepRel b₀ b₁ :=
  h.eq_right_of_right_aux rfl

private theorem ValUpdateStepRel.eq_borrowMut_of_borrowMut_aux {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    ∀ {ℓ a₁}, w₁ = .borrowMut ℓ a₁ → ∃ a₀, w₀ = .borrowMut ℓ a₀ ∧ ValUpdateStepRel a₀ a₁ := by
  induction h with
  | refl _ => intro ℓ a₁ heq; subst heq; exact ⟨a₁, rfl, .refl _⟩
  | mkBot _ | mkLoanMut _ | mkLoanShr _ _ | pair _ _ _ _ | left _ _ _ | right _ _ _ | loanShr _ _ _ =>
    intro _ _ heq; cases heq
  | borrowMut ℓ ha _ => intro _ _ heq; cases heq; exact ⟨_, rfl, ha⟩
  | trans _ _ ih₁ ih₂ =>
    intro ℓ a₁ heq
    obtain ⟨am, rfl, ham⟩ := ih₂ heq
    obtain ⟨a₀, rfl, ha₀⟩ := ih₁ rfl
    exact ⟨a₀, rfl, .trans ha₀ ham⟩

theorem ValUpdateStepRel.eq_borrowMut_of_borrowMut {w₀ a₁ : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (h : ValUpdateStepRel w₀ (.borrowMut ℓ a₁)) :
    ∃ a₀, w₀ = .borrowMut ℓ a₀ ∧ ValUpdateStepRel a₀ a₁ :=
  h.eq_borrowMut_of_borrowMut_aux rfl

theorem ValUpdateStepRel.stripLoans_not_bot_not_loanMut {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    w₁.stripLoans.isBot = false → (∀ ℓ τ, w₁.stripLoans ≠ .loanMut ℓ τ) →
    w₀.stripLoans.isBot = false ∧ (∀ ℓ τ, w₀.stripLoans ≠ .loanMut ℓ τ) := by
  induction h with
  | refl _ => exact fun hb hm => ⟨hb, hm⟩
  | mkBot _ => intro hb; cases hb
  | mkLoanMut _ => intro _ hm; exact absurd rfl (hm _ _)
  | mkLoanShr _ _ => exact fun hb hm => ⟨hb, hm⟩
  | pair _ _ _ _ | left _ _ _ | right _ _ _ | borrowMut _ _ _ =>
    intro _ _; refine ⟨rfl, fun _ _ hne => ?_⟩; cases hne
  | loanShr _ _ ih => exact ih
  | trans _ _ ih₁ ih₂ => intro hb hm; exact ih₁ (ih₂ hb hm).1 (ih₂ hb hm).2

theorem ValUpdateStepRel.stripLoans_sym_iff {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    w₁.stripLoans.isBot = false → (∀ ℓ τ, w₁.stripLoans ≠ .loanMut ℓ τ) →
    ∀ σ τ, w₀.stripLoans = .sym σ τ ↔ w₁.stripLoans = .sym σ τ := by
  induction h with
  | refl _ => exact fun _ _ _ _ => Iff.rfl
  | mkBot _ => intro hb; cases hb
  | mkLoanMut _ => intro _ hm; exact absurd rfl (hm _ _)
  | mkLoanShr _ _ => exact fun _ _ _ _ => Iff.rfl
  | pair _ _ _ _ | left _ _ _ | right _ _ _ | borrowMut _ _ _ =>
    intro _ _ σ τ; constructor <;> (intro h; cases h)
  | loanShr _ _ ih => exact ih
  | @trans a b c h₁₂ h₂₃ ih₁ ih₂ =>
    intro hb hm σ τ
    have hmid := h₂₃.stripLoans_not_bot_not_loanMut hb hm
    exact (ih₁ hmid.1 hmid.2 σ τ).trans (ih₂ hb hm σ τ)

theorem ValUpdateStepRel.stripLoans_symB_iff {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    w₁.stripLoans.isBot = false → (∀ ℓ τ, w₁.stripLoans ≠ .loanMut ℓ τ) →
    ∀ σ τ, w₀.stripLoans = .symB σ τ ↔ w₁.stripLoans = .symB σ τ := by
  induction h with
  | refl _ => exact fun _ _ _ _ => Iff.rfl
  | mkBot _ => intro hb; cases hb
  | mkLoanMut _ => intro _ hm; exact absurd rfl (hm _ _)
  | mkLoanShr _ _ => exact fun _ _ _ _ => Iff.rfl
  | pair _ _ _ _ | left _ _ _ | right _ _ _ | borrowMut _ _ _ =>
    intro _ _ σ τ; constructor <;> (intro h; cases h)
  | loanShr _ _ ih => exact ih
  | @trans a b c h₁₂ h₂₃ ih₁ ih₂ =>
    intro hb hm σ τ
    have hmid := h₂₃.stripLoans_not_bot_not_loanMut hb hm
    exact (ih₁ hmid.1 hmid.2 σ τ).trans (ih₂ hb hm σ τ)

theorem Val.containsSym_of_stripLoans_sym {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} :
    ∀ {w : LLBCSharp.Val}, w.stripLoans = .sym σ τ → w.containsSym σ = true
  | .sym σ' _, h => by
    simp only [LLBCSharp.Val.stripLoans] at h; cases h
    change (σ == σ) = true; exact beq_self_eq_true σ
  | .loanShr _ w, h => by
    change w.stripLoans = .sym σ τ at h
    change w.containsSym σ = true
    exact Val.containsSym_of_stripLoans_sym h
  | .lit _, h | .rawPtr _ _ _, h | .bot _, h | .loanMut _ _, h | .borrowShr _ _, h
  | .borrowRes _ _, h | .ignored _, h | .left _ _, h | .right _ _, h
  | .borrowMut _ _, h | .pair _ _, h | .symB _ _, h => by
    simp only [LLBCSharp.Val.stripLoans] at h; cases h

theorem Val.containsSym_of_stripLoans_symB {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} :
    ∀ {w : LLBCSharp.Val}, w.stripLoans = .symB σ τ → w.containsSym σ = true
  | .symB σ' _, h => by
    simp only [LLBCSharp.Val.stripLoans] at h; cases h
    change (σ == σ) = true; exact beq_self_eq_true σ
  | .loanShr _ w, h => by
    change w.stripLoans = .symB σ τ at h
    change w.containsSym σ = true
    exact Val.containsSym_of_stripLoans_symB h
  | .lit _, h | .rawPtr _ _ _, h | .bot _, h | .loanMut _ _, h | .borrowShr _ _, h
  | .borrowRes _ _, h | .ignored _, h | .left _ _, h | .right _ _, h
  | .borrowMut _ _, h | .pair _ _, h | .sym _ _, h => by
    simp only [LLBCSharp.Val.stripLoans] at h; cases h

private theorem list_perm_append_right_cancel {α : Type} [DecidableEq α] {l₁ l₂ r : List α}
    (h : (l₁ ++ r).Perm (l₂ ++ r)) : l₁.Perm l₂ :=
  List.perm_iff_count.mpr fun a => by
    have hc := (List.perm_iff_count.mp h) a
    simp only [List.count_append] at hc; omega

theorem valAllSymBs_lookup_update :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (valAllSymBs v ++ valAllSymBs w).Perm (valAllSymBs v' ++ valAllSymBs u)
  | .here, v, u, w, v', hl, hupd => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hl; subst hupd; exact List.perm_append_comm
  | .step vh δ, v, u, w, v', hl, hupd => by
    cases hm : v.lookup vh with
    | none =>
      cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> rw [hm] at hl <;> cases hl
    | some p =>
      cases δ <;> cases p <;>
        simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, hm] at hl hupd <;> try cases hl
      · rename_i b
        have ih := valAllSymBs_lookup_update hm hupd (w := .pair w b)
        simp only [valAllSymBs] at ih
        exact list_perm_append_right_cancel (r := valAllSymBs b) (by simpa only [List.append_assoc] using ih)
      · rename_i a
        have ih := valAllSymBs_lookup_update hm hupd (w := .pair a w)
        simp only [valAllSymBs] at ih
        have hL : ((valAllSymBs v ++ valAllSymBs w) ++ valAllSymBs a).Perm
            (valAllSymBs v ++ (valAllSymBs a ++ valAllSymBs w)) := by
          simpa only [List.append_assoc] using List.Perm.append_left (valAllSymBs v) List.perm_append_comm
        have hR : (valAllSymBs v' ++ (valAllSymBs a ++ valAllSymBs u)).Perm
            ((valAllSymBs v' ++ valAllSymBs u) ++ valAllSymBs a) := by
          simpa only [List.append_assoc] using List.Perm.append_left (valAllSymBs v') List.perm_append_comm
        exact list_perm_append_right_cancel ((hL.trans ih).trans hR)
      · simpa [valAllSymBs] using valAllSymBs_lookup_update hm hupd
      · simpa [valAllSymBs] using valAllSymBs_lookup_update hm hupd
      · simpa [valAllSymBs] using valAllSymBs_lookup_update hm hupd
      · simpa [valAllSymBs] using valAllSymBs_lookup_update hm hupd

theorem valContainsSymB_eq_false_of_copyValEnvI {m : LLBCSharp.SymMode}
    {S : EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S v v' ρ') :
    (∀ σ, valContainsSymB σ v = false) ∧ (∀ σ, valContainsSymB σ v' = false) := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ =>
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨fun σ => by simp [valContainsSymB, ih₀.1 σ, ih₁.1 σ],
      fun σ => by simp [valContainsSymB, ih₀.2 σ, ih₁.2 σ]⟩

theorem valAllSymBs_eq_nil_of_copyValEnvI {m : LLBCSharp.SymMode}
    {S : EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S v v' ρ') : valAllSymBs v' = [] := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [valAllSymBs, ih₀, ih₁]

theorem stateValSymBs_set_perm {Ω : LLBCSharp.State} {id : LLBCSharp.Ident} {v w : LLBCSharp.Val}
    {add sub : List LLBCSharp.SymId}
    (hget : Ω id = some v)
    (hp : (valAllSymBs v ++ add).Perm (valAllSymBs w ++ sub)) :
    (stateValSymBs Ω ++ add).Perm (stateValSymBs (Ω.set id w) ++ sub) := by
  dsimp only [stateValSymBs, LLBCSharp.State.set]
  have h1 := stateEnvSymBs_delete hget
  have h2 := stateEnvSymBs_insert_delete (env := Ω.env) (id := id) (w := w)
  have hL : ((stateEnvSymBs Ω.env ++ Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs) ++ add).Perm
      ((valAllSymBs v ++ add) ++
        (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) ++
          Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs)) := by
    have ha := List.Perm.append_right (Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs) h1
    have hb := (List.Perm.append_right add ha).trans List.perm_append_comm
    simpa only [List.append_assoc] using
      ((List.Perm.append_right add ha).trans
        (by simpa only [List.append_assoc] using
          (List.Perm.append_left (valAllSymBs v)
            (List.perm_append_comm (l₁ := stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) ++
              Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs) (l₂ := add)))))
  have hR : ((valAllSymBs w ++ sub) ++
        (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) ++
          Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs)).Perm
      ((stateEnvSymBs (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env id w) ++
        Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs) ++ sub) := by
    have ha := List.Perm.append_right (Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs) h2.symm
    have hreassoc : (valAllSymBs w ++ (sub ++
          (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id) ++
            Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs))).Perm
        ((stateEnvSymBs (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env id w) ++
          Ω.abs.flatMap fun A => A.vals.flatMap valAllSymBs) ++ sub) := by
      simpa only [List.append_assoc] using
        ((List.Perm.append_left (valAllSymBs w) List.perm_append_comm).trans
          (by simpa only [List.append_assoc] using List.Perm.append_right sub ha))
    simpa only [List.append_assoc] using hreassoc
  exact hL.trans ((List.Perm.append_right _ hp).trans hR)

theorem Val.containsSym_of_lookup {σ : LLBCSharp.SymId} :
    ∀ {vh : LLBCSharp.ValHole} {v w : LLBCSharp.Val},
      v.lookup vh = some w → w.containsSym σ = true → v.containsSym σ = true
  | .here, v, w, hlook, hsym => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlook; subst hlook; exact hsym
  | .step vh δ, v, w, hlook, hsym => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlook
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hlook; cases hlook
      | some u =>
        rw [hm] at hlook; cases u <;> try cases hlook
        all_goals
          apply Val.containsSym_of_lookup hm
          first
          | exact hsym
          | (change (_ || _) = true; simp [hsym])

theorem ResolvePlace.of_envStepRel_ne_imm {Ω₀ Ω₁ : LLBCSharp.State}
    (hstep : EnvStepRel Ω₀ Ω₁) {k : LLBCSharp.Cap} (hk : k ≠ .imm) :
    ∀ {p : LLBCSharp.Place} {h : LLBCSharp.Hole},
      LLBCSharp.ResolvePlace Ω₁ k p h →
      LLBCSharp.ResolvePlace Ω₀ k p h ∧
        (∀ w₁, Ω₁.lookup h = some w₁ → ∃ w₀, Ω₀.lookup h = some w₀ ∧ ValUpdateStepRel w₀ w₁)
  | .var x τ, h, hres => by
    cases hres with | base hin =>
    cases hm : Ω₁ (.var x) with
    | none => simp only [LLBCSharp.State.inDom, hm, Option.isSome] at hin; cases hin
    | some w₁ =>
      obtain ⟨w₀, hl₀, r₀⟩ := hstep (.var x) w₁ hm
      refine ⟨.base (by simp [LLBCSharp.State.inDom, hl₀]), fun w₁' hw => ?_⟩
      change Ω₁ (.var x) = some w₁' at hw; rw [hm] at hw; cases hw
      exact ⟨w₀, hl₀, r₀⟩
  | .deref q, h, hres => by
    cases hres with
    | derefMutBorrow hcap hq hlook =>
      have hq₁ := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hq
      obtain ⟨hq₀, hlk⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hq₁
      obtain ⟨u₀, hl₀, r₀⟩ := hlk _ hlook
      obtain ⟨a₀, rfl, ha₀⟩ := r₀.eq_borrowMut_of_borrowMut
      refine ⟨.derefMutBorrow hcap (.sub hq₀) hl₀, fun w₁ hw => ?_⟩
      change (match Ω₁.lookup _ with | some (.borrowMut _ a) => some a | _ => none) = some w₁ at hw
      rw [hlook] at hw; cases hw
      exact ⟨a₀, by change (match Ω₀.lookup _ with | some (.borrowMut _ a) => some a | _ => none) = some a₀; rw [hl₀], ha₀⟩
    | derefSharedBorrow => exact absurd rfl hk
  | .proj q .fst, h, hres => by
    cases hres with | projPairFst hq hlook =>
    have hq₁ := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hq
    obtain ⟨hq₀, hlk⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hq₁
    obtain ⟨u₀, hl₀, r₀⟩ := hlk _ hlook
    obtain ⟨a₀, b₀, rfl, ha₀, _⟩ := r₀.eq_pair_of_pair
    refine ⟨.projPairFst (.sub hq₀) hl₀, fun w₁ hw => ?_⟩
    change (match Ω₁.lookup _ with | some (.pair a _) => some a | _ => none) = some w₁ at hw
    rw [hlook] at hw; cases hw
    exact ⟨a₀, by change (match Ω₀.lookup _ with | some (.pair a _) => some a | _ => none) = some a₀; rw [hl₀], ha₀⟩
  | .proj q .snd, h, hres => by
    cases hres with | projPairSnd hq hlook hsz =>
    have hq₁ := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hq
    obtain ⟨hq₀, hlk⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hq₁
    obtain ⟨u₀, hl₀, r₀⟩ := hlk _ hlook
    obtain ⟨a₀, b₀, rfl, ha₀, hb₀⟩ := r₀.eq_pair_of_pair
    refine ⟨.projPairSnd (.sub hq₀) hl₀ (ha₀.sizeof_eq.trans hsz), fun w₁ hw => ?_⟩
    change (match Ω₁.lookup _ with | some (.pair _ b) => some b | _ => none) = some w₁ at hw
    rw [hlook] at hw; cases hw
    exact ⟨b₀, by change (match Ω₀.lookup _ with | some (.pair _ b) => some b | _ => none) = some b₀; rw [hl₀], hb₀⟩
  | .proj q .left, h, hres => by
    cases hres with | projSumLeft hq hlook =>
    have hq₁ := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hq
    obtain ⟨hq₀, hlk⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hq₁
    obtain ⟨u₀, hl₀, r₀⟩ := hlk _ hlook
    obtain ⟨a₀, rfl, ha₀⟩ := r₀.eq_left_of_left
    refine ⟨.projSumLeft (.sub hq₀) hl₀, fun w₁ hw => ?_⟩
    change (match Ω₁.lookup _ with | some (.left a _) => some a | _ => none) = some w₁ at hw
    rw [hlook] at hw; cases hw
    exact ⟨a₀, by change (match Ω₀.lookup _ with | some (.left a _) => some a | _ => none) = some a₀; rw [hl₀], ha₀⟩
  | .proj q .right, h, hres => by
    cases hres with | projSumRight hq hlook =>
    have hq₁ := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hq
    obtain ⟨hq₀, hlk⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hq₁
    obtain ⟨u₀, hl₀, r₀⟩ := hlk _ hlook
    obtain ⟨b₀, rfl, hb₀⟩ := r₀.eq_right_of_right
    refine ⟨.projSumRight (.sub hq₀) hl₀, fun w₁ hw => ?_⟩
    change (match Ω₁.lookup _ with | some (.right b _) => some b | _ => none) = some w₁ at hw
    rw [hlook] at hw; cases hw
    exact ⟨b₀, by change (match Ω₀.lookup _ with | some (.right b _) => some b | _ => none) = some b₀; rw [hl₀], hb₀⟩

theorem hole_insideAbs_false_of_root_id {i : LLBCSharp.Ident} :
    ∀ {h : LLBCSharp.Hole}, h.root = .id i → h.insideAbs = false
  | .id _, _ => rfl
  | .step h _, hr => hole_insideAbs_false_of_root_id (h := h) hr

theorem ValMatchesLLBC.translatePlace_of_envStepRel {E : LeanDev.ITree.Effect}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₀ : SemEnv E} {ρ₁ : DataEnv}
    {Ω₀ Ω₁ : LLBCSharp.State} {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : DataVal}
    (hm_root : ValMatchesLLBCOwn L S ρ₁ v_root u_root hv_root S_sym) :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole} {u : LLBCSharp.Val},
      EnvStepRel Ω₀ Ω₁ →
      LLBCSharp.ResolvePlace Ω₁ k p h → k ≠ .imm →
      Ω₁ (.var p.rootVar) = some v_root → Ω₁.lookup h = some u →
      u.stripLoans.isBot = false → (∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ) →
      ρ₀.getVar (.prog p.rootVar) = some hv_root →
      ρ₁.lookup? (.prog p.rootVar) = some hv_root →
      (∀ σ, Ω₁.containsSym σ → ρ₀.getVar (.sym σ) = ρ₁.lookup? (.sym σ)) →
      ∃ hu, dataValLookup? hv_root (holeToValHole h) = some hu ∧
        translatePlaceITree Ω₀ p ρ₀ = LeanDev.ITree.ITree.ret hu
  | .var x τ, _, _, _, _, hres, _, _, _, _, _, hρ₀, _, _ => by
    cases hres
    exact ⟨hv_root, rfl, translatePlaceITree_var Ω₀ x τ hρ₀⟩
  | .deref q, k, _, _, hstep, hres, hk, hroot, _, _, _, hρ₀, hρ₁, hsym => by
    cases hres with
    | @derefMutBorrow _ _ h₀ ℓ _ _ hp hl =>
      have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
      obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
        hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
      refine ⟨hv₀, ?_, hev_q⟩
      rw [show holeToValHole (h₀.step .borrowMut) = (holeToValHole h₀).step .borrowMut from rfl,
        dataValLookup?_step_borrowMut]; exact hlu₀
    | derefSharedBorrow => exact absurd rfl hk
  | .proj q .fst, k, _, _, hstep, hres, hk, hroot, _, _, _, hρ₀, hρ₁, hsym => by
    cases hres with | @projPairFst _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _, _⟩
    refine ⟨ha, ?_, translatePlaceITree_proj_fst Ω₀ q ρ₀ hev_q⟩
    rw [show holeToValHole (h₀.step .fst) = (holeToValHole h₀).step .fst from rfl,
      dataValLookup?_step_fst, hlu₀']
  | .proj q .snd, k, _, _, hstep, hres, hk, hroot, _, _, _, hρ₀, hρ₁, hsym => by
    cases hres with | @projPairSnd _ _ h₀ _ _ hp hl _ =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, _, hb, _, rfl, _, _⟩
    refine ⟨hb, ?_, translatePlaceITree_proj_snd Ω₀ q ρ₀ hev_q⟩
    rw [show holeToValHole (h₀.step .snd) = (holeToValHole h₀).step .snd from rfl,
      dataValLookup?_step_snd, hlu₀']
  | .proj q .left, k, _, u, hstep, hres, hk, hroot, hlook, hnb, hnm, hρ₀, hρ₁, hsym => by
    have hres_orig := hres
    cases hres with | @projSumLeft _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    have hl_u := stateLookup_eq_valLookup_of_ne_imm hres_orig hk hroot hlook
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _⟩
    have hlu_step : dataValLookup? hv_root (holeToValHole (h₀.step .left)) = some ha := by
      rw [show holeToValHole (h₀.step .left) = (holeToValHole h₀).step .left from rfl,
        dataValLookup?_step_left, hlu₀']
    obtain ⟨_, ha', _, hlu_u, hmu⟩ := ValMatchesLLBCOwn.lookup hl_u hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hres_orig.insideSharedValue_false_of_ne_imm hk)
    rw [hlu_step] at hlu_u; cases hlu_u
    refine ⟨ha, hlu_step, translatePlaceITree_proj_left Ω₀ q ρ₀ ?_ (fun _ => hev_q)⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    obtain ⟨hres₀, hlk₀⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hres_orig
    have heq_h := ResolvePlace.imm_eq_of_ne_imm hk hres₀ hres_rd
    subst heq_h
    obtain ⟨w₀', hlook_w₀', hrel⟩ := hlk₀ u hlook
    rw [hlook_w₀'] at hlook_rd; cases hlook_rd
    rcases hstrip with hstrip | hstrip
    · have hu_sym := (ValUpdateStepRel.stripLoans_sym_iff hrel hnb hnm σ τ).mp hstrip
      have hcontains : Ω₁.containsSym σ :=
        Or.inl ⟨.var q.rootVar, v_root, hroot, Val.containsSym_of_lookup hl_u (Val.containsSym_of_stripLoans_sym hu_sym)⟩
      rw [hsym σ hcontains]
      exact valMatchesLLBC_stripLoans_sym hmu hu_sym
    · have hu_sym := (ValUpdateStepRel.stripLoans_symB_iff hrel hnb hnm σ τ).mp hstrip
      have hcontains : Ω₁.containsSym σ :=
        Or.inl ⟨.var q.rootVar, v_root, hroot, Val.containsSym_of_lookup hl_u (Val.containsSym_of_stripLoans_symB hu_sym)⟩
      rw [hsym σ hcontains]
      exact (ValMatchesLLBCOwn.stripLoans_symB hmu hu_sym).1
  | .proj q .right, k, _, u, hstep, hres, hk, hroot, hlook, hnb, hnm, hρ₀, hρ₁, hsym => by
    have hres_orig := hres
    cases hres with | @projSumRight _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    have hl_u := stateLookup_eq_valLookup_of_ne_imm hres_orig hk hroot hlook
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, hb, _, _, rfl, _⟩
    have hlu_step : dataValLookup? hv_root (holeToValHole (h₀.step .right)) = some hb := by
      rw [show holeToValHole (h₀.step .right) = (holeToValHole h₀).step .right from rfl,
        dataValLookup?_step_right, hlu₀']
    obtain ⟨_, hb', _, hlu_u, hmu⟩ := ValMatchesLLBCOwn.lookup hl_u hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hres_orig.insideSharedValue_false_of_ne_imm hk)
    rw [hlu_step] at hlu_u; cases hlu_u
    refine ⟨hb, hlu_step, translatePlaceITree_proj_right Ω₀ q ρ₀ ?_ (fun _ => hev_q)⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    obtain ⟨hres₀, hlk₀⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hres_orig
    have heq_h := ResolvePlace.imm_eq_of_ne_imm hk hres₀ hres_rd
    subst heq_h
    obtain ⟨w₀', hlook_w₀', hrel⟩ := hlk₀ u hlook
    rw [hlook_w₀'] at hlook_rd; cases hlook_rd
    rcases hstrip with hstrip | hstrip
    · have hu_sym := (ValUpdateStepRel.stripLoans_sym_iff hrel hnb hnm σ τ).mp hstrip
      have hcontains : Ω₁.containsSym σ :=
        Or.inl ⟨.var q.rootVar, v_root, hroot, Val.containsSym_of_lookup hl_u (Val.containsSym_of_stripLoans_sym hu_sym)⟩
      rw [hsym σ hcontains]
      exact valMatchesLLBC_stripLoans_sym hmu hu_sym
    · have hu_sym := (ValUpdateStepRel.stripLoans_symB_iff hrel hnb hnm σ τ).mp hstrip
      have hcontains : Ω₁.containsSym σ :=
        Or.inl ⟨.var q.rootVar, v_root, hroot, Val.containsSym_of_lookup hl_u (Val.containsSym_of_stripLoans_symB hu_sym)⟩
      rw [hsym σ hcontains]
      exact (ValMatchesLLBCOwn.stripLoans_symB hmu hu_sym).1

theorem ValMatchesLLBC.translatePlaceUpdate_of_envStepRel {E : LeanDev.ITree.Effect}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₀ : SemEnv E} {ρ₁ : DataEnv}
    {Ω₀ Ω₁ : LLBCSharp.State} {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : DataVal}
    (hm_root : ValMatchesLLBCOwn L S ρ₁ v_root u_root hv_root S_sym) :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole}
      {rhs : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.SumE LeanDev.ITree.BaseE E) DataVal}
      {hv_new : DataVal},
      EnvStepRel Ω₀ Ω₁ →
      LLBCSharp.ResolvePlace Ω₁ k p h → k ≠ .imm →
      Ω₁ (.var p.rootVar) = some v_root →
      ρ₀.getVar (.prog p.rootVar) = some hv_root →
      ρ₁.lookup? (.prog p.rootVar) = some hv_root →
      (∀ σ, Ω₁.containsSym σ → ρ₀.getVar (.sym σ) = ρ₁.lookup? (.sym σ)) →
      rhs ρ₀ = LeanDev.ITree.ITree.ret hv_new →
      ∃ hv_root', dataValUpdate? hv_root (holeToValHole h) hv_new = some hv_root' ∧
        translatePlaceUpdateITree Ω₀ p rhs ρ₀ = LeanDev.ITree.ITree.ret hv_root'
  | .var x τ, _, _, _, hv_new, _, hres, _, _, _, _, _, he => by
    cases hres
    exact ⟨hv_new, rfl, he⟩
  | .proj q .fst, k, _, rhs, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projPairFst _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, _, hb, _, rfl, _, _⟩
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel
      hm_root hstep hq hk hroot hρ₀ hρ₁ hsym (rhs := fun _ => .ret (.pair hv_new hb)) rfl
    refine ⟨hv_root', ?_, (translatePlaceUpdateITree_proj_fst Ω₀ q rhs ρ₀ he hev_q).trans hev_upd⟩
    rw [show holeToValHole (h₀.step .fst) = (holeToValHole h₀).step .fst from rfl,
      dataValUpdate?_step_fst, hlu₀']; exact hupd_q
  | .proj q .snd, k, _, rhs, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projPairSnd _ _ h₀ _ _ hp hl _ =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _, _⟩
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel
      hm_root hstep hq hk hroot hρ₀ hρ₁ hsym (rhs := fun _ => .ret (.pair ha hv_new)) rfl
    refine ⟨hv_root', ?_, (translatePlaceUpdateITree_proj_snd Ω₀ q rhs ρ₀ he hev_q).trans hev_upd⟩
    rw [show holeToValHole (h₀.step .snd) = (holeToValHole h₀).step .snd from rfl,
      dataValUpdate?_step_snd, hlu₀']; exact hupd_q
  | .proj q .left, k, _, rhs, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projSumLeft _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨_, _, _, hlu₀, hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rcases hm₀ with ⟨_, _, _, _, _, rfl, _⟩
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel
      hm_root hstep hq hk hroot hρ₀ hρ₁ hsym (rhs := fun _ => .ret (.inl hv_new)) rfl
    refine ⟨hv_root', ?_, (translatePlaceUpdateITree_proj_left Ω₀ q rhs ρ₀ he).trans hev_upd⟩
    rw [show holeToValHole (h₀.step .left) = (holeToValHole h₀).step .left from rfl,
      dataValUpdate?_step_left, hlu₀]; exact hupd_q
  | .proj q .right, k, _, rhs, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projSumRight _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨_, _, _, hlu₀, hm₀⟩ := ValMatchesLLBCOwn.lookup hl_root hm_root
      (by rw [holeToValHole_insideSharedValue]; exact hq.insideSharedValue_false_of_ne_imm hk)
    rcases hm₀ with ⟨_, _, _, _, _, rfl, _⟩
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel
      hm_root hstep hq hk hroot hρ₀ hρ₁ hsym (rhs := fun _ => .ret (.inr hv_new)) rfl
    refine ⟨hv_root', ?_, (translatePlaceUpdateITree_proj_right Ω₀ q rhs ρ₀ he).trans hev_upd⟩
    rw [show holeToValHole (h₀.step .right) = (holeToValHole h₀).step .right from rfl,
      dataValUpdate?_step_right, hlu₀]; exact hupd_q
  | .deref q, k, _, rhs, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    rcases hres with _ | _ | _ | _ | _ | ⟨_, hp, _⟩ | _
    · have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
      obtain ⟨hv_root', hupd_q, hev_q⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel
        hm_root hstep hq hk hroot hρ₀ hρ₁ hsym he
      refine ⟨hv_root', ?_, hev_q⟩
      rw [show holeToValHole (.step _ .borrowMut) = (holeToValHole _).step .borrowMut from rfl,
        dataValUpdate?_step_borrowMut]; exact hupd_q
    · exact False.elim (hk rfl)

end StepRel

section EvalOpSound

/-! ### `findSharedLoanVal?` Invariance & `EvalOpEnv` SymVar Helpers -/

private theorem list_eq_of_pairwise_of_iff_mem
    {α : Type} {R : α → α → Prop}
    (hirr : ∀ a, ¬ R a a) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => by
    have := (hmem b).mpr List.mem_cons_self
    cases this
  | a :: _, [], _, _, hmem => by
    have := (hmem a).mp List.mem_cons_self
    cases this
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    have ha_ne : a ∉ t₁ := fun hm => hirr a ((List.pairwise_cons.mp hp₁).1 a hm)
    have hb_ne : b ∉ t₂ := fun hm => hirr b ((List.pairwise_cons.mp hp₂).1 b hm)
    have hab : a = b := by
      rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha₂
      · rfl
      · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with heq | hb₁
        · exact heq.symm
        · exact absurd (htrans b a b ((List.pairwise_cons.mp hp₂).1 a ha₂)
            ((List.pairwise_cons.mp hp₁).1 b hb₁)) (hirr b)
    subst hab
    congr 1
    apply list_eq_of_pairwise_of_iff_mem hirr htrans
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
    intro x
    constructor <;> intro hx
    · have hne : x ≠ a := fun h => by subst h; exact ha_ne hx
      rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hx₂
      · exact absurd rfl hne
      · exact hx₂
    · have hne : x ≠ a := fun h => by subst h; exact hb_ne hx
      rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hx₁
      · exact absurd rfl hne
      · exact hx₁

private theorem findSome?_map_ident_eq {f : LLBCSharp.Ident × LLBCSharp.Val → Option LLBCSharp.Val}
    {k : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    ∀ {l : List (LLBCSharp.Ident × LLBCSharp.Val)},
      (∀ w, (k, w) ∈ l → f (k, w) = f (k, v)) →
      (l.map (fun p => if p.1 == k then (k, v) else p)).findSome? f = l.findSome? f
  | [], _ => rfl
  | (id, w) :: t, hf => by
    have iht := findSome?_map_ident_eq (k := k) (v := v) (f := f) fun w' hw' =>
      hf w' (List.mem_cons_of_mem _ hw')
    by_cases heq : id = k
    · subst heq
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.findSome?_cons]
      rw [← hf w List.mem_cons_self]
      cases f (id, w) with
      | none => exact iht
      | some _ => rfl
    · have hbeq : (id == k) = false := beq_false_of_ne heq
      simp only [List.map_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons]
      cases f (id, w) with
      | none => exact iht
      | some _ => rfl

theorem val_findSharedLoan?_eq_none_of_valHasNoLoanShr (ℓ : LLBCSharp.Loan) :
    ∀ {v : LLBCSharp.Val}, valHasNoLoanShr v = true → v.findSharedLoan? ℓ = none
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .borrowRes _ _, _ | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl
  | .loanShr _ _, h => by simp only [valHasNoLoanShr] at h; cases h
  | .left v _, h => by
    change valHasNoLoanShr v = true at h
    change v.findSharedLoan? ℓ = none
    exact val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ h
  | .right v _, h => by
    change valHasNoLoanShr v = true at h
    change v.findSharedLoan? ℓ = none
    exact val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ h
  | .borrowMut _ v, h => by
    change valHasNoLoanShr v = true at h
    change v.findSharedLoan? ℓ = none
    exact val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ h
  | .pair v₀ v₁, h => by
    change (valHasNoLoanShr v₀ && valHasNoLoanShr v₁) = true at h
    simp only [Bool.and_eq_true] at h
    change (v₀.findSharedLoan? ℓ <|> v₁.findSharedLoan? ℓ) = none
    rw [val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ h.1,
        val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ h.2]; rfl

theorem State.findSharedLoanVal?_set_of_some {Ω : LLBCSharp.State} {k : LLBCSharp.Ident}
    {v_old v_new : LLBCSharp.Val} (hsome : Ω k = some v_old)
    (heq : ∀ ℓ, v_new.findSharedLoan? ℓ = v_old.findSharedLoan? ℓ) (ℓ : LLBCSharp.Loan) :
    (Ω.set k v_new).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hirr : ∀ a : LLBCSharp.Ident × LLBCSharp.Val, ¬ compare a.1 a.1 = .lt := by
    intro a h; rw [Std.ReflCmp.compare_self (cmp := compare)] at h; cases h
  have htrans : ∀ a b c : LLBCSharp.Ident × LLBCSharp.Val,
      compare a.1 b.1 = .lt → compare b.1 c.1 = .lt → compare a.1 c.1 = .lt :=
    fun a b c hab hbc => Std.TransCmp.lt_trans hab hbc
  have hlist :
      (Iris.Std.FiniteMap.toList (Ω.set k v_new).env) =
      (Iris.Std.FiniteMap.toList Ω.env).map (fun p => if p.1 == k then (k, v_new) else p) := by
    apply list_eq_of_pairwise_of_iff_mem hirr htrans
    · exact Std.ExtTreeMap.ordered_keys_toList
    · refine List.pairwise_map.mpr ((Std.ExtTreeMap.ordered_keys_toList).imp ?_)
      intro a b hab
      by_cases ha : a.1 = k <;> by_cases hb : b.1 = k
      · rw [ha, hb, Std.ReflCmp.compare_self (cmp := compare)] at hab; cases hab
      · simpa [ha, beq_false_of_ne hb] using hab
      · simpa [hb, beq_false_of_ne ha] using hab
      · simpa [beq_false_of_ne ha, beq_false_of_ne hb] using hab
    · intro ⟨id, w⟩
      change (id, w) ∈ (Iris.Std.insert Ω.env k v_new).toList ↔ _
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      change Iris.Std.get? (Iris.Std.insert Ω.env k v_new) id = some w ↔ _
      constructor <;> intro hm
      · by_cases hik : id = k
        · subst hik
          rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := LLBCSharp.StateF) rfl, Option.some.injEq] at hm
          subst hm
          exact List.mem_map.mpr ⟨(id, v_old),
            Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hsome, by simp⟩
        · rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := LLBCSharp.StateF) (Ne.symm hik)] at hm
          exact List.mem_map.mpr ⟨(id, w),
            Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hm,
            by simp [beq_false_of_ne hik]⟩
      · rcases List.mem_map.mp hm with ⟨⟨id', w'⟩, hm', heqp⟩
        have hget := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm'
        by_cases hik : id' = k
        · subst hik; simp only [beq_self_eq_true, ↓reduceIte, Prod.mk.injEq] at heqp
          rcases heqp with ⟨rfl, rfl⟩
          exact Iris.Std.LawfulPartialMap.get?_insert_eq (M := LLBCSharp.StateF) rfl
        · simp only [beq_false_of_ne hik, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heqp
          rcases heqp with ⟨rfl, rfl⟩
          rw [Iris.Std.LawfulPartialMap.get?_insert_ne (M := LLBCSharp.StateF) (Ne.symm hik)]
          exact hget
  simp only [LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.set] at hlist ⊢
  rw [hlist, findSome?_map_ident_eq]
  intro w' hw'
  have hget := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hw'
  change Ω k = some w' at hget
  rw [hsome] at hget; cases hget; exact (heq ℓ).symm

theorem val_containsLoanShr_eq_false_of_valHasNoLoanShr (ℓ : LLBCSharp.Loan) :
    ∀ {v : LLBCSharp.Val}, valHasNoLoanShr v = true → v.containsLoanShr ℓ = false
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .borrowRes _ _, _ | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl
  | .loanShr _ _, h => by simp only [valHasNoLoanShr] at h; cases h
  | .left v _, h => by
    change valHasNoLoanShr v = true at h
    change v.containsLoanShr ℓ = false
    exact val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ h
  | .right v _, h => by
    change valHasNoLoanShr v = true at h
    change v.containsLoanShr ℓ = false
    exact val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ h
  | .borrowMut _ v, h => by
    change valHasNoLoanShr v = true at h
    change v.containsLoanShr ℓ = false
    exact val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ h
  | .pair v₀ v₁, h => by
    change (valHasNoLoanShr v₀ && valHasNoLoanShr v₁) = true at h
    simp only [Bool.and_eq_true] at h
    change (v₀.containsLoanShr ℓ || v₁.containsLoanShr ℓ) = false
    rw [val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ h.1,
        val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ h.2]

theorem val_containsLoanShr_update_of_eq :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (∀ ℓ, w.containsLoanShr ℓ = u.containsLoanShr ℓ) →
      ∀ ℓ, v'.containsLoanShr ℓ = v.containsLoanShr ℓ
  | .here, v, u, w, v', hl, hupd, heq, ℓ => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hl; subst hupd; exact heq ℓ
  | .step vh δ, v, u, w, v', hl, hupd, heq, ℓ => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hupd
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        apply val_containsLoanShr_update_of_eq hm hupd _ ℓ
        intro ℓ'
        first
        | exact heq ℓ'
        | (change (_ || _) = (_ || _); rw [heq ℓ'])

theorem val_findSharedLoan?_update_of_eq :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      vh.insideSharedValue = false →
      v.lookup vh = some u → v.update vh w = some v' →
      (∀ ℓ, w.findSharedLoan? ℓ = u.findSharedLoan? ℓ) →
      ∀ ℓ, v'.findSharedLoan? ℓ = v.findSharedLoan? ℓ
  | .here, v, u, w, v', _, hl, hupd, heq, ℓ => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hl; subst hupd; exact heq ℓ
  | .step vh δ, v, u, w, v', hnotShr, hl, hupd, heq, ℓ => by
    have hnotShr₀ : vh.insideSharedValue = false := by
      cases δ <;> simp only [LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared,
        Bool.true_or, Bool.false_or] at hnotShr ⊢
      all_goals first | exact hnotShr | cases hnotShr
    cases δ
    · simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_of_eq hnotShr₀ hm hupd (fun ℓ' => by
          change (_ <|> _) = (_ <|> _); rw [heq ℓ']) ℓ
    · simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_of_eq hnotShr₀ hm hupd (fun ℓ' => by
          change (_ <|> _) = (_ <|> _); rw [heq ℓ']) ℓ
    · simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_of_eq hnotShr₀ hm hupd heq ℓ
    · simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_of_eq hnotShr₀ hm hupd heq ℓ
    · simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_of_eq hnotShr₀ hm hupd heq ℓ
    · simp only [LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared, Bool.true_or] at hnotShr
      cases hnotShr

theorem val_containsLoanShr_update_of_valHasNoLoanShr {u w : LLBCSharp.Val}
    (hu : valHasNoLoanShr u = true) (hw : valHasNoLoanShr w = true)
    {vh : LLBCSharp.ValHole} {v v' : LLBCSharp.Val}
    (hl : v.lookup vh = some u) (hupd : v.update vh w = some v') (ℓ : LLBCSharp.Loan) :
    v'.containsLoanShr ℓ = v.containsLoanShr ℓ :=
  val_containsLoanShr_update_of_eq hl hupd (fun ℓ' => by
    rw [val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ' hw,
        val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ' hu]) ℓ

theorem val_findSharedLoan?_update_of_valHasNoLoanShr {u w : LLBCSharp.Val}
    (hu : valHasNoLoanShr u = true) (hw : valHasNoLoanShr w = true)
    {vh : LLBCSharp.ValHole} {v v' : LLBCSharp.Val}
    (hnotShr : vh.insideSharedValue = false)
    (hl : v.lookup vh = some u) (hupd : v.update vh w = some v') (ℓ : LLBCSharp.Loan) :
    v'.findSharedLoan? ℓ = v.findSharedLoan? ℓ :=
  val_findSharedLoan?_update_of_eq hnotShr hl hupd (fun ℓ' => by
    rw [val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ' hw,
        val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ' hu]) ℓ

theorem val_containsLoanMut_update_le {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (w.containsLoanMut ℓ = Bool.true → u.containsLoanMut ℓ = Bool.true) →
      v'.containsLoanMut ℓ = Bool.true → v.containsLoanMut ℓ = Bool.true
  | .here, _, _, _, _, hl, hu, hw, hc => by cases hl; cases hu; exact hw hc
  | .step vh δ, v, u, w, v', hl, hu, hw, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hu
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hu; cases p <;> try cases hl
        all_goals
          refine val_containsLoanMut_update_le hm hu ?_ hc
          simp only [LLBCSharp.Val.containsLoanMut, Bool.or_eq_true]
          first | exact Or.imp_left hw | exact Or.imp_right hw | exact hw

theorem val_containsLoanMut_update_of_false {ℓ : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val}
    (hl : v.lookup vh = some u) (hu : v.update vh w = some v')
    (hw : w.containsLoanMut ℓ = Bool.false)
    (hc : v'.containsLoanMut ℓ = Bool.true) : v.containsLoanMut ℓ = Bool.true :=
  val_containsLoanMut_update_le hl hu (fun h => by rw [hw] at h; cases h) hc

theorem CopyValEnvI.lookup?_eq_of_ne_sym {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S : EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S v v' ρ')
    {y : VarKey} (hy : ∀ σ, y ≠ .sym σ) :
    ρ'.getVar y = S.ρ.getVar y := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
  | @sym S σ σ' _ _ _ _ _ =>
    simp [SemEnv.getVar, SemEnv.setVar, hy σ']

theorem CopyValEnvI.lookup?_symVar_of_changed {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S : EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S v v' ρ') :
    ∀ {σ : LLBCSharp.SymId}, ρ'.getVar (.sym σ) ≠ S.ρ.getVar (.sym σ) →
      v'.containsSym σ = true ∧ ¬ S.Ω.containsSym σ := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => intro _ hne; exact absurd rfl hne
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih => intro σ hne; exact ih hne
  | sumRight _ ih => intro σ hne; exact ih hne
  | @pair S₀ v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ h₀ h₁ _ ih₀ ih₁ =>
    intro σ hne
    by_cases heq : ρ₁.getVar (.sym σ) = S₀.ρ.getVar (.sym σ)
    · have hne₁ : ρ₂.getVar (.sym σ) ≠ ρ₁.getVar (.sym σ) := by
        intro h2; exact hne (h2.trans heq)
      obtain ⟨hc, hfr⟩ := ih₁ hne₁
      exact ⟨by change (v'₀.containsSym σ || v'₁.containsSym σ) = true; simp [hc], hfr⟩
    · obtain ⟨hc, hfr⟩ := ih₀ heq
      exact ⟨by change (v'₀.containsSym σ || v'₁.containsSym σ) = true; simp [hc], hfr⟩
  | @sym S σ₀ σ' τ hv _ hfresh _ =>
    intro σ hne
    simp only [SemEnv.getVar_setVar] at hne
    by_cases heq : σ = σ'
    · subst heq; exact ⟨by change (σ == σ) = true; exact beq_self_eq_true σ, hfresh⟩
    · have hkey : VarKey.sym σ ≠ VarKey.sym σ' := fun hk => heq (by cases hk; rfl)
      simp only [hkey, ↓reduceIte] at hne; exact absurd rfl hne

theorem val_lookup_update_self :
    ∀ {vh : LLBCSharp.ValHole} {v w v' : LLBCSharp.Val},
      v.update vh w = some v' → v'.lookup vh = some w
  | .here, _, w, v', hupd => by
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd; rfl
  | .step vh δ, v, w, v', hupd => by
    cases δ <;> simp only [LLBCSharp.Val.update] at hupd <;> simp only [LLBCSharp.Val.lookup]
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hupd; cases hupd
      | some p =>
        rw [hm] at hupd; cases p <;> try cases hupd
        dsimp only at hupd
        rw [val_lookup_update_self hupd]

theorem val_containsSym_removed_of_update {σ : LLBCSharp.SymId} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      v.containsSym σ = true → v'.containsSym σ = false → u.containsSym σ = true
  | .here, v, u, _, _, hl, _, hc, _ => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
  | .step vh δ, v, u, w, v', hl, hupd, hc, hnc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hupd
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        have ih := val_containsSym_removed_of_update hm hupd hc hnc
        first
        | exact ih
        | (change (_ || _) = true at ih
           rcases Bool.or_eq_true _ _ |>.mp ih with hsub | hsub <;>
             first
             | exact hsub
             | (exfalso
                have hlu := val_lookup_update_self hupd
                have hct : v'.containsSym σ = true := Val.containsSym_of_lookup hlu (by
                  change (_ || _) = true; simp [hsub])
                rw [hnc] at hct; cases hct))

@[simp] theorem CopyValEnvI.getBack_eq {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S : EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S v v' ρ') (a : LLBCSharp.AbsId) :
    ρ'.getBack a = S.ρ.getBack a := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
  | sym _ _ _ => rfl

theorem EvalOpEnvI.containsSym_removed {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) :
    ∀ {σ : LLBCSharp.SymId}, S₀.Ω.containsSym σ → ¬ S₁.Ω.containsSym σ → v.containsSym σ = true := by
  induction h with
  | const _ | copy _ _ => intro _ h₀ h₁; exact absurd h₀ h₁
  | sumLeft _ ih | sumRight _ ih => exact ih
  | @move S Ω' p h u hres hlook _ hupd _ =>
    intro σ h₀ h₁
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hres (by decide))
    obtain ⟨id, vh, v_r, v_r', _, hid, hv_lk, hv_upd, rfl⟩ :=
      stateUpdate_hole_env hnotAbs hlook hupd
    rcases h₀ with ⟨id', w', hid', hw'⟩ | ⟨A, hA, hAs⟩
    · by_cases heq : id' = id
      · subst heq; rw [hid] at hid'; cases hid'
        have hnr' : v_r'.containsSym σ = false := by
          cases hc : v_r'.containsSym σ with
          | false => rfl
          | true =>
            exfalso; apply h₁; left; refine ⟨id', v_r', ?_, hc⟩
            change (S.Ω.set id' v_r').get? id' = some v_r'
            simp [LLBCSharp.State.set_apply]
        exact val_containsSym_removed_of_update hv_lk hv_upd hw' hnr'
      · exfalso; apply h₁; left; refine ⟨id', w', ?_, hw'⟩
        change (S.Ω.set id v_r').get? id' = some w'
        simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hid'
    · exfalso; exact h₁ (Or.inr ⟨A, hA, hAs⟩)
  | @pair S₀ S₁ S₂ op₀ op₁ v₀ v₁ h₀ h₁ _ ih₀ ih₁ =>
    intro σ hc₀ hnc₂
    by_cases hc₁ : S₁.Ω.containsSym σ
    · have := ih₁ hc₁ hnc₂; change (v₀.containsSym σ || v₁.containsSym σ) = true; simp [this]
    · have := ih₀ hc₀ hc₁; change (v₀.containsSym σ || v₁.containsSym σ) = true; simp [this]

@[simp] theorem EvalOpEnvI.getBack_eq {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) (a : LLBCSharp.AbsId) :
    S₁.ρ.getBack a = S₀.ρ.getBack a := by
  induction h with
  | const _ | move _ _ _ _ _ => rfl
  | copy _ hcopy => exact CopyValEnvI.getBack_eq hcopy a
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalOpEnvI.lookup?_eq_of_ne_sym {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁)
    {y : VarKey} (hy : ∀ σ, y ≠ .sym σ) :
    S₁.ρ.getVar y = S₀.ρ.getVar y := by
  induction h with
  | const _ | move _ _ _ _ _ => rfl
  | copy _ hcopy => exact CopyValEnvI.lookup?_eq_of_ne_sym hcopy hy
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalOpEnvI.lookup?_symVar_of_changed {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) :
    ∀ {σ : LLBCSharp.SymId},
      S₁.ρ.getVar (.sym σ) ≠ S₀.ρ.getVar (.sym σ) →
      v.containsSym σ = true ∧ ¬ S₀.Ω.containsSym σ := by
  induction h with
  | const _ | move _ _ _ _ _ => intro _ hne; exact absurd rfl hne
  | copy _ hcopy => exact CopyValEnvI.lookup?_symVar_of_changed hcopy
  | sumLeft _ ih | sumRight _ ih => exact ih
  | @pair S₀ S₁ S₂ op₀ op₁ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro σ hne
    by_cases heq : S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ)
    · have hne₁ : S₂.ρ.getVar (.sym σ) ≠ S₁.ρ.getVar (.sym σ) := by
        intro h2; exact hne (h2.trans heq)
      obtain ⟨hc₁, hfr₁⟩ := ih₁ hne₁
      refine ⟨by change (v₀.containsSym σ || v₁.containsSym σ) = true; simp [hc₁], ?_⟩
      intro hc₀
      have hv₀ := EvalOpEnvI.containsSym_removed h₀ hc₀ hfr₁
      have hfalse := hdisj σ hv₀ fun id w hw => by
        cases hc : w.containsSym σ with
        | false => rfl
        | true => exact absurd (Or.inl ⟨id, w, hw, hc⟩) hfr₁
      rw [hfalse] at hc₁; cases hc₁
    · obtain ⟨hc₀, hfr₀⟩ := ih₀ heq
      exact ⟨by change (v₀.containsSym σ || v₁.containsSym σ) = true; simp [hc₀], hfr₀⟩

theorem EvalOpEnvI.lookup?_symVar_eq_of_containsSym {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) {σ : LLBCSharp.SymId} (hcon : S₀.Ω.containsSym σ) :
    S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ) :=
  Classical.byContradiction fun hne => (EvalOpEnvI.lookup?_symVar_of_changed h hne).2 hcon

theorem EvalOpEnvI.pair_sym_stable {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₁ S₂ : EnvStateITree Eff} {op₁ : LLBCSharp.Operand} {v₀ v₁ : LLBCSharp.Val}
    (h₁ : LLBCSharp.EvalOpEnvI m S₁ op₁ v₁ S₂)
    (hdisj : ∀ σ, v₀.containsSym σ = true →
      (∀ id w, S₁.Ω.get? id = some w → w.containsSym σ = false) → v₁.containsSym σ = false)
    {σ : LLBCSharp.SymId} (hv₀ : v₀.containsSym σ = true) :
    S₂.ρ.getVar (.sym σ) = S₁.ρ.getVar (.sym σ) :=
  Classical.byContradiction fun hne => by
    obtain ⟨hc₁, hfr₁⟩ := EvalOpEnvI.lookup?_symVar_of_changed h₁ hne
    have hfalse := hdisj σ hv₀ fun id w hw => by
      cases hc : w.containsSym σ with
      | false => rfl
      | true => exact absurd (Or.inl ⟨id, w, hw, hc⟩) hfr₁
    rw [hfalse] at hc₁; cases hc₁

theorem canTakeMutBor_props :
    ∀ {v : LLBCSharp.Val}, v.canTakeMutBor = true →
      v.hasOuterLoan = false ∧ valHasNoLoanShr v = true ∧ v.isEnvVal = true ∧
      v.stripLoans.isBot = false ∧ ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ
  | .lit _, _ | .rawPtr _ _ _, _ | .borrowShr _ _, _ | .sym _ _, _ | .symB _ _, _ =>
    ⟨rfl, rfl, rfl, rfl, fun _ _ h => by cases h⟩
  | .bot _, h | .loanMut _ _, h | .loanShr _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp only [LLBCSharp.Val.canTakeMutBor] at h; cases h
  | .left v _, h => by
    have ih := canTakeMutBor_props (v := v) h
    exact ⟨ih.1, ih.2.1, ih.2.2.1, rfl, fun _ _ hne => by cases hne⟩
  | .right v _, h => by
    have ih := canTakeMutBor_props (v := v) h
    exact ⟨ih.1, ih.2.1, ih.2.2.1, rfl, fun _ _ hne => by cases hne⟩
  | .borrowMut _ v, h => by
    have ih := canTakeMutBor_props (v := v) h
    exact ⟨rfl, ih.2.1, ih.2.2.1, rfl, fun _ _ hne => by cases hne⟩
  | .pair v₀ v₁, h => by
    change (v₀.canTakeMutBor && v₁.canTakeMutBor) = true at h
    simp only [Bool.and_eq_true] at h
    have ih₀ := canTakeMutBor_props h.1; have ih₁ := canTakeMutBor_props h.2
    refine ⟨?_, ?_, ?_, rfl, fun _ _ hne => by cases hne⟩
    · change (v₀.hasOuterLoan || v₁.hasOuterLoan) = false; rw [ih₀.1, ih₁.1]
    · change (valHasNoLoanShr v₀ && valHasNoLoanShr v₁) = true; rw [ih₀.2.1, ih₁.2.1]
    · change (v₀.isEnvVal && v₁.isEnvVal) = true; rw [ih₀.2.2.1, ih₁.2.2.1]

theorem CopyValEnvI.stripLoans_props {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S : EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S v v' ρ') :
    v.stripLoans.isBot = false ∧ ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sumLeft _ _ | sumRight _ _ | pair _ _ _ _ _ | sym _ _ _ =>
    exact ⟨rfl, fun _ _ hne => by cases hne⟩
  | sharedLoan _ ih => exact ih

theorem llbc_val_update_exists_of_lookup :
    ∀ {vh : LLBC.ValHole} {v u w : LLBC.Val},
      v.lookup vh = some u → ∃ v', v.update vh w = some v'
  | .here, _, _, w, _ => ⟨w, rfl⟩
  | .step vh δ, v, u, w, hl => by
    cases δ <;> simp only [LLBC.Val.lookup] at hl <;> simp only [LLBC.Val.update]
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        dsimp only; exact llbc_val_update_exists_of_lookup hm

theorem hasValConcretizes_length_eq {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    ∀ (v : LLBC.Val) (vs : PL.PLVal),
      LLBC.Iris.HasValConcretizes (GF := GF) v vs ⊢ ⌜vs.length = v.sizeof⌝
  | _, _ => LLBC.Iris.HasValConcretizes.length_eq

theorem ValUpdateStepRel.containsSym_mono_rev {σ : LLBCSharp.SymId}
    {v₀ v₁ : LLBCSharp.Val} (h : ValUpdateStepRel v₀ v₁) :
    v₁.containsSym σ = true → v₀.containsSym σ = true := by
  induction h with
  | refl _ | mkLoanShr _ _ => exact id
  | mkBot _ | mkLoanMut _ => intro hc; simp only [LLBCSharp.Val.containsSym] at hc; cases hc
  | pair _ _ ih₀ ih₁ =>
    intro hc; change (_ || _) = true at hc ⊢
    rcases Bool.or_eq_true _ _ |>.mp hc with h0 | h1
    · simp [ih₀ h0]
    · simp [ih₁ h1]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | trans _ _ ih₁ ih₂ => exact fun hc => ih₁ (ih₂ hc)

theorem EvalOpEnvI.envStepRel_and_abs {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) :
    EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs := by
  induction h with
  | const _ | copy _ _ => exact ⟨EnvStepRel.refl _, rfl⟩
  | @move S Ω' p h u hr hl _ hu hsz =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id, vh, v_r, v_r', _, _, _, _, rfl⟩ := stateUpdate_hole_env hnotAbs hl hu
    exact ⟨EnvStepRel.of_update_not_insideAbs hnotAbs hl hu (.mkBot hsz), rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ⟨EnvStepRel.trans ih₀.1 ih₁.1, ih₁.2.trans ih₀.2⟩

theorem EvalOpEnvI.containsSym_mono_rev {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁)
    {σ : LLBCSharp.SymId} (h₁ : S₁.Ω.containsSym σ) : S₀.Ω.containsSym σ := by
  obtain ⟨hrel, habs⟩ := EvalOpEnvI.envStepRel_and_abs h
  rcases h₁ with ⟨id, w, hw, hc⟩ | ⟨A, hA, hAs⟩
  · obtain ⟨w₀, hw₀, r₀⟩ := hrel id w hw
    exact Or.inl ⟨id, w₀, hw₀, r₀.containsSym_mono_rev hc⟩
  · rw [habs] at hA; exact Or.inr ⟨A, hA, hAs⟩

theorem holeToValHole_append_id (id : LLBCSharp.Ident) (vh : LLBCSharp.ValHole) :
    holeToValHole ((LLBCSharp.Hole.id id).append vh) = vh := by
  induction vh <;> simp [LLBCSharp.Hole.append, holeToValHole, *]

theorem val_lookup_bot_step (τ : LLBCSharp.Ty) :
    ∀ (vh : LLBCSharp.ValHole) (δ : LLBCSharp.ValStep),
      (LLBCSharp.Val.bot τ).lookup (vh.step δ) = none
  | .here, δ => by cases δ <;> rfl
  | .step vh' δ', δ => by
    have ih := val_lookup_bot_step τ vh' δ'
    cases δ <;> simp [LLBCSharp.Val.lookup, ih]

theorem val_isBot_false_of_lookup {v u : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hl : v.lookup vh = some u) (hnb : u.isBot = false) : v.isBot = false := by
  cases v with
  | bot τ =>
    cases vh with
    | here => simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hnb
    | step vh' δ => rw [val_lookup_bot_step] at hl; cases hl
  | _ => rfl

theorem state_set_eq_self {Ω : LLBCSharp.State} {id : LLBCSharp.Ident} {v : LLBCSharp.Val}
    (h : Ω id = some v) : Ω.set id v = Ω := by
  cases Ω with | mk env abs =>
  dsimp only [LLBCSharp.State.set]
  congr 1
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change (({ env := env, abs := abs } : LLBCSharp.State).set id v).get? k =
    ({ env := env, abs := abs } : LLBCSharp.State).get? k
  rw [LLBCSharp.State.set_apply]
  split
  · rename_i heq; rw [beq_iff_eq] at heq; subst heq; exact h.symm
  · rfl

end EvalOpSound

/-! ## Section 8: Rvalue Evaluation Soundness (Unblocked Cases) -/
section EvalRvalSound

theorem Val.containsLoan_of_lookup :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val} {ℓ : LLBCSharp.Loan},
      v.lookup vh = some u → u.containsLoan ℓ = true → v.containsLoan ℓ = true
  | .here, _, _, _, hl, hc => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
  | .step vh δ, v, u, ℓ, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      rcases hm : v.lookup vh with _ | p
      · rw [hm] at hl; cases hl
      rw [hm] at hl
    · cases p <;> try cases hl
      exact Val.containsLoan_of_lookup hm (by change (_ || _) = true; simp [hc])
    · cases p <;> try cases hl
      exact Val.containsLoan_of_lookup hm (by change (_ || _) = true; simp [hc])
    · cases p <;> try cases hl
      exact Val.containsLoan_of_lookup hm (by simpa [LLBCSharp.Val.containsLoan] using hc)
    · cases p <;> try cases hl
      exact Val.containsLoan_of_lookup hm (by simpa [LLBCSharp.Val.containsLoan] using hc)
    · cases p <;> try cases hl
      exact Val.containsLoan_of_lookup hm (by change (_ || _) = true; simp [hc])
    · cases p <;> try cases hl
      exact Val.containsLoan_of_lookup hm (by change (_ || _) = true; simp [hc])

end EvalRvalSound

/-! ## Section 9: Primitive Statement Soundness (`ite`, `matchSum`, `assign`, `skip`, `output`) -/
section StmtSound

/-- Every occurrence of `.sym σ τ'` in value `v` has type `τ`. -/
def ValHasSymTy (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (v : LLBCSharp.Val) : Prop :=
  ∀ τ', (σ, τ') ∈ valAllSymTys v → τ' = τ

/-- Every occurrence of `.sym σ τ'` in state `Ω` (`env` or `abs`) has type `τ`. -/
def StateHasSymTy (Ω : LLBCSharp.State) (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) : Prop :=
  (∀ id v, Ω.get? id = some v → ValHasSymTy σ τ v) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, ValHasSymTy σ τ v)

private theorem OwnValLoanFrac.lookup_peek {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {vh : LLBCSharp.ValHole} (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      ∃ u_llbc hu fb_u fl_u,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧ dataValLookup? hv vh = some hu⌝ ∗
        OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym ∗
        (OwnValLoanFrac γt L S ρ fb_u fl_u u u_llbc hu S_sym -∗ OwnValLoanFrac γt L S ρ fb fl v v_llbc hv S_sym) := by
  iintro Hv
  icases OwnValLoanFrac.lookup_update_acc hlook hnotShr $$ Hv with
    ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hlu, %hlh, %hfb, %hfl, _⟩, Hu, Hclose⟩
  iexists u_llbc, hu, fb_u, fl_u
  isplit; · ipureintro; exact ⟨hlu, hlh⟩
  iframe Hu
  iintro Hu'
  icases Hclose $$ %L %S %ρ %u %u_llbc %hu %fb_u %fl_u %v [] Hu' with
    ⟨%v_llbc', %hv', ⟨%hv_upd', %hh_upd'⟩, Hv'⟩
  · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hlook, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [LLBC.Val.update_self_of_lookup hlu] at hv_upd'; cases hv_upd'
  rw [dataValUpdate?_self hv vh hlh] at hh_upd'; cases hh_upd'
  rw [← hfb, ← hfl]; iexact Hv'

private theorem val_containsSym_of_lookup {v u : LLBCSharp.Val} {σ : LLBCSharp.SymId} :
    ∀ (vh : LLBCSharp.ValHole), v.lookup vh = some u → u.containsSym σ = true → v.containsSym σ = true
  | .here, hl, hc => by
    simp only [LLBCSharp.Val.lookup] at hl; cases hl; exact hc
  | .step vh δ, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      cases hup : v.lookup vh with
      | none => rw [hup] at hl; cases hl
      | some w =>
        rw [hup] at hl
        refine val_containsSym_of_lookup vh hup ?_
        cases w <;> simp at hl
        all_goals try (subst hl; simp [LLBCSharp.Val.containsSym, hc])

private theorem copyValEnv_valHasNoLoanShr {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S : EnvStateITree Eff} {v v' : LLBCSharp.Val} {ρ' : SemEnv Eff}
    (h : LLBCSharp.CopyValEnvI m S v v' ρ') :
    valHasNoLoanShr v' = true := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => simpa [valHasNoLoanShr] using ih
  | pair _ _ _ ih₀ ih₁ => simp [valHasNoLoanShr, ih₀, ih₁]

private theorem val_containsSym_iff_mem_allSyms {σ : LLBCSharp.SymId} :
    ∀ (v : LLBCSharp.Val), v.containsSym σ = true ↔ σ ∈ v.allSyms
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => by
    simp [LLBCSharp.Val.containsSym, LLBCSharp.Val.allSyms]
  | .sym _ _ | .symB _ _ => by
    simp only [LLBCSharp.Val.containsSym, LLBCSharp.Val.allSyms, List.mem_singleton]
    exact beq_iff_eq
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => by
    simp only [LLBCSharp.Val.containsSym, LLBCSharp.Val.allSyms]
    exact val_containsSym_iff_mem_allSyms v
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true, LLBCSharp.Val.allSyms, List.mem_append]
    rw [val_containsSym_iff_mem_allSyms v₀, val_containsSym_iff_mem_allSyms v₁]

private theorem val_containsSym_update {σ : LLBCSharp.SymId} :
    ∀ {vh : LLBCSharp.ValHole} {v w v' : LLBCSharp.Val},
      v.update vh w = some v' → v'.containsSym σ = true →
      v.containsSym σ = true ∨ w.containsSym σ = true
  | .here, _, _, _, hupd, hc => by
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hupd; exact Or.inr hc
  | .step vh δ, v, w, v', hupd, hc => by
    cases δ with
    | fst =>
      dsimp only [LLBCSharp.Val.update] at hupd
      split at hupd <;> try cases hupd
      rename_i v₀ v₁ hlk
      rcases val_containsSym_update hupd hc with hv | hpw
      · exact Or.inl hv
      · simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at hpw
        rcases hpw with hw | hv₁
        · exact Or.inr hw
        · exact Or.inl (val_containsSym_of_lookup vh hlk (by simp [LLBCSharp.Val.containsSym, hv₁]))
    | snd =>
      dsimp only [LLBCSharp.Val.update] at hupd
      split at hupd <;> try cases hupd
      rename_i v₀ v₁ hlk
      rcases val_containsSym_update hupd hc with hv | hpw
      · exact Or.inl hv
      · simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at hpw
        rcases hpw with hv₀ | hw
        · exact Or.inl (val_containsSym_of_lookup vh hlk (by simp [LLBCSharp.Val.containsSym, hv₀]))
        · exact Or.inr hw
    | left =>
      dsimp only [LLBCSharp.Val.update] at hupd
      split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update hupd hc
    | right =>
      dsimp only [LLBCSharp.Val.update] at hupd
      split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update hupd hc
    | borrowMut =>
      dsimp only [LLBCSharp.Val.update] at hupd
      split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update hupd hc
    | loanShr =>
      dsimp only [LLBCSharp.Val.update] at hupd
      split at hupd <;> try cases hupd
      simpa [LLBCSharp.Val.containsSym] using val_containsSym_update hupd hc

theorem stmt_skip_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {Φ : PL.Iris.RtVal → Iris.IProp GF} :
    Φ .unit ⊢ LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimeStmt env .skip) s E Φ :=
  LLBC.Iris.ltwp_skip

end StmtSound

/-! ## Section 10: General Place Resolution & ITree Place Translation (with Shared Loans) -/

section GeneralPlaceRes

/-- Every `.borrowShr` or `.borrowRes` nested inside a shared-loan payload `w_s` in `Ω`
    has a backing `.loanShr` in `Ω`. -/
def State.SharedLoansBorrowsHaveLoan (Ω : LLBCSharp.State) : Prop :=
  ∀ ℓ_s w_s ℓ, Ω.findSharedLoanVal? ℓ_s = some w_s →
    w_s.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ

private theorem ValUpdateStepRel.eq_borrowShr_of_borrowShr_aux {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    ∀ {ℓ τ}, w₁ = .borrowShr ℓ τ → w₀ = .borrowShr ℓ τ := by
  induction h with
  | refl _ => intro _ _ heq; exact heq
  | mkBot _ | mkLoanMut _ | mkLoanShr _ _ | pair _ _ _ _ | left _ _ _ | right _ _ _
  | borrowMut _ _ _ | loanShr _ _ _ => intro _ _ heq; cases heq
  | trans _ _ ih₁ ih₂ => intro _ _ heq; exact ih₁ (ih₂ heq)

theorem ValUpdateStepRel.eq_borrowShr_of_borrowShr {w₀ : LLBCSharp.Val}
    {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty}
    (h : ValUpdateStepRel w₀ (.borrowShr ℓ τ)) : w₀ = .borrowShr ℓ τ :=
  h.eq_borrowShr_of_borrowShr_aux rfl

theorem ValUpdateStepRel.stripLoans_rel {w₀ w₁ : LLBCSharp.Val}
    (h : ValUpdateStepRel w₀ w₁) :
    w₁.stripLoans.isBot = Bool.false → (∀ ℓ τ, w₁.stripLoans ≠ .loanMut ℓ τ) →
    ValUpdateStepRel w₀.stripLoans w₁.stripLoans := by
  induction h with
  | refl v => intro _ _; exact .refl v.stripLoans
  | mkBot _ => intro hb; cases hb
  | mkLoanMut _ => intro _ hm; exact absurd rfl (hm _ _)
  | @mkLoanShr v _ => intro _ _; exact .refl v.stripLoans
  | pair ha hb _ _ => intro _ _; exact .pair ha hb
  | left τ₁ ha _ => intro _ _; exact .left τ₁ ha
  | right τ₀ hb _ => intro _ _; exact .right τ₀ hb
  | borrowMut ℓ ha _ => intro _ _; exact .borrowMut ℓ ha
  | loanShr _ _ ih => exact ih
  | @trans _ _ _ _ h₂₃ ih₁ ih₂ =>
    intro hb hm
    have hmid := h₂₃.stripLoans_not_bot_not_loanMut hb hm
    exact .trans (ih₁ hmid.1 hmid.2) (ih₂ hb hm)

theorem exists_resolvePlace_stripLoans_of_in {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} :
    ∀ {h : LLBCSharp.Hole}, LLBCSharp.ResolvePlaceIn Ω k p h →
      ∃ h₀, LLBCSharp.ResolvePlace Ω k p h₀ ∧
        ∀ w w₀, Ω.lookup h = some w → Ω.lookup h₀ = some w₀ → w.stripLoans = w₀.stripLoans
  | .id _, .sub hres | .abs _ _, .sub hres =>
    ⟨_, hres, fun w w₀ hw hw₀ => by rw [hw] at hw₀; cases hw₀; rfl⟩
  | .step _ _, .sub hres =>
    ⟨_, hres, fun w w₀ hw hw₀ => by rw [hw] at hw₀; cases hw₀; rfl⟩
  | .step h' .loanShr, @LLBCSharp.ResolvePlaceIn.sharedLoan _ _ _ ℓ u hin' hlook => by
    obtain ⟨h₀, hres₀, heq⟩ := exists_resolvePlace_stripLoans_of_in hin'
    refine ⟨h₀, hres₀, fun w w₀ hw hw₀ => ?_⟩
    change (match Ω.lookup h' with | some (.loanShr _ a) => some a | _ => none) = some w at hw
    rw [hlook] at hw; cases hw
    exact heq (.loanShr ℓ u) w₀ hlook hw₀

theorem ResolvePlace.stripLoans_rel_of_envStepRel {Ω₀ Ω₁ : LLBCSharp.State}
    (hstep : EnvStepRel Ω₀ Ω₁)
    (hfind : ∀ ℓ, Ω₁.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ)
    (hall₀ : Ω₀.AllUniqueAbs) (huniq₀ : Ω₀.UniqueLoanShr)
    (hall₁ : Ω₁.AllUniqueAbs) (huniq₁ : Ω₁.UniqueLoanShr) :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h₀ h₁ : LLBCSharp.Hole}
      {w₀ w₁ : LLBCSharp.Val},
      LLBCSharp.ResolvePlace Ω₀ .imm p h₀ → Ω₀.lookup h₀ = some w₀ →
      LLBCSharp.ResolvePlace Ω₁ k p h₁ → Ω₁.lookup h₁ = some w₁ →
      w₁.stripLoans.isBot = Bool.false → (∀ ℓ τ, w₁.stripLoans ≠ .loanMut ℓ τ) →
      ValUpdateStepRel w₀.stripLoans w₁.stripLoans
  | .var x _, _, _, _, w₀, w₁, hres₀, hl₀, hres₁, hl₁, hnb, hnm => by
    cases hres₀; cases hres₁
    change Ω₀ (.var x) = some w₀ at hl₀; change Ω₁ (.var x) = some w₁ at hl₁
    obtain ⟨w₀', hl₀', hrel⟩ := hstep (.var x) w₁ hl₁
    rw [hl₀'] at hl₀; cases hl₀; exact hrel.stripLoans_rel hnb hnm
  | .proj q .fst, _, _, _, w₀, w₁, hres₀, hl₀, hres₁, hl₁, hnb, hnm => by
    cases hres₀ with | @projPairFst _ _ hq₀ a₀ b₀ hp₀ hlk₀ =>
    cases hres₁ with | @projPairFst _ _ hq₁ a₁ b₁ hp₁ hlk₁ =>
    change (match Ω₀.lookup hq₀ with | some (.pair a _) => some a | _ => none) = some w₀ at hl₀
    rw [hlk₀] at hl₀; cases hl₀
    change (match Ω₁.lookup hq₁ with | some (.pair a _) => some a | _ => none) = some w₁ at hl₁
    rw [hlk₁] at hl₁; cases hl₁
    obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
    obtain ⟨hr₁, hresq₁, hst₁⟩ := exists_resolvePlace_stripLoans_of_in hp₁
    obtain ⟨u₁, hlu₁⟩ := ResolvePlace.lookup_isSome hresq₁
    have hs₀ : u₀.stripLoans = .pair w₀ b₀ := (hst₀ _ _ hlk₀ hlu₀).symm
    have hs₁ : u₁.stripLoans = .pair w₁ b₁ := (hst₁ _ _ hlk₁ hlu₁).symm
    have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
      hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
    rw [hs₀, hs₁] at hrel
    obtain ⟨_, _, heq, ha, _⟩ := hrel.eq_pair_of_pair; cases heq
    exact ha.stripLoans_rel hnb hnm
  | .proj q .snd, _, _, _, w₀, w₁, hres₀, hl₀, hres₁, hl₁, hnb, hnm => by
    cases hres₀ with | @projPairSnd _ _ hq₀ a₀ b₀ hp₀ hlk₀ _ =>
    cases hres₁ with | @projPairSnd _ _ hq₁ a₁ b₁ hp₁ hlk₁ _ =>
    change (match Ω₀.lookup hq₀ with | some (.pair _ b) => some b | _ => none) = some w₀ at hl₀
    rw [hlk₀] at hl₀; cases hl₀
    change (match Ω₁.lookup hq₁ with | some (.pair _ b) => some b | _ => none) = some w₁ at hl₁
    rw [hlk₁] at hl₁; cases hl₁
    obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
    obtain ⟨hr₁, hresq₁, hst₁⟩ := exists_resolvePlace_stripLoans_of_in hp₁
    obtain ⟨u₁, hlu₁⟩ := ResolvePlace.lookup_isSome hresq₁
    have hs₀ : u₀.stripLoans = .pair a₀ w₀ := (hst₀ _ _ hlk₀ hlu₀).symm
    have hs₁ : u₁.stripLoans = .pair a₁ w₁ := (hst₁ _ _ hlk₁ hlu₁).symm
    have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
      hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
    rw [hs₀, hs₁] at hrel
    obtain ⟨_, _, heq, _, hb⟩ := hrel.eq_pair_of_pair; cases heq
    exact hb.stripLoans_rel hnb hnm
  | .proj q .left, _, _, _, w₀, w₁, hres₀, hl₀, hres₁, hl₁, hnb, hnm => by
    cases hres₀ with | @projSumLeft _ _ hq₀ a₀ τ₀ hp₀ hlk₀ =>
    cases hres₁ with | @projSumLeft _ _ hq₁ a₁ τ₁ hp₁ hlk₁ =>
    change (match Ω₀.lookup hq₀ with | some (.left a _) => some a | _ => none) = some w₀ at hl₀
    rw [hlk₀] at hl₀; cases hl₀
    change (match Ω₁.lookup hq₁ with | some (.left a _) => some a | _ => none) = some w₁ at hl₁
    rw [hlk₁] at hl₁; cases hl₁
    obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
    obtain ⟨hr₁, hresq₁, hst₁⟩ := exists_resolvePlace_stripLoans_of_in hp₁
    obtain ⟨u₁, hlu₁⟩ := ResolvePlace.lookup_isSome hresq₁
    have hs₀ : u₀.stripLoans = .left w₀ τ₀ := (hst₀ _ _ hlk₀ hlu₀).symm
    have hs₁ : u₁.stripLoans = .left w₁ τ₁ := (hst₁ _ _ hlk₁ hlu₁).symm
    have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
      hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
    rw [hs₀, hs₁] at hrel
    obtain ⟨_, heq, ha⟩ := hrel.eq_left_of_left; cases heq
    exact ha.stripLoans_rel hnb hnm
  | .proj q .right, _, _, _, w₀, w₁, hres₀, hl₀, hres₁, hl₁, hnb, hnm => by
    cases hres₀ with | @projSumRight _ _ hq₀ b₀ τ₀ hp₀ hlk₀ =>
    cases hres₁ with | @projSumRight _ _ hq₁ b₁ τ₁ hp₁ hlk₁ =>
    change (match Ω₀.lookup hq₀ with | some (.right b _) => some b | _ => none) = some w₀ at hl₀
    rw [hlk₀] at hl₀; cases hl₀
    change (match Ω₁.lookup hq₁ with | some (.right b _) => some b | _ => none) = some w₁ at hl₁
    rw [hlk₁] at hl₁; cases hl₁
    obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
    obtain ⟨hr₁, hresq₁, hst₁⟩ := exists_resolvePlace_stripLoans_of_in hp₁
    obtain ⟨u₁, hlu₁⟩ := ResolvePlace.lookup_isSome hresq₁
    have hs₀ : u₀.stripLoans = .right w₀ τ₀ := (hst₀ _ _ hlk₀ hlu₀).symm
    have hs₁ : u₁.stripLoans = .right w₁ τ₁ := (hst₁ _ _ hlk₁ hlu₁).symm
    have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
      hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
    rw [hs₀, hs₁] at hrel
    obtain ⟨_, heq, hb⟩ := hrel.eq_right_of_right; cases heq
    exact hb.stripLoans_rel hnb hnm
  | .deref q, _, _, _, w₀, w₁, hres₀, hl₀, hres₁, hl₁, hnb, hnm => by
    cases hres₁ with
    | @derefMutBorrow _ _ hq₁ ℓ a₁ _ hp₁ hlk₁ =>
      change (match Ω₁.lookup hq₁ with | some (.borrowMut _ a) => some a | _ => none) = some w₁ at hl₁
      rw [hlk₁] at hl₁; cases hl₁
      obtain ⟨hr₁, hresq₁, hst₁⟩ := exists_resolvePlace_stripLoans_of_in hp₁
      obtain ⟨u₁, hlu₁⟩ := ResolvePlace.lookup_isSome hresq₁
      have hs₁ : u₁.stripLoans = .borrowMut ℓ w₁ := (hst₁ _ _ hlk₁ hlu₁).symm
      cases hres₀ with
      | @derefMutBorrow _ _ hq₀ ℓ₀ a₀ _ hp₀ hlk₀ =>
        change (match Ω₀.lookup hq₀ with | some (.borrowMut _ a) => some a | _ => none) = some w₀ at hl₀
        rw [hlk₀] at hl₀; cases hl₀
        obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
        obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
        have hs₀ : u₀.stripLoans = .borrowMut ℓ₀ w₀ := (hst₀ _ _ hlk₀ hlu₀).symm
        have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
          hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
        rw [hs₀, hs₁] at hrel
        obtain ⟨_, heq, ha⟩ := hrel.eq_borrowMut_of_borrowMut; cases heq
        exact ha.stripLoans_rel hnb hnm
      | @derefSharedBorrow _ hq₀ _ ℓ₀ τ₀ _ hp₀ hlk₀ _ =>
        obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
        obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
        have hs₀ : u₀.stripLoans = .borrowShr ℓ₀ τ₀ := (hst₀ _ _ hlk₀ hlu₀).symm
        have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
          hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
        rw [hs₀, hs₁] at hrel
        obtain ⟨_, heq, _⟩ := hrel.eq_borrowMut_of_borrowMut; cases heq
    | @derefSharedBorrow _ hq₁ hloan₁ ℓ τ₁ v₁ hp₁ hlk₁ hln₁ =>
      rw [hln₁] at hl₁; cases hl₁
      obtain ⟨hr₁, hresq₁, hst₁⟩ := exists_resolvePlace_stripLoans_of_in hp₁
      obtain ⟨u₁, hlu₁⟩ := ResolvePlace.lookup_isSome hresq₁
      have hs₁ : u₁.stripLoans = .borrowShr ℓ τ₁ := (hst₁ _ _ hlk₁ hlu₁).symm
      cases hres₀ with
      | @derefMutBorrow _ _ hq₀ ℓ₀ a₀ _ hp₀ hlk₀ =>
        obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
        obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
        have hs₀ : u₀.stripLoans = .borrowMut ℓ₀ a₀ := (hst₀ _ _ hlk₀ hlu₀).symm
        have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
          hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
        rw [hs₀, hs₁] at hrel; cases hrel.eq_borrowShr_of_borrowShr
      | @derefSharedBorrow _ hq₀ hloan₀ ℓ₀ τ₀ v₀ hp₀ hlk₀ hln₀ =>
        rw [hln₀] at hl₀; cases hl₀
        obtain ⟨hr₀, hresq₀, hst₀⟩ := exists_resolvePlace_stripLoans_of_in hp₀
        obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hresq₀
        have hs₀ : u₀.stripLoans = .borrowShr ℓ₀ τ₀ := (hst₀ _ _ hlk₀ hlu₀).symm
        have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
          hresq₀ hlu₀ hresq₁ hlu₁ (by rw [hs₁]; rfl) (by rw [hs₁]; intro _ _ h; cases h)
        rw [hs₀, hs₁] at hrel; cases hrel.eq_borrowShr_of_borrowShr
        have hf₀ : Ω₀.findSharedLoanVal? ℓ = some v₀ :=
          State.findSharedLoanVal?_of_lookup (huniq₀ ℓ) hln₀ (hall₀.uniqueAbsIn _)
            (by simp [LLBCSharp.Val.findSharedLoan?])
        have hf₁ : Ω₁.findSharedLoanVal? ℓ = some v₁ :=
          State.findSharedLoanVal?_of_lookup (huniq₁ ℓ) hln₁ (hall₁.uniqueAbsIn _)
            (by simp [LLBCSharp.Val.findSharedLoan?])
        rw [hfind ℓ, hf₀] at hf₁; cases hf₁
        exact .refl _

private theorem val_stripLoans_idem : ∀ (w : LLBCSharp.Val), w.stripLoans.stripLoans = w.stripLoans
  | .loanShr _ w => val_stripLoans_idem w
  | .lit _ | .rawPtr _ _ _ | .pair _ _ | .left _ _ | .right _ _ | .bot _ | .loanMut _ _
  | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => rfl

theorem translatePlace_of_valMatches {E : LeanDev.ITree.Effect}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ₀ : SemEnv E} {ρ₁ : DataEnv}
    {Ω₀ Ω₁ : LLBCSharp.State}
    (hstep : EnvStepRel Ω₀ Ω₁)
    (hfind : ∀ ℓ, Ω₁.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ)
    (hall₀ : Ω₀.AllUniqueAbs) (huniq₀ : Ω₀.UniqueLoanShr)
    (hall₁ : Ω₁.AllUniqueAbs) (huniq₁ : Ω₁.UniqueLoanShr)
    (hsym : ∀ σ, Ω₁.containsSym σ → ρ₀.getVar (.sym σ) = ρ₁.lookup? (.sym σ))
    (hval₁ : ∀ ℓ v_shr, Ω₁.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ₁ v_shr u_pl hv_s S_sym)
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {u : LLBCSharp.Val}
    (hres : LLBCSharp.ResolvePlace Ω₁ k p h) (hlook : Ω₁.lookup h = some u)
    (hnb : u.stripLoans.isBot = Bool.false) (hnm : ∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ)
    {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : DataVal}
    (hroot : Ω₁ (.var p.rootVar) = some v_root)
    (hρ₀ : ρ₀.getVar (.prog p.rootVar) = some hv_root)
    (hm_root : ValMatchesLLBCOwn L S ρ₁ v_root u_root hv_root S_sym) :
    ∃ u_llbc hu,
      (if (holeToValHole h).insideSharedValue then ValMatchesLLBCShr L S ρ₁ u u_llbc hu S_sym
       else ValMatchesLLBCOwn L S ρ₁ u u_llbc hu S_sym) ∧
      translatePlaceITree Ω₀ p ρ₀ = LeanDev.ITree.ITree.ret hu := by
  have haux := @LLBCSharp.ResolvePlace.rec Ω₁
    (fun k p h _ => ∀ {u : LLBCSharp.Val},
      Ω₁.lookup h = some u → u.stripLoans.isBot = Bool.false →
      (∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ) →
      Ω₁ (.var p.rootVar) = some v_root →
      ρ₀.getVar (.prog p.rootVar) = some hv_root →
      ∃ u_llbc hu,
        (if (holeToValHole h).insideSharedValue then ValMatchesLLBCShr L S ρ₁ u u_llbc hu S_sym
         else ValMatchesLLBCOwn L S ρ₁ u u_llbc hu S_sym) ∧
        translatePlaceITree Ω₀ p ρ₀ = LeanDev.ITree.ITree.ret hu)
    (fun k p h _ => ∀ {u : LLBCSharp.Val},
      Ω₁.lookup h = some u → u.stripLoans.isBot = Bool.false →
      (∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ) →
      Ω₁ (.var p.rootVar) = some v_root →
      ρ₀.getVar (.prog p.rootVar) = some hv_root →
      ∃ u_llbc hu,
        (if (holeToValHole h).insideSharedValue then ValMatchesLLBCShr L S ρ₁ u u_llbc hu S_sym
         else ValMatchesLLBCOwn L S ρ₁ u u_llbc hu S_sym) ∧
        translatePlaceITree Ω₀ p ρ₀ = LeanDev.ITree.ITree.ret hu)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · exact haux hlook hnb hnm hroot hρ₀
  · intro _ x _ _ _ hl _ _ hr hp₀
    change Ω₁ (.var x) = some _ at hl hr
    rw [hr] at hl; cases hl
    exact ⟨u_root, hv_root, hm_root, translatePlaceITree_var Ω₀ x _ hp₀⟩
  · intro _ q h₀ a b _ hlq ih _ hl _ _ hr hp₀
    change (match Ω₁.lookup h₀ with | some (.pair a _) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, hm_q, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    have hsh : (holeToValHole (h₀.step .fst)).insideSharedValue = (holeToValHole h₀).insideSharedValue := by
      simp [holeToValHole, LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared]
    rw [hsh]; cases h_in : (holeToValHole h₀).insideSharedValue <;> rw [h_in] at hm_q
    · obtain ⟨u₀_l, _, hu₀, _, rfl, rfl, hm₀, _⟩ := hm_q
      exact ⟨u₀_l, hu₀, hm₀, translatePlaceITree_proj_fst Ω₀ q ρ₀ hevq⟩
    · obtain ⟨u₀_l, _, hu₀, _, rfl, rfl, hm₀, _⟩ := hm_q
      exact ⟨u₀_l, hu₀, hm₀, translatePlaceITree_proj_fst Ω₀ q ρ₀ hevq⟩
  · intro _ q h₀ a b _ hlq _ ih _ hl _ _ hr hp₀
    change (match Ω₁.lookup h₀ with | some (.pair _ b) => some b | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, hm_q, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    have hsh : (holeToValHole (h₀.step .snd)).insideSharedValue = (holeToValHole h₀).insideSharedValue := by
      simp [holeToValHole, LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared]
    rw [hsh]; cases h_in : (holeToValHole h₀).insideSharedValue <;> rw [h_in] at hm_q
    · obtain ⟨_, u₁_l, _, hu₁, rfl, rfl, _, hm₁⟩ := hm_q
      exact ⟨u₁_l, hu₁, hm₁, translatePlaceITree_proj_snd Ω₀ q ρ₀ hevq⟩
    · obtain ⟨_, u₁_l, _, hu₁, rfl, rfl, _, hm₁⟩ := hm_q
      exact ⟨u₁_l, hu₁, hm₁, translatePlaceITree_proj_snd Ω₀ q ρ₀ hevq⟩
  · intro k' q h₀ a τ₁ hpin hlq ih u' hl hnb' hnm' hr hp₀
    have hres_cur : LLBCSharp.ResolvePlace Ω₁ k' (.proj q .left) (h₀.step .left) := .projSumLeft hpin hlq
    have hl_orig := hl
    change (match Ω₁.lookup h₀ with | some (.left a _) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, hm_q, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    have hsh : (holeToValHole (h₀.step .left)).insideSharedValue = (holeToValHole h₀).insideSharedValue := by
      simp [holeToValHole, LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared]
    rw [hsh]; cases h_in : (holeToValHole h₀).insideSharedValue <;> rw [h_in] at hm_q
    · obtain ⟨u₀_l, _, hu₀, rfl, _, rfl, hm₀⟩ := hm_q
      refine ⟨u₀_l, hu₀, hm₀, translatePlaceITree_proj_left Ω₀ q ρ₀ ?_ (fun _ => hevq)⟩
      intro v_rd σ τ hrd hstrip
      obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
      have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
        hres_rd hlook_rd hres_cur hl_orig hnb' hnm'
      rcases hstrip with hstrip | hstrip
      · have hu_sym := (hrel.stripLoans_sym_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_sym hu_sym))]
        exact ValMatchesLLBCOwn.stripLoans_sym hm₀ hu_sym
      · have hu_sym := (hrel.stripLoans_symB_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_symB hu_sym))]
        exact (ValMatchesLLBCOwn.stripLoans_symB hm₀ hu_sym).1
    · obtain ⟨u₀_l, _, hu₀, rfl, _, rfl, hm₀⟩ := hm_q
      refine ⟨u₀_l, hu₀, hm₀, translatePlaceITree_proj_left Ω₀ q ρ₀ ?_ (fun _ => hevq)⟩
      intro v_rd σ τ hrd hstrip
      obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
      have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
        hres_rd hlook_rd hres_cur hl_orig hnb' hnm'
      rcases hstrip with hstrip | hstrip
      · have hu_sym := (hrel.stripLoans_sym_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_sym hu_sym))]
        exact (ValMatchesLLBCShr.stripLoans_sym hm₀ hu_sym).1
      · have hu_sym := (hrel.stripLoans_symB_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_symB hu_sym))]
        exact (ValMatchesLLBCShr.stripLoans_symB hm₀ hu_sym).elim fun _ h => h.1
  · intro k' q h₀ b τ₀ hpin hlq ih u' hl hnb' hnm' hr hp₀
    have hres_cur : LLBCSharp.ResolvePlace Ω₁ k' (.proj q .right) (h₀.step .right) := .projSumRight hpin hlq
    have hl_orig := hl
    change (match Ω₁.lookup h₀ with | some (.right b _) => some b | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, hm_q, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    have hsh : (holeToValHole (h₀.step .right)).insideSharedValue = (holeToValHole h₀).insideSharedValue := by
      simp [holeToValHole, LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared]
    rw [hsh]; cases h_in : (holeToValHole h₀).insideSharedValue <;> rw [h_in] at hm_q
    · obtain ⟨u₀_l, _, hu₀, rfl, _, rfl, hm₀⟩ := hm_q
      refine ⟨u₀_l, hu₀, hm₀, translatePlaceITree_proj_right Ω₀ q ρ₀ ?_ (fun _ => hevq)⟩
      intro v_rd σ τ hrd hstrip
      obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
      have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
        hres_rd hlook_rd hres_cur hl_orig hnb' hnm'
      rcases hstrip with hstrip | hstrip
      · have hu_sym := (hrel.stripLoans_sym_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_sym hu_sym))]
        exact ValMatchesLLBCOwn.stripLoans_sym hm₀ hu_sym
      · have hu_sym := (hrel.stripLoans_symB_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_symB hu_sym))]
        exact (ValMatchesLLBCOwn.stripLoans_symB hm₀ hu_sym).1
    · obtain ⟨u₀_l, _, hu₀, rfl, _, rfl, hm₀⟩ := hm_q
      refine ⟨u₀_l, hu₀, hm₀, translatePlaceITree_proj_right Ω₀ q ρ₀ ?_ (fun _ => hevq)⟩
      intro v_rd σ τ hrd hstrip
      obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
      have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
        hres_rd hlook_rd hres_cur hl_orig hnb' hnm'
      rcases hstrip with hstrip | hstrip
      · have hu_sym := (hrel.stripLoans_sym_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_sym hu_sym))]
        exact (ValMatchesLLBCShr.stripLoans_sym hm₀ hu_sym).1
      · have hu_sym := (hrel.stripLoans_symB_iff (by rw [val_stripLoans_idem]; exact hnb')
          (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
        rw [val_stripLoans_idem] at hu_sym
        rw [hsym σ (EnvStateITree.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_symB hu_sym))]
        exact (ValMatchesLLBCShr.stripLoans_symB hm₀ hu_sym).elim fun _ h => h.1
  · intro _ q h₀ ℓ a _ _ hlq ih _ hl _ _ hr hp₀
    change (match Ω₁.lookup h₀ with | some (.borrowMut _ a) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, hu, hm_q, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    have hsh : (holeToValHole (h₀.step .borrowMut)).insideSharedValue = (holeToValHole h₀).insideSharedValue := by
      simp [holeToValHole, LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared]
    rw [hsh]; cases h_in : (holeToValHole h₀).insideSharedValue <;> rw [h_in] at hm_q
    · obtain ⟨a_l, rfl, hma⟩ := hm_q; exact ⟨a_l, hu, hma, hevq⟩
    · obtain ⟨a_l, rfl, hma⟩ := hm_q; exact ⟨a_l, hu, hma, hevq⟩
  · intro q h₀ h_loan ℓ τ_b w _ hlq hln ih _ hl _ _ hr hp₀
    rw [hln] at hl; cases hl
    obtain ⟨_, hu, hm_q, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    have ⟨u_pl_b, hS_b⟩ : ∃ u_pl_b, S ℓ = some (u_pl_b, hu) := by
      cases h_in : (holeToValHole h₀).insideSharedValue <;> rw [h_in] at hm_q
      · obtain ⟨u_pl_b, rfl, hS_b⟩ := hm_q; exact ⟨u_pl_b, hS_b⟩
      · obtain ⟨u_pl_b, rfl, hS_b⟩ := hm_q; exact ⟨u_pl_b, hS_b⟩
    have hf₁ : Ω₁.findSharedLoanVal? ℓ = some w :=
      State.findSharedLoanVal?_of_lookup (huniq₁ ℓ) hln (hall₁.uniqueAbsIn h_loan)
        (by simp [LLBCSharp.Val.findSharedLoan?])
    obtain ⟨u_pl, hv_s, hS_s, hmw⟩ := hval₁ ℓ w hf₁
    rw [hS_b] at hS_s; cases hS_s
    refine ⟨u_pl_b, hu, ?_, hevq⟩
    cases (holeToValHole h_loan).insideSharedValue <;> exact ⟨hS_b, hmw⟩
  · intro _ _ _ _ ih; exact ih
  · intro _ h₀ ℓ w _ hlq ih _ hl hnb' hnm' hr hp₀
    change (match Ω₁.lookup h₀ with | some (.loanShr _ a) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨w_l, hu, hm_q, hevq⟩ := ih hlq hnb' hnm' hr hp₀
    have hsh : (holeToValHole (h₀.step .loanShr)).insideSharedValue = Bool.true := by
      simp [holeToValHole, LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared]
    rw [hsh]; simp only [↓reduceIte]
    cases h_in : (holeToValHole h₀).insideSharedValue <;> rw [h_in] at hm_q
    · exact ⟨w_l, hu, hm_q.2, hevq⟩
    · exact ⟨w_l, hu, hm_q.2, hevq⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem OwnValLoanFrac.peek_pair {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {v₀ v₁ : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.pair v₀ v₁) u_llbc hu S_sym ⊢
      ∃ u₀ u₁, ⌜u_llbc = .pair u₀ u₁ ∧ u₀.sizeof = v₀.sizeof⌝ ∗
        OwnValLoanFrac γt L S ρ fb fl (.pair v₀ v₁) u_llbc hu S_sym := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
  icases OwnValLoanFrac.sizeof_eq $$ H₀ with %hsz₀
  iexists u₀, u₁; isplitl []; · ipureintro; exact ⟨hp.1, hsz₀⟩
  iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; iframe H₀ H₁; ipureintro; exact hp

private theorem OwnValLoanFrac.peek_borrowMut {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {ℓ : LLBCSharp.Loan} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.borrowMut ℓ v) u_llbc hu S_sym ⊢
      ∃ u_in, ⌜u_llbc = .borrowMut (L ℓ) u_in⌝ ∗
        OwnValLoanFrac γt L S ρ fb fl (.borrowMut ℓ v) u_llbc hu S_sym := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%u_in, %heq, Hin⟩
  iexists u_in; isplitl []; · ipureintro; exact heq
  iexists u_in; iframe Hin; ipureintro; exact heq

private theorem OwnValLoanFrac.peek_borrowShr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty} {u_llbc : LLBC.Val} {hu : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.borrowShr ℓ τ) u_llbc hu S_sym ⊢
      ∃ a_pl u_pl hv_s,
        ⌜u_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hu = hv_s⌝ ∗
        (L ℓ ↦addr a_pl) ∗
        OwnValLoanFrac γt L S ρ fb fl (.borrowShr ℓ τ) u_llbc hu S_sym := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
  iexists a_pl, u_pl, hv_s
  isplitl []; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  isplitl []; · iexact Haddr
  iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hp

private theorem OwnValLoanFrac.peek_loanShr {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {fb fl : FracMap} {ℓ : LLBCSharp.Loan} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym ⊢
      ∃ a v_in_llbc,
        ⌜u_llbc = .loanShr (L ℓ) v_in_llbc ∧ S ℓ = some (v_in_llbc.stripShrLoans, hu) ∧
          ValMatchesLLBCShr L S ρ v v_in_llbc.stripShrLoans hu S_sym⌝ ∗
        (L ℓ ↦addr a) ∗
        OwnValLoanFrac γt L S ρ fb fl (.loanShr ℓ v) u_llbc hu S_sym := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hpay⟩
  icases OwnShrPayload.valMatchesLLBC $$ Hpay with %hm
  iexists a, v_in
  isplitl []; · ipureintro; exact ⟨hp.2.1, hp.2.2.1, hm⟩
  isplitl []; · iexact Haddr
  iexists q_k, q_o, a, v_in, fl_in; iframe Haddr Hpay; ipureintro; exact hp

/-- Option-A shared-loan accessor focusing a positive pool fraction `(L ℓ) ↦shr[γt]{q} u_pl` and
    pure `ValMatchesLLBCShr L S ρ w u_pl hv_s S_sym` for any `.loanShr ℓ w` in `Ω`. -/
def HasShrLoanAccM (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : DataEnv)
    (Ω : LLBCSharp.State) (P_all : IProp GF) : Prop :=
  ∀ (h_loan : LLBCSharp.Hole) (ℓ : LLBCSharp.Loan) (w : LLBCSharp.Val),
    Ω.lookup h_loan = some (.loanShr ℓ w) →
    P_all ⊢ ∃ (q : Qp) (u_pl : LLBC.Val) (hv_s : DataVal),
      ⌜S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ w u_pl hv_s S_sym⌝ ∗
      ((L ℓ) ↦shr[γt]{q} u_pl) ∗
      (((L ℓ) ↦shr[γt]{q} u_pl) -∗ P_all)

/-- Option-A place-resolution focus result: either an owned root hole (`insideSharedValue = false`)
    or a shared-loan payload hole carrying `(L ℓ_s) ↦shr[γt]{q_s} u_pl` and pure `ValMatchesLLBCShr` at
    `stripShrValHole vh_sub`. -/
def PlaceFocusM (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : DataEnv)
    (Ω : LLBCSharp.State) (bi : PL.BlockId) (p_root : LLBCSharp.Var)
    (v_root : LLBCSharp.Val) (dq : Iris.DFrac) (v_loc : LLBC.Val) (hv_root : DataVal)
    (f fl : FracMap) (P_rest : IProp GF) (h : LLBCSharp.Hole) (a : PL.Addr) : IProp GF := iprop(
  (⌜h.root = .id (.var p_root) ∧ (holeToValHole h).insideSharedValue = Bool.false⌝ ∗
    LLBC.Iris.HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a ∗
    ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest) ∨
  (∃ (ℓ_s : LLBCSharp.Loan) (q_s : Qp) (a_r : PL.Addr) (u_pl : LLBC.Val) (hv_s : DataVal)
      (h_loan : LLBCSharp.Hole) (w_s : LLBCSharp.Val) (atLoan : Bool) (vh_sub : LLBCSharp.ValHole),
    ⌜Ω.lookup h_loan = some (.loanShr ℓ_s w_s) ∧ S ℓ_s = some (u_pl, hv_s) ∧
      ValMatchesLLBCShr L S ρ w_s u_pl hv_s S_sym ∧
      (if atLoan then h = h_loan ∧ vh_sub = .here
       else h = (h_loan.step .loanShr).append vh_sub)⌝ ∗
    ((L ℓ_s) ↦addr a_r) ∗
    ((L ℓ_s) ↦shr[γt]{q_s} u_pl) ∗
    LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a ∗
    (((L ℓ_s) ↦shr[γt]{q_s} u_pl) -∗
      (((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest))))

theorem hasShrLoanAccM_of_pool {γt : LLBC.ThreadId} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {Ω : LLBCSharp.State} {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : DataVal} {f_root fl_root : FracMap} {P_extra : IProp GF}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ))
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ v_shr u_pl hv_s S_sym) :
    HasShrLoanAccM γt L S S_sym ρ Ω
      iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗
        OwnValLoanFrac γt L S ρ f_root fl_root v_root v_loc hv_root S_sym ∗
        (shrTokBag γt L S f_pool ls_pool ∗ P_extra)) := by
  intro h_loan ℓ w hlook
  have hfind : Ω.findSharedLoanVal? ℓ = some w :=
    State.findSharedLoanVal?_of_lookup (huniq ℓ) hlook (hall.uniqueAbsIn h_loan)
      (by simp [LLBCSharp.Val.findSharedLoan?])
  have hcl : Ω.containsLoanShr ℓ :=
    (LLBCSharp.State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
      (LLBCSharp.State.AnyValTree.of_lookup hlook (by simp [LLBCSharp.Val.treeSum, LLBCSharp.fLoanShr]))
  obtain ⟨q, hfp⟩ := optFracIsPos_iff.mp (hres ℓ hcl)
  have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
  obtain ⟨u_pl, hv_s, hSℓ, hmw⟩ := hval ℓ w hfind
  iintro ⟨Hloc, Hv, Hpool, Hextra⟩
  icases (shrTokBag_extract_single γt L S hfp hmem hls).mp $$ Hpool with ⟨Htok, Hpool_rest⟩
  dsimp only [optShrTok]
  icases Htok with ⟨%a_pl, %u_pl', %hv_s', %hS', Hshr, #Haddr⟩
  rw [hSℓ] at hS'; cases hS'
  icases shrLoanTokFrac_extract_uniform γt (L ℓ) q u_pl $$ Hshr with ⟨%q_unif, Hshr_unif, Hclose_unif⟩
  iexists q_unif, u_pl, hv_s
  isplitl []; · ipureintro; exact ⟨hSℓ, hmw⟩
  isplitl [Hshr_unif]; · iexact Hshr_unif
  iintro Hshr
  ihave Hshr_back := Hclose_unif $$ Hshr
  iframe Hloc Hv Hextra
  iapply (shrTokBag_extract_single γt L S hfp hmem hls).mpr
  iframe Hpool_rest
  dsimp only [optShrTok]
  iexists a_pl, u_pl, hv_s; iframe Hshr_back Haddr; ipureintro; exact hSℓ

private theorem lookup_step_loanShr_appendM {Ω : LLBCSharp.State} {h_loan : LLBCSharp.Hole}
    {ℓ : LLBCSharp.Loan} {w : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hl : Ω.lookup h_loan = some (.loanShr ℓ w)) :
    Ω.lookup ((h_loan.step .loanShr).append vh) = w.lookup vh :=
  LLBCSharp.State.lookup_append (by simp only [LLBCSharp.State.lookup, hl]) vh

private theorem ltwp_resolvePlaceM_simple_proj {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : DataVal} {f fl : FracMap} {P_rest : IProp GF}
    {p : LLBCSharp.Place} {h₀ : LLBCSharp.Hole} {f_cs : LLBCSharp.Field} {δ : LLBCSharp.ValStep}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hnot_loan : ∀ ℓ₀ w₀, Ω.lookup h₀ ≠ some (.loanShr ℓ₀ w₀))
    (hnotShr_step : (toLLBCValStep δ).isShared = Bool.false)
    (hstep_ha : ∀ (vh : LLBC.ValHole) (a : PL.Addr),
      ⊢@{IProp GF} LLBC.Iris.HasHoleAddr (.block bi) v_loc vh a -∗
        LLBC.Iris.HasHoleAddr (.block bi) v_loc (vh.step (toLLBCValStep δ))
          (a.shift (PL.compileFieldOffset (ofSymbolicPlace p).ty (ofSymbolicField f_cs))))
    (hstep_sha : ∀ (a_r : PL.Addr) (u_pl : LLBC.Val) (vh : LLBC.ValHole) (a : PL.Addr),
      ⊢@{IProp GF} LLBC.Iris.HasShrHoleAddr a_r u_pl vh a -∗
        LLBC.Iris.HasShrHoleAddr a_r u_pl (vh.step (toLLBCValStep δ))
          (a.shift (PL.compileFieldOffset (ofSymbolicPlace p).ty (ofSymbolicField f_cs))))
    (ih_wp : ∀ {Ψ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAccM γt L S S_sym ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) -∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym -∗ P_rest -∗
        (∀ a, PlaceFocusM γt L S S_sym ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h₀ a -∗ Ψ (.val [.ptr a])) -∗
        LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) s E Ψ)
    (hacc : HasShrLoanAccM γt L S S_sym ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest))
    (hroot : Ω (.var (p.proj f_cs).rootVar) = some v_root)
    (henv : env (p.proj f_cs).rootVar = some bi) :
    ⊢@{IProp GF} ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) -∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym -∗ P_rest -∗
      (∀ a, PlaceFocusM γt L S S_sym ρ Ω bi (p.proj f_cs).rootVar v_root dq v_loc hv_root f fl P_rest (h₀.step δ) a -∗
        Φ (.val [.ptr a])) -∗
      LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace (p.proj f_cs))) s E Φ := by
  iintro Hloc Hv Hrest HΦ
  dsimp only [ofSymbolicPlace]
  iapply LLBC.Iris.ltwp_place_proj
  iapply (ih_wp hacc hroot henv) $$ Hloc Hv Hrest
  iintro %a₀ Hfocus
  iexists a₀; isplit; · ipureintro; rfl
  dsimp only [PlaceFocusM]
  icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
  · iapply HΦ; ileft
    isplit
    · ipureintro; refine ⟨hr, ?_⟩
      change (holeToValHole (h₀.step δ)).insideSharedValue = Bool.false
      rw [show holeToValHole (h₀.step δ) = (holeToValHole h₀).step δ from rfl, ← toLLBCValHole_insideSharedValue]
      simp only [toLLBCValHole, LLBC.ValHole.insideSharedValue, hnotShr_step, Bool.false_or]
      rw [toLLBCValHole_insideSharedValue]; exact hns
    isplitl []
    · rw [show toLLBCValHole (holeToValHole (h₀.step δ)) =
          (toLLBCValHole (holeToValHole h₀)).step (toLLBCValStep δ) from rfl]
      iapply hstep_ha $$ Hha
    · iframe Hloc Hv Hrest
  · cases atLoan with
    | true => obtain ⟨rfl, _⟩ := hh_eq; exact False.elim (hnot_loan _ _ hl_loan)
    | false =>
      have hstrip_step : stripShrValHole (vh_sub.step δ) = (stripShrValHole vh_sub).step (toLLBCValStep δ) := by
        cases δ <;> first | rfl | cases hnotShr_step
      iapply HΦ; iright
      iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step δ)
      isplit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ipureintro; exact ⟨hl_loan, hS, hmw, congrArg (·.step δ) hh_eq |>.trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
      isplitl []; · iexact Haddr_s
      isplitl [Hshr_s]; · iexact Hshr_s
      isplitl []; · rw [hstrip_step]; iapply hstep_sha $$ Hsha
      · iexact Hclose

theorem ltwp_resolvePlaceM_cps {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : DataVal} {f fl : FracMap} {P_rest : IProp GF}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    (hres : LLBCSharp.ResolvePlace Ω k p h)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hacc : HasShrLoanAccM γt L S S_sym ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest))
    (hroot : Ω (.var p.rootVar) = some v_root)
    (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) -∗
      OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym -∗
      P_rest -∗
      (∀ a, PlaceFocusM γt L S S_sym ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗
        Φ (.val [.ptr a])) -∗
      LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) s E Φ := by
  have haux := @LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => ∀ {Φ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAccM γt L S S_sym ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) -∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym -∗ P_rest -∗
        (∀ a, PlaceFocusM γt L S S_sym ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗ Φ (.val [.ptr a])) -∗
        LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) s E Φ)
    (fun k p h _ => ∀ {Φ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAccM γt L S S_sym ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) -∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym -∗ P_rest -∗
        (∀ a, PlaceFocusM γt L S S_sym ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗ Φ (.val [.ptr a])) -∗
        LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) s E Φ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · exact haux hacc hroot henv
  · intro _ x _ _ _ _ _ henv'
    dsimp only [LLBCSharp.Place.rootVar] at henv'
    simp only [ofSymbolicPlace]
    iintro Hloc Hv Hrest HΦ
    iapply (LLBC.Iris.ltwp_place_var henv')
    iapply HΦ
    dsimp only [PlaceFocusM, holeToValHole, toLLBCValHole]; ileft
    isplit; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []; · iapply LLBC.Iris.HasHoleAddr.block_here
    · iframe Hloc Hv Hrest
  · intro _ q h₀ _ _ _ hlook ih _ hacc' hr' he'
    refine ltwp_resolvePlaceM_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .fst, PL.Addr.shift_zero]
        exact LLBC.Iris.HasHoleAddr.step_fst)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .fst, PL.Addr.shift_zero]
        exact LLBC.Iris.HasShrHoleAddr.step_fst)
      ih hacc' hr' he'
  · intro _ q h₀ v₀ v₁ _ hlook hfst ih _ hacc' hr' he'
    dsimp only [LLBCSharp.Place.rootVar] at hr'
    iintro Hloc Hv Hrest HΦ
    dsimp only [ofSymbolicPlace, ofSymbolicField]
    iapply LLBC.Iris.ltwp_place_proj
    iapply (ih hacc' hr' he') $$ Hloc Hv Hrest
    iintro %a₀ Hfocus
    iexists a₀; isplit; · ipureintro; rfl
    dsimp only [PlaceFocusM]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan, %hS, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
    · rw [State.lookup_eq_root_valLookup, hr] at hlook
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hr', Option.bind_some] at hlook
      icases OwnValLoanFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValLoanFrac.peek_pair $$ Hu with ⟨%v₀_llbc, %v₁_llbc, ⟨%heq_p, %hsz₀⟩, Hu⟩
      subst heq_p
      have hv₀_fst : v₀_llbc.sizeof = q.ty.fstSize := hsz₀.trans hfst
      ihave Hv := Hrestore $$ Hu
      iapply HΦ; ileft
      isplit; · ipureintro; exact ⟨hr, hns⟩
      rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy q.ty) .snd = q.ty.fstSize from
        compileFieldOffset_ofSymbolic q.ty .snd, ← hv₀_fst]
      isplitl []
      · rw [show toLLBCValHole (holeToValHole (h₀.step .snd)) =
            (toLLBCValHole (holeToValHole h₀)).step .snd from rfl]
        iapply (LLBC.Iris.HasHoleAddr.step_snd hlu) $$ Hha
      · iframe Hloc Hv Hrest
    · cases atLoan with
      | true => obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
      | false =>
        have hlook_w : w_s.lookup vh_sub = some (v₀.pair v₁) := by
          rw [← lookup_step_loanShr_appendM hl_loan, ← hh_eq]; exact hlook
        obtain ⟨u_llbc, _, hlu, _, hmp⟩ := ValMatchesLLBCShr.lookup hlook_w hmw
        rcases hmp with ⟨v₀_llbc, _, _, _, rfl, _, hmv₀, _⟩
        have hv₀_fst : v₀_llbc.sizeof = q.ty.fstSize := hmv₀.sizeof_eq.trans hfst
        iapply HΦ; iright
        iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step .snd)
        isplit
        · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hl_loan, hS, hmw, (congrArg (·.step .snd) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
        rw [ofSymbolicPlace_ty, show PL.compileFieldOffset (ofSymbolicTy q.ty) .snd = q.ty.fstSize from
          compileFieldOffset_ofSymbolic q.ty .snd, ← hv₀_fst]
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []
        · rw [show stripShrValHole (vh_sub.step .snd) = (stripShrValHole vh_sub).step .snd from rfl]
          iapply (LLBC.Iris.HasShrHoleAddr.step_snd hlu) $$ Hsha
        · iexact Hclose
  · intro _ q h₀ _ _ _ hlook ih _ hacc' hr' he'
    refine ltwp_resolvePlaceM_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .left]
        exact LLBC.Iris.HasHoleAddr.step_left)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .left]
        exact LLBC.Iris.HasShrHoleAddr.step_left)
      ih hacc' hr' he'
  · intro _ q h₀ _ _ _ hlook ih _ hacc' hr' he'
    refine ltwp_resolvePlaceM_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .right]
        exact LLBC.Iris.HasHoleAddr.step_right)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .right]
        exact LLBC.Iris.HasShrHoleAddr.step_right)
      ih hacc' hr' he'
  · intro _ q h₀ ℓ v _ _ hlook ih _ hacc' hr' he'
    dsimp only [LLBCSharp.Place.rootVar] at hr'
    simp only [ofSymbolicPlace, LLBC.Iris.toRuntimePlace_deref]
    rw [← show (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace q)) =
        .load (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace q)) 1 from rfl]
    iintro Hloc Hv Hrest HΦ
    iapply (LLBC.Iris.ltwp_bind_fillItem (.load 1))
    iapply (ih hacc' hr' he') $$ Hloc Hv Hrest
    iintro %a₀ Hfocus
    dsimp only [PL.Iris.EctxItem.fillItem, PlaceFocusM]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan, %hS, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
    · rw [State.lookup_eq_root_valLookup, hr] at hlook
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hr', Option.bind_some] at hlook
      icases OwnValLoanFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValLoanFrac.peek_borrowMut $$ Hu with ⟨%v_in, %heq, Hu⟩; subst heq
      ihave Hv := Hrestore $$ Hu
      iapply (LLBC.Iris.ltwp_deref_mut_load hlu (by simpa using hns)) $$ Hha Hloc
      iintro %a' Hloc _ #Hha'
      iapply HΦ; ileft
      isplit; · ipureintro; exact ⟨hr, hns⟩
      isplitl []
      · rw [show toLLBCValHole (holeToValHole (h₀.step .borrowMut)) =
            (toLLBCValHole (holeToValHole h₀)).step .borrowMut from rfl]
        iexact Hha'
      · iframe Hloc Hv Hrest
    · cases atLoan with
      | true => obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
      | false =>
        have hlook_w : w_s.lookup vh_sub = some (.borrowMut ℓ v) := by
          rw [← lookup_step_loanShr_appendM hl_loan, ← hh_eq]; exact hlook
        obtain ⟨_, _, hlu, _, ⟨_, rfl, _⟩⟩ := ValMatchesLLBCShr.lookup hlook_w hmw
        iapply (LLBC.Iris.ltwp_shr_deref_mut_load hlu (stripShrValHole_insideSharedValue_false vh_sub)) $$ Haddr_s Hsha Hshr_s
        iintro %a' Hshr_s _ #Hsha'
        iapply HΦ; iright
        iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step .borrowMut)
        isplit
        · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hl_loan, hS, hmw, (congrArg (·.step .borrowMut) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []
        · rw [show stripShrValHole (vh_sub.step .borrowMut) = (stripShrValHole vh_sub).step .borrowMut from rfl]
          iexact Hsha'
        · iexact Hclose
  · intro q h₀ h_loan ℓ τ_b w _ hlook₀ hlook_loan ih _ hacc' hr' he'
    dsimp only [LLBCSharp.Place.rootVar] at hr'
    simp only [ofSymbolicPlace, LLBC.Iris.toRuntimePlace_deref]
    rw [← show (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace q)) =
        .load (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace q)) 1 from rfl]
    iintro Hloc Hv Hrest HΦ
    iapply (LLBC.Iris.ltwp_bind_fillItem (.load 1))
    iapply (ih hacc' hr' he') $$ Hloc Hv Hrest
    iintro %a₀ Hfocus
    dsimp only [PL.Iris.EctxItem.fillItem, PlaceFocusM]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan_s, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan_s, %hS_s, %hmw_s, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_s⟩)
    · rw [State.lookup_eq_root_valLookup, hr] at hlook₀
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hr', Option.bind_some] at hlook₀
      icases OwnValLoanFrac.lookup_peek hlook₀ hns $$ Hv with ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValLoanFrac.peek_borrowShr $$ Hu with ⟨%_, %_, %_, ⟨%heq_b, _, _⟩, #_, Hu⟩
      subst heq_b
      ihave Hv := Hrestore $$ Hu
      iapply (LLBC.Iris.ltwp_deref_shr_load hlu (by simpa using hns)) $$ Hha Hloc
      iintro %a' Hloc #Haddr'
      icases hacc' h_loan ℓ w hlook_loan $$ [Hloc Hv Hrest] with
        ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hmw_new⟩, Hshr_new, Hclose_new⟩
      · iframe Hloc Hv Hrest
      iapply HΦ; iright
      iexists ℓ, q_new, a', u_pl_new, hv_s_new, h_loan, w, Bool.true, .here
      isplit; · ipureintro; exact ⟨hlook_loan, hS_new, hmw_new, by simp⟩
      isplitl []; · iexact Haddr'
      isplitl [Hshr_new]; · iexact Hshr_new
      isplitl []; · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
      · iexact Hclose_new
    · cases atLoan with
      | true => obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan_s] at hlook₀; cases hlook₀
      | false =>
        have hlook_w : w_s.lookup vh_sub = some (.borrowShr ℓ τ_b) := by
          rw [← lookup_step_loanShr_appendM hl_loan_s, ← hh_eq]; exact hlook₀
        obtain ⟨_, _, hlu, _, ⟨_, rfl, _⟩⟩ := ValMatchesLLBCShr.lookup hlook_w hmw_s
        iapply (LLBC.Iris.ltwp_shr_deref_shr_load hlu (stripShrValHole_insideSharedValue_false vh_sub)) $$ Haddr_s Hsha Hshr_s
        iintro %a' Hshr_s #Haddr'
        ihave Hall := Hclose_s $$ Hshr_s
        icases hacc' h_loan ℓ w hlook_loan $$ Hall with
          ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hmw_new⟩, Hshr_new, Hclose_new⟩
        iapply HΦ; iright
        iexists ℓ, q_new, a', u_pl_new, hv_s_new, h_loan, w, Bool.true, .here
        isplit; · ipureintro; exact ⟨hlook_loan, hS_new, hmw_new, by simp⟩
        isplitl []; · iexact Haddr'
        isplitl [Hshr_new]; · iexact Hshr_new
        isplitl []; · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
        · iexact Hclose_new
  · intro _ _ _ _ ih; exact ih
  · intro q h₀ ℓ w _ hlook ih _ hacc' hr' he'
    iintro Hloc Hv Hrest HΦ
    iapply LLBC.Iris.ltwp_LUpd
    iapply (ih hacc' hr' he') $$ Hloc Hv Hrest
    iintro %a₀ Hfocus
    dsimp only [PlaceFocusM]
    icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
      ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
        ⟨%hl_loan, %hS, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
    · have hlook_orig := hlook
      rw [State.lookup_eq_root_valLookup, hr] at hlook
      simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hr', Option.bind_some] at hlook
      icases OwnValLoanFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
      icases OwnValLoanFrac.peek_loanShr $$ Hu with ⟨%_, %v_in, ⟨%heq, _, _⟩, #_, Hu⟩; subst heq
      ihave Hv := Hrestore $$ Hu
      imod (LLBC.Iris.reorg_loanShr_addr hlu (by simpa using hns)) $$ Hha Hloc with ⟨Hloc, #Haddr⟩
      icases hacc' h₀ ℓ w hlook_orig $$ [Hloc Hv Hrest] with
        ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hmw_new⟩, Hshr_new, Hclose_new⟩
      · iframe Hloc Hv Hrest
      iapply LLBC.Iris.LUpd_intro
      iapply HΦ; iright
      iexists ℓ, q_new, a₀, u_pl_new, hv_s_new, h₀, w, Bool.false, .here
      isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hlook_orig, hS_new, hmw_new, rfl⟩
      isplitl []; · iexact Haddr
      isplitl [Hshr_new]; · iexact Hshr_new
      isplitl []; · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
      · iexact Hclose_new
    · cases atLoan with
      | true =>
        obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
        iapply LLBC.Iris.LUpd_intro
        iapply HΦ; iright
        iexists ℓ, q_s, a_r, u_pl, hv_s, h₀, w, Bool.false, .here
        isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hl_loan, hS, hmw, rfl⟩
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []; · iexact Hsha
        · iexact Hclose
      | false =>
        iapply LLBC.Iris.LUpd_intro
        iapply HΦ; iright
        iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step .loanShr)
        isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hl_loan, hS, hmw,
          (congrArg (·.step .loanShr) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []; · dsimp only [stripShrValHole]; iexact Hsha
        · iexact Hclose

theorem ResolvePlaceIn.stripSharedLoans {Ω : LLBCSharp.State} {p : LLBCSharp.Place}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hin : LLBCSharp.ResolvePlaceIn Ω .imm p h) (hlook : Ω.lookup h = some v) :
    ∃ h', LLBCSharp.ResolvePlaceIn Ω .imm p h' ∧ Ω.lookup h' = some v.stripLoans := by
  induction v generalizing h with
  | loanShr ℓ w ih =>
    exact ih (.sharedLoan hin hlook) (by
      change (match Ω.lookup h with | some (.loanShr _ a) => some a | _ => none) = some w
      rw [hlook])
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    exact ⟨h, hin, hlook⟩

theorem ltwp_resolvePlaceInM_cps {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : DataVal} {f fl : FracMap} {P_rest : IProp GF} :
    ∀ {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole},
      LLBCSharp.ResolvePlaceIn Ω k p h →
      ∀ {Φ : PL.Iris.RtVal → IProp GF},
        HasShrLoanAccM γt L S S_sym ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) ∗ OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym ∗ P_rest) →
        Ω (.var p.rootVar) = some v_root →
        env p.rootVar = some bi →
        ⊢@{IProp GF}
          ((LLBC.Iris.RtLoc.block bi) ↦llbc[γt]{dq} v_loc) -∗
          OwnValLoanFrac γt L S ρ f fl v_root v_loc hv_root S_sym -∗
          P_rest -∗
          (∀ a, PlaceFocusM γt L S S_sym ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗
            Φ (.val [.ptr a])) -∗
          LLBC.Iris.LTWP γt (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) s E Φ
  | _, _, .id _, .sub hres, _, hacc, hroot, henv => ltwp_resolvePlaceM_cps hres hacc hroot henv
  | _, _, .abs _ _, .sub hres, _, hacc, hroot, henv => ltwp_resolvePlaceM_cps hres hacc hroot henv
  | _, _, .step h₀ _, hin, _, hacc, hroot, henv => by
    cases hin with
    | sub hres => exact ltwp_resolvePlaceM_cps hres hacc hroot henv
    | @sharedLoan _ _ ℓ w hin' hlook =>
      iintro Hloc Hv Hrest HΦ
      iapply LLBC.Iris.ltwp_LUpd
      iapply (ltwp_resolvePlaceInM_cps hin' hacc hroot henv) $$ Hloc Hv Hrest
      iintro %a₀ Hfocus
      dsimp only [PlaceFocusM]
      icases Hfocus with (⟨⟨%hr, %hns⟩, #Hha, Hloc, Hv, Hrest⟩ |
        ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
          ⟨%hl_loan, %hS, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose⟩)
      · have hlook_orig := hlook
        rw [State.lookup_eq_root_valLookup, hr] at hlook
        simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hroot, Option.bind_some] at hlook
        icases OwnValLoanFrac.lookup_peek hlook hns $$ Hv with ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore⟩
        icases OwnValLoanFrac.peek_loanShr $$ Hu with ⟨%_, %v_in, ⟨%heq, _, _⟩, #_, Hu⟩; subst heq
        ihave Hv := Hrestore $$ Hu
        imod (LLBC.Iris.reorg_loanShr_addr hlu (by simpa using hns)) $$ Hha Hloc with ⟨Hloc, #Haddr⟩
        icases hacc h₀ ℓ w hlook_orig $$ [Hloc Hv Hrest] with
          ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hmw_new⟩, Hshr_new, Hclose_new⟩
        · iframe Hloc Hv Hrest
        iapply LLBC.Iris.LUpd_intro
        iapply HΦ; iright
        iexists ℓ, q_new, a₀, u_pl_new, hv_s_new, h₀, w, Bool.false, .here
        isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hlook_orig, hS_new, hmw_new, rfl⟩
        isplitl []; · iexact Haddr
        isplitl [Hshr_new]; · iexact Hshr_new
        isplitl []; · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
        · iexact Hclose_new
      · cases atLoan with
        | true =>
          obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
          iapply LLBC.Iris.LUpd_intro
          iapply HΦ; iright
          iexists ℓ, q_s, a_r, u_pl, hv_s, h₀, w, Bool.false, .here
          isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hl_loan, hS, hmw, rfl⟩
          isplitl []; · iexact Haddr_s
          isplitl [Hshr_s]; · iexact Hshr_s
          isplitl []; · iexact Hsha
          · iexact Hclose
        | false =>
          iapply LLBC.Iris.LUpd_intro
          iapply HΦ; iright
          iexists ℓ_s, q_s, a_r, u_pl, hv_s, h_loan, w_s, Bool.false, (vh_sub.step .loanShr)
          isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hl_loan, hS, hmw,
            (congrArg (·.step .loanShr) hh_eq).trans (LLBCSharp.Hole.append_step _ _ _).symm⟩
          isplitl []; · iexact Haddr_s
          isplitl [Hshr_s]; · iexact Hshr_s
          isplitl []; · dsimp only [stripShrValHole]; iexact Hsha
          · iexact Hclose

end GeneralPlaceRes

/-! ## Section 11: General `CopyValEnv`, `evalOp_sound`, and `evalArgs_sound` -/

section GeneralEvalOp

private theorem ownPlainVal_hasNoLoanShr {u_llbc : LLBC.Val} {hu : DataVal}
    (hp : OwnPlainVal u_llbc hu) : u_llbc.hasNoLoanShr = Bool.true := by
  induction hp <;> simp_all [LLBC.Val.hasNoLoanShr]

private theorem valMatchesLLBCShr_hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S_sym : SymCtx} {ρ : DataEnv} {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : DataVal}
    (hm : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) : u_pl.hasNoLoanShr = Bool.true :=
  hm.hasNoLoanShr

private theorem shrPlainValTy_to_ownPlainValTy_of_isCopy {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) (hcopy : τ.isCopy = Bool.true) : OwnPlainValTy τ v hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off _ => exact .rawPtr bi off _
  | unsafeCell _ _ _ | adt _ => simp [LLBCSharp.Ty.isCopy] at hcopy
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .pair (ih₀ hcopy.1) (ih₁ hcopy.2)
  | left _ hsz ih =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .left (ih hcopy.1) hsz
  | right _ hsz ih =>
    simp only [LLBCSharp.Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .right (ih hcopy.2) hsz

theorem ValMatchesLLBCShr.copyValEnv {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S_env : EnvStateITree Eff} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {u v_copy : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : DataVal} {ρ' : SemEnv Eff}
    (hcopy : LLBCSharp.CopyValEnvI m S_env u v_copy ρ')
    (hclosed : ∀ σ, u.containsSym σ = Bool.true → ¬ S_env.FreshSym σ)
    (hm : ValMatchesLLBCShr L S S_env.ρ.vars u u_llbc hu S_sym) :
    ∃ v_copy_llbc,
      LLBC.CopyVal u_llbc v_copy_llbc ∧
      LLBC.CopyVal v_copy_llbc v_copy_llbc ∧
      v_copy_llbc.hasNoLoanShr = Bool.true ∧
      ValMatchesLLBCOwn L S ρ'.vars v_copy v_copy_llbc hu S_sym := by
  induction hcopy generalizing u_llbc hu with
  | scalar _ l =>
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨_, .scalar _, .scalar _, rfl, rfl, rfl⟩
  | rawPtr _ bi off _ =>
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨_, .rawPtr bi off, .rawPtr bi off, rfl, rfl, rfl⟩
  | sharedBorrow _ ℓ τ =>
    rcases hm with ⟨u_pl, rfl, hSℓ⟩
    exact ⟨_, .sharedBorrow _, .sharedBorrow _, rfl, u_pl, rfl, hSℓ⟩
  | sharedLoan _ ih =>
    rcases hm with ⟨_, hmw⟩
    exact ih hclosed hmw
  | sumLeft _ ih =>
    rcases hm with ⟨w_llbc, τ₁', hv₀, rfl, hsz, rfl, hmw⟩
    obtain ⟨vc, hc₁, hc₂, hns, hmc⟩ := ih hclosed hmw
    exact ⟨.left vc τ₁', .sumLeft hc₁, .sumLeft hc₂, hns, vc, τ₁', hv₀, rfl, hsz, rfl, hmc⟩
  | sumRight _ ih =>
    rcases hm with ⟨w_llbc, τ₀', hv₀, rfl, hsz, rfl, hmw⟩
    obtain ⟨vc, hc₁, hc₂, hns, hmc⟩ := ih hclosed hmw
    exact ⟨.right vc τ₀', .sumRight hc₁, .sumRight hc₂, hns, vc, τ₀', hv₀, rfl, hsz, rfl, hmc⟩
  | @pair S_e v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ hcopy₀ hcopy₁ hdisj ih₀ ih₁ =>
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    have hc₀ : ∀ σ, v₀.containsSym σ = Bool.true → ¬ S_e.FreshSym σ :=
      fun σ h => hclosed σ (by simp [LLBCSharp.Val.containsSym, h])
    have hc₁ : ∀ σ, v₁.containsSym σ = Bool.true → ¬ (S_e.stepTo S_e.Ω ρ₁).FreshSym σ :=
      fun σ h => hclosed σ (by simp [LLBCSharp.Val.containsSym, h])
    obtain ⟨vc₀, hllbc₀, hself₀, hns₀, hmc₀⟩ := ih₀ hc₀ hm₀
    have hm₁' := ValMatchesLLBCShr.congr_env
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_fresh hcopy₀ (hc₁ σ h)).symm) hm₁
    obtain ⟨vc₁, hllbc₁, hself₁, hns₁, hmc₁⟩ := ih₁ hc₁ hm₁'
    have hmc₀' := ValMatchesLLBCOwn.congr_env (ρ₀ := ρ₁.vars)
      (fun σ h => (CopyValEnvI.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ h)).symm) hmc₀
    exact ⟨.pair vc₀ vc₁, .pair hllbc₀ hllbc₁, .pair hself₀ hself₁,
      by simp [LLBC.Val.hasNoLoanShr, hns₀, hns₁], vc₀, vc₁, h₀, h₁, rfl, rfl, hmc₀', hmc₁⟩
  | @sym S_e σ σ' τ dv _ hfresh hlook_ρ hcopy_ty =>
    rcases hm with ⟨hlook, hp, hsz⟩
    change S_e.ρ.vars.lookup? (.sym σ) = some dv at hlook_ρ
    rw [hlook] at hlook_ρ; cases hlook_ρ
    have hp_own := shrPlainValTy_to_ownPlainValTy_of_isCopy hp hcopy_ty
    exact ⟨u_llbc, hp_own.copy_self hcopy_ty, hp_own.copy_self hcopy_ty, ownPlainVal_hasNoLoanShr hp_own.to_ownPlainVal,
      by simp [SemEnv.setVar], hp_own, hsz⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem shrTokBag_copyValEnv_loanFrac {γt : LLBC.ThreadId} {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S_env : EnvStateITree Eff}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {u v_copy : LLBCSharp.Val} {v_copy_llbc : LLBC.Val} {hu : DataVal} {ρ' : SemEnv Eff}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    (hcopy : LLBCSharp.CopyValEnvI m S_env u v_copy ρ')
    (hm_copy : ValMatchesLLBCOwn L S ρ'.vars v_copy v_copy_llbc hu S_sym)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hbor : ∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      ∃ f_pool' f_res,
        ⌜f_pool'.add f_res = f_pool ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
        shrTokBag γt L S f_pool' ls_pool ∗
        OwnValLoanFrac γt L S ρ'.vars f_res FracMap.empty v_copy v_copy_llbc hu S_sym := by
  induction hcopy generalizing v_copy_llbc hu f_pool with
  | scalar _ | rawPtr _ _ _ =>
    rcases hm_copy with ⟨rfl, rfl⟩
    iintro Hpool; iexists f_pool, FracMap.empty
    isplitl []; · ipureintro; exact ⟨FracMap.add_empty f_pool, fun _ => rfl, fun _ h => h⟩
    iframe Hpool; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | @sym _ _ σ' τ _ _ _ _ _ =>
    rcases hm_copy with ⟨hlook, hp, hsz⟩
    iintro Hpool; iexists f_pool, FracMap.empty
    isplitl []; · ipureintro; exact ⟨FracMap.add_empty f_pool, fun _ => rfl, fun _ h => h⟩
    iframe Hpool; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨hlook, hp, hsz, rfl, rfl⟩
  | sharedBorrow _ ℓ τ =>
    rcases hm_copy with ⟨u_pl, rfl, hSℓ⟩
    have hpos : optFracIsPos (f_pool ℓ) := hbor ℓ (by simp [LLBCSharp.Val.containsBorrowShrRes])
    iintro Hpool
    icases shrTokBag_split_half_pos γt L S hpos hls hcov $$ Hpool with ⟨%q, %hfp, Htok, Hpool'⟩
    dsimp only [optShrTok]
    icases Htok with ⟨%a_pl, %u_pl', %hv_s', %hS', Hshr, #Haddr⟩
    rw [hSℓ] at hS'; cases hS'
    iexists (fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_pool ℓ'), (FracMap.single ℓ q.half.toShrFrac)
    isplitl []
    · ipureintro; refine ⟨?_, fun ℓ' => ?_, fun ℓ' hp => ?_⟩
      · funext ℓ'; by_cases h : ℓ' = ℓ
        · subst h; simp [FracMap.add, FracMap.single, hfp, optQpAdd]
        · simp [FracMap.add, FracMap.single, h]
      · by_cases h : ℓ' = ℓ
        · subst h; simp [hfp]
        · simp [h]
      · by_cases h : ℓ' = ℓ
        · subst h; simp only [beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
        · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact hp
    iframe Hpool'
    dsimp only [OwnValLoanFrac]
    iexists q.half, a_pl, u_pl, hu; iframe Hshr Haddr
    ipureintro; exact ⟨rfl, hSℓ, rfl, rfl, rfl⟩
  | sharedLoan _ ih =>
    exact ih hm_copy hcov (fun ℓ hb => hbor ℓ (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hb))
  | sumLeft _ ih =>
    rcases hm_copy with ⟨vc, τ₁', hv₀, rfl, hsz, rfl, hmc⟩
    iintro Hpool
    icases ih hmc hcov (fun ℓ hb => hbor ℓ (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hb)) $$ Hpool with
      ⟨%f_pool', %f_res, %hp, Hpool', Hv₀⟩
    iexists f_pool', f_res; isplitl []; · ipureintro; exact hp
    iframe Hpool'; dsimp only [OwnValLoanFrac]
    iexists vc, τ₁', hv₀; isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iexact Hv₀
  | sumRight _ ih =>
    rcases hm_copy with ⟨vc, τ₀', hv₀, rfl, hsz, rfl, hmc⟩
    iintro Hpool
    icases ih hmc hcov (fun ℓ hb => hbor ℓ (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hb)) $$ Hpool with
      ⟨%f_pool', %f_res, %hp, Hpool', Hv₀⟩
    iexists f_pool', f_res; isplitl []; · ipureintro; exact hp
    iframe Hpool'; dsimp only [OwnValLoanFrac]
    iexists vc, τ₀', hv₀; isplitl []; · ipureintro; exact ⟨rfl, hsz, rfl⟩
    iexact Hv₀
  | @pair S_e v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ _ hcopy₁ hdisj ih₀ ih₁ =>
    rcases hm_copy with ⟨vc₀, vc₁, hv₀, hv₁, rfl, rfl, hmc₀, hmc₁⟩
    have hmc₀_ρ₁ := ValMatchesLLBCOwn.congr_env
      (fun σ hc => CopyValEnvI.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ hc)) hmc₀
    iintro Hpool
    icases ih₀ hmc₀_ρ₁ hcov (fun ℓ hb => hbor ℓ (by simp [LLBCSharp.Val.containsBorrowShrRes, hb])) $$ Hpool with
      ⟨%f_pool₁, %f_res₀, ⟨%hadd₀, %hsome₀, %hpos₀⟩, Hpool₁, Hv₀⟩
    have hcov₁ : ∀ ℓ, (f_pool₁ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => hcov ℓ (hsome₀ ℓ ▸ hs)
    have hbor₁ : ∀ ℓ, v₁.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool₁ ℓ) :=
      fun ℓ hb => hpos₀ ℓ (hbor ℓ (by simp [LLBCSharp.Val.containsBorrowShrRes, hb]))
    icases ih₁ hmc₁ hcov₁ hbor₁ $$ Hpool₁ with ⟨%f_pool₂, %f_res₁, ⟨%hadd₁, %hsome₁, %hpos₁⟩, Hpool₂, Hv₁⟩
    ihave Hv₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁.vars)
      (fun σ hc => (CopyValEnvI.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ hc)).symm) $$ Hv₀
    iexists f_pool₂, (f_res₀.add f_res₁)
    isplitl []
    · ipureintro; refine ⟨?_, fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ), fun ℓ hp => hpos₁ ℓ (hpos₀ ℓ hp)⟩
      rw [FracMap.add_comm f_res₀ f_res₁, ← FracMap.add_assoc, hadd₁, hadd₀]
    iframe Hpool₂; dsimp only [OwnValLoanFrac]
    iexists vc₀, vc₁, hv₀, hv₁, f_res₀, f_res₁, FracMap.empty, FracMap.empty
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, by simp⟩
    iframe Hv₀' Hv₁

theorem shrTokBag_copyValEnv {γt : LLBC.ThreadId} {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S_env : EnvStateITree Eff}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {u v_copy : LLBCSharp.Val} {v_copy_llbc : LLBC.Val} {hu : DataVal} {ρ' : SemEnv Eff}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    (hcopy : LLBCSharp.CopyValEnvI m S_env u v_copy ρ')
    (hm_copy : ValMatchesLLBCOwn L S ρ'.vars v_copy v_copy_llbc hu S_sym)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hbor : ∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    shrTokBag (GF := GF) γt L S f_pool ls_pool ⊢
      ∃ f_pool' f_res,
        ⌜f_pool'.add f_res = f_pool ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
        shrTokBag γt L S f_pool' ls_pool ∗
        OwnValFrac γt L S ρ'.vars f_res v_copy v_copy_llbc hu S_sym := by
  iintro Hpool
  icases shrTokBag_copyValEnv_loanFrac hcopy hm_copy hls hcov hbor $$ Hpool with
    ⟨%f_pool', %f_res, %hp, Hpool', Hv⟩
  iexists f_pool', f_res; isplitl []; · ipureintro; exact hp
  iframe Hpool'; unfold OwnValFrac; iexists FracMap.empty; iexact Hv

theorem twp_shr_copyShr_load {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {q_s : Qp} {ℓ_s : LLBC.Loan} {a_root a : PL.Addr}
    {u_pl u_llbc v_copy_llbc : LLBC.Val} {u v_copy : LLBCSharp.Val} {hu : DataVal}
    {vh_sub : LLBC.ValHole} {sz : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : u_pl.lookup vh_sub = some u_llbc)
    (hnotShr : vh_sub.insideSharedValue = Bool.false)
    (_hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : ValMatchesLLBCShr L S ρ u u_llbc hu S_sym)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hsz : u_llbc.sizeof = sz) :
    ⊢@{IProp GF}
      (ℓ_s ↦addr a_root) -∗
      LLBC.Iris.HasShrHoleAddr a_root u_pl vh_sub a -∗
      (ℓ_s ↦shr[γt]{q_s} u_pl) -∗
      (∀ vs, ⌜vs.length = sz⌝ -∗
        (ℓ_s ↦shr[γt]{q_s} u_pl) -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        Φ (.val vs)) -∗
      WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  icases LLBC.Iris.shrValCells_lookup_self_acc_at vh_sub hlook hnotShr $$ Hha Hcells with ⟨Hu, Hclose_v⟩
  icases LLBC.Iris.shrValCells_copy_acc hcopy_llbc (valMatchesLLBCShr_hasNoLoanShr hm) $$ Hu with
    ⟨%vs, %hlen, #Hvc, Hsl, Hclose_u⟩
  have hlen_sz : vs.length = sz := hlen.trans hsz
  have hne : vs ≠ [] := by
    intro hnil; rw [hnil, List.length_nil] at hlen; have := u_llbc.sizeof_pos; omega
  iapply (PL.Iris.twp_load hlen_sz hne) $$ Hsl
  iintro Hsl
  ihave Hcells' := Hclose_v $$ (Hclose_u $$ Hsl)
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mpr $$ [Hcells'] with ⟨_, Hshr⟩
  · iframe Htok Hcells'
  iapply HΦ $$ %vs %hlen_sz Hshr Hvc

theorem twp_shr_output_copyShr {γt : LLBC.ThreadId} {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {q_s : Qp} {ℓ_s : LLBC.Loan} {a_root a : PL.Addr}
    {u_pl u_llbc v_copy_llbc : LLBC.Val} {u v_copy : LLBCSharp.Val} {hu : DataVal}
    {vh_sub : LLBC.ValHole}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : u_pl.lookup vh_sub = some u_llbc)
    (hnotShr : vh_sub.insideSharedValue = Bool.false)
    (_hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : ValMatchesLLBCShr L S ρ u u_llbc hu S_sym)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc) :
    ⊢@{IProp GF}
      (ℓ_s ↦addr a_root) -∗
      LLBC.Iris.HasShrHoleAddr a_root u_pl vh_sub a -∗
      (ℓ_s ↦shr[γt]{q_s} u_pl) -∗
      ((ℓ_s ↦shr[γt]{q_s} u_pl) -∗ Φ .unit) -∗
      WP (PL.Iris.Expr.output (.val (.val [.ptr a]))) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr HΦ
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  icases LLBC.Iris.shrValCells_lookup_self_acc_at vh_sub hlook hnotShr $$ Hha Hcells with ⟨Hu, Hclose_v⟩
  icases LLBC.Iris.shrValCells_copy_acc hcopy_llbc (valMatchesLLBCShr_hasNoLoanShr hm) $$ Hu with
    ⟨%vs, %hlen, _, Hsl, Hclose_u⟩
  cases vs with
  | nil =>
    rw [List.length_nil] at hlen; have := u_llbc.sizeof_pos; omega
  | cons c rest =>
    irevert Hsl
    rw [PL.Iris.pointsToSlice_cons]
    iintro ⟨Hc, Hrest⟩
    iapply PL.Iris.twp_output_of_cell $$ Hc
    iintro Hc
    ihave Hu' : LLBC.Iris.shrValCells γt q_s a u_llbc $$ [Hc Hrest Hclose_u]
    · iapply Hclose_u; iframe Hc Hrest
    ihave Hcells' := Hclose_v $$ Hu'
    icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mpr $$ [Hcells'] with ⟨_, Hshr⟩
    · iframe Htok Hcells'
    iapply HΦ $$ Hshr

theorem EvalOp.containsLoanShr_iff {m : LLBCSharp.SymMode} {Ω₀ Ω₁ : LLBCSharp.State}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOp m Ω₀ op v Ω₁) (ℓ : LLBCSharp.Loan) :
    Ω₁.containsLoanShr ℓ ↔ Ω₀.containsLoanShr ℓ := by
  induction h with
  | const _ | copy _ _ => exact Iff.rfl
  | @move _ _ p hole u hr hl hm hu _ =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id_v, vh, v_r, v_r', _, hid, hv_lk, hv_upd, rfl⟩ := stateUpdate_hole_env hnotAbs hl hu
    have hno_u := (canTakeMutBor_props hm).2.1
    have hcs_eq := val_containsLoanShr_update_of_valHasNoLoanShr hno_u rfl hv_lk hv_upd ℓ
    constructor <;> rintro (⟨id', w', hg, hc⟩ | hA)
    · rw [LLBCSharp.State.set_apply] at hg; split at hg
      · rename_i heq; rw [beq_iff_eq] at heq; subst id'; cases hg
        exact Or.inl ⟨id_v, v_r, hid, hcs_eq ▸ hc⟩
      · exact Or.inl ⟨id', w', hg, hc⟩
    · exact Or.inr hA
    · by_cases heq : id' = id_v
      · subst heq; rw [hid] at hg; cases hg
        exact Or.inl ⟨id', v_r', by simp [LLBCSharp.State.set_apply], hcs_eq.symm ▸ hc⟩
      · exact Or.inl ⟨id', w', by simp [LLBCSharp.State.set_apply, heq, hg], hc⟩
    · exact Or.inr hA
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalOp.preserves_sharedLoansBorrowsHaveLoan {m : LLBCSharp.SymMode}
    {Ω₀ Ω₁ : LLBCSharp.State} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOp m Ω₀ op v Ω₁)
    (hall : Ω₀.AllUniqueAbs) (huniq : Ω₀.UniqueLoanShr) (hclean : Ω₀.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan Ω₀) :
    State.SharedLoansBorrowsHaveLoan Ω₁ := by
  obtain ⟨_, _, hf⟩ := h.preserves_loanShr hall huniq hclean
  intro ℓ_s w_s ℓ hfind hb
  rw [EvalOp.containsLoanShr_iff h ℓ]
  exact hshr_bor ℓ_s w_s ℓ ((hf ℓ_s).symm.trans hfind) hb

theorem ResolvePlace.root_isBot_false {Ω : LLBCSharp.State} :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole} {u v_root : LLBCSharp.Val},
      LLBCSharp.ResolvePlace Ω k p h → Ω.lookup h = some u →
      u.stripLoans.isBot = Bool.false → Ω (.var p.rootVar) = some v_root →
      v_root.isBot = Bool.false
  | .var x _, _, _, u, _, hres, hl, hnb, hroot => by
    cases hres; dsimp only [LLBCSharp.Place.rootVar] at hroot
    change Ω.get? (.var x) = some u at hl; rw [hroot] at hl; cases hl
    cases u <;> simp_all [LLBCSharp.Val.stripLoans, LLBCSharp.Val.isBot]
  | .proj q .fst, _, _, _, _, .projPairFst hp hlq, _, _, hroot => by
    obtain ⟨h₀, hrq, hst⟩ := exists_resolvePlace_stripLoans_of_in hp
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hrq
    exact ResolvePlace.root_isBot_false hrq hlu₀ (by rw [← hst _ _ hlq hlu₀]; rfl) hroot
  | .proj q .snd, _, _, _, _, .projPairSnd hp hlq _, _, _, hroot => by
    obtain ⟨h₀, hrq, hst⟩ := exists_resolvePlace_stripLoans_of_in hp
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hrq
    exact ResolvePlace.root_isBot_false hrq hlu₀ (by rw [← hst _ _ hlq hlu₀]; rfl) hroot
  | .proj q .left, _, _, _, _, .projSumLeft hp hlq, _, _, hroot => by
    obtain ⟨h₀, hrq, hst⟩ := exists_resolvePlace_stripLoans_of_in hp
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hrq
    exact ResolvePlace.root_isBot_false hrq hlu₀ (by rw [← hst _ _ hlq hlu₀]; rfl) hroot
  | .proj q .right, _, _, _, _, .projSumRight hp hlq, _, _, hroot => by
    obtain ⟨h₀, hrq, hst⟩ := exists_resolvePlace_stripLoans_of_in hp
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hrq
    exact ResolvePlace.root_isBot_false hrq hlu₀ (by rw [← hst _ _ hlq hlu₀]; rfl) hroot
  | .deref q, _, _, _, _, .derefMutBorrow _ hp hlq, _, _, hroot => by
    obtain ⟨h₀, hrq, hst⟩ := exists_resolvePlace_stripLoans_of_in hp
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hrq
    exact ResolvePlace.root_isBot_false hrq hlu₀ (by rw [← hst _ _ hlq hlu₀]; rfl) hroot
  | .deref q, _, _, _, _, .derefSharedBorrow hp hlq _, _, _, hroot => by
    obtain ⟨h₀, hrq, hst⟩ := exists_resolvePlace_stripLoans_of_in hp
    obtain ⟨u₀, hlu₀⟩ := ResolvePlace.lookup_isSome hrq
    exact ResolvePlace.root_isBot_false hrq hlu₀ (by rw [← hst _ _ hlq hlu₀]; rfl) hroot

private theorem val_countLoanShr_le_of_lookup {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → u.countLoanShr ℓ ≤ v.countLoanShr ℓ
  | .here, _, _, hl => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; omega
  | .step vh δ, v, u, hl => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> split at hl <;> try contradiction
    · rename_i u₀ v₁ hp; cases hl
      have := val_countLoanShr_le_of_lookup (ℓ := ℓ) hp; simp only [LLBCSharp.Val.countLoanShr] at this; omega
    · rename_i v₀ u₁ hp; cases hl
      have := val_countLoanShr_le_of_lookup (ℓ := ℓ) hp; simp only [LLBCSharp.Val.countLoanShr] at this; omega
    · rename_i u₀ _ hp; cases hl
      simpa [LLBCSharp.Val.countLoanShr] using val_countLoanShr_le_of_lookup (ℓ := ℓ) hp
    · rename_i u₀ _ hp; cases hl
      simpa [LLBCSharp.Val.countLoanShr] using val_countLoanShr_le_of_lookup (ℓ := ℓ) hp
    · rename_i _ u₀ hp; cases hl
      simpa [LLBCSharp.Val.countLoanShr] using val_countLoanShr_le_of_lookup (ℓ := ℓ) hp
    · rename_i ℓ' u₀ hp; cases hl
      have := val_countLoanShr_le_of_lookup (ℓ := ℓ) hp
      simp only [LLBCSharp.Val.countLoanShr] at this; split at this <;> omega

private theorem list_elem_le_sum : ∀ {xs : List Nat} {n : Nat}, n ∈ xs → n ≤ xs.sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ hm => by have := list_elem_le_sum hm; simp; omega

theorem lookup_countLoanShr_le_one {Ω : LLBCSharp.State} (huniq : Ω.UniqueLoanShr)
    {h : LLBCSharp.Hole} {u : LLBCSharp.Val} (hlook : Ω.lookup h = some u)
    (ℓ : LLBCSharp.Loan) : u.countLoanShr ℓ ≤ 1 := by
  rw [State.lookup_eq_root_valLookup] at hlook
  cases hr : h.root with
  | id id =>
    simp only [hr, LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hlook
    cases hid : Ω id with
    | none => rw [hid] at hlook; cases hlook
    | some v_r =>
      rw [hid, Option.bind_some] at hlook
      exact Nat.le_trans (val_countLoanShr_le_of_lookup hlook) ((huniq ℓ).1 id v_r hid)
  | abs absId idx =>
    simp only [hr, LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hlook; cases hlook
    | some A =>
      rw [hfind] at hlook; dsimp only at hlook
      cases hget : A.vals[idx]? with
      | none => rw [hget] at hlook; cases hlook
      | some v_r =>
        rw [hget, Option.bind_some] at hlook
        have h1 := val_countLoanShr_le_of_lookup (ℓ := ℓ) hlook
        have h2 : v_r.countLoanShr ℓ ≤ (A.vals.map (LLBCSharp.Val.countLoanShr ℓ)).sum :=
          list_elem_le_sum (List.mem_map_of_mem (List.mem_of_getElem? hget))
        have h3 : (A.vals.map (LLBCSharp.Val.countLoanShr ℓ)).sum ≤
            (Ω.abs.map (fun B => (B.vals.map (LLBCSharp.Val.countLoanShr ℓ)).sum)).sum :=
          list_elem_le_sum (List.mem_map_of_mem (List.mem_of_find?_eq_some hfind))
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (huniq ℓ).2.2.1))

theorem EvalOpEnv.sizeof_eq_compileOperand {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S S' : LLBCSharp.EnvStateITree Eff}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnvI m S op v S') :
    v.sizeof = (PL.compileOperand (ofSymbolicOperand op)).sizeof := by
  induction h with
  | const _ => rfl
  | @move _ _ p _ _ _ _ _ _ hsz =>
    change _ = (ofSymbolicPlace p).ty.sizeof
    rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]; exact hsz
  | @copy _ p _ _ _ hrd hcopy =>
    cases hrd with | mk _ _ hsz =>
    change _ = (ofSymbolicPlace p).ty.sizeof
    rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
    exact hcopy.toCopyVal.sizeof_eq.trans hsz
  | sumLeft _ ih =>
    change 1 + max _ _ = 1 + max (PL.compileOperand (ofSymbolicOperand _)).sizeof (ofSymbolicTy _).sizeof
    rw [ih, toLLBCTy_ofSymbolicTy]
  | sumRight _ ih =>
    change 1 + max _ _ = 1 + max (PL.compileOperand (ofSymbolicOperand _)).sizeof (ofSymbolicTy _).sizeof
    rw [ih, toLLBCTy_ofSymbolicTy, Nat.max_comm]
  | pair _ _ _ ih₀ ih₁ =>
    change _ + _ = (PL.compileOperand (ofSymbolicOperand _)).sizeof +
      (PL.compileOperand (ofSymbolicOperand _)).sizeof
    rw [ih₀, ih₁]

theorem ResolvePlace.rootVar_lookup_isSome {Ω : LLBCSharp.State} :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole},
      LLBCSharp.ResolvePlace Ω k p h → ∃ v_root, Ω (.var p.rootVar) = some v_root
  | .var x _, _, _, .base hdom => Option.isSome_iff_exists.mp hdom
  | .proj q .fst, _, _, .projPairFst hp _ => by
    obtain ⟨_, hrq, _⟩ := exists_resolvePlace_stripLoans_of_in hp
    exact ResolvePlace.rootVar_lookup_isSome (p := q) hrq
  | .proj q .snd, _, _, .projPairSnd hp _ _ => by
    obtain ⟨_, hrq, _⟩ := exists_resolvePlace_stripLoans_of_in hp
    exact ResolvePlace.rootVar_lookup_isSome (p := q) hrq
  | .proj q .left, _, _, .projSumLeft hp _ => by
    obtain ⟨_, hrq, _⟩ := exists_resolvePlace_stripLoans_of_in hp
    exact ResolvePlace.rootVar_lookup_isSome (p := q) hrq
  | .proj q .right, _, _, .projSumRight hp _ => by
    obtain ⟨_, hrq, _⟩ := exists_resolvePlace_stripLoans_of_in hp
    exact ResolvePlace.rootVar_lookup_isSome (p := q) hrq
  | .deref q, _, _, .derefMutBorrow _ hp _ => by
    obtain ⟨_, hrq, _⟩ := exists_resolvePlace_stripLoans_of_in hp
    exact ResolvePlace.rootVar_lookup_isSome (p := q) hrq
  | .deref q, _, _, .derefSharedBorrow hp _ _ => by
    obtain ⟨_, hrq, _⟩ := exists_resolvePlace_stripLoans_of_in hp
    exact ResolvePlace.rootVar_lookup_isSome (p := q) hrq

theorem val_containsBorrowShrRes_of_lookup {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → u.containsBorrowShrRes ℓ = Bool.true → v.containsBorrowShrRes ℓ = Bool.true
  | .here, _, _, hl, hb => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hb
  | .step vh δ, v, u, hl, hb => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> split at hl <;> try contradiction
    · rename_i _ _ hp; cases hl; exact val_containsBorrowShrRes_of_lookup hp (by simp [LLBCSharp.Val.containsBorrowShrRes, hb])
    · rename_i _ _ hp; cases hl; exact val_containsBorrowShrRes_of_lookup hp (by simp [LLBCSharp.Val.containsBorrowShrRes, hb])
    · rename_i _ _ hp; cases hl; exact val_containsBorrowShrRes_of_lookup hp (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hb)
    · rename_i _ _ hp; cases hl; exact val_containsBorrowShrRes_of_lookup hp (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hb)
    · rename_i _ _ hp; cases hl; exact val_containsBorrowShrRes_of_lookup hp (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hb)
    · rename_i _ _ hp; cases hl; exact val_containsBorrowShrRes_of_lookup hp (by simpa [LLBCSharp.Val.containsBorrowShrRes] using hb)

end GeneralEvalOp

/-! ## Section 13: General primitive statement soundness (shared loans allowed) -/

section GeneralStmtSound

theorem ValMatchesLLBCShr.copyVal_llbc {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {u v_copy : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : DataVal}
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy) (hm : ValMatchesLLBCShr L S ρ u u_llbc hu S_sym) :
    ∃ v_copy_llbc, LLBC.CopyVal u_llbc v_copy_llbc := by
  induction hcopy generalizing u_llbc hu with
  | scalar l => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .scalar _⟩
  | rawPtr bi off _ => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .rawPtr bi off⟩
  | sharedBorrow ℓ τ => rcases hm with ⟨u_s, rfl, _⟩; exact ⟨_, .sharedBorrow _⟩
  | sharedLoan _ ih => exact ih hm.2
  | sumLeft _ ih =>
    rcases hm with ⟨w_llbc, τ₁', hv₀, rfl, _, rfl, hmw⟩
    obtain ⟨vc, hc⟩ := ih hmw; exact ⟨_, .sumLeft hc⟩
  | sumRight _ ih =>
    rcases hm with ⟨w_llbc, τ₀', hv₀, rfl, _, rfl, hmw⟩
    obtain ⟨vc, hc⟩ := ih hmw; exact ⟨_, .sumRight hc⟩
  | pair _ _ _ ih₀ ih₁ =>
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    obtain ⟨vc₀, hc₀⟩ := ih₀ hm₀; obtain ⟨vc₁, hc₁⟩ := ih₁ hm₁
    exact ⟨_, .pair hc₀ hc₁⟩
  | sym _ _ hcopy_ty =>
    rcases hm with ⟨_, hp, _⟩
    exact ⟨u_llbc, (shrPlainValTy_to_ownPlainValTy_of_isCopy hp hcopy_ty).copy_self hcopy_ty⟩

/-- Root-variable facts exposed by `ltwp_readPlace_focus_cps` (for ITree `translatePlaceITree`). -/
def ReadRootFacts (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (ρ : DataEnv)
    (Ω : LLBCSharp.State) (x : LLBCSharp.Var) : Prop :=
  ∃ v_root u_root hv_root, Ω (.var x) = some v_root ∧
    (v_root.isBot = Bool.false → ρ.lookup? (.prog x) = some hv_root) ∧
    ValMatchesLLBCOwn L S ρ v_root u_root hv_root S_sym ∧
    (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ v_shr u_pl hv_s S_sym)

end GeneralStmtSound

/-! ## GeneralAssign (merged from helper scratch file) -/

section GeneralAssign

theorem evalOpEnv_valHasNoLoanShr_ag {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnvI m S₀ op v S₁) :
    valHasNoLoanShr v = true := by
  induction h with
  | move _ _ hm _ _ => exact (canTakeMutBor_props hm).2.1
  | copy _ hc => exact copyValEnv_valHasNoLoanShr hc
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => simpa [valHasNoLoanShr] using ih
  | pair _ _ _ ih₀ ih₁ => simp [valHasNoLoanShr, ih₀, ih₁]

theorem evalRvalEnv_valHasNoLoanShr_ag {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁) :
    valHasNoLoanShr v = true := by
  cases h with
  | op h => exact evalOpEnv_valHasNoLoanShr_ag h
  | mutBorrow _ _ hc _ _ _ _ => exact (canTakeMutBor_props hc).2.1
  | _ => rfl

theorem evalRvalEnv_lookup?_eq_of_ne_sym_ag {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁) {y : VarKey} (hy : ∀ σ, y ≠ .sym σ) :
    S₁.ρ.getVar y = S₀.ρ.getVar y := by
  cases h with
  | op h | unOpNeg h | unOpNot h => exact EvalOpEnvI.lookup?_eq_of_ne_sym h hy
  | mutBorrow | sharedBorrow | reservedBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact (EvalOpEnvI.lookup?_eq_of_ne_sym h₁ hy).trans (EvalOpEnvI.lookup?_eq_of_ne_sym h₀ hy)
  | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    rw [SemEnv.getVar_setVar, ite_eq_right (fun heq => absurd heq (hy _))]
    exact EvalOpEnvI.lookup?_eq_of_ne_sym h hy
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo]
    rw [SemEnv.getVar_setVar, ite_eq_right (fun heq => absurd heq (hy _))]
    exact (EvalOpEnvI.lookup?_eq_of_ne_sym h₁ hy).trans (EvalOpEnvI.lookup?_eq_of_ne_sym h₀ hy)

theorem evalRvalEnv_getBack_eq_ag {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁) (a : LLBCSharp.AbsId) :
    S₁.ρ.getBack a = S₀.ρ.getBack a := by
  cases h with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    exact EvalOpEnvI.getBack_eq h a
  | mutBorrow | sharedBorrow | reservedBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    exact (EvalOpEnvI.getBack_eq h₁ a).trans (EvalOpEnvI.getBack_eq h₀ a)

theorem evalRvalEnv_lookup?_symVar_eq_of_containsSym_ag {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁) {σ : LLBCSharp.SymId} (hc : S₁.Ω.containsSym σ) :
    S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ) := by
  cases h with
  | op h | unOpNeg h | unOpNot h =>
    exact EvalOpEnvI.lookup?_symVar_eq_of_containsSym h (EvalOpEnvI.containsSym_mono_rev h hc)
  | mutBorrow | sharedBorrow | reservedBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    have hc₁ := EvalOpEnvI.containsSym_mono_rev h₁ hc
    have hc₀ := EvalOpEnvI.containsSym_mono_rev h₀ hc₁
    exact (EvalOpEnvI.lookup?_symVar_eq_of_containsSym h₁ hc₁).trans
      (EvalOpEnvI.lookup?_symVar_eq_of_containsSym h₀ hc₀)
  | unOpNegSym _ h hfr | unOpNotSym _ h hfr =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo] at hc ⊢
    rw [SemEnv.getVar_setVar]
    split
    · exfalso; rename_i heq; cases heq; exact hfr hc
    · exact EvalOpEnvI.lookup?_symVar_eq_of_containsSym h (EvalOpEnvI.containsSym_mono_rev h hc)
  | binOpArithSym _ _ h₀ h₁ _ _ _ hfr _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ hfr _ _ =>
    dsimp only [LLBCSharp.EnvStateITree.stepTo] at hc ⊢
    rw [SemEnv.getVar_setVar]
    split
    · exfalso; rename_i heq; cases heq; exact hfr hc
    · have hc₁ := EvalOpEnvI.containsSym_mono_rev h₁ hc
      have hc₀ := EvalOpEnvI.containsSym_mono_rev h₀ hc₁
      exact (EvalOpEnvI.lookup?_symVar_eq_of_containsSym h₁ hc₁).trans
        (EvalOpEnvI.lookup?_symVar_eq_of_containsSym h₀ hc₀)

theorem evalRvalEnv_envStepRel_ag {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁) :
    EnvStepRel S₀.Ω S₁.Ω := by
  cases h with
  | op h | unOpNeg h | unOpNot h => exact (EvalOpEnvI.envStepRel_and_abs h).1
  | unOpNegSym _ h _ | unOpNotSym _ h _ => exact (EvalOpEnvI.envStepRel_and_abs h).1
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact EnvStepRel.trans (EvalOpEnvI.envStepRel_and_abs h₀).1 (EvalOpEnvI.envStepRel_and_abs h₁).1
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    exact EnvStepRel.trans (EvalOpEnvI.envStepRel_and_abs h₀).1 (EvalOpEnvI.envStepRel_and_abs h₁).1
  | mutBorrow hr hl _ _ hu hsz _ =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    exact EnvStepRel.of_update_not_insideAbs hnotAbs hl hu (.mkLoanMut hsz)
  | @sharedBorrow Ω' p h v₀ v' ℓ _ hl _ hloan hu huniq =>
    have hrel : ValUpdateStepRel v₀ v' := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact .refl _
      · exact .mkLoanShr _ _
    cases hin : h.insideAbs with
    | false => exact EnvStepRel.of_update_not_insideAbs hin hl hu hrel
    | true =>
      have henv := ((state_update_hole_balance (LLBCSharp.valHoleAdditive_countLoanShr ℓ) hl hu huniq).2 hin).1
      intro id w₁ h₁
      refine ⟨w₁, ?_, .refl _⟩
      have hg : Ω'.get? id = S₀.Ω.get? id := by simp [LLBCSharp.State.get?, henv]
      change S₀.Ω.get? id = some w₁; rw [← hg]; exact h₁
  | reservedBorrow hr hl _ hloan hu =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    refine EnvStepRel.of_update_not_insideAbs hnotAbs hl hu ?_
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact .refl _
    · exact .mkLoanShr _ _

theorem evalRvalEnv_rho_eq_of_not_binds_ag {Eff : LeanDev.ITree.Effect} {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnvI m S₀ rv v S₁)
    (hb : assignBindsSyms rv = false) : S₁.ρ = S₀.ρ := by
  cases h with
  | mutBorrow | sharedBorrow | reservedBorrow => rfl
  | _ => cases hb

/-! ## Part B: shared-loan bookkeeping when moving `v_p` out of the root into `.unnamed u` -/

private def fLoanShr_ag (ℓ : LLBCSharp.Loan) : LLBCSharp.Val → Nat
  | .loanShr ℓ' _ => if ℓ == ℓ' then 1 else 0
  | _ => 0

private theorem countLoanShr_eq_treeSum_ag (ℓ : LLBCSharp.Loan) (v : LLBCSharp.Val) :
    v.countLoanShr ℓ = v.treeSum (fLoanShr_ag ℓ) := by
  induction v <;> simp_all [LLBCSharp.Val.countLoanShr, LLBCSharp.Val.treeSum, fLoanShr_ag]

theorem val_countLoanShr_update_add_ag {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val}
    (hl : v.lookup vh = some u) (hupd : v.update vh w = some v') (ℓ : LLBCSharp.Loan) :
    v'.countLoanShr ℓ + u.countLoanShr ℓ = v.countLoanShr ℓ + w.countLoanShr ℓ := by
  simp only [countLoanShr_eq_treeSum_ag]; exact LLBCSharp.Val.treeSum_update_add _ hl hupd

theorem countLoanShr_zero_of_valHasNoLoanShr_ag {w : LLBCSharp.Val} (hw : valHasNoLoanShr w = true)
    (ℓ : LLBCSharp.Loan) : w.countLoanShr ℓ = 0 :=
  LLBCSharp.Val.countLoanShr_eq_zero_of_containsLoanShr_false
    (val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ hw)

theorem containsLoanShr_eq_of_count_ag {a b c : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hbal : a.countLoanShr ℓ + b.countLoanShr ℓ = c.countLoanShr ℓ) :
    (a.containsLoanShr ℓ || b.containsLoanShr ℓ) = c.containsLoanShr ℓ := by
  have e1 := @LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos a ℓ
  have e2 := @LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos b ℓ
  have e3 := @LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos c ℓ
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, e1, e2, e3]
  constructor
  · rintro (h | h) <;> omega
  · intro h; by_cases h' : 1 ≤ a.countLoanShr ℓ
    · exact Or.inl h'
    · exact Or.inr (by omega)

theorem val_findSharedLoan?_update_of_eq_at_ag (ℓ : LLBCSharp.Loan) :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      vh.insideSharedValue = false →
      v.lookup vh = some u → v.update vh w = some v' →
      w.findSharedLoan? ℓ = u.findSharedLoan? ℓ →
      v'.findSharedLoan? ℓ = v.findSharedLoan? ℓ
  | .here, v, u, w, v', _, hl, hupd, heq => by
    simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd
    subst hl; subst hupd; exact heq
  | .step vh δ, v, u, w, v', hnotShr, hl, hupd, heq => by
    have hnotShr₀ : vh.insideSharedValue = false := by
      cases δ <;> simp only [LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared,
        Bool.true_or, Bool.false_or] at hnotShr ⊢
      all_goals first | exact hnotShr | cases hnotShr
    cases δ
    · simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_of_eq_at_ag ℓ hnotShr₀ hm hupd (by
          change (_ <|> _) = (_ <|> _); rw [heq])
    · simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_of_eq_at_ag ℓ hnotShr₀ hm hupd (by
          change (_ <|> _) = (_ <|> _); rw [heq])
    all_goals first
      | (simp only [LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared, Bool.true_or] at hnotShr
         cases hnotShr)
      | (simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
         cases hm : v.lookup vh with
         | none => rw [hm] at hl; cases hl
         | some p =>
           rw [hm] at hl hupd; cases p <;> try cases hl
           dsimp only at hupd
           exact val_findSharedLoan?_update_of_eq_at_ag ℓ hnotShr₀ hm hupd heq)

theorem state_get?_move_ag {Ω : LLBCSharp.State} {x : LLBCSharp.Var} {u : LLBCSharp.Unnamed}
    {w w_u : LLBCSharp.Val} {id : LLBCSharp.Ident} {z : LLBCSharp.Val}
    (hg : ((Ω.set (.var x) w).set (.unnamed u) w_u).get? id = some z) :
    (id = .unnamed u ∧ z = w_u) ∨ (id = .var x ∧ z = w) ∨
      (id ≠ .unnamed u ∧ id ≠ .var x ∧ Ω.get? id = some z) := by
  by_cases h1 : id = .unnamed u
  · subst h1; rw [LLBCSharp.State.set_self] at hg; cases hg; exact .inl ⟨rfl, rfl⟩
  · rw [LLBCSharp.State.set_ne _ _ h1] at hg
    by_cases h2 : id = .var x
    · subst h2; rw [LLBCSharp.State.set_self] at hg; cases hg; exact .inr (.inl ⟨rfl, rfl⟩)
    · rw [LLBCSharp.State.set_ne _ _ h2] at hg; exact .inr (.inr ⟨h1, h2, hg⟩)

theorem state_get?_move_of_ne_ag {Ω : LLBCSharp.State} {x : LLBCSharp.Var} {u : LLBCSharp.Unnamed}
    {w w_u : LLBCSharp.Val} {id : LLBCSharp.Ident} (h1 : id ≠ .unnamed u) (h2 : id ≠ .var x) :
    ((Ω.set (.var x) w).set (.unnamed u) w_u).get? id = Ω.get? id := by
  rw [LLBCSharp.State.set_ne _ _ h1, LLBCSharp.State.set_ne _ _ h2]

theorem findSharedLoanVal?_move_ag {Ω : LLBCSharp.State} {x : LLBCSharp.Var} {u : LLBCSharp.Unnamed}
    {v_root w_root v_p : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hroot : Ω.get? (.var x) = some v_root) (hu : Ω.get? (.unnamed u) = none)
    (hbal : w_root.countLoanShr ℓ + v_p.countLoanShr ℓ = v_root.countLoanShr ℓ)
    (hamo : LLBCSharp.AtMostOneOf (LLBCSharp.Val.countLoanShr ℓ) Ω)
    (hamo' : LLBCSharp.AtMostOneOf (LLBCSharp.Val.countLoanShr ℓ)
      ((Ω.set (.var x) w_root).set (.unnamed u) v_p))
    (hfind_p : ∀ w₁, v_p.findSharedLoan? ℓ = some w₁ → Ω.findSharedLoanVal? ℓ = some w₁)
    (hfind_w : v_p.countLoanShr ℓ = 0 → w_root.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ) :
    ((Ω.set (.var x) w_root).set (.unnamed u) v_p).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hg_u : ((Ω.set (.var x) w_root).set (.unnamed u) v_p).get? (.unnamed u) = some v_p :=
    LLBCSharp.State.set_self _ _ _
  have hg_x : ((Ω.set (.var x) w_root).set (.unnamed u) v_p).get? (.var x) = some w_root := by
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h), LLBCSharp.State.set_self]
  have hroot_some : 1 ≤ v_root.countLoanShr ℓ → ∃ w₀, Ω.findSharedLoanVal? ℓ = some w₀ := fun hpos => by
    cases hf : v_root.findSharedLoan? ℓ with
    | none => rw [LLBCSharp.Val.findSharedLoan?_eq_none_iff] at hf; omega
    | some w₀ => exact ⟨w₀, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inl ⟨_, _, hroot, hf⟩)⟩
  cases hΩ : Ω.findSharedLoanVal? ℓ with
  | none =>
    cases hf : ((Ω.set (.var x) w_root).set (.unnamed u) v_p).findSharedLoanVal? ℓ with
    | none => rfl
    | some w =>
      exfalso
      rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff hamo').mp hf with ⟨id, z, hz, hzf⟩ | ⟨A, hA, z, hzm, hzf⟩
      · have hpos := LLBCSharp.Val.countLoanShr_pos_of_findSharedLoan? hzf
        rcases state_get?_move_ag hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hz'⟩
        · obtain ⟨w₀, h⟩ := hroot_some (by omega); rw [hΩ] at h; cases h
        · obtain ⟨w₀, h⟩ := hroot_some (by omega); rw [hΩ] at h; cases h
        · have := (LLBCSharp.State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inl ⟨id, z, hz', hzf⟩)
          rw [hΩ] at this; cases this
      · have := (LLBCSharp.State.findSharedLoanVal?_eq_some_iff hamo).mpr (.inr ⟨A, hA, z, hzm, hzf⟩)
        rw [hΩ] at this; cases this
  | some w₀ =>
    apply (LLBCSharp.State.findSharedLoanVal?_eq_some_iff hamo').mpr
    rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff hamo).mp hΩ with ⟨id, z, hz, hzf⟩ | hA
    · by_cases h1 : id = .unnamed u
      · subst h1; rw [hu] at hz; cases hz
      by_cases h2 : id = .var x
      · subst h2; rw [hroot] at hz; cases hz
        by_cases hp : v_p.countLoanShr ℓ = 0
        · exact .inl ⟨_, _, hg_x, (hfind_w hp).trans hzf⟩
        · cases hf : v_p.findSharedLoan? ℓ with
          | none => rw [LLBCSharp.Val.findSharedLoan?_eq_none_iff] at hf; exact absurd hf hp
          | some w₁ =>
            have := hfind_p w₁ hf; rw [hΩ] at this; cases this
            exact .inl ⟨_, _, hg_u, hf⟩
      · exact .inl ⟨id, z, (state_get?_move_of_ne_ag h1 h2).trans hz, hzf⟩
    · exact .inr hA

/-! ## Part C: moving the overwritten subvalue of a root variable into a fresh `.unnamed u` -/

private instance fracMapAddAssoc_ag : Std.Associative (α := FracMap) FracMap.add := ⟨FracMap.add_assoc⟩
private instance fracMapAddComm_ag : Std.Commutative (α := FracMap) FracMap.add := ⟨FracMap.add_comm⟩

theorem foldEnvFrac_move_ag {Ω : LLBCSharp.State} {x : LLBCSharp.Var} {u : LLBCSharp.Unnamed}
    {v_root w w_u : LLBCSharp.Val} {fracsEnv : LLBCSharp.Ident → FracMap}
    {f_w f_u f_held f_pool : FracMap}
    (hroot : Ω.get? (.var x) = some v_root) (hu_none : Ω.get? (.unnamed u) = none)
    (hf_eq : f_w.add f_u = f_held.add (fracsEnv (.var x))) (tail : FracMap) :
    FracMap.empty.add (f_pool.add ((foldEnvFrac ((Ω.set (.var x) w).set (.unnamed u) w_u).env
      (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id')).add tail)) =
    f_held.add (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add tail)) := by
  have hnone : Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env (.var x) w) (.unnamed u) = none := by
    change (Ω.set (.var x) w).get? (.unnamed u) = none
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h)]; exact hu_none
  rw [show ((Ω.set (.var x) w).set (.unnamed u) w_u).env = Iris.Std.PartialMap.insert (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env (.var x) w) (.unnamed u) w_u from rfl,
    foldEnvFrac_insert _ hnone]
  have hcongr : foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env (.var x) w)
      (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id') =
      foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env (.var x) w)
      (fun id' => if id' == .var x then f_w else fracsEnv id') := by
    apply foldEnvFrac_congr
    intro id' v' hg'
    have hne : id' ≠ .unnamed u := fun heq => by rw [heq, hnone] at hg'; cases hg'
    simp [hne]
  rw [hcongr, foldEnvFrac_set_of_some fracsEnv f_w hroot, foldEnvFrac_delete (env := Ω.env) fracsEnv hroot]
  simp only [beq_self_eq_true, ↓reduceIte, FracMap.empty_add]
  calc f_pool.add ((f_u.add (f_w.add (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) fracsEnv))).add tail)
      = (f_w.add f_u).add (f_pool.add ((foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) fracsEnv).add tail)) := by ac_rfl
    _ = (f_held.add (fracsEnv (.var x))).add (f_pool.add ((foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) fracsEnv).add tail)) := by rw [hf_eq]
    _ = _ := by ac_rfl

theorem foldEnvFrac_move0_ag {Ω : LLBCSharp.State} {x : LLBCSharp.Var} {u : LLBCSharp.Unnamed}
    {v_root w w_u : LLBCSharp.Val} {fracsEnv : LLBCSharp.Ident → FracMap}
    {f_w f_u f_held f_pool : FracMap}
    (hroot : Ω.get? (.var x) = some v_root) (hu_none : Ω.get? (.unnamed u) = none)
    (hf_eq : f_w.add f_u = f_held.add (fracsEnv (.var x))) :
    FracMap.empty.add (f_pool.add (foldEnvFrac ((Ω.set (.var x) w).set (.unnamed u) w_u).env
      (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id'))) =
    f_held.add (f_pool.add (foldEnvFrac Ω.env fracsEnv)) := by
  have h := foldEnvFrac_move_ag (w := w) (w_u := w_u) (f_pool := f_pool) hroot hu_none hf_eq FracMap.empty
  simp only [FracMap.add_empty] at h; exact h

/-! ## Part D: ITree translation and final-environment facts (abstracted over the rvalue step) -/

theorem assign_translate_upd_ag {Eff : LeanDev.ITree.Effect}
    {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {S₀ S₁ : LLBCSharp.EnvStateITree Eff} {rv : LLBCSharp.Rval}
    {v v_root : LLBCSharp.Val} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {u_root : LLBC.Val} {hv_root hv_rv : DataVal} {ρ_pre : SemEnv Eff}
    (hm_root : ValMatchesLLBCOwn L' S S₁.ρ.vars v_root u_root hv_root S_sym)
    (hrel : EnvStepRel S₀.Ω S₁.Ω)
    (hρ_ne : ∀ y : VarKey, (∀ σ, y ≠ .sym σ) → S₁.ρ.getVar y = S₀.ρ.getVar y)
    (hρ_sym : ∀ σ, S₁.Ω.containsSym σ → S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ))
    (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hρ_r : S₁.ρ.getVar (.prog p.rootVar) = some hv_root)
    (hpre_prog : ρ_pre.getVar (.prog p.rootVar) = S₀.ρ.getVar (.prog p.rootVar))
    (hpre_sym : ∀ σ, ρ_pre.getVar (.sym σ) = S₀.ρ.getVar (.sym σ))
    (hbind : assignBindsSyms rv = true →
      (∀ σ, σ ∈ v.allSyms → (SemEnv.bindValSyms v hv_rv ρ_pre).getVar (.sym σ) = S₁.ρ.getVar (.sym σ)) ∧
      (∀ y : VarKey, (∀ σ, σ ∈ v.allSyms → y ≠ .sym σ) →
        (SemEnv.bindValSyms v hv_rv ρ_pre).getVar y = ρ_pre.getVar y)) :
    ∃ hv_upd, dataValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd ∧
      translatePlaceUpdateITree S₀.Ω p (fun _ => .ret hv_rv)
        (assignSymEnv rv v hv_rv ρ_pre) = LeanDev.ITree.ITree.ret hv_upd := by
  let ρ_sym := assignSymEnv rv v hv_rv ρ_pre
  have hρ_sym_prog : ρ_sym.getVar (.prog p.rootVar) = some hv_root := by
    rw [getVar_assignSymEnv_prog, hpre_prog, ← hρ_ne _ (fun _ he => by cases he)]; exact hρ_r
  have hρ_sym_sym : ∀ σ, S₁.Ω.containsSym σ → ρ_sym.getVar (.sym σ) = S₁.ρ.vars.lookup? (.sym σ) := by
    intro σ hS₁
    cases hrv : assignBindsSyms rv with
    | false =>
      simp only [ρ_sym, assignSymEnv, hrv, Bool.false_eq_true, ↓reduceIte, hpre_sym]
      exact (hρ_sym σ hS₁).symm
    | true =>
      simp only [ρ_sym, assignSymEnv, hrv, ↓reduceIte]
      by_cases hm : σ ∈ v.allSyms
      · exact (hbind hrv).1 σ hm
      · rw [(hbind hrv).2 _ (fun σ' hm' heq => by cases heq; exact hm hm'), hpre_sym]
        exact (hρ_sym σ hS₁).symm
  exact ValMatchesLLBC.translatePlaceUpdate_of_envStepRel hm_root hrel hr (by decide)
    hroot hρ_sym_prog hρ_r hρ_sym_sym rfl

theorem assign_rho_final_props_ag {Eff : LeanDev.ITree.Effect} {S₀ S₁ : LLBCSharp.EnvStateITree Eff}
    {rv : LLBCSharp.Rval} {v v_p v_root w_root : LLBCSharp.Val} {p : LLBCSharp.Place}
    {h : LLBCSharp.Hole} {Ω'' : LLBCSharp.State} {u : LLBCSharp.Unnamed}
    {hv_p hv_rv hv_upd : DataVal}
    (hρ_ne : ∀ y : VarKey, (∀ σ, y ≠ .sym σ) → S₁.ρ.getVar y = S₀.ρ.getVar y)
    (hρ_sym : ∀ σ, S₁.Ω.containsSym σ → S₁.ρ.getVar (.sym σ) = S₀.ρ.getVar (.sym σ))
    (hρ_eq : assignBindsSyms rv = false → S₁.ρ = S₀.ρ)
    (hρ_back_eq : ∀ a, S₁.ρ.getBack a = S₀.ρ.getBack a) (hwf₁ : S₁.SemWF)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hv_upd_sharp : v_root.update (holeToValHole h) v = some w_root)
    (hΩ'' : Ω'' = S₁.Ω.set (.var p.rootVar) w_root) (hu_none : Ω''.get? (.unnamed u) = none)
    (hv_sym : ∀ σ, v.containsSym σ = true → ∃ hv_σ, S₁.ρ.getVar (.sym σ) = some hv_σ)
    (hbind : assignBindsSyms rv = true →
      let ρ_pre := if v_p.isBot = true then S₀.ρ else S₀.ρ.setVar (.anon u) hv_p
      (∀ σ, σ ∈ v.allSyms → (SemEnv.bindValSyms v hv_rv ρ_pre).getVar (.sym σ) = S₁.ρ.getVar (.sym σ)) ∧
      (∀ y : VarKey, (∀ σ, σ ∈ v.allSyms → y ≠ .sym σ) →
        (SemEnv.bindValSyms v hv_rv ρ_pre).getVar y = ρ_pre.getVar y)) :
    let ρ_pre := if v_p.isBot = true then S₀.ρ else S₀.ρ.setVar (.anon u) hv_p
    let ρ_sym := assignSymEnv rv v hv_rv ρ_pre
    let ρ_final := ρ_sym.setVar (.prog p.rootVar) hv_upd
    S₁.Ω.get? (.unnamed u) = none ∧
      (∀ σ, S₁.Ω.containsSym σ ∨ v.containsSym σ = true →
        ρ_final.getVar (.sym σ) = S₁.ρ.getVar (.sym σ)) ∧
      (∀ id' u', S₁.Ω.get? id' = some u' → id' ≠ .var p.rootVar → u'.isBot = false →
        ρ_final.getVar (identKey id') = S₁.ρ.getVar (identKey id')) ∧
      (∀ A, A ∈ S₁.Ω.abs → ρ_final.getBack A.absId = S₁.ρ.getBack A.absId) ∧
      ({ Ω := Ω''.set (.unnamed u) v_p, ρ := ρ_final } : LLBCSharp.EnvStateITree Eff).SemWF := by
  intro ρ_pre ρ_sym ρ_final
  have hne_uid : LLBCSharp.Ident.unnamed u ≠ .var p.rootVar := fun h => by cases h
  have hu_S₁ : S₁.Ω.get? (.unnamed u) = none := by
    rw [hΩ'', show (S₁.Ω.set (.var p.rootVar) w_root).get? (.unnamed u) = S₁.Ω.get? (.unnamed u) from
      Iris.Std.get?_insert_ne hne_uid.symm] at hu_none; exact hu_none
  have hpre_eq : ∀ y : VarKey, y ≠ .anon u → ρ_pre.getVar y = S₀.ρ.getVar y := fun y h1 => by
    by_cases hbot : v_p.isBot = true
    · simp only [ρ_pre, hbot, ↓reduceIte]
    · simp only [ρ_pre, ite_eq_right hbot, SemEnv.getVar_setVar, ite_eq_right h1]
  have hsym_eq : ∀ y : VarKey, y ≠ .prog p.rootVar → y ≠ .anon u →
      (∀ σ, y ≠ .sym σ) → ρ_final.getVar y = S₁.ρ.getVar y := fun y h1 h2 h4 => by
    have hpre := hpre_eq y h2
    have hr := (hρ_ne y h4).symm
    rw [show ρ_final.getVar y = ρ_sym.getVar y from by simp [ρ_final, SemEnv.getVar_setVar, h1]]
    cases hrv : assignBindsSyms rv with
    | false => simp only [ρ_sym, assignSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]; exact hpre.trans hr
    | true => simp only [ρ_sym, assignSymEnv, hrv, ↓reduceIte]; rw [(hbind hrv).2 y (fun σ _ => h4 σ)]; exact hpre.trans hr
  have hsym_sym : ∀ σ, S₁.Ω.containsSym σ ∨ v.containsSym σ = true →
      ρ_final.getVar (.sym σ) = S₁.ρ.getVar (.sym σ) := by
    intro σ hmem
    rw [show ρ_final.getVar (.sym σ) = ρ_sym.getVar (.sym σ) from by
      simp [ρ_final, SemEnv.getVar_setVar]]
    cases hrv : assignBindsSyms rv with
    | false =>
      simp only [ρ_sym, assignSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]
      rw [hpre_eq _ (fun he => by cases he)]
      exact (congrArg (fun ρ' : SemEnv Eff => ρ'.getVar (.sym σ)) (hρ_eq hrv)).symm
    | true =>
      simp only [ρ_sym, assignSymEnv, hrv, ↓reduceIte]
      by_cases hc : v.containsSym σ = true
      · exact (hbind hrv).1 σ ((val_containsSym_iff_mem_allSyms v).mp hc)
      · have hS₁ : S₁.Ω.containsSym σ := hmem.resolve_right hc
        rw [(hbind hrv).2 _ (fun σ' hm' heq => by cases heq; exact hc ((val_containsSym_iff_mem_allSyms v).mpr hm')),
          hpre_eq _ (fun he => by cases he)]
        exact (hρ_sym σ hS₁).symm
  have hback : ∀ A : LLBCSharp.RegionAbs, ρ_final.getBack A.absId = S₁.ρ.getBack A.absId := fun A => by
    simp only [ρ_final, SemEnv.getBack_setVar, ρ_sym, getBack_assignSymEnv]
    rw [hρ_back_eq A.absId]
    by_cases hbot : v_p.isBot = true <;> simp [ρ_pre, hbot, SemEnv.getBack, SemEnv.setVar]
  refine ⟨hu_S₁, hsym_sym, ?_, fun A _ => hback A, ⟨fun σ hnfr => ?_, fun A hA => ?_⟩⟩
  · intro id' u' hg' hne' _
    cases id' with
    | var y =>
      have hy : y ≠ p.rootVar := fun heq => hne' (heq ▸ rfl)
      exact hsym_eq _ (fun h => hy (by cases h; rfl)) (fun h => by cases h) (fun _ h => by cases h)
    | unnamed u_id =>
      have hu' : u_id ≠ u := fun heq => by
        rw [heq] at hg'; change S₁.Ω.get? (.unnamed u) = some u' at hg'; rw [hu_S₁] at hg'; cases hg'
      exact hsym_eq _ (fun h => by cases h) (fun h => hu' (by cases h; rfl)) (fun _ h => by cases h)
  · have hc_final : (Ω''.set (.unnamed u) v_p).containsValsSym σ := hnfr
    have hor : S₁.Ω.containsValsSym σ ∨ v.containsSym σ = true := by
      rcases hc_final with ⟨id', val', hg', hval⟩ | ⟨A, hA, hAs⟩
      · by_cases hu' : id' = .unnamed u
        · subst hu'; rw [show (Ω''.set (.unnamed u) v_p).get? (.unnamed u) = some v_p from Iris.Std.get?_insert_eq rfl] at hg'
          cases hg'; exact Or.inl (Or.inl ⟨.var p.rootVar, v_root, hroot, val_containsSym_of_lookup _ hv_look hval⟩)
        · rw [show (Ω''.set (.unnamed u) v_p).get? id' = Ω''.get? id' from Iris.Std.get?_insert_ne (Ne.symm hu')] at hg'
          by_cases hvar : id' = .var p.rootVar
          · subst hvar; rw [hΩ'', show (S₁.Ω.set (.var p.rootVar) w_root).get? (.var p.rootVar) = some w_root from Iris.Std.get?_insert_eq rfl] at hg'
            cases hg'; rcases val_containsSym_update hv_upd_sharp hval with hvr | hv
            · exact Or.inl (Or.inl ⟨.var p.rootVar, v_root, hroot, hvr⟩)
            · exact Or.inr hv
          · rw [hΩ'', show (S₁.Ω.set (.var p.rootVar) w_root).get? id' = S₁.Ω.get? id' from Iris.Std.get?_insert_ne (Ne.symm hvar)] at hg'
            exact Or.inl (Or.inl ⟨id', val', hg', hval⟩)
      · rw [show (Ω''.set (.unnamed u) v_p).abs = S₁.Ω.abs from by simp [hΩ'', LLBCSharp.State.set]] at hA
        exact Or.inl (Or.inr ⟨A, hA, hAs⟩)
    change ∃ dv, ρ_final.getVar (.sym σ) = some dv
    rw [hsym_sym σ (hor.elim (Or.inl ∘ LLBCSharp.State.containsSym_of_containsValsSym) Or.inr)]
    rcases hor with hS₁ | hv_c
    · exact hwf₁.sym_bound σ hS₁
    · exact hv_sym σ hv_c
  · rw [show (Ω''.set (.unnamed u) v_p).abs = S₁.Ω.abs from by simp [hΩ'', LLBCSharp.State.set]] at hA
    obtain ⟨b, hb⟩ := hwf₁.abs_bound A hA
    exact ⟨b, (hback A).trans hb⟩

end GeneralAssign

end LeanDev.LLBCSharp.IrisWP
