/-
Copyright (c) 2026 Aeneas-Unsafe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanDev.LLBCSharp.IrisWP.StateRelSoundJoinMutBor
import LeanDev.LLBCSharp.IrisWP.StateRelSoundMergeParentChild
import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift6
import LeanDev.LLBCSharp.IrisWP.StateRelSoundSplitProj
import LeanDev.LLBCSharp.IrisWP.ReborrowLoanNestedLift
import LeanDev.LLBCSharp.IrisWP.StateRelSoundStatic
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver

/-!
# Complete Stage 1b `StateRelITree` Soundness Router (`StateRelCompleteNested`)

Assembles the unified 32-constructor Stage 1b soundness theorem `stateRelITree_nested_sound`
over `NestedReorgBaseWF`, `OwnStateNestedBaseFrameAt`, and `NestedCtxWF` from:
- `StateRelSoundNestedLift{1..6}` (non-reborrow `StateRelITree` constructors),
- `ReborrowNestedLift` and `ReborrowLoanNestedLift` (`reborrowSharedBorrow`, `reborrowSharedLoan`),
- `StateRelSoundJoinNested` (`mergeAbsWaits`),
- `StateRelSoundJoinMutBor` (`joinNestedMutBor`), and
- `StateRelSoundSplitProj` (`splitProjLoans`, `splitProjBorrows`),
exposing the `StmtSoundNestedDriver.StateRelNestedSoundProp` hook adapter.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `NestedCtxWF` -/

section NestedCtx

/-- Alias for the shared `OwnStateNested.UniversalNestedCtxWF` (`loanChildSlot_isChildOut`,
    `hresLoan_indep`, `hresLoan_dup`, `hresBor_dup`). -/
abbrev NestedCtxWF {GF : BundledGFunctors} := @UniversalNestedCtxWF GF

theorem NestedCtxWF.empty {GF : BundledGFunctors} :
    NestedCtxWF ({} : NestedResCtx GF) :=
  UniversalNestedCtxWF.empty

theorem NestedCtxWF.rbFreshCtx {GF : BundledGFunctors} {ctx : NestedResCtx GF}
    (hctx : NestedCtxWF ctx) (_absId : AbsId) :
    NestedCtxWF (rbFreshCtx ctx _absId) where
  loanChildSlot_isChildOut := hctx.loanChildSlot_isChildOut
  hresLoan_indep := hctx.hresLoan_indep
  hresLoan_dup := hctx.hresLoan_dup
  hresBor_dup := hctx.hresBor_dup

theorem NestedCtxWF.mergeWaitsCtx {GF : BundledGFunctors} {ctx : NestedResCtx GF}
    (hctx : NestedCtxWF ctx) (A₀ A₁ A : RegionAbs) :
    NestedCtxWF (mergeWaitsCtx ctx A₀ A₁ A) where
  loanChildSlot_isChildOut := by
    intro ℓ k hk
    cases h0 : ctx.loanChildSlot? ℓ with
    | none => simp [IrisWP.mergeWaitsCtx, h0] at hk
    | some k₀ =>
      obtain ⟨p, c, i, rfl⟩ := hctx.loanChildSlot_isChildOut ℓ k₀ h0
      simp only [IrisWP.mergeWaitsCtx, h0, Option.map_some, Option.some.injEq] at hk
      rw [← hk]; exact ⟨_, _, _, rfl⟩
  hresLoan_indep := hctx.hresLoan_indep
  hresLoan_dup := hctx.hresLoan_dup
  hresBor_dup := hctx.hresBor_dup

theorem NestedCtxWF.mergeParentChildCtx {GF : BundledGFunctors} {ctx : NestedResCtx GF}
    (hctx : NestedCtxWF ctx) (A₀ A₁ A : RegionAbs) :
    NestedCtxWF (mergeParentChildCtx ctx A₀ A₁ A) where
  loanChildSlot_isChildOut := by
    intro ℓ k hk
    cases h0 : ctx.loanChildSlot? ℓ with
    | none => simp [IrisWP.mergeParentChildCtx, h0] at hk
    | some k₀ =>
      obtain ⟨p, c, i, rfl⟩ := hctx.loanChildSlot_isChildOut ℓ k₀ h0
      simp only [IrisWP.mergeParentChildCtx, h0, Option.map_some, Option.some.injEq] at hk
      rw [← hk]; exact ⟨_, _, _, rfl⟩
  hresLoan_indep := hctx.hresLoan_indep
  hresLoan_dup := hctx.hresLoan_dup
  hresBor_dup := hctx.hresBor_dup

private def rbFreshCtxList {GF : BundledGFunctors} (ctx : NestedResCtx GF) :
    List AbsId → NestedResCtx GF
  | [] => ctx
  | id :: ids => rbFreshCtx (rbFreshCtxList ctx ids) id

private theorem NestedCtxWF.rbFreshCtxList {GF : BundledGFunctors} {ctx : NestedResCtx GF}
    (hctx : NestedCtxWF ctx) : ∀ (ids : List AbsId), NestedCtxWF (rbFreshCtxList ctx ids)
  | [] => hctx
  | id :: ids => (NestedCtxWF.rbFreshCtxList hctx ids).rbFreshCtx id

private theorem rbFreshCtxList_eq_of_mem {GF : BundledGFunctors} (ctx : NestedResCtx GF) :
    ∀ {ids : List AbsId} {id : AbsId}, id ∈ ids →
      (rbFreshCtxList ctx ids).consumers id = [] ∧
        ∀ cid, (rbFreshCtxList ctx ids).edgeChildTys id cid = []
  | id' :: ids, id, hm => by
    rcases List.mem_cons.mp hm with rfl | htl
    · exact ⟨by simp [rbFreshCtxList, rbFreshCtx], fun cid => by simp [rbFreshCtxList, rbFreshCtx]⟩
    · have ih := rbFreshCtxList_eq_of_mem ctx htl
      dsimp only [rbFreshCtxList, rbFreshCtx]
      constructor
      · split
        · rfl
        · exact ih.1
      · intro cid; split
        · rfl
        · exact ih.2 cid

end NestedCtx

/-! ## Section 2: Frame Wrappers & `mergeAbsWaits` / `joinNestedMutBor` Bridges -/

section NestedRouterHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

private theorem frame_ent_to_wp_nested_ctx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx ctx' : NestedResCtx GF} (hctx' : NestedCtxWF ctx')
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ S_sym_ext) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx'', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx''⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ) := by
  iintro Hfr Hwp
  icases hstep $$ Hfr with ⟨%hwf', Hfr'⟩
  iapply LLBC.Iris.LUpd_intro
  iexists ρ, ctx'
  isplitl []; · ipureintro; exact ⟨hwf', hctx'⟩
  · iframe Hfr' Hwp

private theorem frame_ent_to_wp_nested {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ) :=
  frame_ent_to_wp_nested_ctx hctx hstep

private theorem frame_fupd_to_wp_nested {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      |={E}=> ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ) := by
  iintro Hfr Hwp
  iapply LLBC.Iris.fupd_LUpd
  ihave Hres : (|={E}=> ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
      OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext) $$ [Hfr]
  · iapply hstep; iexact Hfr
  imod Hres with ⟨%hwf', Hfr'⟩
  imodintro
  iexists ρ, ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp

private theorem frame_LUpd_to_wp_nested {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt E iprop(⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ) := by
  unfold LLBC.Iris.LUpd
  iintro Hfr Hwp Hth
  ihave Hstep := hstep $$ Hfr
  ihave Hstep' : (LLBC.Iris.LLBCThread γt -∗ |={E}=>
      LLBC.Iris.LLBCThread γt ∗ ⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext) $$ [Hstep]
  · unfold LLBC.Iris.LUpd; iexact Hstep
  ihave Hres := Hstep' $$ Hth
  imod Hres with ⟨Hth', %hwf', Hfr'⟩
  imodintro; isplitl [Hth']; · iexact Hth'
  iexists ρ, ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp

private theorem lift_fupd_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff}
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ ={E}=∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  iintro Hfr Hwp
  iapply LLBC.Iris.fupd_LUpd
  ihave Hres := hstep $$ Hfr Hwp
  imod Hres with ⟨%ρ', %hwf', Hfr', Hwp'⟩
  imodintro
  iexists ρ', ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp'

private theorem lift_fupd_existCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff}
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ ={E}=∗
      ∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  iintro Hfr Hwp
  iapply LLBC.Iris.fupd_LUpd
  ihave Hres := hstep $$ Hfr Hwp
  iexact Hres

private theorem lift_LUpd_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff}
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  unfold LLBC.Iris.LUpd at hstep ⊢
  iintro Hfr Hwp Hth
  ihave Hres := hstep $$ Hfr Hwp Hth
  imod Hres with ⟨Hth', %ρ', %hwf', Hfr', Hwp'⟩
  imodintro; isplitl [Hth']; · iexact Hth'
  iexists ρ', ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp'

private theorem OwnStateNestedBaseFrameAt.congr_ctx_fresh {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} {Ω : State} {ρ : SemEnv Eff}
    (hwo : Ω.WaitsOnWF) {absId : AbsId} (hfresh : Ω.FreshAbsId absId) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) Ω ρ S_sym_ext := by
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      %edges, %hpin, %hmeta, Henv, Habs, Hpool, Hsb⟩
  unfold OwnStateNestedBaseFrameAt
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin
  · unfold OwnStateNested
    iexists edges; isplitl []
    · ipureintro
      rcases hmeta with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hdag⟩, hedges⟩
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, fun B hB => ?_⟩, hedges⟩
      have hne : B.absId ≠ absId := fun he => hfresh ⟨B, hB, he⟩
      obtain ⟨hnd_c, hiff, hed, hcons⟩ := hdag B hB
      refine ⟨by simpa [rbFreshCtx, hne] using hnd_c,
        fun cid => by simpa [rbFreshCtx, hne] using hiff cid,
        fun cid => by simpa [rbFreshCtx, hne] using hed cid,
        by simpa [rbFreshCtx, hne] using hcons⟩
    iframe Henv Hpool Hsb
    iapply (OwnAbsListNested.congr_ctx_fresh fun B hB => ⟨fun he => hfresh ⟨B, hB, he⟩, fun hw => by
      obtain ⟨T, hT, hTid⟩ := hwo.targets_exist B hB absId hw
      exact hfresh ⟨T, hT, hTid⟩⟩)
    iexact Habs

private theorem OwnStateNestedBaseFrameAt.congr_ctx_freshList {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} {Ω : State} {ρ : SemEnv Eff}
    (hwo : Ω.WaitsOnWF) {ids : List AbsId} (hfresh : ∀ id ∈ ids, Ω.FreshAbsId id) :
    OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext ⊢
      OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext (rbFreshCtxList ctx ids) Ω ρ S_sym_ext := by
  induction ids with
  | nil => exact .rfl
  | cons id ids ih =>
    exact (ih (fun x hx => hfresh x (List.mem_cons_of_mem _ hx))).trans
      (OwnStateNestedBaseFrameAt.congr_ctx_fresh hwo (hfresh id List.mem_cons_self))

private theorem lift_LUpd_freshList {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} (hwo : Ω_l.WaitsOnWF)
    {ids : List AbsId} (hfresh : ∀ id ∈ ids, Ω_l.FreshAbsId id)
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext (rbFreshCtxList ctx ids) Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext (rbFreshCtxList ctx ids) Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  iintro Hfr Hwp
  ihave Hfr' := (OwnStateNestedBaseFrameAt.congr_ctx_freshList hwo hfresh) $$ Hfr
  iapply (lift_LUpd_sameCtx (hctx.rbFreshCtxList ids) hstep) $$ Hfr' Hwp

private theorem lift_fupd_fresh {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} (hwo : Ω_l.WaitsOnWF)
    {absId : AbsId} (hfresh : Ω_l.FreshAbsId absId)
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ ={E}=∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  iintro Hfr Hwp
  ihave Hfr' := (OwnStateNestedBaseFrameAt.congr_ctx_fresh hwo hfresh) $$ Hfr
  iapply (lift_fupd_sameCtx (hctx.rbFreshCtx absId) hstep) $$ Hfr' Hwp

private theorem lift_LUpd_rbFresh {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx) (absId : AbsId)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff}
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  unfold LLBC.Iris.LUpd at hstep ⊢
  iintro Hfr Hwp Hth
  ihave Hres := hstep $$ Hfr Hwp Hth
  imod Hres with ⟨Hth', %ρ', %hwf', Hfr', Hwp'⟩
  imodintro; isplitl [Hth']; · iexact Hth'
  iexists ρ', (rbFreshCtx ctx absId)
  isplitl []; · ipureintro; exact ⟨hwf', hctx.rbFreshCtx absId⟩
  · iframe Hfr' Hwp'

private theorem lift_ent_ex_sameCtx {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff}
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  iintro Hfr Hwp
  ihave Hres := hstep $$ Hfr Hwp
  icases Hres with ⟨%ρ', %hwf', Hfr', Hwp'⟩
  iapply LLBC.Iris.LUpd_intro
  iexists ρ', ctx
  isplitl []; · ipureintro; exact ⟨hwf', hctx⟩
  · iframe Hfr' Hwp'

private theorem lift_ent_ex_fresh {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} (hwo : Ω_l.WaitsOnWF)
    {absId : AbsId} (hfresh : Ω_l.FreshAbsId absId)
    {e_l : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hstep : ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      ∃ ρ', ⌜NestedReorgBaseWF Ω_r ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext (rbFreshCtx ctx absId) Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail e_l Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  iintro Hfr Hwp
  ihave Hfr' := (OwnStateNestedBaseFrameAt.congr_ctx_fresh hwo hfresh) $$ Hfr
  iapply (lift_ent_ex_sameCtx (hctx.rbFreshCtx absId) hstep) $$ Hfr' Hwp

/-! ### `OwnStateNested` `EnvSymWTAt` extraction and `mergeAbsWaits` / `joinNestedMutBor` Bridges -/

private theorem OwnStateNested.extract_envSymWT {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : State} {ρ : SemEnv Eff} :
    OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ id v, Ω id = some v → EnvSymWTAt ρ.vars v⌝ ∗
      OwnStateNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateNested
  iintro ⟨%edges, %hmeta, Henv, Habs, Hpool, Hsb⟩
  have hmono : ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ⊢
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id v) ∗
      ⌜∀ id v, Ω id = some v →
        EnvSymWTAt ρ.vars v ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ := by
    refine (BI.BigSepM.bigSepM_mono fun _ => OwnIdEntry.extract_envSymWTAt.trans BI.sep_comm.mp).trans ?_
    rw [BI.BigSepM.bigSepM_sep_eq]
    exact BI.sep_mono_right (BI.BigSepM.bigSepM_pure_intro.trans (BI.pure_mono fun h => h))
  icases hmono $$ Henv with ⟨Henv', %hall⟩
  isplitl []; · ipureintro; exact fun id v hid => (hall id v hid).1
  iexists edges
  isplitl []; · ipureintro; exact hmeta
  iframe Henv' Habs Hpool Hsb

private theorem StateProjWF.rewriteWaitsOnAll {Ω : State} (hproj : StateProjWF Ω)
    (a_new a_old : AbsId) :
    StateProjWF (Ω.rewriteWaitsOnAll a_new a_old) := by
  refine StateProjWF.of_projs_preserved hproj ?_ ?_ ?_ ?_ ?_
  · simp [State.rewriteWaitsOnAll, RegionAbs.rewriteWaitsOn, List.map_map, Function.comp_def]
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    exact hproj.inSlotNodup A hA
  · intro A' hA'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
    exact hproj.outSlotNodup A hA
  · intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨A', hA', v, hv, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      exact .inr ⟨A, hA, v, hv, hc⟩
  · intro σ τ; constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨A', hA', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
        exact .inr ⟨A, hA, v, hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · exact .inr ⟨A.rewriteWaitsOn a_new a_old, List.mem_map.mpr ⟨A, hA, rfl⟩, v, hv, hc⟩

private theorem mergeAbs_mem_projBorrows {σ : SymId} {τ : Ty} {R : List RegionVar}
    {X₀ X₁ X : RegionAbs} (hmx : MergeAbs X₀ X₁ X)
    (hn₀ : ∀ p ∈ X₀.projs, p.isProjLoans = Bool.true → p.symId ≠ σ)
    (hn₁ : ∀ p ∈ X₁.projs, p.isProjLoans = Bool.true → p.symId ≠ σ)
    (h : AbsProj.projBorrows σ τ R ∈ X₀.projs ∨ AbsProj.projBorrows σ τ R ∈ X₁.projs) :
    AbsProj.projBorrows σ τ R ∈ X.projs := by
  induction hmx with
  | union => exact h.elim (List.mem_append_left _) (List.mem_append_right _)
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih hn₀ hn₁ h
  | @projCancel _ _ _ σ' τ' _ R' _ _ _ _ _ hp₀ hp₁ _ _ _ ih =>
    refine ih (fun p hp hpl => hn₀ p ?_ hpl) (fun p hp hpl => hn₁ p ?_ hpl) ?_
    · rw [hp₀]; rcases List.mem_append.mp hp with ha | hb
      · exact List.mem_append_left _ (List.mem_append_left _ ha)
      · exact List.mem_append_right _ hb
    · rw [hp₁]; rcases List.mem_append.mp hp with ha | hb
      · exact List.mem_append_left _ (List.mem_append_left _ ha)
      · exact List.mem_append_right _ hb
    · rcases h with h | h
      · left; rw [hp₀] at h
        simp only [List.mem_append, List.mem_singleton] at h ⊢
        rcases h with (h | h) | h
        · exact .inl h
        · cases h
        · exact .inr h
      · right; rw [hp₁] at h
        simp only [List.mem_append, List.mem_singleton] at h ⊢
        rcases h with (h | h) | h
        · exact .inl h
        · cases h
          exact absurd rfl (hn₀ (.projLoans σ τ' R')
            (by rw [hp₀]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)) rfl)
        · exact .inr h

private theorem extSymCtxPin_mergeAbsWaits {S_sym_ext S_sym : SymCtx} {Ω_l : State}
    {A₀ A₁ A : RegionAbs}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω_l)
    (hall : Ω_l.AllUniqueAbs)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hm : MergeAbs A₀ A₁ A) :
    ExtSymCtxPin S_sym_ext S_sym
      (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
        A.absId A₁.absId).pushAbs A) := by
  let Ω_r := ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
    A.absId A₁.absId).pushAbs A
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem_rw : ∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId →
      (B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId ∈ Ω_r.abs := by
    intro B hB h0 h1
    refine List.mem_append_left _ (List.mem_map.mpr ⟨B.rewriteWaitsOn A.absId A₀.absId,
      List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, by simp [h0]⟩, by simp [h1]⟩, rfl⟩, rfl⟩)
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hpb⟩, hno_pl, hno_vs, hS⟩ := hpin σ sr hs
  have hmem_r : ∀ {C : RegionAbs}, C ∈ Ω_r.abs →
      C = A ∨ ∃ C₀ ∈ Ω_l.abs, C₀.vals = C.vals ∧ C₀.projs = C.projs := by
    intro C hC
    rcases List.mem_append.mp hC with hC_rw | hC_A
    · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hC_rw
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
      exact .inr ⟨C₀, (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1, rfl, rfl⟩
    · exact .inl (List.mem_singleton.mp hC_A)
  refine ⟨?_, ?_, ?_, hS⟩
  · by_cases h0 : B.absId = A₀.absId
    · have hBA₀ := eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB (beq_iff_eq.mpr h0)
      exact ⟨A, List.mem_append_right _ List.mem_cons_self, τ, R,
        mergeAbs_mem_projBorrows hm (hno_pl A₀ hmem₀) (hno_pl A₁ hmem₁) (.inl (hBA₀ ▸ hpb))⟩
    · by_cases h1 : B.absId = A₁.absId
      · have hBA₁ := eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB (beq_iff_eq.mpr h1)
        exact ⟨A, List.mem_append_right _ List.mem_cons_self, τ, R,
          mergeAbs_mem_projBorrows hm (hno_pl A₀ hmem₀) (hno_pl A₁ hmem₁) (.inr (hBA₁ ▸ hpb))⟩
      · exact ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
          hmem_rw B hB h0 h1, τ, R, hpb⟩
  · intro C hC p hp hpl
    rcases hmem_r hC with rfl | ⟨C₀, hC₀, _, hpe⟩
    · rcases MergeAbs.projs_mem hm hp with hp₀ | hp₁
      · exact hno_pl A₀ hmem₀ p hp₀ hpl
      · exact hno_pl A₁ hmem₁ p hp₁ hpl
    · exact hno_pl C₀ hC₀ p (hpe ▸ hp) hpl
  · intro hvs
    apply hno_vs
    rcases hvs with ⟨id, v, hg, hc⟩ | ⟨C, hC, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases hmem_r hC with rfl | ⟨C₀, hC₀, hve, _⟩
      · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rcases MergeAbs.vals_subset hm hw with hw₀ | hw₁
        · exact .inr ⟨A₀, hmem₀, List.any_eq_true.mpr ⟨w, hw₀, hwc⟩⟩
        · exact .inr ⟨A₁, hmem₁, List.any_eq_true.mpr ⟨w, hw₁, hwc⟩⟩
      · exact .inr ⟨C₀, hC₀, by simpa [RegionAbs.containsValsSym, hve] using hc⟩

private theorem extSymCtxPin_mergeParentChildWaits {S_sym_ext S_sym : SymCtx} {Ω_l : State}
    {A₀ A₁ A' : RegionAbs}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω_l)
    (hall : Ω_l.AllUniqueAbs)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hm : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A') :
    let A := { A' with edgeOutTys := A₀.edgeOutTys }
    ExtSymCtxPin S_sym_ext S_sym
      (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs A) := by
  intro A
  let Ω_r := (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs A)
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hmem_rw : ∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId →
      (B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId ∈ Ω_r.abs := by
    intro B hB h0 h1
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨B,
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, by simp [h0]⟩, by simp [h1]⟩, rfl⟩, rfl⟩)
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hpb⟩, hno_pl, hno_vs, hS⟩ := hpin σ sr hs
  have hmem_r : ∀ {C : RegionAbs}, C ∈ Ω_r.abs →
      C = A ∨ ∃ C₀ ∈ Ω_l.abs, C₀.vals = C.vals ∧ C₀.projs = C.projs := by
    intro C hC
    rcases List.mem_append.mp hC with hC_rw | hC_A
    · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hC_rw
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
      exact .inr ⟨C₀, (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1, rfl, rfl⟩
    · exact .inl (List.mem_singleton.mp hC_A)
  refine ⟨?_, ?_, ?_, hS⟩
  · by_cases h0 : B.absId = A₀.absId
    · have hBA₀ := eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB (beq_iff_eq.mpr h0)
      exact ⟨A, List.mem_append_right _ List.mem_cons_self, τ, R,
        show AbsProj.projBorrows σ τ R ∈ A'.projs from
          mergeAbs_mem_projBorrows hm (hno_pl A₀ hmem₀) (hno_pl A₁ hmem₁) (.inl (hBA₀ ▸ hpb))⟩
    · by_cases h1 : B.absId = A₁.absId
      · have hBA₁ := eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB (beq_iff_eq.mpr h1)
        exact ⟨A, List.mem_append_right _ List.mem_cons_self, τ, R,
          show AbsProj.projBorrows σ τ R ∈ A'.projs from
            mergeAbs_mem_projBorrows hm (hno_pl A₀ hmem₀) (hno_pl A₁ hmem₁) (.inr (hBA₁ ▸ hpb))⟩
      · exact ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
          hmem_rw B hB h0 h1, τ, R, hpb⟩
  · intro C hC p hp hpl
    rcases hmem_r hC with rfl | ⟨C₀, hC₀, _, hpe⟩
    · rcases MergeAbs.projs_mem hm hp with hp₀ | hp₁
      · exact hno_pl A₀ hmem₀ p hp₀ hpl
      · exact hno_pl A₁ hmem₁ p hp₁ hpl
    · exact hno_pl C₀ hC₀ p (hpe ▸ hp) hpl
  · intro hvs
    apply hno_vs
    rcases hvs with ⟨id, v, hg, hc⟩ | ⟨C, hC, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases hmem_r hC with rfl | ⟨C₀, hC₀, hve, _⟩
      · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rcases MergeAbs.vals_subset hm hw with hw₀ | hw₁
        · exact .inr ⟨A₀, hmem₀, List.any_eq_true.mpr ⟨w, hw₀, hwc⟩⟩
        · exact .inr ⟨A₁, hmem₁, List.any_eq_true.mpr ⟨w, hw₁, hwc⟩⟩
      · exact .inr ⟨C₀, hC₀, by simpa [RegionAbs.containsValsSym, hve] using hc⟩

private theorem toAbs_vals_mem_props {v : Val} {As : List RegionAbs} (hto : ToAbs v As) :
    (∀ B ∈ As, ∀ w ∈ B.vals, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.true →
      valContainsSymWithTy v σ τ = Bool.true) ∧
    (∀ B ∈ As, ∀ w ∈ B.vals, ∀ σ, w.containsSym σ = Bool.true →
      v.containsSym σ = Bool.true) := by
  induction hto with
  | empty => constructor <;> (intro _ h; cases h)
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    refine ⟨fun B hB w hw σ τ hc => ?_, fun B hB w hw σ hc => ?_⟩
    · rcases List.mem_singleton.mp hB with rfl
      rcases List.mem_singleton.mp hw with rfl; exact hc
    · rcases List.mem_singleton.mp hB with rfl
      rcases List.mem_singleton.mp hw with rfl; exact hc
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    refine ⟨fun B hB w hw σ τ hc => ?_, fun B hB w hw σ hc => ?_⟩
    · simp only [valContainsSymWithTy, Bool.or_eq_true]
      exact (List.mem_append.mp hB).elim
        (fun h => .inl (ihl.1 B h w hw σ τ hc))
        (fun h => .inr (ihr.1 B h w hw σ τ hc))
    · simp only [Val.containsSym, Bool.or_eq_true]
      exact (List.mem_append.mp hB).elim
        (fun h => .inl (ihl.2 B h w hw σ hc))
        (fun h => .inr (ihr.2 B h w hw σ hc))
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    refine ⟨fun B hB w hw σ τ hc => ?_, fun B hB w hw σ hc => ?_⟩
    · rcases List.mem_singleton.mp hB with rfl
      rcases List.mem_cons.mp hw with rfl | hm
      · cases hc
      · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hm
        exact ih.1 C hC w hwC σ τ hc
    · rcases List.mem_singleton.mp hB with rfl
      rcases List.mem_cons.mp hw with rfl | hm
      · cases hc
      · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hm
        exact ih.2 C hC w hwC σ hc
  | symB =>
    constructor <;> (intro B hB _ hw; rcases List.mem_singleton.mp hB with rfl; cases hw)

private theorem toAbs_projs_nil_of_noSymB {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hmove : v.canMove = Bool.true)
    (hnoSymB : v.hasNoSymB = Bool.true) (hmp : v.mutBorrowPayloadsPlain = Bool.true) :
    As.flatMap RegionAbs.projs = [] := by
  have hplain_projs : ∀ {w : Val} {Bs : List RegionAbs},
      ToAbs w Bs → w.isPlainVal = Bool.true → Bs.flatMap RegionAbs.projs = [] := by
    intro w Bs htw hp
    induction htw with
    | empty | plain => simp
    | sumLeft _ ih | sumRight _ ih => exact ih hp
    | pair _ _ _ ihl ihr =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hp
      simp [List.flatMap_append, ihl hp.1, ihr hp.2]
    | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB => simp [Val.isPlainVal] at hp
  induction hto with
  | empty | plain | sharedBorrow => rfl
  | sharedLoan | mutLoan => simp [Val.canMove, Val.canTakeMutBor] at hmove
  | sumLeft _ ih | sumRight _ ih => exact ih hmove hnoSymB hmp
  | pair _ _ _ ihl ihr =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hmove
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hnoSymB
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    simp [List.flatMap_append, ihl hmove.1 hnoSymB.1 hmp.1, ihr hmove.2 hnoSymB.2 hmp.2]
  | mutBorrow _ _ _ hinner _ _ _ _ =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hplain_projs hinner hmp
  | symB => simp [Val.hasNoSymB] at hnoSymB

private theorem state_update_nonAbs_spec_cn {Ω Ω_mid : State} {h : Hole} {v w : Val}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω_mid) :
    ∃ id_r v_r v_r', h.root = .id id_r ∧ Ω id_r = some v_r ∧
      v_r.lookup (holeToValHole h) = some v ∧ v_r.update (holeToValHole h) w = some v_r' ∧
      Ω_mid = Ω.set id_r v_r' := by
  have hroot_id : ∀ h' : Hole, h'.insideAbs = Bool.false → ∃ id_r, h'.root = .id id_r := by
    intro h' hn
    induction h' with
    | id id_r => exact ⟨id_r, rfl⟩
    | abs _ _ => simp [Hole.insideAbs] at hn
    | step h'' _ ih => exact ih hn
  obtain ⟨id_r, hr_eq⟩ := hroot_id h hnotInAbs
  rcases State.update_eq_root_cases hupd with ⟨id, hid, hv_eq, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · subst hid; cases hr_eq
    refine ⟨id_r, v, w, rfl, hlook, by simp [holeToValHole, Val.lookup], by simp [holeToValHole, Val.update], rfl⟩
  · simp only [Hole.ofRoot, hr_eq, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
    have hvl : v_r.lookup (holeToValHole h) = some v := by
      have hl := hlook
      rw [← ofRoot_append_holeToValHole h,
        State.lookup_append (by simpa [Hole.ofRoot, hr_eq, State.lookup] using hlook_r)] at hl
      exact hl
    exact ⟨id_r, v_r, v_r', hr_eq, hlook_r, hvl, hv_upd, hrupd.symm⟩

private theorem extSymCtxPin_joinNestedMutBor {S_sym_ext S_sym S_sym' : SymCtx} {Ω_l Ω_mid : State}
    {h : Hole} {ℓ₀ ℓ_pp : Loan} {v₀ : Val} {σ_pp : SymId} {τ_in : Ty}
    {id_outer id_pipe id_main : AbsId} {regions_outer : List RegionVar} {As : List RegionAbs}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω_l)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
    (hfreshSym : Ω_l.FreshSym σ_pp)
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (htoAbs : ToAbs v₀ As)
    (hmove : v₀.canMove = Bool.true) (hnoSymB : v₀.hasNoSymB = Bool.true)
    (hmutPlain : v₀.mutBorrowPayloadsPlain = Bool.true)
    (hS_ne : ∀ σ, ¬ Ω_l.FreshSym σ → S_sym' σ = S_sym σ) :
    let A_outer : RegionAbs :=
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
        edgeOutTys := [(id_pipe, [])] }
    let A_pipe : RegionAbs :=
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }
    let A_main : RegionAbs :=
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe] }
    ExtSymCtxPin S_sym_ext S_sym' (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main) := by
  intro A_outer A_pipe A_main
  obtain ⟨id_r, v_r, v_r', _, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec_cn hnotInAbs hlook hupd
  have habs_mid : Ω_mid.abs = Ω_l.abs := by rw [heq_mid]; rfl
  have hprojs_nil : As.flatMap RegionAbs.projs = [] := toAbs_projs_nil_of_noSymB htoAbs hmove hnoSymB hmutPlain
  have hto_sym := (toAbs_vals_mem_props htoAbs).2
  have hvr_cs : ∀ σ, v_r'.containsSym σ = Bool.true → σ = σ_pp ∨ v_r.containsSym σ = Bool.true := by
    intro σ hc
    have haux : ∀ {w₀ w₁ : Val} {vh : ValHole}, w₀.update vh (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some w₁ →
        w₁.containsSym σ = Bool.true → σ = σ_pp ∨ w₀.containsSym σ = Bool.true := by
      intro w₀ w₁ vh hu hcw
      induction w₀ generalizing vh w₁ with
      | pair a b iha ihb =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [Val.containsSym, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu
          cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
          · obtain ⟨a', ha', rfl⟩ := hu
            simp only [Val.containsSym, Bool.or_eq_true] at hcw ⊢
            rcases hcw with h0 | h1
            · exact (iha ha' h0).imp id .inl
            · exact .inr (.inr h1)
          · obtain ⟨b', hb', rfl⟩ := hu
            simp only [Val.containsSym, Bool.or_eq_true] at hcw ⊢
            rcases hcw with h0 | h1
            · exact .inr (.inl h0)
            · exact (ihb hb' h1).imp id .inr
      | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [Val.containsSym, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu
          cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
          obtain ⟨a', ha', rfl⟩ := hu
          exact ih ha' hcw
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | symB _ _ | ignored _ =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [Val.containsSym, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu; cases δ₀ <;> cases hu
    exact haux hup_r hc
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hpb⟩, hno_pl, hno_vs, hS⟩ := hpin σ sr hs
  have hnf_σ : ¬ Ω_l.FreshSym σ := fun hf =>
    hf (.inr ⟨B, hB, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨.projBorrows σ τ R, hpb, by simp [AbsProj.containsSym]⟩⟩)
  have hne_σpp : σ ≠ σ_pp := fun he => hnf_σ (he ▸ hfreshSym)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨B, ?_, τ, R, hpb⟩
    simp [State.pushAbs, habs_mid, hB]
  · intro C hC p hp hpl
    simp only [State.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hC
    rcases hC with ((hC₀ | rfl) | rfl) | rfl
    · exact hno_pl C hC₀ p hp hpl
    · cases hp
    · rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp <;> cases hpl
    · simp only [A_main, hprojs_nil, List.nil_append, List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      exact hne_σpp.symm
  · intro hvs
    apply hno_vs
    rcases hvs with ⟨id, w, hg, hc⟩ | ⟨C, hC, hc⟩
    · change Ω_mid id = some w at hg
      rw [heq_mid, State.set_apply] at hg; simp only [beq_iff_eq] at hg
      split at hg
      · cases hg
        rcases hvr_cs σ hc with rfl | hc₀
        · exact absurd rfl hne_σpp
        · exact .inl ⟨id_r, v_r, hget_r, hc₀⟩
      · exact .inl ⟨id, w, hg, hc⟩
    · simp only [State.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hC
      rcases hC with ((hC₀ | rfl) | rfl) | rfl
      · exact .inr ⟨C, hC₀, hc⟩
      · simp [A_outer, RegionAbs.containsValsSym, Val.containsSym] at hc
      · simp [A_pipe, RegionAbs.containsValsSym] at hc
      · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        obtain ⟨D, hD, hwD⟩ := List.mem_flatMap.mp hw
        have hcv₀ := hto_sym D hD w hwD σ hwc
        exact False.elim (hno_vs (.inl ⟨id_r, v_r, hget_r,
          Val.containsSym_of_lookup hvl_r (by simp [Val.containsSym, hcv₀])⟩))
  · rw [hS_ne σ hnf_σ]; exact hS

private theorem isPlainVal_countLoanMut_zero (w : Val) (hp : w.isPlainVal = Bool.true) (ℓ : Loan) :
    w.countLoanMut ℓ = 0 := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ => rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.countLoanMut, iha hp.1, ihb hp.2]

private theorem isPlainVal_countBorrowMut_zero (w : Val) (hp : w.isPlainVal = Bool.true) (ℓ : Loan) :
    w.countBorrowMut ℓ = 0 := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ => rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.countBorrowMut, iha hp.1, ihb hp.2]

private theorem tyRefRegionsMatch_self (R : List RegionVar) (τ : Ty) :
    tyRefRegionsMatch R τ τ := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => simp [tyRefRegionsMatch]
  | pair _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | sum _ _ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | ref _ _ ih => exact ⟨Iff.rfl, ih⟩
  | refMut _ _ ih | unsafeCell _ ih => exact ih

private theorem isPlainVal_hasNoBorrows (w : Val) (hp : w.isPlainVal = Bool.true) :
    w.hasNoBorrows = Bool.true := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.isPlainVal] at hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ iha ihb =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    exact Bool.and_eq_true_iff.mpr ⟨iha hp.1, ihb hp.2⟩

private theorem valCountBorrowMut_le_of_lookup {v u : Val} {vh : ValHole} (ℓ : Loan)
    (hl : v.lookup vh = some u) : u.countBorrowMut ℓ ≤ v.countBorrowMut ℓ := by
  induction vh generalizing u with
  | here => simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hl
    all_goals
      cases hres : v.lookup vh with
      | none => rw [hres] at hl; cases hl
      | some w =>
        rw [hres] at hl
        have h1 := ih hres
        cases w <;> simp only [Option.some.injEq] at hl <;> try cases hl
        all_goals (simp only [Val.countBorrowMut] at h1; omega)

private theorem stateProjWF_joinNestedMutBor {Ω_l Ω_mid : State} {h : Hole} {ℓ₀ ℓ_pp : Loan}
    {v₀ : Val} {σ_pp : SymId} {τ_in : Ty} {id_outer id_pipe id_main : AbsId}
    {regions_outer : List RegionVar} {As : List RegionAbs}
    (hwf_l : PartialStateWF Ω_l) (hproj : StateProjWF Ω_l)
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
    (_hfreshLoan : Ω_l.FreshLoan ℓ_pp) (hfreshSym : Ω_l.FreshSym σ_pp)
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (htoAbs : ToAbs v₀ As) (hmove : v₀.canMove = Bool.true)
    (hnoSymB : v₀.hasNoSymB = Bool.true) (hmutPlain : v₀.mutBorrowPayloadsPlain = Bool.true)
    (hnoRefInRef : τ_in.noRefInRef = Bool.true) :
    let A_outer : RegionAbs :=
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
        edgeOutTys := [(id_pipe, [])] }
    let A_pipe : RegionAbs :=
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }
    let A_main : RegionAbs :=
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe] }
    StateProjWF (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main) := by
  intro A_outer A_pipe A_main
  let Ω_r := (((Ω_mid.pushAbs A_outer).pushAbs A_pipe).pushAbs A_main)
  obtain ⟨id_r, v_r, v_r', _, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec_cn hnotInAbs hlook hupd
  have habs_mid : Ω_mid.abs = Ω_l.abs := by rw [heq_mid]; rfl
  have hprojs_nil : As.flatMap RegionAbs.projs = [] := toAbs_projs_nil_of_noSymB htoAbs hmove hnoSymB hmutPlain
  have hto_props := toAbs_vals_mem_props htoAbs
  have hno_lm_v₀ : ∀ ℓ, v₀.containsLoanMut ℓ = Bool.false := by
    have go : ∀ w : Val, w.canMove = Bool.true → ∀ ℓ, w.containsLoanMut ℓ = Bool.false := by
      intro w hm ℓ
      induction w with
      | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
      | loanMut _ _ | loanShr _ _ => simp [Val.canMove, Val.canTakeMutBor] at hm
      | left a _ ih | right a _ ih | borrowMut _ a ih => exact ih hm
      | pair a b iha ihb =>
        simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
        simp [Val.containsLoanMut, iha hm.1, ihb hm.2]
    exact go v₀ hmove
  have hno_lm_As : (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData = [] := by
    have go_plain : ∀ {w : Val} {Bs : List RegionAbs}, ToAbs w Bs → w.isPlainVal = Bool.true →
        (Bs.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData = [] := by
      intro w Bs htw hp
      induction htw with
      | empty => rfl
      | @plain _ _ w' hw =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.eq_nil_iff_forall_not_mem]
        rintro ⟨ℓ, d⟩ hm
        have hpos : 1 ≤ w'.countLoanMut ℓ := by
          rw [← Val.count_activeLoansMutData_eq]
          exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨(ℓ, d), hm, rfl⟩)
        have hzero := isPlainVal_countLoanMut_zero w' hw ℓ
        omega
      | sumLeft _ ih | sumRight _ ih => exact ih hp
      | pair _ _ _ ihl ihr =>
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        simp [List.flatMap_append, ihl hp.1, ihr hp.2]
      | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB => simp [Val.isPlainVal] at hp
    have go : ∀ {w : Val} {Bs : List RegionAbs}, ToAbs w Bs → w.canMove = Bool.true →
        w.hasNoSymB = Bool.true → w.mutBorrowPayloadsPlain = Bool.true →
        (Bs.flatMap RegionAbs.vals).flatMap Val.activeLoansMutData = [] := by
      intro w Bs htw hm hn hmp
      induction htw with
      | empty | sharedBorrow => rfl
      | @plain absId regions _ hw hno => exact go_plain (.plain absId regions hw hno) hw
      | sumLeft _ ih | sumRight _ ih => exact ih hm hn hmp
      | pair _ _ _ ihl ihr =>
        simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
        simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
        simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
        simp [List.flatMap_append, ihl hm.1 hn.1 hmp.1, ihr hm.2 hn.2 hmp.2]
      | sharedLoan | mutLoan => simp [Val.canMove, Val.canTakeMutBor] at hm
      | symB => simp [Val.hasNoSymB] at hn
      | mutBorrow _ _ _ hinner _ _ _ _ =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.activeLoansMutData]
        exact go_plain hinner hmp
    exact go htoAbs hmove hnoSymB hmutPlain
  have hbm_count_As : ∀ ℓ, ((As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData |>.map Prod.fst).count ℓ ≤
      v₀.countBorrowMut ℓ := by
    have go_plain : ∀ {w : Val} {Bs : List RegionAbs}, ToAbs w Bs → w.isPlainVal = Bool.true →
        (Bs.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData = [] := by
      intro w Bs htw hp
      induction htw with
      | empty => rfl
      | @plain _ _ w' hw =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.eq_nil_iff_forall_not_mem]
        rintro ⟨ℓ, d⟩ hm
        have hpos : 1 ≤ w'.countBorrowMut ℓ := by
          have := Val.count_activeBorrowsMutData_le w' ℓ
          have h1 : 1 ≤ (w'.activeBorrowsMutData.map Prod.fst).count ℓ :=
            List.count_pos_iff.mpr (List.mem_map.mpr ⟨(ℓ, d), hm, rfl⟩)
          omega
        have hzero := isPlainVal_countBorrowMut_zero w' hw ℓ
        omega
      | sumLeft _ ih | sumRight _ ih => exact ih hp
      | pair _ _ _ ihl ihr =>
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        simp [List.flatMap_append, ihl hp.1, ihr hp.2]
      | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB => simp [Val.isPlainVal] at hp
    have go : ∀ {w : Val} {Bs : List RegionAbs}, ToAbs w Bs → w.canMove = Bool.true →
        w.hasNoSymB = Bool.true → w.mutBorrowPayloadsPlain = Bool.true → ∀ ℓ,
        ((Bs.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData |>.map Prod.fst).count ℓ ≤
          w.countBorrowMut ℓ := by
      intro w Bs htw hm hn hmp ℓ
      induction htw with
      | empty | sharedBorrow => simp [Val.activeBorrowsMutData, Val.countBorrowMut]
      | @plain absId regions _ hw hno =>
        have hp_nil := go_plain (.plain absId regions hw hno) hw
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp_nil
        simp [hp_nil]
      | sumLeft _ ih | sumRight _ ih => exact ih hm hn hmp
      | pair _ _ _ ihl ihr =>
        simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
        simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
        simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
        have ha := ihl hm.1 hn.1 hmp.1
        have hb := ihr hm.2 hn.2 hmp.2
        simp only [List.flatMap_append, List.map_append, List.count_append, Val.countBorrowMut]
        omega
      | sharedLoan | mutLoan => simp [Val.canMove, Val.canTakeMutBor] at hm
      | symB => simp [Val.hasNoSymB] at hn
      | @mutBorrow ℓ' _ As_in _ _ τ' _ hinner _ _ _ _ =>
        have hp_nil := go_plain hinner hmp
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          Val.activeBorrowsMutData, List.map_cons, List.map_nil, hp_nil, Val.countBorrowMut]
        by_cases he : ℓ = ℓ'
        · subst he; simp
        · simp [he, beq_iff_eq, Ne.symm he]
    exact go htoAbs hmove hnoSymB hmutPlain
  have hmid_env : ∀ id w, Ω_mid id = some w →
      (id = id_r ∧ w = v_r') ∨ (id ≠ id_r ∧ Ω_l id = some w) := by
    intro id w hg
    rw [heq_mid, State.set_apply] at hg; simp only [beq_iff_eq] at hg
    split at hg
    · cases hg; exact .inl ⟨‹_›, rfl⟩
    · exact .inr ⟨‹_›, hg⟩
  have hmem_r : ∀ {B : RegionAbs}, B ∈ Ω_r.abs →
      B ∈ Ω_l.abs ∨ B = A_outer ∨ B = A_pipe ∨ B = A_main := by
    intro B hB
    simp only [Ω_r, State.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
    rcases hB with ((h | h) | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hvr'_allSymBs : ∀ σ', σ' ∈ valAllSymBs v_r' → σ' = σ_pp ∨ σ' ∈ valAllSymBs v_r := by
    intro σ' hm
    have hc := mem_valAllSymBs_iff.mp hm
    have haux : ∀ {w₀ w₁ : Val} {vh : ValHole}, w₀.update vh (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some w₁ →
        valContainsSymB σ' w₁ = Bool.true → σ' = σ_pp ∨ valContainsSymB σ' w₀ = Bool.true := by
      intro w₀ w₁ vh hu hcw
      induction w₀ generalizing vh w₁ with
      | pair a b iha ihb =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [valContainsSymB, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu
          cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
          · obtain ⟨a', ha', rfl⟩ := hu
            simp only [valContainsSymB, Bool.or_eq_true] at hcw ⊢
            rcases hcw with h0 | h1
            · exact (iha ha' h0).imp id .inl
            · exact .inr (.inr h1)
          · obtain ⟨b', hb', rfl⟩ := hu
            simp only [valContainsSymB, Bool.or_eq_true] at hcw ⊢
            rcases hcw with h0 | h1
            · exact .inr (.inl h0)
            · exact (ihb hb' h1).imp id .inr
      | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [valContainsSymB, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu
          cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
          obtain ⟨a', ha', rfl⟩ := hu
          exact ih ha' hcw
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | symB _ _ | ignored _ =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [valContainsSymB, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu; cases δ₀ <;> cases hu
    exact (haux hup_r hc).imp id mem_valAllSymBs_iff.mpr
  have hval_sb_of_ty : ∀ {w : Val} {s : SymId} {τ' : Ty},
      valContainsSymBWithTy w s τ' = Bool.true → w.containsSym s = Bool.true := by
    intro w s τ' hc
    induction w <;> simp_all [valContainsSymBWithTy, Val.containsSym]
    exact hc.imp ‹_› ‹_›
  have hno_sb_As : ∀ B ∈ As, ∀ w ∈ B.vals,
      (∀ s τ', valContainsSymBWithTy w s τ' = Bool.false) ∧ valAllSymBs w = [] := by
    have hplain_sb : ∀ {u : Val} {Bs : List RegionAbs}, ToAbs u Bs → u.isPlainVal = Bool.true →
        ∀ B ∈ Bs, ∀ w ∈ B.vals,
          (∀ s τ', valContainsSymBWithTy w s τ' = Bool.false) ∧ valAllSymBs w = [] := by
      intro u Bs htu hp
      induction htu with
      | empty => intro B hB; cases hB
      | @plain _ _ _ _ =>
        intro B hB w hw
        rcases List.mem_singleton.mp hB with rfl
        rcases List.mem_singleton.mp hw with rfl
        exact ⟨valContainsSymBWithTy_eq_false_of_isPlainVal hp,
          valAllSymBs_eq_nil_of_hasNoBorrows (isPlainVal_hasNoBorrows w hp)⟩
      | sumLeft _ ih | sumRight _ ih => exact ih hp
      | pair _ _ _ ihl ihr =>
        intro B hB w hw
        simp only [Val.isPlainVal, Bool.and_eq_true] at hp
        exact (List.mem_append.mp hB).elim (fun h => ihl hp.1 B h w hw) (fun h => ihr hp.2 B h w hw)
      | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB => simp [Val.isPlainVal] at hp
    have go : ∀ {u : Val} {Bs : List RegionAbs}, ToAbs u Bs → u.canMove = Bool.true →
        u.hasNoSymB = Bool.true → u.mutBorrowPayloadsPlain = Bool.true →
        ∀ B ∈ Bs, ∀ w ∈ B.vals,
          (∀ s τ', valContainsSymBWithTy w s τ' = Bool.false) ∧ valAllSymBs w = [] := by
      intro u Bs htu hm hn hmp
      induction htu with
      | empty => intro B hB; cases hB
      | @plain absId regions _ hpw hno => exact hplain_sb (.plain absId regions hpw hno) hpw
      | sharedBorrow =>
        intro B hB w hw
        rcases List.mem_singleton.mp hB with rfl
        rcases List.mem_singleton.mp hw with rfl
        exact ⟨fun _ _ => rfl, rfl⟩
      | sharedLoan | mutLoan => simp [Val.canMove, Val.canTakeMutBor] at hm
      | symB => simp [Val.hasNoSymB] at hn
      | sumLeft _ ih | sumRight _ ih => exact ih hm hn hmp
      | pair _ _ _ ihl ihr =>
        intro B hB w hw
        simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
        simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
        simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
        exact (List.mem_append.mp hB).elim
          (fun h => ihl hm.1 hn.1 hmp.1 B h w hw) (fun h => ihr hm.2 hn.2 hmp.2 B h w hw)
      | mutBorrow _ _ _ hinner _ _ _ _ =>
        intro B hB w hw
        rcases List.mem_singleton.mp hB with rfl
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact ⟨fun _ _ => rfl, rfl⟩
        · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hmem
          exact hplain_sb hinner hmp C hC w hwC
    exact go htoAbs hmove hnoSymB hmutPlain
  have hvr'_symB_ne : ∀ σ' ≠ σ_pp, ∀ τ', valContainsSymBWithTy v_r' σ' τ' = Bool.true →
      valContainsSymBWithTy v_r σ' τ' = Bool.true := by
    intro σ' hne τ' hc
    rcases valContainsSymBWithTy_of_update hup_r hc with h0 | h1
    · exact h0
    · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h1
      exact absurd h1.1.symm hne
  have hvr'_sym_self : ∀ τ', valContainsSymBWithTy v_r' σ_pp τ' = Bool.true → τ' = τ_in := by
    intro τ' hc
    rcases valContainsSymBWithTy_of_update hup_r hc with h0 | h1
    · exfalso; exact absurd (.inl ⟨id_r, v_r, hget_r, hval_sb_of_ty h0⟩) hfreshSym
    · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2.symm
  have hvalSymBs_sub : ∀ σ', σ' ∈ stateValSymBs Ω_r → σ' = σ_pp ∨ σ' ∈ stateValSymBs Ω_l := by
    intro σ' hm
    rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · rcases hvr'_allSymBs σ' (mem_valAllSymBs_iff.mpr hcw) with rfl | hm₀
        · exact .inl rfl
        · exact .inr (mem_stateValSymBs_iff.mpr (.inl ⟨id, v_r, hget_r, mem_valAllSymBs_iff.mp hm₀⟩))
      · exact .inr (mem_stateValSymBs_iff.mpr (.inl ⟨id, w, hg₀, hcw⟩))
    · rcases hmem_r hB with hB₀ | rfl | rfl | rfl
      · exact .inr (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB₀, w, hw, hcw⟩))
      · simp [A_outer] at hw; rcases hw with rfl | rfl <;> simp [valContainsSymB] at hcw
      · cases hw
      · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
        have hnil := (hno_sb_As C hC w hwC).2
        have hm := mem_valAllSymBs_iff.mpr hcw
        rw [hnil] at hm; cases hm
  have hsbType_ne : ∀ σ' ≠ σ_pp, ∀ τ', StateSymBType Ω_r σ' τ' → StateSymBType Ω_l σ' τ' := by
    intro σ' hne τ' hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · exact .inl ⟨id, v_r, hget_r, hvr'_symB_ne σ' hne τ' hcw⟩
      · exact .inl ⟨id, w, hg₀, hcw⟩
    · rcases hmem_r hB with hB₀ | rfl | rfl | rfl
      · exact .inr ⟨B, hB₀, w, hw, hcw⟩
      · simp [A_outer] at hw; rcases hw with rfl | rfl <;> simp [valContainsSymBWithTy] at hcw
      · cases hw
      · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
        rw [(hno_sb_As C hC w hwC).1 σ' τ'] at hcw; cases hcw
  have hsbType_self : ∀ τ', StateSymBType Ω_r σ_pp τ' → τ' = τ_in := by
    intro τ' hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · exact hvr'_sym_self τ' hcw
      · exact absurd (.inl ⟨id, w, hg₀, hval_sb_of_ty hcw⟩) hfreshSym
    · rcases hmem_r hB with hB₀ | rfl | rfl | rfl
      · exact absurd (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨w, hw, hval_sb_of_ty hcw⟩⟩) hfreshSym
      · simp [A_outer] at hw; rcases hw with rfl | rfl <;> simp [valContainsSymBWithTy] at hcw
      · cases hw
      · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
        rw [(hno_sb_As C hC w hwC).1 σ_pp τ'] at hcw; cases hcw
  have hfresh_pb : ∀ B ∈ Ω_l.abs, ∀ σ' τ' R, AbsProj.projBorrows σ' τ' R ∈ B.projs → σ' ≠ σ_pp := by
    intro B hB σ' τ' R hpb he; rw [he] at hpb
    exact hfreshSym (.inr ⟨B, hB, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨.projBorrows σ_pp τ' R, hpb, by simp [AbsProj.containsSym]⟩⟩)
  have hfresh_pl : ∀ B ∈ Ω_l.abs, ∀ σ' τ' R, AbsProj.projLoans σ' τ' R ∈ B.projs → σ' ≠ σ_pp := by
    intro B hB σ' τ' R hpl he; rw [he] at hpl
    exact hfreshSym (.inr ⟨B, hB, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨.projLoans σ_pp τ' R, hpl, by simp [AbsProj.containsSym]⟩⟩)
  have hnodup_of_count_le_one : ∀ {α : Type} [BEq α] [LawfulBEq α] {xs : List α},
      (∀ a, xs.count a ≤ 1) → xs.Nodup := by
    intro α _ _ xs hle
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      simp only [List.nodup_cons]
      refine ⟨fun hm => ?_, ih fun a => by
        have := hle a; simp only [List.count_cons] at this; omega⟩
      have hpos : 1 ≤ xs.count x := List.count_pos_iff.mpr hm
      have hle' := hle x; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hle'; omega
  have hnodup_map_on : ∀ {α β : Type} {xs : List α} {f : α → β},
      (xs.map f).Nodup → xs.Nodup := by
    intro α β xs f hnd
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_map_of_mem hm), ih hnd.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- inSlotNodup
    intro B hB
    rcases hmem_r hB with hB₀ | rfl | rfl | rfl
    · exact hproj.inSlotNodup B hB₀
    · simp [A_outer, RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
        Val.activeLoansMutData]
    · have hp_nil : A_pipe.projLoansData = [] := by
        dsimp only [A_pipe, RegionAbs.projLoansData]
        rw [List.filterMap_eq_nil_iff]
        intro p hp
        rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp <;> rfl
      simp [A_pipe, RegionAbs.inSlotData, RegionAbs.loansMutData, hp_nil]
    · simp only [RegionAbs.inSlotData, A_main, RegionAbs.loansMutData, hno_lm_As, List.map_nil,
        List.nil_append, RegionAbs.projLoansData, hprojs_nil, List.filterMap_map]
      suffices h : ∀ rs : List RegionVar, rs.Nodup →
          (rs.filterMap (AbsProj.projLoansSlotData? ∘ fun r => AbsProj.projLoans σ_pp τ_in [r])).Nodup from
        h _ (Ty.distinctRegions_nodup τ_in)
      intro rs hnd
      induction rs with
      | nil => exact List.nodup_nil
      | cons r rs ih =>
        simp only [List.nodup_cons] at hnd
        dsimp only [List.filterMap, Function.comp_def, AbsProj.projLoansSlotData?]
        cases hgb : giveBackDataTy? [r] τ_in with
        | none => dsimp only [Option.map]; exact ih hnd.2
        | some _ =>
          dsimp only [Option.map]
          refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
          intro hmem
          obtain ⟨r', hr', heq⟩ := List.mem_filterMap.mp hmem
          cases hgb' : giveBackDataTy? [r'] τ_in with
          | none => rw [hgb'] at heq; cases heq
          | some _ => rw [hgb'] at heq; cases heq; exact hnd.1 hr'
  · -- outSlotNodup
    intro B hB
    rcases hmem_r hB with hB₀ | rfl | rfl | rfl
    · exact hproj.outSlotNodup B hB₀
    · simp [A_outer, RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        Val.activeBorrowsMutData]
    · have hp_nil : A_pipe.projBorrowsData = [] := by
        dsimp only [A_pipe, RegionAbs.projBorrowsData]
        rw [List.filterMap_eq_nil_iff]
        intro p hp
        rcases List.mem_append.mp hp with hp | hp <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp <;> rfl
      simp [A_pipe, RegionAbs.outSlotData, RegionAbs.borrowsMutData, hp_nil]
    · have hpb_nil : A_main.projBorrowsData = [] := by
        dsimp only [A_main, RegionAbs.projBorrowsData]
        rw [hprojs_nil, List.nil_append, List.filterMap_eq_nil_iff]
        intro p hp; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl
      simp only [RegionAbs.outSlotData, hpb_nil, List.append_nil, RegionAbs.borrowsMutData]
      refine hnodup_map_on (f := Prod.fst) (hnodup_of_count_le_one (α := SlotKey) fun ℓ => ?_)
      have hmap_fst : ((A_main.vals.flatMap Val.activeBorrowsMutData).map (fun p : Loan × DataTy => (SlotKey.loan p.1, p.2))).map Prod.fst =
          ((A_main.vals.flatMap Val.activeBorrowsMutData).map Prod.fst).map SlotKey.loan := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_fst]
      have hcount_loan : ∀ (xs : List Loan) (k : SlotKey),
          (xs.map SlotKey.loan).count k ≤ match k with | .loan ℓ' => xs.count ℓ' | _ => 0 := by
        intro xs k
        induction xs with
        | nil => cases k <;> simp
        | cons x xs ih =>
          simp only [List.map_cons, List.count_cons]
          cases k with
          | loan ℓ' =>
            by_cases h : x = ℓ'
            · subst h; simp [ih]
            · have hne : SlotKey.loan x ≠ SlotKey.loan ℓ' := fun he => h (SlotKey.loan.inj he)
              simp [beq_false_of_ne h, beq_false_of_ne hne]; exact ih
          | symProj _ _ | pending _ _ | childOut _ _ =>
            simp only [beq_iff_eq]; rw [ite_eq_right (by rintro ⟨⟩)]; exact ih
      rcases ℓ with ℓ' | _ | _ | _
      · refine Nat.le_trans (hcount_loan _ _) ?_
        have h1 := hbm_count_As ℓ'
        have h2 := valCountBorrowMut_le_of_lookup ℓ' hvl_r
        have h3 := (hwf_l.uniqueBorrowMut ℓ').1 id_r v_r hget_r
        dsimp only [A_main]
        simp only [Val.countBorrowMut] at h2
        by_cases he : ℓ' = ℓ₀
        · subst he; simp only [beq_self_eq_true, ite_true] at h2; omega
        · simp only [beq_iff_eq, he, ite_false] at h2; omega
      · refine Nat.le_trans (hcount_loan _ _) (Nat.zero_le _)
      · refine Nat.le_trans (hcount_loan _ _) (Nat.zero_le _)
      · refine Nat.le_trans (hcount_loan _ _) (Nat.zero_le _)
  · -- noProjBorrowsInValSymBs
    intro B hB σ τ R hpb hm
    have hB₀ : B ∈ Ω_l.abs := by
      rcases hmem_r hB with h | rfl | rfl | rfl
      · exact h
      · cases hpb
      · rcases List.mem_append.mp hpb with hk | hk <;> obtain ⟨_, _, hke⟩ := List.mem_map.mp hk <;> cases hke
      · simp only [A_main, hprojs_nil, List.nil_append, List.mem_map] at hpb
        obtain ⟨_, _, hke⟩ := hpb; cases hke
    have hne := hfresh_pb B hB₀ σ τ R hpb
    rcases hvalSymBs_sub σ hm with rfl | hm₀
    · exact absurd rfl hne
    · exact hproj.noProjBorrowsInValSymBs B hB₀ σ τ R hpb hm₀
  · -- projLoansEqUpToRegions
    intro B hB σ τ hst τ' R hpl
    rcases hmem_r hB with hB₀ | rfl | rfl | rfl
    · have hne := hfresh_pl B hB₀ σ τ' R hpl
      exact hproj.projLoansEqUpToRegions B hB₀ σ τ (hsbType_ne σ hne τ hst) τ' R hpl
    · cases hpl
    · rcases List.mem_append.mp hpl with hk | hk <;> obtain ⟨_, _, hke⟩ := List.mem_map.mp hk <;> cases hke
    · simp only [A_main, hprojs_nil, List.nil_append, List.mem_map] at hpl
      obtain ⟨r, _, hpe⟩ := hpl; cases hpe
      rw [hsbType_self τ hst]
  · -- projLoansRefRegionMatch
    intro B hB σ τ hst τ' R hpl
    rcases hmem_r hB with hB₀ | rfl | rfl | rfl
    · have hne := hfresh_pl B hB₀ σ τ' R hpl
      exact hproj.projLoansRefRegionMatch B hB₀ σ τ (hsbType_ne σ hne τ hst) τ' R hpl
    · cases hpl
    · rcases List.mem_append.mp hpl with hk | hk <;> obtain ⟨_, _, hke⟩ := List.mem_map.mp hk <;> cases hke
    · simp only [A_main, hprojs_nil, List.nil_append, List.mem_map] at hpl
      obtain ⟨r, _, hpe⟩ := hpl; cases hpe
      rw [hsbType_self τ hst]
      exact tyRefRegionsMatch_self [r] τ_in
  · -- noRefInRef
    intro σ τ hst
    by_cases hσ : σ = σ_pp
    · subst hσ; rw [hsbType_self τ hst, tyNoRefInRef_eq]; exact hnoRefInRef
    · exact hproj.noRefInRef σ τ (hsbType_ne σ hσ τ hst)
  · -- projLoanRegionsNodup
    intro σ
    by_cases hσ : σ = σ_pp
    · have hnil_l : (Ω_l.abs.flatMap fun C =>
          (C.projs.filter fun p => p.isProjLoans && (p.symId == σ_pp)).flatMap AbsProj.regions) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro C hC
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        have hpf := List.mem_filter.mp hp
        have hfl := (Bool.and_eq_true _ _).mp hpf.2
        cases p with
        | projLoans s τ R =>
          simp only [AbsProj.symId, beq_iff_eq] at hfl
          exact absurd hfl.2 (hfresh_pl C hC s τ R hpf.1)
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [AbsProj.isProjLoans] at hfl
      have hnil_pipe : (A_pipe.projs.filter fun p => p.isProjLoans && (p.symId == σ_pp)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; rcases List.mem_append.mp hp with hk | hk <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk <;> simp [AbsProj.isProjLoans]
      have hmain_eq : ((A_main.projs.filter fun p => p.isProjLoans && (p.symId == σ_pp)).flatMap AbsProj.regions) =
          τ_in.distinctRegions := by
        dsimp only [A_main]; rw [hprojs_nil, List.nil_append]
        have hf : (τ_in.distinctRegions.map fun r => AbsProj.projLoans σ_pp τ_in [r]).filter
            (fun p => p.isProjLoans && (p.symId == σ_pp)) =
            τ_in.distinctRegions.map fun r => AbsProj.projLoans σ_pp τ_in [r] :=
          List.filter_eq_self.mpr fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; simp [AbsProj.isProjLoans, AbsProj.symId]
        rw [hf, List.flatMap_map]
        clear hnil_l hnil_pipe
        induction τ_in.distinctRegions with
        | nil => rfl
        | cons r rs _ => simp [AbsProj.regions]
      rw [hσ]
      simp [State.pushAbs, habs_mid, List.flatMap_append, hnil_l, A_outer, hnil_pipe, hmain_eq,
        Ty.distinctRegions_nodup]
    · have hnil_pipe : (A_pipe.projs.filter fun p => p.isProjLoans && (p.symId == σ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; rcases List.mem_append.mp hp with hk | hk <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk <;> simp [AbsProj.isProjLoans]
      have hnil_main : (A_main.projs.filter fun p => p.isProjLoans && (p.symId == σ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp; simp only [A_main, hprojs_nil, List.nil_append, List.mem_map] at hp
        obtain ⟨_, _, rfl⟩ := hp; simp [AbsProj.isProjLoans, AbsProj.symId, Ne.symm hσ]
      simp only [State.pushAbs, habs_mid, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.filter_nil, A_outer, hnil_pipe, hnil_main, List.append_nil]
      exact hproj.projLoanRegionsNodup σ

private theorem stateRel_freshMutLoan_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω₁ : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (hnotInShr : h.insideSharedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ) (hhasAddr : h.hasLLBCAddr = Bool.true) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (LeanDev.ITree.ITree.bind (f_v ρ) (fun dv =>
          let ρ' := ρ.setVar (.anon u) dv
          match h with
          | .id id_root =>
            if v.isBot then k_r (ρ'.setVar (identKey id_root) (defaultDataVal τ)) else k_r ρ'
          | _ => k_r ρ')) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  have hstep := stateRel_freshMutLoan_nested_sound (γt := γt) (M := E) (R := R)
    (bMap := bMap) (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext) (ctx := ctx)
    (Ω_l := Ω_l) (Ω₁ := Ω₁) (ρ := ρ) (h := h) (v := v) (ℓ := ℓ) (τ := τ) (u := u)
    (f_v := f_v) (k_r := k_r) (Φ_fail := Φ_fail) (Φ := Φ) (S_sym_ext := S_sym_ext)
    hwf hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr
  exact lift_LUpd_sameCtx hctx hstep

private theorem stateRel_mergeAbsWaits_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} {A₀ A₁ A : RegionAbs} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : A₀.uniqProjCancel A₁ = Bool.true)
    (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn)
    (hdisjPendingLoans : ∀ p ∈ A₀.pendingProjLoansData, ∀ q ∈ A₁.pendingProjLoansData, p.1 ≠ q.1)
    (hdisjPendingBorrows : ∀ p ∈ A₀.pendingProjBorrowsData, ∀ q ∈ A₁.pendingProjBorrowsData, p.1 ≠ q.1)
    (hnoReach : Ω_l.waitsReachable A₀.absId A₁.absId = Bool.false ∧
      Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A.containsLoanMut ℓ = Bool.true) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (synthesizeMergeAbsWaitsITree Ω_l A₀ A₁ A k_r ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF
          (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
            A.absId A₁.absId).pushAbs A) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
            A.absId A₁.absId).pushAbs A) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  have hrel_step : StateRelITree Ω_l
      (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
        A.absId A₁.absId).pushAbs A) k_r (synthesizeMergeAbsWaitsITree Ω_l A₀ A₁ A k_r) :=
    .mergeAbsWaits hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc hnoUncancProj
      hdisjProjBorrows huniqProjCancel hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows
      hnoReach hnoCancelBorrow hnoCancelLoan
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hdisjProjLoans := hwf.projWF.mergeAbs_disj_projLoansData hmem₀ hmem₁ hne
  iintro Hfr Hwp
  iapply LLBC.Iris.fupd_LUpd
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      %edges, %hpin, %hmeta, Henv, Habs, Hpool, Hsb⟩
  ihave Hst : OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool Hsb]
  · unfold OwnStateNested; iexists edges; isplitl []; · ipureintro; exact hmeta
    · iframe Henv Habs Hpool Hsb
  have hmw := stateRel_mergeAbsWaits_sound (GF := GF) (γt := γt) (M := E) (R := R)
      (L := L) (S := S) (S_sym := S_sym) (uMap := uMap) (bMap := bMap) (ctx := ctx)
      (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (fracsAbsReq := fracsReq)
      (fracsAbsOut := fracsOut) (f_pool := f_pool) (qTargets := qTargets) (ls_pool := ls_pool)
      (L_ext := L_ext) (S_ext := S_ext) (Ω_l := Ω_l) (ρ := ρ) (A₀ := A₀) (A₁ := A₁) (A := A)
      (k_r := k_r) (Φ_fail := Φ_fail) (Φ := Φ)
      hwf.uniqueLoanShr hwf.wf.uniqueLoanMut hwf.wf.uniqueBorrowMut
      hwf.waitsOnWF hwf.pendingProjWF hwf.projWF.inSlotNodup hwf.projWF.outSlotNodup
      hwf.pendingProjSlotWF.inSlotNodup hwf.pendingProjSlotWF.outSlotNodup
      hdisjProjLoans hctx.hresLoan_indep hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs
      hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows hnoReach
      hnoCancelBorrow hnoCancelLoan
  ihave Hmw := hmw $$ Hst Hwp
  imod Hmw with
    ⟨%ctx', %ρ', %fracsReq', %fracsOut', ⟨%hwf_wo', %hwf_pp', %hρ_vars, %hctx_eq⟩, Hst', Hwp'⟩
  let Ω_r := ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
    A.absId A₁.absId).pushAbs A
  have hsym' : StateSymWT Ω_r ρ' := by
    intro σ τ hc
    have hc_l : stateContainsSymWithTy Ω_l σ τ := by
      rcases hc with ⟨id, w, hg, hc⟩ | ⟨B, hB, w, hw, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · rcases List.mem_append.mp hB with hB_rw | hB_A
        · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
          obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
          exact .inr ⟨C₀, (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1, w, hw, hc⟩
        · rcases List.mem_singleton.mp hB_A with rfl
          rcases MergeAbs.vals_subset hm hw with hw₀ | hw₁
          · exact .inr ⟨A₀, hmem₀, w, hw₀, hc⟩
          · exact .inr ⟨A₁, hmem₁, w, hw₁, hc⟩
    obtain ⟨hv, hget, hty⟩ := hwf.symWT σ τ hc_l
    exact ⟨hv, by simpa [SemEnv.getVar, hρ_vars] using hget, hty⟩
  have hproj' : StateProjWF Ω_r := by
    have hpm := StateProjWF.preserves_mergeAbs hwf.wf.allUniqueAbs hwf.wf.uniqueLoanMut
      hwf.wf.uniqueBorrowMut hwf.projWF hA₀ hA₁ hne hm hdisjProjBorrows
    refine StateProjWF.of_projs_preserved hpm ?_ ?_ ?_ ?_ ?_
    · simp [Ω_r, State.pushAbs, State.rewriteWaitsOnAll, RegionAbs.rewriteWaitsOn,
        List.map_map, Function.comp_def]
    · intro B hB
      rcases List.mem_append.mp hB with hB_rw | hB_A
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
        exact hwf.projWF.inSlotNodup C₀ (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1
      · rw [List.mem_singleton.mp hB_A]
        exact hpm.inSlotNodup A (List.mem_append_right _ List.mem_cons_self)
    · intro B hB
      rcases List.mem_append.mp hB with hB_rw | hB_A
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
        exact hwf.projWF.outSlotNodup C₀ (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1
      · rw [List.mem_singleton.mp hB_A]
        exact hpm.outSlotNodup A (List.mem_append_right _ List.mem_cons_self)
    · intro σ hmem
      rw [mem_stateValSymBs_iff] at hmem ⊢
      rcases hmem with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
      · exact .inl ⟨id, w, hg, hcw⟩
      · rcases List.mem_append.mp hB with hB_rw | hB_A
        · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
          obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
          exact .inr ⟨C₀, List.mem_append_left _ hC₀, w, hw, hcw⟩
        · rw [List.mem_singleton.mp hB_A] at hw
          exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self, w, hw, hcw⟩
    · intro σ τ; constructor
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · rcases List.mem_append.mp hB with hB_rw | hB_A
          · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
            obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
            exact .inr ⟨C₀, List.mem_append_left _ hC₀, w, hw, hcw⟩
          · rw [List.mem_singleton.mp hB_A] at hw
            exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self, w, hw, hcw⟩
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · rcases List.mem_append.mp hB with hB₀ | hB_A
          · exact .inr ⟨(B.rewriteWaitsOn A.absId A₀.absId).rewriteWaitsOn A.absId A₁.absId,
              List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨B, hB₀, rfl⟩, rfl⟩),
              w, hw, hcw⟩
          · rw [List.mem_singleton.mp hB_A] at hw
            exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self, w, hw, hcw⟩
  have hwf' := nestedReorgBaseWF_of_stateRel hwf hrel_step hsym' hproj' hwf_wo' hwf_pp'
    (fun B hB w hw => by
      rcases List.mem_append.mp hB with hB_rw | hB_A
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
        exact hwf.absNoNestedRef C₀ (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1 w hw
      · rw [List.mem_singleton.mp hB_A] at hw
        rcases MergeAbs.vals_subset hm hw with hw₀ | hw₁
        · exact hwf.absNoNestedRef A₀ hmem₀ w hw₀
        · exact hwf.absNoNestedRef A₁ hmem₁ w hw₁)
  have hctx' : NestedCtxWF ctx' := hctx_eq ▸ hctx.mergeWaitsCtx A₀ A₁ A
  have hpin' := extSymCtxPin_mergeAbsWaits hpin hwf.wf.allUniqueAbs hA₀ hA₁ hm
  imodintro
  iexists ρ', ctx'
  isplitl []; · ipureintro; exact ⟨hwf', hctx'⟩
  isplitr [Hwp']
  · unfold OwnStateNestedBaseFrameAt
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin'
    · iexact Hst'
  · iexact Hwp'

private theorem stateRel_mergeParentChildWaits_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} {A₀ A₁ A' : RegionAbs} {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hchild : A₁.absId ∈ A₀.waitsOn)
    (huniqW : A₀.waitsOn.Nodup)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hm : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId)
    (hnoDupShr : ∀ ℓ, A₁.containsBorrowShrRes ℓ = Bool.true → A'.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A'.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A'.containsLoan ℓ = Bool.false)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A'.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      AbsProj.projLoans σ τ₀ R₀ ∉ A'.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A'.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : A₀.uniqProjCancel A₁ = Bool.true)
    (hnoOtherWaiter₁ : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn)
    (hnoReach₁₀ : Ω_l.waitsReachable A₁.absId A₀.absId = Bool.false)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A'.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A'.containsLoanMut ℓ = Bool.true) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (synthesizeMergeParentChildITree Ω_l A₀ A₁ { A' with edgeOutTys := A₀.edgeOutTys } k_r ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF
          (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs
            { A' with edgeOutTys := A₀.edgeOutTys }) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs
            { A' with edgeOutTys := A₀.edgeOutTys }) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  let A : RegionAbs := { A' with edgeOutTys := A₀.edgeOutTys }
  let Ω_r : State :=
    (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs A)
  have hrel_step : StateRelITree Ω_l Ω_r k_r (synthesizeMergeParentChildITree Ω_l A₀ A₁ A k_r) :=
    .mergeParentChildWaits hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hm huniq₀ huniq₁ hfreshAbs
      hnoDupShr hnoDupMut hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoOtherWaiter₁ hdisjWaits hnoReach₁₀ hnoCancelBorrow hnoCancelLoan
  have hmem₀ := List.mem_of_find?_eq_some hA₀
  have hmem₁ := List.mem_of_find?_eq_some hA₁
  have hdisjProjLoans := hwf.projWF.mergeAbs_disj_projLoansData hmem₀ hmem₁ hne
  iintro Hfr Hwp
  iapply LLBC.Iris.fupd_LUpd
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      %edges, %hpin, %hmeta, Henv, Habs, Hpool, Hsb⟩
  ihave Hst : OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool Hsb]
  · unfold OwnStateNested; iexists edges; isplitl []; · ipureintro; exact hmeta
    · iframe Henv Habs Hpool Hsb
  have hmw := stateRel_mergeParentChildWaits_sound (GF := GF) (γt := γt) (M := E) (R := R)
      (L := L) (S := S) (S_sym := S_sym) (uMap := uMap) (bMap := bMap) (ctx := ctx)
      (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (fracsAbsReq := fracsReq)
      (fracsAbsOut := fracsOut) (f_pool := f_pool) (qTargets := qTargets) (ls_pool := ls_pool)
      (L_ext := L_ext) (S_ext := S_ext) (Ω_l := Ω_l) (ρ := ρ) (A₀ := A₀) (A₁ := A₁) (A' := A')
      (k_r := k_r) (Φ_fail := Φ_fail) (Φ := Φ)
      hwf.uniqueLoanShr hwf.wf.uniqueLoanMut hwf.wf.uniqueBorrowMut
      hwf.waitsOnWF hwf.pendingProjWF hwf.projWF.inSlotNodup hwf.projWF.outSlotNodup
      hwf.pendingProjSlotWF.inSlotNodup hwf.pendingProjSlotWF.outSlotNodup
      hdisjProjLoans hctx.hresLoan_indep hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hm
      huniq₀ huniq₁ hfreshAbs hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoOtherWaiter₁ hdisjWaits hnoReach₁₀ hnoCancelBorrow hnoCancelLoan
  ihave Hmw := hmw $$ Hst Hwp
  imod Hmw with
    ⟨%ctx', %ρ', %fracsReq', %fracsOut', ⟨%hwf_wo', %hwf_pp', %hρ_vars, %hctx_eq⟩, Hst', Hwp'⟩
  have hsym' : StateSymWT Ω_r ρ' := by
    intro σ τ hc
    have hc_l : stateContainsSymWithTy Ω_l σ τ := by
      rcases hc with ⟨id, w, hg, hc⟩ | ⟨B, hB, w, hw, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · rcases List.mem_append.mp hB with hB_rw | hB_A
        · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
          obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
          exact .inr ⟨C₀, (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1, w, hw, hc⟩
        · rcases List.mem_singleton.mp hB_A with rfl
          rcases MergeAbs.vals_subset hm hw with hw₀ | hw₁
          · exact .inr ⟨A₀, hmem₀, w, hw₀, hc⟩
          · exact .inr ⟨A₁, hmem₁, w, hw₁, hc⟩
    obtain ⟨hv, hget, hty⟩ := hwf.symWT σ τ hc_l
    exact ⟨hv, by simpa [SemEnv.getVar, hρ_vars] using hget, hty⟩
  have hproj' : StateProjWF Ω_r := by
    let f_er : RegionAbs → RegionAbs := fun B =>
      if B.absId == A₀.absId then { B with waitsOn := A₀.waitsOn.erase A₁.absId } else B
    let A₀_er : RegionAbs := f_er A₀
    let Ω_er : State := { Ω_l with abs := Ω_l.abs.map f_er }
    have hf_id : ∀ B, (f_er B).absId = B.absId := fun B => by dsimp only [f_er]; split <;> rfl
    have hf_projs : ∀ B, (f_er B).projs = B.projs := fun B => by dsimp only [f_er]; split <;> rfl
    have hf_vals : ∀ B, (f_er B).vals = B.vals := fun B => by dsimp only [f_er]; split <;> rfl
    have hmap_er_projs :
        Ω_er.abs.map (fun A => (A.absId, A.projs)) = Ω_l.abs.map (fun A => (A.absId, A.projs)) := by
      simp only [Ω_er, List.map_map, Function.comp_def]
      congr 1; funext B; rw [hf_id B, hf_projs B]
    have hmem_er_iff : ∀ σ, σ ∈ stateValSymBs Ω_er ↔ σ ∈ stateValSymBs Ω_l := by
      intro σ; rw [mem_stateValSymBs_iff, mem_stateValSymBs_iff]; constructor
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
          exact .inr ⟨C, hC, w, (hf_vals C ▸ hw), hcw⟩
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · exact .inr ⟨f_er B, List.mem_map.mpr ⟨B, hB, rfl⟩, w, (hf_vals B).symm ▸ hw, hcw⟩
    have hsb_er_iff : ∀ σ τ, stateContainsSymBWithTy Ω_er σ τ ↔ stateContainsSymBWithTy Ω_l σ τ := by
      intro σ τ; constructor
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
          exact .inr ⟨C, hC, w, (hf_vals C ▸ hw), hcw⟩
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · exact .inr ⟨f_er B, List.mem_map.mpr ⟨B, hB, rfl⟩, w, (hf_vals B).symm ▸ hw, hcw⟩
    have hproj_er : StateProjWF Ω_er :=
      StateProjWF.of_projs_preserved hwf.projWF hmap_er_projs
        (fun B hB => by
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
          have hin : (f_er C).inSlotData = C.inSlotData := by
            simp only [f_er]; split <;> rfl
          simpa only [hin] using hwf.projWF.inSlotNodup C hC)
        (fun B hB => by
          obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
          have hout : (f_er C).outSlotData = C.outSlotData := by
            simp only [f_er]; split <;> rfl
          simpa only [hout] using hwf.projWF.outSlotNodup C hC)
        (fun σ hm => (hmem_er_iff σ).mp hm)
        (fun σ τ => hsb_er_iff σ τ)
    have hall_er : Ω_er.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      have : Ω_er.abs.map RegionAbs.absId = Ω_l.abs.map RegionAbs.absId := by
        simp only [Ω_er, List.map_map, Function.comp_def]
        congr 1; funext B; exact hf_id B
      rw [this]; exact hwf.wf.allUniqueAbs
    have hA₀_er : Ω_er.findAbs? A₀_er.absId = some A₀_er := by
      rw [State.findAbs?, show Ω_er.abs = Ω_l.abs.map f_er from rfl, List.find?_map]
      have hf : ((fun B => B.absId == A₀_er.absId) ∘ f_er) = (fun B => B.absId == A₀.absId) := by
        funext B; dsimp only [Function.comp_def]; rw [hf_id B, hf_id A₀]
      rw [hf]
      simpa [State.findAbs?] using congrArg (Option.map f_er) hA₀
    have hA₁_er : Ω_er.findAbs? A₁.absId = some A₁ := by
      rw [State.findAbs?, show Ω_er.abs = Ω_l.abs.map f_er from rfl, List.find?_map]
      have hf : ((fun B => B.absId == A₁.absId) ∘ f_er) = (fun B => B.absId == A₁.absId) := by
        funext B; dsimp only [Function.comp_def]; rw [hf_id B]
      rw [hf, show Ω_l.abs.find? (fun B => B.absId == A₁.absId) = some A₁ from hA₁]
      simp [f_er, hne.symm]
    have habsLM_er : ∀ ℓ, Ω_er.absCountLoanMut ℓ = Ω_l.absCountLoanMut ℓ := fun ℓ => by
      simp only [State.absCountLoanMut, Ω_er, List.map_map, Function.comp_def]
      congr 2; funext B; dsimp only [f_er]; split <;> rfl
    have habsBM_er : ∀ ℓ, Ω_er.absCountBorrowMut ℓ = Ω_l.absCountBorrowMut ℓ := fun ℓ => by
      simp only [State.absCountBorrowMut, Ω_er, List.map_map, Function.comp_def]
      congr 2; funext B; dsimp only [f_er]; split <;> rfl
    have hulm_er : Ω_er.UniqueLoanMut := fun ℓ => by
      obtain ⟨h1, h2, h3, h4⟩ := hwf.wf.uniqueLoanMut ℓ
      exact ⟨h1, h2, habsLM_er ℓ ▸ h3, habsLM_er ℓ ▸ h4⟩
    have hubm_er : Ω_er.UniqueBorrowMut := fun ℓ => by
      obtain ⟨h1, h2, h3, h4⟩ := hwf.wf.uniqueBorrowMut ℓ
      exact ⟨h1, h2, habsBM_er ℓ ▸ h3, habsBM_er ℓ ▸ h4⟩
    have hm_er : MergeAbs A₀_er A₁ A' := by simpa [A₀_er, f_er] using hm
    have hpb_er : A₀_er.projBorrowsData = A₀.projBorrowsData := by
      dsimp only [A₀_er, f_er]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
    have hpm := StateProjWF.preserves_mergeAbs hall_er hulm_er hubm_er hproj_er
      hA₀_er hA₁_er (by rw [hf_id A₀]; exact hne) hm_er (by simpa [hpb_er] using hdisjProjBorrows)
    have hrem_er : (Ω_er.removeAbs A₀_er.absId).removeAbs A₁.absId =
        (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId := by
      simp only [State.removeAbs, Ω_er]
      have hfil : ∀ l : List RegionAbs,
          (l.map f_er).filter (fun A => A.absId != A₀_er.absId) =
            l.filter (fun A => A.absId != A₀.absId) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, List.filter_cons, hf_id x]
          by_cases hx : (x.absId != A₀_er.absId) = true
          · have hne0 : (x.absId == A₀.absId) = Bool.false := by
              rw [hf_id A₀] at hx; simpa [bne] using hx
            have hfx : f_er x = x := by
              dsimp only [f_er]; simp only [hne0, Bool.false_eq_true, ↓reduceIte]
            have hx' : (x.absId != A₀.absId) = true := hf_id A₀ ▸ hx
            simp only [hx, hx', hfx, ↓reduceIte, ih]
          · have hx' : (x.absId != A₀.absId) = Bool.false := by
              rw [← hf_id A₀]; exact Bool.eq_false_iff.mpr hx
            simp only [hx, hx', Bool.false_eq_true, ↓reduceIte, ih]
      rw [hfil Ω_l.abs]
    refine StateProjWF.of_projs_preserved hpm ?_ ?_ ?_ ?_ ?_
    · rw [hrem_er]; simp [Ω_r, State.pushAbs, State.rewriteWaitsOnAll, RegionAbs.rewriteWaitsOn,
        List.map_map, Function.comp_def, A]
    · intro B hB
      rcases List.mem_append.mp hB with hB_rw | hB_A
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
        exact hwf.projWF.inSlotNodup C₀ (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1
      · rw [List.mem_singleton.mp hB_A]
        exact hpm.inSlotNodup A' (List.mem_append_right _ List.mem_cons_self)
    · intro B hB
      rcases List.mem_append.mp hB with hB_rw | hB_A
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
        exact hwf.projWF.outSlotNodup C₀ (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1
      · rw [List.mem_singleton.mp hB_A]
        exact hpm.outSlotNodup A' (List.mem_append_right _ List.mem_cons_self)
    · intro σ hmem
      rw [mem_stateValSymBs_iff] at hmem ⊢
      rcases hmem with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
      · exact .inl ⟨id, w, hg, hcw⟩
      · rcases List.mem_append.mp hB with hB_rw | hB_A
        · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
          obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
          exact .inr ⟨C₀, List.mem_append_left _ (hrem_er ▸ hC₀), w, hw, hcw⟩
        · rw [List.mem_singleton.mp hB_A] at hw
          exact .inr ⟨A', List.mem_append_right _ List.mem_cons_self, w, hw, hcw⟩
    · intro σ τ; constructor
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · rcases List.mem_append.mp hB with hB_rw | hB_A
          · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
            obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
            exact .inr ⟨C₀, List.mem_append_left _ (hrem_er ▸ hC₀), w, hw, hcw⟩
          · rw [List.mem_singleton.mp hB_A] at hw
            exact .inr ⟨A', List.mem_append_right _ List.mem_cons_self, w, hw, hcw⟩
      · rintro (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩)
        · exact .inl ⟨id, w, hg, hcw⟩
        · rcases List.mem_append.mp hB with hB₀ | hB_A
          · exact .inr ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
              List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨B, hrem_er ▸ hB₀, rfl⟩, rfl⟩), w, hw, hcw⟩
          · rw [List.mem_singleton.mp hB_A] at hw
            exact .inr ⟨A, List.mem_append_right _ List.mem_cons_self, w, hw, hcw⟩
  have hwf' := nestedReorgBaseWF_of_stateRel hwf hrel_step hsym' hproj' hwf_wo' hwf_pp'
    (fun B hB w hw => by
      rcases List.mem_append.mp hB with hB_rw | hB_A
      · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp hB_rw
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC₁
        exact hwf.absNoNestedRef C₀ (List.mem_filter.mp (List.mem_filter.mp hC₀).1).1 w hw
      · rw [List.mem_singleton.mp hB_A] at hw
        rcases MergeAbs.vals_subset hm hw with hw₀ | hw₁
        · exact hwf.absNoNestedRef A₀ hmem₀ w hw₀
        · exact hwf.absNoNestedRef A₁ hmem₁ w hw₁)
  have hctx' : NestedCtxWF ctx' := hctx_eq ▸ hctx.mergeParentChildCtx A₀ A₁ A
  have hpin' := extSymCtxPin_mergeParentChildWaits hpin hwf.wf.allUniqueAbs hA₀ hA₁ hm
  imodintro
  iexists ρ', ctx'
  isplitl []; · ipureintro; exact ⟨hwf', hctx'⟩
  isplitr [Hwp']
  · unfold OwnStateNestedBaseFrameAt
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq', fracsOut', f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin'
    · iexact Hst'
  · iexact Hwp'

private theorem stateRel_joinNestedMutBor_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l Ω_mid : State} {ρ : SemEnv Eff} {h : Hole} {ℓ₀ ℓ_pp : Loan} {v₀ : Val}
    {σ_pp : SymId} {τ_in : Ty} {id_outer id_pipe id_main : AbsId}
    {regions_outer : List RegionVar} {As : List RegionAbs}
    {k_r : ContITree Eff R} {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v₀))
    (hbor : τ_in.hasBorrows = Bool.true)
    (hflat : τ_in.flatMut = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hmutPlain : v₀.mutBorrowPayloadsPlain = Bool.true)
    (hfreshLoan : Ω_l.FreshLoan ℓ_pp)
    (hfreshSym : Ω_l.FreshSym σ_pp)
    (hupd : Ω_l.update h (.borrowMut ℓ_pp (.symB σ_pp τ_in)) = some Ω_mid)
    (htoAbs : ToAbs v₀ As)
    (he : HoleOrValITree Ω_l h v₀ f_v)
    (hfreshOuter : Ω_mid.FreshAbsId id_outer)
    (hfreshPipe : Ω_mid.FreshAbsId id_pipe)
    (hfreshMain : Ω_mid.FreshAbsId id_main)
    (hne_op : id_outer ≠ id_pipe) (hne_om : id_outer ≠ id_main) (hne_pm : id_pipe ≠ id_main)
    (hsize : v₀.sizeof = τ_in.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_l v₀) τ_in)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnoRefInRef : τ_in.noRefInRef = Bool.true)
    (hnoSymB : v₀.hasNoSymB = Bool.true)
    (haddr : h.hasLLBCAddr = Bool.true)
    (hnr : τ_in.noRawPtrRegions = Bool.true)
    (hmove : v₀.canMove = Bool.true)
    (hnoStaticReg : regions_outer.contains staticRegion = Bool.false)
    (hnoStaticTy : τ_in.containsRegion staticRegion = Bool.false) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail
        (synthesizeJoinNestedMutBorITree ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer v₀ As f_v k_r ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF
          (((Ω_mid.pushAbs
            { absId := id_outer, regions := regions_outer,
              vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
              edgeOutTys := [(id_pipe, [])] }).pushAbs
            { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
              projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                       τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
              waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
            { absId := id_main, regions := τ_in.distinctRegions,
              vals := As.flatMap RegionAbs.vals,
              projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
              waitsOn := [id_pipe] }) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          (((Ω_mid.pushAbs
            { absId := id_outer, regions := regions_outer,
              vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
              edgeOutTys := [(id_pipe, [])] }).pushAbs
            { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
              projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                       τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
              waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
            { absId := id_main, regions := τ_in.distinctRegions,
              vals := As.flatMap RegionAbs.vals,
              projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
              waitsOn := [id_pipe] }) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  have hrel_step : StateRelITree Ω_l
      (((Ω_mid.pushAbs
        { absId := id_outer, regions := regions_outer,
          vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
          edgeOutTys := [(id_pipe, [])] }).pushAbs
        { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
          projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                   τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
          waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
        { absId := id_main, regions := τ_in.distinctRegions,
          vals := As.flatMap RegionAbs.vals,
          projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
          waitsOn := [id_pipe] })
      k_r (synthesizeJoinNestedMutBorITree ℓ₀ ℓ_pp σ_pp τ_in id_outer id_pipe id_main regions_outer v₀ As f_v k_r) :=
    .joinNestedMutBor hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs he
      hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm hsize hty huniq hnoRefInRef hnoSymB haddr hnr hmove
      hnoStaticReg hnoStaticTy
  iintro Hfr Hwp
  iapply LLBC.Iris.fupd_LUpd
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      %edges, %hpin, %hmeta, Henv, Habs, Hpool, Hsb⟩
  ihave Hst : OwnStateNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool Hsb]
  · unfold OwnStateNested; iexists edges; isplitl []; · ipureintro; exact hmeta
    · iframe Henv Habs Hpool Hsb
  have hj := stateRel_joinNestedMutBor_sound (GF := GF) (γt := γt) (M := E) (R := R)
      (L := L) (S := S) (S_sym := S_sym) (uMap := uMap) (bMap := bMap) (ctx := ctx)
      (fracsEnv := fracsEnv) (loanFracsEnv := loanFracsEnv) (fracsAbsReq := fracsReq)
      (fracsAbsOut := fracsOut) (f_pool := f_pool) (qTargets := qTargets) (ls_pool := ls_pool)
      (L_ext := L_ext) (S_ext := S_ext) (Ω_l := Ω_l) (Ω_mid := Ω_mid) (ρ := ρ)
      (regions_outer := regions_outer) (k_r := k_r) (Φ_fail := Φ_fail) (Φ := Φ)
      hwf.wf.uniqueBorrowMut hwf.uniqueLoanShr hwf.wf.sharedLoansTyped
      hwf.loanShrClean hwf.envBorrowsHaveLoan hwf.waitsOnWF hwf.pendingProjWF hctx
      hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs he
      hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm hsize hty huniq hnoRefInRef hnoSymB haddr hnr hmove
      hnoStaticReg hnoStaticTy
  ihave Hj := hj $$ Hst Hwp
  imod Hj with
    ⟨%L', %S_sym', %ctx', %ρ', %fracsEnv', %fracsReq', %fracsOut', %f_pool',
      ⟨%hwf_wo', %hwf_pp', %hctx', %hctx'_other, %hctx'_new, %hρ'_back, %hρ'_sym, %hρ'_id, %hL'_ne⟩,
      Hst', Hwp'⟩
  icases OwnStateNested.extract_envSymWT $$ Hst' with ⟨%henvWT', Hst'⟩
  let Ω_r := (((Ω_mid.pushAbs
      { absId := id_outer, regions := regions_outer,
        vals := [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in], projs := [], waitsOn := [],
        edgeOutTys := [(id_pipe, [])] }).pushAbs
      { absId := id_pipe, regions := τ_in.distinctRegions, vals := [],
        projs := τ_in.distinctRegions.map (fun r => .pendingProjLoans ℓ₀ τ_in [r]) ++
                 τ_in.distinctRegions.map (fun r => .pendingProjBorrows ℓ_pp τ_in [r]),
        waitsOn := [id_outer], edgeOutTys := [(id_main, [])] }).pushAbs
      { absId := id_main, regions := τ_in.distinctRegions,
        vals := As.flatMap RegionAbs.vals,
        projs := As.flatMap RegionAbs.projs ++ τ_in.distinctRegions.map (fun r => .projLoans σ_pp τ_in [r]),
        waitsOn := [id_pipe] })
  have hsym' : StateSymWT Ω_r ρ' := by
    intro σ τ hc
    rcases hc with ⟨id, w, hg, hc⟩ | ⟨B, hB, w, hw, hc⟩
    · exact henvWT' id w hg σ τ hc
    · have habs_mid : Ω_mid.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
      obtain ⟨id_r, v_r, _, _, hget_r, hvl_r, _, _⟩ := state_update_nonAbs_spec_cn hnotInAbs hlook hupd
      simp only [Ω_r, State.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
      have hnf : ¬ Ω_l.FreshSym σ ∧ stateContainsSymWithTy Ω_l σ τ := by
        rcases hB with ((hB₀ | rfl) | rfl) | rfl
        · exact ⟨fun hf => hf (.inr ⟨B, hB₀, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨w, hw, containsSym_of_valContainsSymWithTy hc⟩⟩),
            .inr ⟨B, hB₀, w, hw, hc⟩⟩
        · simp at hw; rcases hw with rfl | rfl <;> simp [valContainsSymWithTy] at hc
        · cases hw
        · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
          have hcv := (toAbs_vals_mem_props htoAbs).1 C hC w hwC σ τ hc
          have hcs := containsSym_of_valContainsSymWithTy hcv
          exact ⟨fun hf => hf (.inl ⟨id_r, v_r, hget_r,
              Val.containsSym_of_lookup hvl_r (by simp [Val.containsSym, hcs])⟩),
            stateContainsSymWithTy_of_lookup hlook (by simp [valContainsSymWithTy, hcv])⟩
      obtain ⟨hv, hget, hty_σ⟩ := hwf.symWT σ τ hnf.2
      exact ⟨hv, by simpa [SemEnv.getVar, (hρ'_sym σ hnf.1).1] using hget, hty_σ⟩
  have hproj' : StateProjWF Ω_r := stateProjWF_joinNestedMutBor (id_outer := id_outer)
    (id_pipe := id_pipe) (id_main := id_main) (regions_outer := regions_outer)
    hwf.wf hwf.projWF hnotInAbs hlook hfreshLoan hfreshSym hupd htoAbs hmove hnoSymB hmutPlain hnoRefInRef
  have habs' : ∀ B ∈ Ω_r.abs, ∀ w ∈ B.vals, absValNoNestedRef w = Bool.true := fun B hB w hw => by
    have habs_mid : Ω_mid.abs = Ω_l.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
    simp only [Ω_r, State.pushAbs, habs_mid, List.mem_append, List.mem_singleton] at hB
    rcases hB with ((hB₀ | rfl) | rfl) | rfl
    · exact hwf.absNoNestedRef B hB₀ w hw
    · simp at hw
      rcases hw with rfl | rfl <;> rfl
    · cases hw
    · obtain ⟨D, hD, hwD⟩ := List.mem_flatMap.mp hw
      have hno_outer : v₀.hasOuterLoan = Bool.false := by
        have haux : ∀ u : Val, u.canMove = Bool.true → u.hasOuterLoan = Bool.false := fun u hu => by
          induction u <;> simp_all [Val.canMove, Val.canTakeMutBor, Val.hasOuterLoan]
        exact haux v₀ hmove
      have hnn_toAbs : ∀ {u : Val} {Bs : List RegionAbs}, ToAbs u Bs → u.hasOuterLoan = Bool.false →
          ∀ E ∈ Bs, ∀ x ∈ E.vals, absValNoNestedRef x = Bool.true := by
        intro u Bs hu hu_no
        induction hu with
        | empty => intro _ hE; cases hE
        | plain _ _ hpl _ =>
          intro E hE x hx
          rcases List.mem_singleton.mp hE with rfl
          rcases List.mem_singleton.mp hx with rfl
          exact absValNoNestedRef_of_isPlainVal hpl
        | sharedBorrow =>
          intro E hE x hx
          rcases List.mem_singleton.mp hE with rfl
          rcases List.mem_singleton.mp hx with rfl
          rfl
        | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hu_no
        | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hu_no)
        | pair _ _ _ ihl ihr =>
          simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hu_no
          intro E hE; rcases List.mem_append.mp hE with hl | hr
          · exact ihl hu_no.1 E hl
          · exact ihr hu_no.2 E hr
        | @mutBorrow ℓ₁ v₁ As₀ _ _ τ₀ hnb hinner _ _ _ _ _ =>
          have hnn_noBor : ∀ {z : Val} {Zs : List RegionAbs}, ToAbs z Zs → z.hasNoBorrowsOrBot = Bool.true →
              ∀ E ∈ Zs, ∀ x ∈ E.vals, absValNoNestedRef x = Bool.true := by
            have hnb_abs : ∀ z : Val, z.hasNoBorrowsOrBot = Bool.true → absValNoNestedRef z = Bool.true := fun z hz => by
              induction z <;> simp_all [Val.hasNoBorrowsOrBot, absValNoNestedRef]
            intro z Zs hz hzb
            induction hz with
            | empty => intro _ hE; cases hE
            | plain _ _ hpl _ =>
              intro E hE x hx
              rcases List.mem_singleton.mp hE with rfl
              rcases List.mem_singleton.mp hx with rfl
              exact absValNoNestedRef_of_isPlainVal hpl
            | sumLeft _ ih' | sumRight _ ih' => exact ih' hzb
            | pair _ _ _ ihl' ihr' =>
              simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hzb
              intro E hE; rcases List.mem_append.mp hE with hl | hr
              · exact ihl' hzb.1 E hl
              · exact ihr' hzb.2 E hr
            | sharedLoan =>
              intro E hE x hx
              rcases List.mem_singleton.mp hE with rfl
              rcases List.mem_singleton.mp hx with rfl
              exact hnb_abs _ hzb
            | mutLoan =>
              intro E hE x hx
              rcases List.mem_singleton.mp hE with rfl
              rcases List.mem_singleton.mp hx with rfl
              rfl
            | sharedBorrow | mutBorrow | symB => cases hzb
          intro E hE x hx
          rcases List.mem_singleton.mp hE with rfl
          rcases List.mem_cons.mp hx with rfl | hx_in
          · rfl
          · obtain ⟨F, hF, hxF⟩ := List.mem_flatMap.mp hx_in
            exact hnn_noBor hinner hnb F hF x hxF
        | symB =>
          intro E hE x hx
          rcases List.mem_singleton.mp hE with rfl
          cases hx
      exact hnn_toAbs htoAbs hno_outer D hD w hwD
  have hwf' := nestedReorgBaseWF_of_stateRel hwf hrel_step hsym' hproj' hwf_wo' hwf_pp' habs'
  have hpin' := extSymCtxPin_joinNestedMutBor (id_outer := id_outer) (id_pipe := id_pipe)
    (id_main := id_main) (regions_outer := regions_outer) hpin hnotInAbs hlook hfreshSym hupd htoAbs
    hmove hnoSymB hmutPlain (fun σ hnf => (hρ'_sym σ hnf).2)
  imodintro
  iexists ρ', ctx'
  isplitl []; · ipureintro; exact ⟨hwf', hctx'⟩
  isplitr [Hwp']
  · unfold OwnStateNestedBaseFrameAt
    iexists L', S, S_sym', uMap, fracsEnv', loanFracsEnv, fracsReq', fracsOut', f_pool', ls_pool
    isplitl []; · ipureintro; exact hpin'
    · iexact Hst'
  · iexact Hwp'

private theorem stateRel_absTaintNoPureShr_nested_frame_sound {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hA : Ω_l.findAbs? A.absId = some A)
    (hfalse : A.noPureShr = Bool.false)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hnoPureWaiter : ∀ C ∈ Ω_l.abs, A.absId ∈ C.waitsOn → C.noPureShr = Bool.true)
    (hnotStatic : A.isStatic = Bool.false)
    {S_sym_ext : SymCtx} :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      ⌜NestedReorgBaseWF (Ω_l.updateAbsNoPureShr A.absId Bool.true) ρ⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsNoPureShr A.absId Bool.true) ρ S_sym_ext := by
  let Ω_r := Ω_l.updateAbsNoPureShr A.absId Bool.true
  let upd : RegionAbs → RegionAbs := fun B =>
    if B.absId == A.absId then { B with noPureShr := Bool.true } else B
  have hupd_vals : ∀ B, (upd B).vals = B.vals := fun B => by dsimp only [upd]; split <;> rfl
  have hupd_projs : ∀ B, (upd B).projs = B.projs := fun B => by dsimp only [upd]; split <;> rfl
  have hupd_id : ∀ B, (upd B).absId = B.absId := fun B => by dsimp only [upd]; split <;> rfl
  iintro Hfr
  icases OwnStateNestedBaseFrameAt.destr $$ Hfr with
    ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
      %edges, %hpin, %hmeta, Henv, Habs, Hpool, Hsb⟩
  ihave Hst : OwnStateNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv
      fracsReq fracsOut f_pool qTargets ls_pool L_ext S_ext Ω_l ρ $$ [Henv Habs Hpool Hsb]
  · unfold OwnStateNested; iexists edges; isplitl []; · ipureintro; exact hmeta
    · iframe Henv Habs Hpool Hsb
  ihave Hst' := (stateRel_absTaintNoPureShr_nested_sound (A := A) hwf.waitsOnWF hwf.pendingProjWF
    hA huniq hnotStatic) $$ Hst
  icases Hst' with ⟨⟨%hwf_wo', %hwf_pp'⟩, Hst'⟩
  have hpin' : ExtSymCtxPin S_sym_ext S_sym Ω_r := by
    intro σ sr hs
    obtain ⟨⟨B, hB, τ, R, hpb⟩, hno_pl, hno_vs, hS⟩ := hpin σ sr hs
    refine ⟨⟨upd B, List.mem_map.mpr ⟨B, hB, rfl⟩, τ, R, hupd_projs B ▸ hpb⟩, ?_, ?_, hS⟩
    · intro C hC p hp hpl
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      exact hno_pl C₀ hC₀ p (hupd_projs C₀ ▸ hp) hpl
    · intro hvs
      apply hno_vs
      rcases hvs with h_env | ⟨C, hC, hvc⟩
      · exact .inl h_env
      · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        rw [RegionAbs.containsValsSym, hupd_vals C₀] at hvc
        exact .inr ⟨C₀, hC₀, hvc⟩
  have hsym' : StateSymWT Ω_r ρ := by
    intro σ τ hc
    apply hwf.symWT σ τ
    rcases hc with h_env | ⟨B, hB, w, hw, hwc⟩
    · exact .inl h_env
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact .inr ⟨B₀, hB₀, w, hupd_vals B₀ ▸ hw, hwc⟩
  have hproj' : StateProjWF Ω_r := by
    refine StateProjWF.of_projs_preserved hwf.projWF ?_ ?_ ?_ ?_ ?_
    · simp only [Ω_r, State.updateAbsNoPureShr, List.map_map, Function.comp_def]
      congr 1; funext B; rw [hupd_id B, hupd_projs B]
    · intro B hB; obtain ⟨B₀, hB₀, hEq⟩ := List.mem_map.mp hB
      split at hEq <;> subst hEq <;> exact hwf.projWF.inSlotNodup B₀ hB₀
    · intro B hB; obtain ⟨B₀, hB₀, hEq⟩ := List.mem_map.mp hB
      split at hEq <;> subst hEq <;> exact hwf.projWF.outSlotNodup B₀ hB₀
    · intro σ hm
      rw [mem_stateValSymBs_iff] at hm ⊢
      rcases hm with h_env | ⟨B, hB, w, hw, hwc⟩
      · exact .inl h_env
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact .inr ⟨B₀, hB₀, w, hupd_vals B₀ ▸ hw, hwc⟩
    · intro σ τ; constructor
      · rintro (h_env | ⟨B, hB, w, hw, hwc⟩)
        · exact .inl h_env
        · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          exact .inr ⟨B₀, hB₀, w, hupd_vals B₀ ▸ hw, hwc⟩
      · rintro (h_env | ⟨B₀, hB₀, w, hw, hwc⟩)
        · exact .inl h_env
        · exact .inr ⟨upd B₀, List.mem_map.mpr ⟨B₀, hB₀, rfl⟩, w, (hupd_vals B₀).symm ▸ hw, hwc⟩
  have habs' : ∀ B ∈ Ω_r.abs, ∀ w ∈ B.vals, absValNoNestedRef w = Bool.true := by
    intro B hB w hw
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    exact hwf.absNoNestedRef B₀ hB₀ w (hupd_vals B₀ ▸ hw)
  have hwf' := nestedReorgBaseWF_of_stateRel hwf
    (.absTaintNoPureShr (R := Unit) (k_r := fun _ => LeanDev.ITree.ITree.ret ())
      hA hfalse huniq hnoPureWaiter hnotStatic) hsym' hproj' hwf_wo' hwf_pp' habs'
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin'
  · iexact Hst'

private theorem stateRel_refl_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω : State} {ρ : SemEnv Eff} (hwf : NestedReorgBaseWF Ω ρ)
    {k : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF} :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k ρ') Φ) := by
  unfold LLBC.Iris.LUpd
  iintro Hfr Hwp Hth; imodintro; isplitl [Hth]; · iexact Hth
  iexists ρ, ctx; isplitl []; · ipureintro; exact ⟨hwf, hctx⟩
  · iframe Hfr Hwp

private theorem stateRel_trans_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω₀ Ω₁ Ω₂ : State} {ρ : SemEnv Eff} (hwf : NestedReorgBaseWF Ω₀ ρ)
    {k₀ k₁ k₂ : ContITree Eff R} {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (ih₀₁ : ∀ {ρ ctx}, NestedReorgBaseWF Ω₀ ρ → NestedCtxWF ctx →
      ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₀ ρ) Φ -∗
        LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₁ ρ' ∧ NestedCtxWF ctx'⌝ ∗
          OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₁ ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₁ ρ') Φ))
    (ih₁₂ : ∀ {ρ ctx}, NestedReorgBaseWF Ω₁ ρ → NestedCtxWF ctx →
      ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₁ ρ S_sym_ext -∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₁ ρ) Φ -∗
        LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₂ ρ' ∧ NestedCtxWF ctx'⌝ ∗
          OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₂ ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₂ ρ') Φ)) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω₀ ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₀ ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω₂ ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω₂ ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k₂ ρ') Φ) := by
  unfold LLBC.Iris.LUpd
  iintro Hfr Hwp Hth
  have ih1 := ih₀₁ hwf hctx
  unfold LLBC.Iris.LUpd at ih1
  ihave Hres1 := ih1 $$ Hfr Hwp Hth
  imod Hres1 with ⟨Hth, %ρ₁, %ctx₁, %⟨hwf₁, hctx₁⟩, Hfr₁, Hwp₁⟩
  have ih2 := ih₁₂ hwf₁ hctx₁
  unfold LLBC.Iris.LUpd at ih2
  iapply ih2 $$ Hfr₁ Hwp₁ Hth

private theorem stateRel_toAbs_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    {u : Unnamed} {v : Val} {As : List RegionAbs} {k_r k_l : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hlook : Ω_l (.unnamed u) = some v)
    (htoAbs : ToAbsITree (fun ρ => match ρ.getVar (.anon u) with
      | some dv => LeanDev.ITree.ITree.ret dv | none => LeanDev.ITree.ITree.ub) v As k_r k_l)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  have hfresh_ids : ∀ id ∈ As.map RegionAbs.absId, Ω_l.FreshAbsId id := fun id hid => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hid
    exact hfresh A hA
  exact lift_LUpd_freshList hctx hwf.waitsOnWF hfresh_ids
    (stateRel_toAbs_nested_sound hsub hwf hlook htoAbs hnodup hfresh hnonNested
      fun A hA => rbFreshCtxList_eq_of_mem ctx (List.mem_map_of_mem hA))

private theorem stateRel_mergeAbs_nested_bridge {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {ctx : NestedResCtx GF} (hctx : NestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbsITree A₀ A₁ A k_r k_l)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncanc : ∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs →
      AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : A₀.uniqProjCancel A₁ = Bool.true)
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A.containsLoanMut ℓ = Bool.true)
    (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hchild₀ : A₀.childOutTys = []) (hchild₁ : A₁.childOutTys = []) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx',
        ⌜NestedReorgBaseWF (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
          (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  exact lift_fupd_existCtx
    (stateRel_mergeAbs_nested_sound hctx hwf hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
      hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoWaiter hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁)

end NestedRouterHelpers

/-! ## Section 3: Complete Stage 1b `StateRelITree` Soundness -/

section Stage1bComplete

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-- Complete Stage 1b `StateRelITree` soundness over `NestedReorgBaseWF`,
    `OwnStateNestedBaseFrameAt`, and `NestedCtxWF`. -/
theorem stateRelITree_nested_sound {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Ω_l Ω_r : State} {k_r k_l : ContITree Eff R} {ctx : NestedResCtx GF} {ρ : SemEnv Eff}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l)
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hctx : NestedCtxWF ctx) :
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_l ρ) Φ -∗
      LLBC.Iris.LUpd γt E iprop(∃ ρ' ctx', ⌜NestedReorgBaseWF Ω_r ρ' ∧ NestedCtxWF ctx'⌝ ∗
        OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx' Ω_r ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail (k_r ρ') Φ) := by
  induction hrel generalizing ρ ctx with
  | @refl Ω k =>
    exact stateRel_refl_nested_bridge hctx hwf
  | @trans Ω₀ Ω₁ Ω₂ k₀ k₁ k₂ h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    exact stateRel_trans_nested_bridge hctx hwf ih₀₁ ih₁₂
  | @toSymbolic Ω_l Ω_r h v σ τ k_r f_v hlook hplain hfresh hupd he hsize hty huniq =>
    exact lift_fupd_sameCtx hctx
      (stateRel_toSymbolic_nested_sound hwf hlook hplain hfresh hupd he hsize hty huniq)
  | @moveValue Ω_l Ω₁ h v u τ k_r f_v hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty =>
    exact lift_LUpd_sameCtx hctx
      (stateRel_moveValue_nested_sound hwf hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh he hsize hnotBot hty)
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs hnodup hfresh hnonNested =>
    exact stateRel_toAbs_nested_bridge hsub hctx hwf hlook htoAbs hnodup hfresh hnonNested
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
      hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel hnoWaiter
      hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁ =>
    exact stateRel_mergeAbs_nested_bridge hctx hwf hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs
      hnoDupShr hnoDupMut hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoWaiter hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁
  | @mergeAbsWaits Ω_l A₀ A₁ A k_r hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
      hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel hnoBoth hdisjWaits
      hdisjPendingLoans hdisjPendingBorrows hnoReach hnoCancelBorrow hnoCancelLoan =>
    exact stateRel_mergeAbsWaits_nested_bridge hctx hwf hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs
      hnoDupShr hnoDupMut hnoUncanc hnoUncancProj hdisjProjBorrows huniqProjCancel
      hnoBoth hdisjWaits hdisjPendingLoans hdisjPendingBorrows hnoReach hnoCancelBorrow hnoCancelLoan
  | @mergeParentChildWaits Ω_l A₀ A₁ A' k_r hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hm
      huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc hnoUncancProj hdisjProjBorrows
      huniqProjCancel hnoOtherWaiter₁ hdisjWaits hnoReach₁₀ hnoCancelBorrow
      hnoCancelLoan =>
    exact stateRel_mergeParentChildWaits_nested_bridge hctx hwf hA₀ hA₁ hne hchild huniqW
      hnoPending₀ hnoPending₁ hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncanc
      hnoUncancProj hdisjProjBorrows huniqProjCancel hnoOtherWaiter₁ hdisjWaits
      hnoReach₁₀ hnoCancelBorrow hnoCancelLoan
  | @absTaintNoPureShr Ω_l A k_r hA hfalse huniq hnoPureWaiter hnotStatic =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_absTaintNoPureShr_nested_frame_sound hwf hA hfalse huniq hnoPureWaiter hnotStatic)
  | @clearAbs Ω_l A k_r hA hempty hwaits hnoWaiter huniq =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_clearAbs_nested_frame_sound hwf hA hempty hwaits hnoWaiter huniq)
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u k_r f_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr =>
    cases h with
    | abs _ _ => cases hnotInAbs
    | id id_root =>
      dsimp only
      exact stateRel_freshMutLoan_nested_bridge (h := .id id_root) hctx hwf hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr
    | step h' δ =>
      dsimp only
      exact stateRel_freshMutLoan_nested_bridge (h := .step h' δ) hctx hwf hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty hhasAddr
  | @freshSharedLoan Ω_l Ω_r h v ℓ k_r hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInShr hnotInAbs hhasAddr =>
    exact frame_LUpd_to_wp_nested hctx
      (stateRel_freshSharedLoan_nested_sound hwf hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hnotInAbs hnotInShr hhasAddr)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u k_r f_v hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInShr hnotInAbs =>
    exact lift_LUpd_sameCtx hctx
      (stateRel_reborrowMutBorrow_nested_sound hwf hlook hfreshLoan hupd hfreshAnon he hsize huniq hty hnotInAbs hnotInShr)
  | @freshSharedBorrow Ω_l h ℓ v u τ k_r f_v hlook hfreshAnon he hty =>
    exact lift_fupd_sameCtx hctx
      (stateRel_freshSharedBorrow_nested_sound hwf hfreshAnon hlook he hty)
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r f_v
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg =>
    exact lift_LUpd_rbFresh hctx absId
      (stateRel_reborrowLoan_nested_sound (γt := γt) (M := E) (R := R) (bMap := bMap)
        (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext) (S_sym_ext := S_sym_ext)
        (regions := regions) (k_r := k_r) (Φ_fail := Φ_fail) (Φ := Φ)
        hwf hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg)
  | @absEndSharedLoan Ω_l Ω_r h ℓ v k_r hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotTopStatic =>
    exact frame_fupd_to_wp_nested hctx
      (stateRel_absEndSharedLoan_nested_sound hwf hinAbs hlook hnoBor hupd hfreshLoan huniq hnoTopBsr hnotTopStatic)
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf k_r hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan =>
    exact frame_fupd_to_wp_nested hctx
      (stateRel_absEndSharedLoanDrop_nested_sound hwf hA hvals hnoBor hdrop hfreshLoan huniq hborHasLoan)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf k_r hA hvals hloan huniq =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_absEndDupSharedBorrow_nested_sound hwf hA hvals hloan huniq)
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r f_v
      hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits
      hnodupSplits hrewSplits hnoStaticReg =>
    exact lift_LUpd_rbFresh hctx absId
      (stateRel_reborrowBorrow_nested_sound (γt := γt) (M := E) (R := R) (bMap := bMap)
        (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext) (S_sym_ext := S_sym_ext)
        (regions := regions) (k_r := k_r) (Φ_fail := Φ_fail) (Φ := Φ)
        hwf hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hnoStaticReg)
  | @absClearValue Ω_l A v pre suf k_r hA hplain hvals huniq =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_absClearValue_nested_sound hwf hA hplain hvals huniq)
  | @absClearSymB Ω_l A σ τ pre suf k_r hA hvals huniq =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_absClearSymB_nested_sound hwf hA hvals huniq)
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf k_r hA hvals hplain₀ hplain₁ huniq =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_absDeconstructPair_nested_sound hwf hA hvals hplain₀ hplain₁ huniq)
  | @absDeconstructSum Ω_l A w v τ pre suf k_r hA hw hvals hplain huniq =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_absDeconstructSum_nested_sound hwf hA hw hvals hplain huniq)
  | @anonValue Ω_l u v k_r f_v hfreshAnon hclear he =>
    exact lift_fupd_sameCtx hctx
      (stateRel_anonValue_nested_sound hwf hfreshAnon hclear he)
  | @absPerm Ω_l A vals' k_r hA hperm huniq =>
    exact lift_fupd_sameCtx hctx
      (stateRel_absPerm_nested_sound hctx hwf hA hperm huniq)
  | @absPermProjs Ω_l A projs' k_r hA hperm hpendNodup huniq =>
    exact lift_fupd_sameCtx hctx
      (stateRel_absPermProjs_nested_sound hctx hwf hA hperm huniq)
  | @substLoan Ω_l ℓ_new ℓ_old k_r hfresh hvalid =>
    exact frame_ent_to_wp_nested_ctx (hctx.swapLoan ℓ_new ℓ_old)
      (stateRel_substLoan_nested_sound hwf hfresh hvalid hctx.loanChildSlot_isChildOut)
  | @botCongr Ω_l Ω_r h τ₁ τ₂ k_r hlook hupd hty huniq hnotInBor =>
    exact frame_fupd_to_wp_nested hctx
      (stateRel_botCongr_nested_sound hwf hlook hupd hty huniq hnotInBor)
  | @borrowCongr Ω_l Ω_r h ℓ τ₁ τ₂ v₁ v₂ k_r hv hlook hupd hty huniq hnotInBor =>
    exact frame_fupd_to_wp_nested hctx
      (stateRel_borrowCongr_nested_sound hwf hv hlook hupd hty huniq hnotInBor)
  | @toSymbolicWithBorrows Ω_l Ω_mid h v σ τ absId regions As k_r f_v hlook hmove hmutPlain hflat hhb
      hnotInBor hnotInAbs hfreshSym hfreshAbs hupd htoAbs he hsize hty huniq hnoRefInRef hnoSymB haddr hnr
      hnoStaticReg hnoStaticTy =>
    exact lift_ent_ex_fresh hctx hwf.waitsOnWF hfreshAbs
      (stateRel_toSymbolicWithBorrows_nested_sound hwf hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs
        hfreshSym hfreshAbs hupd htoAbs he hsize hty huniq hnoRefInRef hnoSymB haddr hnr
        hnoStaticReg hnoStaticTy ⟨by simp, by simp⟩)
  | @substSymB Ω_l σ_new σ_old k_r hbound hfresh hvals =>
    exact lift_ent_ex_sameCtx hctx
      (stateRel_substSymB_nested_sound hwf hbound hfresh hvals hctx.loanChildSlot_isChildOut)
  | @joinNestedMutBor Ω_l Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in id_outer id_pipe id_main regions_outer As
      k_r f_v hlook hbor hflat hnotInBor hnotInAbs hmutPlain hfreshLoan hfreshSym hupd htoAbs he
      hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm hsize hty huniq hnoRefInRef hnoSymB haddr hnr hmove
      hnoStaticReg hnoStaticTy =>
    exact stateRel_joinNestedMutBor_nested_bridge hctx hwf hlook hbor hflat hnotInBor hnotInAbs hmutPlain
      hfreshLoan hfreshSym hupd htoAbs he hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm
      hsize hty huniq hnoRefInRef hnoSymB haddr hnr hmove hnoStaticReg hnoStaticTy
  | @splitProjLoans Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal =>
    exact lift_fupd_sameCtx hctx
      (stateRel_splitProjLoans_nested_sound hctx hwf hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal)
  | @splitProjBorrows Ω_l A σ τ τ₁ τ₂ Rs R₁ R₂ pre suf k_r hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh =>
    exact lift_fupd_sameCtx hctx
      (stateRel_splitProjBorrows_nested_sound hwf hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh)
  | @dropStaticMut Ω_l Ω_r h_bor ℓ v_plain A τ k_r hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd =>
    exact frame_LUpd_to_wp_nested hctx
      (stateRel_dropStaticMut_nested_sound hwf hlook hnotInBor hnotInAbs hplain hA hstatic hloan hnoBor hnr hupd)
  | @dropStaticLoanMut Ω_l A ℓ τ pre suf k_r hA hstatic hvals hnoBor hfreshLoan huniq =>
    exact frame_ent_to_wp_nested hctx
      (stateRel_dropStaticLoanMut_nested_sound hwf hA hstatic hvals hnoBor hfreshLoan huniq)
  | @dropStaticShr Ω_l Ω_r h ℓ_s τ A k_r hlook hnotInBor hnotInAbs hA hstatic hloan hupd =>
    exact frame_LUpd_to_wp_nested hctx
      (stateRel_dropStaticShr_nested_sound hwf hlook hnotInBor hnotInAbs hA hstatic hloan hupd)
  | @introEmptyAbs Ω_l absId regions k_r hfresh hstaticReg =>
    iintro Hfr Hwp
    icases (stateRel_introEmptyAbs_nested_sound hwf hfresh hstaticReg) $$ Hfr with ⟨%hwf', Hfr'⟩
    iapply LLBC.Iris.LUpd_intro
    iexists (ρ.setBack absId (fun _ => LeanDev.ITree.ITree.ret [])), (rbFreshCtx ctx absId)
    isplitl []; · ipureintro; exact ⟨hwf', hctx.rbFreshCtx absId⟩
    · iframe Hfr' Hwp
  | @congr Ω_l Ω_r k_r k_l k_l' hrel heq ih =>
    rw [heq ρ]
    exact ih hwf hctx

/-- Unconditional Stage 1b `StmtSoundNestedDriver.StateRelNestedSoundProp` adapter. -/
theorem stateRelNestedSoundProp_holds :
    StateRelNestedSoundProp (hlc := hlc) GF Eff NestedCtxWF :=
  fun {_ _ _ _ _ _ _ _} hsub {_ _ _ _ _ _ _ _} hrel hwf hctx =>
    stateRelITree_nested_sound hsub hrel hwf hctx

end Stage1bComplete

end LeanDev.LLBCSharp.IrisWP
