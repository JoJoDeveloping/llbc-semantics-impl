import LeanDev.LLBCSharp.IrisWP.ReorgSound
import LeanDev.LLBCSharp.IrisWP.StateRelComplete
import LeanDev.LLBCSharp.IrisWP.EvalAssignSound

/-!
# Symbolic Statement, Loop, and Function Call Soundness (`StmtSound`)

Proves unconditional Iris WP soundness for `SymEvalStmtHLLC`, `SymEvalContHLLC`,
`SymEvalLoopContHLLC`, general shared- and mutable-reference function calls (`callSymbolic`),
callee body verification (`fn_body_sound`), and whole-program mutual function verification
(`BorrowChecksHLLC` -> `LLBC.Iris.AllFnSpecs` and `HLLC.Iris.wp` -> `PL.Iris` `WP`).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Pure `StmtWF`, `outcomeToRtVal`, and `RhoWF` Extraction -/

section CoreDefs

/-- Combined invariant maintained across symbolic statement execution at target fractional
    shared-borrow mask `qTargets`. -/
structure StmtWF (qTargets : FracMap) (Ω : LLBCSharp.State) (ρ : HLLCEnv) : Prop where
  reorg : ReorgWF Ω ρ
  hq_bor : ∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ

/-- Map an `LLBCSharp.Outcome` to its corresponding `PL.Iris.RtVal`. -/
def outcomeToRtVal : Outcome → PL.Iris.RtVal
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

@[simp] theorem outcomeToRtVal_eq_val (r : Outcome) (v : PL.PLVal) :
    outcomeToRtVal r = .val v ↔ r = .unit ∧ v = PL.PLVal.unit := by
  cases r <;> simp [outcomeToRtVal, PL.Iris.RtVal.unit, eq_comm]

theorem valContainsSymWithTy_exists_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) :
    ∃ τ, valContainsSymWithTy v σ τ = Bool.true := by
  induction v with
  | sym σ' τ' =>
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

theorem stateContainsSymWithTy_of_not_freshSym {Ω : LLBCSharp.State} {σ : SymId}
    (hnf : ¬ Ω.FreshSym σ) :
    ∃ τ, stateContainsSymWithTy Ω σ τ := by
  have hcon : Ω.containsSym σ := Classical.not_not.mp hnf
  rcases hcon with ⟨id, v, hget, hsym⟩ | ⟨A, hA, hsym⟩
  · obtain ⟨τ, hτ⟩ := valContainsSymWithTy_exists_of_containsSym hsym
    exact ⟨τ, .inl ⟨id, v, hget, hτ⟩⟩
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hsym
    obtain ⟨v, hv, hsym⟩ := hsym
    obtain ⟨τ, hτ⟩ := valContainsSymWithTy_exists_of_containsSym hsym
    exact ⟨τ, .inr ⟨A, hA, v, hv, hτ⟩⟩

theorem sym_bound_of_stateSymWT {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hwt : StateSymWT Ω ρ) :
    ∀ σ, ¬ Ω.FreshSym σ → ∃ v, ρ.lookup? (symVar σ) = some v := by
  intro σ hnf
  obtain ⟨τ, hcon⟩ := stateContainsSymWithTy_of_not_freshSym hnf
  obtain ⟨hv, hρ, _⟩ := hwt σ τ hcon
  exact ⟨hv, hρ⟩

private theorem wp_app_nonLam_false {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {v_back va : HLLC.Val}
    (hnon : ∀ x body, v_back ≠ .lam x body) :
    HLLC.Iris.wpM (GF := GF) E prog_hllc (.app (.val v_back) (.val va)) (fun _ => iprop(⌜True⌝)) ⊢
      |={E}=> False := by
  dsimp only [HLLC.Iris.wpM]; rw [HLLC.Iris.wpWith_app, HLLC.Iris.wpWith_val]
  iintro H
  imod H
  dsimp only [HLLC.Iris.bindVal]
  rw [HLLC.Iris.wpWith_val]
  imod H
  dsimp only [HLLC.Iris.bindVal]
  cases v_back with
  | lam x body => exact absurd rfl (hnon x body)
  | lit _ | rawPtr _ _ | pair _ _ | inl _ | inr _ =>
    imod H; imodintro; iexact H

theorem OwnAbsEntry.extract_abs_bound_or_fupd_false {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_req f_out : FracMap} (A : RegionAbs) :
    OwnAbsEntry (GF := GF) E prog_hllc L S ρ q_req f_out A -∗
      (⌜∃ x body, ρ.lookup? (backVar A.absId) = some (.lam x body)⌝ ∗
        OwnAbsEntry E prog_hllc L S ρ q_req f_out A) ∨
      (|={E}=> False) := by
  dsimp only [OwnAbsEntry, InterpAbs]
  iintro ⟨#HagA, %v_back, %rawHeld, ⟨%hlook, %hq⟩, Hraw, ⟨%hlam, %hf⟩, Hcall⟩
  obtain ⟨x, body, rfl⟩ := hlam
  ileft
  isplitl []
  · ipureintro; exact ⟨x, body, hlook⟩
  · isplitl []; · iexact HagA
    iexists (.lam x body), rawHeld
    isplitl []; · ipureintro; exact ⟨hlook, hq⟩
    isplitl [Hraw]; · iexact Hraw
    isplitl []; · ipureintro; exact ⟨⟨x, body, rfl⟩, hf⟩
    · iexact Hcall

private theorem OwnAbsList.cons_iff {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} (A : RegionAbs) (rest : List RegionAbs) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut (A :: rest) ⊣⊢
      OwnAbsEntry E prog_hllc L S ρ (fracsReq A.absId) (fracsOut A.absId) A ∗
      OwnAbsList E prog_hllc L S ρ fracsReq fracsOut rest :=
  (OwnAbsList.pushAbsList [A] rest).trans
    (BI.sep_congr_left ((OwnAbsList.pushAbs [] A).trans BI.emp_sep))

theorem OwnAbsList.extract_abs_bound_or_fupd_false {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fracsReq fracsOut : AbsId → FracMap} (abs : List RegionAbs) :
    OwnAbsList (GF := GF) E prog_hllc L S ρ fracsReq fracsOut abs -∗
      (⌜∀ A ∈ abs, ∃ x body, ρ.lookup? (backVar A.absId) = some (.lam x body)⌝ ∗
        OwnAbsList E prog_hllc L S ρ fracsReq fracsOut abs) ∨
      (|={E}=> False) := by
  induction abs with
  | nil =>
    iintro Hemp
    ileft; isplitl []; · ipureintro; intro A hA; cases hA
    · iexact Hemp
  | cons A rest ih =>
    iintro Hlist
    icases (OwnAbsList.cons_iff A rest).mp $$ Hlist with ⟨HA, Hrest⟩
    icases (OwnAbsEntry.extract_abs_bound_or_fupd_false A) $$ HA with (⟨%hA, HA'⟩ | Hfalse)
    · icases ih $$ Hrest with (⟨%hrest, Hrest'⟩ | Hfalse)
      · ileft
        isplitl []
        · ipureintro
          intro B hB
          rcases List.mem_cons.mp hB with rfl | hBm
          · exact hA
          · exact hrest B hBm
        · iapply (OwnAbsList.cons_iff A rest).mpr
          iframe HA' Hrest'
      · iright; iexact Hfalse
    · iright; iexact Hfalse

theorem OwnStateFrameAt.extract_rhoWF_or_fupd_false {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω ρ) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      (⌜({ Ω := Ω, ρ := ρ } : LLBCSharp.EnvState).RhoWF⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ) ∨
      (|={E}=> False) := by
  unfold OwnStateFrameAt OwnStateWith
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    %hp, #Hinv, Henv, Habs, Hpool⟩
  icases (OwnAbsList.extract_abs_bound_or_fupd_false Ω.abs) $$ Habs with
    (⟨%habs_bound, Habs'⟩ | Hfalse)
  · ileft
    isplitl []
    · ipureintro
      exact ⟨sym_bound_of_stateSymWT hwf.symWT, habs_bound, hp.1⟩
    · iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
      isplitl []; · ipureintro; exact hp
      · iframe Hinv Henv Habs' Hpool
  · iright; iexact Hfalse

theorem OwnStateFrame.extract_rhoWF_or_fupd_false {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hwf : ReorgWF Ω ρ) :
    OwnStateFrame (GF := GF) E prog_hllc bMap qTargets Ω ρ -∗
      (⌜({ Ω := Ω, ρ := ρ } : LLBCSharp.EnvState).RhoWF⌝ ∗
        OwnStateFrame E prog_hllc bMap qTargets Ω ρ) ∨
      (|={E}=> False) :=
  OwnStateFrameAt.extract_rhoWF_or_fupd_false hwf

end CoreDefs

/-! ## Section 2: `hasVar (tmpVar idx) = false` (`∀ idx`) & Pure Preservation Helpers -/

section HasVarTmpVar

theorem ne_tmpVar_of_loopAccVars {Ω : LLBCSharp.State} {v : LLBC.Var} (hv : v ∈ Ω.loopAccVars)
    (idx : Nat) : v ≠ tmpVar idx := by
  simp only [State.loopAccVars, List.mem_append, List.mem_filterMap, List.mem_map] at hv
  rcases hv with (⟨⟨id, val⟩, _, hfm⟩ | ⟨σ, _, rfl⟩) | ⟨A, _, rfl⟩
  · by_cases hb : val.isBot = Bool.true <;> simp only [hb, ↓reduceIte] at hfm
    · cases hfm
    · cases hfm; exact identToHLLC_ne_tmpVar id idx
  · exact symVar_ne_tmpVar σ idx
  · exact backVar_ne_tmpVar A.absId idx

theorem hasVar_tmpVar_accTupleExpr_loopAccVars (Ω : LLBCSharp.State) (idx : Nat) :
    (accTupleExpr Ω.loopAccVars).hasVar (tmpVar idx) = Bool.false :=
  accTupleExpr_hasVar_false fun hm => ne_tmpVar_of_loopAccVars hm idx rfl

theorem hasVar_tmpVar_sumInj (j m : Nat) (e : HLLC.Expr) (idx : Nat) :
    (sumInj j m e).hasVar (tmpVar idx) = e.hasVar (tmpVar idx) := by
  induction j generalizing m with
  | zero =>
    unfold sumInj
    split <;> simp [HLLC.Expr.hasVar]
  | succ j' ih =>
    unfold sumInj
    split
    · rfl
    · simp only [HLLC.Expr.hasVar]; exact ih (m - 1)

private theorem hasVar_tmpVar_matchExit_bindExitVars :
    ∀ (K : List HLLC.Expr) (exitVarsList : List (List LLBC.Var)) (d idx : Nat),
      (∀ k ∈ K, k.hasVar (tmpVar idx) = Bool.false) →
      tmpVar idx ≠ exitScrutVar d →
      (matchExit (.var (exitScrutVar d)) (bindExitVars exitVarsList K d) d).hasVar (tmpVar idx) =
        Bool.false
  | [], _, _, _, _, _ => rfl
  | [k], exitVarsList, d, idx, hK, hne => by
    dsimp [bindExitVars, matchExit]
    exact letTuple_hasVar_false (exitVarsList.headD []) (.var (exitScrutVar d)) k 1
      (beq_false_of_ne hne.symm) (.inr (hK k (.head _)))
  | k :: k₁ :: ks, exitVarsList, d, idx, hK, hne => by
    have hcons : bindExitVars exitVarsList (k :: k₁ :: ks) d =
        (letTuple (exitVarsList.headD []) (.var (tmpVar (100 + 2 * d))) k 1) ::
          bindExitVars (exitVarsList.tailD []) (k₁ :: ks) (d + 1) := rfl
    have hne_nil : bindExitVars (exitVarsList.tailD []) (k₁ :: ks) (d + 1) ≠ [] := by
      cases ks <;> simp [bindExitVars]
    rcases htl : bindExitVars (exitVarsList.tailD []) (k₁ :: ks) (d + 1) with _ | ⟨k', ks'⟩
    · exact False.elim (hne_nil htl)
    · rw [hcons, htl]
      dsimp [matchExit]
      rw [show ((HLLC.Expr.var (exitScrutVar d)).matchSum (tmpVar (100 + 2 * d))
          (letTuple (exitVarsList.headD []) (.var (tmpVar (100 + 2 * d))) k 1)
          (tmpVar (100 + 2 * d + 1))
          (matchExit (.var (tmpVar (100 + 2 * d + 1))) (k' :: ks') (d + 1))).hasVar (tmpVar idx) =
          (((HLLC.Expr.var (exitScrutVar d)).hasVar (tmpVar idx) ||
            (tmpVar (100 + 2 * d) != tmpVar idx &&
              (letTuple (exitVarsList.headD []) (.var (tmpVar (100 + 2 * d))) k 1).hasVar (tmpVar idx))) ||
           (tmpVar (100 + 2 * d + 1) != tmpVar idx &&
            (matchExit (.var (tmpVar (100 + 2 * d + 1))) (k' :: ks') (d + 1)).hasVar (tmpVar idx))) from rfl]
      rw [show (HLLC.Expr.var (exitScrutVar d)).hasVar (tmpVar idx) = Bool.false from
        beq_false_of_ne hne.symm, Bool.false_or, Bool.or_eq_false_iff]
      constructor
      · by_cases heq : tmpVar (100 + 2 * d) = tmpVar idx
        · rw [bne_eq_false_iff_eq.mpr heq, Bool.false_and]
        · have hlet := letTuple_hasVar_false (exitVarsList.headD [])
            (.var (tmpVar (100 + 2 * d))) k 1 (beq_false_of_ne heq) (.inr (hK k (.head _)))
          have hne_bne : (tmpVar (100 + 2 * d) != tmpVar idx) = Bool.true := bne_iff_ne.mpr heq
          rw [hne_bne, Bool.true_and]
          exact hlet
      · by_cases heq : tmpVar (100 + 2 * d + 1) = tmpVar idx
        · rw [bne_eq_false_iff_eq.mpr heq, Bool.false_and]
        · have hrec := hasVar_tmpVar_matchExit_bindExitVars (k₁ :: ks) (exitVarsList.tailD [])
            (d + 1) idx (fun m hm => hK m (.tail _ hm)) (Ne.symm heq)
          rw [htl] at hrec
          dsimp only [exitScrutVar] at hrec
          have hne_bne : (tmpVar (100 + 2 * d + 1) != tmpVar idx) = Bool.true :=
            bne_iff_ne.mpr heq
          rw [hne_bne, Bool.true_and]
          exact hrec

theorem hasVar_tmpVar_buildLoopExpr (accVars : List LLBC.Var)
    (exitVarsList : List (List LLBC.Var)) (e_body : HLLC.Expr) (K_exit : List HLLC.Expr)
    (idx : Nat)
    (hacc : ∀ v ∈ accVars, ∀ j, v ≠ tmpVar j)
    (he : e_body.hasVar (tmpVar idx) = Bool.false)
    (hK : ∀ k ∈ K_exit, k.hasVar (tmpVar idx) = Bool.false) :
    (buildLoopExpr accVars exitVarsList e_body K_exit).hasVar (tmpVar idx) = Bool.false := by
  dsimp only [buildLoopExpr]
  have hinit : (accTupleExpr accVars).hasVar (tmpVar idx) = Bool.false :=
    accTupleExpr_hasVar_false fun hm => hacc _ hm idx rfl
  have hloop : (HLLC.Expr.loop (accTupleExpr accVars) (tmpVar 0)
      (letTuple accVars (.var (tmpVar 0)) e_body 1)).hasVar (tmpVar idx) = Bool.false := by
    rw [show (HLLC.Expr.loop (accTupleExpr accVars) (tmpVar 0)
        (letTuple accVars (.var (tmpVar 0)) e_body 1)).hasVar (tmpVar idx) =
        ((accTupleExpr accVars).hasVar (tmpVar idx) ||
        (tmpVar 0 != tmpVar idx &&
          (letTuple accVars (.var (tmpVar 0)) e_body 1).hasVar (tmpVar idx))) from rfl,
      hinit, Bool.false_or]
    by_cases h0 : tmpVar 0 = tmpVar idx
    · simp [h0]
    · have hlet := letTuple_hasVar_false accVars (.var (tmpVar 0)) e_body 1
        (beq_false_of_ne h0) (.inr he)
      simp [hlet]
  rw [show (HLLC.Expr.letIn (tmpVar 99)
      (.loop (accTupleExpr accVars) (tmpVar 0) (letTuple accVars (.var (tmpVar 0)) e_body 1))
      (matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0)).hasVar (tmpVar idx) =
      ((HLLC.Expr.loop (accTupleExpr accVars) (tmpVar 0)
        (letTuple accVars (.var (tmpVar 0)) e_body 1)).hasVar (tmpVar idx) ||
      (tmpVar 99 != tmpVar idx &&
        (matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0).hasVar (tmpVar idx)))
      from rfl, hloop, Bool.false_or]
  by_cases h99 : tmpVar 99 = tmpVar idx
  · rw [bne_eq_false_iff_eq.mpr h99, Bool.false_and]
  · have hne99 : (tmpVar 99 != tmpVar idx) = Bool.true := bne_iff_ne.mpr h99
    rw [hne99, Bool.true_and]
    exact hasVar_tmpVar_matchExit_bindExitVars K_exit exitVarsList 0 idx hK (fun heq => h99 heq.symm)

theorem hasVar_tmpVar_applyCallSymbolicHLLC (Ω : LLBCSharp.State) (dest : Place)
    (fnName : LLBC.FunName) (args : List Operand) (fd : FunDecl) (As : List RegionAbs)
    (v_out v_p : Val) (u : Unnamed) {k : HLLC.Expr} {idx : Nat}
    (hk : k.hasVar (tmpVar idx) = Bool.false) :
    (applyCallSymbolicHLLC Ω dest fnName args fd As v_out v_p u k).hasVar (tmpVar idx) =
      Bool.false := by
  dsimp only [applyCallSymbolicHLLC, buildCallExpr]
  have hargs : (HLLC.Expr.call fnName (args.map (translateOperand Ω))).hasVar (tmpVar idx) =
      Bool.false := by
    change HLLC.Expr.hasVarList (tmpVar idx) (args.map (translateOperand Ω)) = Bool.false
    induction args with
    | nil => rfl
    | cons op ops ih =>
      simp only [List.map_cons, HLLC.Expr.hasVarList, hasVar_tmpVar_translateOperand Ω op idx,
        Bool.false_or]
      exact ih
  have hcall : (letTuple
      (tmpVar 0 :: if fd.hasMutSignature = Bool.true
        then As.map (fun A => backVar A.absId) else [])
      (HLLC.Expr.call fnName (args.map (translateOperand Ω)))
      (bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
        (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var (tmpVar 0)))
          (if fd.hasMutSignature = Bool.true then k
          else As.foldr (fun A acc =>
            HLLC.Expr.letIn (backVar A.absId)
              (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
            k))) 1).hasVar (tmpVar idx) = Bool.false := by
    refine letTuple_hasVar_false _ _ _ 1 hargs ?_
    by_cases h0 : idx = 0
    · subst h0; exact .inl (.head _)
    · right
      have hne0 : tmpVar 0 ≠ tmpVar idx := mt tmpVar_inj.mp (by omega)
      have he0 : (HLLC.Expr.var (tmpVar 0)).hasVar (tmpVar idx) = Bool.false := beq_false_of_ne hne0
      refine bindValSyms_hasVar_tmpVar_false _ _ _ idx he0 ?_
      have hk_backs :
          (if fd.hasMutSignature = Bool.true then k
          else As.foldr (fun A acc =>
            HLLC.Expr.letIn (backVar A.absId)
              (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc)
            k).hasVar (tmpVar idx) = Bool.false := by
        cases fd.hasMutSignature <;>
          simp [hk, hasVar_tmpVar_foldr_defaultBackClosures As k idx hk]
      simp [HLLC.Expr.hasVar, hasVar_tmpVar_translatePlaceUpdate Ω dest he0, hk_backs]
  by_cases hbot : v_p.isBot = Bool.true
  · simp [hbot]; exact hcall
  · simp [hbot, HLLC.Expr.hasVar, hasVar_tmpVar_translatePlace Ω dest idx]
    intro _; exact hcall

private def NoTmpStmtGoal (_Ω : LLBCSharp.State) (_s : Stmt) (_S : List (Outcome × LLBCSharp.State))
    (K : List HLLC.Expr) (e : HLLC.Expr) : Prop :=
  (∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) → ∀ idx, e.hasVar (tmpVar idx) = Bool.false

private def NoTmpContGoal (_S₀ : List (Outcome × LLBCSharp.State)) (_s₁ : Stmt)
    (_S : List (Outcome × LLBCSharp.State)) (K K₀ : List HLLC.Expr) : Prop :=
  (∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) →
    ∀ k ∈ K₀, ∀ idx, k.hasVar (tmpVar idx) = Bool.false

private def NoTmpLoopContGoal (_S_body : List (Outcome × LLBCSharp.State)) (_s : Stmt)
    (_S : List (Outcome × LLBCSharp.State)) (K K_exit : List HLLC.Expr) : Prop :=
  (∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) →
    ∀ k ∈ K_exit, ∀ idx, k.hasVar (tmpVar idx) = Bool.false

theorem SymEvalStmtHLLC.hasVar_tmpVar_false {prog : Prog} {prog_hllc : HLLC.Prog}
    (hrel_tmp : ∀ {Ω₀ Ω₁ : LLBCSharp.State} {e_r e_l : HLLC.Expr},
      StateRelHLLC Ω₀ Ω₁ e_r e_l →
      (∀ idx, e_r.hasVar (tmpVar idx) = Bool.false) →
      ∀ idx, e_l.hasVar (tmpVar idx) = Bool.false)
    {Ω : LLBCSharp.State} {s : Stmt} {S : List (Outcome × LLBCSharp.State)}
    {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (hK : ∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) :
    ∀ idx, e.hasVar (tmpVar idx) = Bool.false := by
  refine (@SymEvalStmtHLLC.rec prog prog_hllc
    (fun Ω s S K e _ => NoTmpStmtGoal Ω s S K e)
    (fun S₀ s₁ S K K₀ _ => NoTmpContGoal S₀ s₁ S K K₀)
    (fun S_body s S K K_exit _ => NoTmpLoopContGoal S_body s S K K_exit)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    _ _ _ _ _ h) hK
  · intro Ω₀ Ω₁ s S K e₀ e₁ hreorg heval ih hK' idx
    exact ReorgHLLCM.hasVar_tmpVar_false hreorg (ih hK') idx
  · intro Ω k hK' idx; exact hK' k (.head _) idx
  · intro Ω s₀ s₁ S₀ S K₀ K e₀ heval₀ hcont ih₀ ih₁ hK' idx; exact ih₀ (ih₁ hK') idx
  · intro Ω Ω' op s₀ s₁ S K e hcond heval htys ih hK' idx; exact ih hK' idx
  · intro Ω Ω' op s₀ s₁ S K e hcond heval htys ih hK' idx; exact ih hK' idx
  · intro Ω Ω' op v σ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hcond hsym heval₀ heval₁ htys ih₀ ih₁ hK' idx
    have h0 := ih₀ (fun k hk => hK' k (List.mem_append_left _ hk)) idx
    have h1 := ih₁ (fun k hk => hK' k (List.mem_append_right _ hk)) idx
    simp [HLLC.Expr.hasVar, hasVar_tmpVar_translateOperand, h0, h1]
  · intro Ω p s₀ s₁ s v S K e hread hbranch heval ih hK' idx; exact ih hK' idx
  · intro Ω p v σ σ₀ σ₁ τ₀ τ₁ s₀ s₁ S₀ S₁ K₀ K₁ e₀ e₁ hread hsym hfr₀ hfr₁ heval₀ heval₁ ih₀ ih₁ hK' idx
    have h0 := ih₀ (fun k hk => hK' k (List.mem_append_left _ hk)) idx
    have h1 := ih₁ (fun k hk => hK' k (List.mem_append_right _ hk)) idx
    simp [HLLC.Expr.hasVar, hasVar_tmpVar_translatePlace, h0, h1]
  · intro Ω p v v' k hread hcopy hK' idx; exact hK' k (.head _) idx
  · intro Ω Ω' Ω'' p rv h v v_p u k tmpIdx hrv hres hlook hov hupd hfr hszp hszv htyr htyv htyp htyb hK' idx
    exact hasVar_tmpVar_applyAssignHLLC _ _ _ _ _ _ (tmpIdx := tmpIdx) (hK' _ (.head _) idx)
  · intro Ω k hK' idx; exact hK' k (.head _) idx
  · intro Ω k hK' idx; rfl
  · intro Ω i k hK' idx; exact hK' k (.head _) idx
  · intro Ω i k hK' idx; exact hK' k (.head _) idx
  · intro Ω s S_body S K_body K e_body hbody hcont ih_b ih_c hK' idx; exact ih_b (ih_c hK') idx
  · intro Ω₀ Ω_n Ω_abs Ω' dest fnName args fd argVals As v_out v_p h u k hfd hargs hinst habs
      hres hlook hov hupd hfr hszp hszv htys hrregs htyo htyp htyb hK' idx
    exact hasVar_tmpVar_applyCallSymbolicHLLC _ _ _ _ _ _ _ _ _ (hK' _ (.head _) idx)
  · intro Ω s S₀ S K₀ K e heval hlen₀ hlen hjoin hback ih hK' idx
    refine ih (fun k hk j => ?_) idx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    obtain ⟨m, hm, _, hsr⟩ := hjoin i (by omega)
    exact hrel_tmp hsr (hK' _ (List.getElem_mem (by omega : m < _))) j
  · intro Ω₀ Ω_inv s S_body S_exit S K_body K_exit K e_body e_loop hinit hbody hlen_body hinv hexit hcont ih_b ih_c hK' idx
    have hK_exit := ih_c hK'
    have he_body := ih_b (fun k hk j => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      rcases hinv i (by omega) with ⟨_, hsr⟩ | ⟨m, hm, _, heq⟩
      · exact hrel_tmp hsr (fun j' => by
          simp [HLLC.Expr.hasVar, hasVar_tmpVar_accTupleExpr_loopAccVars]) j
      · rw [heq]
        simp [HLLC.Expr.hasVar, hasVar_tmpVar_accTupleExpr_loopAccVars])
    exact hrel_tmp hinit (fun j => hasVar_tmpVar_buildLoopExpr _ _ _ _ j
      (fun _ hm => ne_tmpVar_of_loopAccVars hm) (he_body j) (fun k hk => hK_exit k hk j)) idx
  · intro Ω s S₀ S K₀ K e heval hlen₀ hlen hreorg hback ih hK' idx
    refine ih (fun k hk j => ?_) idx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    obtain ⟨m, hm, _, hre⟩ := hreorg i (by omega)
    exact ReorgHLLCM.hasVar_tmpVar_false hre (hK' _ (List.getElem_mem (by omega : m < _))) j
  · intro s₁ hK' k hk; cases hk
  · intro Ω rest S₁ S_rest s₁ K₁ K_rest K₀_rest k_unit heval₁ hrest ih₁ ih₂ hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact ih₁ (fun m hm => hK' m (List.mem_append_left _ hm)) idx
    · exact ih₂ (fun m hm => hK' m (List.mem_append_right _ hm)) k hk' idx
  · intro r Ω rest S_rest s₁ K_rest K₀_rest k_br hr hrest ih hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hK' _ (.head _) idx
    · exact ih (fun m hm => hK' m (.tail _ hm)) k hk' idx
  · intro s hK' k hk; cases hk
  · intro Ω rest S_rest s K_rest K_exit_rest k_br hrest ih hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hK' _ (.head _) idx
    · exact ih (fun m hm => hK' m (.tail _ hm)) k hk' idx
  · intro i Ω rest S_rest s K_rest K_exit_rest k_br hrest ih hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hK' _ (.head _) idx
    · exact ih (fun m hm => hK' m (.tail _ hm)) k hk' idx
  · intro Ω rest S_loop S_rest s K_loop K_rest K_exit_rest e_loop hloop hrest ih₁ ih₂ hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact ih₁ (fun m hm => hK' m (List.mem_append_left _ hm)) idx
    · exact ih₂ (fun m hm => hK' m (List.mem_append_right _ hm)) k hk' idx
  · intro i Ω rest S_rest s K_rest K_exit_rest k_br hrest ih hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hK' _ (.head _) idx
    · exact ih (fun m hm => hK' m (.tail _ hm)) k hk' idx
  · intro Ω rest S_rest s K_rest K_exit_rest k_br hrest ih hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hK' _ (.head _) idx
    · exact ih (fun m hm => hK' m (.tail _ hm)) k hk' idx
  · intro Ω rest S_rest s K_rest K_exit_rest k_br hrest ih hK' k hk idx
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hK' _ (.head _) idx
    · exact ih (fun m hm => hK' m (.tail _ hm)) k hk' idx

end HasVarTmpVar

/-! ### Pure `ReorgHLLCM`, `EvalOp`, `EvalRval`, `Assign`, `SubstSym`, and `CallSymbolic` WF Preservation -/

section PureWFPreservation

theorem containsLoanShr_false_of_hasNoLoansOrBorrows {v : Val} {ℓ : Loan}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsLoanShr]

theorem containsBorrowShrRes_false_of_hasNoLoansOrBorrows {v : Val} {ℓ : Loan}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.containsBorrowShrRes ℓ = Bool.false := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.containsBorrowShrRes]

theorem containsLoanShr_of_update_subset {Ω Ω' : State} {h : Hole} {u w : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (hle : ∀ ℓ', w.containsLoanShr ℓ' = Bool.true → u.containsLoanShr ℓ' = Bool.true) :
    Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
  intro hshr
  rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
  rcases State.AnyValTree.of_update hupd hshr with h₀ | hw
  · exact h₀
  · have hwc : w.containsLoanShr ℓ = Bool.true :=
      (Val.containsLoanShr_iff_treeSum_pos ℓ w).mpr hw
    exact State.AnyValTree.of_lookup hlook
      ((Val.containsLoanShr_iff_treeSum_pos ℓ u).mp (hle ℓ hwc))

theorem ReleaseAbsValsHLLC.not_containsLoanShr {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ Ω'.containsLoanShr ℓ := by
  intro hshr
  apply hno
  obtain ⟨_, _, _, _, _, hchar⟩ := hrel.inv
  rcases hshr with ⟨id, w, hg, hc⟩ | ⟨B, hB, hBc⟩
  · rcases hchar id w hg with ⟨hg₀, _⟩ | ⟨u, σ, τ, ℓ₀, rfl, _, rfl⟩ | ⟨u, ℓ₀, τ, rfl, _, rfl⟩
    · exact .inl ⟨id, w, hg₀, hc⟩
    · simp [Val.containsLoanShr] at hc
    · simp [Val.containsLoanShr] at hc
  · rw [hrel.abs_eq] at hB; exact .inr ⟨B, hB, hBc⟩

theorem ReorgHLLCM.preserves_not_containsLoanShr {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    {ℓ : Loan} (hreorg : ReorgHLLCM m Ω Ω' k e) (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction hreorg with
  | none => exact hno
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | endSharedReservedBorrow _ _ _ _ _ hupd =>
    intro hshr; apply hno
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    rcases State.AnyValTree.of_update hupd hshr with h₀ | hbot
    · exact h₀
    · simp [Val.treeSum, fLoanShr] at hbot
  | endSharedLoan hlook _ hupd _ _ =>
    exact fun hshr => hno (containsLoanShr_of_update_subset hlook hupd
      (fun _ hc => by simp [Val.containsLoanShr, hc]) hshr)
  | activateReserved hloan _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _ =>
    intro hshr; apply hno
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    rcases State.AnyValTree.of_update hupd₂ hshr with h3 | hlm
    · rcases State.AnyValTree.of_update hupd₁ h3 with h₀ | hbm
      · exact h₀
      · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hbm
        exact State.AnyValTree.of_lookup hloan (by simp only [Val.treeSum, fLoanShr]; omega)
    · simp [Val.treeSum, fLoanShr] at hlm
  | expandPair _ _ _ _ _ hupd _ =>
    intro hshr; apply hno
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    rcases State.AnyValTree.of_update hupd hshr with h₀ | hp
    · exact h₀
    · simp [Val.treeSum, fLoanShr] at hp
  | endMutBorrow _ hbor _ _ _ hupd₁ hupd₂ _ _ _ _ =>
    intro hshr; apply hno
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    rcases State.AnyValTree.of_update hupd₂ hshr with h1 | hv
    · rcases State.AnyValTree.of_update hupd₁ h1 with h₀ | hbot
      · exact h₀
      · simp [Val.treeSum, fLoanShr] at hbot
    · exact State.AnyValTree.of_lookup hbor (by simp only [Val.treeSum, fLoanShr, Nat.zero_add]; exact hv)
  | endAbstraction _ hA hrel _ _ =>
    refine ReleaseAbsValsHLLC.not_containsLoanShr hrel (fun hrem => hno ?_)
    rcases hrem with ⟨id, v, hg, hv⟩ | ⟨B, hB, hBv⟩
    · exact .inl ⟨id, v, hg, hv⟩
    · simp only [State.removeAbs, List.mem_filter] at hB
      exact .inr ⟨B, hB.1, hBv⟩

private theorem containsBorrowShrRes_false_of_isPlainOrIgnored {v : Val} {ℓ : Loan}
    (h : v.isPlainOrIgnored = Bool.true) : v.containsBorrowShrRes ℓ = Bool.false :=
  containsBorrowShrRes_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored h)

private theorem State.containsBorrowShrRes_set_of_none {Ω : State} {id : Ident} {w : Val} {ℓ : Loan}
    (hnone : Ω id = none) (h : Ω.containsBorrowShrRes ℓ) :
    (Ω.set id w).containsBorrowShrRes ℓ := by
  rcases h with ⟨id', v, hg, hc⟩ | ⟨B, hB, hBc⟩
  · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hg; cases hg
    exact .inl ⟨id', v, by rwa [State.set_ne _ _ hne], hc⟩
  · exact .inr ⟨B, hB, hBc⟩

private theorem ReleaseAbsValsHLLC.preserves_containsBorrowShrRes {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ℓ : Loan}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
    (h : Ω.containsBorrowShrRes ℓ ∨ ∃ v ∈ vs, v.containsBorrowShrRes ℓ = Bool.true) :
    Ω'.containsBorrowShrRes ℓ := by
  induction hrel with
  | nil =>
    rcases h with hΩ | ⟨v, hv, _⟩
    · exact hΩ
    · cases hv
  | plain hplain _ ih =>
    apply ih
    rcases h with hΩ | ⟨v, hv, hc⟩
    · exact .inl hΩ
    · rcases List.mem_cons.mp hv with rfl | htl
      · rw [containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain] at hc; cases hc
      · exact .inr ⟨v, htl, hc⟩
  | @sharedBorrow _ _ ℓ₀ τ₀ _ u₀ _ _ hfresh _ ih =>
    apply ih
    rcases h with hΩ | ⟨v, hv, hc⟩
    · exact .inl (State.containsBorrowShrRes_set_of_none hfresh hΩ)
    · rcases List.mem_cons.mp hv with rfl | htl
      · exact .inl (.inl ⟨.unnamed u₀, .borrowShr ℓ₀ τ₀, State.set_self .., hc⟩)
      · exact .inr ⟨v, htl, hc⟩
  | @mutBorrow _ _ _ v' _ u₀ _ _ _ _ hfreshAnon _ _ _ _ hv' ih =>
    apply ih
    rcases h with hΩ | ⟨v, hv, hc⟩
    · exact .inl (State.containsBorrowShrRes_set_of_none hfreshAnon hΩ)
    · rcases List.mem_cons.mp hv with rfl | htl
      · simp only [Val.containsBorrowShrRes] at hc
        rw [containsBorrowShrRes_false_of_isPlainOrIgnored hv'] at hc; cases hc
      · exact .inr ⟨v, htl, hc⟩

theorem ReorgHLLCM.preserves_allUniqueAbs {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m Ω Ω' k e) (hall : Ω.AllUniqueAbs) : Ω'.AllUniqueAbs := by
  induction hreorg with
  | none => exact hall
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hall)
  | endSharedReservedBorrow _ _ _ _ _ hupd
  | endSharedLoan _ _ hupd _ _
  | expandPair _ _ _ _ _ hupd _ =>
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd]; exact hall
  | activateReserved _ _ _ _ _ _ _ _ _ hupd₁ hupd₂ _ _
  | endMutBorrow _ _ _ _ _ hupd₁ hupd₂ _ _ _ _ =>
    unfold State.AllUniqueAbs
    rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]
    exact hall
  | endAbstraction _ _ hrel _ _ =>
    unfold State.AllUniqueAbs; rw [hrel.abs_eq]; exact hall.removeAbs _

theorem ReorgHLLCM.preserves_containsBorrowShrRes_of_not_loanShr
    {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr} {ℓ : Loan}
    (hreorg : ReorgHLLCM m Ω Ω' k e) (hall : Ω.AllUniqueAbs)
    (hno : ¬ Ω.containsLoanShr ℓ) (hc : Ω.containsBorrowShrRes ℓ) :
    Ω'.containsBorrowShrRes ℓ := by
  induction hreorg with
  | none => exact hc
  | seq h₁ _ ih₁ ih₂ =>
    exact ih₂ (ReorgHLLCM.preserves_allUniqueAbs h₁ hall)
      (ReorgHLLCM.preserves_not_containsLoanShr h₁ hno) (ih₁ hall hno hc)
  | @endSharedReservedBorrow Ω₀ _ h _ ℓ₀ v _ _ hlook hv _ hnotInAbs hloan hupd =>
    have hne : ℓ₀ ≠ ℓ := fun he => by
      subst he
      exact hno ((State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr])))
    have hzv : v.treeSum (fBorShrRes ℓ) = 0 := by
      rcases hv with ⟨τ_b, rfl | rfl⟩ <;> simp [Val.treeSum, fBorShrRes, beq_false_of_ne hne.symm]
    rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact State.AnyValTree.to_update_le hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
      (by rw [hzv]; exact Nat.zero_le _) hc
  | endSharedLoan hlook _ hupd _ huniq =>
    rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact State.AnyValTree.to_update_le hlook hupd huniq
      (by simp [Val.treeSum, fBorShrRes]) hc
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω_fin h_loan h_borrow ℓ₀ τ τ_b v _
      hloan hbor hloanNotAbs hborNotAbs hvalid _ _ _ _ hupd₁ hupd₂ _ _ =>
    have hne : ℓ₀ ≠ ℓ := fun he => by
      subst he
      exact hno ((State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
        (State.AnyValTree.of_lookup hloan (by simp [Val.treeSum, fLoanShr])))
    have h1 : Ω₃.containsBorrowShrRes ℓ := by
      rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
      exact State.AnyValTree.to_update_le hbor hupd₁
        (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
        (by simp [Val.treeSum, fBorShrRes, beq_false_of_ne hne.symm]) hc
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ₀) hloan with ⟨vh, heq⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hbor] at hloan; cases hloan
        · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hbor
          cases δ <;> try simp [Val.lookup] at hbor
          have := Val.canEndMutBor_of_lookup hvalid hbor
          simp [Val.canEndMutBor] at this
      · exact hd.symm
    have hlook₃ : Ω₃.lookup h_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hbor₃ : Ω₃.lookup h_borrow = some (.borrowMut ℓ₀ v) := State.lookup_of_update hupd₁
    by_cases hv : v.containsBorrowShrRes ℓ = Bool.true
    · have hbor' : Ω_fin.lookup h_borrow = some (.borrowMut ℓ₀ v) := by
        rw [State.lookup_of_update_disjoint hdisj hupd₂, hbor₃]
      rw [State.containsBorrowShrRes_iff_anyValTree]
      exact State.AnyValTree.of_lookup hbor'
        (by simp only [Val.treeSum, fBorShrRes, Nat.zero_add]; exact (Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mp hv)
    · have hzv : v.treeSum (fBorShrRes ℓ) = 0 := by
        cases hz_eq : v.treeSum (fBorShrRes ℓ) with
        | zero => rfl
        | succ n => exfalso; exact hv ((Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mpr (by omega))
      rw [State.containsBorrowShrRes_iff_anyValTree] at h1 ⊢
      exact State.AnyValTree.to_update_le hlook₃ hupd₂
        (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
        (by simp [Val.treeSum, fBorShrRes, hzv]) h1
  | expandPair _ hlook _ _ _ hupd huniq =>
    rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, fBorShrRes]) hc
  | @endMutBorrow Ω₀ Ω₁ _ h_loan h_borrow ℓ₀ τ v _ hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ _ _ huniq _ =>
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ₀) hbor with ⟨vh, rfl⟩ | hd
      · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · rw [State.lookup_append hbor, Val.lookup_prepend] at hloan
          cases δ <;> try simp [Val.lookup] at hloan
          have := Val.canEndMutBor_of_lookup hvalid (by simpa [Val.lookup] using hloan)
          simp [Val.canEndMutBor] at this
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ₀ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have h1 : Ω₁.containsBorrowShrRes ℓ ∨ v.containsBorrowShrRes ℓ = Bool.true := by
      by_cases hv : v.containsBorrowShrRes ℓ = Bool.true
      · exact .inr hv
      · left
        have hzv : v.treeSum (fBorShrRes ℓ) = 0 := by
          cases hz_eq : v.treeSum (fBorShrRes ℓ) with
          | zero => rfl
          | succ n => exfalso; exact hv ((Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mpr (by omega))
        rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
        exact State.AnyValTree.to_update_le hbor hupd₁
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
          (by simp [Val.treeSum, fBorShrRes, hzv]) hc
    rcases h1 with h1 | hv
    · rw [State.containsBorrowShrRes_iff_anyValTree] at h1 ⊢
      exact State.AnyValTree.to_update_le hlook₁ hupd₂ (huniq.of_update hupd₁)
        (by simp [Val.treeSum, fBorShrRes]) h1
    · rw [State.containsBorrowShrRes_iff_anyValTree]
      exact State.AnyValTree.of_lookup (State.lookup_of_update hupd₂)
        ((Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mp hv)
  | @endAbstraction _ _ A_abs _ _ _ _ _ hA hrel _ _ =>
    refine ReleaseAbsValsHLLC.preserves_containsBorrowShrRes hrel ?_
    rcases hc with ⟨id, v, hg, hvc⟩ | ⟨B, hB, hBc⟩
    · exact .inl (.inl ⟨id, v, hg, hvc⟩)
    · by_cases hBeq : B.absId = A_abs.absId
      · have hBA : B = A_abs :=
          abs_eq_of_nodup_absId hall hB (List.mem_of_find?_eq_some hA)
            (hBeq.trans (eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == A_abs.absId) hA)).symm)
        subst hBA
        simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hBc
        exact .inr hBc
      · exact .inl (.inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, hBeq]⟩, hBc⟩)

def EnvSymWTAt (ρ : HLLCEnv) (v : Val) : Prop :=
  ∀ σ τ, valContainsSymWithTy v σ τ = Bool.true →
    ∃ hv_σ, ρ.lookup? (symVar σ) = some hv_σ ∧ HLLC.ValHasType [] hv_σ (eraseTySharp τ)

theorem valSymHasNoBorrows_of_envSymWTAt {ρ : HLLCEnv} {v : Val} (_ : EnvSymWTAt ρ v) :
    valSymHasNoBorrows v = Bool.true := rfl

private theorem state_containsLoanShr_of_findSharedLoanVal? {Ω : LLBCSharp.State} {w : Val} {ℓ : Loan}
    (hf : Ω.findSharedLoanVal? ℓ = some w) : Ω.containsLoanShr ℓ := by
  simp only [State.findSharedLoanVal?, HOrElse.hOrElse, OrElse.orElse] at hf
  cases h₁ : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome?
      (fun (_, v) => v.findSharedLoan? ℓ) with
  | some _ =>
    obtain ⟨⟨id, v⟩, hmem, hfv⟩ := List.exists_of_findSome?_eq_some h₁
    exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem,
      val_containsLoanShr_of_findSharedLoan? hfv⟩
  | none =>
    rw [h₁] at hf
    obtain ⟨A, hmemA, hfA⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨v, hmemv, hfv⟩ := List.exists_of_findSome?_eq_some hfA
    exact .inr ⟨A, hmemA, List.any_eq_true.mpr ⟨v, hmemv, val_containsLoanShr_of_findSharedLoan? hfv⟩⟩

theorem OwnShrPayload.extract_envSymWTAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_amb : PosFrac} {a : PL.Addr} {f_bor f_loan : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnShrPayload (GF := GF) L S ρ q_amb a f_bor f_loan v v_llbc hv ⊢
      ⌜EnvSymWTAt ρ v ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnShrPayload L S ρ q_amb a f_bor f_loan v v_llbc hv := by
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
      exact ⟨hv, hp.1, OwnPlainValTy.valHasType [] hp.2.1⟩
    · isplitl []; · ipureintro; exact hp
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
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f_bor f_loan : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v v_llbc hv ⊢
      ⌜EnvSymWTAt ρ v ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnValLoanFrac L S ρ f_bor f_loan v v_llbc hv := by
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
      exact ⟨hv, hp.1, OwnPlainValTy.valHasType [] hp.2.1⟩
    · ipureintro; exact hp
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

theorem OwnValFrac.extract_envSymWTAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜EnvSymWTAt ρ v ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnValFrac L S ρ f v v_llbc hv := by
  unfold OwnValFrac
  iintro ⟨%f_loan, H⟩
  icases OwnValLoanFrac.extract_envSymWTAt $$ H with ⟨%hwt, H'⟩
  isplitl []; · ipureintro; exact hwt
  · iexists f_loan; iexact H'

theorem OwnIdEntry.extract_envSymWTAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap}
    {id : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      ⌜EnvSymWTAt ρ v ∧
        (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ ∗
      OwnIdEntry L S ρ uMap bMap fracs loanFracs id v := by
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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      ⌜(∀ id v, Ω id = some v → EnvSymWTAt ρ v) ∧
        (∀ ℓ q, qTargets ℓ = some q → ¬ Ω.containsLoanShr ℓ) ∧
        ((∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → qTargets ℓ = none) →
          Ω.EnvBorrowsHaveLoan)⌝ ∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ := by
  unfold OwnStateFrameAt OwnStateWith
  iintro ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool,
    ⟨%hnoTmp, %hnd, %hls, %hpool_sub, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  have hmono : ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id v) ⊢
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id v) ∗
      ⌜∀ id v, Ω id = some v →
        EnvSymWTAt ρ v ∧ (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s))⌝ := by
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
  · iexists L, S, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []
    · ipureintro
      exact ⟨hnoTmp, hnd, hls, hpool_sub, hpool_res, hshr_e, hshr_a, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
    · iframe Hinv Henv' Habs Hpool

theorem OwnStateFrame.extract_envSymWT {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    OwnStateFrame (GF := GF) E prog_hllc bMap qTargets Ω ρ ⊢
      ⌜(∀ id v, Ω id = some v → EnvSymWTAt ρ v) ∧
        (∀ ℓ q, qTargets ℓ = some q → ¬ Ω.containsLoanShr ℓ) ∧
        ((∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → qTargets ℓ = none) →
          Ω.EnvBorrowsHaveLoan)⌝ ∗
      OwnStateFrame E prog_hllc bMap qTargets Ω ρ :=
  OwnStateFrameAt.extract_envSymWT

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

theorem freshSym_of_isZeroOf_countSym {Ω : State} {σ : SymId}
    (hz : IsZeroOf (Val.countSym σ) Ω) : Ω.FreshSym σ := by
  intro hcon
  rcases hcon with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
  · have := Val.containsSym_iff_countSym_pos.mp hc
    have := hz.1 id v hg
    omega
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hc
    obtain ⟨v, hv, hc⟩ := hc
    have hpos := Val.containsSym_iff_countSym_pos.mp hc
    have hzv := absSumCnt_mem_eq_zero hz.2 hA hv
    omega

theorem not_freshSym_of_lookup_containsSym {Ω : State} {h : Hole} {v : Val} {σ : SymId}
    (hlook : Ω.lookup h = some v) (hc : v.containsSym σ = Bool.true) : ¬ Ω.FreshSym σ := by
  intro hfr; apply hfr
  induction h generalizing v with
  | id i => exact .inl ⟨i, v, hlook, hc⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try cases hlook
    rename_i A hA
    exact .inr ⟨A, List.mem_of_find?_eq_some hA, by
      simp only [RegionAbs.containsSym, List.any_eq_true]
      exact ⟨v, List.mem_of_getElem? hlook, hc⟩⟩
  | step h δ ih =>
    cases δ
    all_goals
      dsimp only [State.lookup] at hlook
      cases hup : Ω.lookup h with
      | none => simp [hup] at hlook
      | some u =>
        simp only [hup] at hlook
        apply ih hup
        cases u <;> simp_all [Val.containsSym]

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

theorem EvalOp.preserves_containsBorrowShrRes_of_noBor {m : SymMode} {Ω Ω' : LLBCSharp.State}
    {op : Operand} {v : Val} {ℓ : Loan} (hall : Ω.AllUniqueAbs)
    (heval : EvalOp m Ω op v Ω') (hc : Ω.containsBorrowShrRes ℓ)
    (hno : v.containsBorrowShrRes ℓ = Bool.false) : Ω'.containsBorrowShrRes ℓ := by
  induction heval with
  | move hres hlook _ hupd _ =>
    rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact State.AnyValTree.to_update_le hlook hupd (hall.uniqueAbsIn _)
      (by simp [Val.treeSum, fBorShrRes, val_treeSum_fBorShrRes_eq_zero hno]) hc
  | copy | const => exact hc
  | sumLeft _ ih => exact ih hall hc hno
  | sumRight _ ih => exact ih hall hc hno
  | pair h₀ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hno
    exact ih₁ (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀]; exact hall) (ih₀ hall hc hno.1) hno.2

private theorem Val.eq_sym_of_canMove_stripLoans {v : Val} {σ : SymId} {τ : Ty}
    (hvalid : v.canMove = Bool.true) (hstrip : v.stripLoans = .sym σ τ) : v = .sym σ τ := by
  cases v <;> simp [Val.canMove, Val.canTakeMutBor, Val.stripLoans] at hvalid hstrip
  simp [hstrip]

theorem EvalOp.freshSym_of_stripLoans_sym {m : SymMode} {Ω Ω' : LLBCSharp.State} {op : Operand}
    {v : Val} {σ : SymId} {τ : Ty} (hΩ : PartialStateWF Ω) (heval : EvalOp m Ω op v Ω')
    (hstrip : v.stripLoans = .sym σ τ) : v = .sym σ τ ∧ Ω'.FreshSym σ := by
  induction heval with
  | move _ hlook hvalid hupd _ =>
    have hv := Val.eq_sym_of_canMove_stripLoans hvalid hstrip
    rw [hv] at hlook
    obtain ⟨u, hu⟩ := State.exists_fresh_unnamed _
    refine ⟨hv, freshSym_of_isZeroOf_countSym ?_⟩
    exact AtMostOneOf.isZeroOf_of_set hu
      (AtMostOneOf.of_move_to_set (valStepAdditive_countSym σ) ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))
        hlook hupd (hΩ.allUniqueAbs.uniqueAbsIn _) rfl hu (Nat.le_refl _))
      (by simp [Val.countSym])
  | copy hread hcopy =>
    clear hread
    induction hcopy with
    | sharedLoan _ ih => exact ih hstrip
    | sym _ hfresh => simp only [Val.stripLoans] at hstrip; cases hstrip; exact ⟨rfl, hfresh⟩
    | scalar | rawPtr | sharedBorrow | sumLeft | sumRight | pair => simp [Val.stripLoans] at hstrip
  | const | sumLeft | sumRight | pair => simp [Val.stripLoans] at hstrip

theorem CopyVal.to_copyValEnv {m : SymMode} {Ω : LLBCSharp.State} {ρ : HLLCEnv} {v v' : Val}
    (hcopy : CopyVal m Ω v v')
    (h_in : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω.FreshSym σ ∧ ∃ hv, ρ.lookup? (symVar σ) = some hv) :
    ∃ ρ', CopyValEnv m { Ω := Ω, ρ := ρ } v v' ρ' ∧
      ∀ x, ρ'.lookup? x ≠ ρ.lookup? x → ∃ σ, x = symVar σ ∧ v'.containsSym σ = Bool.true ∧ Ω.FreshSym σ := by
  induction hcopy generalizing ρ with
  | scalar l => exact ⟨ρ, .scalar _ l, fun _ h => absurd rfl h⟩
  | rawPtr bi off τ => exact ⟨ρ, .rawPtr _ bi off τ, fun _ h => absurd rfl h⟩
  | sharedBorrow ℓ τ => exact ⟨ρ, .sharedBorrow _ ℓ τ, fun _ h => absurd rfl h⟩
  | sharedLoan _ ih =>
    obtain ⟨ρ', hce, hchg⟩ := ih fun σ hc => h_in σ (by simpa [Val.containsSym] using hc)
    exact ⟨ρ', .sharedLoan hce, hchg⟩
  | sumLeft _ ih =>
    obtain ⟨ρ', hce, hchg⟩ := ih fun σ hc => h_in σ (by simpa [Val.containsSym] using hc)
    exact ⟨ρ', .sumLeft hce, fun x hx => by
      obtain ⟨σ, rfl, hc, hfr⟩ := hchg x hx; exact ⟨σ, rfl, by simpa [Val.containsSym] using hc, hfr⟩⟩
  | sumRight _ ih =>
    obtain ⟨ρ', hce, hchg⟩ := ih fun σ hc => h_in σ (by simpa [Val.containsSym] using hc)
    exact ⟨ρ', .sumRight hce, fun x hx => by
      obtain ⟨σ, rfl, hc, hfr⟩ := hchg x hx; exact ⟨σ, rfl, by simpa [Val.containsSym] using hc, hfr⟩⟩
  | @sym σ σ' τ hm hfresh =>
    obtain ⟨_, hv, hlook⟩ := h_in σ (by simp [Val.containsSym])
    refine ⟨ρ.set (symVar σ') hv, .sym hm hfresh hlook, fun x hx => ?_⟩
    rw [HLLCEnv.lookup?_set] at hx
    split at hx
    · rename_i heq; exact ⟨σ', heq, by simp [Val.containsSym], hfresh⟩
    · exact absurd rfl hx
  | @pair v₀ v'₀ v₁ v'₁ h₀ h₁ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁, hce₀, hchg₀⟩ := ih₀ fun σ hc => h_in σ (by simp [Val.containsSym, hc])
    have h₁_in : ∀ σ, v₁.containsSym σ = Bool.true → ¬ Ω.FreshSym σ ∧ ∃ hv, ρ₁.lookup? (symVar σ) = some hv := by
      intro σ hc
      obtain ⟨hnf, hv, hlook⟩ := h_in σ (by simp [Val.containsSym, hc])
      refine ⟨hnf, hv, ?_⟩
      by_cases hchg : ρ₁.lookup? (symVar σ) = ρ.lookup? (symVar σ)
      · rw [hchg, hlook]
      · obtain ⟨σ', heq, _, hfr'⟩ := hchg₀ (symVar σ) hchg
        rw [← symVar_inj.mp heq] at hfr'; exact absurd hfr' hnf
    obtain ⟨ρ₂, hce₁, hchg₁⟩ := ih₁ h₁_in
    refine ⟨ρ₂, .pair hce₀ hce₁ hdisj, fun x hx => ?_⟩
    by_cases h1 : ρ₂.lookup? x = ρ₁.lookup? x
    · rw [h1] at hx; obtain ⟨σ, rfl, hc, hfr⟩ := hchg₀ x hx
      exact ⟨σ, rfl, by simp [Val.containsSym, hc], hfr⟩
    · obtain ⟨σ, rfl, hc, hfr⟩ := hchg₁ x h1
      exact ⟨σ, rfl, by simp [Val.containsSym, hc], hfr⟩

private theorem list_map_eq_self {α : Type _} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem Val.substSym_eq_self_of_containsSym_false {v : Val} {σ : SymId} {w : Val}
    (hc : v.containsSym σ = Bool.false) : Val.substSym σ w v = v := by
  induction v with
  | sym σ' τ' =>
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
  | mk absId regions vals =>
    simp only [RegionAbs.substSym, RegionAbs.mk.injEq, true_and]
    refine list_map_eq_self fun v hv => Val.substSym_eq_self_of_containsSym_false ?_
    have hzv := absSumCnt_mem_eq_zero hz hA hv
    cases hc : v.containsSym σ with
    | false => rfl
    | true => exfalso; have := Val.containsSym_iff_countSym_pos.mp hc; omega

theorem Val.ty_eq_of_substSym {v : Val} {σ : SymId} {w : Val}
    (hty : ValHasSymTy σ w.ty v) : (Val.substSym σ w v).ty = v.ty := by
  induction v with
  | sym σ' τ' =>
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
    (hf_w : w.treeSum f = 0) (hf_base : ∀ σ' τ', f (.sym σ' τ') = 0) :
    (Val.substSym σ w v).treeSum f = v.treeSum f := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.substSym]
    split
    · rw [hf_w, Val.treeSum, hf_base]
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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
  | sym σ' τ' =>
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
  | sym σ' τ' =>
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
  | sym σ₁ τ₁ =>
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
  have hany : ∀ f : Val → Nat, w.treeSum f = 0 → (∀ σ' τ', f (.sym σ' τ') = 0) →
      (State.AnyValTree f (Ω.substSym σ w) ↔ State.AnyValTree f Ω) := fun f hfw hfb => by
    constructor <;> rintro (⟨id, u, hg, hp⟩ | hA)
    · rw [State.substSym_apply] at hg; cases hget : Ω id with
      | none => rw [hget] at hg; cases hg
      | some v => rw [hget] at hg; cases hg; rw [Val.substSym_treeSum_eq hfw hfb] at hp; exact .inl ⟨id, v, hget, hp⟩
    · rw [habs] at hA; exact .inr hA
    · refine .inl ⟨id, Val.substSym σ w u, by rw [State.substSym_apply, hg]; rfl, ?_⟩
      rwa [Val.substSym_treeSum_eq hfw hfb]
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
    rw [State.containsLoanShr_iff_anyValTree, hany _ (hzero.1 ℓ).1 (fun _ _ => rfl),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        ((hany _ (hzero.1 ℓ).2.1 (fun _ _ => rfl)).mp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        ((hany _ (hzero.1 ℓ).2.2.1 (fun _ _ => rfl)).mp ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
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
    exact (hany _ (hzero.1 ℓ).2.2.2.1 (fun _ _ => rfl)).mpr hc

private theorem valAllSymTys_countSym_props {u : Val} {σ : SymId} :
    (∀ τ', (σ, τ') ∈ valAllSymTys u → 1 ≤ u.countSym σ) ∧
    (u.countSym σ ≤ 1 → ∀ τ₁ τ₂, (σ, τ₁) ∈ valAllSymTys u → (σ, τ₂) ∈ valAllSymTys u → τ₁ = τ₂) := by
  induction u with
  | sym σ' τ' =>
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

theorem State.lookup_valAllSymTys_of_not_insideAbs {Ω : LLBCSharp.State} {h : Hole} {v : Val}
    (hnot : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) :
    ∃ id u, Ω id = some u ∧ ∀ σ τ, (σ, τ) ∈ valAllSymTys v → (σ, τ) ∈ valAllSymTys u := by
  induction h generalizing v with
  | id i => exact ⟨i, v, hlook, fun _ _ hm => hm⟩
  | abs _ _ => simp [Hole.insideAbs] at hnot
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnot
    cases δ <;> dsimp only [State.lookup] at hlook <;> cases hup : Ω.lookup h with
    | none => simp [hup] at hlook
    | some w =>
      rw [hup] at hlook
      obtain ⟨id, u, hg, hmem⟩ := ih hnot hup
      refine ⟨id, u, hg, fun σ τ hm => hmem σ τ ?_⟩
      cases w <;> simp at hlook <;> try contradiction
      all_goals (subst hlook; simp [valAllSymTys, hm])

theorem SubstPlainSpec.of_freshSym {Ω : LLBCSharp.State} {σ : SymId} {w : Val}
    (hfr : Ω.FreshSym σ) (hpl : w.isPlainVal = Bool.true) (hsz : w.sizeof = w.ty.sizeof)
    (hcz : w.countSym σ = 0) (hle : ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ')) :
    SubstPlainSpec Ω σ w :=
  have hz := isZeroOf_countSym_of_freshSym hfr
  ⟨⟨fun id v hg τ' hm => absurd (valAllSymTys_countSym_props.1 τ' hm) (by have := hz.1 id v hg; omega),
    fun A hA v hv τ' hm => absurd (valAllSymTys_countSym_props.1 τ' hm) (by have := absSumCnt_mem_eq_zero hz.2 hA hv; omega)⟩,
   hz.2, hpl, hsz, hcz, hle⟩

theorem SubstPlainSpec.of_mut_sym_lookup {Ω : LLBCSharp.State} {h : Hole} {σ : SymId} {τ : Ty} {w : Val}
    (hΩ : PartialStateWF Ω) (hnot : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some (.sym σ τ))
    (hw_ty : w.ty = τ) (hpl : w.isPlainVal = Bool.true) (hsz : w.sizeof = w.ty.sizeof)
    (hcz : w.countSym σ = 0) (hle : ∀ σ', w.countSym σ' ≤ 1 ∧ (1 ≤ w.countSym σ' → Ω.FreshSym σ')) :
    SubstPlainSpec Ω σ w := by
  obtain ⟨id₀, u₀, hg₀, hmem⟩ := State.lookup_valAllSymTys_of_not_insideAbs hnot hlook
  have hm₀ : (σ, τ) ∈ valAllSymTys u₀ := hmem σ τ (by simp [valAllSymTys])
  have hpos : 1 ≤ u₀.countSym σ := valAllSymTys_countSym_props.1 τ hm₀
  obtain ⟨ha1, ha2, _, ha4⟩ := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
  have habs_z : absSumCnt (Val.countSym σ) Ω.abs = 0 :=
    Classical.byContradiction fun hne => ha4 ⟨⟨id₀, u₀, hg₀, hpos⟩, Nat.pos_of_ne_zero hne⟩
  refine ⟨⟨fun id v hg τ' hm => ?_, fun A hA v hv τ' hm => ?_⟩, habs_z, hpl, hsz, hcz, hle⟩
  · rw [hw_ty]
    by_cases hid : id = id₀
    · subst hid; rw [hg₀] at hg; cases hg
      exact valAllSymTys_countSym_props.2 (ha1 id u₀ hg₀) τ' τ hm hm₀
    · exfalso; have := ha2 id₀ id u₀ v (Ne.symm hid) hg₀ hg hpos
      have := valAllSymTys_countSym_props.1 τ' hm; omega
  · exfalso; have := absSumCnt_mem_eq_zero habs_z hA hv
    have := valAllSymTys_countSym_props.1 τ' hm; omega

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

theorem EvalOp.preserves_freshSym {m : SymMode} {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val}
    {σ : SymId} (hall : Ω.AllUniqueAbs) (heval : EvalOp m Ω op v Ω') (hfr : Ω.FreshSym σ) :
    Ω'.FreshSym σ :=
  freshSym_of_isZeroOf_countSym (heval.isZeroOf_countSym hall (isZeroOf_countSym_of_freshSym hfr))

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

theorem EvalOpNoShr.to_env {m : SymMode} {Ω Ω' : LLBCSharp.State} {ρ : HLLCEnv}
    {op : Operand} {v : Val} (hall : Ω.AllUniqueAbs)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ.lookup? (symVar σ) = some hv)
    (heval : EvalOpNoShr m Ω op v Ω') :
    ∃ ρ', EvalOpEnvNoShr m { Ω := Ω, ρ := ρ } op v { Ω := Ω', ρ := ρ' } ∧
      ∀ x, ρ'.lookup? x ≠ ρ.lookup? x → ∃ σ, x = symVar σ ∧ Ω'.FreshSym σ := by
  induction heval generalizing ρ with
  | const _ l => exact ⟨ρ, .const _ l, fun _ h => absurd rfl h⟩
  | move hr hl hc hu hs => exact ⟨ρ, .move hr hl hc hu hs, fun _ h => absurd rfl h⟩
  | copy hr hl hs hno hc =>
    obtain ⟨ρ', hce, hchg⟩ := CopyVal.to_copyValEnv hc fun σ hcs =>
      have hnf := not_freshSym_of_lookup_containsSym hl hcs
      ⟨hnf, hsym σ hnf⟩
    exact ⟨ρ', .copy hr hl hs hno hce, fun x hx => by
      obtain ⟨σ, rfl, _, hfr⟩ := hchg x hx; exact ⟨σ, rfl, hfr⟩⟩
  | sumLeft _ ih =>
    obtain ⟨ρ', he, hchg⟩ := ih hall hsym; exact ⟨ρ', .sumLeft he, hchg⟩
  | sumRight _ ih =>
    obtain ⟨ρ', he, hchg⟩ := ih hall hsym; exact ⟨ρ', .sumRight he, hchg⟩
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ h₀ h₁ hd ih₀ ih₁ =>
    obtain ⟨ρ₁, he₀, hchg₀⟩ := ih₀ hall hsym
    have hall₁ : Ω₁.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall
    have hsym₁ : ∀ σ, ¬ Ω₁.FreshSym σ → ∃ hv, ρ₁.lookup? (symVar σ) = some hv := fun σ hnf₁ => by
      have hnf₀ : ¬ Ω₀.FreshSym σ := fun hfr₀ => hnf₁ (EvalOp.preserves_freshSym hall h₀.to_evalOp hfr₀)
      obtain ⟨hv, hlook⟩ := hsym σ hnf₀
      refine ⟨hv, ?_⟩
      by_cases hchg : ρ₁.lookup? (symVar σ) = ρ.lookup? (symVar σ)
      · rw [hchg, hlook]
      · obtain ⟨σ', heq, hfr'⟩ := hchg₀ (symVar σ) hchg
        rw [symVar_inj.mp heq] at hnf₁; exact absurd hfr' hnf₁
    obtain ⟨ρ₂, he₁, hchg₁⟩ := ih₁ hall₁ hsym₁
    refine ⟨ρ₂, .pair he₀ he₁ hd, fun x hx => ?_⟩
    by_cases h1 : ρ₂.lookup? x = ρ₁.lookup? x
    · rw [h1] at hx; obtain ⟨σ, rfl, hfr₀⟩ := hchg₀ x hx
      exact ⟨σ, rfl, EvalOp.preserves_freshSym hall₁ h₁.to_evalOp hfr₀⟩
    · exact hchg₁ x h1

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

theorem EvalRvalNoShr.to_evalRval {m : SymMode} {Ω Ω' : LLBCSharp.State} {rv : Rval} {v : Val}
    (h : EvalRvalNoShr m Ω rv v Ω') : EvalRval m Ω rv v Ω' := by
  cases h with
  | op h => exact .op h.to_evalOp
  | mutBorrow hr hl hc hfr hu hs heq => exact .mutBorrow hr hl hc hfr hu hs heq
  | unOpNeg h => exact .unOpNeg h.to_evalOp
  | unOpNot h => exact .unOpNot h.to_evalOp
  | binOpAdd h₀ h₁ => exact .binOpAdd h₀.to_evalOp h₁.to_evalOp
  | binOpSub h₀ h₁ => exact .binOpSub h₀.to_evalOp h₁.to_evalOp
  | binOpMul h₀ h₁ => exact .binOpMul h₀.to_evalOp h₁.to_evalOp
  | binOpLe h₀ h₁ => exact .binOpLe h₀.to_evalOp h₁.to_evalOp
  | binOpEq h₀ h₁ => exact .binOpEq h₀.to_evalOp h₁.to_evalOp
  | unOpNegSym hm h hfr => exact .unOpNegSym hm h.to_evalOp hfr
  | unOpNotSym hm h hfr => exact .unOpNotSym hm h.to_evalOp hfr
  | binOpArithSym hm hb h₀ h₁ hi₀ hi₁ hnc hfr =>
    exact .binOpArithSym hm hb h₀.to_evalOp h₁.to_evalOp hi₀ hi₁ hnc hfr
  | binOpCmpSym hm hb h₀ h₁ hi₀ hi₁ hnc hfr =>
    exact .binOpCmpSym hm hb h₀.to_evalOp h₁.to_evalOp hi₀ hi₁ hnc hfr

theorem EvalRvalNoShr.abs_eq {m : SymMode} {Ω Ω' : LLBCSharp.State} {rv : Rval} {v : Val}
    (h : EvalRvalNoShr m Ω rv v Ω') : Ω'.abs = Ω.abs := by
  cases h with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ => exact EvalOp.abs_eq h.to_evalOp
  | mutBorrow hr _ _ _ hu _ _ =>
    exact State.update_abs_eq_of_not_insideAbs (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hu
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact (EvalOp.abs_eq h₁.to_evalOp).trans (EvalOp.abs_eq h₀.to_evalOp)

theorem EvalOp.treeSum_fLoanShr_zero {m : SymMode} {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val}
    (h : EvalOp m Ω op v Ω') (ℓ : Loan) : v.treeSum (fLoanShr ℓ) = 0 := by
  induction h with
  | move _ _ hv _ _ => exact Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv ℓ
  | copy _ hc => exact hc.treeSum_fLoanShr_eq_zero ℓ
  | const => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.treeSum, ih₀, ih₁]

private theorem mutBorrow_containsBorrowShrRes_or {Ω Ω' : LLBCSharp.State} {h : Hole} {v : Val}
    {ℓ_mut ℓ : Loan} {τ : Ty} (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some v)
    (hupd : Ω.update h (.loanMut ℓ_mut τ) = some Ω') (hc : Ω.containsBorrowShrRes ℓ) :
    Ω'.containsBorrowShrRes ℓ ∨ (Val.borrowMut ℓ_mut v).containsBorrowShrRes ℓ = Bool.true := by
  by_cases hbv : v.containsBorrowShrRes ℓ = Bool.true
  · exact .inr (by simpa [Val.containsBorrowShrRes] using hbv)
  · left
    have hfalse : v.containsBorrowShrRes ℓ = Bool.false := by cases hc_eq : v.containsBorrowShrRes ℓ <;> simp_all
    rw [State.containsBorrowShrRes_iff_anyValTree] at hc ⊢
    exact State.AnyValTree.to_update_le hlook hupd (hall.uniqueAbsIn _)
      (by simp [Val.treeSum, fBorShrRes, val_treeSum_fBorShrRes_eq_zero hfalse]) hc

private theorem containsBorrowShrRes_false_of_isIntOrSymInt {ℓ : Loan} {v : Val}
    (h : v.isIntOrSymInt = Bool.true) : v.containsBorrowShrRes ℓ = Bool.false := by
  cases v <;> simp [Val.isIntOrSymInt, Val.containsBorrowShrRes] at h ⊢

theorem EvalRvalNoShr.containsBorrowShrRes_or {m : SymMode} {Ω Ω' : LLBCSharp.State}
    {rv : Rval} {v : Val} {ℓ : Loan} (hall : Ω.AllUniqueAbs)
    (hrv : EvalRvalNoShr m Ω rv v Ω') (hc : Ω.containsBorrowShrRes ℓ) :
    Ω'.containsBorrowShrRes ℓ ∨ v.containsBorrowShrRes ℓ = Bool.true := by
  cases hrv with
  | op h => exact EvalOp.containsBorrowShrRes_or hall h.to_evalOp hc
  | mutBorrow _ hl _ _ hu _ _ => exact mutBorrow_containsBorrowShrRes_or hall hl hu hc
  | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    rcases EvalOp.containsBorrowShrRes_or hall h.to_evalOp hc with h1 | hbad
    · exact .inl h1
    · simp [Val.containsBorrowShrRes] at hbad
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    rcases EvalOp.containsBorrowShrRes_or hall h₀.to_evalOp hc with h1 | hbad
    · rcases EvalOp.containsBorrowShrRes_or (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall) h₁.to_evalOp h1 with h2 | hbad2
      · exact .inl h2
      · simp [Val.containsBorrowShrRes] at hbad2
    · simp [Val.containsBorrowShrRes] at hbad
  | binOpArithSym _ _ h₀ h₁ hi₀ hi₁ _ _ | binOpCmpSym _ _ h₀ h₁ hi₀ hi₁ _ _ =>
    rcases EvalOp.containsBorrowShrRes_or hall h₀.to_evalOp hc with h1 | hbad
    · rcases EvalOp.containsBorrowShrRes_or (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall) h₁.to_evalOp h1 with h2 | hbad2
      · exact .inl h2
      · rw [containsBorrowShrRes_false_of_isIntOrSymInt hi₁] at hbad2; cases hbad2
    · rw [containsBorrowShrRes_false_of_isIntOrSymInt hi₀] at hbad; cases hbad

theorem EvalRvalNoShr.preserves_freshSym {m : SymMode} {Ω Ω' : LLBCSharp.State} {rv : Rval} {v : Val}
    {σ : SymId} (hall : Ω.AllUniqueAbs) (hrv : EvalRvalNoShr m Ω rv v Ω') (hfr : Ω.FreshSym σ) :
    Ω'.FreshSym σ := by
  cases hrv with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    exact EvalOp.preserves_freshSym hall h.to_evalOp hfr
  | mutBorrow _ hl _ _ hu _ _ =>
    exact freshSym_of_isZeroOf_countSym (IsZeroOf.of_update_zero (valStepAdditive_countSym σ)
      (isZeroOf_countSym_of_freshSym hfr) hl hu (hall.uniqueAbsIn _) rfl)
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact EvalOp.preserves_freshSym (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall)
      h₁.to_evalOp (EvalOp.preserves_freshSym hall h₀.to_evalOp hfr)

theorem EvalRvalNoShr.treeSum_fLoanShr_zero {m : SymMode} {Ω Ω' : LLBCSharp.State}
    {rv : Rval} {v : Val} (hrv : EvalRvalNoShr m Ω rv v Ω') (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 := by
  cases hrv with
  | op h => exact EvalOp.treeSum_fLoanShr_zero h.to_evalOp ℓ
  | mutBorrow _ _ hcan _ _ _ _ => simpa [Val.treeSum, fLoanShr] using Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hcan ℓ
  | _ => rfl

private theorem evalVal_of_isIntOrSymInt (Ω : LLBCSharp.State) (ρ : HLLCEnv) {v : Val}
    (h : v.isIntOrSymInt = Bool.true) : ∃ hv?, EvalVal Ω ρ v hv? := by
  cases v with
  | lit l => exact ⟨_, .lit l⟩
  | sym σ τ => exact ⟨_, .sym σ τ⟩
  | _ => simp [Val.isIntOrSymInt] at h

private theorem evalOpNoShr_chain_to_env {m : SymMode} {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {ρ : HLLCEnv}
    {o₀ o₁ : Operand} {v₀ v₁ : Val} (hall : Ω₀.AllUniqueAbs)
    (hsym : ∀ σ, ¬ Ω₀.FreshSym σ → ∃ hv, ρ.lookup? (symVar σ) = some hv)
    (h₀ : EvalOpNoShr m Ω₀ o₀ v₀ Ω₁) (h₁ : EvalOpNoShr m Ω₁ o₁ v₁ Ω₂) :
    ∃ ρ₁ ρ₂, EvalOpEnvNoShr m { Ω := Ω₀, ρ := ρ } o₀ v₀ { Ω := Ω₁, ρ := ρ₁ } ∧
      EvalOpEnvNoShr m { Ω := Ω₁, ρ := ρ₁ } o₁ v₁ { Ω := Ω₂, ρ := ρ₂ } ∧
      ∀ x, ρ₂.lookup? x ≠ ρ.lookup? x → ∃ σ, x = symVar σ ∧ Ω₂.FreshSym σ := by
  obtain ⟨ρ₁, he₀, hchg₀⟩ := EvalOpNoShr.to_env hall hsym h₀
  have hall₁ : Ω₁.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall
  have hsym₁ : ∀ σ, ¬ Ω₁.FreshSym σ → ∃ hv, ρ₁.lookup? (symVar σ) = some hv := fun σ hnf₁ => by
    have hnf₀ : ¬ Ω₀.FreshSym σ := fun hfr₀ => hnf₁ (EvalOp.preserves_freshSym hall h₀.to_evalOp hfr₀)
    obtain ⟨hv, hlook⟩ := hsym σ hnf₀
    refine ⟨hv, ?_⟩
    by_cases hchg : ρ₁.lookup? (symVar σ) = ρ.lookup? (symVar σ)
    · rw [hchg, hlook]
    · obtain ⟨σ', heq, hfr'⟩ := hchg₀ (symVar σ) hchg
      rw [symVar_inj.mp heq] at hnf₁; exact absurd hfr' hnf₁
  obtain ⟨ρ₂, he₁, hchg₁⟩ := EvalOpNoShr.to_env hall₁ hsym₁ h₁
  refine ⟨ρ₁, ρ₂, he₀, he₁, fun x hx => ?_⟩
  by_cases h_eq : ρ₂.lookup? x = ρ₁.lookup? x
  · rw [h_eq] at hx; obtain ⟨σ, rfl, hfr₀⟩ := hchg₀ x hx
    exact ⟨σ, rfl, EvalOp.preserves_freshSym hall₁ h₁.to_evalOp hfr₀⟩
  · exact hchg₁ x h_eq

theorem EvalRvalNoShr.to_env {m : SymMode} {Ω Ω' : LLBCSharp.State} {ρ : HLLCEnv}
    {rv : Rval} {v : Val} (hall : Ω.AllUniqueAbs)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ.lookup? (symVar σ) = some hv)
    (hrv : EvalRvalNoShr m Ω rv v Ω') :
    ∃ ρ', EvalRvalEnvNoShr m { Ω := Ω, ρ := ρ } rv v { Ω := Ω', ρ := ρ' } ∧
      ∀ x, ρ'.lookup? x ≠ ρ.lookup? x → ∃ σ, x = symVar σ ∧ Ω'.FreshSym σ := by
  have hset_chg : ∀ {ρ₁ : HLLCEnv} {σ' : SymId} {w : HLLC.Val},
      (∀ x, ρ₁.lookup? x ≠ ρ.lookup? x → ∃ σ, x = symVar σ ∧ Ω'.FreshSym σ) →
      Ω'.FreshSym σ' →
      ∀ x, (ρ₁.set (symVar σ') w).lookup? x ≠ ρ.lookup? x → ∃ σ, x = symVar σ ∧ Ω'.FreshSym σ := by
    intro ρ₁ σ' w hchg hfr' x hx
    rw [HLLCEnv.lookup?_set] at hx
    split at hx
    · rename_i heq; exact ⟨σ', heq, hfr'⟩
    · exact hchg x hx
  cases hrv with
  | op h => obtain ⟨ρ', he, hc⟩ := EvalOpNoShr.to_env hall hsym h; exact ⟨ρ', .op he, hc⟩
  | mutBorrow hr hl hc hfr hu hs heq =>
    exact ⟨ρ, .mutBorrow hr hl hc hfr hu hs heq, fun _ h => absurd rfl h⟩
  | unOpNeg h => obtain ⟨ρ', he, hc⟩ := EvalOpNoShr.to_env hall hsym h; exact ⟨ρ', .unOpNeg he, hc⟩
  | unOpNot h => obtain ⟨ρ', he, hc⟩ := EvalOpNoShr.to_env hall hsym h; exact ⟨ρ', .unOpNot he, hc⟩
  | binOpAdd h₀ h₁ =>
    obtain ⟨_, ρ₂, he₀, he₁, hc⟩ := evalOpNoShr_chain_to_env hall hsym h₀ h₁
    exact ⟨ρ₂, .binOpAdd he₀ he₁, hc⟩
  | binOpSub h₀ h₁ =>
    obtain ⟨_, ρ₂, he₀, he₁, hc⟩ := evalOpNoShr_chain_to_env hall hsym h₀ h₁
    exact ⟨ρ₂, .binOpSub he₀ he₁, hc⟩
  | binOpMul h₀ h₁ =>
    obtain ⟨_, ρ₂, he₀, he₁, hc⟩ := evalOpNoShr_chain_to_env hall hsym h₀ h₁
    exact ⟨ρ₂, .binOpMul he₀ he₁, hc⟩
  | binOpLe h₀ h₁ =>
    obtain ⟨_, ρ₂, he₀, he₁, hc⟩ := evalOpNoShr_chain_to_env hall hsym h₀ h₁
    exact ⟨ρ₂, .binOpLe he₀ he₁, hc⟩
  | binOpEq h₀ h₁ =>
    obtain ⟨_, ρ₂, he₀, he₁, hc⟩ := evalOpNoShr_chain_to_env hall hsym h₀ h₁
    exact ⟨ρ₂, .binOpEq he₀ he₁, hc⟩
  | unOpNegSym hm h hfr =>
    obtain ⟨ρ', he, hc⟩ := EvalOpNoShr.to_env hall hsym h
    exact ⟨_, .unOpNegSym hm he hfr, hset_chg hc hfr⟩
  | unOpNotSym hm h hfr =>
    obtain ⟨ρ', he, hc⟩ := EvalOpNoShr.to_env hall hsym h
    exact ⟨_, .unOpNotSym hm he hfr, hset_chg hc hfr⟩
  | binOpArithSym hm hb h₀ h₁ hi₀ hi₁ hnc hfr =>
    obtain ⟨ρ₁, ρ₂, he₀, he₁, hc⟩ := evalOpNoShr_chain_to_env hall hsym h₀ h₁
    obtain ⟨_, hev₀⟩ := evalVal_of_isIntOrSymInt _ ρ₁ hi₀
    obtain ⟨_, hev₁⟩ := evalVal_of_isIntOrSymInt _ ρ₂ hi₁
    exact ⟨_, .binOpArithSym hm hb he₀ he₁ hi₀ hi₁ hnc hfr hev₀ hev₁, hset_chg hc hfr⟩
  | binOpCmpSym hm hb h₀ h₁ hi₀ hi₁ hnc hfr =>
    obtain ⟨ρ₁, ρ₂, he₀, he₁, hc⟩ := evalOpNoShr_chain_to_env hall hsym h₀ h₁
    obtain ⟨_, hev₀⟩ := evalVal_of_isIntOrSymInt _ ρ₁ hi₀
    obtain ⟨_, hev₁⟩ := evalVal_of_isIntOrSymInt _ ρ₂ hi₁
    exact ⟨_, .binOpCmpSym hm hb he₀ he₁ hi₀ hi₁ hnc hfr hev₀ hev₁, hset_chg hc hfr⟩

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr] at h

private theorem State.not_containsLoanShr_of_freshLoan {Ω : LLBCSharp.State} {ℓ : Loan}
    (hfr : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanShr ℓ := fun hshr => hfr <| by
  rcases hshr with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
  · exact .inl ⟨id, v, hg, Val.containsLoan_of_containsLoanShr hc⟩
  · refine .inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsLoanShr, RegionAbs.containsLoan, List.any_eq_true] at hc ⊢
    obtain ⟨v, hv, hcv⟩ := hc
    exact ⟨v, hv, Val.containsLoan_of_containsLoanShr hcv⟩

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
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
    exact aux v hcan
  have hcnt_bm_eq : ∀ (ℓ' : Loan) (w : Val), w.countBorrowMut ℓ' = w.treeSum (fBorMut ℓ') := by
    intro ℓ' w; induction w with
    | borrowMut ℓ₀ u ih => simp [Val.countBorrowMut, Val.treeSum, fBorMut, ih]
    | pair _ _ ih₀ ih₁ => simp [Val.countBorrowMut, Val.treeSum, ih₀, ih₁]
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => simp [Val.countBorrowMut, Val.treeSum, fBorMut, ih]
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

private theorem valHasNoLoanShr_zero {v : Val} (h : valHasNoLoanShr v = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 ∧ v.countLoanShr ℓ = 0 := by
  induction v with
  | loanShr => simp [valHasNoLoanShr] at h
  | pair _ _ ih₀ ih₁ =>
    simp only [valHasNoLoanShr, Bool.and_eq_true] at h
    have a := ih₀ h.1; have b := ih₁ h.2
    simp [Val.treeSum, Val.countLoanShr, a.1, a.2, b.1, b.2]
  | left _ _ ih | right _ _ ih => simp only [valHasNoLoanShr] at h; exact ih h
  | borrowMut _ _ ih =>
    simp only [valHasNoLoanShr] at h; obtain ⟨h1, h2⟩ := ih h
    exact ⟨by simp [Val.treeSum, fLoanShr, h1], by simpa [Val.countLoanShr] using h2⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.treeSum, fLoanShr, Val.countLoanShr]

private theorem valStepAdditive_lookup_zero {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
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
      exact absSumCnt_mem_eq_zero hz.2 (List.mem_of_find?_eq_some hfa) (List.mem_of_getElem? hlook)
  | step h δ ih =>
    cases δ
    · dsimp only [State.lookup] at hlook; cases hup : Ω.lookup h with
      | none => simp [hup] at hlook
      | some w =>
        rw [hup] at hlook
        cases w with
        | pair a b => have hw0 := ih hup; simp at hlook; have := hadd.pair_add a b; rw [hlook] at this hw0; omega
        | _ => simp at hlook
    · dsimp only [State.lookup] at hlook; cases hup : Ω.lookup h with
      | none => simp [hup] at hlook
      | some w =>
        rw [hup] at hlook
        cases w with
        | pair a b => have hw0 := ih hup; simp at hlook; have := hadd.pair_add a b; rw [hlook] at this hw0; omega
        | _ => simp at hlook
    · dsimp only [State.lookup] at hlook; cases hup : Ω.lookup h with
      | none => simp [hup] at hlook
      | some w =>
        rw [hup] at hlook
        cases w with
        | left a τ₁ => have hw0 := ih hup; simp at hlook; have := hadd.left_eq a τ₁; rw [hlook] at this hw0; omega
        | _ => simp at hlook
    · dsimp only [State.lookup] at hlook; cases hup : Ω.lookup h with
      | none => simp [hup] at hlook
      | some w =>
        rw [hup] at hlook
        cases w with
        | right a τ₀ => have hw0 := ih hup; simp at hlook; have := hadd.right_eq a τ₀; rw [hlook] at this hw0; omega
        | _ => simp at hlook
    · dsimp only [State.lookup] at hlook; cases hup : Ω.lookup h with
      | none => simp [hup] at hlook
      | some w =>
        rw [hup] at hlook
        cases w with
        | borrowMut ℓ₀ a => have hw0 := ih hup; simp at hlook; have := hadd.borrowMut_ge ℓ₀ a; rw [hlook] at this hw0; omega
        | _ => simp at hlook
    · dsimp only [State.lookup] at hlook; cases hup : Ω.lookup h with
      | none => simp [hup] at hlook
      | some w =>
        rw [hup] at hlook
        cases w with
        | loanShr ℓ₀ a => have hw0 := ih hup; simp at hlook; have := hadd.loanShr_eq ℓ₀ a; rw [hlook] at this hw0; omega
        | _ => simp at hlook

private theorem atMostOneOf_assign_write {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω' Ω'' : LLBCSharp.State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hset : AtMostOneOf cnt (Ω'.set (.unnamed u) v)) (hΩ' : AtMostOneOf cnt Ω')
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (huniq : h.UniqueAbsIn Ω') (hnone' : Ω' (.unnamed u) = none) (hfresh : Ω'' (.unnamed u) = none) :
    AtMostOneOf cnt (Ω''.set (.unnamed u) v_p) := by
  by_cases hv0 : cnt v = 0
  · exact hΩ'.of_move_to_set hadd hlook hupd huniq hv0 hfresh (Nat.le_refl _)
  · have hz' := hset.isZeroOf_of_set hnone' (Nat.pos_of_ne_zero hv0)
    have hvp0 := valStepAdditive_lookup_zero hadd hz' hlook
    have hv1 : cnt v ≤ 1 := hset.1 (.unnamed u) v (State.set_self ..)
    exact (AtMostOneOf.of_zero_update hadd hz' hlook hupd huniq hv1).of_set_zero hfresh hvp0

theorem PartialStateWF.of_assign_write {Ω' Ω'' : LLBCSharp.State} {h : Hole} {v v_p : Val}
    {u : Unnamed} (hset : PartialStateWF (Ω'.set (.unnamed u) v))
    (hlook : Ω'.lookup h = some v_p) (hno_vp : valHasNoLoanShr v_p = Bool.true)
    (hv_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false) :
    PartialStateWF (Ω''.set (.unnamed u) v_p) := by
  have hnone' := State.update_get?_none_of_none hupd hfresh
  have hΩ' := PartialStateWF.of_set_none hnone' hset
  have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω') hnotAbs
  have hv_nostk := Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hv_shr
  have hvp_nostk := Val.noStackedLoanShr_of_treeSum_fLoanShr_zero (fun ℓ => (valHasNoLoanShr_zero hno_vp ℓ).1)
  have h_env_v := hset.envIsEnvVal (.unnamed u) v (State.set_self ..)
  have h_env_vp := hΩ'.envIsEnvVal.of_lookup hlook hnotAbs
  refine ⟨by unfold State.AllUniqueAbs; rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]; exact hΩ'.allUniqueAbs,
    ?_, ?_, ?_, ?_,
    (hΩ'.noStackedLoanShr.of_update hupd hv_nostk.2 (Or.inl hv_nostk.1)).set (.unnamed u) hvp_nostk.2,
    (hΩ'.envIsEnvVal.of_update hupd (fun _ => h_env_v)).set (.unnamed u) h_env_vp, ?_⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (valHasNoLoanShr_zero hno_vp ℓ).1,
      ← State.containsLoanShr_iff_anyValTree] at hshr
    have hshr' : Ω'.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases State.AnyValTree.of_update hupd hshr with h' | hpos
      · exact h'
      · have := hv_shr ℓ; omega
    have hshr_set : (Ω'.set (.unnamed u) v).containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr' ⊢
      exact anyValTree_of_set_none hnone' hshr'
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
    exact atMostOneOf_assign_write (valStepAdditive_countSym σ) ((atMostOneSym_iff).mp (hset.uniqueSym σ))
      ((atMostOneSym_iff).mp (hΩ'.uniqueSym σ)) hlook hupd huniq hnone' hfresh
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact atMostOneOf_assign_write (valStepAdditive_countLoanMut ℓ) ((atMostOneLoanMut_iff).mp (hset.uniqueLoanMut ℓ))
      ((atMostOneLoanMut_iff).mp (hΩ'.uniqueLoanMut ℓ)) hlook hupd huniq hnone' hfresh
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_assign_write (valStepAdditive_countBorrowMut ℓ) ((atMostOneBorrowMut_iff).mp (hset.uniqueBorrowMut ℓ))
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
    have hvp_l : v_p.badLoanShrTy ℓ τ_ref = 0 := by
      have := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref v_p
      have := (valHasNoLoanShr_zero hno_vp ℓ).2
      omega
    have hvp_b : v_p.badBorrowShrResTy ℓ τ_ref = 0 := Classical.byContradiction fun hne =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (Nat.pos_of_ne_zero hne) hzb'
    have hzl'' := isZeroOf_badLoanShrTy_of_update_le hzl' hlook hupd huniq (Or.inl hnotShr) (by omega)
    have hzb'' := IsZeroOf.of_hole_update_zero (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hzb' hlook hupd huniq hv_b
    exact ⟨τ_ref, hzl''.of_set_zero_general (.unnamed u) hvp_l, hzb''.of_set_zero_general (.unnamed u) hvp_b⟩

theorem assign_preserves_containsBorrowShrRes {m : SymMode} {Ω Ω' Ω'' : LLBCSharp.State}
    {rv : Rval} {p : Place} {h : Hole} {v v_p : Val} {u : Unnamed} {ℓ : Loan}
    (hall : Ω.AllUniqueAbs) (hrv : EvalRvalNoShr m Ω rv v Ω')
    (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'') (hfresh : Ω'' (.unnamed u) = none)
    (hc : Ω.containsBorrowShrRes ℓ) :
    (Ω''.set (.unnamed u) v_p).containsBorrowShrRes ℓ := by
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  rcases hrv.containsBorrowShrRes_or hall hc with h1 | hv
  · by_cases hvp : v_p.containsBorrowShrRes ℓ = Bool.true
    · exact .inl ⟨.unnamed u, v_p, State.set_self .., hvp⟩
    · have hvpf : v_p.containsBorrowShrRes ℓ = Bool.false := by cases h' : v_p.containsBorrowShrRes ℓ <;> simp_all
      have h2 : Ω''.containsBorrowShrRes ℓ := by
        rw [State.containsBorrowShrRes_iff_anyValTree] at h1 ⊢
        exact State.AnyValTree.to_update_le hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
          (by simp [val_treeSum_fBorShrRes_eq_zero hvpf]) h1
      exact State.containsBorrowShrRes_set_of_none hfresh h2
  · have h2 : Ω''.containsBorrowShrRes ℓ := by
      rw [State.containsBorrowShrRes_iff_anyValTree]
      exact State.AnyValTree.of_lookup (State.lookup_of_update hupd) ((Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mp hv)
    exact State.containsBorrowShrRes_set_of_none hfresh h2

private theorem val_countLoanShr_and_clean_zero_of_treeSum {v : Val}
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
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
  · induction v with
    | loanShr ℓ₀ _ => have := hz ℓ₀; simp [Val.treeSum, fLoanShr] at this
    | pair _ _ ih₀ ih₁ =>
      have a := ih₀ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      have b := ih₁ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      simp [Val.badLoanShrClean, a, b]
    | left _ _ ih | right _ _ ih => exact ih hz
    | borrowMut _ _ ih => exact ih fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

theorem assign_preserves_loanShr {m : SymMode} {Ω Ω' Ω'' : LLBCSharp.State}
    {rv : Rval} {p : Place} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (hrv : EvalRvalNoShr m Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) :
    (Ω''.set (.unnamed u) v_p).UniqueLoanShr ∧ (Ω''.set (.unnamed u) v_p).LoanShrClean := by
  obtain ⟨hu', hclean'⟩ := EvalRval.preserves_loanShr hrv.to_evalRval hall hu hclean
  have hall' : Ω'.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [hrv.abs_eq]; exact hall
  have hc := val_countLoanShr_and_clean_zero_of_treeSum (fun ℓ => hrv.treeSum_fLoanShr_zero ℓ)
  have hr := assign_write_loanShr hall' hu' hclean' hlook hupd hfresh
    (ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)) hc.1 hc.2
  exact ⟨hr.1, hr.2.1⟩

private theorem valAllSymTys_exists_of_containsSym {v : Val} {σ : SymId}
    (hc : v.containsSym σ = Bool.true) : ∃ τ, (σ, τ) ∈ valAllSymTys v := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
    exact ⟨τ', by simp [valAllSymTys]⟩
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · obtain ⟨τ, hm⟩ := ih₀ h₀; exact ⟨τ, by simp [valAllSymTys, hm]⟩
    · obtain ⟨τ, hm⟩ := ih₁ h₁; exact ⟨τ, by simp [valAllSymTys, hm]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym] at hc

private theorem uniqueSym_abs_lookup_disjoint {Ω : LLBCSharp.State} {h : Hole} {v : Val}
    (hΩ : PartialStateWF Ω) (hnot : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    {σ : SymId} (habs : ∃ A ∈ Ω.abs, A.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.false := by
  obtain ⟨id₀, u₀, hg₀, hmem⟩ := State.lookup_valAllSymTys_of_not_insideAbs hnot hlook
  cases hc : v.containsSym σ with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨τ, hτ⟩ := valAllSymTys_exists_of_containsSym hc
    have hpos := valAllSymTys_countSym_props.1 τ (hmem σ τ hτ)
    obtain ⟨A, hA, hAc⟩ := habs
    simp only [RegionAbs.containsSym, List.any_eq_true] at hAc
    obtain ⟨w, hw, hwc⟩ := hAc
    have hapos : 1 ≤ absSumCnt (Val.countSym σ) Ω.abs := Classical.byContradiction fun hle => by
      have hzv := absSumCnt_mem_eq_zero (cnt := Val.countSym σ) (by omega) hA hw
      have := Val.containsSym_iff_countSym_pos.mp hwc
      omega
    exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).2.2.2 ⟨⟨id₀, u₀, hg₀, hpos⟩, hapos⟩

private theorem evalOpNoShr_abs_disjoint_sym {m : SymMode} {Ω Ω' : LLBCSharp.State}
    {op : Operand} {v : Val} (hΩ : PartialStateWF Ω) (heval : EvalOpNoShr m Ω op v Ω')
    {σ : SymId} (habs : ∃ A ∈ Ω.abs, A.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.false := by
  induction heval with
  | const => rfl
  | move hr hl _ _ _ =>
    exact uniqueSym_abs_lookup_disjoint hΩ (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hl habs
  | copy _ _ _ _ hc =>
    cases h_eq : Val.containsSym σ _ with
    | false => rfl
    | true =>
      exfalso; obtain ⟨A, hA, hAc⟩ := habs
      exact (hc.freshSym_of_countSym_pos σ (Val.containsSym_iff_countSym_pos.mp h_eq)) (.inr ⟨A, hA, hAc⟩)
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ habs
  | @pair Ω₀ Ω₁ _ _ _ _ _ h₀ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff]
    have habs₁ : ∃ A ∈ Ω₁.abs, RegionAbs.containsSym σ A = Bool.true := by
      rw [EvalOp.abs_eq h₀.to_evalOp]; exact habs
    exact ⟨ih₀ hΩ habs, ih₁ (EvalOp.preserves_partialWF hΩ h₀.to_evalOp).1 habs₁⟩

theorem evalRvalNoShr_abs_disjoint_sym {m : SymMode} {Ω Ω' : LLBCSharp.State}
    {rv : Rval} {v : Val} (hΩ : PartialStateWF Ω) (hrv : EvalRvalNoShr m Ω rv v Ω')
    {σ : SymId} (habs : ∃ A ∈ Ω.abs, A.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.false := by
  cases hrv with
  | op h => exact evalOpNoShr_abs_disjoint_sym hΩ h habs
  | mutBorrow hr hl _ _ _ _ _ =>
    simpa [Val.containsSym] using
      uniqueSym_abs_lookup_disjoint hΩ (ResolvePlace.insideAbs_false_of_ne_imm hr (by decide)) hl habs
  | unOpNegSym _ h hfr | unOpNotSym _ h hfr =>
    cases h_eq : Val.containsSym σ _ with
    | false => rfl
    | true =>
      exfalso; obtain ⟨A, hA, hAc⟩ := habs
      simp only [Val.containsSym, beq_iff_eq] at h_eq; subst h_eq
      exact hfr (.inr ⟨A, by rw [EvalOp.abs_eq h.to_evalOp]; exact hA, hAc⟩)
  | binOpArithSym _ _ h₀ h₁ _ _ _ hfr | binOpCmpSym _ _ h₀ h₁ _ _ _ hfr =>
    cases h_eq : Val.containsSym σ _ with
    | false => rfl
    | true =>
      exfalso; obtain ⟨A, hA, hAc⟩ := habs
      simp only [Val.containsSym, beq_iff_eq] at h_eq; subst h_eq
      exact hfr (.inr ⟨A, by rw [EvalOp.abs_eq h₁.to_evalOp, EvalOp.abs_eq h₀.to_evalOp]; exact hA, hAc⟩)
  | _ => rfl

/-! ### General `EvalRval` & `Assign` WF Preservation (`AssignWF`) -/

theorem StateRelCore.preserves_partialWF {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (hΩ : PartialStateWF Ω_l) : PartialStateWF Ω_r :=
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
  · have hrel := StateRelCore.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
      (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
        (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl))
      hvalid
    exact StateRelCore.preserves_partialWF hrel hΩ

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
    {σ : SymId} (habs : ∃ A ∈ Ω'.abs, A.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.false := by
  have hset := (EvalRval.preserves_partialWF hΩ hrv).2 (.unnamed u) hnone'
  cases hc : v.containsSym σ with
  | false => rfl
  | true =>
    exfalso
    have hpos : 1 ≤ v.countSym σ := Val.containsSym_iff_countSym_pos.mp hc
    obtain ⟨A, hA, hAc⟩ := habs
    simp only [RegionAbs.containsSym, List.any_eq_true] at hAc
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

theorem ReorgWF.of_frame_and_abs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hwf : PartialStateWF Ω) (hu : Ω.UniqueLoanShr) (hclean : Ω.LoanShrClean)
    (henv_bor : (∀ id v ℓ, Ω id = some v → v.containsBorrowShrRes ℓ = Bool.true → qTargets ℓ = none) ∨
      Ω.EnvBorrowsHaveLoan)
    (hshr_bor : Ω.SharedLoansBorrowsHaveLoan)
    (habs_sym : ∀ σ τ, (∃ A ∈ Ω.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ))
    (habs_nr : ∀ A ∈ Ω.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) :
    OwnStateFrameAt (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      ⌜ReorgWF Ω ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ := by
  iintro Hfr
  icases OwnStateFrameAt.extract_envSymWT $$ Hfr with ⟨⟨%henvWT, _, %hbor_from_qt⟩, Hfr'⟩
  isplitl []
  · ipureintro
    refine ⟨hwf, hu, hclean, henv_bor.elim hbor_from_qt id, hshr_bor, ?_, ?_⟩
    · intro σ τ hcon
      rcases hcon with ⟨id, v, hg, hc⟩ | hA
      · exact (henvWT id v hg) σ τ hc
      · exact habs_sym σ τ hA
    · exact ⟨fun id v hg => valSymHasNoBorrows_of_envSymWTAt (henvWT id v hg), habs_nr⟩
  · iexact Hfr'

private theorem substMany_bindValSyms_congr {v : Val} {σ : SymId} {hv : HLLC.Val}
    (hno : v.containsSym σ = Bool.false) (e k₁ k₂ : HLLC.Expr)
    (hk : ∀ ρ : HLLCEnv, ρ.lookup? (symVar σ) = some hv → k₁.substMany ρ = k₂.substMany ρ) :
    ∀ ρ : HLLCEnv, ρ.lookup? (symVar σ) = some hv →
      (bindValSyms v e k₁).substMany ρ = (bindValSyms v e k₂).substMany ρ := by
  induction v generalizing e k₁ k₂ with
  | sym σ' _ =>
    intro ρ hρ
    simp only [Val.containsSym] at hno
    have hne : symVar σ' ≠ symVar σ := fun h => by
      have := symVar_inj.mp h; subst this; simp at hno
    simp only [bindValSyms, substMany_letIn]
    congr 1
    apply hk
    simp [HLLCEnv.lookup?_erase, Ne.symm hne, hρ]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hno
    exact ih₀ hno.1 (.fst e) _ _ (ih₁ hno.2 (.snd e) k₁ k₂ hk)
  | left _ _ ih => exact ih hno _ k₁ k₂ hk
  | right _ _ ih => exact ih hno _ k₁ k₂ hk
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hno e k₁ k₂ hk
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact fun ρ hρ => hk ρ hρ

private theorem substMany_applyAssignHLLC_var_eq_val {Ω₀ : LLBCSharp.State} {p : Place}
    {rv : Rval} {v v_p : Val} {u : Unnamed} {tmpIdx : Nat} {σ : SymId} {hv : HLLC.Val}
    (hv_disj : v.containsSym σ = Bool.false) {ρ₀ : HLLCEnv}
    (hρ₀ : ρ₀.lookup? (symVar σ) = some hv) :
    (applyAssignHLLC Ω₀ p rv v v_p u (.var (symVar σ)) tmpIdx).substMany ρ₀ =
      (applyAssignHLLC Ω₀ p rv v v_p u (.val hv) tmpIdx).substMany ρ₀ := by
  have hk_upd : ∀ k₁ k₂ : HLLC.Expr,
      (∀ ρ : HLLCEnv, ρ.lookup? (symVar σ) = some hv → k₁.substMany ρ = k₂.substMany ρ) →
      ∀ ρ : HLLCEnv, ρ.lookup? (symVar σ) = some hv →
        (HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω₀ p (.var (tmpAssnVar tmpIdx))) k₁).substMany ρ =
        (HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω₀ p (.var (tmpAssnVar tmpIdx))) k₂).substMany ρ := by
    intro k₁ k₂ hk ρ hρ
    simp only [substMany_letIn]; congr 1
    exact hk _ (by simp [HLLCEnv.lookup?_erase, symVar_ne_progVar, hρ])
  have hk_var : ∀ ρ : HLLCEnv, ρ.lookup? (symVar σ) = some hv →
      (HLLC.Expr.var (symVar σ)).substMany ρ = (HLLC.Expr.val hv).substMany ρ := by
    intro ρ hρ; rw [substMany_var_of_lookup?_some hρ, substMany_val]
  let b1 : HLLC.Expr := match rv with
    | .op _ | .unop _ _ | .binop _ _ _ => bindValSyms v (.var (tmpAssnVar tmpIdx))
        (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω₀ p (.var (tmpAssnVar tmpIdx))) (.var (symVar σ)))
    | _ => .letIn (progVar p.rootVar) (translatePlaceUpdate Ω₀ p (.var (tmpAssnVar tmpIdx))) (.var (symVar σ))
  let b2 : HLLC.Expr := match rv with
    | .op _ | .unop _ _ | .binop _ _ _ => bindValSyms v (.var (tmpAssnVar tmpIdx))
        (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω₀ p (.var (tmpAssnVar tmpIdx))) (.val hv))
    | _ => .letIn (progVar p.rootVar) (translatePlaceUpdate Ω₀ p (.var (tmpAssnVar tmpIdx))) (.val hv)
  have hk_sym : ∀ ρ : HLLCEnv, ρ.lookup? (symVar σ) = some hv → b1.substMany ρ = b2.substMany ρ := by
    cases rv <;> dsimp only [b1, b2]
    all_goals first
      | exact substMany_bindValSyms_congr hv_disj _ _ _ (hk_upd _ _ hk_var)
      | exact hk_upd _ _ hk_var
  have hk_eval : ∀ ρ : HLLCEnv, ρ.lookup? (symVar σ) = some hv →
      (HLLC.Expr.letIn (tmpAssnVar tmpIdx) (translateRval Ω₀ rv) b1).substMany ρ =
      (HLLC.Expr.letIn (tmpAssnVar tmpIdx) (translateRval Ω₀ rv) b2).substMany ρ := by
    intro ρ hρ; simp only [substMany_letIn]; congr 1
    exact hk_sym _ (by
      have hne : symVar σ ≠ tmpAssnVar tmpIdx := fun h => by
        have := congrArg (fun s : String => s.toList[1]?) h
        simp [symVar, tmpAssnVar] at this
      simp [HLLCEnv.lookup?_erase, hne, hρ])
  by_cases hbot : v_p.isBot = Bool.true
  · simp only [applyAssignHLLC, hbot, ↓reduceIte]
    exact hk_eval ρ₀ hρ₀
  · simp only [applyAssignHLLC, hbot, Bool.false_eq_true, ↓reduceIte, substMany_letIn]
    congr 2
    exact hk_sym _ (by
      have hne : symVar σ ≠ tmpAssnVar tmpIdx := fun h => by
        have := congrArg (fun s : String => s.toList[1]?) h
        simp [symVar, tmpAssnVar] at this
      simp [HLLCEnv.lookup?_erase, symVar_ne_anonVar σ u, hne, hρ₀])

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

theorem applyAssignHLLC_recover_abs_sym {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {Ω₀ Ω_fin : LLBCSharp.State} {ρ₀ ρ_final : HLLCEnv}
    {p : Place} {rv : Rval} {v v_p : Val} {u : Unnamed} {tmpIdx : Nat}
    {σ : SymId} {hv₀ : HLLC.Val}
    (hnf : ¬ Ω_fin.FreshSym σ)
    (hv_disj : v.containsSym σ = Bool.false) (hρ₀ : ρ₀.lookup? (symVar σ) = some hv₀)
    (hrho : ({ Ω := Ω_fin, ρ := ρ_final } : EnvState).RhoWF)
    (heq_wp : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC Ω₀ p rv v v_p u k tmpIdx).substMany ρ₀) Ψ =
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ_final) Ψ) :
    ⊢ (|={E}=> ⌜ρ_final.lookup? (symVar σ) = some hv₀⌝ : IProp GF) := by
  obtain ⟨hv_fin, hlook_fin⟩ := hrho.sym_bound σ hnf
  let Ψ : HLLC.Iris.Post GF := fun r => iprop(⌜r = HLLC.Iris.RtVal.val hv₀⌝)
  have h1 := heq_wp (.var (symVar σ)) Ψ
  have h2 := heq_wp (.val hv₀) Ψ
  rw [substMany_applyAssignHLLC_var_eq_val hv_disj hρ₀] at h1
  have h3 := h1.symm.trans h2
  dsimp only [HLLC.Iris.wpM] at h3; rw [substMany_var_of_lookup?_some hlook_fin, substMany_val, HLLC.Iris.wpWith_val, HLLC.Iris.wpWith_val] at h3
  have H0 : ⊢ (|={E}=> Ψ (HLLC.Iris.RtVal.val hv₀) : IProp GF) := by istart; imodintro; ipureintro; rfl
  rw [← h3] at H0
  istart
  ihave H := H0
  imod H with %heq_r
  cases heq_r
  imodintro; ipureintro; exact hlook_fin

private theorem mem_valAllSymTys_iff_valContainsSymWithTy {w : Val} {σ : SymId} {τ : Ty} :
    (σ, τ) ∈ valAllSymTys w ↔ valContainsSymWithTy w σ τ = Bool.true := by
  induction w with
  | sym σ' τ' =>
    simp only [valAllSymTys, valContainsSymWithTy, List.mem_singleton, Prod.mk.injEq,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₁.symm, h₂.symm⟩⟩
  | pair _ _ ih₀ ih₁ => simp [valAllSymTys, valContainsSymWithTy, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [valAllSymTys, valContainsSymWithTy]

theorem applyAssignHLLC_recover_abs_symWT {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog} {Ω₀ Ω_fin : LLBCSharp.State} {ρ₀ ρ_final : HLLCEnv}
    {p : Place} {rv : Rval} {v v_p : Val} {u : Unnamed} {tmpIdx : Nat}
    (habs_sub : ∀ A' ∈ Ω_fin.abs, ∀ w' ∈ A'.vals, ∀ σ τ, valContainsSymWithTy w' σ τ = Bool.true →
      ∃ A ∈ Ω₀.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true)
    (hsym_abs : ∀ σ τ, (∃ A ∈ Ω₀.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv₀, ρ₀.lookup? (symVar σ) = some hv₀ ∧ HLLC.ValHasType [] hv₀ (eraseTySharp τ))
    (hv_disj : ∀ σ, (∃ A ∈ Ω_fin.abs, A.containsSym σ = Bool.true) → v.containsSym σ = Bool.false)
    (hrho : ({ Ω := Ω_fin, ρ := ρ_final } : EnvState).RhoWF)
    (heq_wp : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC Ω₀ p rv v v_p u k tmpIdx).substMany ρ₀) Ψ =
        HLLC.Iris.wpM E prog_hllc (k.substMany ρ_final) Ψ) :
    ⊢ (|={E}=> ⌜∀ σ τ, (∃ A ∈ Ω_fin.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
        ∃ hv, ρ_final.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ)⌝ : IProp GF) := by
  let pairs : List (SymId × Ty) := Ω_fin.abs.flatMap (fun A => A.vals.flatMap valAllSymTys)
  have h1 : ∀ x ∈ pairs, ⊢ (|={E}=> ⌜∃ hv, ρ_final.lookup? (symVar x.1) = some hv ∧
      HLLC.ValHasType [] hv (eraseTySharp x.2)⌝ : IProp GF) := by
    rintro ⟨σ, τ⟩ hx
    simp only [pairs, List.mem_flatMap] at hx
    obtain ⟨A, hA, w, hw, hm⟩ := hx
    have hcon := mem_valAllSymTys_iff_valContainsSymWithTy.mp hm
    obtain ⟨hv₀, hρ₀, hty₀⟩ := hsym_abs σ τ (habs_sub A hA w hw σ τ hcon)
    have hAc : A.containsSym σ = Bool.true := by
      simp only [RegionAbs.containsSym, List.any_eq_true]
      exact ⟨w, hw, containsSym_of_valContainsSymWithTy hcon⟩
    have hnf : ¬ Ω_fin.FreshSym σ := fun hfr => hfr (.inr ⟨A, hA, hAc⟩)
    have Hrec := applyAssignHLLC_recover_abs_sym hnf (hv_disj σ ⟨A, hA, hAc⟩) hρ₀ hrho heq_wp
    istart; ihave H := Hrec; imod H with %hlook; imodintro; ipureintro; exact ⟨hv₀, hlook, hty₀⟩
  istart
  ihave Hall := fupd_list_pure pairs _ h1
  imod Hall with %hpairs
  imodintro; ipureintro
  intro σ τ ⟨A, hA, w, hw, hcon⟩
  exact hpairs (σ, τ) (List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨w, hw,
    mem_valAllSymTys_iff_valContainsSymWithTy.mpr hcon⟩⟩)

section CallWFPreservation

inductive EvalArgsNoShr (m : SymMode) : LLBCSharp.State → List Operand → List Val → LLBCSharp.State → Prop where
  | nil (Ω : LLBCSharp.State) : EvalArgsNoShr m Ω [] [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : LLBCSharp.State} {op : Operand} {ops : List Operand} {v : Val} {vs : List Val} :
    EvalOpNoShr m Ω₀ op v Ω₁ → EvalArgsNoShr m Ω₁ ops vs Ω₂ →
    EvalArgsNoShr m Ω₀ (op :: ops) (v :: vs) Ω₂

inductive EvalArgsEnvNoShr (m : SymMode) : EnvState → List Operand → List Val → EnvState → Prop where
  | nil (S : EnvState) : EvalArgsEnvNoShr m S [] [] S
  | cons {S₀ S₁ S₂ : EnvState} {op : Operand} {ops : List Operand} {v : Val} {vs : List Val} :
    EvalOpEnvNoShr m S₀ op v S₁ → EvalArgsEnvNoShr m S₁ ops vs S₂ →
    EvalArgsEnvNoShr m S₀ (op :: ops) (v :: vs) S₂

theorem EvalArgsNoShr.to_evalArgs {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand} {argVals : List Val}
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) : EvalArgs m Ω₀ args argVals Ω_n := by
  induction h with
  | nil Ω => exact .nil Ω
  | cons h₀ _ ih => exact .cons h₀.to_evalOp ih

theorem EvalArgsNoShr.abs_eq {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand} {argVals : List Val}
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) : Ω_n.abs = Ω₀.abs := by
  induction h with
  | nil _ => rfl
  | cons h₀ _ ih => exact ih.trans (EvalOp.abs_eq h₀.to_evalOp)

theorem EvalArgsNoShr.preserves_freshSym {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} {σ : SymId} (hall : Ω₀.AllUniqueAbs) (h : EvalArgsNoShr m Ω₀ args argVals Ω_n)
    (hfr : Ω₀.FreshSym σ) : Ω_n.FreshSym σ := by
  induction h with
  | nil _ => exact hfr
  | cons h₀ _ ih =>
    exact ih (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall)
      (EvalOp.preserves_freshSym hall h₀.to_evalOp hfr)

theorem EvalArgsNoShr.preserves_partialWF {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} (hΩ : PartialStateWF Ω₀) (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) :
    PartialStateWF Ω_n := by
  induction h with
  | nil _ => exact hΩ
  | cons h₀ _ ih => exact ih (EvalOp.preserves_partialWF hΩ h₀.to_evalOp).1

theorem EvalArgsNoShr.preserves_loanShr {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} (hall : Ω₀.AllUniqueAbs) (hu : Ω₀.UniqueLoanShr) (hclean : Ω₀.LoanShrClean)
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) : Ω_n.UniqueLoanShr ∧ Ω_n.LoanShrClean := by
  induction h with
  | nil _ => exact ⟨hu, hclean⟩
  | cons h₀ _ ih =>
    obtain ⟨hu₁, hclean₁⟩ := EvalOp.preserves_loanShr h₀.to_evalOp hall hu hclean
    exact ih (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall) hu₁ hclean₁.1

theorem EvalArgsNoShr.preserves_not_containsLoanShr {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {ℓ : Loan}
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) (hnot : ¬ Ω₀.containsLoanShr ℓ) :
    ¬ Ω_n.containsLoanShr ℓ := by
  induction h with
  | nil _ => exact hnot
  | cons h₀ _ ih => exact ih (fun hc => hnot (EvalOp.containsLoanShr_imp h₀.to_evalOp hc))

theorem EvalArgsNoShr.containsBorrowShrRes_or {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (h : EvalArgsNoShr m Ω₀ args argVals Ω_n)
    (hc : Ω₀.containsBorrowShrRes ℓ) :
    Ω_n.containsBorrowShrRes ℓ ∨ ∃ v ∈ argVals, v.containsBorrowShrRes ℓ = Bool.true := by
  induction h with
  | nil _ => exact .inl hc
  | cons h₀ _ ih =>
    rcases EvalOp.containsBorrowShrRes_or hall h₀.to_evalOp hc with h₁ | hv₀
    · rcases ih (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall) h₁ with h₂ | ⟨v', hm', hv'⟩
      · exact .inl h₂
      · exact .inr ⟨v', .tail _ hm', hv'⟩
    · exact .inr ⟨_, .head _, hv₀⟩

theorem EvalArgsNoShr.containsBorrowShrRes_of_instSig {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {regions : List RegionVar} {paramTys : List Ty}
    {retTy : Ty} {As : List RegionAbs} {v_out : Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (h : EvalArgsNoShr m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hnot : ¬ Ω₀.containsLoanShr ℓ) (hc : Ω₀.containsBorrowShrRes ℓ) :
    Ω_n.containsBorrowShrRes ℓ := by
  rcases h.containsBorrowShrRes_or hall hc with hres | ⟨v, hv_mem, hv_bor⟩
  · exact hres
  · exfalso
    cases hinst with
    | mk _ _ _ _ _ _ hshr _ =>
      obtain ⟨h_loan, v_shr, hlook⟩ := hshr v hv_mem ℓ hv_bor
      exact h.preserves_not_containsLoanShr hnot
        ((State.containsLoanShr_iff_anyValTree _ ℓ).mpr (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr])))

theorem EvalArgsNoShr.abs_disjoint_sym {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} (hΩ : PartialStateWF Ω₀)
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) {σ : SymId}
    (habs : ∃ A ∈ Ω₀.abs, A.containsSym σ = Bool.true) :
    ∀ v ∈ argVals, v.containsSym σ = Bool.false := by
  induction h with
  | nil _ => intro _ hm; cases hm
  | @cons Ω₀ Ω₁ Ω₂ op ops v vs h₀ hrest ih =>
    intro u hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact evalOpNoShr_abs_disjoint_sym hΩ h₀ habs
    · have habs₁ : ∃ A ∈ Ω₁.abs, A.containsSym σ = Bool.true := by
        rw [EvalOp.abs_eq h₀.to_evalOp]; exact habs
      exact ih (EvalOp.preserves_partialWF hΩ h₀.to_evalOp).1 habs₁ u hm'

theorem EvalArgsNoShr.to_env {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {ρ₀ : HLLCEnv}
    {args : List Operand} {argVals : List Val} (hall : Ω₀.AllUniqueAbs)
    (hsym : ∀ σ, ¬ Ω₀.FreshSym σ → ∃ hv, ρ₀.lookup? (symVar σ) = some hv)
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) :
    ∃ ρ_n, EvalArgsEnvNoShr m { Ω := Ω₀, ρ := ρ₀ } args argVals { Ω := Ω_n, ρ := ρ_n } ∧
      ∀ x, ρ_n.lookup? x ≠ ρ₀.lookup? x → ∃ σ, x = symVar σ ∧ Ω_n.FreshSym σ := by
  induction h generalizing ρ₀ with
  | nil Ω => exact ⟨ρ₀, .nil _, fun _ hne => absurd rfl hne⟩
  | @cons Ω₀ Ω₁ Ω₂ op ops v vs h₀ hrest ih =>
    obtain ⟨ρ₁, he₀, hchg₀⟩ := EvalOpNoShr.to_env hall hsym h₀
    have hall₁ : Ω₁.AllUniqueAbs := by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall
    have hsym₁ : ∀ σ, ¬ Ω₁.FreshSym σ → ∃ hv, ρ₁.lookup? (symVar σ) = some hv := fun σ hnf₁ => by
      have hnf₀ : ¬ Ω₀.FreshSym σ := fun hfr₀ => hnf₁ (EvalOp.preserves_freshSym hall h₀.to_evalOp hfr₀)
      obtain ⟨hv, hlook⟩ := hsym σ hnf₀
      refine ⟨hv, ?_⟩
      by_cases hchg : ρ₁.lookup? (symVar σ) = ρ₀.lookup? (symVar σ)
      · rw [hchg, hlook]
      · obtain ⟨σ', heq, hfr'⟩ := hchg₀ (symVar σ) hchg
        rw [symVar_inj.mp heq] at hnf₁; exact absurd hfr' hnf₁
    obtain ⟨ρ₂, he_rest, hchg₁⟩ := ih hall₁ hsym₁
    refine ⟨ρ₂, .cons he₀ he_rest, fun x hx => ?_⟩
    by_cases h_eq : ρ₂.lookup? x = ρ₁.lookup? x
    · rw [h_eq] at hx; obtain ⟨σ, rfl, hfr₀⟩ := hchg₀ x hx
      exact ⟨σ, rfl, hrest.preserves_freshSym hall₁ hfr₀⟩
    · exact hchg₁ x h_eq

theorem EvalArgsEnvNoShr.envStepRel {m : SymMode} {S₀ S₁ : EnvState} {args : List Operand} {vs : List Val}
    (h : EvalArgsEnvNoShr m S₀ args vs S₁) : EnvStepRel S₀.Ω S₁.Ω := by
  induction h with
  | nil _ => exact EnvStepRel.refl _
  | cons h₀ _ ih => exact EnvStepRel.trans h₀.envStepRel ih

def tyHasNoShr : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tyHasNoShr τ₀ && tyHasNoShr τ₁
  | .ref _ _ => Bool.false
  | .refMut _ τ => tyHasNoShr τ

theorem tyHasNoShr_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    tyHasNoShr τ = Bool.true := by
  induction τ <;> simp_all [Ty.hasBorrows, tyHasNoShr]

private theorem val_containsLoan_of_countBorrowMut_pos {v : Val} {ℓ : Loan}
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.countBorrowMut] at h

private theorem ProjOutput.noShr_val_props {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) (hns : tyHasNoShr τ = Bool.true) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0 ∧ v_out.treeSum (fLoanMut ℓ) = 0 ∧
      v_out.countLoanMut ℓ = 0 ∧ v_out.containsBorrowShrRes ℓ = Bool.false) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧
      (∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0 ∧ v_out.badBorrowShrResTy ℓ τ_ref = 0)) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧ (1 ≤ v_out.countSym σ → Ω.FreshSym σ)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω.FreshLoan ℓ) ∧
      (1 ≤ v_out.treeSum (fBorMut ℓ) → Ω.FreshLoan ℓ)) ∧
    (∀ ρ w, w ∈ A_out ρ → ∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω.FreshLoan ℓ) := by
  induction h with
  | @symbolic τ σ hnoBor hfs =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun σ' => ?_,
      fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h,
        fun h => by simp [Val.treeSum, fBorMut] at h⟩,
      fun _ _ hw => by cases hw⟩
    by_cases heq : σ' = σ
    · subst heq; refine ⟨by simp [Val.countSym], fun _ => hfs⟩
    · simp [Val.countSym, beq_false_of_ne heq]
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    simp only [tyHasNoShr, Bool.and_eq_true] at hns
    obtain ⟨p₀, e₀, s₀, b₀, a₀⟩ := ih₀ hns.1
    obtain ⟨p₁, e₁, s₁, b₁, a₁⟩ := ih₁ hns.2
    refine ⟨fun ℓ => ⟨by simp [Val.treeSum, (p₀ ℓ).1, (p₁ ℓ).1],
      by simp [Val.treeSum, (p₀ ℓ).2.1, (p₁ ℓ).2.1],
      by simp [Val.countLoanMut, (p₀ ℓ).2.2.1, (p₁ ℓ).2.2.1],
      by simp [Val.containsBorrowShrRes, (p₀ ℓ).2.2.2, (p₁ ℓ).2.2.2]⟩,
      ⟨by simp [Val.noStackedLoanShr, e₀.1, e₁.1], by simp [Val.isEnvVal, e₀.2.1, e₁.2.1],
        fun ℓ τ_ref => ⟨by simp [Val.badLoanShrTy, (e₀.2.2 ℓ τ_ref).1, (e₁.2.2 ℓ τ_ref).1],
          by simp [Val.badBorrowShrResTy, (e₀.2.2 ℓ τ_ref).2, (e₁.2.2 ℓ τ_ref).2]⟩⟩,
      fun σ => ?_, fun ℓ => ?_, fun ρ w hw => ?_⟩
    · by_cases hpos₀ : 1 ≤ v₀.countSym σ
      · have hzero₁ : v₁.countSym σ = 0 := by
          by_cases hc : v₁.containsSym σ = Bool.true
          · exfalso
            have := (hdisj.1 σ (.inl (Val.containsSym_iff_countSym_pos.mpr hpos₀))).1
            rw [hc] at this; cases this
          · exact Classical.byContradiction fun hne =>
              hc (Val.containsSym_iff_countSym_pos.mpr (Nat.pos_of_ne_zero hne))
        have ⟨hle, hfr⟩ := s₀ σ
        exact ⟨by simp [Val.countSym, hzero₁]; exact hle, fun _ => hfr hpos₀⟩
      · have hv₀z : v₀.countSym σ = 0 := by omega
        have ⟨hle, hfr⟩ := s₁ σ
        exact ⟨by simp [Val.countSym, hv₀z]; exact hle, fun hp => hfr (by simp [Val.countSym, hv₀z] at hp; exact hp)⟩
    · by_cases hpos₀ : 1 ≤ v₀.countBorrowMut ℓ
      · have hv₁_cnt : v₁.countBorrowMut ℓ = 0 := Classical.byContradiction fun hne => by
          have h1 := val_containsLoan_of_countBorrowMut_pos (Nat.pos_of_ne_zero hne)
          have := (hdisj.2 ℓ (.inl (val_containsLoan_of_countBorrowMut_pos hpos₀))).1
          rw [h1] at this; cases this
        have ⟨hle, hfr, _⟩ := b₀ ℓ
        refine ⟨by simp [Val.countBorrowMut, hv₁_cnt]; exact hle, fun _ => hfr hpos₀, fun hts => ?_⟩
        simp only [Val.treeSum] at hts
        rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with ht₀ | ht₁
        · exact (b₀ ℓ).2.2 ht₀
        · exact (b₁ ℓ).2.2 ht₁
      · have hv₀z : v₀.countBorrowMut ℓ = 0 := by omega
        have ⟨hle, hfr, _⟩ := b₁ ℓ
        refine ⟨by simp [Val.countBorrowMut, hv₀z]; exact hle,
          fun hp => hfr (by simp [Val.countBorrowMut, hv₀z] at hp; exact hp), fun hts => ?_⟩
        simp only [Val.treeSum] at hts
        rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with ht₀ | ht₁
        · exact (b₀ ℓ).2.2 ht₀
        · exact (b₁ ℓ).2.2 ht₁
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact a₀ ρ w hw₀
      · exact a₁ ρ w hw₁
  | shared => simp [tyHasNoShr] at hns
  | @«mut» ρ τ σ ℓ hnoBor hfs hfl =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun σ' => ?_,
      fun ℓ' => ?_, fun ρ' w hw => ?_⟩
    · by_cases heq : σ' = σ
      · subst heq; exact ⟨by simp [Val.countSym], fun _ => hfs⟩
      · simp [Val.countSym, beq_false_of_ne heq]
    · by_cases heq : ℓ' = ℓ
      · subst heq; refine ⟨by simp [Val.countBorrowMut], fun _ => hfl, fun _ => hfl⟩
      · refine ⟨by simp [Val.countBorrowMut, beq_false_of_ne heq],
          fun h => by simp [Val.countBorrowMut, beq_false_of_ne heq] at h,
          fun h => by simp [Val.treeSum, fBorMut, beq_false_of_ne heq] at h⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        exact ⟨ℓ, τ, hw, hnoBor, hfl⟩
      · simp [hρ] at hw

private theorem val_containsLoan_of_countLoanMut_pos {v : Val} {ℓ : Loan}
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
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.countLoanMut] at h

private theorem list_exists_mem_countLoanMut_pos {xs : List Val} {ℓ : Loan}
    (h : 1 ≤ (xs.map (Val.countLoanMut ℓ)).sum) : ∃ w ∈ xs, 1 ≤ w.countLoanMut ℓ := by
  induction xs with
  | nil => simp at h
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases (show 1 ≤ w.countLoanMut ℓ ∨ 1 ≤ (ws.map (Val.countLoanMut ℓ)).sum by omega) with hw | hws
    · exact ⟨w, .head _, hw⟩
    · obtain ⟨w', hm, hp⟩ := ih hws; exact ⟨w', .tail _ hm, hp⟩

private theorem absMap_countLoanMut_pos_implies {A_map : RegionVar → List Val}
    {regions : List RegionVar} {ℓ : Loan}
    (h : 1 ≤ (regions.map (fun ρ => ((A_map ρ).map (Val.countLoanMut ℓ)).sum)).sum) :
    AbsMap.containsLoan A_map ℓ := by
  induction regions with
  | nil => simp at h
  | cons ρ rs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases (show 1 ≤ ((A_map ρ).map (Val.countLoanMut ℓ)).sum ∨
        1 ≤ (rs.map (fun r => ((A_map r).map (Val.countLoanMut ℓ)).sum)).sum by omega) with h₁ | h₂
    · obtain ⟨w, hw, hp⟩ := list_exists_mem_countLoanMut_pos h₁
      exact ⟨ρ, w, hw, val_containsLoan_of_countLoanMut_pos hp⟩
    · exact ih h₂

private theorem ProjOutput.noShr_A_out_countLoanMut {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) (hns : tyHasNoShr τ = Bool.true) :
    ∀ {regions : List RegionVar}, regions.Nodup → ∀ ℓ,
      (regions.map (fun ρ => ((A_out ρ).map (Val.countLoanMut ℓ)).sum)).sum ≤ 1 ∧
      (1 ≤ (regions.map (fun ρ => ((A_out ρ).map (Val.countLoanMut ℓ)).sum)).sum → Ω.FreshLoan ℓ) := by
  induction h with
  | symbolic =>
    intro regions _ ℓ
    have hz : ∀ rs : List RegionVar, (rs.map (fun _ : RegionVar => ([].map (Val.countLoanMut ℓ)).sum)).sum = 0 := by
      intro rs; induction rs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.zero_add]; exact ih
    refine ⟨by change (regions.map (fun _ => ([].map _).sum)).sum ≤ 1; rw [hz]; exact Nat.zero_le _, fun h => by
      exfalso; obtain ⟨ρ, w, hw, _⟩ := absMap_countLoanMut_pos_implies h; cases hw⟩
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    simp only [tyHasNoShr, Bool.and_eq_true] at hns
    intro regions hnd ℓ
    have ha₀ := ih₀ hns.1 hnd ℓ
    have ha₁ := ih₁ hns.2 hnd ℓ
    have hsplit : ∀ rs : List RegionVar,
        (rs.map (fun ρ => (((A₀ ρ ++ A₁ ρ).map (Val.countLoanMut ℓ)).sum))).sum =
        (rs.map (fun ρ => ((A₀ ρ).map (Val.countLoanMut ℓ)).sum)).sum +
        (rs.map (fun ρ => ((A₁ ρ).map (Val.countLoanMut ℓ)).sum)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.map_append, List.sum_append, ih]; omega
    rw [hsplit]
    by_cases hp₀ : 1 ≤ (regions.map (fun ρ => ((A₀ ρ).map (Val.countLoanMut ℓ)).sum)).sum
    · have hz₁ : (regions.map (fun ρ => ((A₁ ρ).map (Val.countLoanMut ℓ)).sum)).sum = 0 :=
        Classical.byContradiction fun hne =>
          (hdisj.2 ℓ (.inr (absMap_countLoanMut_pos_implies hp₀))).2
            (absMap_countLoanMut_pos_implies (Nat.pos_of_ne_zero hne))
      rw [hz₁, Nat.add_zero]; exact ha₀
    · have hz₀ : (regions.map (fun ρ => ((A₀ ρ).map (Val.countLoanMut ℓ)).sum)).sum = 0 := by omega
      rw [hz₀, Nat.zero_add]; exact ha₁
  | shared => simp [tyHasNoShr] at hns
  | @«mut» ρ₀ τ₀ σ ℓ₀ hnoBor hfs hfl =>
    intro regions hnd ℓ
    have hzero : ∀ {rs : List RegionVar}, ρ₀ ∉ rs →
        (rs.map (fun ρ => (((if (ρ == ρ₀) = true then [Val.loanMut ℓ₀ τ₀] else []).map
          (Val.countLoanMut ℓ)).sum))).sum = 0 := by
      intro rs hnin
      induction rs with
      | nil => simp
      | cons r rs ih =>
        have hne : r ≠ ρ₀ := fun e => hnin (e ▸ .head _)
        simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          List.map_nil, List.sum_nil, Nat.zero_add]
        exact ih (fun hm => hnin (.tail _ hm))
    have hsum : ∀ {rs : List RegionVar}, rs.Nodup →
        (rs.map (fun ρ => (((if (ρ == ρ₀) = true then [Val.loanMut ℓ₀ τ₀] else []).map
          (Val.countLoanMut ℓ)).sum))).sum ≤ 1 := by
      intro rs hndr
      induction rs with
      | nil => simp
      | cons r rs ih =>
        rw [List.nodup_cons] at hndr
        by_cases hr : r = ρ₀
        · subst hr
          simp only [List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte,
            hzero hndr.1, Nat.add_zero, List.map_nil, List.sum_nil]
          simp only [Val.countLoanMut]; split <;> omega
        · simp only [List.map_cons, List.sum_cons, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte,
            List.map_nil, List.sum_nil, Nat.zero_add]
          exact ih hndr.2
    refine ⟨hsum hnd, fun hp => ?_⟩
    obtain ⟨ρ', w, hw, hcon⟩ := absMap_countLoanMut_pos_implies hp
    by_cases hρ : ρ' == ρ₀
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw; subst hw
      simp [Val.containsLoan, beq_iff_eq] at hcon; exact hcon ▸ hfl
    · simp [hρ] at hw

private theorem val_hasNoBorrows_countBorrowMut_zero {v : Val} (h : v.hasNoBorrows = Bool.true)
    (ℓ : Loan) : v.countBorrowMut ℓ = 0 := by
  induction v with
  | borrowMut => simp [Val.hasNoBorrows] at h
  | borrowShr | borrowRes => simp [Val.hasNoBorrows] at h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoBorrows, Bool.and_eq_true] at h
    change _ + _ = 0; rw [ih₀ h.1, ih₁ h.2]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => simp only [Val.hasNoBorrows] at h; exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => rfl

private theorem ProjInput.inv_pair {ρ : RegionVar} {v : Val} {τ₀ τ₁ : Ty} {u : Val}
    (h : ProjInput ρ v (.pair τ₀ τ₁) u) :
    (u = .ignored (.pair τ₀ τ₁) ∧ Ty.containsRegion ρ (.pair τ₀ τ₁) = Bool.false) ∨
    ∃ v₀ v₁ u₀ u₁, v = .pair v₀ v₁ ∧ u = .pair u₀ u₁ ∧
      ProjInput ρ v₀ τ₀ u₀ ∧ ProjInput ρ v₁ τ₁ u₁ := by
  cases h with
  | ignore hnc => exact .inl ⟨rfl, hnc⟩
  | pair h₀ h₁ => exact .inr ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

private theorem ProjInput.inv_refMut {ρ : RegionVar} {v : Val} {ρ₀ : RegionVar} {τ₀ : Ty} {u : Val}
    (h : ProjInput ρ v (.refMut ρ₀ τ₀) u) :
    u = .ignored (.refMut ρ₀ τ₀) ∨
    ∃ ℓ v', ρ = ρ₀ ∧ v = .borrowMut ℓ v' ∧ u = .borrowMut ℓ (.ignored τ₀) := by
  cases h with
  | ignore _ => exact .inl rfl
  | «mut» _ => exact .inr ⟨_, _, rfl, rfl, rfl⟩

private theorem ProjInput.flatten_countBorrowMut_le_other {ρ : RegionVar} {v : Val} {τ : Ty} {u : Val}
    (h : ProjInput ρ v τ u) (hnt : match τ with | .pair _ _ | .refMut _ _ => False | _ => True)
    (ℓ : Loan) : (u.flattenProjInput.map (Val.countBorrowMut ℓ)).sum = 0 := by
  cases h <;> simp_all [Val.flattenProjInput, Val.countBorrowMut]

private theorem ProjInput.flatten_countBorrowMut_le {regions : List RegionVar} (hnd : regions.Nodup)
    (ℓ : Loan) :
    ∀ (τ : Ty) {v : Val} {f : RegionVar → Val},
      (∀ ρ ∈ regions, ProjInput ρ v τ (f ρ)) →
      (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum ≤
        v.countBorrowMut ℓ
  | .pair τ₀ τ₁, v, f, hf => by
    by_cases hall_ign : ∀ ρ ∈ regions, f ρ = .ignored (.pair τ₀ τ₁)
    · have hz : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
        clear hnd hf; induction regions with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, hall_ign r (.head _), Val.flattenProjInput,
            List.map_nil, List.sum_nil, Nat.zero_add]
          exact ih (fun r' hr' => hall_ign r' (.tail _ hr'))
      omega
    · have hex : ∃ ρ ∈ regions, f ρ ≠ .ignored (.pair τ₀ τ₁) :=
        Classical.byContradiction fun hne => hall_ign fun ρ hρ =>
          Classical.byContradiction fun hne' => hne ⟨ρ, hρ, hne'⟩
      obtain ⟨ρ_ex, hρ_ex, hne⟩ := hex
      rcases ProjInput.inv_pair (hf ρ_ex hρ_ex) with ⟨heq, _⟩ | ⟨v₀, v₁, _, _, rfl, _, _, _⟩
      · exact absurd heq hne
      · let g₀ : RegionVar → Val := fun ρ => match f ρ with | .pair w₀ _ => w₀ | _ => .ignored τ₀
        let g₁ : RegionVar → Val := fun ρ => match f ρ with | .pair _ w₁ => w₁ | _ => .ignored τ₁
        have hg : ∀ ρ ∈ regions, ProjInput ρ v₀ τ₀ (g₀ ρ) ∧ ProjInput ρ v₁ τ₁ (g₁ ρ) ∧
            ((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum =
              ((g₀ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum +
              ((g₁ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum := by
          intro ρ hρ
          rcases ProjInput.inv_pair (hf ρ hρ) with ⟨w_eq, hnc⟩ | ⟨_, _, u₀, u₁, hv_eq, w_eq, hi₀, hi₁⟩
          · simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
            refine ⟨?_, ?_, ?_⟩ <;> simp [g₀, g₁, w_eq, Val.flattenProjInput]
            · exact .ignore hnc.1
            · exact .ignore hnc.2
          · cases hv_eq
            refine ⟨?_, ?_, ?_⟩ <;> simp [g₀, g₁, w_eq, Val.flattenProjInput, List.map_append, List.sum_append]
            · exact hi₀
            · exact hi₁
        have hsum_eq :
            (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum =
            (regions.map (fun ρ => (((g₀ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum +
            (regions.map (fun ρ => (((g₁ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum := by
          clear hnd hf hall_ign hρ_ex
          induction regions with
          | nil => simp
          | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, (hg r (.head _)).2.2]
            rw [ih (fun ρ hρ => hg ρ (.tail _ hρ))]; omega
        rw [hsum_eq]
        have le₀ := ProjInput.flatten_countBorrowMut_le hnd ℓ τ₀ (fun ρ hρ => (hg ρ hρ).1)
        have le₁ := ProjInput.flatten_countBorrowMut_le hnd ℓ τ₁ (fun ρ hρ => (hg ρ hρ).2.1)
        change _ + _ ≤ v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ
        omega
  | .refMut ρ₀ τ₀, v, f, hf => by
    by_cases hex : ∃ ρ ∈ regions, 1 ≤ ((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum
    · obtain ⟨ρ_hit, hρ_hit, hpos⟩ := hex
      rcases ProjInput.inv_refMut (hf ρ_hit hρ_hit) with heq | ⟨ℓ_b, u, rfl, rfl, hfeq⟩
      · simp [heq, Val.flattenProjInput] at hpos
      · have heq_l : ℓ = ℓ_b := by
          by_cases heq : ℓ = ℓ_b
          · exact heq
          · simp [hfeq, Val.flattenProjInput, Val.countBorrowMut, beq_false_of_ne heq] at hpos
        subst heq_l
        have hsum_le : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum ≤ 1 := by
          clear hρ_hit hpos hfeq
          induction regions with
          | nil => simp
          | cons r rs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases ProjInput.inv_refMut (hf r (.head _)) with hr_ign | ⟨ℓ', u', rfl, heq_b, hr_mut⟩
            · simp only [hr_ign, Val.flattenProjInput, List.map_nil, List.sum_nil, Nat.zero_add]
              exact ih hnd.2 (fun r' hr' => hf r' (.tail _ hr'))
            · have hz_rs : (rs.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
                have hnin := hnd.1; clear ih hnd heq_b hr_mut
                induction rs with
                | nil => simp
                | cons r' rs' ih' =>
                  have hne : r' ≠ r := fun e => hnin (e ▸ .head _)
                  rcases ProjInput.inv_refMut (hf r' (.tail _ (.head _))) with h1 | ⟨_, _, h2, _⟩
                  · simp only [List.map_cons, List.sum_cons, h1, Val.flattenProjInput,
                      List.map_nil, List.sum_nil, Nat.zero_add]
                    exact ih' (fun r'' hr'' => hf r'' (by rcases List.mem_cons.mp hr'' with rfl | hm <;> simp [*]))
                      (fun hm => hnin (.tail _ hm))
                  · exact absurd h2 hne
              rw [hz_rs, Nat.add_zero]
              cases heq_b
              simp [hr_mut, Val.flattenProjInput, Val.countBorrowMut]
        have hcv : 1 ≤ (Val.borrowMut ℓ u).countBorrowMut ℓ := by simp [Val.countBorrowMut]
        omega
    · have hz : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
        clear hnd hf; induction regions with
        | nil => simp
        | cons r rs ih =>
          have hz_r : ((f r).flattenProjInput.map (Val.countBorrowMut ℓ)).sum = 0 :=
            Classical.byContradiction fun hne => hex ⟨r, .head _, Nat.pos_of_ne_zero hne⟩
          simp only [List.map_cons, List.sum_cons, hz_r, Nat.zero_add]
          exact ih (fun ⟨ρ, hρ, h⟩ => hex ⟨ρ, .tail _ hρ, h⟩)
      omega
  | .bool, v, f, hf | .int, v, f, hf | .unit, v, f, hf | .rawPtr _, v, f, hf | .sum _ _, v, f, hf | .ref _ _, v, f, hf => by
    have hz : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
      clear hnd; induction regions with
      | nil => simp
      | cons r rs ih =>
        have hz_r := ProjInput.flatten_countBorrowMut_le_other (hf r (.head _)) trivial ℓ
        simp only [List.map_cons, List.sum_cons, hz_r, Nat.zero_add]
        exact ih (fun r' hr' => hf r' (.tail _ hr'))
    omega

private theorem ProjInputs.inv_nil {ρ : RegionVar} {us : List Val}
    (h : ProjInputs ρ [] [] us) : us = [] := by
  cases h; rfl

private theorem ProjInputs.inv_cons {ρ : RegionVar} {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
    {us : List Val} (h : ProjInputs ρ (v :: vs) (τ :: τs) us) :
    ∃ u₀ us', us = u₀ :: us' ∧ ProjInput ρ v τ u₀ ∧ ProjInputs ρ vs τs us' := by
  cases h with | cons h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

private theorem ProjInputs.flatten_countBorrowMut_le {regions : List RegionVar} (hnd : regions.Nodup)
    (ℓ : Loan) :
    ∀ {vs : List Val} {τs : List Ty} {A_in : RegionVar → List Val},
      vs.length = τs.length →
      (∀ ρ ∈ regions, ProjInputs ρ vs τs (A_in ρ)) →
      (regions.map (fun ρ => (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum ≤
        (vs.map (Val.countBorrowMut ℓ)).sum
  | [], [], A_in, _, hin => by
    have hz : (regions.map (fun ρ => (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum = 0 := by
      clear hnd; induction regions with
      | nil => simp
      | cons r rs ih =>
        have h_nil := ProjInputs.inv_nil (hin r (.head _))
        simp only [List.map_cons, List.sum_cons, h_nil, List.flatMap_nil, List.map_nil, List.sum_nil,
          Nat.zero_add]
        exact ih (fun r' hr' => hin r' (.tail _ hr'))
    omega
  | v :: vs, τ :: τs, A_in, hlen, hin => by
    let hd : RegionVar → Val := fun ρ => match A_in ρ with | u :: _ => u | [] => .ignored τ
    let tl : RegionVar → List Val := fun ρ => match A_in ρ with | _ :: us => us | [] => []
    have hspec : ∀ ρ ∈ regions, ProjInput ρ v τ (hd ρ) ∧ ProjInputs ρ vs τs (tl ρ) ∧
        (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum =
          ((hd ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum +
          (((tl ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum := by
      intro ρ hρ
      obtain ⟨u₀, us', heq, h₀, h₁⟩ := ProjInputs.inv_cons (hin ρ hρ)
      refine ⟨?_, ?_, ?_⟩ <;> simp [hd, tl, heq, List.map_append, List.sum_append, h₀, h₁]
    have hsum_eq :
        (regions.map (fun ρ => (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum =
        (regions.map (fun ρ => ((hd ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum)).sum +
        (regions.map (fun ρ => (((tl ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum := by
      clear hnd hin hlen
      induction regions with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, (hspec r (.head _)).2.2]
        rw [ih (fun ρ hρ => hspec ρ (.tail _ hρ))]; omega
    rw [hsum_eq]
    have le_hd := ProjInput.flatten_countBorrowMut_le hnd ℓ τ (fun ρ hρ => (hspec ρ hρ).1)
    have le_tl := ProjInputs.flatten_countBorrowMut_le hnd ℓ (Nat.succ.inj hlen) (fun ρ hρ => (hspec ρ hρ).2.1)
    simp only [List.map_cons, List.sum_cons]; omega

private theorem EvalArgsNoShr.isZeroOf_countBorrowMut {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω₀)
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) :
    (argVals.map (Val.countBorrowMut ℓ)).sum = 0 ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω_n := by
  induction h with
  | nil _ => exact ⟨rfl, hz⟩
  | cons h₀ _ ih =>
    obtain ⟨hv, hz₁⟩ := h₀.to_evalOp.isZeroOf_countBorrowMut hall hz
    obtain ⟨hvs, hzn⟩ := ih (by unfold State.AllUniqueAbs; rw [EvalOp.abs_eq h₀.to_evalOp]; exact hall) hz₁
    exact ⟨by simp [hv, hvs], hzn⟩

private theorem val_treeSum_fBorMut_pos_of_countBorrowMut_pos {v : Val} {ℓ : Loan}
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.countBorrowMut] at h

private theorem EvalArgsNoShr.borrowMut_inv {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} (hΩ : PartialStateWF Ω₀)
    (h : EvalArgsNoShr m Ω₀ args argVals Ω_n) (ℓ : Loan) :
    ((IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧ (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1) ∨
      (AtMostOneOf (Val.countBorrowMut ℓ) Ω_n ∧ (argVals.map (Val.countBorrowMut ℓ)).sum = 0)) ∧
    (1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum → ¬ Ω_n.containsLoanShr ℓ) := by
  induction h with
  | nil _ =>
    exact ⟨.inr ⟨(atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ), rfl⟩, fun hp => by simp at hp⟩
  | @cons Ω₀ Ω₁ Ω₂ op ops v vs h₀ hrest ih =>
    obtain ⟨hΩ₁, hset₁⟩ := EvalOp.preserves_partialWF hΩ h₀.to_evalOp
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
      obtain ⟨hvs_z, hz₂⟩ := hrest.isZeroOf_countBorrowMut hall₁ hz₁
      have hnot_shr₁ : ¬ Ω₁.containsLoanShr ℓ := fun hc => by
        have hts := val_treeSum_fBorMut_pos_of_countBorrowMut_pos hv_pos
        have hc_u : (Ω₁.set (.unnamed u) v).containsLoanShr ℓ := by
          rw [State.containsLoanShr_iff_anyValTree] at hc ⊢
          exact anyValTree_of_set_none hu hc
        exact (hwf_u.noMixedLoans ℓ hc_u).2
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨.unnamed u, v, State.set_self .., hts⟩))
      refine ⟨.inl ⟨hz₂, by simp [hvs_z, hle_1]⟩, fun _ => hrest.preserves_not_containsLoanShr hnot_shr₁⟩

private theorem val_countBorrowMut_eq_zero_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) : v.countBorrowMut ℓ = 0 :=
  Classical.byContradiction fun hne => by
    have := val_containsLoan_of_countBorrowMut_pos (Nat.pos_of_ne_zero hne)
    rw [h] at this; cases this

private theorem listSumCnt_eq_zero_of_forall_mem {cnt : Val → Nat} {xs : List Val}
    (h : ∀ w ∈ xs, cnt w = 0) : listSumCnt cnt xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons, h y (.head _), Nat.zero_add]
    exact ih (fun w hw => h w (.tail _ hw))

private theorem list_map_snd_zip_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | _ :: _, y :: _, h => by simp [list_map_snd_zip_eq (Nat.succ.inj h)]

private theorem instSig_noShr_abs_props {Ω_n : LLBCSharp.State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out) (hnodupR : regions.Nodup)
    (hnoShrP : ∀ τ ∈ paramTys, tyHasNoShr τ = Bool.true) (hnoShrR : tyHasNoShr retTy = Bool.true) :
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω_n.FreshLoan ℓ)) ∧
    (∀ cnt : Val → Nat,
      (∀ w, ((∃ ℓ τ', w = .borrowMut ℓ (.ignored τ')) ∨ (∃ ℓ τ', w = .loanMut ℓ τ')) → cnt w = 0) →
      absSumCnt cnt As = 0) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧ (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) := by
  rcases InstSig.abs_spec hinst with ⟨absIds, A_in, A_out, hlen, _, _, ht, hin, hout, _, rfl⟩
  have hnnP : ∀ τ ∈ paramTys, tyNoNestedRef τ = Bool.true :=
    let rec go : ∀ {vs : List Val} {τs : List Ty},
        List.Forall₂ (WellTypedArg Ω_n regions) vs τs → ∀ τ ∈ τs, tyNoNestedRef τ = Bool.true
      | _, _, .nil => fun _ hm => by cases hm
      | _, _, .cons ha hr => fun τ hm =>
        (List.mem_cons.mp hm).elim (fun h => h ▸ WellTypedArg.noNestedRef ha) (go hr τ)
    go ht
  have hpi_noShr : ∀ {ρ : RegionVar} {v : Val} {τ : Ty} {u : Val},
      ProjInput ρ v τ u → tyHasNoShr τ = Bool.true →
      ∀ w ∈ u.flattenProjInput, ∀ ℓ' τ', w ≠ .borrowShr ℓ' τ' := by
    intro ρ v τ u hi hns w hw ℓ' τ'
    induction hi with
    | ignore => simp [Val.flattenProjInput] at hw
    | pair _ _ ih₀ ih₁ =>
      simp only [tyHasNoShr, Bool.and_eq_true] at hns
      simp only [Val.flattenProjInput, List.mem_append] at hw
      exact hw.elim (ih₀ hns.1) (ih₁ hns.2)
    | shared => simp [tyHasNoShr] at hns
    | «mut» => simp only [Val.flattenProjInput, List.mem_singleton] at hw; subst hw; nofun
  have hpi_nn : ∀ {ρ : RegionVar} {v : Val} {τ : Ty} {u : Val},
      ProjInput ρ v τ u → tyNoNestedRef τ = Bool.true →
      ∀ w ∈ u.flattenProjInput, ∀ ℓ' τ', w = .borrowMut ℓ' (.ignored τ') → τ'.hasBorrows = Bool.false := by
    intro ρ v τ u hi hnn w hw ℓ' τ' heq
    induction hi with
    | ignore => simp [Val.flattenProjInput] at hw
    | pair _ _ ih₀ ih₁ =>
      simp only [tyNoNestedRef, Bool.and_eq_true] at hnn
      simp only [Val.flattenProjInput, List.mem_append] at hw
      exact hw.elim (ih₀ hnn.1) (ih₁ hnn.2)
    | shared => simp only [Val.flattenProjInput, List.mem_singleton] at hw; rw [hw] at heq; cases heq
    | «mut» =>
      simp only [Val.flattenProjInput, List.mem_singleton] at hw
      rw [hw] at heq; injection heq with _ h_ign; injection h_ign with hτ'; subst hτ'
      simpa [tyNoNestedRef] using hnn
  have hin_vals : ∀ ρ ∈ regions, ∀ u ∈ (A_in ρ).flatMap Val.flattenProjInput,
      ∃ ℓ τ', u = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false := by
    intro ρ hρ u hu
    rcases ProjInputs.vals_in_abs (hin ρ hρ) u hu with ⟨ℓ, τ', rfl, _⟩ | ⟨ℓ, τ', rfl⟩
    · exfalso
      have ha : ∀ {vs : List Val} {τs : List Ty} {us : List Val}, ProjInputs ρ vs τs us →
          (∀ τ ∈ τs, tyHasNoShr τ = Bool.true) →
          ∀ w ∈ us.flatMap Val.flattenProjInput, ∀ ℓ' τ', w ≠ .borrowShr ℓ' τ' := by
        intro vs τs us hpi hns w hw ℓ' τ'
        induction hpi with
        | nil => cases hw
        | cons hi _ ih =>
          simp only [List.flatMap_cons, List.mem_append] at hw
          exact hw.elim (fun hw₀ => hpi_noShr hi (hns _ (.head _)) w hw₀ ℓ' τ')
            (fun hw₁ => ih (fun τ hτ => hns τ (.tail _ hτ)) hw₁)
      exact ha (hin ρ hρ) hnoShrP _ hu ℓ τ' rfl
    · have ha : ∀ {vs : List Val} {τs : List Ty} {us : List Val}, ProjInputs ρ vs τs us →
          (∀ τ ∈ τs, tyNoNestedRef τ = Bool.true) →
          ∀ w ∈ us.flatMap Val.flattenProjInput, ∀ ℓ' τ', w = .borrowMut ℓ' (.ignored τ') → τ'.hasBorrows = Bool.false := by
        intro vs τs us hpi hnn w hw ℓ' τ' heq
        induction hpi with
        | nil => cases hw
        | cons hi _ ih =>
          simp only [List.flatMap_cons, List.mem_append] at hw
          exact hw.elim (fun hw₀ => hpi_nn hi (hnn _ (.head _)) w hw₀ ℓ' τ' heq)
            (fun hw₁ => ih (fun τ hτ => hnn τ (.tail _ hτ)) hw₁)
      exact ⟨ℓ, τ', rfl, ha (hin ρ hρ) hnnP _ hu ℓ τ' rfl⟩
  have hout_props := ProjOutput.noShr_val_props hout hnoShrR
  have hout_lm := ProjOutput.noShr_A_out_countLoanMut hout hnoShrR hnodupR
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA w hw
    rcases List.mem_map.mp hA with ⟨⟨id, ρ⟩, hzip, rfl⟩
    have hρ : ρ ∈ regions := (List.of_mem_zip hzip).2
    rcases List.mem_append.mp hw with hw₁ | hw₂
    · exact .inl (hin_vals ρ hρ w hw₁)
    · exact .inr (hout_props.2.2.2.2 ρ w hw₂)
  · intro cnt hcz
    have hsum_z : ∀ xs : List (AbsId × RegionVar), (∀ p ∈ xs, p.2 ∈ regions) →
        absSumCnt cnt (xs.map (fun (id, ρ) =>
          { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })) = 0 := by
      intro xs hsub
      induction xs with
      | nil => simp [absSumCnt]
      | cons hd tl ih =>
        have hsub_tl : ∀ p ∈ tl, p.2 ∈ regions := fun p hp => hsub p (.tail _ hp)
        have hhd_ρ : hd.2 ∈ regions := hsub hd (.head _)
        have hl : listSumCnt cnt ((A_in hd.2).flatMap Val.flattenProjInput ++ A_out hd.2) = 0 :=
          listSumCnt_eq_zero_of_forall_mem fun w hw => by
            rcases List.mem_append.mp hw with h1 | h2
            · obtain ⟨ℓ, τ', rfl, _⟩ := hin_vals hd.2 hhd_ρ w h1; exact hcz _ (.inl ⟨ℓ, τ', rfl⟩)
            · obtain ⟨ℓ, τ', rfl, _⟩ := hout_props.2.2.2.2 hd.2 w h2; exact hcz _ (.inr ⟨ℓ, τ', rfl⟩)
        rw [List.map_cons, absSumCnt, List.map_cons, List.sum_cons, hl, Nat.zero_add]
        exact ih hsub_tl
    exact hsum_z (absIds.zip regions) (fun p hp => (List.of_mem_zip hp).2)
  · intro ℓ
    have hmap_in_z : ∀ ρ ∈ regions, listSumCnt (Val.countLoanMut ℓ) ((A_in ρ).flatMap Val.flattenProjInput) = 0 :=
      fun ρ hρ => listSumCnt_eq_zero_of_forall_mem fun w hw => by
        obtain ⟨ℓ', τ', rfl, _⟩ := hin_vals ρ hρ w hw; rfl
    have hzip_eq : ∀ xs : List (AbsId × RegionVar), (∀ p ∈ xs, p.2 ∈ regions) →
        absSumCnt (Val.countLoanMut ℓ) (xs.map (fun (id, ρ) =>
          { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })) =
        ((xs.map Prod.snd).map (fun ρ => ((A_out ρ).map (Val.countLoanMut ℓ)).sum)).sum := by
      intro xs hsub
      induction xs with
      | nil => simp [absSumCnt]
      | cons hd tl ih =>
        rw [List.map_cons, absSumCnt, List.map_cons, List.sum_cons]
        dsimp only
        rw [listSumCnt_append, hmap_in_z hd.2 (hsub hd (.head _)), Nat.zero_add]
        change ((A_out hd.2).map _).sum + absSumCnt (Val.countLoanMut ℓ) _ = _
        rw [ih (fun p hp => hsub p (.tail _ hp)), List.map_cons, List.map_cons, List.sum_cons]
    rw [hzip_eq (absIds.zip regions) (fun p hp => (List.of_mem_zip hp).2), list_map_snd_zip_eq hlen]
    exact hout_lm ℓ
  · intro ℓ
    have hmap_out_z : ∀ ρ ∈ regions, listSumCnt (Val.countBorrowMut ℓ) (A_out ρ) = 0 :=
      fun ρ _ => listSumCnt_eq_zero_of_forall_mem fun w hw => by
        obtain ⟨ℓ', τ', rfl, _⟩ := hout_props.2.2.2.2 ρ w hw; rfl
    have hzip_eq : ∀ xs : List (AbsId × RegionVar), (∀ p ∈ xs, p.2 ∈ regions) →
        absSumCnt (Val.countBorrowMut ℓ) (xs.map (fun (id, ρ) =>
          { absId := id, regions := [ρ], vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ })) =
        ((xs.map Prod.snd).map (fun ρ => (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum := by
      intro xs hsub
      induction xs with
      | nil => simp [absSumCnt]
      | cons hd tl ih =>
        rw [List.map_cons, absSumCnt, List.map_cons, List.sum_cons]
        dsimp only
        rw [listSumCnt_append, hmap_out_z hd.2 (hsub hd (.head _)), Nat.add_zero]
        change (((A_in hd.2).flatMap Val.flattenProjInput).map _).sum + absSumCnt (Val.countBorrowMut ℓ) _ = _
        rw [ih (fun p hp => hsub p (.tail _ hp)), List.map_cons, List.map_cons, List.sum_cons]
    rw [hzip_eq (absIds.zip regions) (fun p hp => (List.of_mem_zip hp).2), list_map_snd_zip_eq hlen]
    exact ProjInputs.flatten_countBorrowMut_le hnodupR ℓ
      (by have h := List.Forall₂.length_eq ht; exact h) (fun ρ hρ => hin ρ hρ)

private theorem isZeroOf_pushAbsList {cnt : Val → Nat} {Ω : LLBCSharp.State} {As : List RegionAbs}
    (h : IsZeroOf cnt Ω) (hAs : absSumCnt cnt As = 0) : IsZeroOf cnt (Ω.pushAbsList As) :=
  ⟨h.1, by simp [State.pushAbsList, absSumCnt_append, h.2, hAs]⟩

private theorem atMostOneOf_pushAbsList_zero {cnt : Val → Nat} {Ω : LLBCSharp.State} {As : List RegionAbs}
    (h : AtMostOneOf cnt Ω) (hAs : absSumCnt cnt As = 0) : AtMostOneOf cnt (Ω.pushAbsList As) :=
  ⟨h.1, h.2.1, by simp only [State.pushAbsList, absSumCnt_append, hAs, Nat.add_zero]; exact h.2.2.1,
    fun ⟨hex, hp⟩ => by
      simp only [State.pushAbsList, absSumCnt_append, hAs, Nat.add_zero] at hp
      exact h.2.2.2 ⟨hex, hp⟩⟩

private theorem atMostOneOf_of_zero_abs_le_one {cnt : Val → Nat} {Ω : LLBCSharp.State}
    (hz : ∀ id v, Ω id = some v → cnt v = 0) (ha : absSumCnt cnt Ω.abs ≤ 1) :
    AtMostOneOf cnt Ω :=
  ⟨fun id v hg => by have := hz id v hg; omega,
    fun _ id₂ _ v₂ _ _ hg₂ _ => hz id₂ v₂ hg₂, ha,
    fun ⟨⟨id, v, hg, hp⟩, _⟩ => by have := hz id v hg; omega⟩

private theorem le_listSumCnt_of_mem {cnt : Val → Nat} {w : Val} {ws : List Val} (h : w ∈ ws) :
    cnt w ≤ listSumCnt cnt ws := by
  induction ws with
  | nil => cases h
  | cons y ys ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hy
    · omega
    · exact Nat.le_trans (ih hy) (Nat.le_add_left _ _)

private theorem le_absSumCnt_of_mem {cnt : Val → Nat} {A : RegionAbs} {As : List RegionAbs} (h : A ∈ As) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => cases h
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hB
    · omega
    · exact Nat.le_trans (ih hB) (Nat.le_add_left _ _)

private theorem state_containsLoan_of_containsLoanShr {Ω : LLBCSharp.State} {ℓ : Loan}
    (h : Ω.containsLoanShr ℓ) : Ω.containsLoan ℓ := by
  have hvc : ∀ {v : Val}, v.containsLoanShr ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
    intro v hv; induction v with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
      simp [Val.containsLoanShr] at hv
    | left _ _ ih | right _ _ ih => exact ih hv
    | borrowMut _ _ ih => simp [Val.containsLoan, ih hv]
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.containsLoanShr, Val.containsLoan, Bool.or_eq_true] at hv ⊢
      exact hv.elim (fun h => .inl (ih₀ h)) (fun h => .inr (ih₁ h))
    | loanShr _ _ ih =>
      simp only [Val.containsLoanShr, Val.containsLoan, Bool.or_eq_true] at hv ⊢
      exact hv.imp_right ih
  rcases h with ⟨id, w, hg, hw⟩ | ⟨B, hB, hBc⟩
  · exact .inl ⟨id, w, hg, hvc hw⟩
  · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hBc
    obtain ⟨w, hw, hwc⟩ := hBc
    exact .inr ⟨B, hB, by simp only [RegionAbs.containsLoan, List.any_eq_true]; exact ⟨w, hw, hvc hwc⟩⟩

theorem call_pushAbsList_noShr_wf {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} {fd : FunDecl} {As : List RegionAbs} {v_out : Val}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hargs : EvalArgsNoShr .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupR : fd.regions.Nodup)
    (hnoShrP : ∀ p ∈ fd.params, tyHasNoShr p.2 = Bool.true) (hnoShrR : tyHasNoShr fd.retTy = Bool.true) :
    PartialStateWF (Ω_n.pushAbsList As) ∧
    (Ω_n.pushAbsList As).UniqueLoanShr ∧ (Ω_n.pushAbsList As).LoanShrClean ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true ∧ ∀ σ, w.containsSym σ = Bool.false) := by
  have hΩ_n := hargs.preserves_partialWF hΩ₀
  obtain ⟨hu_n, hclean_n⟩ := hargs.preserves_loanShr hΩ₀.allUniqueAbs hu₀ hclean₀
  have hnoP : ∀ τ ∈ fd.params.map Prod.snd, tyHasNoShr τ = Bool.true := fun τ hτ => by
    rcases List.mem_map.mp hτ with ⟨p, hp, rfl⟩; exact hnoShrP p hp
  obtain ⟨hAs_vals, hAs_z, hAs_lm, hAs_bm⟩ := instSig_noShr_abs_props hinst hnodupR hnoP hnoShrR
  have hfr_abs : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    rcases List.mem_map.mp hm with ⟨B, hB, heq⟩
    exact InstSig.freshAbs hinst A hA ⟨B, hB, heq⟩
  have hzero_all : ∀ cnt : Val → Nat,
      (∀ ℓ τ', cnt (.borrowMut ℓ (.ignored τ')) = 0 ∧ cnt (.loanMut ℓ τ') = 0) →
      absSumCnt cnt As = 0 := fun cnt hc =>
    hAs_z cnt (fun w hw => hw.elim (fun ⟨ℓ, τ', h⟩ => h ▸ (hc ℓ τ').1) (fun ⟨ℓ, τ', h⟩ => h ▸ (hc ℓ τ').2))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hΩ_n.envIsEnvVal, ?_⟩, ?_, ?_, ?_⟩
  · unfold State.AllUniqueAbs; simp only [State.pushAbsList, List.map_append]
    exact List.nodup_append.mpr ⟨hΩ_n.allUniqueAbs, InstSig.abs_nodup hinst, fun id h₁ _ h₂ heq => by
      rcases List.mem_map.mp h₂ with ⟨A, hA, rfl⟩; exact hfr_abs A hA (heq ▸ h₁)⟩
  · intro ℓ hshr
    have hshr_n : Ω_n.containsLoanShr ℓ := by
      rcases hshr with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · rcases List.mem_append.mp hA with h₁ | h₂
        · exact .inr ⟨A, h₁, hc⟩
        · exfalso; simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
          obtain ⟨w, hw, hwc⟩ := hc
          rcases hAs_vals A h₂ w hw with ⟨ℓ', τ', rfl, _⟩ | ⟨ℓ', τ', rfl, _⟩ <;> simp [Val.containsLoanShr] at hwc
    have hshr_cl : Ω_n.containsLoan ℓ := state_containsLoan_of_containsLoanShr hshr_n
    obtain ⟨hlm_n, hbm_n⟩ := hΩ_n.noMixedLoans ℓ hshr_n
    refine ⟨fun hlm => hlm_n ?_, fun hbm => hbm_n ?_⟩
    · rcases hlm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · rcases List.mem_append.mp hA with h₁ | h₂
        · exact .inr ⟨A, h₁, hc⟩
        · exfalso; simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
          obtain ⟨w, hw, hwc⟩ := hc
          rcases hAs_vals A h₂ w hw with ⟨_, _, rfl, _⟩ | ⟨ℓ', τ', rfl, _, hfl⟩
          · simp [Val.containsLoanMut] at hwc
          · simp [Val.containsLoanMut, beq_iff_eq] at hwc; subst hwc
            exact hfl hshr_cl
    · rcases hbm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · rcases List.mem_append.mp hA with h₁ | h₂
        · exact .inr ⟨A, h₁, hc⟩
        · exfalso; simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hc
          obtain ⟨w, hw, hwc⟩ := hc
          rcases hAs_vals A h₂ w hw with ⟨ℓ', τ', rfl, _⟩ | ⟨_, _, rfl, _⟩
          · have heql : ℓ = ℓ' := by
              by_cases he : ℓ = ℓ'
              · exact he
              · simp [Val.containsBorrowMut, beq_false_of_ne he] at hwc
            subst heql
            have hpos_as : 1 ≤ absSumCnt (Val.countBorrowMut ℓ) As := by
              have h1 := le_listSumCnt_of_mem (cnt := Val.countBorrowMut ℓ) hw
              have h2 := le_absSumCnt_of_mem (cnt := Val.countBorrowMut ℓ) h₂
              have h3 : (Val.borrowMut ℓ (Val.ignored τ')).countBorrowMut ℓ = 1 := by simp [Val.countBorrowMut]
              omega
            exact (hargs.borrowMut_inv hΩ₀ ℓ).2 (Nat.le_trans hpos_as (hAs_bm ℓ)) hshr_n
          · simp [Val.containsBorrowMut] at hwc
  · intro σ; rw [atMostOneSym_iff]
    exact atMostOneOf_pushAbsList_zero ((atMostOneSym_iff).mp (hΩ_n.uniqueSym σ))
      (hzero_all (Val.countSym σ) fun _ _ => ⟨rfl, rfl⟩)
  · intro ℓ; rw [atMostOneLoanMut_iff]
    by_cases hpos : 1 ≤ absSumCnt (Val.countLoanMut ℓ) As
    · have hfl := (hAs_lm ℓ).2 hpos
      have hzn := isZeroOf_countLoanMut_of_freshLoan hfl
      exact atMostOneOf_of_zero_abs_le_one hzn.1
        (by simp [State.pushAbsList, absSumCnt_append, hzn.2]; exact (hAs_lm ℓ).1)
    · have haz : absSumCnt (Val.countLoanMut ℓ) As = 0 := by omega
      exact atMostOneOf_pushAbsList_zero ((atMostOneLoanMut_iff).mp (hΩ_n.uniqueLoanMut ℓ)) haz
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    obtain ⟨hinv, _⟩ := hargs.borrowMut_inv hΩ₀ ℓ
    rcases hinv with ⟨hz_n, hsum_le⟩ | ⟨hamo_n, hsum_z⟩
    · exact atMostOneOf_of_zero_abs_le_one hz_n.1
        (by simp [State.pushAbsList, absSumCnt_append, hz_n.2]; exact Nat.le_trans (hAs_bm ℓ) hsum_le)
    · have haz : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by have := hAs_bm ℓ; omega
      exact atMostOneOf_pushAbsList_zero hamo_n haz
  · constructor
    · exact hΩ_n.noStackedLoanShr.1
    · intro A hA w hw
      rcases List.mem_append.mp hA with h₁ | h₂
      · exact hΩ_n.noStackedLoanShr.2 A h₁ w hw
      · rcases hAs_vals A h₂ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  · intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hΩ_n.sharedLoansTyped ℓ
    exact ⟨τ_ref, isZeroOf_pushAbsList hzl (hzero_all _ fun _ _ => ⟨rfl, rfl⟩),
      isZeroOf_pushAbsList hzb (hzero_all _ fun _ _ => ⟨rfl, rfl⟩)⟩
  · intro ℓ
    exact atMostOneOf_pushAbsList_zero (hu_n ℓ) (hzero_all (Val.countLoanShr ℓ) fun _ _ => ⟨rfl, rfl⟩)
  · exact isZeroOf_pushAbsList hclean_n (hzero_all Val.badLoanShrClean fun _ _ => ⟨rfl, rfl⟩)
  · intro A hA w hw
    rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _, _⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩

theorem call_assign_noShr_wf {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} {fd : FunDecl} {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hargs : EvalArgsNoShr .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupR : fd.regions.Nodup)
    (hnoShrP : ∀ p ∈ fd.params, tyHasNoShr p.2 = Bool.true) (hnoShrR : tyHasNoShr fd.retTy = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hno_vp : valHasNoLoanShr v_p = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none) :
    PartialStateWF (Ω'.set (.unnamed u) v_p) ∧
    (Ω'.set (.unnamed u) v_p).UniqueLoanShr ∧ (Ω'.set (.unnamed u) v_p).LoanShrClean ∧
    (∀ ℓ, ¬ Ω₀.containsLoanShr ℓ → Ω₀.containsBorrowShrRes ℓ →
      (Ω'.set (.unnamed u) v_p).containsBorrowShrRes ℓ) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true ∧ ∀ σ, w.containsSym σ = Bool.false) := by
  subst habs
  obtain ⟨hΩ_abs, hu_abs, hclean_abs, hAs_nr⟩ :=
    call_pushAbsList_noShr_wf hΩ₀ hu₀ hclean₀ hargs hinst hnodupR hnoShrP hnoShrR
  have hnoP : ∀ τ ∈ fd.params.map Prod.snd, tyHasNoShr τ = Bool.true := fun τ hτ => by
    rcases List.mem_map.mp hτ with ⟨p, hp, rfl⟩; exact hnoShrP p hp
  obtain ⟨hAs_vals, hAs_z, _, hAs_bm⟩ := instSig_noShr_abs_props hinst hnodupR hnoP hnoShrR
  rcases InstSig.abs_spec hinst with ⟨_, _, _, _, _, _, _, _, hout, hdisj, _⟩
  have hout_p := ProjOutput.noShr_val_props hout hnoShrR
  have hnone_abs := State.update_get?_none_of_none hupd hfresh
  have hnotAbs := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hnotShr := ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
  have hset_wf : PartialStateWF ((Ω_n.pushAbsList As).set (.unnamed u) v_out) := by
    refine ⟨hΩ_abs.allUniqueAbs, ?_, ?_, ?_, ?_,
      hΩ_abs.noStackedLoanShr.set (.unnamed u) hout_p.2.1.1,
      hΩ_abs.envIsEnvVal.set (.unnamed u) hout_p.2.1.2.1, fun ℓ => by
        obtain ⟨τ_ref, hzl, hzb⟩ := hΩ_abs.sharedLoansTyped ℓ
        exact ⟨τ_ref, hzl.of_set_zero_general (.unnamed u) (hout_p.2.1.2.2 ℓ τ_ref).1,
          hzb.of_set_zero_general (.unnamed u) (hout_p.2.1.2.2 ℓ τ_ref).2⟩⟩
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
          have hfl := (hout_p.2.2.2.1 ℓ).2.2 hc
          have hshr_n : Ω_n.containsLoanShr ℓ := by
            rcases hshr with h_e | ⟨A, hA, hc_A⟩
            · exact .inl h_e
            · rcases List.mem_append.mp hA with h₁ | h₂
              · exact .inr ⟨A, h₁, hc_A⟩
              · exfalso; simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc_A
                obtain ⟨z, hz, hzc⟩ := hc_A
                rcases hAs_vals A h₂ z hz with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp [Val.containsLoanShr] at hzc
          exact hfl (state_containsLoan_of_containsLoanShr hshr_n)
        · rw [State.set_ne _ _ heq] at hid'
          exact hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inl ⟨id', w, hid', hc⟩))
      · exact hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (.inr hA))
    · intro σ; rw [atMostOneSym_iff]
      by_cases hv0 : v_out.countSym σ = 0
      · exact ((atMostOneSym_iff).mp (hΩ_abs.uniqueSym σ)).of_set_zero hnone_abs hv0
      · have hz_n := isZeroOf_countSym_of_freshSym ((hout_p.2.2.1 σ).2 (Nat.pos_of_ne_zero hv0))
        have haz := hAs_z (Val.countSym σ) (fun w hw => hw.elim (fun ⟨_, _, h⟩ => h ▸ rfl) (fun ⟨_, _, h⟩ => h ▸ rfl))
        exact AtMostOneOf.of_zero_set (isZeroOf_pushAbsList hz_n haz) (.unnamed u) (hout_p.2.2.1 σ).1
    · intro ℓ; rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ_abs.uniqueLoanMut ℓ)).of_set_zero hnone_abs (hout_p.1 ℓ).2.2.1
    · intro ℓ; rw [atMostOneBorrowMut_iff]
      by_cases hv0 : v_out.countBorrowMut ℓ = 0
      · exact ((atMostOneBorrowMut_iff).mp (hΩ_abs.uniqueBorrowMut ℓ)).of_set_zero hnone_abs hv0
      · have hv_pos : 1 ≤ v_out.countBorrowMut ℓ := Nat.pos_of_ne_zero hv0
        have hz_n := isZeroOf_countBorrowMut_of_freshLoan ((hout_p.2.2.2.1 ℓ).2.1 hv_pos)
        have hvc := val_containsLoan_of_countBorrowMut_pos hv_pos
        have hsum_z : (argVals.map (Val.countBorrowMut ℓ)).sum = 0 := by
          have hz_fn : ∀ vs : List Val, (∀ v ∈ vs, v.containsLoan ℓ = Bool.false) →
              (vs.map (Val.countBorrowMut ℓ)).sum = 0 := by
            intro vs hvs; induction vs with
            | nil => rfl
            | cons v vs ih =>
              simp only [List.map_cons, List.sum_cons,
                val_countBorrowMut_eq_zero_of_containsLoan_false (hvs v (.head _)), Nat.zero_add]
              exact ih (fun v' hv' => hvs v' (.tail _ hv'))
          exact hz_fn argVals (fun v hv => hdisj v hv ℓ hvc)
        have haz : absSumCnt (Val.countBorrowMut ℓ) As = 0 := by have := hAs_bm ℓ; omega
        exact AtMostOneOf.of_zero_set (isZeroOf_pushAbsList hz_n haz) (.unnamed u) (hout_p.2.2.2.1 ℓ).1
  have hwf_fin := PartialStateWF.of_assign_write hset_wf hlook hno_vp (fun ℓ => (hout_p.1 ℓ).1)
    hupd hfresh hnotAbs hnotShr
  have hc := val_countLoanShr_and_clean_zero_of_treeSum (fun ℓ => (hout_p.1 ℓ).1)
  have hls := assign_write_loanShr hΩ_abs.allUniqueAbs hu_abs hclean_abs hlook hupd hfresh hnotShr hc.1 hc.2
  refine ⟨hwf_fin, hls.1, hls.2.1, fun ℓ hnot hc₀ => ?_, hAs_nr⟩
  have h_n := hargs.containsBorrowShrRes_of_instSig hΩ₀.allUniqueAbs hinst hnot hc₀
  have h_abs : (Ω_n.pushAbsList As).containsBorrowShrRes ℓ := by
    rcases h_n with h1 | ⟨A, hA, hcA⟩
    · exact .inl h1
    · exact .inr ⟨A, List.mem_append_left _ hA, hcA⟩
  by_cases hvp : v_p.containsBorrowShrRes ℓ = Bool.true
  · exact .inl ⟨.unnamed u, v_p, State.set_self .., hvp⟩
  · have hvpf : v_p.containsBorrowShrRes ℓ = Bool.false := by cases h' : v_p.containsBorrowShrRes ℓ <;> simp_all
    have h2 : Ω'.containsBorrowShrRes ℓ := by
      rw [State.containsBorrowShrRes_iff_anyValTree] at h_abs ⊢
      exact State.AnyValTree.to_update_le hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
        (by simp [val_treeSum_fBorShrRes_eq_zero hvpf]) h_abs
    exact State.containsBorrowShrRes_set_of_none hfresh h2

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
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
  · induction v with
    | loanShr ℓ₀ _ => have := hz ℓ₀; simp [Val.treeSum, fLoanShr] at this
    | pair _ _ ih₀ ih₁ =>
      have a := ih₀ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      have b := ih₁ fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
      simp [Val.badLoanShrClean, a, b]
    | left _ _ ih | right _ _ ih => exact ih hz
    | borrowMut _ _ ih => exact ih fun ℓ' => by have := hz ℓ'; simp only [Val.treeSum] at this; omega
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.countLoanMut] at h

private theorem cw_PI_inv_pair {ρ : RegionVar} {v : Val} {τ₀ τ₁ : Ty} {u : Val}
    (h : ProjInput ρ v (.pair τ₀ τ₁) u) :
    (u = .ignored (.pair τ₀ τ₁) ∧ Ty.containsRegion ρ (.pair τ₀ τ₁) = Bool.false) ∨
    ∃ v₀ v₁ u₀ u₁, v = .pair v₀ v₁ ∧ u = .pair u₀ u₁ ∧
      ProjInput ρ v₀ τ₀ u₀ ∧ ProjInput ρ v₁ τ₁ u₁ := by
  cases h with
  | ignore hnc => exact .inl ⟨rfl, hnc⟩
  | pair h₀ h₁ => exact .inr ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

private theorem cw_PI_inv_refMut {ρ : RegionVar} {v : Val} {ρ₀ : RegionVar} {τ₀ : Ty} {u : Val}
    (h : ProjInput ρ v (.refMut ρ₀ τ₀) u) :
    u = .ignored (.refMut ρ₀ τ₀) ∨
    ∃ ℓ v', ρ = ρ₀ ∧ v = .borrowMut ℓ v' ∧ u = .borrowMut ℓ (.ignored τ₀) := by
  cases h with
  | ignore _ => exact .inl rfl
  | «mut» _ => exact .inr ⟨_, _, rfl, rfl, rfl⟩

private theorem cw_PI_flatten_countBorrowMut_le_other {ρ : RegionVar} {v : Val} {τ : Ty} {u : Val}
    (h : ProjInput ρ v τ u) (hnt : match τ with | .pair _ _ | .refMut _ _ => False | _ => True)
    (ℓ : Loan) : (u.flattenProjInput.map (Val.countBorrowMut ℓ)).sum = 0 := by
  cases h <;> simp_all [Val.flattenProjInput, Val.countBorrowMut]

private theorem cw_PI_flatten_countBorrowMut_le {regions : List RegionVar} (hnd : regions.Nodup)
    (ℓ : Loan) :
    ∀ (τ : Ty) {v : Val} {f : RegionVar → Val},
      (∀ ρ ∈ regions, ProjInput ρ v τ (f ρ)) →
      (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum ≤
        v.countBorrowMut ℓ
  | .pair τ₀ τ₁, v, f, hf => by
    by_cases hall_ign : ∀ ρ ∈ regions, f ρ = .ignored (.pair τ₀ τ₁)
    · have hz : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
        clear hnd hf; induction regions with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons, hall_ign r (.head _), Val.flattenProjInput,
            List.map_nil, List.sum_nil, Nat.zero_add]
          exact ih (fun r' hr' => hall_ign r' (.tail _ hr'))
      omega
    · have hex : ∃ ρ ∈ regions, f ρ ≠ .ignored (.pair τ₀ τ₁) :=
        Classical.byContradiction fun hne => hall_ign fun ρ hρ =>
          Classical.byContradiction fun hne' => hne ⟨ρ, hρ, hne'⟩
      obtain ⟨ρ_ex, hρ_ex, hne⟩ := hex
      rcases cw_PI_inv_pair (hf ρ_ex hρ_ex) with ⟨heq, _⟩ | ⟨v₀, v₁, _, _, rfl, _, _, _⟩
      · exact absurd heq hne
      · let g₀ : RegionVar → Val := fun ρ => match f ρ with | .pair w₀ _ => w₀ | _ => .ignored τ₀
        let g₁ : RegionVar → Val := fun ρ => match f ρ with | .pair _ w₁ => w₁ | _ => .ignored τ₁
        have hg : ∀ ρ ∈ regions, ProjInput ρ v₀ τ₀ (g₀ ρ) ∧ ProjInput ρ v₁ τ₁ (g₁ ρ) ∧
            ((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum =
              ((g₀ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum +
              ((g₁ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum := by
          intro ρ hρ
          rcases cw_PI_inv_pair (hf ρ hρ) with ⟨w_eq, hnc⟩ | ⟨_, _, u₀, u₁, hv_eq, w_eq, hi₀, hi₁⟩
          · simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
            refine ⟨?_, ?_, ?_⟩ <;> simp [g₀, g₁, w_eq, Val.flattenProjInput]
            · exact .ignore hnc.1
            · exact .ignore hnc.2
          · cases hv_eq
            refine ⟨?_, ?_, ?_⟩ <;> simp [g₀, g₁, w_eq, Val.flattenProjInput, List.map_append, List.sum_append]
            · exact hi₀
            · exact hi₁
        have hsum_eq :
            (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum =
            (regions.map (fun ρ => (((g₀ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum +
            (regions.map (fun ρ => (((g₁ ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum := by
          clear hnd hf hall_ign hρ_ex
          induction regions with
          | nil => simp
          | cons r rs ih =>
            simp only [List.map_cons, List.sum_cons, (hg r (.head _)).2.2]
            rw [ih (fun ρ hρ => hg ρ (.tail _ hρ))]; omega
        rw [hsum_eq]
        have le₀ := cw_PI_flatten_countBorrowMut_le hnd ℓ τ₀ (fun ρ hρ => (hg ρ hρ).1)
        have le₁ := cw_PI_flatten_countBorrowMut_le hnd ℓ τ₁ (fun ρ hρ => (hg ρ hρ).2.1)
        change _ + _ ≤ v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ
        omega
  | .refMut ρ₀ τ₀, v, f, hf => by
    by_cases hex : ∃ ρ ∈ regions, 1 ≤ ((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum
    · obtain ⟨ρ_hit, hρ_hit, hpos⟩ := hex
      rcases cw_PI_inv_refMut (hf ρ_hit hρ_hit) with heq | ⟨ℓ_b, u, rfl, rfl, hfeq⟩
      · simp [heq, Val.flattenProjInput] at hpos
      · have heq_l : ℓ = ℓ_b := by
          by_cases heq : ℓ = ℓ_b
          · exact heq
          · simp [hfeq, Val.flattenProjInput, Val.countBorrowMut, beq_false_of_ne heq] at hpos
        subst heq_l
        have hsum_le : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum ≤ 1 := by
          clear hρ_hit hpos hfeq
          induction regions with
          | nil => simp
          | cons r rs ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases cw_PI_inv_refMut (hf r (.head _)) with hr_ign | ⟨ℓ', u', rfl, heq_b, hr_mut⟩
            · simp only [hr_ign, Val.flattenProjInput, List.map_nil, List.sum_nil, Nat.zero_add]
              exact ih hnd.2 (fun r' hr' => hf r' (.tail _ hr'))
            · have hz_rs : (rs.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
                have hnin := hnd.1; clear ih hnd heq_b hr_mut
                induction rs with
                | nil => simp
                | cons r' rs' ih' =>
                  have hne : r' ≠ r := fun e => hnin (e ▸ .head _)
                  rcases cw_PI_inv_refMut (hf r' (.tail _ (.head _))) with h1 | ⟨_, _, h2, _⟩
                  · simp only [List.map_cons, List.sum_cons, h1, Val.flattenProjInput,
                      List.map_nil, List.sum_nil, Nat.zero_add]
                    exact ih' (fun r'' hr'' => hf r'' (by rcases List.mem_cons.mp hr'' with rfl | hm <;> simp [*]))
                      (fun hm => hnin (.tail _ hm))
                  · exact absurd h2 hne
              rw [hz_rs, Nat.add_zero]
              cases heq_b
              simp [hr_mut, Val.flattenProjInput, Val.countBorrowMut]
        have hcv : 1 ≤ (Val.borrowMut ℓ u).countBorrowMut ℓ := by simp [Val.countBorrowMut]
        omega
    · have hz : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
        clear hnd hf; induction regions with
        | nil => simp
        | cons r rs ih =>
          have hz_r : ((f r).flattenProjInput.map (Val.countBorrowMut ℓ)).sum = 0 :=
            Classical.byContradiction fun hne => hex ⟨r, .head _, Nat.pos_of_ne_zero hne⟩
          simp only [List.map_cons, List.sum_cons, hz_r, Nat.zero_add]
          exact ih (fun ⟨ρ, hρ, h⟩ => hex ⟨ρ, .tail _ hρ, h⟩)
      omega
  | .bool, _, f, hf | .int, _, f, hf | .unit, _, f, hf | .rawPtr _, _, f, hf | .sum _ _, _, f, hf | .ref _ _, _, f, hf => by
    have hz : (regions.map (fun ρ => (((f ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum))).sum = 0 := by
      clear hnd; induction regions with
      | nil => simp
      | cons r rs ih =>
        have hz_r := cw_PI_flatten_countBorrowMut_le_other (hf r (.head _)) trivial ℓ
        simp only [List.map_cons, List.sum_cons, hz_r, Nat.zero_add]
        exact ih (fun r' hr' => hf r' (.tail _ hr'))
    omega

private theorem cw_PIs_inv_nil {ρ : RegionVar} {us : List Val}
    (h : ProjInputs ρ [] [] us) : us = [] := by
  cases h; rfl

private theorem cw_PIs_inv_cons {ρ : RegionVar} {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
    {us : List Val} (h : ProjInputs ρ (v :: vs) (τ :: τs) us) :
    ∃ u₀ us', us = u₀ :: us' ∧ ProjInput ρ v τ u₀ ∧ ProjInputs ρ vs τs us' := by
  cases h with | cons h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

private theorem cw_PIs_flatten_countBorrowMut_le {regions : List RegionVar} (hnd : regions.Nodup)
    (ℓ : Loan) :
    ∀ {vs : List Val} {τs : List Ty} {A_in : RegionVar → List Val},
      vs.length = τs.length →
      (∀ ρ ∈ regions, ProjInputs ρ vs τs (A_in ρ)) →
      (regions.map (fun ρ => (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum ≤
        (vs.map (Val.countBorrowMut ℓ)).sum
  | [], [], A_in, _, hin => by
    have hz : (regions.map (fun ρ => (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum = 0 := by
      clear hnd; induction regions with
      | nil => simp
      | cons r rs ih =>
        have h_nil := cw_PIs_inv_nil (hin r (.head _))
        simp only [List.map_cons, List.sum_cons, h_nil, List.flatMap_nil, List.map_nil, List.sum_nil,
          Nat.zero_add]
        exact ih (fun r' hr' => hin r' (.tail _ hr'))
    omega
  | v :: vs, τ :: τs, A_in, hlen, hin => by
    let hd : RegionVar → Val := fun ρ => match A_in ρ with | u :: _ => u | [] => .ignored τ
    let tl : RegionVar → List Val := fun ρ => match A_in ρ with | _ :: us => us | [] => []
    have hspec : ∀ ρ ∈ regions, ProjInput ρ v τ (hd ρ) ∧ ProjInputs ρ vs τs (tl ρ) ∧
        (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum =
          ((hd ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum +
          (((tl ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum := by
      intro ρ hρ
      obtain ⟨u₀, us', heq, h₀, h₁⟩ := cw_PIs_inv_cons (hin ρ hρ)
      refine ⟨?_, ?_, ?_⟩ <;> simp [hd, tl, heq, List.map_append, List.sum_append, h₀, h₁]
    have hsum_eq :
        (regions.map (fun ρ => (((A_in ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum =
        (regions.map (fun ρ => ((hd ρ).flattenProjInput.map (Val.countBorrowMut ℓ)).sum)).sum +
        (regions.map (fun ρ => (((tl ρ).flatMap Val.flattenProjInput).map (Val.countBorrowMut ℓ)).sum)).sum := by
      clear hnd hin hlen
      induction regions with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, (hspec r (.head _)).2.2]
        rw [ih (fun ρ hρ => hspec ρ (.tail _ hρ))]; omega
    rw [hsum_eq]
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

theorem EvalArgs.abs_eq_cw {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} (h : EvalArgs m Ω₀ args argVals Ω_n) : Ω_n.abs = Ω₀.abs := by
  induction h with
  | nil _ => rfl
  | cons h₀ _ ih => exact ih.trans (EvalOp.abs_eq h₀)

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

private theorem cw_absMap_containsSym_append {A₀ A₁ : RegionVar → List Val} {σ : SymId} :
    AbsMap.containsSym (fun ρ => A₀ ρ ++ A₁ ρ) σ ↔
      AbsMap.containsSym A₀ σ ∨ AbsMap.containsSym A₁ σ := by
  simp only [AbsMap.containsSym, List.mem_append]
  constructor
  · rintro ⟨ρ, w, hw | hw, hc⟩
    · exact .inl ⟨ρ, w, hw, hc⟩
    · exact .inr ⟨ρ, w, hw, hc⟩
  · rintro (⟨ρ, w, hw, hc⟩ | ⟨ρ, w, hw, hc⟩)
    · exact ⟨ρ, w, .inl hw, hc⟩
    · exact ⟨ρ, w, .inr hw, hc⟩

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.badBorrowShrResTy, Val.badLoanShrTy]

theorem cw_PO_basic {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    (∀ ℓ, v_out.treeSum (fLoanShr ℓ) = 0 ∧ v_out.treeSum (fLoanMut ℓ) = 0 ∧ v_out.countLoanMut ℓ = 0) ∧
    (v_out.noStackedLoanShr = Bool.true ∧ v_out.isEnvVal = Bool.true ∧
      (∀ ℓ τ_ref, v_out.badLoanShrTy ℓ τ_ref = 0)) ∧
    (∀ σ, v_out.countSym σ ≤ 1 ∧
      (1 ≤ v_out.countSym σ → Ω.FreshSym σ ∧ ¬ AbsMap.containsSym A_out σ)) ∧
    (∀ ℓ, v_out.countBorrowMut ℓ ≤ 1 ∧ (1 ≤ v_out.countBorrowMut ℓ → Ω.FreshLoan ℓ) ∧
      (1 ≤ v_out.treeSum (fBorMut ℓ) →
        Ω.FreshLoan ℓ ∧ ∀ ρ w, w ∈ A_out ρ → w.containsLoanShr ℓ = Bool.false)) := by
  induction h with
  | @symbolic τ σ hnoBor hfs =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, fun _ _ => rfl⟩, fun σ' => ?_,
      fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h,
        fun h => by simp [Val.treeSum, fBorMut] at h⟩⟩
    by_cases heq : σ' = σ
    · subst heq; exact ⟨by simp [Val.countSym], fun _ => ⟨hfs, fun ⟨_, _, hw, _⟩ => by cases hw⟩⟩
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
        rcases cw_absMap_containsSym_append.mp hc with hc₀ | hc₁
        · exact (hfr hpos₀).2 hc₀
        · exact hd.2 hc₁
      · have hv₀z : v₀.countSym σ = 0 := by omega
        obtain ⟨hle, hfr⟩ := s₁ σ
        refine ⟨by omega, fun hp => ?_⟩
        have hp₁ : 1 ≤ v₁.countSym σ := by omega
        refine ⟨(hfr hp₁).1, fun hc => ?_⟩
        rcases cw_absMap_containsSym_append.mp hc with hc₀ | hc₁
        · have := (hdisj.1 σ (.inr hc₀)).1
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
            · exact (hnA₁ ⟨ρ, w, hw, Val.containsLoan_of_containsLoanShr hc⟩).elim
        · obtain ⟨hfl, hA⟩ := (b₁ ℓ).2.2 ht
          refine ⟨hfl, fun ρ w hw => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · cases hc : w.containsLoanShr ℓ
            · rfl
            · have := (hdisj.2 ℓ (.inr ⟨ρ, w, hw, Val.containsLoan_of_containsLoanShr hc⟩)).1
              rw [cw_val_containsLoan_of_treeSum_fBorMut_pos ht] at this; cases this
          · exact hA ρ w hw
  | @shared ρ τ σ ℓ hnoBor hfs hfl =>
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
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) (ℓ : Loan) :
    ∃ τ', v_out.badBorrowShrResTy ℓ τ' = 0 ∧
      ∀ ρ σ τ'', .loanShr ℓ (.sym σ τ'') ∈ A_out ρ → τ'' = τ' := by
  induction h with
  | symbolic => exact ⟨.unit, rfl, fun _ _ _ hw => by cases hw⟩
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    by_cases hin : v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ
    · obtain ⟨τ', hb, hA⟩ := ih₀
      have hd := hdisj.2 ℓ hin
      refine ⟨τ', by simp [Val.badBorrowShrResTy, hb,
        (cw_val_bad_zero_of_containsLoan_false hd.1 τ').1], fun ρ σ τ'' hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact hA ρ σ τ'' hw
      · exact (hd.2 ⟨ρ, _, hw, by simp [Val.containsLoan]⟩).elim
    · obtain ⟨τ', hb, hA⟩ := ih₁
      have hv₀ : v₀.containsLoan ℓ = Bool.false := by
        cases hc : v₀.containsLoan ℓ
        · rfl
        · exact (hin (.inl hc)).elim
      refine ⟨τ', by simp [Val.badBorrowShrResTy, hb,
        (cw_val_bad_zero_of_containsLoan_false hv₀ τ').1], fun ρ σ τ'' hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact (hin (.inr ⟨ρ, _, hw, by simp [Val.containsLoan]⟩)).elim
      · exact hA ρ σ τ'' hw
  | @shared ρ τ σ ℓ₀ hnoBor hfs hfl =>
    refine ⟨τ, by simp [Val.badBorrowShrResTy, EqUpToRegions.refl], fun ρ' σ' τ'' hw => ?_⟩
    by_cases hρ : ρ' == ρ
    · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
      injection hw with _ h2; injection h2
    · simp [hρ] at hw
  | «mut» =>
    exact ⟨.unit, by simp [Val.badBorrowShrResTy], fun ρ' σ' τ'' hw => by dsimp only at hw; split at hw <;> simp at hw⟩

private theorem cw_PO_A_noMixed {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) (ℓ : Loan) :
    ∀ ρ ρ' w w', w ∈ A_out ρ → w' ∈ A_out ρ' → w.containsLoanShr ℓ = Bool.true →
      w'.containsLoanMut ℓ = Bool.false := by
  induction h with
  | symbolic => intro _ _ _ _ hw; cases hw
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro ρ ρ' w w' hw hw' hc
    have hcl := Val.containsLoan_of_containsLoanShr hc
    cases hm : w'.containsLoanMut ℓ
    · rfl
    · have hcl' : w'.containsLoan ℓ = Bool.true := Val.containsLoan_of_containsLoanMut hm
      rcases List.mem_append.mp hw with hw | hw <;> rcases List.mem_append.mp hw' with hw' | hw'
      · rw [← hm]; exact ih₀ ρ ρ' w w' hw hw' hc
      · exact ((hdisj.2 ℓ (.inr ⟨ρ, w, hw, hcl⟩)).2 ⟨ρ', w', hw', hcl'⟩).elim
      · exact ((hdisj.2 ℓ (.inr ⟨ρ', w', hw', hcl'⟩)).2 ⟨ρ, w, hw, hcl⟩).elim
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

private theorem cw_absMap_cnt_pos_implies {A_map : RegionVar → List Val} {cnt : Val → Nat}
    {regions : List RegionVar}
    (h : 1 ≤ (regions.map (fun ρ => ((A_map ρ).map cnt).sum)).sum) :
    ∃ ρ, ∃ w ∈ A_map ρ, 1 ≤ cnt w := by
  induction regions with
  | nil => simp at h
  | cons ρ rs ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rcases (show 1 ≤ ((A_map ρ).map cnt).sum ∨
        1 ≤ (rs.map (fun r => ((A_map r).map cnt).sum)).sum by omega) with h₁ | h₂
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
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out)
    (cnt : Val → Nat) (key : Val → Bool) (hkey : ∀ w, 1 ≤ cnt w → key w = Bool.true)
    (hdisjK : ∀ v₀ A₀ v₁ A₁, DisjProjOutput v₀ A₀ v₁ A₁ → ∀ ρ w, w ∈ A₀ ρ → key w = Bool.true →
      ∀ ρ' w', w' ∈ A₁ ρ' → key w' = Bool.false)
    (h1 : ∀ ℓ' σ τ', cnt (.loanShr ℓ' (.sym σ τ')) ≤ 1) (h2 : ∀ ℓ' τ', cnt (.loanMut ℓ' τ') ≤ 1) :
    ∀ {regions : List RegionVar}, regions.Nodup →
      (regions.map (fun ρ => ((A_out ρ).map cnt).sum)).sum ≤ 1 := by
  induction h with
  | symbolic =>
    intro regions _
    have hz : ∀ rs : List RegionVar,
        (rs.map (fun _ : RegionVar => (([] : List Val).map cnt).sum)).sum = 0 := by
      intro rs; induction rs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.zero_add]; exact ih
    rw [hz]; exact Nat.zero_le _
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro regions hnd
    have ha₀ := ih₀ hnd
    have ha₁ := ih₁ hnd
    have hsplit : ∀ rs : List RegionVar,
        (rs.map (fun ρ => (((A₀ ρ ++ A₁ ρ).map cnt).sum))).sum =
        (rs.map (fun ρ => ((A₀ ρ).map cnt).sum)).sum + (rs.map (fun ρ => ((A₁ ρ).map cnt).sum)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]; rw [List.map_append, List.sum_append, ih]; omega
    rw [hsplit]
    by_cases hp₀ : 1 ≤ (regions.map (fun ρ => ((A₀ ρ).map cnt).sum)).sum
    · have hz₁ : (regions.map (fun ρ => ((A₁ ρ).map cnt).sum)).sum = 0 :=
        Classical.byContradiction fun hne => by
          obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp₀
          obtain ⟨ρ', w', hw', hpw'⟩ := cw_absMap_cnt_pos_implies (Nat.pos_of_ne_zero hne)
          have := hdisjK _ _ _ _ hdisj ρ w hw (hkey w hpw) ρ' w' hw'
          rw [hkey w' hpw'] at this; cases this
      omega
    · omega
  | shared => intro regions hnd; exact cw_regions_single_sum_le (h1 _ _ _) hnd
  | «mut» => intro regions hnd; exact cw_regions_single_sum_le (h2 _ _) hnd

private theorem cw_PI_flatten_containsLoan {ρ : RegionVar} {v : Val} {τ : Ty} {u : Val}
    (hi : ProjInput ρ v τ u) {ℓ : Loan} :
    ∀ w ∈ u.flattenProjInput, w.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.true := by
  induction hi with
  | ignore => intro w hw; simp [Val.flattenProjInput] at hw
  | pair _ _ ih₀ ih₁ =>
    intro w hw hc
    simp only [Val.flattenProjInput, List.mem_append] at hw
    simp only [Val.containsLoan, Bool.or_eq_true]
    rcases hw with hw | hw
    · exact .inl (ih₀ w hw hc)
    · exact .inr (ih₁ w hw hc)
  | shared => intro w hw hc; simp only [Val.flattenProjInput, List.mem_singleton] at hw; subst hw; exact hc
  | «mut» =>
    intro w hw hc; simp only [Val.flattenProjInput, List.mem_singleton] at hw; subst hw
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with hc | hc
    · exact .inl hc
    · simp at hc

private theorem cw_PI_flatten_noBorrowShr_of_plain {ρ : RegionVar} {v : Val} {τ : Ty} {u : Val}
    (hi : ProjInput ρ v τ u) (hpl : v.isPlainVal = Bool.true) :
    ∀ w ∈ u.flattenProjInput, ∀ ℓ τ', w ≠ .borrowShr ℓ τ' := by
  induction hi with
  | ignore => intro w hw; simp [Val.flattenProjInput] at hw
  | pair _ _ ih₀ ih₁ =>
    intro w hw
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp only [Val.flattenProjInput, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ih₀ hpl.1 w hw
    · exact ih₁ hpl.2 w hw
  | shared => simp [Val.isPlainVal] at hpl
  | «mut» => simp [Val.isPlainVal] at hpl

private theorem cw_PI_flatten_borrowShr {Ω : LLBCSharp.State} {regions : List RegionVar} {ρ : RegionVar}
    {v : Val} {τ : Ty} (ht : WellTypedArg Ω regions v τ) :
    ∀ {u : Val}, ProjInput ρ v τ u → ∀ w ∈ u.flattenProjInput, ∀ ℓ τ', w = .borrowShr ℓ τ' →
      ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr) ∧ v_shr.ty = τ' := by
  induction ht with
  | symbolic _ hpl =>
    intro u hi w hw ℓ τ' heq; exact absurd heq (cw_PI_flatten_noBorrowShr_of_plain hi hpl w hw ℓ τ')
  | pair _ _ ih₀ ih₁ =>
    intro u hi w hw ℓ τ' heq
    cases hi with
    | ignore => simp [Val.flattenProjInput] at hw
    | pair hi₀ hi₁ =>
      simp only [Val.flattenProjInput, List.mem_append] at hw
      rcases hw with hw | hw
      · exact ih₀ hi₀ w hw ℓ τ' heq
      · exact ih₁ hi₁ w hw ℓ τ' heq
  | @shared ℓ₀ ρ₀ τ₀ h_loan v_shr _ _ hloan _ _ hty =>
    intro u hi w hw ℓ τ' heq
    cases hi with
    | ignore => simp [Val.flattenProjInput] at hw
    | shared =>
      simp only [Val.flattenProjInput, List.mem_singleton] at hw; subst hw
      injection heq with h1 h2; subst h1; subst h2
      exact ⟨h_loan, v_shr, hloan, hty⟩
  | «mut» =>
    intro u hi w hw _ _ heq
    cases hi with
    | ignore => simp [Val.flattenProjInput] at hw
    | «mut» => simp only [Val.flattenProjInput, List.mem_singleton] at hw; subst hw; cases heq

private theorem cw_PIs_flatten_props {Ω : LLBCSharp.State} {regions : List RegionVar} {ρ : RegionVar}
    {vs : List Val} {τs : List Ty} {us : List Val} (hi : ProjInputs ρ vs τs us)
    (ht : List.Forall₂ (WellTypedArg Ω regions) vs τs) :
    ∀ w ∈ us.flatMap Val.flattenProjInput,
      (∀ ℓ, w.containsLoan ℓ = Bool.true → ∃ v ∈ vs, v.containsLoan ℓ = Bool.true) ∧
      (∀ ℓ τ', w = .borrowShr ℓ τ' → ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr) ∧ v_shr.ty = τ') ∧
      (∀ ℓ τ', w = .borrowMut ℓ (.ignored τ') → τ'.hasBorrows = Bool.false) := by
  induction hi with
  | nil => intro w hw; cases hw
  | @cons v _ vs _ τ _ hhead htail ih =>
    cases ht with
    | cons ha hr =>
      intro w hw
      simp only [List.flatMap_cons, List.mem_append] at hw
      rcases hw with hw | hw
      · refine ⟨fun ℓ hc => ⟨v, .head _, cw_PI_flatten_containsLoan hhead w hw hc⟩,
          fun ℓ τ' heq => cw_PI_flatten_borrowShr ha hhead w hw ℓ τ' heq, fun ℓ τ' heq => ?_⟩
        have hnn := WellTypedArg.noNestedRef ha
        clear ih htail hr ha
        induction hhead with
        | ignore => simp [Val.flattenProjInput] at hw
        | pair _ _ ih₀ ih₁ =>
          simp only [tyNoNestedRef, Bool.and_eq_true] at hnn
          simp only [Val.flattenProjInput, List.mem_append] at hw
          rcases hw with hw | hw
          · exact ih₀ hw hnn.1
          · exact ih₁ hw hnn.2
        | shared => simp only [Val.flattenProjInput, List.mem_singleton] at hw; rw [hw] at heq; cases heq
        | «mut» =>
          simp only [Val.flattenProjInput, List.mem_singleton] at hw
          rw [hw] at heq; injection heq with _ h_ign; injection h_ign with hτ'; subst hτ'
          simpa [tyNoNestedRef] using hnn
      · obtain ⟨a, b, c⟩ := ih hr w hw
        exact ⟨fun ℓ hc => let ⟨v₁, hm, hv⟩ := a ℓ hc; ⟨v₁, .tail _ hm, hv⟩, b, c⟩

private theorem cw_sum_map_eq_zero {α : Type} {f : α → Nat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons, h x (.head _), Nat.zero_add]
    exact cw_sum_map_eq_zero (fun y hy => h y (.tail _ hy))

private theorem cw_absSumCnt_split {A_in A_out : RegionVar → List Val} (cnt : Val → Nat)
    (F : AbsId × RegionVar → RegionAbs)
    (hF : ∀ p, (F p).vals = (A_in p.2).flatMap Val.flattenProjInput ++ A_out p.2) :
    ∀ (xs : List (AbsId × RegionVar)),
      absSumCnt cnt (xs.map F) =
        ((xs.map Prod.snd).map (fun ρ => listSumCnt cnt ((A_in ρ).flatMap Val.flattenProjInput))).sum +
        ((xs.map Prod.snd).map (fun ρ => ((A_out ρ).map cnt).sum)).sum
  | [] => by simp [absSumCnt]
  | hd :: tl => by
    have ih := cw_absSumCnt_split cnt F hF tl
    simp only [absSumCnt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hF, listSumCnt_append]; simp only [listSumCnt]; omega

theorem instSig_gen_abs_props {Ω_n : LLBCSharp.State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out) (hnodupR : regions.Nodup) :
    (∀ A ∈ As, ∀ w ∈ A.vals,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false ∧
        v_out.containsLoan ℓ = Bool.false) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧
        (∃ h v_shr, Ω_n.lookup h = some (.loanShr ℓ v_shr) ∧ v_shr.ty = τ') ∧
        v_out.containsLoan ℓ = Bool.false) ∨
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ σ τ', w = .loanShr ℓ (.sym σ τ') ∧ τ'.hasBorrows = Bool.false ∧ Ω_n.FreshLoan ℓ ∧
        Ω_n.FreshSym σ ∧ v_out.containsLoan ℓ = Bool.true ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ cnt : Val → Nat,
      (∀ ℓ τ', cnt (.borrowMut ℓ (.ignored τ')) = 0 ∧ cnt (.borrowShr ℓ τ') = 0 ∧
        cnt (.loanMut ℓ τ') = 0) →
      (∀ ℓ σ τ', cnt (.loanShr ℓ (.sym σ τ')) = 0) → absSumCnt cnt As = 0) ∧
    (∀ ℓ, absSumCnt (Val.countLoanMut ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanMut ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ ℓ, absSumCnt (Val.countLoanShr ℓ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countLoanShr ℓ) As → Ω_n.FreshLoan ℓ)) ∧
    (∀ σ, absSumCnt (Val.countSym σ) As ≤ 1 ∧
      (1 ≤ absSumCnt (Val.countSym σ) As → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false)) ∧
    (∀ ℓ, absSumCnt (Val.countBorrowMut ℓ) As ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) := by
  rcases InstSig.abs_spec hinst with ⟨absIds, A_in, A_out, hlen, _, _, ht, hin, hout, hdisj, hAs⟩
  have hbasic := cw_PO_basic hout
  have hin_vals : ∀ ρ ∈ regions, ∀ w ∈ (A_in ρ).flatMap Val.flattenProjInput,
      (∃ ℓ τ', w = .borrowMut ℓ (.ignored τ') ∧ τ'.hasBorrows = Bool.false ∧
        v_out.containsLoan ℓ = Bool.false) ∨
      (∃ ℓ τ', w = .borrowShr ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧
        (∃ h v_shr, Ω_n.lookup h = some (.loanShr ℓ v_shr) ∧ v_shr.ty = τ') ∧
        v_out.containsLoan ℓ = Bool.false) := by
    intro ρ hρ w hw
    obtain ⟨hcl, hshr, hbm⟩ := cw_PIs_flatten_props (hin ρ hρ) ht w hw
    have hnot : ∀ ℓ, w.containsLoan ℓ = Bool.true → v_out.containsLoan ℓ = Bool.false := fun ℓ hc => by
      obtain ⟨v, hv, hvc⟩ := hcl ℓ hc
      cases hvo : v_out.containsLoan ℓ
      · rfl
      · have := hdisj v hv ℓ hvo; rw [hvc] at this; cases this
    rcases ProjInputs.vals_in_abs (hin ρ hρ) w hw with ⟨ℓ, τ', rfl, hnb⟩ | ⟨ℓ, τ', rfl⟩
    · exact .inr ⟨ℓ, τ', rfl, hnb, hshr ℓ τ' rfl, hnot ℓ (by simp [Val.containsLoan])⟩
    · exact .inl ⟨ℓ, τ', rfl, hbm ℓ τ' rfl, hnot ℓ (by simp [Val.containsLoan])⟩
  have hout_vals : ∀ ρ, ∀ w ∈ A_out ρ,
      (∃ ℓ τ', w = .loanMut ℓ τ' ∧ τ'.hasBorrows = Bool.false ∧ Ω_n.FreshLoan ℓ) ∨
      (∃ ℓ σ τ', w = .loanShr ℓ (.sym σ τ') ∧ τ'.hasBorrows = Bool.false ∧ Ω_n.FreshLoan ℓ ∧
        Ω_n.FreshSym σ ∧ v_out.containsLoan ℓ = Bool.true ∧ v_out.containsSym σ = Bool.false) := by
    intro ρ w hw
    rcases ProjOutput.vals_in_abs hout ρ w hw with ⟨ℓ, σ, τ', rfl, hnb, hfl, hfs⟩ | hm
    · refine .inr ⟨ℓ, σ, τ', rfl, hnb, hfl, hfs, (ProjOutput.containsLoan_abs_iff hout ℓ).mp
        ⟨ρ, _, hw, by simp [Val.containsLoan]⟩, ?_⟩
      cases hc : v_out.containsSym σ
      · rfl
      · have := ((hbasic.2.2.1 σ).2 (Val.containsSym_iff_countSym_pos.mp hc)).2
        exact (this ⟨ρ, _, hw, by simp [Val.containsSym]⟩).elim
    · exact .inl hm
  have hsplit : ∀ cnt : Val → Nat, absSumCnt cnt As =
      (regions.map (fun ρ => listSumCnt cnt ((A_in ρ).flatMap Val.flattenProjInput))).sum +
      (regions.map (fun ρ => ((A_out ρ).map cnt).sum)).sum := fun cnt => by
    rw [hAs, cw_absSumCnt_split cnt _ (fun ⟨_, _⟩ => rfl), cw_list_map_snd_zip_eq hlen]
  have hin_zero : ∀ cnt : Val → Nat,
      (∀ ℓ τ', cnt (.borrowMut ℓ (.ignored τ')) = 0 ∧ cnt (.borrowShr ℓ τ') = 0) →
      (regions.map (fun ρ => listSumCnt cnt ((A_in ρ).flatMap Val.flattenProjInput))).sum = 0 := by
    intro cnt hc
    apply cw_sum_map_eq_zero; intro ρ hρ
    apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
    rcases hin_vals ρ hρ w hw with ⟨ℓ, τ', rfl, _⟩ | ⟨ℓ, τ', rfl, _⟩
    · exact (hc ℓ τ').1
    · exact (hc ℓ τ').2
  have hdisjL : ∀ ℓ, ∀ v₀ A₀ v₁ A₁, DisjProjOutput v₀ A₀ v₁ A₁ → ∀ ρ w, w ∈ A₀ ρ →
      w.containsLoan ℓ = Bool.true → ∀ ρ' w', w' ∈ A₁ ρ' → w'.containsLoan ℓ = Bool.false :=
    fun ℓ _ _ _ _ hd ρ w hw hk ρ' w' hw' => by
      cases hk' : w'.containsLoan ℓ
      · rfl
      · exact ((hd.2 ℓ (.inr ⟨ρ, w, hw, hk⟩)).2 ⟨ρ', w', hw', hk'⟩).elim
  have hdisjS : ∀ σ, ∀ v₀ A₀ v₁ A₁, DisjProjOutput v₀ A₀ v₁ A₁ → ∀ ρ w, w ∈ A₀ ρ →
      w.containsSym σ = Bool.true → ∀ ρ' w', w' ∈ A₁ ρ' → w'.containsSym σ = Bool.false :=
    fun σ _ _ _ _ hd ρ w hw hk ρ' w' hw' => by
      cases hk' : w'.containsSym σ
      · rfl
      · exact ((hd.1 σ (.inr ⟨ρ, w, hw, hk⟩)).2 ⟨ρ', w', hw', hk'⟩).elim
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
      (fun _ _ _ => by simp [Val.countLoanMut]) (fun _ _ => by simp only [Val.countLoanMut]; split <;> omega)
      hnodupR, fun hp => ?_⟩
    obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp
    exact ProjOutput.freshLoan hout (.inr ⟨ρ, w, hw, hkey w hpw⟩)
  · rw [hsplit, hin_zero _ (fun _ _ => ⟨rfl, rfl⟩), Nat.zero_add]
    have hkey : ∀ w : Val, 1 ≤ w.countLoanShr ℓ → w.containsLoan ℓ = Bool.true :=
      fun w h => Val.containsLoan_of_containsLoanShr (Val.containsLoanShr_iff_countLoanShr_pos.mpr h)
    refine ⟨cw_PO_A_out_cnt hout (Val.countLoanShr ℓ) (Val.containsLoan ℓ) hkey (hdisjL ℓ)
      (fun _ _ _ => by simp only [Val.countLoanShr]; split <;> omega) (fun _ _ => by simp [Val.countLoanShr])
      hnodupR, fun hp => ?_⟩
    obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp
    exact ProjOutput.freshLoan hout (.inr ⟨ρ, w, hw, hkey w hpw⟩)
  · rw [hsplit, hin_zero _ (fun _ _ => ⟨rfl, rfl⟩), Nat.zero_add]
    have hkey : ∀ w : Val, 1 ≤ w.countSym σ → w.containsSym σ = Bool.true :=
      fun w h => Val.containsSym_iff_countSym_pos.mpr h
    refine ⟨cw_PO_A_out_cnt hout (Val.countSym σ) (Val.containsSym σ) hkey (hdisjS σ)
      (fun _ _ _ => by simp only [Val.countSym]; split <;> omega) (fun _ _ => by simp [Val.countSym])
      hnodupR, fun hp => ?_⟩
    obtain ⟨ρ, w, hw, hpw⟩ := cw_absMap_cnt_pos_implies hp
    refine ⟨ProjOutput.freshSym hout (.inr ⟨ρ, w, hw, hkey w hpw⟩), ?_⟩
    cases hc : v_out.containsSym σ
    · rfl
    · exact (((hbasic.2.2.1 σ).2 (Val.containsSym_iff_countSym_pos.mp hc)).2 ⟨ρ, w, hw, hkey w hpw⟩).elim
  · rw [hsplit]
    have hz : (regions.map (fun ρ => ((A_out ρ).map (Val.countBorrowMut ℓ)).sum)).sum = 0 := by
      apply cw_sum_map_eq_zero; intro ρ _
      apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
      rcases hout_vals ρ w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
    rw [hz, Nat.add_zero]
    exact cw_PIs_flatten_countBorrowMut_le hnodupR ℓ (List.Forall₂.length_eq ht) hin

def valHasBorrowShrWithTy (ℓ : Loan) (τ : Ty) : Val → Bool
  | .borrowShr ℓ' τ' => (ℓ' == ℓ) && (τ' == τ)
  | .pair v₀ v₁ => valHasBorrowShrWithTy ℓ τ v₀ || valHasBorrowShrWithTy ℓ τ v₁
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => valHasBorrowShrWithTy ℓ τ v
  | _ => Bool.false

theorem valHasBorrowShrWithTy.containsBorrowShrRes {ℓ : Loan} {τ : Ty} {v : Val}
    (h : valHasBorrowShrWithTy ℓ τ v = Bool.true) : v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | borrowShr _ _ =>
    simp only [valHasBorrowShrWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.containsBorrowShrRes, h.1]
  | pair _ _ ih₀ ih₁ =>
    simp only [valHasBorrowShrWithTy, Bool.or_eq_true] at h
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsBorrowShrRes] using ih (by simpa [valHasBorrowShrWithTy] using h)
  | _ => simp [valHasBorrowShrWithTy] at h

private theorem cw_PO_loanShr_borrowShr {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    ∀ ρ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A_out ρ → valHasBorrowShrWithTy ℓ τ' v_out = Bool.true := by
  induction h with
  | symbolic => intro _ _ _ _ hw; cases hw
  | pair _ _ _ ih₀ ih₁ =>
    intro ρ ℓ σ τ' hw
    rcases List.mem_append.mp hw with hw | hw
    · simp [valHasBorrowShrWithTy, ih₀ ρ ℓ σ τ' hw]
    · simp [valHasBorrowShrWithTy, ih₁ ρ ℓ σ τ' hw]
  | shared =>
    intro _ _ _ _ hw
    dsimp only at hw; split at hw <;> simp at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    simp [valHasBorrowShrWithTy]
  | «mut» => intro _ _ _ _ hw; dsimp only at hw; split at hw <;> simp at hw

theorem instSig_gen_abs_extra {Ω_n : LLBCSharp.State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out) :
    (∀ ℓ, ∃ τ_c, v_out.badBorrowShrResTy ℓ τ_c = 0 ∧
      ∀ A ∈ As, ∀ σ τ'', .loanShr ℓ (.sym σ τ'') ∈ A.vals → τ'' = τ_c) ∧
    (∀ ℓ, ∀ A ∈ As, ∀ A' ∈ As, ∀ w ∈ A.vals, ∀ w' ∈ A'.vals,
      w.containsLoanShr ℓ = Bool.true → w'.containsLoanMut ℓ = Bool.false) ∧
    (∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A.vals →
      valHasBorrowShrWithTy ℓ τ' v_out = Bool.true) ∧
    (∀ ℓ, 1 ≤ v_out.treeSum (fBorMut ℓ) → ∀ A ∈ As, ∀ w ∈ A.vals,
      w.containsLoanShr ℓ = Bool.false) := by
  rcases InstSig.abs_spec hinst with ⟨absIds, A_in, A_out, _, _, _, _, hin, hout, _, hAs⟩
  have hmem : ∀ A ∈ As, ∃ ρ ∈ regions, ∀ w ∈ A.vals,
      (w ∈ (A_in ρ).flatMap Val.flattenProjInput) ∨ w ∈ A_out ρ := by
    intro A hA; rw [hAs] at hA
    rcases List.mem_map.mp hA with ⟨⟨_, ρ⟩, hzip, rfl⟩
    exact ⟨ρ, (List.of_mem_zip hzip).2, fun w hw => List.mem_append.mp hw⟩
  have hin_shape : ∀ ρ ∈ regions, ∀ w ∈ (A_in ρ).flatMap Val.flattenProjInput,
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
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupR : fd.regions.Nodup) :
    PartialStateWF (Ω_n.pushAbsList As) ∧
    (Ω_n.pushAbsList As).UniqueLoanShr ∧ (Ω_n.pushAbsList As).LoanShrClean ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true ∧
      ∀ σ, w.containsSym σ = Bool.true → Ω_n.FreshSym σ ∧ v_out.containsSym σ = Bool.false ∧
        ∃ ℓ τ, w = .loanShr ℓ (.sym σ τ) ∧ valHasBorrowShrWithTy ℓ τ v_out = Bool.true) := by
  obtain ⟨hΩ_n, hu_n, hclean_n, _⟩ := EvalArgs.preserves_wf_gen hΩ₀ hu₀ hclean₀ hargs
  obtain ⟨hAs_vals, hAs_z, hAs_lm, hAs_ls, hAs_sym, hAs_bm⟩ := instSig_gen_abs_props hinst hnodupR
  obtain ⟨hAs_canon, hAs_mix, hAs_bs, _⟩ := instSig_gen_abs_extra hinst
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
    · simp [Val.containsLoanShr, beq_iff_eq] at hwc; subst hwc; exact ⟨hfl, hvl⟩
  have hzero_all : ∀ cnt : Val → Nat,
      (∀ ℓ τ', cnt (.borrowMut ℓ (.ignored τ')) = 0 ∧ cnt (.borrowShr ℓ τ') = 0 ∧
        cnt (.loanMut ℓ τ') = 0) →
      (∀ ℓ σ τ', cnt (.loanShr ℓ (.sym σ τ')) = 0) → absSumCnt cnt As = 0 := hAs_z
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
            · simp [Val.containsLoanMut] at hwc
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
            · simp [Val.containsBorrowMut] at hwc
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
            · simp [Val.containsBorrowMut] at hwc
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
          ⟨_, _, _, rfl, _⟩ <;> rfl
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
            simp [Val.badLoanShrTy, Val.ty, EqUpToRegions.refl]
          · simp [Val.badLoanShrTy, beq_false_of_ne heq]
      · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
        apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
        rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨ℓ', _, rfl, _, ⟨_, _, hl, _⟩, _⟩ |
            ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · rfl
        · have heq : ℓ ≠ ℓ' := fun e => by
            subst e
            exact State.not_containsLoanShr_of_freshLoan hfl ((State.containsLoanShr_iff_anyValTree _ ℓ).mpr
              (State.AnyValTree.of_lookup hl (by simp [Val.treeSum, fLoanShr])))
          simp [Val.badBorrowShrResTy, beq_false_of_ne heq]
        · rfl
        · rfl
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
          simp [Val.badLoanShrTy, beq_false_of_ne heq]
      · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
        apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
        rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨ℓ', _, rfl, _, ⟨_, v_shr, hl, hty⟩, _⟩ |
            ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
        · rfl
        · by_cases heq : ℓ = ℓ'
          · subst heq
            have hb := cw_lookup_badLoanShrTy_zero hzl hl
            simp only [Val.badLoanShrTy, beq_self_eq_true, Bool.true_and] at hb
            have hty' : EqUpToRegions v_shr.ty τ_ref :=
              Classical.byContradiction fun hne => by simp [hne] at hb
            subst hty
            simp [Val.badBorrowShrResTy, hty']
          · simp [Val.badBorrowShrResTy, beq_false_of_ne heq]
        · rfl
        · rfl
  · intro ℓ
    by_cases hpos : 1 ≤ absSumCnt (Val.countLoanShr ℓ) As
    · have hz := isZeroOf_countLoanShr_of_freshLoan ((hAs_ls ℓ).2 hpos)
      exact cw_atMostOneOf_of_zero_abs_le_one hz.1
        (by simp [State.pushAbsList, absSumCnt_append, hz.2]; exact (hAs_ls ℓ).1)
    · exact cw_atMostOneOf_pushAbsList_zero (hu_n ℓ) (by omega)
  · exact cw_isZeroOf_pushAbsList hclean_n (hzero_all _ (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => rfl))
  · intro A hA w hw
    rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
        ⟨ℓ, _, τ', rfl, _, _, hfs, _, hvs⟩
    · exact ⟨rfl, fun σ h => by simp [Val.containsSym] at h⟩
    · exact ⟨rfl, fun σ h => by simp [Val.containsSym] at h⟩
    · exact ⟨rfl, fun σ h => by simp [Val.containsSym] at h⟩
    · refine ⟨rfl, fun σ' h => ?_⟩
      simp only [Val.containsSym, beq_iff_eq] at h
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [Val.badBorrowShrResTy]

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
    {retTy : Ty} {As : List RegionAbs} {v_out : Val} {ℓ : Loan}
    (hall : Ω₀.AllUniqueAbs) (h : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
    (hnot : ¬ Ω₀.containsLoanShr ℓ) (hc : Ω₀.containsBorrowShrRes ℓ) :
    Ω_n.containsBorrowShrRes ℓ := by
  rcases EvalArgs.containsBorrowShrRes_or_cw hall h hc with hres | ⟨v, hv_mem, hv_bor⟩
  · exact hres
  · exfalso
    cases hinst with
    | mk _ _ _ _ _ _ hshr _ =>
      obtain ⟨h_loan, _, hlook⟩ := hshr v hv_mem ℓ hv_bor
      exact EvalArgs.preserves_not_containsLoanShr_cw h hnot
        ((State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr])))

theorem call_assign_wf_gen {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {args : List Operand}
    {argVals : List Val} {fd : FunDecl} {As : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    (hΩ₀ : PartialStateWF Ω₀) (hu₀ : Ω₀.UniqueLoanShr) (hclean₀ : Ω₀.LoanShrClean)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupR : fd.regions.Nodup)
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
        ∃ ℓ τ, w = .loanShr ℓ (.sym σ τ) ∧ valHasBorrowShrWithTy ℓ τ v_out = Bool.true) := by
  subst habs
  obtain ⟨hΩ_abs, hu_abs, hclean_abs, hAs_nr⟩ :=
    call_pushAbsList_wf_gen hΩ₀ hu₀ hclean₀ hargs hinst hnodupR
  obtain ⟨hAs_vals, _, _, _, hAs_sym, hAs_bm⟩ := instSig_gen_abs_props hinst hnodupR
  obtain ⟨hAs_canon, _, _, hAs_nobm⟩ := instSig_gen_abs_extra hinst
  rcases InstSig.abs_spec hinst with ⟨_, _, _, _, _, _, _, _, hout, hdisj, _⟩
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
              simp [Val.badLoanShrTy, Val.ty, EqUpToRegions.refl]
            · simp [Val.badLoanShrTy, beq_false_of_ne heq]
        · unfold absSumCnt; apply cw_sum_map_eq_zero; intro A hA
          apply cw_listSumCnt_eq_zero_of_forall_mem; intro w hw
          rcases hAs_vals A hA w hw with ⟨_, _, rfl, _⟩ | ⟨ℓ', _, rfl, _, _, hvl'⟩ |
              ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩
          · rfl
          · have heq : ℓ ≠ ℓ' := fun e => by subst e; rw [hvl] at hvl'; cases hvl'
            simp [Val.badBorrowShrResTy, beq_false_of_ne heq]
          · rfl
          · rfl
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

section HasVarTmpVarCont

theorem SymEvalContHLLC.hasVar_tmpVar_false {prog : Prog} {prog_hllc : HLLC.Prog}
    (hrel_tmp : ∀ {Ω₀ Ω₁ : LLBCSharp.State} {e_r e_l : HLLC.Expr},
      StateRelHLLC Ω₀ Ω₁ e_r e_l →
      (∀ idx, e_r.hasVar (tmpVar idx) = Bool.false) →
      ∀ idx, e_l.hasVar (tmpVar idx) = Bool.false)
    {S₀ : List (Outcome × LLBCSharp.State)} {s₁ : Stmt} {S : List (Outcome × LLBCSharp.State)}
    {K K₀ : List HLLC.Expr}
    (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    (hK : ∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) :
    ∀ k ∈ K₀, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
  match h with
  | .nil _ => fun _ hk => by cases hk
  | .consUnit heval₁ hrest => fun k hk idx =>
    match List.mem_cons.mp hk with
    | .inl rfl => SymEvalStmtHLLC.hasVar_tmpVar_false hrel_tmp heval₁
        (fun m hm => hK m (List.mem_append_left _ hm)) idx
    | .inr hk' => SymEvalContHLLC.hasVar_tmpVar_false hrel_tmp hrest
        (fun m hm => hK m (List.mem_append_right _ hm)) k hk' idx
  | .consNonUnit _ hrest => fun k hk idx =>
    match List.mem_cons.mp hk with
    | .inl rfl => hK _ (.head _) idx
    | .inr hk' => SymEvalContHLLC.hasVar_tmpVar_false hrel_tmp hrest
        (fun m hm => hK m (.tail _ hm)) k hk' idx

theorem SymEvalLoopContHLLC.hasVar_tmpVar_false {prog : Prog} {prog_hllc : HLLC.Prog}
    (hrel_tmp : ∀ {Ω₀ Ω₁ : LLBCSharp.State} {e_r e_l : HLLC.Expr},
      StateRelHLLC Ω₀ Ω₁ e_r e_l →
      (∀ idx, e_r.hasVar (tmpVar idx) = Bool.false) →
      ∀ idx, e_l.hasVar (tmpVar idx) = Bool.false)
    {S_body : List (Outcome × LLBCSharp.State)} {s : Stmt} {S : List (Outcome × LLBCSharp.State)}
    {K K_exit : List HLLC.Expr}
    (h : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_exit)
    (hK : ∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) :
    ∀ k ∈ K_exit, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
  match h with
  | .nil _ => fun _ hk => by cases hk
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueOuter hrest
  | .consPanic hrest | .consReturn hrest => fun k hk idx =>
    match List.mem_cons.mp hk with
    | .inl rfl => hK _ (.head _) idx
    | .inr hk' => SymEvalLoopContHLLC.hasVar_tmpVar_false hrel_tmp hrest
        (fun m hm => hK m (.tail _ hm)) k hk' idx
  | .consContinueInner hloop hrest => fun k hk idx =>
    match List.mem_cons.mp hk with
    | .inl rfl => SymEvalStmtHLLC.hasVar_tmpVar_false hrel_tmp hloop
        (fun m hm => hK m (List.mem_append_left _ hm)) idx
    | .inr hk' => SymEvalLoopContHLLC.hasVar_tmpVar_false hrel_tmp hrest
        (fun m hm => hK m (List.mem_append_right _ hm)) k hk' idx

end HasVarTmpVarCont

/-! ## Section 3: Unified Call Specifications, `BranchPost`, and `StmtGoal` -/

section StmtSoundDefs

def llbcLoansAt (ρ : RegionVar) : LLBCSharp.Ty → LLBC.Val → List (LLBC.Loan × LLBCSharp.Ty)
  | .pair τ₀ τ₁, .pair v₀ v₁ => llbcLoansAt ρ τ₀ v₀ ++ llbcLoansAt ρ τ₁ v₁
  | .refMut ρ' τ, .borrowMut ℓ_pl _ => if ρ' == ρ then [(ℓ_pl, τ)] else []
  | _, _ => []

/-- General matching of an LLBC call value against a signature type, allowing shared-reference
    leaves `&^ρ τ ↦ .borrowShr ℓ_pl` (the HLLC value `hv` of a shared reference is its referent). -/
inductive TyMatchesLLBC : LLBCSharp.Ty → LLBC.Val → HLLC.Val → Prop where
  | plain {τ : LLBCSharp.Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
      τ.hasBorrows = Bool.false → OwnPlainValTy τ v_llbc hv → TyMatchesLLBC τ v_llbc hv
  | pair {τ₀ τ₁ : LLBCSharp.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : HLLC.Val} :
      TyMatchesLLBC τ₀ v₀ hv₀ → TyMatchesLLBC τ₁ v₁ hv₁ →
      TyMatchesLLBC (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | mut {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {hv : HLLC.Val} :
      τ.hasBorrows = Bool.false → OwnPlainValTy τ v_in_llbc hv →
      TyMatchesLLBC (.refMut ρ τ) (.borrowMut ℓ_pl v_in_llbc) hv
  | shr {ρ : RegionVar} {τ : LLBCSharp.Ty} {ℓ_pl : LLBC.Loan} {hv : HLLC.Val} :
      τ.hasBorrows = Bool.false → TyMatchesLLBC (.ref ρ τ) (.borrowShr ℓ_pl) hv

/-- Shared-reference leaves `(ρ, ℓ_pl, τ, hv)` of a value matched by `TyMatchesLLBC`. -/
def llbcShrLeaves : LLBCSharp.Ty → LLBC.Val → HLLC.Val →
    List (RegionVar × LLBC.Loan × LLBCSharp.Ty × HLLC.Val)
  | .pair τ₀ τ₁, .pair v₀ v₁, .pair hv₀ hv₁ => llbcShrLeaves τ₀ v₀ hv₀ ++ llbcShrLeaves τ₁ v₁ hv₁
  | .ref ρ τ, .borrowShr ℓ_pl, hv => [(ρ, ℓ_pl, τ, hv)]
  | _, _, _ => []

/-- Shared tokens `(ℓ_pl, q, u_pl)` of the leaves in region `ρ`. -/
def shrTokAt (ρ : RegionVar) (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    List (LLBC.Loan × ShrFrac × LLBC.Val) :=
  (xs.filter (fun x => x.1 == ρ)).map (fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2))

/-- `xs` attaches a fraction `q` and a concrete referent `u_pl` (matching `hv` at type `τ`)
    to each shared leaf `(ρ, ℓ_pl, τ, hv)`, in order. -/
def ShrTokMatch (xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (leaves : List (RegionVar × LLBC.Loan × LLBCSharp.Ty × HLLC.Val)) : Prop :=
  List.Forall₂ (fun x l => x.1 = l.1 ∧ x.2.1 = l.2.1 ∧ OwnPlainValTy l.2.2.1 x.2.2.2 l.2.2.2 ∧
    x.2.2.2.sizeof = l.2.2.1.sizeof) xs leaves

/-- Concrete interpretation of a callee region abstraction: on `EndAbstraction` the
    caller returns the mutable loans `loansIn` and the shared-loan tokens `shrIn` it received,
    and gets back its mutable borrows `borrowsOut` and the shared-borrow tokens `shrOut`. -/
def ConcreteAbsInterpG {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    (E : CoPset) (prog_hllc : HLLC.Prog)
    (loansIn borrowsOut : List (LLBC.Loan × LLBCSharp.Ty))
    (shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)) (v_back : HLLC.Val)
    (pureShr : Bool := Bool.true) : IProp GF :=
  iprop(
    ⌜∃ x body, v_back = .lam x body⌝ ∗
    ((⌜pureShr = Bool.true⌝ -∗ rawShrTokBag shrIn ={E}=∗ rawShrTokBag shrOut) ∧
     (∀ (loanHVs : List HLLC.Val) (Ψ : HLLC.Iris.Post GF),
        ⌜loanHVs.length = loansIn.length⌝ -∗
        HLLC.Iris.wpM E prog_hllc ((HLLC.Expr.val v_back).app (HLLC.Expr.val (mkTupleVal loanHVs))) Ψ -∗
        absMutLoanInputs id loansIn loanHVs -∗
        rawShrTokBag shrIn ={E}=∗
          ∃ retHVs : List HLLC.Val,
            ⌜retHVs.length = borrowsOut.length⌝ ∗
            Ψ (.val (mkTupleVal retHVs)) ∗
            absMutBorrowOutputs id borrowsOut retHVs ∗
            rawShrTokBag shrOut)))

/-- Backward closure bound by `applyCallSymbolicHLLC` for a region of a call without mutable
    borrows in its parameters. -/
def unitBackHV : HLLC.Val := .lam (tmpVar 0) (.val (.lit .unit))

/-- Unified index of all function call specifications in `(prog, prog_hllc)`, supporting arbitrary
    plain, `&^ρ T` shared-reference, and `&^ρ mut T` mutable-reference inputs and outputs. -/
structure FunSpecIdx {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (prog : Prog) (prog_hllc : HLLC.Prog) : Type where
  fnName : FunName
  fd : FunDecl
  hfd : prog.findFun? fnName = some fd
  arg_pls : List PL.PLVal
  arg_llbcs : List LLBC.Val
  arg_hvs : List HLLC.Val
  shrArgs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
  hlen_pls : arg_pls.length = fd.params.length
  Ψ_hllc : HLLC.Iris.Post GF

def funSpecFn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {prog : Prog} {prog_hllc : HLLC.Prog} (i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc) :
    FunName :=
  i.fnName

def funSpecArgs {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {prog : Prog} {prog_hllc : HLLC.Prog} (i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc) :
    List PL.PLVal :=
  i.arg_pls

def funSpecPre {hlc : HasLC} (E : CoPset) {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {prog : Prog} {prog_hllc : HLLC.Prog} (i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc) :
    IProp GF :=
  iprop(∃ u_anons : List LLBC.Unnamed,
    ⌜i.arg_llbcs.length = i.fd.params.length ∧ i.arg_hvs.length = i.fd.params.length ∧
      u_anons.length = i.fd.params.length ∧
      List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
      ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2)⌝ ∗
    ([∗list] p ∈ i.arg_pls.zip (i.arg_llbcs.zip u_anons),
      LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) ∗
    rawShrTokBag (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
    HLLC.Iris.wpM E prog_hllc (.call i.fnName (i.arg_hvs.map HLLC.Expr.val)) i.Ψ_hllc)

def funSpecPost {hlc : HasLC} (E : CoPset) {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {prog : Prog} {prog_hllc : HLLC.Prog} (i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc) :
    PL.Iris.RtVal → IProp GF
  | .val vs_ret =>
    let hasMut := i.fd.hasMutSignature
    iprop(∃ (v_ret_llbc : LLBC.Val) (u_ret : LLBC.Unnamed) (hv_ret : HLLC.Val) (backHVs : List HLLC.Val)
        (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜vs_ret.length = i.fd.retTy.sizeof ∧ v_ret_llbc.hasOuterLoan = Bool.false ∧
        v_ret_llbc.sizeof = i.fd.retTy.sizeof ∧ TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret ∧
        backHVs.length = (if hasMut then i.fd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret)⌝ ∗
      LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret ∗ (u_ret ↦anon v_ret_llbc) ∗
      rawShrTokBag (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> i.Ψ_hllc (.val (if hasMut && !i.fd.regions.isEmpty then hv_ret.pair (mkTupleVal backHVs) else hv_ret))) ∗
      ([∗list] p ∈ i.fd.regions.zip (if hasMut then backHVs else i.fd.regions.map fun _ => unitBackHV),
        ConcreteAbsInterpG E prog_hllc
          (llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)))
  | .eff .panic => iprop(|={E}=> i.Ψ_hllc .panic)
  | _ => iprop(False)

abbrev ProgFnSpecs {hlc : HasLC} (st : Iris.Stuckness) (E : CoPset) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (prog : Prog) (prog_hllc : HLLC.Prog) : IProp GF :=
  LLBC.Iris.AllFnSpecs st E
    (funSpecFn (hlc := hlc) (GF := GF) (prog := prog) (prog_hllc := prog_hllc))
    (funSpecArgs (hlc := hlc) (GF := GF) (prog := prog) (prog_hllc := prog_hllc))
    (funSpecPre (hlc := hlc) (GF := GF) E)
    (funSpecPost (hlc := hlc) (GF := GF) E)

def BranchPost {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    (E : CoPset) (prog_hllc : HLLC.Prog) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S : List (Outcome × LLBCSharp.State)) (K : List HLLC.Expr) (Ψ : HLLC.Iris.Post GF)
    (w : PL.Iris.RtVal) : IProp GF :=
  iprop((⌜w = .eff .panic⌝ ∗ Ψ .panic) ∨
    ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length) (ρ' : HLLCEnv),
      ⌜w = outcomeToRtVal (S[i]'hi).1 ∧ (S[i]'hi).1 ≠ .panic ∧ ReorgWF (S[i]'hi).2 ρ'⌝ ∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (S[i]'hi).2 ρ' ∗
      HLLC.Iris.wpM E prog_hllc ((K[i]'hk).substMany ρ') Ψ)

def StmtGoal {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (prog : Prog) (prog_hllc : HLLC.Prog)
    (env : PL.Iris.VarEnv) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (Ω : LLBCSharp.State) (s : Stmt) (S : List (Outcome × LLBCSharp.State))
    (K : List HLLC.Expr) (e : HLLC.Expr) : IProp GF :=
  iprop(□ ProgFnSpecs st E prog prog_hllc -∗
    ∀ (ρ : HLLCEnv) (Ψ : HLLC.Iris.Post GF),
      ⌜(∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧ ReorgWF Ω ρ⌝ -∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ -∗
      HLLC.Iris.wpM E prog_hllc (e.substMany ρ) Ψ -∗
      WP (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s)) @ st ; E
        {{ w, BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ w }})

def ContGoal {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (prog : Prog) (prog_hllc : HLLC.Prog)
    (env : PL.Iris.VarEnv) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S₀ : List (Outcome × LLBCSharp.State)) (s₁ : Stmt)
    (S : List (Outcome × LLBCSharp.State)) (K K₀ : List HLLC.Expr) : IProp GF :=
  iprop(□ ProgFnSpecs st E prog prog_hllc -∗
    ⌜∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false⌝ -∗
    ∀ (i : Nat) (hi : i < S₀.length) (hk : i < K₀.length) (ρ : HLLCEnv) (Ψ : HLLC.Iris.Post GF),
      ⌜(S₀[i]'hi).1 ≠ .panic ∧ ReorgWF (S₀[i]'hi).2 ρ⌝ -∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (S₀[i]'hi).2 ρ -∗
      HLLC.Iris.wpM E prog_hllc ((K₀[i]'hk).substMany ρ) Ψ -∗
      match (S₀[i]'hi).1 with
      | .unit => WP (LLBC.Iris.toRuntimeStmt env (ofSymbolicStmt s₁)) @ st ; E
          {{ w, BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ w }}
      | _ => BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ (outcomeToRtVal (S₀[i]'hi).1))

def LoopContGoal {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (prog : Prog) (prog_hllc : HLLC.Prog)
    (env : PL.Iris.VarEnv) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (S_body : List (Outcome × LLBCSharp.State)) (s : Stmt)
    (S : List (Outcome × LLBCSharp.State)) (K K_exit : List HLLC.Expr) : IProp GF :=
  iprop(□ ProgFnSpecs st E prog prog_hllc -∗
    ⌜∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false⌝ -∗
    ∀ (i : Nat) (hi : i < S_body.length) (hk : i < K_exit.length) (ρ : HLLCEnv) (Ψ : HLLC.Iris.Post GF),
      ⌜(S_body[i]'hi).1 ≠ .unit ∧ (S_body[i]'hi).1 ≠ .panic ∧ ReorgWF (S_body[i]'hi).2 ρ⌝ -∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (S_body[i]'hi).2 ρ -∗
      HLLC.Iris.wpM E prog_hllc ((K_exit[i]'hk).substMany ρ) Ψ -∗
      match (S_body[i]'hi).1 with
      | .brk 0 => BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ .unit
      | .brk (j + 1) => BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ (.eff (.brk j))
      | .cont 0 => WP (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.loop (ofSymbolicStmt s))) @ st ; E
          {{ w, BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ w }}
      | .cont (j + 1) => BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ (.eff (.cont j))
      | .ret => BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ (.eff .ret)
      | .unit => iprop(False)
      | .panic => iprop(False))

end StmtSoundDefs

section StmtSoundCases

private theorem BranchPost.mono_append_left {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₁ S₂ : List (Outcome × LLBCSharp.State)} {K₁ K₂ : List HLLC.Expr}
    {Ψ : HLLC.Iris.Post GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) E prog_hllc bMap qTargets L_ext S_ext S₁ K₁ Ψ w ⊢
      BranchPost E prog_hllc bMap qTargets L_ext S_ext (S₁ ++ S₂) (K₁ ++ K₂) Ψ w := by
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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₁ S₂ : List (Outcome × LLBCSharp.State)} {K₁ K₂ : List HLLC.Expr}
    (hlen : S₁.length = K₁.length)
    {Ψ : HLLC.Iris.Post GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) E prog_hllc bMap qTargets L_ext S_ext S₂ K₂ Ψ w ⊢
      BranchPost E prog_hllc bMap qTargets L_ext S_ext (S₁ ++ S₂) (K₁ ++ K₂) Ψ w := by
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
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {r : Outcome} {Ω : LLBCSharp.State} {S : List (Outcome × LLBCSharp.State)}
    {k : HLLC.Expr} {K : List HLLC.Expr} {Ψ : HLLC.Iris.Post GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) E prog_hllc bMap qTargets L_ext S_ext S K Ψ w ⊢
      BranchPost E prog_hllc bMap qTargets L_ext S_ext ((r, Ω) :: S) (k :: K) Ψ w :=
  BranchPost.mono_append_right (S₁ := [(r, Ω)]) (K₁ := [k]) rfl

private theorem BranchPost.to_or {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S : List (Outcome × LLBCSharp.State)} {K : List HLLC.Expr} {Ψ : HLLC.Iris.Post GF} {w : PL.Iris.RtVal} :
    BranchPost (GF := GF) E prog_hllc bMap qTargets L_ext S_ext S K Ψ w ⊢
      (⌜w = .eff .panic⌝ ∗ Ψ .panic) ∨
        ∃ (i : Nat) (hi : i < S.length) (hk : i < K.length) (ρ' : HLLCEnv),
          ⌜w = outcomeToRtVal (S[i]'hi).1 ∧ (S[i]'hi).1 ≠ .panic ∧ ReorgWF (S[i]'hi).2 ρ'⌝ ∗
          OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (S[i]'hi).2 ρ' ∗
          HLLC.Iris.wpM E prog_hllc ((K[i]'hk).substMany ρ') Ψ := by
  unfold BranchPost; exact .rfl

private theorem case_reorg {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω₁ : LLBCSharp.State} {s : Stmt} {S : List (Outcome × LLBCSharp.State)}
    {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
    (hreorg : ReorgHLLC Ω₀ Ω₁ e₁ e₀) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e₁)
    (ih : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω₁ s S K e₁) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω₀ s S K e₀ := by
  unfold StmtGoal
  unfold StmtGoal at ih
  iintro #HAll %ρ %Ψ ⟨%hK, %hwf⟩ Hfr Hwp
  have hk_tmp : ∀ j, e₁.hasVar (tmpVar j) = Bool.false :=
    SymEvalStmtHLLC.hasVar_tmpVar_false (@StateRelHLLC.hasVar_tmpVar_false) heval hK
  ihave Hreorg := reorgHLLCM_sound hsub hwf hk_tmp hreorg $$ Hfr Hwp
  imod Hreorg with ⟨%ρ', %hwf', Hfr', Hwp'⟩
  iapply ih $$ HAll %ρ' %Ψ [] Hfr' Hwp'
  ipureintro; exact ⟨hK, hwf'⟩

private theorem case_skip {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (Ω : LLBCSharp.State) (k : HLLC.Expr) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω .skip [(.unit, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Ψ ⟨_, %hwf⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply Iris.twp.to_wp
  iapply stmt_skip_sound
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_ret {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (Ω : LLBCSharp.State) (k : HLLC.Expr) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω .ret [(.ret, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Ψ ⟨_, %hwf⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.wp_ret
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_panic {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (Ω : LLBCSharp.State) (k : HLLC.Expr) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω .panic [(.panic, Ω)] [k] .panic := by
  unfold StmtGoal
  iintro _ %ρ %Ψ _ _ Hwp
  dsimp only [ofSymbolicStmt]
  dsimp only [HLLC.Iris.wpM]; rw [substMany_panic, HLLC.Iris.wpWith_panic]
  imod Hwp
  iapply LLBC.Iris.wp_panic
  unfold BranchPost; ileft
  isplitl []; · ipureintro; rfl
  · iexact Hwp

private theorem case_brk {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (Ω : LLBCSharp.State) (i : Nat) (k : HLLC.Expr) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.brk i) [(.brk i, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Ψ ⟨_, %hwf⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.wp_brk
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_cont {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (Ω : LLBCSharp.State) (i : Nat) (k : HLLC.Expr) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.cont i) [(.cont i, Ω)] [k] k := by
  unfold StmtGoal
  iintro _ %ρ %Ψ ⟨_, %hwf⟩ Hfr Hwp
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.wp_cont
  unfold BranchPost; iright
  iexists 0, (by simp), (by simp), ρ
  dsimp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, Outcome.noConfusion, hwf⟩
  · iframe Hfr Hwp

private theorem case_join {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {s : Stmt} {S₀ S : List (Outcome × LLBCSharp.State)}
    {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧
      StateRelHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (ih : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S₀ K₀ e) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e := by
  unfold StmtGoal at ih ⊢
  iintro #HAll %ρ %Ψ ⟨%hK, %hwf⟩ Hfr Hwp
  have hK₀ : ∀ k ∈ K₀, ∀ idx, k.hasVar (tmpVar idx) = Bool.false := by
    intro k hk idx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    obtain ⟨j, hj, _, hsr⟩ := hjoin i (by omega)
    exact StateRelHLLC.hasVar_tmpVar_false hsr (hK _ (List.getElem_mem (by omega : j < K.length))) idx
  iapply Iris.wp_fupd
  ihave Hw := ih $$ HAll %ρ %Ψ [] Hfr Hwp
  · ipureintro; exact ⟨hK₀, hwf⟩
  · iapply wp_wand $$ Hw
    unfold BranchPost
    iintro %w (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', ⟨%hw, %hne, %hwf'⟩, Hfr', Hwp'⟩)
    · imodintro; ileft; isplitl []; · ipureintro; exact hw
      · iexact HΨ
    · obtain ⟨j, hj, heq_r, hsr⟩ := hjoin i hi
      have hk_tmp : ∀ idx, (K[j]'(by omega)).hasVar (tmpVar idx) = Bool.false :=
        hK _ (List.getElem_mem (by omega : j < K.length))
      ihave Hrel := stateRelHLLC_sound hsub hsr hwf' hk_tmp $$ Hfr' Hwp'
      imod Hrel with ⟨%ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
      imodintro; iright
      iexists j, hj, (by omega), ρ₁
      isplitl []; · ipureintro; exact ⟨by rw [hw, heq_r], by rw [← heq_r]; exact hne, hwf₁⟩
      · iframe Hfr₁ Hwp₁

private theorem case_postReorg {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {s : Stmt} {S₀ S : List (Outcome × LLBCSharp.State)}
    {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
    (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
    (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
      (S₀[i]'hi).1 = (S[j]'hj).1 ∧
      ReorgHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
    (ih : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S₀ K₀ e) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e := by
  unfold StmtGoal at ih ⊢
  iintro #HAll %ρ %Ψ ⟨%hK, %hwf⟩ Hfr Hwp
  have hK₀ : ∀ k ∈ K₀, ∀ idx, k.hasVar (tmpVar idx) = Bool.false := by
    intro k hk idx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    obtain ⟨j, hj, _, hre⟩ := hreorg i (by omega)
    exact ReorgHLLCM.hasVar_tmpVar_false hre (hK _ (List.getElem_mem (by omega : j < K.length))) idx
  iapply Iris.wp_fupd
  ihave Hw := ih $$ HAll %ρ %Ψ [] Hfr Hwp
  · ipureintro; exact ⟨hK₀, hwf⟩
  · iapply wp_wand $$ Hw
    unfold BranchPost
    iintro %w (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', ⟨%hw, %hne, %hwf'⟩, Hfr', Hwp'⟩)
    · imodintro; ileft; isplitl []; · ipureintro; exact hw
      · iexact HΨ
    · obtain ⟨j, hj, heq_r, hre⟩ := hreorg i hi
      have hk_tmp : ∀ idx, (K[j]'(by omega)).hasVar (tmpVar idx) = Bool.false :=
        hK _ (List.getElem_mem (by omega : j < K.length))
      ihave Hre := reorgHLLCM_sound hsub hwf' hk_tmp hre $$ Hfr' Hwp'
      imod Hre with ⟨%ρ₁, %hwf₁, Hfr₁, Hwp₁⟩
      imodintro; iright
      iexists j, hj, (by omega), ρ₁
      isplitl []; · ipureintro; exact ⟨by rw [hw, heq_r], by rw [← heq_r]; exact hne, hwf₁⟩
      · iframe Hfr₁ Hwp₁

private theorem case_seq {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × LLBCSharp.State)}
    {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
    (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀)
    (ih₀ : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s₀ S₀ K₀ e₀)
    (ih_c : ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S₀ s₁ S K K₀) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.seq s₀ s₁) S K e₀ := by
  unfold StmtGoal at ih₀ ⊢; unfold ContGoal at ih_c
  iintro #HAll %ρ %Ψ ⟨%hK, %hwf⟩ Hfr Hwp
  have hK₀ : ∀ k ∈ K₀, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
    SymEvalContHLLC.hasVar_tmpVar_false (@StateRelHLLC.hasVar_tmpVar_false) hcont hK
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.wp_seq
  iapply Iris.wp_fupd
  ihave Hw := ih₀ $$ HAll %ρ %Ψ [] Hfr Hwp
  · ipureintro; exact ⟨hK₀, hwf⟩
  · iapply wp_wand $$ Hw
    iintro %w Hbr
    icases BranchPost.to_or $$ Hbr with
      (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk₀, %ρ', ⟨%hw, %hne, %hwf'⟩, Hfr', Hwp'⟩)
    · subst hw; imodintro; iintro !>; unfold BranchPost; ileft
      isplitl []; · ipureintro; rfl
      · iexact HΨ
    · ihave Hk_sub : ⌜∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false⌝ $$ []
      · ipureintro; exact hK
      ihave Hpure_sub : ⌜(S₀[i]'hi).1 ≠ .panic ∧ ReorgWF (S₀[i]'hi).2 ρ'⌝ $$ []
      · ipureintro; exact ⟨hne, hwf'⟩
      ihave Hc := ih_c $$ HAll Hk_sub %i %hi %hk₀ %ρ' %Ψ Hpure_sub Hfr' Hwp'
      cases hr : (S₀[i]'hi).1
      · rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]
        imodintro; iintro !>; iexact Hc
      · rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]
        imodintro; iintro !>; iexact Hc
      · exact absurd hr hne
      all_goals
        rw [hr] at hw; subst hw; dsimp only [outcomeToRtVal]
        imodintro; iintro !>; iexact Hc

private theorem case_cont_nil {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (s₁ : Stmt) :
    ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext [] s₁ [] [] [] := by
  unfold ContGoal; iintro _ _ %i %hi; cases hi

private theorem case_cont_consUnit {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {rest S₁ S_rest : List (Outcome × LLBCSharp.State)}
    {s₁ : Stmt} {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
    (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
    (ih₁ : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s₁ S₁ K₁ k_unit)
    (ih_r : ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext rest s₁ S_rest K_rest K₀_rest) :
    ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext ((.unit, Ω) :: rest) s₁
        (S₁ ++ S_rest) (K₁ ++ K_rest) (k_unit :: K₀_rest) := by
  unfold ContGoal at ih_r ⊢; unfold StmtGoal at ih₁
  iintro #HAll %hK %i %hi %hk %ρ %Ψ ⟨%hne, %hwf⟩ Hfr Hwp
  have hK₁ : ∀ k ∈ K₁, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
    fun k hk' => hK k (List.mem_append_left _ hk')
  have hK_r : ∀ k ∈ K_rest, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
    fun k hk' => hK k (List.mem_append_right _ hk')
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne hwf ⊢
    ihave Hp1 : ⌜(∀ k ∈ K₁, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧ ReorgWF Ω ρ⌝ $$ []
    · ipureintro; exact ⟨hK₁, hwf⟩
    ihave H1 := ih₁ $$ HAll %ρ %Ψ Hp1 Hfr Hwp
    iapply wp_wand $$ H1
    iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K₀_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne hwf ⊢
    ihave Hkr : ⌜∀ k ∈ K_rest, ∀ idx, k.hasVar (tmpVar idx) = Bool.false⌝ $$ []
    · ipureintro; exact hK_r
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne, hwf⟩
    ihave Hr := ih_r $$ HAll Hkr %i' %hi' %hk' %ρ %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1
    · iapply wp_wand $$ Hr
      iintro %w Hbr; iapply (BranchPost.mono_append_right heval₁.length_eq); iexact Hbr
    · iapply (BranchPost.mono_append_right heval₁.length_eq); iexact Hr
    · exact absurd hr hne
    all_goals
      iapply (BranchPost.mono_append_right heval₁.length_eq); iexact Hr

private theorem case_cont_consNonUnit {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {r : Outcome} {Ω : LLBCSharp.State}
    {rest S_rest : List (Outcome × LLBCSharp.State)} {s₁ : Stmt}
    {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr} (hr_ne : r ≠ .unit)
    (ih_r : ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext rest s₁ S_rest K_rest K₀_rest) :
    ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext ((r, Ω) :: rest) s₁
        ((r, Ω) :: S_rest) (k :: K_rest) (k :: K₀_rest) := by
  unfold ContGoal at ih_r ⊢
  iintro #HAll %hK %i %hi %hk %ρ %Ψ ⟨%hne, %hwf⟩ Hfr Hwp
  have hK_r : ∀ k' ∈ K_rest, ∀ idx, k'.hasVar (tmpVar idx) = Bool.false :=
    fun k' hk' => hK k' (.tail _ hk')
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
    ihave Hkr : ⌜∀ k' ∈ K_rest, ∀ idx, k'.hasVar (tmpVar idx) = Bool.false⌝ $$ []
    · ipureintro; exact hK_r
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne, hwf⟩
    ihave Hr := ih_r $$ HAll Hkr %i' %hi' %hk' %ρ %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1
    · iapply wp_wand $$ Hr
      iintro %w Hbr; iapply BranchPost.mono_cons; iexact Hbr
    · dsimp only; iapply BranchPost.mono_cons; iexact Hr
    · exact absurd hr hne
    all_goals
      dsimp only; iapply BranchPost.mono_cons; iexact Hr

private theorem loopCont_ne_unit {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_body : List (Outcome × LLBCSharp.State)} {s : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K K_exit : List HLLC.Expr}
    (h : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_exit) :
    ∀ (i : Nat) (hi : i < S_body.length), (S_body[i]'hi).1 ≠ .unit :=
  match h with
  | .nil _ => fun _ hi => by cases hi
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueInner _ hrest
  | .consContinueOuter hrest | .consPanic hrest | .consReturn hrest => fun i hi =>
    match i with
    | 0 => fun heq => by cases heq
    | i' + 1 => loopCont_ne_unit hrest i' (Nat.lt_of_succ_lt_succ hi)

private theorem case_loop {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {s : Stmt} {S_body S : List (Outcome × LLBCSharp.State)}
    {K_body K : List HLLC.Expr} {e_body : HLLC.Expr}
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body)
    (ih_b : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S_body K_body e_body)
    (ih_c : ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S_body s S K K_body) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.loop s) S K e_body := by
  unfold StmtGoal at ih_b ⊢; unfold LoopContGoal at ih_c
  iintro #HAll %ρ %Ψ ⟨%hK, %hwf⟩ Hfr Hwp
  have hK_b : ∀ k ∈ K_body, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
    SymEvalLoopContHLLC.hasVar_tmpVar_false (@StateRelHLLC.hasVar_tmpVar_false) hcont hK
  dsimp only [ofSymbolicStmt]
  iapply LLBC.Iris.wp_loop
  iapply Iris.wp_fupd
  ihave Hb := ih_b $$ HAll %ρ %Ψ [] Hfr Hwp
  · ipureintro; exact ⟨hK_b, hwf⟩
  · iapply wp_wand $$ Hb
    iintro %w Hbr
    icases BranchPost.to_or $$ Hbr with
      (⟨%hw, HΨ⟩ | ⟨%i, %hi, %hk_b, %ρ', ⟨%hw, %hne_p, %hwf'⟩, Hfr', Hwp'⟩)
    · subst hw; imodintro; iintro !>; unfold BranchPost; ileft
      isplitl []; · ipureintro; rfl
      · iexact HΨ
    · have hne_u : (S_body[i]'hi).1 ≠ .unit := loopCont_ne_unit hcont i hi
      ihave Hk_sub : ⌜∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false⌝ $$ []
      · ipureintro; exact hK
      ihave Hpure_sub : ⌜(S_body[i]'hi).1 ≠ .unit ∧ (S_body[i]'hi).1 ≠ .panic ∧
          ReorgWF (S_body[i]'hi).2 ρ'⌝ $$ []
      · ipureintro; exact ⟨hne_u, hne_p, hwf'⟩
      ihave Hc := ih_c $$ HAll Hk_sub %i %hi %hk_b %ρ' %Ψ Hpure_sub Hfr' Hwp'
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

private theorem case_loopCont_nil {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (s : Stmt) :
    ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext [] s [] [] [] := by
  unfold LoopContGoal; iintro _ _ %i %hi; cases hi

private theorem case_loopCont_cons_single {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {r_in r_out : Outcome} {Ω : LLBCSharp.State}
    {rest S_rest : List (Outcome × LLBCSharp.State)} {s : Stmt}
    {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
    (ih_r : ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext rest s S_rest K_rest K_exit_rest)
    (hhead : r_in ≠ .unit → r_in ≠ .panic →
      (match r_in with
        | .brk 0 => outcomeToRtVal r_out = .unit
        | .brk (j + 1) => outcomeToRtVal r_out = .eff (.brk j)
        | .cont (j + 1) => outcomeToRtVal r_out = .eff (.cont j)
        | .ret => outcomeToRtVal r_out = .eff .ret
        | _ => False) ∧ r_out ≠ .panic) :
    ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext ((r_in, Ω) :: rest) s
        ((r_out, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest) := by
  unfold LoopContGoal at ih_r ⊢
  iintro #HAll %hK %i %hi %hk %ρ %Ψ ⟨%hne_u, %hne_p, %hwf⟩ Hfr Hwp
  have hK_r : ∀ k' ∈ K_rest, ∀ idx, k'.hasVar (tmpVar idx) = Bool.false :=
    fun k' hk' => hK k' (.tail _ hk')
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
    ihave Hkr : ⌜∀ k' ∈ K_rest, ∀ idx, k'.hasVar (tmpVar idx) = Bool.false⌝ $$ []
    · ipureintro; exact hK_r
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .unit ∧ (rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne_u, hne_p, hwf⟩
    ihave Hr := ih_r $$ HAll Hkr %i' %hi' %hk' %ρ %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit => exact absurd hr hne_u
    | panic => exact absurd hr hne_p
    | ret => dsimp only; iapply BranchPost.mono_cons; iexact Hr
    | brk j => cases j <;> (dsimp only; iapply BranchPost.mono_cons; iexact Hr)
    | cont j =>
      cases j
      · iapply wp_wand $$ Hr
        iintro %w Hbr; iapply BranchPost.mono_cons; iexact Hbr
      · dsimp only; iapply BranchPost.mono_cons; iexact Hr

private theorem case_loopCont_consContinueInner {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State}
    {rest S_loop S_rest : List (Outcome × LLBCSharp.State)} {s : Stmt}
    {K_loop K_rest K_exit_rest : List HLLC.Expr} {e_loop : HLLC.Expr}
    (hloop : SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
    (ih_l : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.loop s) S_loop K_loop e_loop)
    (ih_r : ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext rest s S_rest K_rest K_exit_rest) :
    ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext ((.cont 0, Ω) :: rest) s
        (S_loop ++ S_rest) (K_loop ++ K_rest) (e_loop :: K_exit_rest) := by
  unfold LoopContGoal at ih_r ⊢; unfold StmtGoal at ih_l
  iintro #HAll %hK %i %hi %hk %ρ %Ψ ⟨%hne_u, %hne_p, %hwf⟩ Hfr Hwp
  have hK_l : ∀ k ∈ K_loop, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
    fun k hk' => hK k (List.mem_append_left _ hk')
  have hK_r : ∀ k ∈ K_rest, ∀ idx, k.hasVar (tmpVar idx) = Bool.false :=
    fun k hk' => hK k (List.mem_append_right _ hk')
  cases i with
  | zero =>
    dsimp only [List.getElem_cons_zero] at hne_u hne_p hwf ⊢
    ihave Hp1 : ⌜(∀ k ∈ K_loop, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧ ReorgWF Ω ρ⌝ $$ []
    · ipureintro; exact ⟨hK_l, hwf⟩
    ihave Hl := ih_l $$ HAll %ρ %Ψ Hp1 Hfr Hwp
    irevert Hl; dsimp only [ofSymbolicStmt]; iintro Hl
    iapply wp_wand $$ Hl
    iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr
  | succ i' =>
    have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
    have hk' : i' < K_exit_rest.length := Nat.lt_of_succ_lt_succ hk
    dsimp only [List.getElem_cons_succ] at hne_u hne_p hwf ⊢
    ihave Hkr : ⌜∀ k ∈ K_rest, ∀ idx, k.hasVar (tmpVar idx) = Bool.false⌝ $$ []
    · ipureintro; exact hK_r
    ihave Hpr : ⌜(rest[i']'hi').1 ≠ .unit ∧ (rest[i']'hi').1 ≠ .panic ∧ ReorgWF (rest[i']'hi').2 ρ⌝ $$ []
    · ipureintro; exact ⟨hne_u, hne_p, hwf⟩
    ihave Hr := ih_r $$ HAll Hkr %i' %hi' %hk' %ρ %Ψ Hpr Hfr Hwp
    cases hr : (rest[i']'hi').1 with
    | unit => exact absurd hr hne_u
    | panic => exact absurd hr hne_p
    | ret => dsimp only; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hr
    | brk j => cases j <;> (dsimp only; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hr)
    | cont j =>
      cases j
      · iapply wp_wand $$ Hr
        iintro %w Hbr; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hbr
      · dsimp only; iapply (BranchPost.mono_append_right hloop.length_eq); iexact Hr

private theorem valContainsSym_of_valContainsSymWithTy {v : Val} {σ : SymId}
    {τ : LLBCSharp.Ty} (h : valContainsSymWithTy v σ τ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' τ' =>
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

private theorem copyValEnv_rho_eq_of_lit {m : SymMode} {S : EnvState} {v : Val} {l : Lit}
    {ρ' : HLLCEnv} (h : CopyValEnv m S v (.lit l) ρ') : ρ' = S.ρ := by
  generalize hres : Val.lit l = u at h
  induction h with
  | scalar => rfl
  | sharedLoan _ ih => exact ih hres
  | rawPtr | sharedBorrow | sumLeft | sumRight | pair | sym => cases hres

private theorem evalOpEnv_rho_eq_of_lit {m : SymMode} {S S' : EnvState} {op : Operand}
    {l : Lit} (h : EvalOpEnv m S op (.lit l) S') : S'.ρ = S.ρ := by
  generalize hres : Val.lit l = u at h
  induction h with
  | const | move => rfl
  | copy _ hc => subst hres; exact copyValEnv_rho_eq_of_lit hc
  | sumLeft | sumRight | pair => cases hres

private theorem val_substSym_lit_containsSym_false {v : Val} {σ σ' : SymId} {l : Lit}
    (hc : v.containsSym σ' = Bool.false) :
    (Val.substSym σ (.lit l) v).containsSym σ' = Bool.false := by
  induction v with
  | sym σ'' τ =>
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
    simp only [RegionAbs.containsSym, RegionAbs.substSym, List.any_map, List.any_eq_true] at hca
    obtain ⟨v₀, hv₀, hcv⟩ := hca
    have hc0 : v₀.containsSym σ' = false := by
      cases hc_eq : v₀.containsSym σ' with
      | false => rfl
      | true => exact absurd (Or.inr ⟨A₀, hA₀, List.any_eq_true.mpr ⟨v₀, hv₀, hc_eq⟩⟩) hfr
    dsimp only [Function.comp_def] at hcv
    rw [val_substSym_lit_containsSym_false hc0] at hcv; cases hcv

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
  | sym σ' τ' =>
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
  | sym σ' τ' =>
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
    (hf_w : w.treeSum f = 0) (hf_base : ∀ σ' τ', f (.sym σ' τ') = 0) :
    (Val.substSym σ w v).treeSum f = v.treeSum f := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.substSym]
    split
    · rw [hf_w, Val.treeSum, hf_base]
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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
  | sym σ' τ' =>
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
  | sym σ' τ' =>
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
  | sym σ₁ τ₁ =>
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
    (hfw : w.treeSum f = 0) (hfb : ∀ σ' τ', f (.sym σ' τ') = 0) :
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

theorem pw_isPlainVal_substSym {v w : Val} {σ : SymId} (hw : w.isPlainVal = Bool.true)
    (hv : v.isPlainVal = Bool.true) : (Val.substSym σ w v).isPlainVal = Bool.true := by
  induction v with
  | sym σ' τ' => simp only [Val.substSym]; split <;> simp_all [Val.isPlainVal]
  | lit _ | rawPtr _ _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hv; simpa [Val.substSym, Val.isPlainVal] using ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hv
    simp [Val.substSym, Val.isPlainVal, ih₀ hv.1, ih₁ hv.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hv

theorem pw_absValNoNestedRef_of_isPlainVal {w : Val} (hw : w.isPlainVal = Bool.true) :
    absValNoNestedRef w = Bool.true := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hw; simpa [absValNoNestedRef] using ih hw
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hw
    simp [absValNoNestedRef, ih₀ hw.1, ih₁ hw.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hw

theorem pw_absBorrowMutPayloadOK_substSym {v w : Val} {σ : SymId} (hw : w.isPlainVal = Bool.true)
    (hv : absBorrowMutPayloadOK v = Bool.true) :
    absBorrowMutPayloadOK (Val.substSym σ w v) = Bool.true := by
  induction v with
  | sym _ _ =>
    simp only [Val.substSym]; split
    · exact pw_absBorrowMutPayloadOK_of_isPlainVal hw
    · rfl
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
  | sym σ' τ' =>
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
    rw [State.containsLoanShr_iff_anyValTree, pw_anyValTree_substSym_iff (hzero.1 ℓ).1 (fun _ _ => rfl),
      ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        ((pw_anyValTree_substSym_iff (hzero.1 ℓ).2.1 (fun _ _ => rfl)).mp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        ((pw_anyValTree_substSym_iff (hzero.1 ℓ).2.2.1 (fun _ _ => rfl)).mp ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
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
    exact (pw_anyValTree_substSym_iff (hzero.1 ℓ).2.2.2.1 (fun _ _ => rfl)).mpr hc

private theorem pw_containsBorrowShrRes_of_isPlainVal {w : Val} (hpl : w.isPlainVal = Bool.true)
    (ℓ : Loan) : w.containsBorrowShrRes ℓ = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hpl; exact ih hpl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [Val.containsBorrowShrRes, ih₀ hpl.1, ih₁ hpl.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hpl

private theorem pw_hasBorInLoanShr_of_isPlainVal {w : Val} (hpl : w.isPlainVal = Bool.true)
    (ℓ : Loan) : w.hasBorInLoanShr ℓ = Bool.false := by
  induction w with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => simp only [Val.isPlainVal] at hpl; exact ih hpl
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hpl
    simp [Val.hasBorInLoanShr, ih₀ hpl.1, ih₁ hpl.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hpl

private theorem pw_substSym_borrows_eq {v w : Val} {σ : SymId} (hpl : w.isPlainVal = Bool.true)
    (ℓ : Loan) :
    (Val.substSym σ w v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ ∧
    (Val.substSym σ w v).hasBorInLoanShr ℓ = v.hasBorInLoanShr ℓ := by
  induction v with
  | sym _ _ =>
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
    exact (pw_anyValTree_substSym_iff (hzero.1 ℓ).1 (fun _ _ => rfl)).mpr h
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
  | sym σ₁ τ₁ =>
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
theorem absSymWT_substSym_core {Ω : State} {ρ ρ' : HLLCEnv} {σ : SymId} {w : Val}
    (hwf : ReorgWF Ω ρ)
    (hold : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, ∀ σ' τ', valContainsSymWithTy u σ' τ' = Bool.true →
      ρ'.lookup? (symVar σ') = ρ.lookup? (symVar σ'))
    (hnew : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, ∀ τ'', valContainsSymWithTy u σ τ'' = Bool.true →
      ∀ σ' τ', valContainsSymWithTy w σ' τ' = Bool.true →
        ∃ hv, ρ'.lookup? (symVar σ') = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ')) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ w).abs, ∃ u ∈ A.vals, valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, ρ'.lookup? (symVar σ') = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ') := by
  rintro σ' τ' ⟨A', hA', u', hu', hct⟩
  obtain ⟨A, hA, u, hu, _, rfl⟩ := State.mem_substSym_abs_vals hA' hu'
  rcases pw_valContainsSymWithTy_substSym hct with hct' | ⟨⟨τ'', hσ⟩, hw⟩
  · rw [hold A hA u hu σ' τ' hct']
    exact hwf.symWT σ' τ' (Or.inr ⟨A, hA, u, hu, hct'⟩)
  · exact hnew A hA u hu τ'' hσ σ' τ' hw

theorem pw_ne_of_abs_contains_fresh {Ω : State} {A : RegionAbs} {u : Val} {σ' σ₀ : SymId} {τ' : Ty}
    (hA : A ∈ Ω.abs) (hu : u ∈ A.vals) (hct : valContainsSymWithTy u σ' τ' = Bool.true)
    (hfr : Ω.FreshSym σ₀) : symVar σ' ≠ symVar σ₀ := by
  intro e
  have he : σ' = σ₀ := symVar_inj.mp e
  subst he
  have hcs : u.containsSym σ' = Bool.true :=
    Val.containsSym_iff_countSym_pos.mpr
      (pw_valAllSymTys_countSym_props.1 τ' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hct))
  exact hfr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, hcs⟩⟩)

theorem absSymWT_substSym_left {Ω : State} {ρ : HLLCEnv} {σ σ₀ : SymId} {τ₀ τ₁ : Ty}
    {hv₀ : HLLC.Val}
    (hwf : ReorgWF Ω ρ) (hρ : ρ.lookup? (symVar σ) = some (.inl hv₀))
    (hfr : Ω.FreshSym σ₀) (hty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)).abs, ∃ u ∈ A.vals,
        valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, (ρ.set (symVar σ₀) hv₀).lookup? (symVar σ') = some hv ∧
        HLLC.ValHasType [] hv (eraseTySharp τ') := by
  refine absSymWT_substSym_core hwf (fun A hA u hu σ' τ' hct => ?_) (fun A hA u hu τ'' hσ σ' τ' hw => ?_)
  · rw [HLLCEnv.lookup?_set, ite_eq_right (pw_ne_of_abs_contains_fresh hA hu hct hfr)]
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hτ : τ'' = τ₀.sum τ₁ :=
      hty.2 A hA u hu τ'' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hσ)
    subst hτ
    obtain ⟨hv, hlk, htyv⟩ := hwf.symWT σ _ (Or.inr ⟨A, hA, u, hu, hσ⟩)
    rw [hρ] at hlk; cases hlk
    simp only [eraseTySharp] at htyv
    cases htyv with
    | inl h => exact ⟨hv₀, by simp, h⟩

theorem absSymWT_substSym_right {Ω : State} {ρ : HLLCEnv} {σ σ₁ : SymId} {τ₀ τ₁ : Ty}
    {hv₁ : HLLC.Val}
    (hwf : ReorgWF Ω ρ) (hρ : ρ.lookup? (symVar σ) = some (.inr hv₁))
    (hfr : Ω.FreshSym σ₁) (hty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    ∀ σ' τ', (∃ A ∈ (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)).abs, ∃ u ∈ A.vals,
        valContainsSymWithTy u σ' τ' = Bool.true) →
      ∃ hv, (ρ.set (symVar σ₁) hv₁).lookup? (symVar σ') = some hv ∧
        HLLC.ValHasType [] hv (eraseTySharp τ') := by
  refine absSymWT_substSym_core hwf (fun A hA u hu σ' τ' hct => ?_) (fun A hA u hu τ'' hσ σ' τ' hw => ?_)
  · rw [HLLCEnv.lookup?_set, ite_eq_right (pw_ne_of_abs_contains_fresh hA hu hct hfr)]
  · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hτ : τ'' = τ₀.sum τ₁ :=
      hty.2 A hA u hu τ'' (pw_mem_valAllSymTys_iff_valContainsSymWithTy.mpr hσ)
    subst hτ
    obtain ⟨hv, hlk, htyv⟩ := hwf.symWT σ _ (Or.inr ⟨A, hA, u, hu, hσ⟩)
    rw [hρ] at hlk; cases hlk
    simp only [eraseTySharp] at htyv
    cases htyv with
    | inr h => exact ⟨hv₁, by simp, h⟩

private theorem reorgWF_of_evalOpEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {m : SymMode}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {S₁ : EnvState} {op : Operand} {v : Val}
    (hwf : ReorgWF Ω ρ) (hev : EvalOpEnv m { Ω := Ω, ρ := ρ } op v S₁) :
    OwnStateFrameAt (hlc := hlc) (GF := GF) E prog_hllc bMap qTargets L_ext S_ext S₁.Ω S₁.ρ ⊢
      ⌜ReorgWF S₁.Ω S₁.ρ⌝ ∗ OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext S₁.Ω S₁.ρ := by
  have hev_op : EvalOp m Ω op v S₁.Ω := hev.toEvalOp
  have hpwf' := (EvalOp.preserves_partialWF hwf.wf hev_op).1
  obtain ⟨hu', hclean', _⟩ :=
    EvalOp.preserves_loanShr hev_op hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨henv_bor', hshr_bor', _, _⟩ :=
    EvalOp.preserves_borrowsHaveLoan hev_op hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have habs_eq : S₁.Ω.abs = Ω.abs := (EvalOpEnv.envStepRel_and_abs hev).2
  refine ReorgWF.of_frame_and_abs hpwf' hu' hclean' (Or.inr henv_bor') hshr_bor'
    (fun σ τ ⟨A, hA, w, hw, hct⟩ => ?_) ?_
  · have hA_old : A ∈ Ω.abs := habs_eq ▸ hA
    obtain ⟨hv, hlk, hty⟩ := hwf.symWT σ τ (Or.inr ⟨A, hA_old, w, hw, hct⟩)
    have hcon : Ω.containsSym σ :=
      Or.inr ⟨A, hA_old, List.any_eq_true.mpr ⟨w, hw, valContainsSym_of_valContainsSymWithTy hct⟩⟩
    rw [EvalOpEnv.lookup?_symVar_eq_of_containsSym hev hcon]
    exact ⟨hv, hlk, hty⟩
  · rw [habs_eq]; exact hwf.noNestedRef.2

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

private theorem OwnStateWith.keep_pure_dom {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜(∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ) ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ)⌝ := by
  have h : OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜(∀ ℓ q, qTargets ℓ = some q → Ω.containsBorrowShrRes ℓ) ∧
        (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ)⌝ := by
    unfold OwnStateWith; iintro ⟨%hp, _⟩; ipureintro
    rcases hp with ⟨_, _, _, _, _, _, _, h8, _, _, _, h12, _⟩
    exact ⟨fun ℓ q hq => (h8 ℓ q hq).1, fun ℓ ℓ_pl hL => (h12 ℓ ℓ_pl hL).1⟩
  exact (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp

private theorem wp_ite_concrete_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S₀ S₁ : EnvState}
    {op : Operand} {b : Bool} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hop : EvalOpEnv .llbcSharp S₀ op (.lit (.bool b)) S₁)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ fracsEnv' f_pool',
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env (if b = true then s₀ else s₁)) @ s ; E {{ Φ }}) -∗
      WP (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.ite (ofSymbolicOperand op) s₀ s₁)) @ s ; E {{ Φ }} := by
  iintro Hown Hcont
  icases OwnStateWith.keep_pure_dom $$ Hown with ⟨Hown, _, %hL_ext_dom⟩
  iapply wp_ite_cps
  iapply Iris.twp.to_wp
  ihave Hinterm := OwnStateWith.to_interm $$ Hown
  iapply (evalOp_sound hall huniq hsub hop hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hinterm
  iintro %u_anon %v_llbc %vs %hv %f_pool' %f_res %fracsEnv' ⟨_, _, _, _⟩ Hconc _ Hov Hinterm'
  irevert Hov; unfold OwnValFrac OwnValLoanFrac; iintro ⟨%_, %hv_llbc, _, %hf_emp⟩
  subst hv_llbc
  irevert Hconc; dsimp only [toLLBCLit, evalLit]; iintro Hconc
  ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hconc
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOp.containsLoan_sub hop.toEvalOp (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right (by simp [Val.containsLoan])
  ihave Hown' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hinterm']
  · rw [hf_emp.1, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hinterm'
  iexists (if b then 1 else 0)
  isplitl []
  · ipureintro; exact congrArg PL.Iris.RtVal.val hvs
  · cases b <;> simp <;> (imodintro; iapply Hcont $$ %fracsEnv' %f_pool' Hown')

private theorem wp_ite_sym_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S₀ S₁ : EnvState}
    {op : Operand} {σ : SymId} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hop : EvalOpEnv .llbcSharp S₀ op (.sym σ .bool) S₁)
    (habs_sym : ∀ (A : RegionAbs), A ∈ S₁.Ω.abs → ∀ (w : Val), w ∈ A.vals → ValHasSymTy σ .bool w)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ b fracsEnv' f_pool',
        ⌜∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
          HLLC.Iris.wpM E prog_hllc (((translateOperand S₀.Ω op).ite e₀ e₁).substMany S₀.ρ) Ψ =
          HLLC.Iris.wpM E prog_hllc ((if b = true then e₀ else e₁).substMany S₀.ρ) Ψ⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool L_ext S_ext (S₁.Ω.substSym σ (.lit (.bool b))) S₁.ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env (if b = true then s₀ else s₁)) @ s ; E {{ Φ }}) -∗
      WP (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.ite (ofSymbolicOperand op) s₀ s₁)) @ s ; E {{ Φ }} := by
  iintro Hown Hcont
  icases OwnStateWith.keep_pure_dom $$ Hown with ⟨Hown, _, %hL_ext_dom⟩
  iapply wp_ite_cps
  iapply Iris.twp.to_wp
  ihave Hinterm := OwnStateWith.to_interm $$ Hown
  iapply (evalOp_sound hall huniq hsub hop hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hinterm
  iintro %u_anon %v_llbc %vs %hv %f_pool' %f_res %fracsEnv' ⟨_, _, _, %hwp_op⟩ Hconc _ Hov Hinterm'
  irevert Hov; unfold OwnValFrac OwnValLoanFrac; iintro ⟨%_, %hlu, %hpt, _, %hf_emp⟩
  rcases OwnPlainValTy.inv_bool hpt with ⟨b, hv_llbc, hhv⟩
  subst hv_llbc
  ihave %hvs := hasValConcretizes_lit_bool_inv $$ Hconc
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOp.containsLoan_sub hop.toEvalOp (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right (by simp [Val.containsLoan])
  ihave Hown' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hinterm']
  · rw [hf_emp.1, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hinterm'
  have hlu' : S₁.ρ.lookup? (symVar σ) = some (HLLC.Val.lit (LLBC.Lit.bool b)) := by simpa [hhv] using hlu
  ihave Hsub_own := OwnStateWith.substSym_bool hlu' habs_sym $$ Hown'
  have hwp_op' : ∀ (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc ((translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
        iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b)))) := by simpa [hhv] using hwp_op
  have hwp_ite : ∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc (((translateOperand S₀.Ω op).ite e₀ e₁).substMany S₀.ρ) Ψ =
        HLLC.Iris.wpM E prog_hllc ((if b then e₀ else e₁).substMany S₀.ρ) Ψ :=
    fun e₀ e₁ Ψ => wp_substMany_ite_translateOperand_bool S₀.Ω op e₀ e₁ b hwp_op' Ψ
  iexists (if b then 1 else 0)
  isplitl []
  · ipureintro; exact congrArg PL.Iris.RtVal.val hvs
  · cases b
    · simp; imodintro; let bf := false; ihave Hc := Hcont $$ %bf %fracsEnv' %f_pool'
      irevert Hc; simp only [bf, Bool.false_eq_true, ↓reduceIte]; iintro Hc
      iapply Hc $$ [] Hsub_own; ipureintro; simpa using hwp_ite
    · simp; imodintro; let bt := true; ihave Hc := Hcont $$ %bt %fracsEnv' %f_pool'
      irevert Hc; simp only [bt, ↓reduceIte]; iintro Hc
      iapply Hc $$ [] Hsub_own; ipureintro; simpa using hwp_ite

private theorem case_ite_concrete {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {b : Bool} {Ω Ω' : LLBCSharp.State} {op : Operand} {s₀ s₁ s_br : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hbr : s_br = (if b then s₀ else s₁))
    (hcond : EvalOp .llbcSharp Ω op (.lit (.bool b)) Ω') :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω' s_br S K e -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.ite op s₀ s₁) S K e := by
  subst hbr
  istart
  iintro Hih
  irevert Hih; unfold StmtGoal
  iintro Hih #HAll %ρ %Ψ ⟨%hnoTmp, %hwf⟩ Hfr Hwp
  icases OwnStateFrameAt.extract_rhoWF_or_fupd_false hwf $$ Hfr with (⟨%hrho, Hfr⟩ | Hfalse)
  · obtain ⟨ρ', hop_env⟩ := EvalOp.exists_env (S₀ := { Ω := Ω, ρ := ρ }) hcond hrho
    simp only [EnvState.stepTo] at hop_env
    have hρ_eq : ρ' = ρ := evalOpEnv_rho_eq_of_lit hop_env
    subst hρ_eq
    irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
    icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
    dsimp only [ofSymbolicStmt]
    iapply (wp_ite_concrete_sound hsub hop_env hwf.wf.allUniqueAbs hwf.uniqueLoanShr
      hwf.loanShrClean hwf.sharedLoansBorrowsHaveLoan hrho henv) $$ Hown
    iintro %fracsEnv' %f_pool' Hown'
    rw [show (if b = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
      ofSymbolicStmt (if b = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
    ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω' ρ' $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L, S_ctx, uMap, fracsEnv', loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool', ls_pool
      iexact Hown'
    icases (reorgWF_of_evalOpEnv hwf hop_env) $$ Hfr' with ⟨%hwf', Hfr'⟩
    ihave Hp : ⌜(∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧ ReorgWF Ω' ρ'⌝ $$ []
    · ipureintro; exact ⟨hnoTmp, hwf'⟩
    irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
    ihave Hres := Hih $$ HAll %ρ' %Ψ Hp Hfr' Hwp
    iexact Hres
  · imod Hfalse; icases Hfalse with %hf; exact False.elim hf

private theorem case_ifTrue {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' : LLBCSharp.State} {op : Operand} {s₀ s₁ : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hcond : EvalOp .llbcSharp Ω op Val.true Ω') :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω' s₀ S K e -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.ite op s₀ s₁) S K e :=
  case_ite_concrete hsub henv (b := true) rfl hcond

private theorem case_ifFalse {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' : LLBCSharp.State} {op : Operand} {s₀ s₁ : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hcond : EvalOp .llbcSharp Ω op Val.false Ω') :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω' s₁ S K e -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.ite op s₀ s₁) S K e :=
  case_ite_concrete hsub henv (b := false) rfl hcond

private theorem case_ifSymbolic {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' : LLBCSharp.State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × LLBCSharp.State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext
        (Ω'.substSym σ .true) s₀ S₀ K₀ e₀ -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext
        (Ω'.substSym σ .false) s₁ S₁ K₁ e₁ -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext
        Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁) ((translateOperand Ω op).ite e₀ e₁) := by
  istart
  iintro Hih₀ Hih₁
  irevert Hih₀ Hih₁; unfold StmtGoal
  iintro Hih₀ Hih₁ #HAll %ρ %Ψ ⟨%hnoTmp, %hwf⟩ Hfr Hwp
  obtain ⟨hv_eq, hfr_σ⟩ := EvalOp.freshSym_of_stripLoans_sym hwf.wf hcond hsym
  subst hv_eq
  have habs_sym : ∀ (A : RegionAbs), A ∈ Ω'.abs → ∀ (w : Val), w ∈ A.vals → ValHasSymTy σ .bool w := by
    intro A hA w hw τ' hm
    exfalso; apply hfr_σ
    exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, valContainsSym_of_valContainsSymWithTy
      ((pw_mem_valAllSymTys_iff_valContainsSymWithTy).mp hm)⟩⟩
  icases OwnStateFrameAt.extract_rhoWF_or_fupd_false hwf $$ Hfr with (⟨%hrho, Hfr⟩ | Hfalse)
  · obtain ⟨ρ', hop_env⟩ := EvalOp.exists_env (S₀ := { Ω := Ω, ρ := ρ }) hcond hrho
    simp only [EnvState.stepTo] at hop_env
    irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
    icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
    dsimp only [ofSymbolicStmt]
    iapply (wp_ite_sym_sound hsub hop_env habs_sym hwf.wf.allUniqueAbs hwf.uniqueLoanShr
      hwf.loanShrClean hwf.sharedLoansBorrowsHaveLoan hrho henv) $$ Hown
    iintro %b %fracsEnv' %f_pool' %hwp_ite Hown'
    ihave Hown_ρ : OwnStateWith E prog_hllc L S_ctx uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' qTargets ls_pool L_ext S_ext (Ω'.substSym σ (.lit (.bool b))) ρ $$ [Hown']
    · iapply (OwnStateWith.congr_env (ρ := ρ') hrho.no_tmp
        (fun σ' hnf' => Classical.byContradiction fun hne => by
          obtain ⟨hc, _⟩ := EvalOpEnv.lookup?_symVar_of_changed hop_env (fun e => hne e.symm)
          simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
          exact hnf' (state_freshSym_substSym_lit hfr_σ))
        (fun id _ _ _ => (EvalOpEnv.lookup?_eq_of_ne_sym hop_env (identToHLLC_ne_symVar id)).symm)
        (fun A _ => (EvalOpEnv.lookup?_eq_of_ne_sym hop_env
          (fun σ' => (symVar_ne_backVar σ' A.absId).symm)).symm))
      iexact Hown'
    ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω'.substSym σ (.lit (.bool b))) ρ $$ [Hown_ρ]
    · unfold OwnStateFrameAt
      iexists L, S_ctx, uMap, fracsEnv', loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool', ls_pool
      iexact Hown_ρ
    have hspec : SubstPlainSpec Ω' σ (.lit (.bool b)) :=
      SubstPlainSpec.of_freshSym hfr_σ rfl rfl (by simp [Val.countSym])
        (fun _ => ⟨by simp [Val.countSym], fun h => by simp [Val.countSym] at h⟩)
    have hpwf' := (EvalOp.preserves_partialWF hwf.wf hcond).1
    obtain ⟨hu', hclean', _⟩ :=
      EvalOp.preserves_loanShr hcond hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
    obtain ⟨henv_bor', hshr_bor', _, _⟩ :=
      EvalOp.preserves_borrowsHaveLoan hcond hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
    obtain ⟨hpwf_s, hu_s, hclean_s, habs_s, _⟩ := State.substSym_wf hpwf' hu' hclean' hspec
    obtain ⟨henv_bor_s, hshr_bor_s⟩ :=
      State.substSym_preserves_borrowsHaveLoan (σ := σ) (w := .lit (.bool b)) hu' henv_bor' hshr_bor' rfl
    icases (ReorgWF.of_frame_and_abs hpwf_s hu_s hclean_s (Or.inr henv_bor_s) hshr_bor_s
      (fun σ' τ' ⟨A, hA, w, hw, hct⟩ => by
        rw [habs_s, EvalOp.abs_eq hcond] at hA
        exact hwf.symWT σ' τ' (Or.inr ⟨A, hA, w, hw, hct⟩))
      (by rw [habs_s, EvalOp.abs_eq hcond]; exact hwf.noNestedRef.2)) $$ Hfr' with ⟨%hwf', Hfr'⟩
    rw [show (if b = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
      ofSymbolicStmt (if b = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
    irevert Hwp; rw [hwp_ite e₀ e₁ Ψ]; iintro Hwp
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hvf : Val.lit (Lit.bool false) = Val.false := rfl
      irevert Hfr'; unfold OwnStateFrameAt; rw [hvf]; iintro Hfr'
      ihave Hp₁ : ⌜(∀ k ∈ K₁, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧
          ReorgWF (Ω'.substSym σ Val.false) ρ⌝ $$ []
      · ipureintro; exact ⟨fun k hk => hnoTmp k (List.mem_append_right K₀ hk), by rw [← hvf]; exact hwf'⟩
      ihave Hw := Hih₁ $$ HAll %ρ %Ψ Hp₁ Hfr' Hwp
      iapply wp_wand $$ Hw
      iintro %w Hbr; iapply (BranchPost.mono_append_right heval₀.length_eq); iexact Hbr
    · simp only [↓reduceIte]
      have hvt : Val.lit (Lit.bool true) = Val.true := rfl
      irevert Hfr'; unfold OwnStateFrameAt; rw [hvt]; iintro Hfr'
      ihave Hp₀ : ⌜(∀ k ∈ K₀, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧
          ReorgWF (Ω'.substSym σ Val.true) ρ⌝ $$ []
      · ipureintro; exact ⟨fun k hk => hnoTmp k (List.mem_append_left K₁ hk), by rw [← hvt]; exact hwf'⟩
      ihave Hw := Hih₀ $$ HAll %ρ %Ψ Hp₀ Hfr' Hwp
      iapply wp_wand $$ Hw
      iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr
  · imod Hfalse; icases Hfalse with %hf; exact False.elim hf

private theorem stmt_val_containsSym_of_stripLoans_sym {σ : SymId} {τ : LLBCSharp.Ty} :
    ∀ (v : Val), v.stripLoans = .sym σ τ → v.containsSym σ = Bool.true
  | .loanShr _ w, h => by
    simp only [Val.stripLoans] at h
    simpa [Val.containsSym] using stmt_val_containsSym_of_stripLoans_sym w h
  | .sym σ' τ', h => by
    simp only [Val.stripLoans, Val.sym.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [Val.containsSym]
  | .lit _, h | .rawPtr _ _ _, h | .pair _ _, h | .left _ _, h | .right _ _, h | .bot _, h | .loanMut _ _, h
  | .borrowMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp [Val.stripLoans] at h

private theorem stmt_matchSum_sym_translate {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {p : Place} {v : Val} {σ : SymId} {τ : LLBCSharp.Ty} {hu : HLLC.Val}
    (hrd : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ τ)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hrf : ReadRootFacts L S ρ Ω p.rootVar)
    (hρσ : ρ.lookup? (symVar σ) = some hu) :
    ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((translatePlace Ω p).substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hu)) := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨v_root, u_root, hv_root, hroot, hρ_root, hm_root, hval⟩ := hrf
  have hnb : v.stripLoans.isBot = Bool.false := by rw [hsym]; rfl
  have hnm : ∀ ℓ τ', v.stripLoans ≠ .loanMut ℓ τ' := by rw [hsym]; intro _ _ h; cases h
  obtain ⟨u_tr, hu_tr, hm_tr, hwp⟩ := translatePlace_of_valMatches (GF := GF) E prog_hllc
    (EnvStepRel.refl Ω) (fun _ => rfl) hall huniq hall huniq (fun _ _ => rfl) hval hr hl hnb hnm
    hroot (hρ_root (ResolvePlace.root_isBot_false hr hl hnb hroot)) hm_root
  have heq := (ValMatchesLLBC.stripLoans_sym hm_tr hsym).symm.trans hρσ
  cases heq; exact hwp

private theorem wp_matchSum_tag_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {p : Place} {v : Val} (isLeft : Bool) {v' : Val}
    {τ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : ReadPlace Ω .imm p v)
    (htag : v.stripLoans = if isLeft then .left v' τ else .right v' τ)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env (if isLeft then s₀ else s₁)) @ s ; E {{ Φ }}) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (ofSymbolicPlace p) s₀ s₁)) @ s ; E {{ Φ }} := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at htag ⊢
  all_goals
    iintro Hst Hcont
    rw [LLBC.Iris.toRuntimeStmt_matchSum]
    rw [show (((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1).ite
        (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
        (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
          ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1) from rfl]
    iapply PL.Iris.wp_bind_fillItem
    iapply Iris.twp.to_wp
    rw [show (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1 =
        (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) from rfl]
    iapply PL.Iris.twp_bind_fillItem
    iapply (twp_readPlace_focus_cps hsub hrd hall huniq henv) $$ Hst
    iintro %a _ Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
    icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hinv, #Hha, Hpt, Hclose⟩ |
      ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
    all_goals rw [htag] at hm; rcases hm with ⟨w_llbc, τ', hv₀, rfl, _, rfl, _⟩
  · iapply (LLBC.Iris.twp_sum_tag_right hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply (PL.Iris.wp_ite_true (n := 1) (by decide)); imodintro
    iapply Hcont; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.twp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply (PL.Iris.wp_ite_true (n := 1) (by decide)); imodintro
    iapply Hcont; iapply Hclose $$ Hshr
  · iapply (LLBC.Iris.twp_sum_tag_left hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply PL.Iris.wp_ite_false; imodintro
    iapply Hcont; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.twp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply PL.Iris.wp_ite_false; imodintro
    iapply Hcont; iapply Hclose $$ Hshr

private theorem wp_matchSum_sym_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {p : Place} {v : Val}
    {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (τ₀.sum τ₁))
    (hfr₀ : Ω.FreshSym σ₀) (hfr₁ : Ω.FreshSym σ₁) (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁))
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      ((∀ (hv₀ : HLLC.Val),
        ⌜ρ.lookup? (symVar σ) = some (.inl hv₀) ∧ ∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((translatePlace Ω p).matchSum
                (symVar σ₀) e₀ (symVar σ₁) e₁).substMany ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (e₀.substMany (ρ.set (symVar σ₀) hv₀)) Ψ⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) (ρ.set (symVar σ₀) hv₀) -∗
        WP (LLBC.Iris.toRuntimeStmt env s₀) @ s ; E {{ Φ }}) ∧
      (∀ (hv₁ : HLLC.Val),
        ⌜ρ.lookup? (symVar σ) = some (.inr hv₁) ∧ ∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((translatePlace Ω p).matchSum
                (symVar σ₀) e₀ (symVar σ₁) e₁).substMany ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (e₁.substMany (ρ.set (symVar σ₁) hv₁)) Ψ⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) (ρ.set (symVar σ₁) hv₁) -∗
        WP (LLBC.Iris.toRuntimeStmt env s₁) @ s ; E {{ Φ }})) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (ofSymbolicPlace p) s₀ s₁)) @ s ; E {{ Φ }} := by
  have hnotfr : ¬ Ω.FreshSym σ := by
    cases hrd with | @mk h _ hl _ =>
    exact fun hfr => hfr (EnvState.containsSym_of_lookup hl (stmt_val_containsSym_of_stripLoans_sym v hsym))
  have hne₀ : σ ≠ σ₀ := fun heq => hnotfr (heq ▸ hfr₀)
  have hne₁ : σ ≠ σ₁ := fun heq => hnotfr (heq ▸ hfr₁)
  iintro Hst Hcont
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1) from rfl]
  iapply PL.Iris.wp_bind_fillItem
  iapply Iris.twp.to_wp
  rw [show (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_readPlace_focus_cps hsub hrd hall huniq henv) $$ Hst
  iintro %a %hrf Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
  ihave Hk : (∀ hv₀, ⌜ρ.lookup? (symVar σ) = some (.inl hv₀)⌝ -∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ WP (LLBC.Iris.toRuntimeStmt env s₀) @ s ; E {{ Φ }}) ∧
    (∀ hv₁, ⌜ρ.lookup? (symVar σ) = some (.inr hv₁)⌝ -∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ WP (LLBC.Iris.toRuntimeStmt env s₁) @ s ; E {{ Φ }}) $$ [Hcont]
  · isplit
    · iintro %hv₀ %hρσ Hst'
      icases Hcont with ⟨Hcont₀, -⟩
      ihave Hst_l := (OwnStateWith.substSym_sum_left hρσ hfr₀ hne₀ hsym_ty) $$ Hst'
      iapply Hcont₀ $$ %hv₀ [] Hst_l
      ipureintro; refine ⟨hρσ, fun e₀ e₁ Ψ => ?_⟩
      exact wp_substMany_matchSum_translatePlace_inl Ω p σ₀ σ₁ e₀ e₁
        (stmt_matchSum_sym_translate hrd hsym hall huniq hrf hρσ) Ψ
    · iintro %hv₁ %hρσ Hst'
      icases Hcont with ⟨-, Hcont₁⟩
      ihave Hst_r := (OwnStateWith.substSym_sum_right hρσ hfr₁ hne₁ hsym_ty) $$ Hst'
      iapply Hcont₁ $$ %hv₁ [] Hst_r
      ipureintro; refine ⟨hρσ, fun e₀ e₁ Ψ => ?_⟩
      exact wp_substMany_matchSum_translatePlace_inr Ω p σ₀ σ₁ e₀ e₁
        (stmt_matchSum_sym_translate hrd hsym hall huniq hrf hρσ) Ψ
  icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hinv, #Hha, Hpt, Hclose⟩ |
    ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
  all_goals
    rw [hsym] at hm; rcases hm with ⟨hρσ, hpt, _⟩
    rcases OwnPlainValTy.inv_sum hpt with
      ⟨u_llbc₀, τ₁_llbc, hv₀, rfl, rfl, _, _, _⟩ | ⟨u_llbc₁, τ₀_llbc, hv₁, rfl, rfl, _, _, _⟩
  · iapply (LLBC.Iris.twp_sum_tag_left hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply PL.Iris.wp_ite_false; imodintro; icases Hk with ⟨Hleft, -⟩
    iapply Hleft $$ %hv₀ %hρσ; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.twp_sum_tag_right hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply (PL.Iris.wp_ite_true (n := 1) (by decide)); imodintro; icases Hk with ⟨-, Hright⟩
    iapply Hright $$ %hv₁ %hρσ; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.twp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply PL.Iris.wp_ite_false; imodintro; icases Hk with ⟨Hleft, -⟩
    iapply Hleft $$ %hv₀ %hρσ; iapply Hclose $$ Hshr
  · iapply (LLBC.Iris.twp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply (PL.Iris.wp_ite_true (n := 1) (by decide)); imodintro; icases Hk with ⟨-, Hright⟩
    iapply Hright $$ %hv₁ %hρσ; iapply Hclose $$ Hshr

private theorem case_matchSum {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω : LLBCSharp.State} {p : Place} {s₀ s₁ s : Stmt} {v : Val}
    {S : List (Outcome × LLBCSharp.State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.matchSum p s₀ s₁) S K e := by
  obtain ⟨isLeft, v', τ, htag, hs⟩ : ∃ (isLeft : Bool) (v' : Val) (τ : LLBCSharp.Ty),
      v.stripLoans = (if isLeft then .left v' τ else .right v' τ) ∧ s = if isLeft then s₀ else s₁ := by
    rcases hbranch with ⟨v', τ₁, h1, h2⟩ | ⟨v', τ₀, h1, h2⟩
    · exact ⟨true, v', τ₁, h1, h2⟩
    · exact ⟨false, v', τ₀, h1, h2⟩
  subst hs
  istart
  iintro Hih
  irevert Hih; unfold StmtGoal
  iintro Hih #HAll %ρ %Ψ ⟨%hnoTmp, %hwf⟩ Hfr Hwp
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply (wp_matchSum_tag_sound isLeft hsub hread htag hwf.wf.allUniqueAbs hwf.uniqueLoanShr henv) $$ Hown
  iintro Hown'
  rw [show (if isLeft = true then ofSymbolicStmt s₀ else ofSymbolicStmt s₁) =
    ofSymbolicStmt (if isLeft = true then s₀ else s₁) from (apply_ite ofSymbolicStmt _ _ _).symm]
  ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L, S_ctx, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool
    iexact Hown'
  irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
  ihave Hp : ⌜(∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧ ReorgWF Ω ρ⌝ $$ []
  · ipureintro; exact ⟨hnoTmp, hwf⟩
  ihave Hres_wp := Hih $$ HAll %ρ %Ψ Hp Hfr' Hwp
  iexact Hres_wp

private theorem case_matchSymbolic {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω : LLBCSharp.State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : LLBCSharp.Ty}
    {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × LLBCSharp.State)} {K₀ K₁ : List HLLC.Expr}
    {e₀ e₁ : HLLC.Expr}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ e₀) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext
        (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) s₀ S₀ K₀ e₀ -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext
        (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) s₁ S₁ K₁ e₁ -∗
      StmtGoal (st := st) (E := E) prog prog_hllc env bMap qTargets L_ext S_ext
        Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        ((translatePlace Ω p).matchSum (symVar σ₀) e₀ (symVar σ₁) e₁) := by
  have hnf : ¬ Ω.FreshSym σ := by
    cases hread with | @mk h _ hl _ =>
    exact fun hfr => hfr (EnvState.containsSym_of_lookup hl (stmt_val_containsSym_of_stripLoans_sym v hsym))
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
  iintro Hih₀ Hih₁ #HAll %ρ %Ψ ⟨%hnoTmp, %hwf⟩ Hfr Hwp
  have hsym_ty := stateHasSymTy_of_readPlace_sym hwf.wf hread hsym
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply (wp_matchSum_sym_sound hsub hread hsym hfresh₀ hfresh₁ hsym_ty hwf.wf.allUniqueAbs
    hwf.uniqueLoanShr henv) $$ Hown
  isplit
  · iintro %hv₀ ⟨%hρσ, %hwp_eq⟩ Hown'
    let ρ₀ := ρ.set (symVar σ₀) hv₀
    ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext
        (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) ρ₀ $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L, S_ctx, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool; iexact Hown'
    obtain ⟨hpwf, hu, hclean, hnr, _⟩ := State.substSym_wf_gen (w := (Val.sym σ₀ τ₀).left τ₁)
      hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hsym_ty rfl (by simp [Val.sizeof, Val.ty, Ty.sizeof])
      (by simp [Val.countSym, beq_false_of_ne hne₀.symm]) (hle_w σ₀ τ₀ τ₁ _ hfresh₀ (.inl rfl))
    obtain ⟨henv_bor, hshr_bor⟩ := State.substSym_preserves_borrowsHaveLoan
      (σ := σ) (w := (Val.sym σ₀ τ₀).left τ₁) hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan rfl
    icases (ReorgWF.of_frame_and_abs hpwf hu hclean (Or.inr henv_bor) hshr_bor
      (absSymWT_substSym_left hwf hρσ hfresh₀ hsym_ty) (hnr hwf.noNestedRef.2)) $$ Hfr' with ⟨%hwf₀, Hfr'⟩
    irevert Hwp; rw [hwp_eq e₀ e₁ Ψ]; iintro Hwp
    irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
    ihave Hp₀ : ⌜(∀ k ∈ K₀, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧
        ReorgWF (Ω.substSym σ ((Val.sym σ₀ τ₀).left τ₁)) ρ₀⌝ $$ []
    · ipureintro; exact ⟨fun k hk => hnoTmp k (List.mem_append_left K₁ hk), hwf₀⟩
    ihave Hw := Hih₀ $$ HAll %ρ₀ %Ψ Hp₀ Hfr' Hwp
    iapply wp_wand $$ Hw
    iintro %w Hbr; iapply BranchPost.mono_append_left; iexact Hbr
  · iintro %hv₁ ⟨%hρσ, %hwp_eq⟩ Hown'
    let ρ₁ := ρ.set (symVar σ₁) hv₁
    ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext
        (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) ρ₁ $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L, S_ctx, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool; iexact Hown'
    obtain ⟨hpwf, hu, hclean, hnr, _⟩ := State.substSym_wf_gen (w := (Val.sym σ₁ τ₁).right τ₀)
      hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hsym_ty rfl (by simp [Val.sizeof, Val.ty, Ty.sizeof])
      (by simp [Val.countSym, beq_false_of_ne hne₁.symm]) (hle_w σ₁ τ₁ τ₀ _ hfresh₁ (.inr rfl))
    obtain ⟨henv_bor, hshr_bor⟩ := State.substSym_preserves_borrowsHaveLoan
      (σ := σ) (w := (Val.sym σ₁ τ₁).right τ₀) hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan rfl
    icases (ReorgWF.of_frame_and_abs hpwf hu hclean (Or.inr henv_bor) hshr_bor
      (absSymWT_substSym_right hwf hρσ hfresh₁ hsym_ty) (hnr hwf.noNestedRef.2)) $$ Hfr' with ⟨%hwf₁, Hfr'⟩
    irevert Hwp; rw [hwp_eq e₀ e₁ Ψ]; iintro Hwp
    irevert Hfr'; unfold OwnStateFrameAt; iintro Hfr'
    ihave Hp₁ : ⌜(∀ k ∈ K₁, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧
        ReorgWF (Ω.substSym σ ((Val.sym σ₁ τ₁).right τ₀)) ρ₁⌝ $$ []
    · ipureintro; exact ⟨fun k hk => hnoTmp k (List.mem_append_right K₀ hk), hwf₁⟩
    ihave Hw := Hih₁ $$ HAll %ρ₁ %Ψ Hp₁ Hfr' Hwp
    iapply wp_wand $$ Hw
    iintro %w Hbr; iapply (BranchPost.mono_append_right heval₀.length_eq); iexact Hbr

private theorem case_output {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω : LLBCSharp.State} {p : Place} {v v' : Val} {k : HLLC.Expr}
    (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext
        Ω (.output p) [(.unit, Ω)] [k] k := by
  istart; unfold StmtGoal
  iintro #HAll %ρ %Ψ ⟨%hnoTmp, %hwf⟩ Hfr Hwp
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
  dsimp only [ofSymbolicStmt]
  iapply Iris.twp.to_wp
  iapply (stmt_output_sound hsub hread hcopy hwf.wf.allUniqueAbs hwf.uniqueLoanShr henv) $$ Hown
  iintro Hown'
  ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L, S_ctx, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool; iexact Hown'
  unfold BranchPost; iright; iexists 0, (by simp), (by simp), ρ
  simp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, by simp, hwf⟩
  isplitl [Hfr']; · iexact Hfr'
  iexact Hwp

private theorem case_assign {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω Ω' Ω'' : LLBCSharp.State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val}
    {u : Unnamed} {k : HLLC.Expr} {tmpIdx : Nat}
    (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p) (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω'.update h v = some Ω'') (hfresh : Ω''.get? (.unnamed u) = none)
    (hsize_p : v_p.sizeof = p.ty.sizeof) (hsize_v : v.sizeof = p.ty.sizeof) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω (.assign p rv)
        [(.unit, Ω''.set (.unnamed u) v_p)] [k] (applyAssignHLLC Ω p rv v v_p u k tmpIdx) := by
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have habs_fin_eq : (Ω''.set (.unnamed u) v_p).abs = Ω'.abs := by
    rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd]
  have hnone' : Ω' (.unnamed u) = none := State.update_get?_none_of_none hupd hfresh
  have habs_facts := assign_abs_facts (v_p := v_p) (u := u) hrv hres hupd
  istart; unfold StmtGoal
  iintro #HAll %ρ %Ψ ⟨%hnoTmp, %hwf⟩ Hfr Hwp
  obtain ⟨hu', _⟩ := EvalRval.preserves_loanShr hrv hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hpwf_fin, hu_fin, hclean_fin⟩ :=
    assign_wf_gen hwf.wf hwf.uniqueLoanShr hwf.loanShrClean hrv hres hlook hupd hfresh
  obtain ⟨henv_bor', hshr_bor', _, hv_bor⟩ :=
    EvalRval.preserves_borrowsHaveLoan hrv hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  obtain ⟨henv_bor_fin, hshr_bor_fin⟩ :=
    assign_write_borrowsHaveLoan hu' henv_bor' hshr_bor' hlook hupd hfresh hnotAbs hv_bor
  icases OwnStateFrameAt.extract_rhoWF_or_fupd_false hwf $$ Hfr with (⟨%hrho, Hfr⟩ | Hfalse)
  · obtain ⟨ρ', hrv_env⟩ := EvalRval.exists_env (S₀ := { Ω := Ω, ρ := ρ }) hrv hrho
    simp only [EnvState.stepTo] at hrv_env
    irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
    icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
    icases OwnStateWith.keep_pure_dom $$ Hown with ⟨Hown, %hq_bor, _⟩
    dsimp only [ofSymbolicStmt]
    iapply Iris.wp_fupd
    iapply Iris.twp.to_wp
    iapply (stmt_assign_sound hsub hrv_env hres hlook hoverwrite hupd hfresh hsize_p hsize_v
      hrho henv hu' (fun hL_ext_dom0 Φ' => by
        iintro Hint HΦ'
        ihave Hst := OwnIntermWith.to_state hL_ext_dom0 $$ Hint
        icases OwnStateWith.absAddrAgree $$ Hst with ⟨Habs, Hst⟩
        ihave Hint := OwnStateWith.to_interm $$ Hst
        iapply (evalRval_sound hsub hrv_env hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
          hwf.sharedLoansBorrowsHaveLoan hrho henv hq_bor
          (fun id w ℓ' hid hc => Or.inr (hwf.envBorrowsHaveLoan id w ℓ' hid hc)) hL_ext_dom0) $$ Habs Hint HΦ')
      tmpIdx) $$ Hown
    iintro %L' %S' %uMap' %fracsEnv' %loanFracsEnv' %fracsAbsReq' %fracsAbsOut' %f_pool' %ls_pool' %ρ_final
      ⟨%_, %hrho_fin, %heq_wp⟩ Hown'
    ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω''.set (.unnamed u) v_p) ρ_final $$ [Hown']
    · unfold OwnStateFrameAt
      iexists L', S', uMap', fracsEnv', loanFracsEnv', fracsAbsReq', fracsAbsOut', f_pool', ls_pool'; iexact Hown'
    ihave Hrec := applyAssignHLLC_recover_abs_symWT habs_facts.1
      (fun σ τ hex => hwf.symWT σ τ (Or.inr hex))
      (fun σ habs => evalRval_abs_disjoint_sym hwf.wf hrv hnone' (by rwa [← habs_fin_eq]))
      hrho_fin heq_wp
    imod Hrec with %habs_sym
    icases (ReorgWF.of_frame_and_abs hpwf_fin hu_fin hclean_fin (Or.inr henv_bor_fin) hshr_bor_fin
      habs_sym (habs_facts.2 hwf.noNestedRef.2)) $$ Hfr' with ⟨%hwf_fin, Hfr'⟩
    imodintro
    unfold BranchPost; iright; iexists 0, (by simp), (by simp), ρ_final
    simp only [List.getElem_cons_zero]
    isplitl []; · ipureintro; exact ⟨rfl, by simp, hwf_fin⟩
    isplitl [Hfr']; · iexact Hfr'
    irevert Hwp; rw [heq_wp k Ψ]; iintro Hwp; iexact Hwp
  · imod Hfalse; icases Hfalse with %hf; exact False.elim hf

private theorem OwnIdEntry.extract_bound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} (id : Ident) (v : Val) (hbot : v.isBot = Bool.false) :
    OwnIdEntry (hlc := hlc) (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      ⌜∃ hv, ρ.lookup? (identToHLLC id) = some hv⌝ ∗
      OwnIdEntry L S ρ uMap bMap fracs loanFracs id v := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨%h1, %h2, %hρ⟩, Hloc, Hvf⟩
  isplitl []
  · ipureintro; exact ⟨hv, hρ hbot⟩
  · iapply (OwnIdEntry_equiv id v).mpr
    iexists v_llbc, hv
    isplitl []
    · ipureintro; exact ⟨h1, h2, hρ⟩
    · iframe Hloc Hvf

private theorem OwnStateFrameAt.extract_env_bounds {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} (l : List (Ident × Val))
    (hl : ∀ p ∈ l, Ω.get? p.1 = some p.2) :
    OwnStateFrameAt (hlc := hlc) (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      ⌜∀ p ∈ l, p.2.isBot = Bool.false → ∃ hv, ρ.lookup? (identToHLLC p.1) = some hv⌝ ∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ := by
  induction l with
  | nil =>
    iintro Hfr
    isplitl []
    · ipureintro; intro _ hx; cases hx
    · iexact Hfr
  | cons hd tl ih =>
    iintro Hfr
    have hhd := hl hd (by simp)
    have htl : ∀ p ∈ tl, Ω.get? p.1 = some p.2 := fun p hp => hl p (by simp [hp])
    icases (ih htl) $$ Hfr with ⟨%htl_b, Hfr⟩
    by_cases hbot : hd.2.isBot = Bool.false
    · irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
      icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
      icases OwnStateWith.focus_id hhd $$ Hown with ⟨Hid, Hclose⟩
      icases OwnIdEntry.extract_bound hd.1 hd.2 hbot $$ Hid with ⟨%hhd_b, Hid⟩
      ihave Hown' := Hclose $$ Hid
      isplitl []
      · ipureintro; intro p hp hpb
        rcases List.mem_cons.mp hp with rfl | hpm
        · exact hhd_b
        · exact htl_b p hpm hpb
      · iexists L, S_ctx, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool; iexact Hown'
    · isplitl []
      · ipureintro; intro p hp hpb
        rcases List.mem_cons.mp hp with rfl | hpm
        · exact absurd hpb hbot
        · exact htl_b p hpm hpb
      · iexact Hfr

private theorem mem_loopAccVars_of_id {Ω : LLBCSharp.State} {id : Ident} {v : Val}
    (hget : Ω.get? id = some v) (hbot : v.isBot = Bool.false) :
    identToHLLC id ∈ Ω.loopAccVars := by
  simp only [State.loopAccVars, List.mem_append, List.mem_filterMap]
  left; left; refine ⟨(id, v), ?_, ?_⟩
  · exact Iris.Std.LawfulFiniteMap.toList_get.mpr hget
  · simp [hbot]

private theorem mem_loopAccVars_of_sym {Ω : LLBCSharp.State} {σ : SymId}
    (hnf : ¬ Ω.FreshSym σ) : symVar σ ∈ Ω.loopAccVars := by
  simp only [State.loopAccVars, List.mem_append, List.mem_map]
  left; right; refine ⟨σ, ?_, rfl⟩
  exact (State.containsSym_iff_mem_allSyms).mp (Classical.byContradiction fun h => hnf h)

private theorem mem_loopAccVars_of_abs {Ω : LLBCSharp.State} {A : RegionAbs}
    (hA : A ∈ Ω.abs) : backVar A.absId ∈ Ω.loopAccVars := by
  simp only [State.loopAccVars, List.mem_append, List.mem_map]
  right; exact ⟨A, hA, rfl⟩

private theorem loopAccVars_lookup_of_frame {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} (hwf : ReorgWF Ω ρ) :
    OwnStateFrameAt (hlc := hlc) (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ ⊢
      (∃ vs, ⌜vs.length = Ω.loopAccVars.length ∧
          List.Forall₂ (fun x hv => ρ.lookup? x = some hv) Ω.loopAccVars vs⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ) ∨ |={E}=> False := by
  iintro Hfr
  icases OwnStateFrameAt.extract_rhoWF_or_fupd_false hwf $$ Hfr with (⟨%hrho, Hfr⟩ | Hfalse)
  · icases (OwnStateFrameAt.extract_env_bounds (Iris.Std.FiniteMap.toList Ω.env)
        (fun p hp => Iris.Std.LawfulFiniteMap.toList_get.mp hp)) $$ Hfr with ⟨%henv_b, Hfr⟩
    have hex : ∀ x ∈ Ω.loopAccVars, ∃ hv, ρ.lookup? x = some hv := by
      intro x hx
      simp only [State.loopAccVars, List.mem_append, List.mem_filterMap, List.mem_map] at hx
      rcases hx with (⟨⟨id, v⟩, hmem, hcond⟩ | ⟨σ, hσ, rfl⟩) | ⟨A, hA, rfl⟩
      · cases hbot : v.isBot with
        | true => simp [hbot] at hcond
        | false => simp [hbot] at hcond; subst hcond; exact henv_b (id, v) hmem hbot
      · have hc : Ω.containsSym σ := (State.containsSym_iff_mem_allSyms).mpr hσ
        exact hrho.sym_bound σ (fun h => h hc)
      · obtain ⟨px, body, hlk⟩ := hrho.abs_bound A hA
        exact ⟨.lam px body, hlk⟩
    have hfor_aux : ∀ xs : List LLBC.Var,
        (∀ x ∈ xs, ∃ hv, ρ.lookup? x = some hv) →
        ∃ vs : List HLLC.Val, vs.length = xs.length ∧
          List.Forall₂ (fun x hv => ρ.lookup? x = some hv) xs vs := by
      intro xs hxs
      induction xs with
      | nil => exact ⟨[], rfl, .nil⟩
      | cons x xs ih =>
        obtain ⟨hv, hlk⟩ := hxs x (by simp)
        obtain ⟨vs, hlen, hfa⟩ := ih fun y hy => hxs y (by simp [hy])
        exact ⟨hv :: vs, by simp [hlen], .cons hlk hfa⟩
    have hfor : ∃ vs, vs.length = Ω.loopAccVars.length ∧
        List.Forall₂ (fun x hv => ρ.lookup? x = some hv) Ω.loopAccVars vs :=
      hfor_aux Ω.loopAccVars hex
    obtain ⟨vs, hlen, hfa⟩ := hfor
    ileft; iexists vs
    isplitl []
    · ipureintro; exact ⟨hlen, hfa⟩
    · iexact Hfr
  · iright; iexact Hfalse

private theorem noTmpVars_setList {ρ : HLLCEnv} {bs : List (LLBC.Var × HLLC.Val)}
    (hno : ρ.NoTmpVars) (hbs : ∀ p ∈ bs, ∀ idx, p.1 ≠ tmpVar idx) :
    (setList ρ bs).NoTmpVars := by
  induction bs generalizing ρ with
  | nil => exact hno
  | cons p tl ih =>
    apply ih
    · intro idx; rw [HLLCEnv.lookup?_set, ite_eq_right (hbs p (by simp) idx).symm]; exact hno idx
    · intro q hq; exact hbs q (by simp [hq])

private theorem lookup?_setList_zip_forall₂ {xs : List LLBC.Var} {vs : List HLLC.Val}
    {ρ₀ ρ₁ : HLLCEnv} (hfa : List.Forall₂ (fun x hv => ρ₁.lookup? x = some hv) xs vs) :
    ∀ x ∈ xs, (setList ρ₀ (xs.zip vs)).lookup? x = ρ₁.lookup? x := by
  induction hfa generalizing ρ₀ with
  | nil => intro _ hx; cases hx
  | cons hlk hrest ih =>
    rename_i x₀ v₀ xs' vs'
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxm
    · by_cases hmem : x ∈ xs'
      · exact ih _ hmem
      · rw [List.zip_cons_cons, setList_cons, lookup?_setList_of_not_mem]
        · rw [HLLCEnv.lookup?_set, ite_eq_left rfl, hlk]
        · intro hm
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          exact hmem (List.of_mem_zip hp).1
    · rw [List.zip_cons_cons, setList_cons]; exact ih _ hxm

private theorem setList_loopAccVars_congr_frame {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ_cur ρ_base : HLLCEnv} {vs : List HLLC.Val}
    (hwf_cur : ReorgWF Ω ρ_cur) (hno_base : ρ_base.NoTmpVars)
    (hfa : List.Forall₂ (fun x hv => ρ_cur.lookup? x = some hv) Ω.loopAccVars vs) :
    OwnStateFrameAt (hlc := hlc) (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω ρ_cur ⊢
      ⌜ReorgWF Ω (setList ρ_base (Ω.loopAccVars.zip vs))⌝ ∗
      OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω (setList ρ_base (Ω.loopAccVars.zip vs)) := by
  let ρ_step := setList ρ_base (Ω.loopAccVars.zip vs)
  have hno_step : ρ_step.NoTmpVars := noTmpVars_setList hno_base fun p hp =>
    ne_tmpVar_of_loopAccVars (List.of_mem_zip hp).1
  have hagree : ∀ x ∈ Ω.loopAccVars, ρ_step.lookup? x = ρ_cur.lookup? x :=
    lookup?_setList_zip_forall₂ hfa
  have hsym_eq : ∀ σ, ¬ Ω.FreshSym σ → ρ_step.lookup? (symVar σ) = ρ_cur.lookup? (symVar σ) :=
    fun σ hnf => hagree (symVar σ) (mem_loopAccVars_of_sym hnf)
  have hid_eq : ∀ id v, Ω.get? id = some v → v.isBot = Bool.false →
      ρ_step.lookup? (identToHLLC id) = ρ_cur.lookup? (identToHLLC id) :=
    fun id v hg hb => hagree (identToHLLC id) (mem_loopAccVars_of_id hg hb)
  have hback_eq : ∀ A ∈ Ω.abs, ρ_step.lookup? (backVar A.absId) = ρ_cur.lookup? (backVar A.absId) :=
    fun A hA => hagree (backVar A.absId) (mem_loopAccVars_of_abs hA)
  iintro Hfr
  irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
  icases Hfr with ⟨%L, %S_ctx, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown⟩
  ihave Hown' := OwnStateWith.congr_env hno_step hsym_eq hid_eq hback_eq $$ Hown
  ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω ρ_step $$ [Hown']
  · unfold OwnStateFrameAt
    iexists L, S_ctx, uMap, fracsEnv, loanFracsEnv, fracsAbsReq, fracsAbsOut, f_pool, ls_pool; iexact Hown'
  icases (ReorgWF.of_frame_and_abs hwf_cur.wf hwf_cur.uniqueLoanShr hwf_cur.loanShrClean
    (Or.inr hwf_cur.envBorrowsHaveLoan) hwf_cur.sharedLoansBorrowsHaveLoan
    (fun σ τ ⟨A, hA, w, hw, hct⟩ => by
      have hnf : ¬ Ω.FreshSym σ := fun hfr =>
        hfr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, valContainsSym_of_valContainsSymWithTy hct⟩⟩)
      rw [hsym_eq σ hnf]; exact hwf_cur.symWT σ τ (Or.inr ⟨A, hA, w, hw, hct⟩))
    hwf_cur.noNestedRef.2) $$ Hfr' with ⟨%hwf_s, Hfr'⟩
  isplitl []
  · ipureintro; exact hwf_s
  · irevert Hfr'; unfold OwnStateFrameAt; dsimp only [ρ_step]; iintro Hfr'; iexact Hfr'

private theorem wp_loopFixpoint_enter {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {accVars : List LLBC.Var} {exitVarsList : List (List LLBC.Var)}
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr} {ρ_inv : HLLCEnv}
    {vs₀ : List HLLC.Val} (hfa₀ : List.Forall₂ (fun x hv => ρ_inv.lookup? x = some hv) accVars vs₀)
    (Ψ : HLLC.Iris.Post GF) :
    let k_exit := matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0
    let eb_loop := (letTuple accVars (.var (tmpVar 0)) e_body 1).substMany (ρ_inv.erase (tmpVar 0))
    let Ψ_exit := HLLC.Iris.bindVal Ψ fun v_exit =>
      HLLC.Iris.wpM E prog_hllc (k_exit.substMany (ρ_inv.set (tmpVar 99) v_exit)) Ψ
    HLLC.Iris.wpM E prog_hllc ((buildLoopExpr accVars exitVarsList e_body K_exit).substMany ρ_inv) Ψ =
      iprop(|={E}=> HLLC.Iris.wpM E prog_hllc (.loop (.val (mkTupleVal vs₀)) (tmpVar 0) eb_loop) Ψ_exit) := by
  intro k_exit eb_loop Ψ_exit
  unfold buildLoopExpr
  dsimp only [HLLC.Iris.wpM]
  rw [wp_substMany_letIn_bind, substMany_loop,
    HLLC.Iris.wpWith_bind_ctx_eq (fun e => HLLC.Expr.loop e (tmpVar 0) eb_loop),
    wp_accTupleExpr_substMany hfa₀, HLLC.Iris.bindVal_val]

private theorem wp_loopFixpoint_step {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {accVars : List LLBC.Var} {e_body : HLLC.Expr} {ρ_inv : HLLCEnv}
    {vs : List HLLC.Val} (hlen : vs.length = accVars.length)
    (he_body : ∀ idx, e_body.hasVar (tmpVar idx) = Bool.false)
    (hacc_vars : ∀ x ∈ accVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx)
    (Ψ_exit : HLLC.Iris.Post GF) :
    let eb_loop := (letTuple accVars (.var (tmpVar 0)) e_body 1).substMany (ρ_inv.erase (tmpVar 0))
    HLLC.Iris.wpM E prog_hllc (.loop (.val (mkTupleVal vs)) (tmpVar 0) eb_loop) Ψ_exit =
      HLLC.Iris.wpM E prog_hllc (e_body.substMany (setList ρ_inv (accVars.zip vs)))
        (HLLC.Iris.bindVal Ψ_exit fun v_step =>
          match v_step with
          | .inr v_out => iprop(|={E}=> Ψ_exit (.val v_out))
          | .inl v_next => HLLC.Iris.wpM E prog_hllc (.loop (.val v_next) (tmpVar 0) eb_loop) Ψ_exit
          | _ => iprop(|={E}=> False)) := by
  intro eb_loop
  dsimp only [HLLC.Iris.wpM]; rw [HLLC.Iris.wpWith_loop_val]
  dsimp only [eb_loop]
  rw [subst_substMany_erase, wp_substMany_letTuple_bind,
    substMany_var_of_lookup?_some (hv := mkTupleVal vs) (by simp),
    HLLC.Iris.wpWith_val, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith,
    wp_substMany_letTuple_val hlen.symm hacc_vars (fun j _ => he_body j)]
  congr 1
  refine substMany_congr_lookup fun y hy => lookup?_setList_congr ?_
  have h0 : y ≠ tmpVar 0 := fun h => by subst h; rw [he_body 0] at hy; cases hy
  simp [HLLCEnv.lookup?_set, h0]

private theorem loopFixpoint_exit_step {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_exit : List (Outcome × LLBCSharp.State)} {K_exit : List HLLC.Expr}
    (hlen_exit : S_exit.length = K_exit.length)
    (hK_exit : ∀ k ∈ K_exit, ∀ idx, k.hasVar (tmpVar idx) = Bool.false)
    {ρ_inv : HLLCEnv} (hno_inv : ρ_inv.NoTmpVars)
    {j : Nat} (hj : j < S_exit.length) {ρ' : HLLCEnv} (hwf' : ReorgWF (S_exit[j]'hj).2 ρ')
    (Ψ Ψ_exit_inner : HLLC.Iris.Post GF)
    (hΨ_exit : Ψ_exit_inner = HLLC.Iris.bindVal Ψ fun v_exit =>
      HLLC.Iris.wpM E prog_hllc
        ((matchExit (.var (tmpVar 99)) (bindExitVars (S_exit.map fun p => p.2.loopAccVars) K_exit 0) 0).substMany
          (ρ_inv.set (tmpVar 99) v_exit)) Ψ)
    (Φ_step : HLLC.Iris.Post GF)
    (hΦ_inr : ∀ v_out, Φ_step (.val (.inr v_out)) = iprop(|={E}=> Ψ_exit_inner (.val v_out))) :
    OwnStateFrameAt (hlc := hlc) (GF := GF) E prog_hllc bMap qTargets L_ext S_ext (S_exit[j]'hj).2 ρ' -∗
      HLLC.Iris.wpM E prog_hllc
        ((HLLC.Expr.inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]'hj).2.loopAccVars))).substMany ρ')
        Φ_step ={E}=∗
      ∃ ρ_exit, ⌜ReorgWF (S_exit[j]'hj).2 ρ_exit⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (S_exit[j]'hj).2 ρ_exit ∗
        HLLC.Iris.wpM E prog_hllc ((K_exit[j]'(by omega)).substMany ρ_exit) Ψ := by
  iintro Hfr' Hwp'
  icases loopAccVars_lookup_of_frame hwf' $$ Hfr' with (⟨%vs_e, ⟨%hlen_e, %hfa_e⟩, Hfr'⟩ | Hfalse)
  · have hjK : j < K_exit.length := by omega
    have hwp_eq : HLLC.Iris.wpM E prog_hllc
        ((HLLC.Expr.inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]'hj).2.loopAccVars))).substMany ρ')
        Φ_step =
        iprop(|={E}=> HLLC.Iris.wpM E prog_hllc ((K_exit[j]'hjK).substMany
          (setList ρ_inv ((S_exit[j]'hj).2.loopAccVars.zip vs_e))) Ψ) := by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_inr, HLLC.Iris.wpWith_inr, substMany_sumInj, wp_sumInj, wp_accTupleExpr_substMany hfa_e]
      simp only [HLLC.Iris.bindVal_val, HLLC.Iris.fupd_idem_eq, hΦ_inr]
      subst hΨ_exit
      simp only [HLLC.Iris.bindVal_val]
      have heq_inj : valInj j S_exit.length (mkTupleVal vs_e) = valInj j K_exit.length (mkTupleVal vs_e) := by
        rw [hlen_exit]
      congr 1
      change HLLC.Iris.wpM E prog_hllc
        ((matchExit (.var (exitScrutVar 0)) (bindExitVars (S_exit.map fun p => p.2.loopAccVars) K_exit 0) 0).substMany
          (ρ_inv.set (tmpVar 99) (valInj j S_exit.length (mkTupleVal vs_e)))) Ψ = _
      dsimp only [HLLC.Iris.wpM]
      rw [wp_substMany_matchExit_bindExitVars_valInj K_exit (S_exit.map fun p => p.2.loopAccVars) 0 j hjK
        (by simp [hlen_exit]) _ vs_e (by simp [exitScrutVar, heq_inj])
        (by simpa using hlen_e.symm)
        (fun x hx idx _ => by simp only [List.getElem_map] at hx; exact ne_tmpVar_of_loopAccVars hx idx)
        (fun idx _ => hK_exit _ (List.getElem_mem hjK) idx)]
      simp only [List.getElem_map]
      congr 1
      refine substMany_congr_lookup fun y hy => lookup?_setList_congr ?_
      have hne : y ≠ tmpVar 99 := fun h => by
        subst h; rw [hK_exit _ (List.getElem_mem hjK) 99] at hy; cases hy
      simp [hne]
    irevert Hwp'; rw [hwp_eq]; iintro Hwp'
    imod Hwp'
    icases setList_loopAccVars_congr_frame hwf' hno_inv hfa_e $$ Hfr' with ⟨%hwf_e, Hfr_e⟩
    imodintro; iexists (setList ρ_inv ((S_exit[j]'hj).2.loopAccVars.zip vs_e))
    isplitl []; · ipureintro; exact hwf_e
    · iframe Hfr_e Hwp'
  · imod Hfalse; iexfalso; iexact Hfalse

private theorem loopFixpoint_cont_step {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_s Ω_inv : LLBCSharp.State} {ρ' : HLLCEnv} {k_body eb_loop : HLLC.Expr}
    (hrel : StateRelHLLC Ω_s Ω_inv (.inl (accTupleExpr Ω_inv.loopAccVars)) k_body)
    (hwf' : ReorgWF Ω_s ρ') (Ψ_exit Φ_step : HLLC.Iris.Post GF)
    (hΦ_inl : ∀ v_next, Φ_step (.val (.inl v_next)) =
      HLLC.Iris.wpM E prog_hllc (.loop (.val v_next) (tmpVar 0) eb_loop) Ψ_exit) :
    OwnStateFrameAt (hlc := hlc) (GF := GF) E prog_hllc bMap qTargets L_ext S_ext Ω_s ρ' -∗
      HLLC.Iris.wpM E prog_hllc (k_body.substMany ρ') Φ_step ={E}=∗
      ∃ (vs' : List HLLC.Val) (ρ'' : HLLCEnv),
        ⌜vs'.length = Ω_inv.loopAccVars.length ∧
          List.Forall₂ (fun x hv => ρ''.lookup? x = some hv) Ω_inv.loopAccVars vs' ∧
          ReorgWF Ω_inv ρ''⌝ ∗
        OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_inv ρ'' ∗
        HLLC.Iris.wpM E prog_hllc (.loop (.val (mkTupleVal vs')) (tmpVar 0) eb_loop) Ψ_exit := by
  iintro Hfr' Hwp'
  imod (stateRelHLLC_sound hsub hrel hwf'
    (fun j => by simp [HLLC.Expr.hasVar, hasVar_tmpVar_accTupleExpr_loopAccVars])) $$ Hfr' Hwp'
    with ⟨%ρ'', %hwf'', Hfr'', Hwp''⟩
  icases loopAccVars_lookup_of_frame hwf'' $$ Hfr'' with (⟨%vs', ⟨%hlen', %hfa'⟩, Hfr''⟩ | Hfalse)
  · have hwp_eq : HLLC.Iris.wpM E prog_hllc ((HLLC.Expr.inl (accTupleExpr Ω_inv.loopAccVars)).substMany ρ'') Φ_step =
        iprop(|={E}=> HLLC.Iris.wpM E prog_hllc (.loop (.val (mkTupleVal vs')) (tmpVar 0) eb_loop) Ψ_exit) := by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_inl, HLLC.Iris.wpWith_inl, wp_accTupleExpr_substMany hfa']
      simp only [HLLC.Iris.bindVal_val, HLLC.Iris.fupd_idem_eq, hΦ_inl]
    irevert Hwp''; rw [hwp_eq]; iintro Hwp''
    imod Hwp''
    imodintro; iexists vs', ρ''
    isplitl []; · ipureintro; exact ⟨hlen', hfa', hwf''⟩
    · iframe Hfr'' Hwp''
  · imod Hfalse; iexfalso; iexact Hfalse

private theorem case_loopFixpoint {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_inv : LLBCSharp.State} {s : Stmt} {S_body S_exit S : List (Outcome × LLBCSharp.State)}
    {K_body K_exit K : List HLLC.Expr} {e_body e_loop : HLLC.Expr}
    (hinit : StateRelHLLC Ω₀ Ω_inv
      (buildLoopExpr Ω_inv.loopAccVars (S_exit.map (fun p => p.2.loopAccVars)) e_body K_exit) e_loop)
    (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body)
    (hlen_body : S_body.length = K_body.length)
    (hinv : ∀ (i : Nat) (hi : i < S_body.length),
      ((S_body[i]'hi).1 = .cont 0 ∧
        StateRelHLLC (S_body[i]'hi).2 Ω_inv (.inl (accTupleExpr Ω_inv.loopAccVars)) (K_body[i]'(by omega))) ∨
      (∃ (j : Nat) (hj : j < S_exit.length),
        S_body[i]'hi = S_exit[j]'hj ∧
        K_body[i]'(by omega) = .inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]'hj).2.loopAccVars))))
    (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
    (ih_b : ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω_inv s S_body K_body e_body)
    (ih_c : ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S_exit s S K K_exit) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω₀ (.loop s) S K e_loop := by
  unfold StmtGoal at ih_b ⊢; unfold LoopContGoal at ih_c
  iintro #HAll %ρ₀ %Ψ ⟨%hK, %hwf₀⟩ Hfr₀ Hwp₀
  have hK_exit := SymEvalLoopContHLLC.hasVar_tmpVar_false (@StateRelHLLC.hasVar_tmpVar_false) hcont hK
  have hlen_exit := (SymEvalLoopContHLLC.length_eq hcont).1
  have hK_body : ∀ k ∈ K_body, ∀ idx, k.hasVar (tmpVar idx) = Bool.false := by
    intro k hk idx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    rcases hinv i (by omega) with ⟨_, hsr⟩ | ⟨m, hm, _, heq⟩
    · exact StateRelHLLC.hasVar_tmpVar_false hsr (fun j => by
        simp [HLLC.Expr.hasVar, hasVar_tmpVar_accTupleExpr_loopAccVars]) idx
    · rw [heq]; simp [HLLC.Expr.hasVar, hasVar_tmpVar_accTupleExpr_loopAccVars]
  have he_body : ∀ idx, e_body.hasVar (tmpVar idx) = Bool.false :=
    SymEvalStmtHLLC.hasVar_tmpVar_false (@StateRelHLLC.hasVar_tmpVar_false) hbody hK_body
  have hacc_vars : ∀ x ∈ Ω_inv.loopAccVars, ∀ idx, 1 ≤ idx → x ≠ tmpVar idx :=
    fun _ hm idx _ => ne_tmpVar_of_loopAccVars hm idx
  iapply Iris.fupd_wp
  imod (stateRelHLLC_sound hsub hinit hwf₀
    (fun j => hasVar_tmpVar_buildLoopExpr _ _ _ _ j (fun _ hm => ne_tmpVar_of_loopAccVars hm)
      (he_body j) (fun k hk => hK_exit k hk j))) $$ Hfr₀ Hwp₀ with ⟨%ρ_inv, %hwf_inv, Hfr_inv, Hwp_inv⟩
  icases OwnStateFrameAt.extract_rhoWF_or_fupd_false hwf_inv $$ Hfr_inv with (⟨%hrho_inv, Hfr_inv⟩ | Hfalse)
  · icases loopAccVars_lookup_of_frame hwf_inv $$ Hfr_inv with (⟨%vs₀, ⟨%hlen₀, %hfa₀⟩, Hfr_inv⟩ | Hfalse)
    · let exitVarsList := S_exit.map (fun p => p.2.loopAccVars)
      let k_exit := matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0
      let eb_loop := (letTuple Ω_inv.loopAccVars (.var (tmpVar 0)) e_body 1).substMany (ρ_inv.erase (tmpVar 0))
      let Ψ_exit : HLLC.Iris.Post GF := HLLC.Iris.bindVal Ψ fun v_exit =>
        HLLC.Iris.wpM E prog_hllc (k_exit.substMany (ρ_inv.set (tmpVar 99) v_exit)) Ψ
      let Φ_step : HLLC.Iris.Post GF := HLLC.Iris.bindVal Ψ_exit fun v_step =>
        match v_step with
        | .inr v_out => iprop(|={E}=> Ψ_exit (.val v_out))
        | .inl v_next => HLLC.Iris.wpM E prog_hllc (.loop (.val v_next) (tmpVar 0) eb_loop) Ψ_exit
        | _ => iprop(|={E}=> False)
      irevert Hwp_inv; rw [wp_loopFixpoint_enter hfa₀ Ψ]; iintro Hwp_inv
      iapply Iris.fupd_wp; imod Hwp_inv
      ihave Hloop : ∀ (vs : List HLLC.Val) (ρ_cur : HLLCEnv),
          ⌜vs.length = Ω_inv.loopAccVars.length ∧
            List.Forall₂ (fun x hv => ρ_cur.lookup? x = some hv) Ω_inv.loopAccVars vs ∧
            ReorgWF Ω_inv ρ_cur⌝ -∗
          OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext Ω_inv ρ_cur -∗
          HLLC.Iris.wpM E prog_hllc (.loop (.val (mkTupleVal vs)) (tmpVar 0) eb_loop) Ψ_exit -∗
          WP (LLBC.Iris.toRuntimeStmt env (LLBC.Stmt.loop (ofSymbolicStmt s))) @ st ; E
            {{ w, BranchPost E prog_hllc bMap qTargets L_ext S_ext S K Ψ w }} $$ []
      · iloeb as IH
        iintro %vs %ρ_cur ⟨%hlen_v, %hfa_v, %hwf_cur⟩ Hfr_cur Hwp_cur
        iapply Iris.wp_fupd; iapply LLBC.Iris.wp_loop
        irevert Hwp_cur; rw [wp_loopFixpoint_step hlen_v he_body hacc_vars Ψ_exit]; iintro Hwp_cur
        icases setList_loopAccVars_congr_frame hwf_cur hrho_inv.no_tmp hfa_v $$ Hfr_cur with ⟨%hwf_s, Hfr_s⟩
        let ρ_step := setList ρ_inv (Ω_inv.loopAccVars.zip vs)
        ihave Hpure_b : ⌜(∀ k ∈ K_body, ∀ idx, k.hasVar (tmpVar idx) = Bool.false) ∧ ReorgWF Ω_inv ρ_step⌝ $$ []
        · ipureintro; exact ⟨hK_body, hwf_s⟩
        ihave Hb := ih_b $$ HAll %ρ_step %Φ_step Hpure_b Hfr_s Hwp_cur
        iapply wp_wand $$ Hb
        iintro %w Hbr
        icases BranchPost.to_or $$ Hbr with
          (⟨%hw, HΦ⟩ | ⟨%i, %hi, %hk_b, %ρ', ⟨%hw, %hne_p, %hwf'⟩, Hfr', Hwp'⟩)
        · subst hw; dsimp only [Φ_step, Ψ_exit, HLLC.Iris.bindVal]; iintro !> !>
          unfold BranchPost; ileft; isplitl []
          · ipureintro; rfl
          · iexact HΦ
        · rcases hinv i hi with ⟨hs_c, hrel⟩ | ⟨j, hj, hs_eq, hk_eq⟩
          · rw [hs_c] at hw; subst hw; dsimp only [outcomeToRtVal]
            iintro !>; iapply Iris.fupd_wp
            imod loopFixpoint_cont_step hsub hrel hwf' Ψ_exit Φ_step (fun _ => rfl) $$ Hfr' Hwp' with
              ⟨%vs', %ρ'', %hp', Hfr'', Hwp''⟩
            ihave Hn := IH $$ %vs' %ρ'' %hp' Hfr'' Hwp''
            iapply wp_wand $$ Hn
            imodintro; iintro %w' H; imodintro; iexact H
          · have hne_u : (S_exit[j]'hj).1 ≠ .unit := loopCont_ne_unit hcont j hj
            have hout_eq := congrArg Prod.fst hs_eq
            have hres_eq := congrArg Prod.snd hs_eq
            rw [hout_eq] at hw hne_p; rw [hres_eq] at hwf'
            irevert Hfr' Hwp'; rw [hres_eq, hk_eq]; iintro Hfr' Hwp'
            ihave Hexit := loopFixpoint_exit_step hlen_exit hK_exit hrho_inv.no_tmp hj hwf'
              Ψ Ψ_exit rfl Φ_step (fun _ => rfl) $$ Hfr' Hwp'
            have hjK : j < K_exit.length := by omega
            ihave Hk_sub : ⌜∀ k ∈ K, ∀ idx, k.hasVar (tmpVar idx) = Bool.false⌝ $$ []
            · ipureintro; exact hK
            cases hr_j : (S_exit[j]'hj).1 with
            | unit => exact absurd hr_j hne_u
            | panic => exact absurd hr_j hne_p
            | cont k_idx => cases k_idx with
              | zero =>
                rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
                iintro !>; iapply Iris.fupd_wp
                imod Hexit with ⟨%ρ_e, %hwf_e, Hfr_e, Hwp_e⟩
                ihave Hp_e : ⌜(S_exit[j]'hj).1 ≠ .unit ∧ (S_exit[j]'hj).1 ≠ .panic ∧
                    ReorgWF (S_exit[j]'hj).2 ρ_e⌝ $$ []
                · ipureintro; exact ⟨hne_u, hne_p, hwf_e⟩
                ihave Hc := ih_c $$ HAll Hk_sub %j %hj %hjK %ρ_e %Ψ Hp_e Hfr_e Hwp_e
                irevert Hc; rw [hr_j]; dsimp only; iintro Hc
                iapply wp_wand $$ Hc
                imodintro; iintro %w' H; imodintro; iexact H
              | succ k_idx =>
                rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
                iintro !>; imod Hexit with ⟨%ρ_e, %hwf_e, Hfr_e, Hwp_e⟩; imodintro
                ihave Hp_e : ⌜(S_exit[j]'hj).1 ≠ .unit ∧ (S_exit[j]'hj).1 ≠ .panic ∧
                    ReorgWF (S_exit[j]'hj).2 ρ_e⌝ $$ []
                · ipureintro; exact ⟨hne_u, hne_p, hwf_e⟩
                ihave Hc := ih_c $$ HAll Hk_sub %j %hj %hjK %ρ_e %Ψ Hp_e Hfr_e Hwp_e
                irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc
            | ret =>
              rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
              iintro !>; imod Hexit with ⟨%ρ_e, %hwf_e, Hfr_e, Hwp_e⟩; imodintro
              ihave Hp_e : ⌜(S_exit[j]'hj).1 ≠ .unit ∧ (S_exit[j]'hj).1 ≠ .panic ∧
                  ReorgWF (S_exit[j]'hj).2 ρ_e⌝ $$ []
              · ipureintro; exact ⟨hne_u, hne_p, hwf_e⟩
              ihave Hc := ih_c $$ HAll Hk_sub %j %hj %hjK %ρ_e %Ψ Hp_e Hfr_e Hwp_e
              irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc
            | brk k_idx => cases k_idx <;> (
              rw [hr_j] at hw; subst hw; dsimp only [outcomeToRtVal]
              iintro !>; imod Hexit with ⟨%ρ_e, %hwf_e, Hfr_e, Hwp_e⟩; imodintro
              ihave Hp_e : ⌜(S_exit[j]'hj).1 ≠ .unit ∧ (S_exit[j]'hj).1 ≠ .panic ∧
                  ReorgWF (S_exit[j]'hj).2 ρ_e⌝ $$ []
              · ipureintro; exact ⟨hne_u, hne_p, hwf_e⟩
              ihave Hc := ih_c $$ HAll Hk_sub %j %hj %hjK %ρ_e %Ψ Hp_e Hfr_e Hwp_e
              irevert Hc; rw [hr_j]; dsimp only; iintro Hc; iexact Hc)
      · dsimp only [ofSymbolicStmt]
        have hp₀ : vs₀.length = Ω_inv.loopAccVars.length ∧
            List.Forall₂ (fun x hv => ρ_inv.lookup? x = some hv) Ω_inv.loopAccVars vs₀ ∧
            ReorgWF Ω_inv ρ_inv := ⟨hlen₀, hfa₀, hwf_inv⟩
        ihave Hres := Hloop $$ %vs₀ %ρ_inv %hp₀ Hfr_inv Hwp_inv
        iexact Hres
    · iapply Iris.fupd_wp; imod Hfalse; iexfalso; iexact Hfalse
  · iapply Iris.fupd_wp; imod Hfalse; iexfalso; iexact Hfalse

private theorem llbcLoansAt_eq_nil_of_hasBorrows_false {r : RegionVar} {τ : Ty} {v : LLBC.Val}
    (h : τ.hasBorrows = Bool.false) : llbcLoansAt r τ v = [] := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ => cases v <;> rfl
  | refMut _ _ => simp [Ty.hasBorrows] at h
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v with | pair v₀ v₁ => simp [llbcLoansAt, ih₀ h.1, ih₁ h.2] | _ => rfl

private theorem llbcLoansAt_eq_nil_of_containsRegion_false {r : RegionVar} {τ : Ty} {v : LLBC.Val}
    (h : τ.containsRegion r = Bool.false) : llbcLoansAt r τ v = [] := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ => cases v <;> rfl
  | refMut ρ' τ =>
    cases v with
    | borrowMut ℓ_pl _ =>
      by_cases heq : ρ' = r
      · subst heq; simp [Ty.containsRegion] at h
      · simp [llbcLoansAt, beq_false_of_ne heq]
    | _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at h
    cases v with | pair v₀ v₁ => simp [llbcLoansAt, ih₀ h.1, ih₁ h.2] | _ => rfl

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

private theorem valHasNoLoanShr_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    valHasNoLoanShr v = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, valHasNoLoanShr]

private theorem absMutLoanInputs_map {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ (slots : List (LLBCSharp.Loan × Ty)) (hvs : List HLLC.Val),
      absMutLoanInputs (GF := GF) id (slots.map fun p => (L p.1, p.2)) hvs =
        absMutLoanInputs L slots hvs
  | [], [] => rfl
  | _ :: _, [] | [], _ :: _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    simp only [List.map_cons, absMutLoanInputs, id_eq, absMutLoanInputs_map rest hvs]

private theorem absMutBorrowOutputs_map {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} :
    ∀ (slots : List (LLBCSharp.Loan × Ty)) (hvs : List HLLC.Val),
      absMutBorrowOutputs (GF := GF) id (slots.map fun p => (L p.1, p.2)) hvs =
        absMutBorrowOutputs L slots hvs
  | [], [] => rfl
  | _ :: _, [] | [], _ :: _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    simp only [List.map_cons, absMutBorrowOutputs, id_eq, absMutBorrowOutputs_map rest hvs]

private theorem lookup?_bindValSymsEnv_congr_sym {v : Val} {hv : HLLC.Val} {σ : SymId}
    (hc : v.containsSym σ = Bool.true) (ρ : HLLCEnv) :
    (bindValSymsEnv v hv ρ).lookup? (symVar σ) = (bindValSymsEnv v hv []).lookup? (symVar σ) := by
  induction v generalizing hv ρ with
  | sym σ' _ =>
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc; simp [bindValSymsEnv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    by_cases hc₁ : v₁.containsSym σ = Bool.true
    · cases hv <;> simp only [bindValSymsEnv] <;>
        exact (ih₁ hc₁ _).trans (ih₁ hc₁ _).symm
    · have hc₀ : v₀.containsSym σ = Bool.true := hc.resolve_right hc₁
      have hnot₁ : ∀ σ' ∈ v₁.allSyms, symVar σ ≠ symVar σ' := fun σ' hm heq => by
        rw [symVar_inj.mp heq] at hc₁
        exact hc₁ (Val.containsSym_iff_mem_allSyms.mpr hm)
      cases hv <;> simp only [bindValSymsEnv] <;>
        rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ hnot₁,
          lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ hnot₁] <;>
        exact ih₀ hc₀ ρ
  | left v _ ih =>
    cases hv <;> exact ih hc ρ
  | right v _ ih =>
    cases hv <;> exact ih hc ρ
  | borrowMut _ v ih | loanShr _ v ih => exact ih hc ρ
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym] at hc

private theorem foldAbsFrac_eq_empty_of_forall_empty {xs : List RegionAbs} {fracs : AbsId → FracMap}
    (hxs : ∀ A ∈ xs, fracs A.absId = FracMap.empty) : foldAbsFrac xs fracs = FracMap.empty := by
  induction xs with
  | nil => rfl
  | cons A rest ih =>
    simp only [foldAbsFrac_cons, hxs A (.head _), FracMap.empty_add]
    exact ih fun B hB => hxs B (.tail _ hB)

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

private theorem forall₂_map_eq_of_fst_snd {L' : LLBCSharp.Loan → LLBC.Loan} :
    ∀ {xs ys : List (LLBCSharp.Loan × Ty)},
      List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2) xs ys →
      xs.map (fun p => (L' p.1, p.2)) = ys
  | _, _, .nil => rfl
  | _, _, .cons ⟨h1, h2⟩ hrest => by simp [h1, h2, forall₂_map_eq_of_fst_snd hrest]

private theorem callSymbolic_zip_borrowMut_match {L' : LLBCSharp.Loan → LLBC.Loan} {r : RegionVar} :
    ∀ {argVals : List Val} {params : List (Var × Ty)} {A_in_r : List Val} {arg_llbcs : List LLBC.Val},
      ProjInputs r argVals (params.map Prod.snd) A_in_r →
      List.Forall₂ (fun v_τ v_l => ∀ u_in, ProjInput r v_τ.1 v_τ.2 u_in →
        List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2)
          (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2 v_l))
        (argVals.zip (params.map Prod.snd)) arg_llbcs →
      List.Forall₂ (fun p q => L' p.1 = q.1 ∧ p.2 = q.2)
        ((A_in_r.flatMap Val.flattenProjInput).flatMap activeBorrowMutTys)
        ((params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
  | [], [], [], [], .nil, .nil => .nil
  | [], _ :: _, _, _, hin, _ => by cases hin
  | _ :: _, [], _, _, hin, _ => by cases hin
  | _ :: _, _ :: _, _, [], _, hfa => by cases hfa
  | _ :: _, _ :: _, [], _ :: _, hin, _ => by cases hin
  | v :: vs, p :: ps, u :: us, vl :: vls, .cons hpi_hd hpi_tl, .cons hfa_hd hfa_tl => by
    simp only [List.flatMap_cons, List.flatMap_append, List.zip_cons_cons]
    exact List.Forall₂.append (hfa_hd u hpi_hd) (callSymbolic_zip_borrowMut_match hpi_tl hfa_tl)

private theorem callSymbolic_resolvePlace_here_eq_var {Ω : LLBCSharp.State} {p : Place} {h : Hole}
    (hr : ResolvePlace Ω .mut p h) (hh : holeToValHole h = .here) :
    ∃ τp, p = .var p.rootVar τp ∧ h = .id (.var p.rootVar) := by
  cases hr with
  | base _ => exact ⟨_, rfl, rfl⟩
  | projPairFst | projPairSnd | projSumLeft | projSumRight | derefMutBorrow => cases hh

private theorem ProjOutput.valHasNoLoanShr_and_noLoanMut {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} (h : ProjOutput Ω τ v_out A_out) :
    valHasNoLoanShr v_out = Bool.true ∧ ∀ ℓ, v_out.containsLoanMut ℓ = Bool.false := by
  induction h with
  | symbolic => exact ⟨rfl, fun _ => rfl⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨by simp [valHasNoLoanShr, ih₀.1, ih₁.1],
      fun ℓ => by simp [Val.containsLoanMut, ih₀.2 ℓ, ih₁.2 ℓ]⟩
  | shared => exact ⟨rfl, fun _ => rfl⟩
  | «mut» => exact ⟨rfl, fun _ => rfl⟩

private theorem callSymbolic_hllc_enter {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {Ω₀ : LLBCSharp.State} {ρ₀ : HLLCEnv} {dest : Place} {fnName : FunName}
    {args : List Operand} {arg_hvs : List HLLC.Val} {fd : FunDecl} {As : List RegionAbs}
    {v_out v_p : Val} {u : Unnamed} {k : HLLC.Expr} {Ψ : HLLC.Iris.Post GF} {hv_p : HLLC.Val}
    (hargs : List.Forall₂ (fun op hv => ∀ Φ' : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((translateOperand Ω₀ op).substMany ρ₀) Φ' =
        iprop(|={E}=> Φ' (.val hv))) args arg_hvs)
    (hp : v_p.isBot = Bool.false → ∀ Φ' : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((translatePlace Ω₀ dest).substMany ρ₀) Φ' =
        iprop(|={E}=> Φ' (.val hv_p))) :
    ∃ ρ_pre : HLLCEnv,
      (v_p.isBot = Bool.true → ρ_pre = ρ₀) ∧
      (v_p.isBot = Bool.false → ρ_pre = ρ₀.set (anonVar u) hv_p) ∧
      (HLLC.Iris.wpM E prog_hllc ((applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k).substMany ρ₀) Ψ ⊢
        let hasMut := fd.hasMutSignature
        let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
        let k_backs := if hasMut then k else As.foldr (fun A acc =>
          HLLC.Expr.letIn (backVar A.absId)
            (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
        let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
          (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k_backs)
        HLLC.Iris.wpM E prog_hllc (.call fnName (arg_hvs.map HLLC.Expr.val))
          (HLLC.Iris.bindVal Ψ fun v_tup =>
            HLLC.Iris.wpM E prog_hllc ((letTuple ((tmpVar 0) :: backVars) (.val v_tup) k_upd 1).substMany ρ_pre) Ψ)) := by
  dsimp only [applyCallSymbolicHLLC]
  cases hbot : v_p.isBot with
  | true =>
    refine ⟨ρ₀, fun _ => rfl, fun h => by simp at h, ?_⟩
    simp only [↓reduceIte]
    dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_buildCallExpr_eq _ fnName _ _ hargs]
  | false =>
    have hp_wp := hp hbot
    refine ⟨ρ₀.set (anonVar u) hv_p, fun h => by simp at h, fun _ => rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hargs' : List.Forall₂ (fun op hv => ∀ Φ' : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog_hllc ((translateOperand Ω₀ op).substMany (ρ₀.set (anonVar u) hv_p)) Φ' =
          iprop(|={E}=> Φ' (.val hv))) args arg_hvs :=
      List.Forall₂.imp (fun {op _} h Φ' => by
        rw [substMany_set_of_hasVar_false (hasVar_anonVar_translateOperand Ω₀ op u)]; exact h Φ') hargs
    dsimp only [HLLC.Iris.wpM] at hp_wp ⊢
    rw [wp_substMany_letIn_bind, hp_wp, HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith,
      wp_substMany_buildCallExpr_eq _ fnName _ _ hargs']

private theorem callSymbolic_hllc_exit {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {Ω₀ : LLBCSharp.State} {ρ_pre : HLLCEnv} {dest : Place}
    {fd : FunDecl} {As : List RegionAbs} {v_out : Val} {k : HLLC.Expr} {Ψ : HLLC.Iris.Post GF}
    {hv_ret hv_root : HLLC.Val} {backHVs : List HLLC.Val}
    (hlen_r : As.length = fd.regions.length)
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0))
    (hk : ∀ j, 1 ≤ j → k.hasVar (tmpVar j) = Bool.false)
    (hagree : ValLiveAgree (v_out.expandShrLoans As) hv_ret hv_ret)
    (hupd : ∀ Φ' : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).substMany
        (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
          (setList ρ_pre (((tmpVar 0) :: (if fd.hasMutSignature then
            As.map (fun A => backVar A.absId) else [])).zip (hv_ret :: backHVs))))) Φ' =
        iprop(|={E}=> Φ' (.val hv_root))) :
    let hasMut := fd.hasMutSignature
    let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
    let k_backs := if hasMut then k else As.foldr (fun A acc =>
      HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
    let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k_backs)
    let ρ₃ := (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
      (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))).set
        (progVar dest.rootVar) hv_root
    let ρ_final := if hasMut then ρ₃ else setList ρ₃ (As.map fun A =>
      (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))))
    HLLC.Iris.bindVal Ψ (fun v_tup =>
      HLLC.Iris.wpM E prog_hllc ((letTuple ((tmpVar 0) :: backVars) (.val v_tup) k_upd 1).substMany ρ_pre) Ψ)
        (.val (if hasMut && !fd.regions.isEmpty then hv_ret.pair (mkTupleVal backHVs) else hv_ret)) =
      HLLC.Iris.wpM E prog_hllc (k.substMany ρ_final) Ψ := by
  intro hasMut backVars k_backs k_upd ρ₃ ρ_final
  have hlen_bv : (tmpVar 0 :: backVars).length = (hv_ret :: backHVs).length := by
    cases hm : hasMut
    · simp only [backVars, hasMut, hm, ↓reduceIte, Bool.false_eq_true] at hlen_b ⊢; simp [hlen_b]
    · simp only [backVars, hm, ↓reduceIte, List.length_cons, List.length_map, hlen_r]
      dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte] at hlen_b; omega
  have htup : (if hasMut && !fd.regions.isEmpty then hv_ret.pair (mkTupleVal backHVs) else hv_ret) =
      mkTupleVal (hv_ret :: backHVs) := by
    cases hm : hasMut
    · dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte, Bool.false_eq_true] at hlen_b
      cases backHVs with
      | nil => simp [mkTupleVal]
      | cons _ _ => cases hlen_b
    · dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte] at hlen_b
      cases hr : fd.regions with
      | nil =>
        rw [hr] at hlen_b
        cases backHVs with
        | nil => simp [mkTupleVal]
        | cons _ _ => cases hlen_b
      | cons r₀ rs =>
        rw [hr] at hlen_b
        cases backHVs with
        | nil => cases hlen_b
        | cons _ _ => simp [mkTupleVal]
  have hvars : ∀ x ∈ tmpVar 0 :: backVars, ∀ j, 1 ≤ j → x ≠ tmpVar j := by
    intro x hx j hj
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact mt tmpVar_inj.mp (by omega)
    · cases hm : hasMut <;> simp only [backVars, hm, ↓reduceIte, Bool.false_eq_true] at hrest
      · cases hrest
      · rcases List.mem_map.mp hrest with ⟨A, _, rfl⟩; exact backVar_ne_tmpVar A.absId j
  have hk_upd : ∀ j, 1 ≤ j → k_upd.hasVar (tmpVar j) = Bool.false := fun j hj => by
    have hne0 : tmpVar 0 ≠ tmpVar j := mt tmpVar_inj.mp (by omega)
    have he0 : (HLLC.Expr.var (tmpVar 0)).hasVar (tmpVar j) = Bool.false := beq_false_of_ne hne0
    refine bindValSyms_hasVar_tmpVar_false _ _ _ j he0 ?_
    have hk_b : k_backs.hasVar (tmpVar j) = Bool.false := by
      cases hm : hasMut <;> simp [k_backs, hm, hk j hj, hasVar_tmpVar_foldr_defaultBackClosures As k j (hk j hj)]
    simp [HLLC.Expr.hasVar, hasVar_tmpVar_translatePlaceUpdate Ω₀ dest he0, hk_b]
  dsimp only [HLLC.Iris.wpM]; rw [htup, HLLC.Iris.bindVal_val, wp_substMany_letTuple_val hlen_bv hvars hk_upd]
  have htmp0 : ∀ Φ' : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((HLLC.Expr.var (tmpVar 0)).substMany
        (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))) Φ' = iprop(|={E}=> Φ' (.val hv_ret)) := by
    intro Φ'
    have hlook : (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs))).lookup? (tmpVar 0) = some hv_ret := by
      simp only [List.zip_cons_cons, setList_cons]
      refine (lookup?_setList_of_not_mem _ _ ?_).trans (by simp)
      intro hmem; rcases List.mem_map.mp hmem with ⟨⟨x, _⟩, hz, rfl⟩
      have hx := (List.of_mem_zip hz).1
      cases hm : hasMut <;> simp [backVars, hm] at hx
      rcases hx with ⟨A, _, hbk⟩; exact backVar_ne_tmpVar A.absId 0 hbk
    dsimp only [HLLC.Iris.wpM]; rw [substMany_var_of_lookup?_some hlook, HLLC.Iris.wpWith_val]
  have hno_sym : ∀ σ ∈ (v_out.expandShrLoans As).allSyms,
      (HLLC.Expr.var (tmpVar 0)).hasVar (symVar σ) = Bool.false :=
    fun σ _ => beq_false_of_ne (symVar_ne_tmpVar σ 0).symm
  dsimp only [k_upd, HLLC.Iris.wpM] at hupd ⊢
  rw [wp_substMany_bindValSyms htmp0 hagree hno_sym, wp_substMany_letIn_bind, hupd,
    HLLC.Iris.bindVal_val, HLLC.Iris.fupd_wpWith]
  cases hm : hasMut
  · simp only [k_backs, ρ_final, hm, Bool.false_eq_true, ↓reduceIte]
    exact wp_substMany_foldr_defaultBackClosures As k _ Ψ
  · simp only [k_backs, ρ_final, hm, ↓reduceIte]; rfl

private theorem bigSepL_zip_zip_snd {GF : BundledGFunctors} (P : β → γ → IProp GF) :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, xs.length = ys.length →
      ([∗list] q ∈ ys.zip zs, P q.1 q.2) ⊢ ([∗list] q ∈ (xs.zip ys).zip zs, P q.1.2 q.2)
  | [], [], _, _ => .rfl
  | _ :: _, [], _, h | [], _ :: _, _, h => by cases h
  | x :: xs, y :: ys, [], h => by simp
  | x :: xs, y :: ys, z :: zs, h => by
    simp only [List.zip_cons_cons]
    iintro ⟨H0, H1⟩
    isplitl [H0]; · iexact H0
    · iapply (bigSepL_zip_zip_snd P (xs := xs) (ys := ys) (zs := zs) (Nat.succ.inj h))
      iexact H1

private theorem lookup?_setList_zip_nodup {ρ₀ : HLLCEnv} :
    ∀ {xs : List LLBC.Var} {vs : List HLLC.Val},
      xs.Nodup → xs.length = vs.length →
      ∀ p ∈ xs.zip vs, (setList ρ₀ (xs.zip vs)).lookup? p.1 = some p.2
  | [], [], _, _, _, hp => by cases hp
  | x :: xs, v :: vs, hnd, hlen, p, hp => by
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, setList_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [lookup?_setList_of_not_mem _ _ (fun hm => hnd.1 (by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (List.of_mem_zip hq).1)),
        HLLCEnv.lookup?_set, ite_eq_left rfl]
    · exact lookup?_setList_zip_nodup hnd.2 (Nat.succ.inj hlen) p hp'

private theorem map_pair_eq_zip_map (f : α → β) (g : α → γ) :
    ∀ xs : List α, xs.map (fun a => (f a, g a)) = (xs.map f).zip (xs.map g)
  | [] => rfl
  | x :: xs => by simp [map_pair_eq_zip_map f g xs]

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

private theorem ProjInput.containsLoan_of_borrowMut {r : RegionVar} :
    ∀ {v u_in : Val} {τ : Ty}, ProjInput r v τ u_in →
      ∀ q ∈ u_in.flattenProjInput.flatMap activeBorrowMutTys, v.containsLoan q.1 = Bool.true
  | _, _, _, .ignore _, _, hq => by cases hq
  | _, _, _, .pair h₀ h₁, q, hq => by
    simp only [Val.flattenProjInput, List.flatMap_append, List.mem_append] at hq
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact hq.elim (fun h => .inl (ProjInput.containsLoan_of_borrowMut h₀ q h))
      (fun h => .inr (ProjInput.containsLoan_of_borrowMut h₁ q h))
  | _, _, _, .shared _, _, hq => by cases hq
  | _, _, _, .mut _, q, hq => by
    simp only [Val.flattenProjInput, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      activeBorrowMutTys, List.mem_singleton] at hq
    subst hq; simp [Val.containsLoan]

private theorem callSymbolic_borrowMutTys_eq_nil_of_hasMut_false {Ω_n : LLBCSharp.State}
    {regions : List RegionVar} {params : List (Var × Ty)} {argVals : List Val}
    {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω_n regions (params.map Prod.snd) argVals retTy As v_out)
    (hm : params.any (fun p => p.2.hasMutBorrows) = Bool.false) :
    ∀ A ∈ As, A.borrowMutTys = [] := by
  rcases InstSig.abs_spec hinst with ⟨absIds, A_in, A_out, _, _, _, htyped, hin, hout, _, rfl⟩
  intro A hA
  rcases List.mem_map.mp hA with ⟨⟨absId, r⟩, hz, rfl⟩
  have hr : r ∈ regions := (List.of_mem_zip hz).2
  have hbm_in := ProjInputs.activeBorrowsMutTyped_tys htyped (hin r hr)
  have hbm_out := ProjOutput.activeBorrowsMutTyped_nil hout r
  have hnil : (params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt r) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro τ hτ
    rcases List.mem_map.mp hτ with ⟨p, hp, rfl⟩
    simp only [List.any_eq_false] at hm
    exact Ty.mutBorrowTysAt_eq_nil_of_hasMutBorrows_false r (Bool.eq_false_iff.mpr (hm p hp))
  simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, List.flatMap_append, hbm_in, hbm_out, hnil]

private theorem val_containsSym_expandShrLoans_of_containsSym (As : List RegionAbs) :
    ∀ {v : Val} {σ : SymId}, v.containsSym σ = Bool.true →
      (v.expandShrLoans As).containsSym σ = Bool.true
  | .sym _ _, _, hc => hc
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

private theorem mem_zip_backVar_of_mem_zip :
    ∀ {xs : List RegionAbs} {ys : List HLLC.Val} {p : RegionAbs × HLLC.Val},
      p ∈ xs.zip ys → (backVar p.1.absId, p.2) ∈ (xs.map fun B => backVar B.absId).zip ys
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | x :: xs, y :: ys, p, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact .head _
    · exact .tail _ (mem_zip_backVar_of_mem_zip h')

private theorem nodup_backVar_map :
    ∀ {xs : List RegionAbs}, (xs.map RegionAbs.absId).Nodup → (xs.map fun B => backVar B.absId).Nodup
  | [], _ => List.nodup_nil
  | B :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨fun hm => hnd.1 ?_, nodup_backVar_map hnd.2⟩
    obtain ⟨C, hC, heq⟩ := List.mem_map.mp hm
    exact (backVar_inj.mp heq) ▸ List.mem_map_of_mem hC

private theorem callSymbolic_rho_abs_facts {Ω_n : LLBCSharp.State} {As : List RegionAbs}
    {v_exp : Val} {dest : Place} {ρ₀ ρ_n : HLLCEnv} {hv_ret : HLLC.Val}
    {effBackHVs : List HLLC.Val}
    (hrho₀ : ρ₀.NoTmpVars)
    (hchg_n : ∀ x, ρ_n.lookup? x ≠ ρ₀.lookup? x → ∃ σ, x = symVar σ ∧ Ω_n.FreshSym σ)
    (hv_exp_sym : ∀ σ, v_exp.containsSym σ = Bool.true → Ω_n.FreshSym σ)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hlen : As.length = effBackHVs.length) :
    let backBindPairs := (As.map fun A => backVar A.absId).zip effBackHVs
    let ρ_abs := bindValSymsEnv v_exp hv_ret (setList ρ_n backBindPairs)
    ρ_abs.NoTmpVars ∧
    (∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.lookup? (symVar σ) = ρ_n.lookup? (symVar σ) ∧
      ρ_n.lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) ∧
    (∀ id : Ident, ρ_abs.lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id)) ∧
    (∀ A ∈ Ω_n.abs, ρ_abs.lookup? (backVar A.absId) = ρ₀.lookup? (backVar A.absId)) ∧
    (∀ σ, v_exp.containsSym σ = Bool.true →
      ρ_abs.lookup? (symVar σ) = (bindValSymsEnv v_exp hv_ret []).lookup? (symVar σ)) ∧
    (∀ p ∈ As.zip effBackHVs, ρ_abs.lookup? (backVar p.1.absId) = some p.2) ∧
    (ρ_abs.lookup? (progVar dest.rootVar) = ρ₀.lookup? (progVar dest.rootVar)) := by
  intro backBindPairs ρ_abs
  have hρn_noTmp : ρ_n.NoTmpVars := fun idx => by
    by_cases heq : ρ_n.lookup? (tmpVar idx) = ρ₀.lookup? (tmpVar idx)
    · rw [heq]; exact hrho₀ idx
    · obtain ⟨σ, h, _⟩ := hchg_n (tmpVar idx) heq; exact absurd h.symm (symVar_ne_tmpVar σ idx)
  have hbase_noTmp : (setList ρ_n backBindPairs).NoTmpVars := fun idx => by
    rw [lookup?_setList_of_not_mem _ _ (fun hm => by
      obtain ⟨⟨k, _⟩, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨A, _, hbk⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      exact backVar_ne_tmpVar A.absId idx hbk)]
    exact hρn_noTmp idx
  have hnoTmp : ρ_abs.NoTmpVars := HLLCEnv.noTmpVars_bindValSymsEnv v_exp hv_ret hbase_noTmp
  have hsym_nf : ∀ σ, ¬ Ω_n.FreshSym σ →
      ρ_abs.lookup? (symVar σ) = ρ_n.lookup? (symVar σ) ∧
      ρ_n.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) := fun σ hnf => by
    have hnot_v : ∀ σ' ∈ v_exp.allSyms, symVar σ ≠ symVar σ' := fun σ' hm heq => by
      rw [symVar_inj.mp heq] at hnf
      exact hnf (hv_exp_sym σ' (Val.containsSym_iff_mem_allSyms.mpr hm))
    have hnot_b : symVar σ ∉ backBindPairs.map Prod.fst := fun hm => by
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      obtain ⟨A, _, hbk⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      exact symVar_ne_backVar σ A.absId (heq.symm.trans hbk.symm)
    have hn_eq : ρ_n.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) :=
      Classical.byContradiction fun hne => by
        obtain ⟨σ', heq, hfr⟩ := hchg_n (symVar σ) hne
        rw [symVar_inj.mp heq] at hnf; exact hnf hfr
    refine ⟨?_, hn_eq⟩
    dsimp only [ρ_abs]
    rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ hnot_v, lookup?_setList_of_not_mem _ _ hnot_b]
  have hid : ∀ id : Ident, ρ_abs.lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id) := fun id => by
    have hnot_v : ∀ σ ∈ v_exp.allSyms, identToHLLC id ≠ symVar σ := fun σ _ => identToHLLC_ne_symVar id σ
    have hnot_b : identToHLLC id ∉ backBindPairs.map Prod.fst := fun hm => by
      obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
      obtain ⟨A, _, hbk⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      exact identToHLLC_ne_backVar id A.absId (heq.symm.trans hbk.symm)
    have hn_eq : ρ_n.lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id) :=
      Classical.byContradiction fun hne => by
        obtain ⟨σ, heq, _⟩ := hchg_n (identToHLLC id) hne
        exact identToHLLC_ne_symVar id σ heq
    dsimp only [ρ_abs]
    rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ hnot_v, lookup?_setList_of_not_mem _ _ hnot_b, hn_eq]
  refine ⟨hnoTmp, hsym_nf, hid, fun A hA => ?_, fun σ hc => lookup?_bindValSymsEnv_congr_sym hc _,
    fun p hp => ?_, hid (.var dest.rootVar)⟩
  · have hnot_b : backVar A.absId ∉ backBindPairs.map Prod.fst := fun hm => by
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
      obtain ⟨B, hB, hbk⟩ := List.mem_map.mp (List.of_mem_zip hq).1
      have hid_eq := backVar_inj.mp (heq.symm.trans hbk.symm)
      exact hAs_fresh B hB (hid_eq ▸ List.mem_map_of_mem hA)
    have hn_eq : ρ_n.lookup? (backVar A.absId) = ρ₀.lookup? (backVar A.absId) :=
      Classical.byContradiction fun hne => by
        obtain ⟨σ, heq, _⟩ := hchg_n (backVar A.absId) hne
        exact symVar_ne_backVar σ A.absId heq.symm
    dsimp only [ρ_abs]
    rw [HLLCEnv.lookup?_bindValSymsEnv_backVar, lookup?_setList_of_not_mem _ _ hnot_b, hn_eq]
  · dsimp only [ρ_abs]; rw [HLLCEnv.lookup?_bindValSymsEnv_backVar]
    have hnd_bv : (As.map fun B => backVar B.absId).Nodup := nodup_backVar_map hAs_nd
    refine lookup?_setList_zip_nodup hnd_bv (by simp [hlen]) (backVar p.1.absId, p.2)
      (mem_zip_backVar_of_mem_zip hp)

private theorem exists_mem_zip_of_mem_left {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → ∀ x ∈ xs, ∃ y, (x, y) ∈ xs.zip ys
  | [], [], _, _, hx => by cases hx
  | x :: xs, y :: ys, hlen, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, .head _⟩
    · obtain ⟨b, hb⟩ := exists_mem_zip_of_mem_left (Nat.succ.inj hlen) a ha'
      exact ⟨b, .tail _ hb⟩

private theorem callSymbolic_rho_upd_and_final_facts {Ω_n Ω_abs : LLBCSharp.State}
    {fd : FunDecl} {As : List RegionAbs} {v_out v_p : Val} {u : Unnamed} {dest : Place}
    {ρ₀ ρ_n ρ_pre : HLLCEnv} {hv_p hv_ret hv_upd : HLLC.Val} {backHVs : List HLLC.Val}
    (habs : Ω_abs = Ω_n.pushAbsList As) (hrho₀ : ρ₀.NoTmpVars)
    (hchg_n : ∀ x, ρ_n.lookup? x ≠ ρ₀.lookup? x → ∃ σ, x = symVar σ ∧ Ω_n.FreshSym σ)
    (hp_pre : ρ_pre = if v_p.isBot = Bool.true then ρ₀ else ρ₀.set (anonVar u) hv_p)
    (hv_exp_sym : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ)
    (hAs_sym_exp : ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, w.containsSym σ = Bool.true →
      (v_out.expandShrLoans As).containsSym σ = Bool.true)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hlen_r : As.length = fd.regions.length)
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0))
    (hu_none : Ω_abs (.unnamed u) = none) :
    let hasMut := fd.hasMutSignature
    let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
    let defaultBackHV : RegionAbs → HLLC.Val := fun A =>
      .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))
    let effBackHVs := if hasMut then backHVs else As.map defaultBackHV
    let ρ_abs := bindValSymsEnv (v_out.expandShrLoans As) hv_ret
      (setList ρ_n ((As.map fun A => backVar A.absId).zip effBackHVs))
    let ρ_upd := bindValSymsEnv (v_out.expandShrLoans As) hv_ret
      (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))
    let ρ₃ := ρ_upd.set (progVar dest.rootVar) hv_upd
    let ρ_pre_final := if hasMut then ρ₃ else setList ρ₃ (As.map fun A => (backVar A.absId, defaultBackHV A))
    let ρ_final := ρ_pre_final.erase (tmpVar 0)
    (ρ_upd.lookup? (progVar dest.rootVar) = ρ₀.lookup? (progVar dest.rootVar)) ∧
    (∀ σ, Ω_n.containsSym σ → ρ_upd.lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) ∧
    (∀ k : HLLC.Expr, k.hasVar (tmpVar 0) = Bool.false → k.substMany ρ_pre_final = k.substMany ρ_final) ∧
    ρ_final.NoTmpVars ∧
    (ρ_final.lookup? (progVar dest.rootVar) = some hv_upd) ∧
    (v_p.isBot = Bool.false → ρ_final.lookup? (anonVar u) = some hv_p) ∧
    (∀ σ, ¬ Ω_abs.FreshSym σ → ρ_final.lookup? (symVar σ) = ρ_abs.lookup? (symVar σ)) ∧
    (∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true →
      ρ_final.lookup? (symVar σ) = ρ_abs.lookup? (symVar σ)) ∧
    (∀ id' u', Ω_abs id' = some u' → id' ≠ .var dest.rootVar → u'.isBot = Bool.false →
      ρ_final.lookup? (identToHLLC id') = ρ_abs.lookup? (identToHLLC id')) ∧
    (∀ A ∈ Ω_abs.abs, ρ_final.lookup? (backVar A.absId) = ρ_abs.lookup? (backVar A.absId)) := by
  intro hasMut backVars defaultBackHV effBackHVs ρ_abs ρ_upd ρ₃ ρ_pre_final ρ_final
  have hlen_eff : As.length = effBackHVs.length := by
    cases hm : hasMut
    · simp [effBackHVs, hm]
    · dsimp only [effBackHVs]; rw [ite_eq_left hm]; rw [ite_eq_left (by simpa [hasMut] using hm)] at hlen_b; exact hlen_r.trans hlen_b.symm
  have hρ_abs := callSymbolic_rho_abs_facts (dest := dest) (hv_ret := hv_ret) hrho₀ hchg_n
    hv_exp_sym hAs_nd hAs_fresh hlen_eff
  have hpre_ne : ∀ y, y ≠ anonVar u → ρ_pre.lookup? y = ρ₀.lookup? y := fun y hy => by
    rw [hp_pre]; split <;> simp [HLLCEnv.lookup?_set, hy]
  have h_not_tb : ∀ y, y ≠ tmpVar 0 → (∀ B ∈ As, y ≠ backVar B.absId) →
      (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs))).lookup? y = ρ_pre.lookup? y :=
    fun y hy0 hyb => lookup?_setList_of_not_mem _ _ fun hm => by
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := List.mem_map.mp hm
      have hk' := (List.of_mem_zip hk).1
      rcases List.mem_cons.mp hk' with rfl | hrest
      · exact hy0 rfl
      · cases hm' : hasMut <;> simp only [backVars, hm', ↓reduceIte, Bool.false_eq_true] at hrest
        · cases hrest
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hrest; exact hyb B hB rfl
  have h_not_def : ∀ (ρ' : HLLCEnv) y, (∀ B ∈ As, y ≠ backVar B.absId) →
      (setList ρ' (As.map fun A => (backVar A.absId, defaultBackHV A))).lookup? y = ρ'.lookup? y :=
    fun ρ' y hyb => lookup?_setList_of_not_mem _ _ fun hm => by
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := List.mem_map.mp hm
      obtain ⟨B, hB, hbk⟩ := List.mem_map.mp hk; exact hyb B hB (Prod.ext_iff.mp hbk).1.symm
  have h_pre_fin : ∀ y, (∀ B ∈ As, y ≠ backVar B.absId) → ρ_pre_final.lookup? y = ρ₃.lookup? y := fun y hyb => by
    cases hm : hasMut
    · simp only [ρ_pre_final, hm, Bool.false_eq_true, ↓reduceIte]; exact h_not_def ρ₃ y hyb
    · simp only [ρ_pre_final, hm, ↓reduceIte]
  have hupd_id : ∀ id : Ident,
      ρ_upd.lookup? (identToHLLC id) = ρ_pre.lookup? (identToHLLC id) := fun id => by
    dsimp only [ρ_upd]; rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ (fun σ _ => identToHLLC_ne_symVar id σ)]
    exact h_not_tb _ (identToHLLC_ne_tmpVar id 0) (fun B _ => identToHLLC_ne_backVar id B.absId)
  have hupd_sym_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_upd.lookup? (symVar σ) = ρ₀.lookup? (symVar σ) := fun σ hnf_n => by
    have hnot_v : ∀ σ' ∈ (v_out.expandShrLoans As).allSyms, symVar σ ≠ symVar σ' := fun σ' hm heq => by
      rw [symVar_inj.mp heq] at hnf_n; exact hnf_n (hv_exp_sym σ' (Val.containsSym_iff_mem_allSyms.mpr hm))
    dsimp only [ρ_upd]; rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ hnot_v,
      h_not_tb _ (symVar_ne_tmpVar σ 0) (fun B _ => symVar_ne_backVar σ B.absId),
      hpre_ne _ (symVar_ne_anonVar σ u)]
  have hfin_exp_sym : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true →
      ρ_final.lookup? (symVar σ) = ρ_abs.lookup? (symVar σ) := fun σ hc => by
    dsimp only [ρ_final]
    rw [HLLCEnv.lookup?_erase, ite_eq_right (symVar_ne_tmpVar σ 0),
      h_pre_fin _ (fun B _ => symVar_ne_backVar σ B.absId)]
    dsimp only [ρ₃, ρ_upd]; rw [HLLCEnv.lookup?_set, ite_eq_right (progVar_ne_symVar dest.rootVar σ).symm,
      lookup?_bindValSymsEnv_congr_sym hc]
    exact (hρ_abs.2.2.2.2.1 σ hc).symm
  have hmem_zip_map : ∀ {α β : Type} (f : α → β) (xs : List α) {a : α}, a ∈ xs → (a, f a) ∈ xs.zip (xs.map f) := by
    intro _ _ f xs a ha
    induction xs with
    | nil => cases ha
    | cons x xs ih => exact (List.mem_cons.mp ha).elim (fun h => h ▸ .head _) (fun h => .tail _ (ih h))
  refine ⟨(hupd_id (.var dest.rootVar)).trans (hpre_ne _ (progVar_ne_anonVar dest.rootVar u)),
    fun σ hc => hupd_sym_nf σ (fun hf => hf hc), fun k hk => substMany_congr_lookup fun y hy => ?_,
    fun idx => ?_, ?_, fun hnb => ?_, fun σ hnf => ?_, hfin_exp_sym, fun id' u' hg hne hnb => ?_,
    fun A hA => ?_⟩
  · by_cases hy0 : y = tmpVar 0
    · subst hy0; rw [hk] at hy; cases hy
    · simp [ρ_final, HLLCEnv.lookup?_erase, hy0]
  · cases idx with
    | zero => simp [ρ_final]
    | succ n =>
      have hne0 : tmpVar (n + 1) ≠ tmpVar 0 := mt tmpVar_inj.mp (by omega)
      simp only [ρ_final, HLLCEnv.lookup?_erase, ite_eq_right hne0,
        h_pre_fin _ (fun B _ => (backVar_ne_tmpVar B.absId _).symm),
        ρ₃, HLLCEnv.lookup?_set, ite_eq_right (progVar_ne_tmpVar dest.rootVar _).symm,
        ρ_upd, lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ (fun σ _ => (symVar_ne_tmpVar σ _).symm),
        h_not_tb _ hne0 (fun B _ => (backVar_ne_tmpVar B.absId _).symm),
        hpre_ne _ (anonVar_ne_tmpVar u _).symm, hrho₀ (n + 1)]
  · dsimp only [ρ_final]
    rw [HLLCEnv.lookup?_erase, ite_eq_right (progVar_ne_tmpVar dest.rootVar 0),
      h_pre_fin _ (fun B _ => progVar_ne_backVar dest.rootVar B.absId)]
    dsimp only [ρ₃]; rw [HLLCEnv.lookup?_set, ite_eq_left rfl]
  · dsimp only [ρ_final]
    rw [HLLCEnv.lookup?_erase, ite_eq_right (anonVar_ne_tmpVar u 0),
      h_pre_fin _ (fun B _ => anonVar_ne_backVar u B.absId)]
    dsimp only [ρ₃]; rw [HLLCEnv.lookup?_set, ite_eq_right (progVar_ne_anonVar dest.rootVar u).symm]
    change ρ_upd.lookup? (identToHLLC (.unnamed u)) = some hv_p
    rw [hupd_id (.unnamed u), hp_pre, ite_eq_right (Bool.eq_false_iff.mp hnb)]
    dsimp only [identToHLLC]; rw [HLLCEnv.lookup?_set, ite_eq_left rfl]
  · cases hc : (v_out.expandShrLoans As).containsSym σ with
    | true => exact hfin_exp_sym σ hc
    | false =>
      have hnf_n : ¬ Ω_n.FreshSym σ := fun hfr_n => hnf fun hcon => by
        rw [habs] at hcon
        rcases hcon with ⟨id, v, hg, hcs⟩ | ⟨A, hA, hcs⟩
        · exact hfr_n (.inl ⟨id, v, hg, hcs⟩)
        · rcases List.mem_append.mp hA with h₁ | h₂
          · exact hfr_n (.inr ⟨A, h₁, hcs⟩)
          · simp only [RegionAbs.containsSym, List.any_eq_true] at hcs
            obtain ⟨w, hw, hws⟩ := hcs
            rw [hAs_sym_exp A h₂ w hw σ hws] at hc; cases hc
      dsimp only [ρ_final]
      rw [HLLCEnv.lookup?_erase, ite_eq_right (symVar_ne_tmpVar σ 0),
        h_pre_fin _ (fun B _ => symVar_ne_backVar σ B.absId)]
      dsimp only [ρ₃]; rw [HLLCEnv.lookup?_set, ite_eq_right (progVar_ne_symVar dest.rootVar σ).symm,
        hupd_sym_nf σ hnf_n]
      exact ((hρ_abs.2.1 σ hnf_n).1.trans (hρ_abs.2.1 σ hnf_n).2).symm
  · have hne_u : identToHLLC id' ≠ anonVar u := fun heq => by
      have : id' = .unnamed u := identToHLLC_inj.mp heq
      subst this; rw [hu_none] at hg; cases hg
    have hne_d : identToHLLC id' ≠ progVar dest.rootVar := fun heq => hne (identToHLLC_inj.mp heq)
    dsimp only [ρ_final]
    rw [HLLCEnv.lookup?_erase, ite_eq_right (identToHLLC_ne_tmpVar id' 0),
      h_pre_fin _ (fun B _ => identToHLLC_ne_backVar id' B.absId)]
    dsimp only [ρ₃]; rw [HLLCEnv.lookup?_set, ite_eq_right hne_d, hupd_id id', hpre_ne _ hne_u]
    exact (hρ_abs.2.2.1 id').symm
  · rw [habs] at hA
    rcases List.mem_append.mp hA with hA_n | hA_As
    · have hyb : ∀ B ∈ As, backVar A.absId ≠ backVar B.absId := fun B hB heq =>
        hAs_fresh B hB (backVar_inj.mp heq ▸ List.mem_map_of_mem hA_n)
      dsimp only [ρ_final]
      rw [HLLCEnv.lookup?_erase, ite_eq_right (backVar_ne_tmpVar A.absId 0), h_pre_fin _ hyb]
      dsimp only [ρ₃, ρ_upd]
      rw [HLLCEnv.lookup?_set, ite_eq_right (progVar_ne_backVar dest.rootVar A.absId).symm,
        HLLCEnv.lookup?_bindValSymsEnv_backVar,
        h_not_tb _ (backVar_ne_tmpVar A.absId 0) hyb, hpre_ne _ (anonVar_ne_backVar u A.absId).symm]
      exact (hρ_abs.2.2.2.1 A hA_n).symm
    · have hnd_bv := nodup_backVar_map hAs_nd
      simp only [ρ_final, HLLCEnv.lookup?_erase, ite_eq_right (backVar_ne_tmpVar A.absId 0)]
      cases hm : hasMut
      · simp only [ρ_pre_final, hm, Bool.false_eq_true, ↓reduceIte,
          map_pair_eq_zip_map (fun A : RegionAbs => backVar A.absId) defaultBackHV As]
        have heq1 := lookup?_setList_zip_nodup (ρ₀ := ρ₃) hnd_bv (by simp)
          (backVar A.absId, defaultBackHV A) (mem_zip_backVar_of_mem_zip (hmem_zip_map defaultBackHV As hA_As))
        have heq2 := hρ_abs.2.2.2.2.2.1 (A, defaultBackHV A) (by
          simp only [effBackHVs, hm, Bool.false_eq_true, ↓reduceIte]; exact hmem_zip_map defaultBackHV As hA_As)
        exact heq1.trans heq2.symm
      · obtain ⟨hv, hmem⟩ := exists_mem_zip_of_mem_left (by
          simpa [effBackHVs, hm] using hlen_eff) A hA_As
        have heq2 := hρ_abs.2.2.2.2.2.1 (A, hv) (by simpa [effBackHVs, hm] using hmem)
        simp only [ρ_pre_final, hm, ↓reduceIte, ρ₃, HLLCEnv.lookup?_set,
          ite_eq_right (progVar_ne_backVar dest.rootVar A.absId).symm,
          ρ_upd, HLLCEnv.lookup?_bindValSymsEnv_backVar,
          backVars, List.zip_cons_cons, setList_cons]
        have heq1 := lookup?_setList_zip_nodup (ρ₀ := ρ_pre.set (tmpVar 0) hv_ret) hnd_bv
          (by dsimp only [hasMut] at hm; simp only [hm, ↓reduceIte] at hlen_b; simp [hlen_r, hlen_b])
          (backVar A.absId, hv) (mem_zip_backVar_of_mem_zip hmem)
        exact heq1.trans heq2.symm

private theorem OwnIntermWith.fresh_none_all {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    ∀ ls : List LLBCSharp.Loan, (∀ ℓ ∈ ls, Ω.FreshLoan ℓ) → (∀ ℓ ∈ ls, qTargets ℓ = none) →
      OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
        OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ∗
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
    ∀ {argVals : List Val} {paramTys : List Ty} {arg_llbcs : List LLBC.Val},
      (∀ v ∈ argVals, ∀ ℓ ∈ pairs.map Prod.fst, v.containsLoan ℓ = Bool.false) →
      List.Forall₂ (fun v_τ v_l => ∀ u_in, ProjInput r v_τ.1 v_τ.2 u_in →
        List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
          (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2 v_l))
        (argVals.zip paramTys) arg_llbcs →
      List.Forall₂ (fun v_τ v_l => ∀ u_in, ProjInput r v_τ.1 v_τ.2 u_in →
        List.Forall₂ (fun p q => overrideLoanMap L pairs p.1 = q.1 ∧ p.2 = q.2)
          (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2 v_l))
        (argVals.zip paramTys) arg_llbcs
  | [], _, _, _, .nil => .nil
  | _ :: _, [], _, _, .nil => .nil
  | _ :: _, _ :: _, [], _, h => by cases h
  | v :: vs, τ :: τs, vl :: vls, hdisj, .cons hhd htl =>
    .cons (fun u_in hpi => forall₂_overrideLoanMap_aux (hdisj v (.head _))
      (fun q hq => ProjInput.containsLoan_of_borrowMut hpi q hq) (hhd u_in hpi))
      (callSymbolic_borrowMut_override (fun w hw => hdisj w (.tail _ hw)) htl)

private theorem mem_map_zip_of_mem_zip {α β γ : Type} (f : α → γ) :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → (f p.1, p.2) ∈ (xs.map f).zip ys
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact .head _
    · exact .tail _ (mem_map_zip_of_mem_zip f h')

private theorem exists_mem_zip_of_mem_right {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → ∀ y ∈ ys, ∃ x, (x, y) ∈ xs.zip ys
  | [], [], _, _, hy => by cases hy
  | x :: xs, y :: ys, hlen, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨x, .head _⟩
    · obtain ⟨a, ha⟩ := exists_mem_zip_of_mem_right (Nat.succ.inj hlen) b hb'
      exact ⟨a, .tail _ ha⟩

private theorem mem_zip_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) {a : α}, a ∈ xs → (a, f a) ∈ xs.zip (xs.map f)
  | [], _, ha => by cases ha
  | x :: xs, a, ha => (List.mem_cons.mp ha).elim (fun h => h ▸ .head _) (fun h => .tail _ (mem_zip_map f xs h))

private theorem callSymbolic_translate_upd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {f f_loan : FracMap}
    {Ω₀ Ω_n : LLBCSharp.State} {dest : Place} {h : Hole} {v_root v_p : Val}
    {v_llbc : LLBC.Val} {hv_root hv_ret : HLLC.Val} {ρ_abs ρ_upd : HLLCEnv}
    (hstep : EnvStepRel Ω₀ Ω_n) (hres : ResolvePlace Ω_n .mut dest h)
    (hroot : Ω_n (.var dest.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hρ_root : v_root.isBot = Bool.false → ρ_abs.lookup? (progVar dest.rootVar) = some hv_root)
    (hρ_upd_prog : ρ_upd.lookup? (progVar dest.rootVar) = ρ_abs.lookup? (progVar dest.rootVar))
    (hρ_upd_sym : ∀ σ, Ω_n.containsSym σ → ρ_upd.lookup? (symVar σ) = ρ_abs.lookup? (symVar σ))
    (hρ_upd_tmp0 : ρ_upd.lookup? (tmpVar 0) = some hv_ret) :
    OwnValLoanFrac (GF := GF) L' S ρ_abs f f_loan v_root v_llbc hv_root ⊢
      OwnValLoanFrac L' S ρ_abs f f_loan v_root v_llbc hv_root ∗
      ⌜∃ hv_upd : HLLC.Val, hllcValUpdate? hv_root (holeToValHole h) hv_ret = some hv_upd ∧
        ∀ Φ' : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog_hllc ((translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))).substMany ρ_upd) Φ' =
            iprop(|={E}=> Φ' (.val hv_upd))⌝ := by
  by_cases hrbot : v_root.isBot = Bool.true
  · have hh_here : holeToValHole h = .here := by
      cases hvh : holeToValHole h with
      | here => rfl
      | step vh' δ => cases v_root with
        | bot _ => rw [hvh, val_lookup_bot_step] at hv_look; cases hv_look
        | _ => cases hrbot
    obtain ⟨τp, hp_var, _⟩ := callSymbolic_resolvePlace_here_eq_var hres hh_here
    iintro Hv; isplitl [Hv]; · iexact Hv
    · ipureintro; refine ⟨hv_ret, by rw [hh_here]; rfl, fun Φ' => ?_⟩
      rw [hp_var]; dsimp only [translatePlaceUpdate]
      dsimp only [HLLC.Iris.wpM]; rw [substMany_var_of_lookup?_some hρ_upd_tmp0, HLLC.Iris.wpWith_val]
  · have hnb := Bool.eq_false_iff.mpr hrbot
    have hρ_a := hρ_root hnb
    exact (BI.and_intro .rfl ((BI.exists_intro f_loan).trans
      (OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
        ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF) E prog_hllc hm hstep hres
          (by decide) hroot (hρ_upd_prog.trans hρ_a) hρ_a hρ_upd_sym (fun Φ' => by
            dsimp only [HLLC.Iris.wpM]; rw [substMany_var_of_lookup?_some hρ_upd_tmp0, HLLC.Iris.wpWith_val]))))).trans
      BI.persistent_and_sep_mp

private theorem val_containsSym_of_lookup_stmt {v u : Val} {σ : SymId} :
    ∀ (vh : ValHole), v.lookup vh = some u → u.containsSym σ = Bool.true → v.containsSym σ = Bool.true
  | .here, hl, hc => by simp only [Val.lookup] at hl; cases hl; exact hc
  | .step vh δ, hl, hc => by
    cases δ <;> simp only [Val.lookup] at hl
    all_goals
      cases hup : v.lookup vh with
      | none => rw [hup] at hl; cases hl
      | some w =>
        rw [hup] at hl
        refine val_containsSym_of_lookup_stmt vh hup ?_
        cases w <;> simp at hl
        all_goals try (subst hl; simp [Val.containsSym, hc])

private theorem val_containsSym_update_stmt {σ : SymId} :
    ∀ {vh : ValHole} {v w v' : Val},
      v.update vh w = some v' → v'.containsSym σ = Bool.true →
      v.containsSym σ = Bool.true ∨ w.containsSym σ = Bool.true
  | .here, _, _, _, hupd, hc => by simp only [Val.update, Option.some.injEq] at hupd; subst hupd; exact .inr hc
  | .step vh δ, v, w, v', hupd, hc => by
    cases δ with
    | fst =>
      dsimp only [Val.update] at hupd; split at hupd <;> try cases hupd
      rename_i v₀ v₁ hlk
      rcases val_containsSym_update_stmt hupd hc with hv | hpw
      · exact .inl hv
      · simp only [Val.containsSym, Bool.or_eq_true] at hpw
        exact hpw.elim .inr fun hv₁ => .inl (val_containsSym_of_lookup_stmt vh hlk (by simp [Val.containsSym, hv₁]))
    | snd =>
      dsimp only [Val.update] at hupd; split at hupd <;> try cases hupd
      rename_i v₀ v₁ hlk
      rcases val_containsSym_update_stmt hupd hc with hv | hpw
      · exact .inl hv
      · simp only [Val.containsSym, Bool.or_eq_true] at hpw
        exact hpw.elim (fun hv₀ => .inl (val_containsSym_of_lookup_stmt vh hlk (by simp [Val.containsSym, hv₀]))) .inr
    | left | right | borrowMut | loanShr =>
      dsimp only [Val.update] at hupd; split at hupd <;> try cases hupd
      simpa [Val.containsSym] using val_containsSym_update_stmt hupd hc

/-! ### General (shared-reference) call: argument extraction -/

private theorem llbcShrLeaves_eq_nil_of_hasBorrows_false {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    ∀ (v_llbc : LLBC.Val) (hv : HLLC.Val), llbcShrLeaves τ v_llbc hv = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    intro v_llbc hv
    cases v_llbc <;> cases hv <;> simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | ref _ _ _ => simp [Ty.hasBorrows] at h
  | bool | int | unit | rawPtr _ _ => intro v_llbc hv; cases v_llbc <;> rfl
  | sum _ _ _ _ => intro v_llbc hv; cases v_llbc <;> rfl
  | refMut _ _ _ => intro v_llbc hv; cases v_llbc <;> rfl

private theorem valMatchesLLBC_ownPlainValTy_of_hasPlainTy {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hp : v.hasPlainTy τ = Bool.true) (hm : ValMatchesLLBC L S ρ v v_llbc hv) :
    OwnPlainValTy τ v_llbc hv := by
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

private theorem projInput_flatten_nil_of_hasBorrows_false {r : RegionVar} {v : Val} {τ : Ty}
    {u_in : Val} (hpi : ProjInput r v τ u_in) (h : τ.hasBorrows = Bool.false) :
    u_in.flattenProjInput = [] := by
  induction hpi with
  | ignore _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Val.flattenProjInput, ih₀ h.1, ih₁ h.2]
  | shared _ | «mut» _ => simp [Ty.hasBorrows] at h

private theorem forall₂_nil_left_eq {α β : Type} {R : α → β → Prop} {ys : List β}
    (h : List.Forall₂ R [] ys) : ys = [] := by cases h; rfl

/-- Per-argument extraction for a general call: a well-typed argument's ownership splits into
    its signature matching facts and the raw shared-borrow tokens of its shared leaves. -/
private theorem ownValFrac_wellTypedArg_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Ω : LLBCSharp.State} {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ_s : HLLCEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ_s v_shr u_pl hv_s)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) {v : Val} {τ : Ty}
    (hwt : WellTypedArg Ω regions v τ) :
    ∀ {f : FracMap} {v_llbc : LLBC.Val} {hv : HLLC.Val},
      OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
        ∃ shrs : List (RegionVar × Loan × PosFrac × LLBC.Val),
          ⌜TyMatchesLLBC τ v_llbc hv ∧
            ShrTokMatch (shrs.map fun x => (x.1, L x.2.1, x.2.2)) (llbcShrLeaves τ v_llbc hv) ∧
            f = shrFold shrs ∧
            (∀ r u_in, ProjInput r v τ u_in →
              List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
                (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r τ v_llbc)) ∧
            (∀ r u_in, ProjInput r v τ u_in → ∀ ℓ,
              (u_in.flattenProjInput.any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
                ∃ x ∈ shrs, x.1 = r ∧ x.2.1 = ℓ) ∧
            (∀ x ∈ shrs, x.1 ∈ regions ∧ Ω.containsLoanShr x.2.1 ∧
              ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))⌝ ∗
          rawShrTokBag (shrs.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  induction hwt with
  | @symbolic v τ hnoBor hplain _ hty =>
    intro f v_llbc hv
    iintro H
    icases OwnValFrac.ownPlainValTy_of_hasPlainTy (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) $$ H with
      ⟨%hpt, %hf⟩
    iexists []
    isplitl []
    · ipureintro
      refine ⟨.plain hnoBor hpt, ?_, hf, fun r u_in hpi => ?_, fun r u_in hpi ℓ => ?_, fun _ hx => nomatch hx⟩
      · rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnoBor]; exact .nil
      · rw [projInput_flatten_nil_of_hasBorrows_false hpi hnoBor, llbcLoansAt_eq_nil_of_hasBorrows_false hnoBor]
        exact .nil
      · simp [projInput_flatten_nil_of_hasBorrows_false hpi hnoBor]
    · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  | @pair v₀ v₁ τ₀ τ₁ _ _ ih₀ ih₁ =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac]
    iintro ⟨%fl, %u₀, %u₁, %hv₀, %hv₁, %f₀, %f₁, %fl₀, %fl₁, ⟨%hveq, %hheq, %hfeq, _⟩, H₀, H₁⟩
    subst hveq hheq hfeq
    icases ((BI.exists_intro fl₀).trans ih₀) $$ H₀ with ⟨%s₀, ⟨%ht₀, %hm₀, %hf₀, %hpi₀, %hsh₀, %hmem₀⟩, Hb₀⟩
    icases ((BI.exists_intro fl₁).trans ih₁) $$ H₁ with ⟨%s₁, ⟨%ht₁, %hm₁, %hf₁, %hpi₁, %hsh₁, %hmem₁⟩, Hb₁⟩
    iexists s₀ ++ s₁
    isplitl []
    · ipureintro
      refine ⟨.pair ht₀ ht₁, ?_, by rw [hf₀, hf₁, shrFold_append], fun r u_in hpi => ?_,
        fun r u_in hpi ℓ => ?_, fun x hx => (List.mem_append.mp hx).elim (hmem₀ x) (hmem₁ x)⟩
      · simp only [llbcShrLeaves, List.map_append]; exact List.Forall₂.append hm₀ hm₁
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have e₀ := forall₂_nil_left_eq (hpi₀ r _ (.ignore hnoReg.1))
          have e₁ := forall₂_nil_left_eq (hpi₁ r _ (.ignore hnoReg.2))
          simp only [Val.flattenProjInput, List.flatMap_nil, llbcLoansAt, e₀, e₁, List.append_nil]
          exact .nil
        | pair hp₀ hp₁ =>
          simp only [Val.flattenProjInput, List.flatMap_append, llbcLoansAt]
          exact List.Forall₂.append (hpi₀ r _ hp₀) (hpi₁ r _ hp₁)
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnoReg
          have e₀ := hsh₀ r _ (.ignore hnoReg.1) ℓ
          have e₁ := hsh₁ r _ (.ignore hnoReg.2) ℓ
          simp only [Val.flattenProjInput, List.any_nil, Bool.false_eq_true, false_iff] at e₀ e₁ ⊢
          rintro ⟨x, hx, h1, h2⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact e₀ ⟨x, hx, h1, h2⟩
          · exact e₁ ⟨x, hx, h1, h2⟩
        | pair hp₀ hp₁ =>
          simp only [Val.flattenProjInput]
          rw [List.any_append, Bool.or_eq_true, hsh₀ r _ hp₀ ℓ, hsh₁ r _ hp₁ ℓ]
          constructor
          · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
            · exact ⟨x, List.mem_append_left _ hx, h⟩
            · exact ⟨x, List.mem_append_right _ hx, h⟩
          · rintro ⟨x, hx, h⟩
            rcases List.mem_append.mp hx with hx | hx
            · exact .inl ⟨x, hx, h⟩
            · exact .inr ⟨x, hx, h⟩
    · rw [List.map_append]; iapply (rawShrTokBag_append _ _).mpr
      isplitl [Hb₀]; · iexact Hb₀
      · iexact Hb₁
  | @shared ℓ ρ' τ h_loan v_shr hmem_reg hnoBor hloan hplain _ hty =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac]
    iintro ⟨%fl, %q, %a_pl, %u_pl, %hv_s, ⟨%hveq, %hS, %hheq, %hfeq, _⟩, Hshr, Haddr⟩
    subst hveq hheq hfeq
    have hfind := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ) hloan (hall.uniqueAbsIn h_loan)
    obtain ⟨u', hv', hS', hm'⟩ := hval ℓ v_shr hfind
    rw [hS] at hS'; cases hS'
    have hpt := valMatchesLLBC_ownPlainValTy_of_hasPlainTy (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩) hm'
    iexists [(ρ', ℓ, q, u_pl)]
    isplitl []
    · ipureintro
      refine ⟨.shr hnoBor, List.Forall₂.cons ⟨rfl, rfl, hpt, hpt.sizeof_eq⟩ List.Forall₂.nil, ?_,
        fun r u_in hpi => ?_, fun r u_in hpi ℓ' => ?_, fun x hx => ?_⟩
      · simp only [shrFold, List.foldr_cons, List.foldr_nil, FracMap.add_empty]
      · cases hpi <;> exact .nil
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          simp only [Val.flattenProjInput, List.any_nil, Bool.false_eq_true, false_iff]
          rintro ⟨x, hx, h1, -⟩
          rw [List.mem_singleton] at hx; subst hx; exact hnoReg.1 h1.symm
        | shared _ =>
          simp only [Val.flattenProjInput, List.any_cons, List.any_nil, Bool.or_false,
            Val.containsBorrowShrRes, beq_iff_eq, List.mem_singleton]
          constructor
          · intro h; exact ⟨_, rfl, rfl, h.symm⟩
          · rintro ⟨x, rfl, -, h⟩; exact h.symm
      · rw [List.mem_singleton] at hx; subst hx
        exact ⟨hmem_reg, state_containsLoanShr_of_findSharedLoanVal? hfind, _, hS⟩
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr Haddr]
      · iexists a_pl; isplitl [Hshr]; · iexact Hshr
        · iexact Haddr
      · ipureintro; trivial
  | @«mut» ℓ v₀ ρ' τ _ hnoBor hplain _ hty =>
    intro f v_llbc hv
    dsimp only [OwnValFrac, OwnValLoanFrac]
    iintro ⟨%fl, %v_in, %hveq, H⟩
    subst hveq
    icases ((BI.exists_intro fl).trans
      (OwnValFrac.ownPlainValTy_of_hasPlainTy (Val.hasPlainTy_iff.mpr ⟨hplain, hty⟩))) $$ H with
      ⟨%hpt, %hf⟩
    iexists []
    isplitl []
    · ipureintro
      refine ⟨.mut hnoBor hpt, List.Forall₂.nil, hf, fun r u_in hpi => ?_, fun r u_in hpi ℓ' => ?_,
        fun _ hx => nomatch hx⟩
      · cases hpi with
        | ignore hnoReg =>
          simp only [Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoReg
          have hne : (ρ' == r) = false := beq_eq_false_iff_ne.mpr (fun h => hnoReg.1 h.symm)
          simp [Val.flattenProjInput, llbcLoansAt, hne]
        | «mut» _ =>
          simp only [Val.flattenProjInput, List.flatMap_cons, List.flatMap_nil, activeBorrowMutTys,
            List.append_nil, llbcLoansAt, beq_self_eq_true, ↓reduceIte, Val.ty]
          exact .cons ⟨rfl, rfl⟩ .nil
      · cases hpi <;> simp [Val.flattenProjInput, Val.containsBorrowShrRes]
    · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial

/-- List-level extraction for the arguments of a general call (shape of `evalArgs_sound`). -/
private theorem callArgs_extract {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Ω : LLBCSharp.State} {regions : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ_s : HLLCEnv}
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ_s v_shr u_pl hv_s)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) :
    ∀ {vs : List Val} {τs : List Ty}, List.Forall₂ (WellTypedArg Ω regions) vs τs →
    ∀ {fs : List FracMap} {llbcs : List LLBC.Val} {hvs : List HLLC.Val} {pls : List PL.PLVal}
      {us : List LLBC.Unnamed},
      fs.length = vs.length → llbcs.length = vs.length → hvs.length = vs.length →
      pls.length = vs.length → us.length = vs.length →
      ([∗list] p ∈ vs.zip (fs.zip (llbcs.zip (hvs.zip (pls.zip us)))),
        LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon p.2.2.1) ∗
        (∃ ρ_arg, OwnValFrac (GF := GF) L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1)) ⊢
      ∃ shrs : List (RegionVar × Loan × PosFrac × LLBC.Val),
        ⌜List.Forall₂ (fun τ v_hv => TyMatchesLLBC τ v_hv.1 v_hv.2) τs (llbcs.zip hvs) ∧
          ShrTokMatch (shrs.map fun x => (x.1, L x.2.1, x.2.2))
            ((τs.zip (llbcs.zip hvs)).flatMap fun q => llbcShrLeaves q.1 q.2.1 q.2.2) ∧
          (∀ acc, fs.foldl FracMap.add acc = FracMap.add acc (shrFold shrs)) ∧
          (∀ r, List.Forall₂ (fun v_τ v_l => ∀ u_in, ProjInput r v_τ.1 v_τ.2 u_in →
              List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
                (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2 v_l))
            (vs.zip τs) llbcs) ∧
          (∀ r us_in, ProjInputs r vs τs us_in → ∀ ℓ,
            ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
              ∃ x ∈ shrs, x.1 = r ∧ x.2.1 = ℓ) ∧
          (∀ x ∈ shrs, x.1 ∈ regions ∧ Ω.containsLoanShr x.2.1 ∧
            ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))⌝ ∗
        ([∗list] p ∈ pls.zip (llbcs.zip us),
          LLBC.Iris.HasValConcretizes p.2.1 p.1 ∗ (p.2.2 ↦anon p.2.1)) ∗
        rawShrTokBag (shrs.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  intro vs τs hwts
  induction hwts with
  | nil =>
    intro fs llbcs hvs pls us h1 h2 h3 h4 h5
    simp only [List.length_nil, List.length_eq_zero_iff] at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    iintro _
    iexists []
    isplitl []
    · ipureintro
      refine ⟨.nil, .nil, fun acc => by simp [shrFold], fun r => .nil, fun r us_in hpi ℓ => ?_,
        fun _ hx => nomatch hx⟩
      cases hpi; simp
    · simp only [List.zip_nil_left, List.map_nil]; dsimp only [rawShrTokBag]
      isplitl []
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      · ipureintro; trivial
  | @cons v τ vs' τs' hwt _ ih =>
    intro fs llbcs hvs pls us h1 h2 h3 h4 h5
    cases fs with | nil => simp at h1 | cons f fs' =>
    cases llbcs with | nil => simp at h2 | cons l llbcs' =>
    cases hvs with | nil => simp at h3 | cons hv hvs' =>
    cases pls with | nil => simp at h4 | cons pl pls' =>
    cases us with | nil => simp at h5 | cons u us' =>
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3 h4 h5
    simp only [List.zip_cons_cons]
    iintro ⟨⟨Hconc, Ha, %ρ_arg, Hv⟩, Hrest⟩
    icases ownValFrac_wellTypedArg_extract hval hall huniq hwt $$ Hv with
      ⟨%s₀, ⟨%ht, %hm, %hf, %hpi, %hsh, %hmem₀⟩, Hb₀⟩
    icases ih h1 h2 h3 h4 h5 $$ Hrest with ⟨%s₁, ⟨%ht', %hm', %hf', %hpi', %hsh', %hmem₁⟩, Hl, Hb₁⟩
    iexists s₀ ++ s₁
    isplitl []
    · ipureintro
      refine ⟨.cons ht ht', ?_, fun acc => ?_, fun r => .cons (hpi r) (hpi' r),
        fun r us_in hps ℓ => ?_, fun x hx => (List.mem_append.mp hx).elim (hmem₀ x) (hmem₁ x)⟩
      · simp only [List.flatMap_cons, List.map_append]; exact List.Forall₂.append hm hm'
      · have hf2 : f = shrFold s₀ := hf
        rw [List.foldl_cons, hf' (FracMap.add acc f), hf2, shrFold_append, FracMap.add_assoc]
      · cases hps with | cons hp hps' =>
        rw [List.flatMap_cons, List.any_append, Bool.or_eq_true, hsh r _ hp ℓ, hsh' r _ hps' ℓ]
        constructor
        · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
          · exact ⟨x, List.mem_append_left _ hx, h⟩
          · exact ⟨x, List.mem_append_right _ hx, h⟩
        · rintro ⟨x, hx, h⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact .inl ⟨x, hx, h⟩
          · exact .inr ⟨x, hx, h⟩
    · isplitl [Hconc Ha Hl]
      · isplitl [Hconc Ha]
        · iframe Hconc Ha
        · iexact Hl
      · rw [List.map_append]; iapply (rawShrTokBag_append _ _).mpr
        isplitl [Hb₀]; · iexact Hb₀
        · iexact Hb₁

private theorem callSymbolic_peek_dest {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n : LLBCSharp.State} {ρ₀ ρ_n : HLLCEnv} {dest : Place} {h : Hole} {v_p : Val}
    (henv : EnvMatchesBMap bMap env) (hstep_n : EnvStepRel Ω₀ Ω_n)
    (hchg_n : ∀ x, ρ_n.lookup? x ≠ ρ₀.lookup? x → ∃ σ, x = symVar σ ∧ Ω_n.FreshSym σ)
    (hres_n : ResolvePlace Ω_n .mut dest h) (hlook_n : Ω_n.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω_n ρ_n ⊢
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext Ω_n ρ_n ∗
      ⌜v_p.isBot = Bool.false → ∃ hv_p : HLLC.Val,
        (∃ hv_r, ρ₀.lookup? (progVar dest.rootVar) = some hv_r ∧
          hllcValLookup? hv_r (holeToValHole h) = some hv_p) ∧
        ∀ Φ' : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog_hllc ((translatePlace Ω₀ dest).substMany ρ₀) Φ' =
            iprop(|={E}=> Φ' (.val hv_p))⌝ := by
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
      have hρ_n_eq : ρ_n.lookup? (progVar dest.rootVar) = ρ₀.lookup? (progVar dest.rootVar) :=
        Classical.byContradiction fun hne => by
          obtain ⟨σ, heq, _⟩ := hchg_n _ hne; exact (symVar_ne_progVar σ dest.rootVar).symm heq
      have hρ₀_r : ρ₀.lookup? (progVar dest.rootVar) = some hv_root := hρ_n_eq.symm.trans (hρ_n_r hvr_nb)
      have hv_strip : v_p.stripLoans = v_p := by cases v_p <;> first | rfl | cases hoverwrite
      have hv_nolm : ∀ ℓ τ, v_p.stripLoans ≠ .loanMut ℓ τ := fun ℓ τ heq => by
        rw [hv_strip] at heq; subst heq; cases hoverwrite
      have hsym_eq : ∀ σ, Ω_n.containsSym σ → ρ₀.lookup? (symVar σ) = ρ_n.lookup? (symVar σ) :=
        fun σ hc => Classical.byContradiction fun hne => by
          obtain ⟨σ', heq, hfr⟩ := hchg_n _ (Ne.symm hne); exact hfr (symVar_inj.mp heq ▸ hc)
      icases ((BI.and_intro .rfl ((BI.exists_intro (loanFracsEnv (.var dest.rootVar))).trans
          (OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
            ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog_hllc hm hstep_n hres_n
              (by decide) hget hlook_n (by rw [hv_strip]; exact hnb) hv_nolm hρ₀_r (hρ_n_r hvr_nb)
              hsym_eq)))).trans
          BI.persistent_and_sep_mp) $$ Hv with
        ⟨Hv, %hv_p, %hlu, %hwp_p⟩
      isplitl [Hpt Hv Hclose]
      · iapply Hclose; iframe Hpt Hv
      · ipureintro; intro _; exact ⟨hv_p, ⟨hv_root, hρ₀_r, hlu⟩, hwp_p⟩

private theorem evalArgsEnv_props {m : SymMode} {S₀ S₁ : EnvState} {ops : List Operand} {vs : List Val}
    (h : EvalArgsEnv m S₀ ops vs S₁) :
    EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs ∧
      (∀ y, (∀ σ, y ≠ symVar σ) → S₁.ρ.lookup? y = S₀.ρ.lookup? y) ∧
      (∀ σ, S₁.Ω.containsSym σ → S₀.Ω.containsSym σ ∧
        S₁.ρ.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ)) ∧
      (∀ x, S₁.ρ.lookup? x ≠ S₀.ρ.lookup? x → ∃ σ, x = symVar σ ∧ S₁.Ω.FreshSym σ) := by
  suffices hmain : EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs ∧
      (∀ y, (∀ σ, y ≠ symVar σ) → S₁.ρ.lookup? y = S₀.ρ.lookup? y) ∧
      (∀ σ, S₁.Ω.containsSym σ → S₀.Ω.containsSym σ ∧
        S₁.ρ.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ)) by
    refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2, fun x hne => ?_⟩
    by_cases hex : ∃ σ, x = symVar σ
    · obtain ⟨σ, rfl⟩ := hex
      exact ⟨σ, rfl, fun hc => hne (hmain.2.2.2 σ hc).2⟩
    · exact absurd (hmain.2.2.1 x fun σ heq => hex ⟨σ, heq⟩) hne
  induction h with
  | nil S => exact ⟨EnvStepRel.refl S.Ω, rfl, fun _ _ => rfl, fun _ hc => ⟨hc, rfl⟩⟩
  | @cons S_a S_b S_c _ _ _ _ he₀ _ ih =>
    obtain ⟨hstep₀, habs₀⟩ := EvalOpEnv.envStepRel_and_abs he₀
    refine ⟨EnvStepRel.trans hstep₀ ih.1, ih.2.1.trans habs₀,
      fun y hy => (ih.2.2.1 y hy).trans (EvalOpEnv.lookup?_eq_of_ne_sym he₀ hy),
      fun σ hc => ?_⟩
    obtain ⟨hc_b, hρ_bc⟩ := ih.2.2.2 σ hc
    have hc_a := EvalOpEnv.containsSym_mono_rev he₀ hc_b
    exact ⟨hc_a, hρ_bc.trans (EvalOpEnv.lookup?_symVar_eq_of_containsSym he₀ hc_a)⟩

/-! ### General (shared-reference) call: return value and abstraction synthesis -/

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
  hv : HLLC.Val
  σ : SymId
  τ : Ty

private structure RetSymLeaf where
  σ : SymId
  τ : Ty
  v_llbc : LLBC.Val
  hv : HLLC.Val

private theorem TyMatchesLLBC.inv_pair {τ₀ τ₁ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC (.pair τ₀ τ₁) v_llbc hv) :
    ∃ v₀ v₁ hv₀ hv₁, v_llbc = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      TyMatchesLLBC τ₀ v₀ hv₀ ∧ TyMatchesLLBC τ₁ v₁ hv₁ := by
  cases h with
  | pair hm₀ hm₁ => exact ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩
  | plain hnb hp =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    cases hp with
    | pair hp₀ hp₁ => exact ⟨_, _, _, _, rfl, rfl, .plain hnb.1 hp₀, .plain hnb.2 hp₁⟩

private theorem TyMatchesLLBC.inv_plain {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hnb : τ.hasBorrows = Bool.false) (h : TyMatchesLLBC τ v_llbc hv) :
    OwnPlainValTy τ v_llbc hv := by
  induction h with
  | plain _ hp => exact hp
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    exact .pair (ih₀ hnb.1) (ih₁ hnb.2)
  | «mut» _ _ | shr _ => simp [Ty.hasBorrows] at hnb

private theorem TyMatchesLLBC.inv_mut {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC (.refMut ρ τ) v_llbc hv) :
    ∃ ℓ_pl v_in, v_llbc = .borrowMut ℓ_pl v_in ∧ τ.hasBorrows = Bool.false ∧ OwnPlainValTy τ v_in hv := by
  cases h with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | «mut» hnb hp => exact ⟨_, _, rfl, hnb, hp⟩

private theorem TyMatchesLLBC.inv_shr {ρ : RegionVar} {τ : Ty} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (h : TyMatchesLLBC (.ref ρ τ) v_llbc hv) :
    ∃ ℓ_pl, v_llbc = .borrowShr ℓ_pl ∧ τ.hasBorrows = Bool.false := by
  cases h with
  | plain hnb _ => simp [Ty.hasBorrows] at hnb
  | shr hnb => exact ⟨_, rfl, hnb⟩

private theorem ShrTokMatch.split_append {xs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {l₀ l₁ : List (RegionVar × LLBC.Loan × Ty × HLLC.Val)}
    (h : ShrTokMatch xs (l₀ ++ l₁)) :
    ∃ xs₀ xs₁, xs = xs₀ ++ xs₁ ∧ ShrTokMatch xs₀ l₀ ∧ ShrTokMatch xs₁ l₁ := by
  induction l₀ generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, h⟩
  | cons a l₀ ih =>
    cases h with
    | @cons x _ xs' _ hx hrest =>
      obtain ⟨xs₀, xs₁, rfl, hm₀, hm₁⟩ := ih hrest
      exact ⟨x :: xs₀, xs₁, rfl, .cons hx hm₀, hm₁⟩

private theorem projOutput_valLiveAgree_expandShrLoans {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} (As : List RegionAbs)
    (hout : ProjOutput Ω τ v_out A_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hshr_sym : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ σ τ', w = .sym σ τ') :
    ValLiveAgree (v_out.expandShrLoans As) hv hv := by
  induction hout generalizing v_llbc hv with
  | symbolic _ _ => exact .sym _ _ hv
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨_, _, _, _, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    exact .pair (ih₀ hm₀) (ih₁ hm₁)
  | @shared _ τ₀ _ ℓ₀ _ _ _ =>
    dsimp only [Val.expandShrLoans]
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => exact .borrowShr ℓ₀ τ₀ hv
    | some w => obtain ⟨σ', τ', rfl⟩ := hshr_sym ℓ₀ w hfs; exact .sym σ' τ' hv
  | «mut» _ _ _ => exact .borrowMut _ (.sym _ _ hv)

private structure RetOutBundle (τ : Ty) (v_out : Val) (A_out : RegionVar → List Val)
    (v_llbc : LLBC.Val) (hv : HLLC.Val)
    (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (muts : List RetMutLeaf) (shrs : List RetShrLeaf) (syms : List RetSymLeaf) : Prop where
  shrRets_eq : shrRets = shrs.map fun e => (e.ρ, e.ℓ_pl, e.q, e.u_pl)
  shr_plain : ∀ e ∈ shrs,
    e.τ.hasBorrows = Bool.false ∧ OwnPlainValTy e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof ∧
      (e.σ, e.τ, e.u_pl, e.hv) ∈ syms.map fun s => (s.σ, s.τ, s.v_llbc, s.hv)
  sym_plain : ∀ s ∈ syms,
    s.τ.hasBorrows = Bool.false ∧ OwnPlainValTy s.τ s.v_llbc s.hv ∧ s.v_llbc.sizeof = s.τ.sizeof
  mut_noBor : ∀ m ∈ muts, m.τ.hasBorrows = Bool.false
  mut_out : ∀ r, (A_out r).flatMap activeLoanMutTys =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_out, m.τ)
  mut_llbc : ∀ r, llbcLoansAt r τ v_llbc =
    (muts.filter (fun m => m.ρ == r)).map fun m => (m.ℓ_pl, m.τ)
  out_mem : ∀ r w, w ∈ A_out r ↔
    (∃ e ∈ shrs, e.ρ = r ∧ w = .loanShr e.ℓ_out (.sym e.σ e.τ)) ∨
    (∃ m ∈ muts, m.ρ = r ∧ w = .loanMut m.ℓ_out m.τ)
  sym_occurs : ∀ s ∈ syms, v_out.containsSym s.σ = Bool.true ∨ AbsMap.containsSym A_out s.σ
  muts_out_nodup : (muts.map RetMutLeaf.ℓ_out).Nodup
  shrs_out_nodup : (shrs.map RetShrLeaf.ℓ_out).Nodup
  out_mut_shr_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out
  syms_nodup : (syms.map RetSymLeaf.σ).Nodup
  bind_syms : ∀ (As : List RegionAbs) (ρ : HLLCEnv),
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some (.sym e.σ e.τ)) →
    (∀ s ∈ syms, (bindValSymsEnv (v_out.expandShrLoans As) hv ρ).lookup? (symVar s.σ) = some s.hv) ∧
    (∀ y, (∀ s ∈ syms, y ≠ symVar s.σ) →
      (bindValSymsEnv (v_out.expandShrLoans As) hv ρ).lookup? y = ρ.lookup? y)

private theorem RetOutBundle.of_symbolic {τ : Ty} {σ : SymId} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves τ v_llbc hv)) :
    RetOutBundle τ (.sym σ τ) (fun _ => []) v_llbc hv shrRets [] [] [⟨σ, τ, v_llbc, hv⟩] := by
  have hp := htm.inv_plain hnb
  rw [llbcShrLeaves_eq_nil_of_hasBorrows_false hnb] at hsm; cases hsm
  refine ⟨rfl, (by nofun), ?_, (by nofun), fun _ => rfl,
    fun _ => llbcLoansAt_eq_nil_of_hasBorrows_false hnb, fun _ _ => by simp,
    fun s hs => ?_, .nil, .nil, (by nofun), by simp, fun As ρ _ => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact ⟨hnb, hp, hp.sizeof_eq⟩
  · simp only [List.mem_singleton] at hs; subst hs; exact .inl (by simp [Val.containsSym])
  · refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · simp only [List.mem_singleton] at hs; subst hs; simp [Val.expandShrLoans, bindValSymsEnv]
    · have hne : y ≠ symVar σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsEnv, hne]

private theorem RetOutBundle.of_pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
    {v₀_l v₁_l : LLBC.Val} {hv₀ hv₁ : HLLC.Val}
    {xs₀ xs₁ : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {m₀ m₁ : List RetMutLeaf} {sh₀ sh₁ : List RetShrLeaf} {sy₀ sy₁ : List RetSymLeaf}
    (hdisj_o : DisjProjOutput v₀ A₀ v₁ A₁)
    (hb₀ : RetOutBundle τ₀ v₀ A₀ v₀_l hv₀ xs₀ m₀ sh₀ sy₀)
    (hb₁ : RetOutBundle τ₁ v₁ A₁ v₁_l hv₁ xs₁ m₁ sh₁ sy₁) :
    RetOutBundle (.pair τ₀ τ₁) (.pair v₀ v₁) (fun r => A₀ r ++ A₁ r)
      (.pair v₀_l v₁_l) (.pair hv₀ hv₁) (xs₀ ++ xs₁) (m₀ ++ m₁) (sh₀ ++ sh₁) (sy₀ ++ sy₁) := by
  have hso₀ : ∀ e ∈ sh₀, AbsMap.containsLoan A₀ e.ℓ_out := fun e he =>
    ⟨e.ρ, _, (hb₀.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hmo₀ : ∀ m ∈ m₀, AbsMap.containsLoan A₀ m.ℓ_out := fun m hm =>
    ⟨m.ρ, _, (hb₀.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hso₁ : ∀ e ∈ sh₁, AbsMap.containsLoan A₁ e.ℓ_out := fun e he =>
    ⟨e.ρ, _, (hb₁.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hmo₁ : ∀ m ∈ m₁, AbsMap.containsLoan A₁ m.ℓ_out := fun m hm =>
    ⟨m.ρ, _, (hb₁.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩
  have hsy_disj : ∀ s₀ ∈ sy₀, ∀ s₁ ∈ sy₁, s₀.σ ≠ s₁.σ := fun s₀ hs₀ s₁ hs₁ heq => by
    have hd := hdisj_o.1 s₀.σ (hb₀.sym_occurs s₀ hs₀)
    rcases hb₁.sym_occurs s₁ hs₁ with hc | ha
    · rw [← heq, hd.1] at hc; cases hc
    · exact hd.2 (heq ▸ ha)
  refine ⟨by rw [hb₀.shrRets_eq, hb₁.shrRets_eq, List.map_append],
    fun e he => (List.mem_append.mp he).elim
      (fun h => let p := hb₀.shr_plain e h; ⟨p.1, p.2.1, p.2.2.1, by rw [List.map_append]; exact List.mem_append_left _ p.2.2.2⟩)
      (fun h => let p := hb₁.shr_plain e h; ⟨p.1, p.2.1, p.2.2.1, by rw [List.map_append]; exact List.mem_append_right _ p.2.2.2⟩),
    fun s hs => (List.mem_append.mp hs).elim (hb₀.sym_plain s) (hb₁.sym_plain s),
    fun m hm => (List.mem_append.mp hm).elim (hb₀.mut_noBor m) (hb₁.mut_noBor m),
    fun r => by simp [List.filter_append, hb₀.mut_out r, hb₁.mut_out r],
    fun r => by simp [llbcLoansAt, List.filter_append, hb₀.mut_llbc r, hb₁.mut_llbc r],
    ?_, fun s hs => ?_, ?_, ?_, ?_, ?_, fun As ρ hexp => ?_⟩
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
  · rcases List.mem_append.mp hs with h₀ | h₁
    · exact (hb₀.sym_occurs s h₀).elim (fun hc => .inl (by simp [Val.containsSym, hc]))
        (fun ⟨r, w, hw, hc⟩ => .inr ⟨r, w, List.mem_append_left _ hw, hc⟩)
    · exact (hb₁.sym_occurs s h₁).elim (fun hc => .inl (by simp [Val.containsSym, hc]))
        (fun ⟨r, w, hw, hc⟩ => .inr ⟨r, w, List.mem_append_right _ hw, hc⟩)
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
  · have hb_s₀ := hb₀.bind_syms As ρ (fun e he => hexp e (List.mem_append_left _ he))
    have hb_s₁ := hb₁.bind_syms As (bindValSymsEnv (v₀.expandShrLoans As) hv₀ ρ)
      (fun e he => hexp e (List.mem_append_right _ he))
    dsimp only [Val.expandShrLoans, bindValSymsEnv]
    refine ⟨fun s hs => ?_, fun y hy => ?_⟩
    · rcases List.mem_append.mp hs with hs₀ | hs₁
      · rw [hb_s₁.2 (symVar s.σ) (fun s₁ hs₁ h => hsy_disj s hs₀ s₁ hs₁ (symVar_inj.mp h))]
        exact hb_s₀.1 s hs₀
      · exact hb_s₁.1 s hs₁
    · rw [hb_s₁.2 y (fun s₁ hs₁ => hy s₁ (List.mem_append_right _ hs₁)),
        hb_s₀.2 y (fun s₀ hs₀ => hy s₀ (List.mem_append_left _ hs₀))]

private theorem RetOutBundle.of_mut {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBC (.refMut ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves (.refMut ρ₀ τ) v_llbc hv)) :
    ∃ ℓ_pl v_in,
      RetOutBundle (.refMut ρ₀ τ) (.borrowMut ℓ_out (.sym σ τ))
        (fun r => if r == ρ₀ then [.loanMut ℓ_out τ] else []) v_llbc hv shrRets
        [⟨ρ₀, ℓ_out, ℓ_pl, τ⟩] [] [⟨σ, τ, v_in, hv⟩] := by
  obtain ⟨ℓ_pl, v_in, rfl, _, hp⟩ := htm.inv_mut
  dsimp only [llbcShrLeaves] at hsm; cases hsm
  refine ⟨ℓ_pl, v_in, rfl, (by nofun), ?_, ?_, fun r => ?_, fun r => ?_, fun r w => ?_,
    fun s hs => ?_, by simp, .nil, (by nofun), by simp, fun As ρ _ => ?_⟩
  · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact ⟨hnb, hp, hp.sizeof_eq⟩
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
    · simp only [List.mem_singleton] at hs; subst hs; simp [Val.expandShrLoans, bindValSymsEnv]
    · have hne : y ≠ symVar σ := hy _ (.head _)
      simp [Val.expandShrLoans, bindValSymsEnv, hne]

private theorem RetOutBundle.of_shared {ρ₀ : RegionVar} {τ : Ty} {σ : SymId} {ℓ_out : Loan}
    {v_llbc : LLBC.Val} {hv : HLLC.Val} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hnb : τ.hasBorrows = Bool.false) (htm : TyMatchesLLBC (.ref ρ₀ τ) v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves (.ref ρ₀ τ) v_llbc hv)) :
    ∃ ℓ_pl q u_pl,
      RetOutBundle (.ref ρ₀ τ) (.borrowShr ℓ_out τ)
        (fun r => if r == ρ₀ then [.loanShr ℓ_out (.sym σ τ)] else []) v_llbc hv shrRets
        [] [⟨ρ₀, ℓ_out, ℓ_pl, q, u_pl, hv, σ, τ⟩] [⟨σ, τ, u_pl, hv⟩] := by
  obtain ⟨ℓ_pl, rfl, _⟩ := htm.inv_shr
  dsimp only [llbcShrLeaves] at hsm
  cases hsm with
  | @cons x _ _ _ hx hrest =>
    cases hrest
    rcases x with ⟨r_x, ℓ_x, q, u_pl⟩
    rcases hx with ⟨hr_eq, hℓ_eq, hp, hsz⟩
    cases hr_eq; cases hℓ_eq
    refine ⟨ℓ_pl, q, u_pl, rfl, ?_, ?_, (by nofun), fun r => ?_, fun _ => rfl, fun r w => ?_,
      fun s hs => ?_, .nil, by simp, (by nofun), by simp, fun As ρ hexp => ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨hnb, hp, hsz, .head _⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact ⟨hnb, hp, hsz⟩
    · by_cases hr : r == ρ₀ <;> simp [hr, activeLoanMutTys]
    · by_cases hr : r == ρ₀
      · have h_eq : r = ρ₀ := beq_iff_eq.mp hr; subst h_eq; simp
      · have h_ne : ρ₀ ≠ r := fun heq => hr (beq_iff_eq.mpr heq.symm); simp [hr, h_ne]
    · simp only [List.mem_singleton] at hs; subst hs
      exact .inr ⟨ρ₀, .loanShr ℓ_out (.sym σ τ), by simp, by simp [Val.containsSym]⟩
    · have hfs := hexp _ (.head _)
      dsimp only [Val.expandShrLoans]; rw [hfs]
      refine ⟨fun s hs => ?_, fun y hy => ?_⟩
      · simp only [List.mem_singleton] at hs; subst hs; simp [bindValSymsEnv]
      · have hne : y ≠ symVar σ := hy _ (.head _); simp [bindValSymsEnv, hne]

private theorem RetOutBundle.exists_of_projOutput {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hout : ProjOutput Ω τ v_out A_out) (htm : TyMatchesLLBC τ v_llbc hv)
    (hsm : ShrTokMatch shrRets (llbcShrLeaves τ v_llbc hv)) :
    ∃ muts shrs syms,
      RetOutBundle τ v_out A_out v_llbc hv shrRets muts shrs syms ∧
      (∀ m ∈ muts, m.ρ ∈ τ.allRegions ∧ Ω.FreshLoan m.ℓ_out) ∧
      (∀ e ∈ shrs, e.ρ ∈ τ.allRegions ∧ Ω.FreshLoan e.ℓ_out) ∧
      (∀ s ∈ syms, Ω.FreshSym s.σ) ∧
      (∀ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (ρ_abs : HLLCEnv),
        (∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl) →
        (∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl ∧ S' e.ℓ_out = some (e.u_pl, e.hv)) →
        (∀ s ∈ syms, ρ_abs.lookup? (symVar s.σ) = some s.hv) →
        rawShrTokBag (GF := GF) (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ⊢
          OwnValFrac L' S' ρ_abs
            (shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))) v_out v_llbc hv) := by
  induction hout generalizing v_llbc hv shrRets with
  | @symbolic τ₀ σ hnb hfs =>
    have hb := RetOutBundle.of_symbolic (σ := σ) hnb htm hsm
    refine ⟨[], [], [⟨σ, τ₀, v_llbc, hv⟩], hb, (by nofun), (by nofun), ?_, fun L' S' ρ_abs _ _ hsy => ?_⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · iintro _; exact OwnValFrac.of_sym (hsy _ (.head _)) (htm.inv_plain hnb)
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ _ _ hdisj ih₀ ih₁ =>
    obtain ⟨v₀_l, v₁_l, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    dsimp only [llbcShrLeaves] at hsm
    obtain ⟨xs₀, xs₁, rfl, hs₀, hs₁⟩ := hsm.split_append
    obtain ⟨m₀, sh₀, sy₀, hb₀, hm_r₀, he_r₀, hsy_f₀, hval₀⟩ := ih₀ hm₀ hs₀
    obtain ⟨m₁, sh₁, sy₁, hb₁, hm_r₁, he_r₁, hsy_f₁, hval₁⟩ := ih₁ hm₁ hs₁
    refine ⟨m₀ ++ m₁, sh₀ ++ sh₁, sy₀ ++ sy₁, RetOutBundle.of_pair hdisj hb₀ hb₁, ?_, ?_, ?_,
      fun L' S' ρ_abs hL_m hLS_e hsy => ?_⟩
    · intro m hm; rcases List.mem_append.mp hm with h | h
      · exact ⟨List.mem_append_left _ (hm_r₀ m h).1, (hm_r₀ m h).2⟩
      · exact ⟨List.mem_append_right _ (hm_r₁ m h).1, (hm_r₁ m h).2⟩
    · intro e he; rcases List.mem_append.mp he with h | h
      · exact ⟨List.mem_append_left _ (he_r₀ e h).1, (he_r₀ e h).2⟩
      · exact ⟨List.mem_append_right _ (he_r₁ e h).1, (he_r₁ e h).2⟩
    · intro s hs; exact (List.mem_append.mp hs).elim (hsy_f₀ s) (hsy_f₁ s)
    · rw [List.map_append, List.map_append, shrFold_append]
      iintro Hbag; icases (rawShrTokBag_append _ _).mp $$ Hbag with ⟨Hb₀, Hb₁⟩
      ihave Hv₀' := (hval₀ L' S' ρ_abs (fun m h => hL_m m (List.mem_append_left _ h))
        (fun e h => hLS_e e (List.mem_append_left _ h))
        (fun s h => hsy s (List.mem_append_left _ h))) $$ Hb₀
      ihave Hv₁' := (hval₁ L' S' ρ_abs (fun m h => hL_m m (List.mem_append_right _ h))
        (fun e h => hLS_e e (List.mem_append_right _ h))
        (fun s h => hsy s (List.mem_append_right _ h))) $$ Hb₁
      irevert Hv₀' Hv₁'; unfold OwnValFrac; iintro ⟨%fl₀, Hv₀⟩ ⟨%fl₁, Hv₁⟩
      iexists (FracMap.add fl₀ fl₁); dsimp only [OwnValLoanFrac]
      iexists v₀_l, v₁_l, hv₀, hv₁, _, _, fl₀, fl₁
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      · iframe Hv₀ Hv₁
  | @shared ρ₀ τ₀ σ ℓ_out hnb hfs hfl =>
    obtain ⟨ℓ_pl, q, u_pl, hb⟩ := RetOutBundle.of_shared (σ := σ) (ℓ_out := ℓ_out) hnb htm hsm
    obtain ⟨ℓ_pl', rfl, _⟩ := htm.inv_shr
    have hℓ_eq : ℓ_pl' = ℓ_pl := by
      dsimp only [llbcShrLeaves] at hsm
      rw [hb.shrRets_eq] at hsm; cases hsm with | cons hx _ => exact hx.2.1.symm
    rw [hℓ_eq] at hb ⊢
    refine ⟨[], [⟨ρ₀, ℓ_out, ℓ_pl, q, u_pl, hv, σ, τ₀⟩], [⟨σ, τ₀, u_pl, hv⟩], hb, (by nofun), ?_, ?_,
      fun L' S' ρ_abs _ hLS_e _ => ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨.head _, hfl⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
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
    obtain ⟨ℓ_pl', v_in', rfl, _, hp⟩ := htm.inv_mut
    have hℓ_eq : ℓ_pl' = ℓ_pl := by
      have hml := hb.mut_llbc ρ₀; simp [llbcLoansAt] at hml; exact hml
    rw [hℓ_eq] at hb ⊢
    refine ⟨[⟨ρ₀, ℓ_out, ℓ_pl, τ₀⟩], [], [⟨σ, τ₀, v_in, hv⟩], hb, ?_, (by nofun), ?_,
      fun L' S' ρ_abs hL_m _ hsy => ?_⟩
    · intro m hm; simp only [List.mem_singleton] at hm; subst hm; exact ⟨.head _, hfl⟩
    · intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hfs
    · unfold OwnValFrac; iintro _; iexists FracMap.empty
      dsimp only [OwnValLoanFrac, List.map, shrFold, List.foldr]
      iexists v_in'; isplitl []
      · ipureintro; rw [hL_m _ (.head _)]
      · exact OwnValLoanFrac.of_sym (L := L') (S := S') (hsy _ (.head _)) hp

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
    (shrs : List RetShrLeaf) :
    rawShrTokBag (GF := GF) (shrs.map fun e => (e.ℓ_pl, e.q.toShrFrac, e.u_pl)) ⊢
      rawShrTokBag (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) ∗
      rawShrTokBag (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) := by
  induction shrs with
  | nil => dsimp only [List.map, rawShrTokBag]; iintro _; isplitl [] <;> (ipureintro; trivial)
  | cons e rest ih =>
    dsimp only [List.map, rawShrTokBag, rawShrTok]
    iintro ⟨⟨%a_pl, Hshr, #Haddr⟩, Hrest⟩
    icases (shrLoanTokFrac_half (GF := GF) (ℓ := e.ℓ_pl) (f := e.q.toShrFrac) (v := e.u_pl)).mp $$ Hshr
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
    [LLBC.Iris.LLBCGS hlc GF] {L : Loan → LLBC.Loan} {S : ShrCtx} {ls : List Loan}
    (hnodup : ls.Nodup) (xs : List (RegionVar × Loan × PosFrac × LLBC.Val))
    (hxs : ∀ x ∈ xs, x.2.1 ∈ ls ∧ ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) :
    shrTokBag (GF := GF) L S (shrFold xs) ls ⊣⊢
      rawShrTokBag (xs.map fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
  induction xs with
  | nil => exact ⟨by iintro _; dsimp only [List.map, rawShrTokBag]; ipureintro; trivial,
      by iintro _; dsimp only [shrFold, List.foldr]; iapply shrTokBag_empty⟩
  | cons x rest ih =>
    obtain ⟨hmem, hv_s, hS⟩ := hxs x (.head _)
    have htl := ih fun y hy => hxs y (.tail _ hy)
    have hhd : shrTokBag (GF := GF) L S (FracMap.single x.2.1 x.2.2.1.toShrFrac) ls ⊣⊢
        rawShrTok (L x.2.1) x.2.2.1.toShrFrac x.2.2.2 := by
      refine (shrTokBag_single hmem hnodup).trans ⟨?_, ?_⟩
      · dsimp only [optShrTok, rawShrTok]
        iintro ⟨%a_pl, %u_pl, %hv', %hS', Hshr, Haddr⟩
        rw [hS] at hS'; cases hS'; iexists a_pl; iframe Hshr Haddr
      · dsimp only [optShrTok, rawShrTok]
        iintro ⟨%a_pl, Hshr, Haddr⟩
        iexists a_pl, x.2.2.2, hv_s; iframe Hshr Haddr; ipureintro; exact hS
    change shrTokBag L S (FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFold rest)) ls ⊣⊢ _
    exact (shrTokBag_add L S _ _ ls).trans (BI.sep_congr hhd htl)

private def overrideShrCtx (S : ShrCtx) (shrs : List RetShrLeaf) (ℓ : Loan) :
    Option (LLBC.Val × HLLC.Val) :=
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

private theorem concreteAbsInterpG_to_ownAbsEntry {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {ρ_abs : HLLCEnv}
    {A : RegionAbs} {r : RegionVar} {v_back : HLLC.Val}
    {loansIn borrowsOut : List (LLBC.Loan × Ty)} {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {shrs : List RetShrLeaf} {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hρ_back : ρ_abs.lookup? (backVar A.absId) = some v_back)
    (hmut_map : (regionAbsLoanMutTys A).map (fun p => (L' p.1, p.2)) = loansIn)
    (hbor_map : (regionAbsBorrowMutTys A).map (fun p => (L' p.1, p.2)) = borrowsOut)
    (hshr_in : ((shrs.filter fun e => e.ρ == r).map fun e => (L' e.ℓ_out, e.q.toShrFrac, e.u_pl)) = shrIn)
    (hshr_out : ((inShrs.filter fun x => x.1 == r).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = shrOut)
    (hq_dom : ∀ ℓ, (shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).isSome =
      Bool.true → A.containsLoanShr ℓ = Bool.true)
    (hf_dom : ∀ ℓ, (shrFold (inShrs.filter fun x => x.1 == r) ℓ).isSome = A.containsBorrowShrRes ℓ)
    (hS_in : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_out : ∀ x ∈ inShrs, ∃ hv_s, S' x.2.1 = some (x.2.2.2, hv_s))
    (hnn : ∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true)
    {calleePureShr : Bool}
    (hpure : HLLC.Iris.pureShrM GF = Bool.true → calleePureShr = Bool.true) :
    ConcreteAbsInterpG (GF := GF) E prog_hllc loansIn borrowsOut shrIn shrOut v_back calleePureShr ⊢
      OwnAbsEntry E prog_hllc L' S' ρ_abs
        (shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
        (shrFold (inShrs.filter fun x => x.1 == r)) A := by
  dsimp only [OwnAbsEntry, InterpAbs, ConcreteAbsInterpG]
  iintro ⟨%hlam, Hconc_both⟩
  isplitl []; · iapply (TriplesAddrAgree.of_noNested hnn)
  iexists v_back, []
  isplitl []; · ipureintro; exact ⟨hρ_back, hq_dom⟩
  isplitl []; · (dsimp only [rawShrTokBag]; ipureintro; trivial)
  isplitl []; · ipureintro; exact ⟨hlam, hf_dom⟩
  let ls_req := dedupLoans (shrs.map RetShrLeaf.ℓ_out)
  have hcov_req : ∀ ℓ, (shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).isSome =
      Bool.true → ℓ ∈ ls_req := fun ℓ hs => by
    obtain ⟨_, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact mem_dedupLoans.mpr (List.mem_map_of_mem (List.mem_filter.mp he).1)
  let ls_out := dedupLoans (inShrs.map fun x => x.2.1)
  isplit
  · icases BI.and_elim_l $$ Hconc_both with Hrel
    iintro %hp %ls_in ⟨%hnd_in, %hcov_in⟩ Hshr _
    ihave Hshr_rel := (shrTokBag_relist (GF := GF) (L := L') (S := S') hnd_in (dedupLoans_nodup _) hcov_in hcov_req).1 $$ Hshr
    ihave Hraw_in := (shrTokBag_shrFold_iff_rawShrTokBag (GF := GF) (L := L') (S := S')
      (dedupLoans_nodup _) _ (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have he' := (List.mem_filter.mp he).1
        exact ⟨mem_dedupLoans.mpr (List.mem_map_of_mem he'), e.hv, hS_in e he'⟩)).mp $$ Hshr_rel
    irevert Hraw_in
    rw [List.map_map, show ((fun x : RegionVar × Loan × PosFrac × LLBC.Val => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∘
        fun e : RetShrLeaf => (e.ρ, e.ℓ_out, e.q, e.u_pl)) = fun e => (L' e.ℓ_out, e.q.toShrFrac, e.u_pl) from rfl,
      hshr_in]
    iintro Hraw_in
    imod Hrel $$ %(hpure hp) Hraw_in with Hraw_out
    irevert Hraw_out; rw [← hshr_out]; iintro Hraw_out
    ihave Hshr_out := (shrTokBag_shrFold_iff_rawShrTokBag (GF := GF) (L := L') (S := S')
      (dedupLoans_nodup _) (inShrs.filter fun x => x.1 == r) (fun x hx => by
        have hx' := (List.mem_filter.mp hx).1
        exact ⟨mem_dedupLoans.mpr (List.mem_map_of_mem (f := fun x => x.2.1) hx'), hS_out x hx'⟩)).mpr $$ Hraw_out
    imodintro
    iexists ls_out
    isplitl []
    · ipureintro; refine ⟨dedupLoans_nodup _, fun ℓ hs => ?_⟩
      obtain ⟨x, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hs
      exact mem_dedupLoans.mpr (List.mem_map_of_mem (f := fun x => x.2.1) (List.mem_filter.mp hx).1)
    · iexact Hshr_out
  icases BI.and_elim_r $$ Hconc_both with Hconc
  iintro %loanHVs %Ψ %ls_in ⟨%hlen_l, %hnd_in, %hcov_in⟩ Hwp Hmut Hshr _
  have hlen_in : loanHVs.length = loansIn.length := by
    rw [← hmut_map, List.length_map, regionAbsLoanMutTys_length, hlen_l]
  ihave Hshr_rel := (shrTokBag_relist (GF := GF) (L := L') (S := S') hnd_in (dedupLoans_nodup _) hcov_in hcov_req).1 $$ Hshr
  ihave Hraw_in := (shrTokBag_shrFold_iff_rawShrTokBag (GF := GF) (L := L') (S := S')
    (dedupLoans_nodup _) _ (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      have he' := (List.mem_filter.mp he).1
      exact ⟨mem_dedupLoans.mpr (List.mem_map_of_mem he'), e.hv, hS_in e he'⟩)).mp $$ Hshr_rel
  irevert Hraw_in
  rw [List.map_map, show ((fun x : RegionVar × Loan × PosFrac × LLBC.Val => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∘
      fun e : RetShrLeaf => (e.ρ, e.ℓ_out, e.q, e.u_pl)) = fun e => (L' e.ℓ_out, e.q.toShrFrac, e.u_pl) from rfl,
    hshr_in]
  iintro Hraw_in
  ihave Hmut_in : absMutLoanInputs id loansIn loanHVs $$ [Hmut]
  · rw [← hmut_map, absMutLoanInputs_map]; iexact Hmut
  imod Hconc $$ %loanHVs %Ψ %hlen_in Hwp Hmut_in Hraw_in with ⟨%retHVs, %hlen_ret, HΨ, Hbor_id, Hraw_out⟩
  have hlen_bor : retHVs.length = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length, ← List.length_map (f := fun p : Loan × Ty => (L' p.1, p.2)), hbor_map, hlen_ret]
  irevert Hbor_id; rw [← hbor_map, absMutBorrowOutputs_map]; iintro Hbor_id
  irevert Hraw_out; rw [← hshr_out]; iintro Hraw_out
  let ls_out := dedupLoans (inShrs.map fun x => x.2.1)
  ihave Hshr_out := (shrTokBag_shrFold_iff_rawShrTokBag (GF := GF) (L := L') (S := S')
    (dedupLoans_nodup _) (inShrs.filter fun x => x.1 == r) (fun x hx => by
      have hx' := (List.mem_filter.mp hx).1
      exact ⟨mem_dedupLoans.mpr (List.mem_map_of_mem (f := fun x => x.2.1) hx'), hS_out x hx'⟩)).mpr $$ Hraw_out
  imodintro
  iexists retHVs, ls_out
  isplitl []
  · ipureintro; refine ⟨hlen_bor, dedupLoans_nodup _, fun ℓ hs => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hs
    exact mem_dedupLoans.mpr (List.mem_map_of_mem (f := fun x => x.2.1) (List.mem_filter.mp hx).1)
  · iframe HΨ Hbor_id Hshr_out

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

private theorem concreteAbsInterpG_list_to_ownAbsList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L' : Loan → LLBC.Loan} {S' : ShrCtx} {ρ_abs : HLLCEnv}
    {fracsReq' fracsOut' : AbsId → FracMap}
    {loansInFn borrowsOutFn : RegionVar → List (LLBC.Loan × Ty)}
    {shrInFn shrOutFn : RegionVar → List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {A_in A_out : RegionVar → List Val}
    {shrs : List RetShrLeaf} {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hS_in : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_out : ∀ x ∈ inShrs, ∃ hv_s, S' x.2.1 = some (x.2.2.2, hv_s))
    {calleePureShr : Bool}
    (hpure : HLLC.Iris.pureShrM GF = Bool.true → calleePureShr = Bool.true) :
    ∀ {absIds : List AbsId} {regions : List RegionVar} {v_backs : List HLLC.Val},
      absIds.length = regions.length → v_backs.length = regions.length →
      (∀ p ∈ absIds.zip regions, fracsReq' p.1 =
        shrFold ((shrs.filter fun e => e.ρ == p.2).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) →
      (∀ p ∈ absIds.zip regions, fracsOut' p.1 = shrFold (inShrs.filter fun x => x.1 == p.2)) →
      (∀ q ∈ absIds.zip (regions.zip v_backs),
        let A := RegionAbs.mk q.1 [q.2.1] ((A_in q.2.1).flatMap Val.flattenProjInput ++ A_out q.2.1)
        ρ_abs.lookup? (backVar A.absId) = some q.2.2 ∧
        (regionAbsLoanMutTys A).map (fun p => (L' p.1, p.2)) = loansInFn q.2.1 ∧
        (regionAbsBorrowMutTys A).map (fun p => (L' p.1, p.2)) = borrowsOutFn q.2.1 ∧
        ((shrs.filter fun e => e.ρ == q.2.1).map fun e => (L' e.ℓ_out, e.q.toShrFrac, e.u_pl)) = shrInFn q.2.1 ∧
        ((inShrs.filter fun x => x.1 == q.2.1).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) = shrOutFn q.2.1 ∧
        (∀ ℓ, (shrFold ((shrs.filter fun e => e.ρ == q.2.1).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).isSome =
          Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
        (∀ ℓ, (shrFold (inShrs.filter fun x => x.1 == q.2.1) ℓ).isSome = A.containsBorrowShrRes ℓ) ∧
        (∀ w ∈ A.vals, valNoNestedLoanShr w = Bool.true)) →
      let As := (absIds.zip regions).map fun p =>
        RegionAbs.mk p.1 [p.2] ((A_in p.2).flatMap Val.flattenProjInput ++ A_out p.2)
      foldAbsFrac As fracsOut' =
        regions.foldr (fun r acc => FracMap.add (shrFold (inShrs.filter fun x => x.1 == r)) acc) FracMap.empty ∧
      (([∗list] p ∈ regions.zip v_backs,
        ConcreteAbsInterpG (GF := GF) E prog_hllc (loansInFn p.1) (borrowsOutFn p.1)
          (shrInFn p.1) (shrOutFn p.1) p.2 calleePureShr) ⊢
        OwnAbsList E prog_hllc L' S' ρ_abs fracsReq' fracsOut' As)
  | [], [], [], _, _, _, _, _ => ⟨rfl, .rfl⟩
  | id :: ids, r :: rs, vb :: vbs, hla, hlv, hreq, hout, hspec => by
    obtain ⟨hfold_tl, hown_tl⟩ := concreteAbsInterpG_list_to_ownAbsList
      (GF := GF) (E := E) (prog_hllc := prog_hllc) hS_in hS_out hpure
      (Nat.succ.inj hla) (Nat.succ.inj hlv)
      (fun p hp => hreq p (.tail _ hp)) (fun p hp => hout p (.tail _ hp))
      (fun q hq => hspec q (.tail _ hq))
    obtain ⟨hρ, hm, hb, hsi, hso, hqd, hfd, hnn⟩ := hspec (id, r, vb) (.head _)
    have hreq0 : fracsReq' id = shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) :=
      hreq (id, r) (.head _)
    have hout0 : fracsOut' id = shrFold (inShrs.filter fun x => x.1 == r) :=
      hout (id, r) (.head _)
    refine ⟨by simp only [List.zip_cons_cons, List.map_cons, foldAbsFrac_cons, List.foldr_cons, hout0, hfold_tl], ?_⟩
    simp only [List.zip_cons_cons, List.map_cons]
    unfold OwnAbsList at hown_tl ⊢
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · dsimp only; rw [hreq0, hout0]
      iapply (concreteAbsInterpG_to_ownAbsEntry hρ hm hb hsi hso hqd hfd hS_in hS_out hnn hpure) $$ Hhd
    · iapply hown_tl $$ Htl
  | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | _, _ :: _, [], _, h, _, _, _ | _, [], _ :: _, _, h, _, _, _ => by simp at h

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
    {absIds : List AbsId} {A_in A_out : RegionVar → List Val} {v_out : Val}
    {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeaf} {shrs : List RetShrLeaf} {syms : List RetSymLeaf}
    (hlen : absIds.length = regions.length)
    (hin : ∀ r ∈ regions, ProjInputs r argVals paramTys (A_in r))
    (hb : RetOutBundle retTy v_out A_out v_ret_llbc hv_ret shrRets muts shrs syms)
    (he_reg : ∀ e ∈ shrs, e.ρ ∈ regions)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out) :
    let As := (absIds.zip regions).map fun p =>
      RegionAbs.mk p.1 [p.2] ((A_in p.2).flatMap Val.flattenProjInput ++ A_out p.2)
    (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
        some (.sym e.σ e.τ) ∧
      (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some (.sym e.σ e.τ)) ∧
    (∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out →
      As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none ∧
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ) ∧
    (∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = .sym e.σ e.τ) := by
  intro As
  have hin_none : ∀ r ∈ regions, ∀ ℓ,
      ((A_in r).flatMap Val.flattenProjInput).findSome? (Val.findSharedLoan? ℓ) = none :=
    fun r hr ℓ => List.findSome?_eq_none_iff.mpr fun w hw => by
      rcases ProjInputs.vals_in_abs (hin r hr) w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hout_char : ∀ r ℓ w, w ∈ A_out r →
      (w.findSharedLoan? ℓ = none) ∨
      (∃ e ∈ shrs, e.ρ = r ∧ e.ℓ_out = ℓ ∧ w.findSharedLoan? ℓ = some (.sym e.σ e.τ)) := fun r ℓ w hw => by
    rcases (hb.out_mem r w).mp hw with ⟨e, he, rfl, rfl⟩ | ⟨m, _, _, rfl⟩
    · by_cases hℓ : e.ℓ_out == ℓ
      · exact .inr ⟨e, he, rfl, beq_iff_eq.mp hℓ, by simp [Val.findSharedLoan?, hℓ]⟩
      · exact .inl (by simp [Val.findSharedLoan?, hℓ])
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
      some (.sym e.σ e.τ) := fun e he => by
    obtain ⟨a₀, hz₀⟩ := exists_mem_zip_of_mem_right hlen e.ρ (he_reg e he)
    let A₀ := RegionAbs.mk a₀ [e.ρ] ((A_in e.ρ).flatMap Val.flattenProjInput ++ A_out e.ρ)
    have hA₀ : A₀ ∈ As := List.mem_map_of_mem hz₀
    have hw₀ : Val.loanShr e.ℓ_out (.sym e.σ e.τ) ∈ A_out e.ρ :=
      (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)
    have hfA₀ : A₀.vals.findSome? (Val.findSharedLoan? e.ℓ_out) = some (.sym e.σ e.τ) := by
      simp only [A₀, List.findSome?_append, hin_none e.ρ (he_reg e he) e.ℓ_out, Option.none_or]
      refine findSome?_eq_some_of_mem_unique _ hw₀ (by simp [Val.findSharedLoan?]) fun w hw => ?_
      rcases hout_char e.ρ e.ℓ_out w hw with hn | ⟨e', he', _, hℓ, hfw⟩
      · exact .inl hn
      · have heq := nodup_eq_of_mem_map RetShrLeaf.ℓ_out hb.shrs_out_nodup he' he hℓ
        subst heq; exact .inr hfw
    refine findSome?_eq_some_of_mem_unique _ hA₀ hfA₀ fun A hA => ?_
    obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    simp only [List.findSome?_append, hin_none r (List.of_mem_zip hz).2 e.ℓ_out, Option.none_or]
    cases hf : (A_out r).findSome? (Val.findSharedLoan? e.ℓ_out) with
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

private theorem val_containsLoan_false_of_isPlainVal {v : Val} {ℓ : Loan}
    (hp : v.isPlainVal = Bool.true) : v.containsLoan ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoan]

private theorem ownPlainValTy_hasNoLoanShr {τ : Ty} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (hp : OwnPlainValTy τ u_pl hv) : u_pl.hasNoLoanShr = Bool.true := by
  induction hp <;> simp_all [LLBC.Val.hasNoLoanShr]

private theorem wellTypedArg_projInput_containsLoan {Ω : LLBCSharp.State} {regions : List RegionVar}
    {v : Val} {τ : Ty} {ℓ : Loan} (hwt : WellTypedArg Ω regions v τ)
    (hc : v.containsLoan ℓ = Bool.true) :
    ∃ r ∈ regions, τ.containsRegion r = Bool.true ∧ ∀ u_in, ProjInput r v τ u_in →
      ∃ w ∈ u_in.flattenProjInput, w.containsLoan ℓ = Bool.true := by
  induction hwt with
  | symbolic _ hp _ _ => rw [val_containsLoan_false_of_isPlainVal hp] at hc; cases hc
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · obtain ⟨r, hr, hreg₀, h₀⟩ := ih₀ hc₀
      refine ⟨r, hr, by simp [Ty.containsRegion, hreg₀], fun u_in hpi => ?_⟩
      cases hpi with
      | ignore hno => simp [Ty.containsRegion, hreg₀] at hno
      | pair hp₀ _ =>
        obtain ⟨w, hw, hwc⟩ := h₀ _ hp₀
        exact ⟨w, List.mem_append_left _ hw, hwc⟩
    · obtain ⟨r, hr, hreg₁, h₁⟩ := ih₁ hc₁
      refine ⟨r, hr, by simp [Ty.containsRegion, hreg₁], fun u_in hpi => ?_⟩
      cases hpi with
      | ignore hno => simp [Ty.containsRegion, hreg₁] at hno
      | pair _ hp₁ =>
        obtain ⟨w, hw, hwc⟩ := h₁ _ hp₁
        exact ⟨w, List.mem_append_right _ hw, hwc⟩
  | @shared ℓ' r τ₀ _ _ hr _ _ _ _ _ =>
    simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
    refine ⟨r, hr, by simp [Ty.containsRegion], fun u_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | shared _ => exact ⟨.borrowShr ℓ τ₀, .head _, by simp [Val.containsLoan]⟩
  | @«mut» ℓ' v₀ r τ₀ hr _ hp _ _ =>
    simp only [Val.containsLoan, val_containsLoan_false_of_isPlainVal hp, Bool.or_false, beq_iff_eq] at hc
    subst hc
    refine ⟨r, hr, by simp [Ty.containsRegion], fun u_in hpi => ?_⟩
    cases hpi with
    | ignore hno => simp [Ty.containsRegion] at hno
    | «mut» _ => exact ⟨.borrowMut ℓ (.ignored τ₀), .head _, by simp [Val.containsLoan]⟩

private theorem projInputs_containsLoan_of_wellTypedArgs {Ω : LLBCSharp.State} {regions : List RegionVar} :
    ∀ {vs : List Val} {τs : List Ty},
      List.Forall₂ (WellTypedArg Ω regions) vs τs →
      ∀ {v : Val}, v ∈ vs → ∀ {ℓ : Loan}, v.containsLoan ℓ = Bool.true →
        ∃ r ∈ regions, ∀ us_in, ProjInputs r vs τs us_in →
          ∃ w ∈ us_in.flatMap Val.flattenProjInput, w.containsLoan ℓ = Bool.true
  | _, _, .nil, _, hv, _, _ => by cases hv
  | v₀ :: vs, τ₀ :: τs, .cons hwt htl, v, hv, ℓ, hc => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · obtain ⟨r, hr, _, h₀⟩ := wellTypedArg_projInput_containsLoan hwt hc
      refine ⟨r, hr, fun us_in hps => ?_⟩
      cases hps with | cons hp₀ _ =>
        obtain ⟨w, hw, hwc⟩ := h₀ _ hp₀
        exact ⟨w, List.mem_append_left _ hw, hwc⟩
    · obtain ⟨r, hr, hrest⟩ := projInputs_containsLoan_of_wellTypedArgs htl hv' hc
      refine ⟨r, hr, fun us_in hps => ?_⟩
      cases hps with | cons _ hp_tl =>
        obtain ⟨w, hw, hwc⟩ := hrest _ hp_tl
        exact ⟨w, List.mem_append_right _ hw, hwc⟩

private theorem callSymbolic_containsLoan_abs {m : SymMode} {Ω₀ Ω_n : LLBCSharp.State}
    {args : List Operand} {argVals : List Val} {regions : List RegionVar} {paramTys : List Ty}
    {retTy : Ty} {As : List RegionAbs} {v_out : Val} {ℓ : Loan}
    (hargs : EvalArgs m Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n regions paramTys argVals retTy As v_out)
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
  · rcases InstSig.abs_spec hinst with ⟨absIds, A_in, A_out, hlen, _, _, hwt, hin, _, _, rfl⟩
    obtain ⟨r, hr, hex⟩ := projInputs_containsLoan_of_wellTypedArgs hwt hv hvc
    obtain ⟨w, hw, hwc⟩ := hex _ (hin r hr)
    obtain ⟨a, hz⟩ := exists_mem_zip_of_mem_right hlen r hr
    exact .inr ⟨RegionAbs.mk a [r] ((A_in r).flatMap Val.flattenProjInput ++ A_out r),
      List.mem_append_right _ (List.mem_map_of_mem hz),
      List.any_eq_true.mpr ⟨w, List.mem_append_left _ hw, hwc⟩⟩

private theorem OwnIntermWith.pushAbsList_call {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool' qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_n : LLBCSharp.State} {ρ_n ρ_abs : HLLCEnv}
    {As : List RegionAbs} {muts : List RetMutLeaf} {shrs : List RetShrLeaf}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hnoTmp : ρ_abs.NoTmpVars)
    (hsym_eq : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.lookup? (symVar σ) = ρ_n.lookup? (symVar σ))
    (hid_eq : ∀ id v, Ω_n id = some v → v.isBot = Bool.false →
      ρ_abs.lookup? (identToHLLC id) = ρ_n.lookup? (identToHLLC id))
    (hback_eq : ∀ A ∈ Ω_n.abs, ρ_abs.lookup? (backVar A.absId) = ρ_n.lookup? (backVar A.absId))
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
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
    (hfsl_mem : ∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some (.sym e.σ e.τ))
    (hfsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeaf.ℓ_out →
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ)
    (he_sym : ∀ e ∈ shrs, ρ_abs.lookup? (symVar e.σ) = some e.hv ∧
      OwnPlainValTy e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof)
    (hshrs_nd : (shrs.map RetShrLeaf.ℓ_out).Nodup)
    (hmuts_nd : (muts.map RetMutLeaf.ℓ_out).Nodup)
    (hms_disj : ∀ m ∈ muts, ∀ e ∈ shrs, m.ℓ_out ≠ e.ℓ_out)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ℓ ∉ muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out) :
    let pairs := (muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))
    let L' := overrideLoanMap L pairs
    let S' := overrideShrCtx S shrs
    let f_half := shrFold (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))
    let ls_pool' := dedupLoans (ls_pool ++ shrs.map RetShrLeaf.ℓ_out)
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFold inShrs) qTargets ls_pool L_ext S_ext Ω_n ρ_n -∗
      OwnAbsList E prog_hllc L' S' ρ_abs fracsReq' fracsOut' As -∗
      rawShrTokBag (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) -∗
      OwnIntermWith E prog_hllc L' S' uMap bMap fracsEnv' loanFracsEnv fracsReq' fracsOut'
        (FracMap.add f_half f_pool') f_half qTargets ls_pool' L_ext S_ext (Ω_n.pushAbsList As) ρ_abs := by
  intro pairs L' S' f_half ls_pool'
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
  iintro Hint Habs_As Hraw_half
  ihave Hint := OwnIntermWith.congr_env hnoTmp hsym_eq hid_eq hback_eq $$ Hint
  have hqt_fresh : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' (shrFold inShrs) qTargets ls_pool L_ext S_ext Ω_n ρ_abs ⊢
      ⌜∀ ℓ ∈ pairs.map Prod.fst, qTargets ℓ = none⌝ ∗
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFold inShrs) qTargets ls_pool L_ext S_ext Ω_n ρ_abs := by
    unfold OwnIntermWith
    iintro ⟨⟨%h1, %h2, %h3, %h4, %h5, %h6, %h7, %hqt, %h9, %h10, %h11, %h12, %h13⟩, Hrest⟩
    isplitl []
    · ipureintro; intro ℓ hmem
      cases hq : qTargets ℓ with
      | none => rfl
      | some q =>
        rcases hqt ℓ q hq with ⟨hbor | hin, hnshr, _⟩
        · exact False.elim (hpairs_fl ℓ hmem (containsLoan_of_containsBorrowShrRes_state hbor))
        · obtain ⟨x, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hin
          exact False.elim (hnshr (hin_shr x hx))
    · isplitl []; · ipureintro; exact ⟨h1, h2, h3, h4, h5, h6, h7, hqt, h9, h10, h11, h12, h13⟩
      · iexact Hrest
  icases hqt_fresh $$ Hint with ⟨%hq_fr, Hint⟩
  icases OwnIntermWith.fresh_none_all (pairs.map Prod.fst) hpairs_fl hq_fr $$ Hint with ⟨Hint, %hnone_fr⟩
  unfold OwnIntermWith
  icases Hint with ⟨⟨%_, %hnd_n, %hls_nd, %hcov_p, %hpool_ls, %henv_ls, %habs_ls, %hqt, %hS_dom, %hfsl_n, %hagree_n, %hL_ext, %hS_ext⟩,
    #Hinv, Henv, Habs_n, Hpool⟩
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
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, ?_, dedupLoans_nodup _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [State.pushAbsList]; rw [List.map_append, List.nodup_append]
      refine ⟨hnd_n, hAs_nd, fun _ ha _ hb heq => ?_⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hb
      exact hAs_fresh A hA (heq ▸ ha)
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
      rw [hft_eq]; dsimp only [State.pushAbsList] at hg ⊢
      have hcl : Ω_n.containsLoan ℓ := State.containsLoan_of_containsLoanShr (.inl ⟨id, v, hg, hc⟩)
      have hnot : ℓ ∉ shrs.map RetShrLeaf.ℓ_out := fun hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm; exact he_fl e he hcl
      rw [FracMap.add_apply, hf_full_none ℓ hnot, optQpAdd_none_left]
      exact henv_ls ℓ ⟨id, v, hg, hc⟩
    · intro ℓ A hA hc
      rw [hft_eq]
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
      · rw [hft_eq, FracMap.add_apply, hf_full_none ℓ hnot, optQpAdd_none_left]; exact hft_q
    · intro ℓ hs
      rw [hft_eq, FracMap.add_apply] at hs
      by_cases hm : ℓ ∈ shrs.map RetShrLeaf.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        simp [S', overrideShrCtx_mem hshrs_nd he]
      · rw [hf_full_none ℓ hm, optQpAdd_none_left] at hs
        simp [S', overrideShrCtx_not_mem hm, hS_dom ℓ hs]
    · intro ℓ v_shr hf
      by_cases hm : ℓ ∈ shrs.map RetShrLeaf.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rw [hfsl_mem e he] at hf; cases hf
        obtain ⟨hρ_s, hp_s, hsz_s⟩ := he_sym e he
        exact ⟨e.u_pl, e.hv, overrideShrCtx_mem hshrs_nd he, ownPlainValTy_hasNoLoanShr hp_s,
          hρ_s, hp_s, hsz_s⟩
      · rw [hfsl_not ℓ hm] at hf
        obtain ⟨u_pl, hv_s, hSℓ, hns, hvm⟩ := hfsl_n ℓ v_shr hf
        refine ⟨u_pl, hv_s, (overrideShrCtx_not_mem hm).trans hSℓ, hns,
          ValMatchesLLBC.congr_LS ?_ ?_ hvm⟩
        · intro ℓ' hc; exact (hLS_old ℓ' (containsLoan_of_findSharedLoanVal? hf (.inr hc))).1.symm
        · intro ℓ' hc; exact (hLS_old ℓ' (containsLoan_of_findSharedLoanVal? hf (.inr hc))).2.symm
    · intro ℓ u_pl hv_s hq0 hSℓ
      dsimp only [S'] at hSℓ
      by_cases hm : ℓ ∈ shrs.map RetShrLeaf.ℓ_out
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        rw [overrideShrCtx_mem hshrs_nd he] at hSℓ; cases hSℓ
        refine ⟨.sym e.σ e.τ, hfsl_mem e he, ?_⟩
        rw [← (he_sym e he).1]; exact .sym e.σ e.τ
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
  isplitl []; · iexact Hinv
  dsimp only [State.pushAbsList]
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω_n.env) fun {id v} hget =>
      (OwnIdEntry.congr_loanMap fun ℓ hc => (hLS_old ℓ (.inl ⟨id, v, hget, hc⟩)).1).trans
        (OwnIdEntry.congr_shrCtx fun ℓ hc => (hLS_old ℓ (.inl ⟨id, v, hget, hc⟩)).2)) $$ Henv
  isplitl [Habs_n Habs_As]
  · iapply (OwnAbsList.pushAbsList Ω_n.abs As).mpr
    isplitl [Habs_n]
    · iapply ((OwnAbsList.congr_loanMap fun B hB ℓ hc => (hLS_old ℓ (.inr ⟨B, hB, hc⟩)).1).trans
        ((OwnAbsList.congr_shrCtx fun B hB ℓ hc => (hLS_old ℓ (.inr ⟨B, hB, hc⟩)).2).trans
          (OwnAbsList.congr_fracs hreq_old hout_old))) $$ Habs_n
    · iexact Habs_As
  · iapply (shrTokBag_add (GF := GF) L' S' f_half f_pool' ls_pool').mpr
    isplitl [Hraw_half]
    · have hmap_eq : (shrs.map fun e => (e.ℓ_pl, e.q.half.toShrFrac, e.u_pl)) =
          (shrs.map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl)).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2) := by
        rw [List.map_map]
        refine List.map_congr_left fun e he => ?_
        have hL_e : L' e.ℓ_out = e.ℓ_pl :=
          overrideLoanMap_mem hpairs_nd (List.mem_append_right _ (List.mem_map_of_mem (f := fun x : RetShrLeaf => (x.ℓ_out, x.ℓ_pl)) he))
        simp [hL_e]
      irevert Hraw_half; rw [hmap_eq]; iintro Hraw_half
      iapply (shrTokBag_shrFold_iff_rawShrTokBag (GF := GF) (L := L') (S := S')
        (dedupLoans_nodup _) _ (fun x hx => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact ⟨mem_dedupLoans.mpr (List.mem_append_right _ (List.mem_map_of_mem he)),
            e.hv, overrideShrCtx_mem hshrs_nd he⟩)).mpr $$ Hraw_half
    · have hpool_not : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∉ pairs.map Prod.fst :=
        fun ℓ hs hm => by rw [(hnone_fr ℓ hm).2.1] at hs; cases hs
      ihave Hpool1 := (shrTokBag_congr_loanMap (GF := GF) fun ℓ _ hs =>
        (overrideLoanMap_not_mem (hpool_not ℓ hs)).symm) $$ Hpool
      ihave Hpool2 := (shrTokBag_congr_shrCtx (GF := GF) fun ℓ _ hs =>
        (overrideShrCtx_not_mem fun hm => hpool_not ℓ hs
          (by rw [hpairs_fst]; exact List.mem_append_right _ hm)).symm) $$ Hpool1
      iapply (shrTokBag_relist (GF := GF) (L := L') (S := S') hls_nd (dedupLoans_nodup _) hcov_p
        fun ℓ hs => mem_dedupLoans.mpr (List.mem_append_left _ (hcov_p ℓ hs))).1 $$ Hpool2

private theorem callSymbolic_abs_entry_facts {Ω_n : LLBCSharp.State} {fd : FunDecl}
    {argVals : List Val} {absIds : List AbsId} {A_in A_out : RegionVar → List Val} {v_out : Val}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeaf} {shrs : List RetShrLeaf} {syms : List RetSymLeaf}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)} {L : Loan → LLBC.Loan}
    (hlen_a : absIds.length = fd.regions.length)
    (hin : ∀ r ∈ fd.regions, ProjInputs r argVals (fd.params.map Prod.snd) (A_in r))
    (hout : ProjOutput Ω_n fd.retTy v_out A_out)
    (hdisj : ∀ v ∈ argVals, ∀ ℓ, v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false)
    (hb : RetOutBundle fd.retTy v_out A_out v_ret_llbc hv_ret shrRets muts shrs syms)
    (he_reg : ∀ e ∈ shrs, e.ρ ∈ fd.regions)
    (hfa_pi : ∀ r, List.Forall₂ (fun v_τ v_l => ∀ u_in, ProjInput r v_τ.1 v_τ.2 u_in →
        List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
          (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2 v_l))
      (argVals.zip (fd.params.map Prod.snd)) arg_llbcs)
    (hin_bshr : ∀ r us_in, ProjInputs r argVals (fd.params.map Prod.snd) us_in → ∀ ℓ,
      ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) :
    let pairs := (muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))
    let L' := overrideLoanMap L pairs
    let As := (absIds.zip fd.regions).map fun p =>
      RegionAbs.mk p.1 [p.2] ((A_in p.2).flatMap Val.flattenProjInput ++ A_out p.2)
    (∀ r ∈ fd.regions,
      let A_vals := (A_in r).flatMap Val.flattenProjInput ++ A_out r
      (A_vals.flatMap activeLoanMutTys).map (fun p => (L' p.1, p.2)) = llbcLoansAt r fd.retTy v_ret_llbc ∧
      (A_vals.flatMap activeBorrowMutTys).map (fun p => (L' p.1, p.2)) =
        ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2) ∧
      (∀ ℓ, (shrFold ((shrs.filter fun e => e.ρ == r).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).isSome =
        Bool.true → A_vals.any (Val.containsLoanShr ℓ) = Bool.true) ∧
      (∀ ℓ, (shrFold (inShrs.filter fun x => x.1 == r) ℓ).isSome = A_vals.any (Val.containsBorrowShrRes ℓ))) ∧
    (∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeaf.ℓ_out) ∧
    (∀ A ∈ As, ∀ ℓ, A.containsLoanMut ℓ = Bool.true → ℓ ∈ muts.map RetMutLeaf.ℓ_out) := by
  intro pairs L' As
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
        ⟨m.ρ, _, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm, rfl, rfl⟩), by simp [Val.containsLoan]⟩)
    · exact hdisj v hv e.ℓ_out ((ProjOutput.containsLoan_abs_iff hout e.ℓ_out).mp
        ⟨e.ρ, _, (hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩), by simp [Val.containsLoan]⟩)
  have hin_no_lm : ∀ r ∈ fd.regions, ((A_in r).flatMap Val.flattenProjInput).flatMap activeLoanMutTys = [] :=
    fun r hr => List.flatMap_eq_nil_iff.mpr fun w hw => by
      rcases ProjInputs.vals_in_abs (hin r hr) w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hout_no_bm : ∀ r, (A_out r).flatMap activeBorrowMutTys = [] :=
    fun r => List.flatMap_eq_nil_iff.mpr fun w hw => by
      rcases (hb.out_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hout_no_bs : ∀ r ℓ, (A_out r).any (Val.containsBorrowShrRes ℓ) = Bool.false :=
    fun r ℓ => List.any_eq_false.mpr fun w hw => Bool.eq_false_iff.mp (by
      rcases (hb.out_mem r w).mp hw with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
  have hin_no_ls : ∀ r ∈ fd.regions, ∀ ℓ,
      ((A_in r).flatMap Val.flattenProjInput).any (Val.containsLoanShr ℓ) = Bool.false :=
    fun r hr ℓ => List.any_eq_false.mpr fun w hw => Bool.eq_false_iff.mp (by
      rcases ProjInputs.vals_in_abs (hin r hr) w hw with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl)
  refine ⟨fun r hr => ⟨?_, ?_, ?_, ?_⟩, fun ℓ => ⟨?_, ?_⟩, fun A hA ℓ hc => ?_⟩
  · rw [List.flatMap_append, hin_no_lm r hr, List.nil_append, hb.mut_out r, hb.mut_llbc r, List.map_map]
    refine List.map_congr_left fun m hm => ?_
    have hL_m : L' m.ℓ_out = m.ℓ_pl := overrideLoanMap_mem hpairs_nd
      (List.mem_append_left _ (List.mem_map_of_mem (f := fun x : RetMutLeaf => (x.ℓ_out, x.ℓ_pl)) (List.mem_filter.mp hm).1))
    simp [hL_m]
  · rw [List.flatMap_append, hout_no_bm r, List.append_nil]
    exact forall₂_map_eq_of_fst_snd (callSymbolic_zip_borrowMut_match (hin r hr)
      (callSymbolic_borrowMut_override hdisj_p (hfa_pi r)))
  · intro ℓ hs
    obtain ⟨_, hx, rfl⟩ := (shrFold_isSome_iff _ ℓ).mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨he_m, he_r⟩ := List.mem_filter.mp he
    rw [List.any_append, Bool.or_eq_true]; right
    exact List.any_eq_true.mpr ⟨.loanShr e.ℓ_out (.sym e.σ e.τ),
      (hb.out_mem r _).mpr (.inl ⟨e, he_m, beq_iff_eq.mp he_r, rfl⟩), by simp [Val.containsLoanShr]⟩
  · intro ℓ
    rw [List.any_append, hout_no_bs r ℓ, Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    rw [shrFold_isSome_iff, hin_bshr r _ (hin r hr) ℓ]
    exact ⟨fun ⟨x, hx, hℓ⟩ => ⟨x, (List.mem_filter.mp hx).1, beq_iff_eq.mp (List.mem_filter.mp hx).2, hℓ⟩,
      fun ⟨x, hx, hr', hℓ⟩ => ⟨x, List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hr'⟩, hℓ⟩⟩
  · rintro ⟨A, hA, hc⟩
    obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    simp only [RegionAbs.containsLoanShr, List.any_append, hin_no_ls r (List.of_mem_zip hz).2 ℓ,
      Bool.false_or, List.any_eq_true] at hc
    obtain ⟨w, hw, hwc⟩ := hc
    rcases (hb.out_mem r w).mp hw with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
    · simp only [Val.containsLoanShr, Val.containsLoanShr, Bool.or_false, beq_iff_eq] at hwc
      subst hwc; exact List.mem_map_of_mem he
    · simp [Val.containsLoanShr] at hwc
  · intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, hz⟩ := exists_mem_zip_of_mem_right hlen_a e.ρ (he_reg e he)
    exact ⟨RegionAbs.mk a [e.ρ] ((A_in e.ρ).flatMap Val.flattenProjInput ++ A_out e.ρ),
      List.mem_map_of_mem hz, List.any_eq_true.mpr ⟨.loanShr e.ℓ_out (.sym e.σ e.τ),
        List.mem_append_right _ ((hb.out_mem e.ρ _).mpr (.inl ⟨e, he, rfl, rfl⟩)),
        by simp [Val.containsLoanShr]⟩⟩
  · obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    have hr := (List.of_mem_zip hz).2
    simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
    obtain ⟨w, hw, hwc⟩ := hc
    rcases List.mem_append.mp hw with hw_in | hw_out
    · rcases ProjInputs.vals_in_abs (hin r hr) w hw_in with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;>
        simp [Val.containsLoanMut] at hwc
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
    (hf : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some (.sym σ τ')) :
    ∀ {v : Val}, valHasBorrowShrWithTy ℓ τ v = Bool.true → (v.expandShrLoans As).containsSym σ = Bool.true
  | .borrowShr ℓ₀ τ₀, h => by
    simp only [valHasBorrowShrWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.expandShrLoans, h.1, hf, Val.containsSym]
  | .pair v₀ v₁, h => by
    simp only [valHasBorrowShrWithTy, Bool.or_eq_true, Val.expandShrLoans, Val.containsSym] at h ⊢
    exact h.imp (val_containsSym_expandShrLoans_of_borrowShr hf) (val_containsSym_expandShrLoans_of_borrowShr hf)
  | .left _ _, h | .right _ _, h | .borrowMut _ _, h | .loanShr _ _, h => by
    simp only [valHasBorrowShrWithTy, Val.expandShrLoans, Val.containsSym] at h ⊢
    exact val_containsSym_expandShrLoans_of_borrowShr hf h
  | .lit _, h | .rawPtr _ _ _, h | .sym _ _, h | .bot _, h | .loanMut _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp [valHasBorrowShrWithTy] at h

private theorem projOutput_expandShrLoans_freshSym {Ω : LLBCSharp.State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val} {As : List RegionAbs} {shrs : List RetShrLeaf}
    (hout : ProjOutput Ω τ v_out A_out)
    (hfsl_inv : ∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
      ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = .sym e.σ e.τ)
    (he_fs : ∀ e ∈ shrs, Ω.FreshSym e.σ) :
    ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω.FreshSym σ := by
  induction hout with
  | symbolic _ hfs =>
    intro σ hc; simp only [Val.expandShrLoans, Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs
  | pair _ _ _ ih₀ ih₁ =>
    intro σ hc; simp only [Val.expandShrLoans, Val.containsSym, Bool.or_eq_true] at hc
    exact hc.elim (ih₀ σ) (ih₁ σ)
  | @shared _ _ _ ℓ₀ _ _ _ =>
    intro σ hc; dsimp only [Val.expandShrLoans] at hc
    cases hfs : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) with
    | none => rw [hfs] at hc; simp [Val.containsSym] at hc
    | some w =>
      rw [hfs] at hc; obtain ⟨e, he, _, rfl⟩ := hfsl_inv ℓ₀ w hfs
      simp only [Val.containsSym, beq_iff_eq] at hc; exact hc ▸ he_fs e he
  | «mut» _ hfs _ =>
    intro σ hc; simp only [Val.expandShrLoans, Val.containsSym, beq_iff_eq] at hc; exact hc ▸ hfs

private theorem callSymbolic_lookup_tmpVar0 (v_exp : Val) (hv_ret : HLLC.Val) (ρ_pre : HLLCEnv)
    (backVars : List _) (backHVs : List HLLC.Val)
    (hno : ∀ x ∈ backVars, x ≠ tmpVar 0) :
    (bindValSymsEnv v_exp hv_ret
      (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))).lookup? (tmpVar 0) = some hv_ret := by
  rw [lookup?_bindValSymsEnv_of_not_mem_allSyms _ _ _ (fun σ _ => (symVar_ne_tmpVar σ 0).symm),
    List.zip_cons_cons, setList_cons, lookup?_setList_of_not_mem _ _ (fun hm => by
      obtain ⟨⟨_, _⟩, hx, rfl⟩ := List.mem_map.mp hm
      exact hno (tmpVar 0) (List.of_mem_zip hx).1 rfl)]
  simp [HLLCEnv.lookup?_set]

private theorem map_fst_zip_eq_of_length_eq {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (_ :: ·) (map_fst_zip_eq_of_length_eq (Nat.succ.inj h))

private theorem callSymbolic_effBackHVs_eq {Ω_n : LLBCSharp.State} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs} {v_out : Val} {backHVs : List HLLC.Val}
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) :
    (if fd.hasMutSignature then backHVs
     else As.map fun A => .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))) =
    (if fd.hasMutSignature then backHVs
     else fd.regions.map fun _ => unitBackHV) := by
  cases hm : fd.hasMutSignature
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_params : fd.params.any (fun p => p.2.hasMutBorrows) = Bool.false := by
      simp only [FunDecl.hasMutSignature, Bool.or_eq_false_iff] at hm; exact hm.1.2
    have hnil := callSymbolic_borrowMutTys_eq_nil_of_hasMut_false hinst hm_params
    obtain ⟨absIds, _, _, hlen_a, _, _, _, _, _, _, rfl⟩ := InstSig.abs_spec hinst
    have h1 : ∀ l : List RegionAbs, (∀ A ∈ l, A.borrowMutTys = []) →
        (l.map fun A => HLLC.Val.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))) =
        List.replicate l.length unitBackHV := by
      intro l hl
      induction l with
      | nil => rfl
      | cons A tl ih =>
        rw [List.map_cons, hl A (.head _), ih (fun B hB => hl B (.tail _ hB)), List.length_cons,
          List.replicate_succ]
        rfl
    have h2 : ∀ rs : List RegionVar, (rs.map fun _ => unitBackHV) = List.replicate rs.length unitBackHV := by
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
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hroot : Ω_abs.get? (.var dest.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hv_upd : v_root.update (holeToValHole h) v_out = some w_root)
    (hu_abs : Ω_abs.get? (.unnamed u) = none)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ) :
    ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p).containsLoan ℓ := by
  intro ℓ ℓ_pl hLe
  have hc_abs : Ω_abs.containsLoan ℓ := habs ▸ callSymbolic_containsLoan_abs hargs hinst (hL_ext_dom0 ℓ ℓ_pl hLe)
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

private theorem callSymbolic_final_abs_symWT {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State}
    {As : List RegionAbs} {v_out v_p : Val} {u : Unnamed} {h : Hole}
    {ρ₀ ρ_abs ρ_final : HLLCEnv} {shrs : List RetShrLeaf}
    (habs : Ω_abs = Ω_n.pushAbsList As) (habs_n_eq : Ω_n.abs = Ω₀.abs)
    (hnotAbs : h.insideAbs = Bool.false) (hupd : Ω_abs.update h v_out = some Ω')
    (hsymWT₀ : ∀ σ τ, (∃ A ∈ Ω₀.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ))
    (hρ_abs_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.lookup? (symVar σ) = ρ₀.lookup? (symVar σ))
    (hρ_fin_nf : ∀ σ, ¬ Ω_abs.FreshSym σ → ρ_final.lookup? (symVar σ) = ρ_abs.lookup? (symVar σ))
    (hρ_fin_exp : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true →
      ρ_final.lookup? (symVar σ) = ρ_abs.lookup? (symVar σ))
    (hAs_new : ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.true →
      ∃ e ∈ shrs, σ = e.σ ∧ τ = e.τ ∧ (v_out.expandShrLoans As).containsSym e.σ = Bool.true)
    (he_sym : ∀ e ∈ shrs, ρ_abs.lookup? (symVar e.σ) = some e.hv ∧ OwnPlainValTy e.τ e.u_pl e.hv) :
    ∀ σ τ, (∃ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_final.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ) := by
  intro σ τ ⟨A, hA, w, hw, hc⟩
  rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs] at hA
  change A ∈ Ω_n.abs ++ As at hA
  rcases List.mem_append.mp hA with hA_n | hA_As
  · have hcs := valContainsSym_of_valContainsSymWithTy hc
    have hnf_n : ¬ Ω_n.FreshSym σ := fun hf => hf (.inr ⟨A, hA_n, List.any_eq_true.mpr ⟨w, hw, hcs⟩⟩)
    have hnf_abs : ¬ Ω_abs.FreshSym σ := fun hf => hf (habs ▸ .inr ⟨A, List.mem_append_left _ hA_n,
      List.any_eq_true.mpr ⟨w, hw, hcs⟩⟩)
    rw [hρ_fin_nf σ hnf_abs, hρ_abs_nf σ hnf_n]
    exact hsymWT₀ σ τ ⟨A, habs_n_eq ▸ hA_n, w, hw, hc⟩
  · obtain ⟨e, he, rfl, rfl, hexp⟩ := hAs_new A hA_As w hw σ τ hc
    obtain ⟨hρ_e, hp_e⟩ := he_sym e he
    exact ⟨e.hv, (hρ_fin_exp e.σ hexp).trans hρ_e, hp_e.valHasType []⟩

private theorem mem_zip_map_abs_of_mem_zip3 {A_in A_out : RegionVar → List Val} :
    ∀ {ids : List AbsId} {rs : List RegionVar} {vbs : List HLLC.Val} {q : AbsId × RegionVar × HLLC.Val},
      q ∈ ids.zip (rs.zip vbs) →
      (RegionAbs.mk q.1 [q.2.1] ((A_in q.2.1).flatMap Val.flattenProjInput ++ A_out q.2.1), q.2.2) ∈
        ((ids.zip rs).map fun p =>
          RegionAbs.mk p.1 [p.2] ((A_in p.2).flatMap Val.flattenProjInput ++ A_out p.2)).zip vbs
  | _ :: _, _ :: _, _ :: _, _, .head _ => .head _
  | _ :: _, _ :: _, _ :: _, _, .tail _ h => .tail _ (mem_zip_map_abs_of_mem_zip3 h)

private theorem callSymbolic_push_abs_and_synth {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog_hllc : HLLC.Prog}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {bMap : Var → Option PL.BlockId} {fracsEnv₁ loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap} {f_pool₁ qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n Ω_abs : LLBCSharp.State} {ρ₀ ρ_n : HLLCEnv} {dest : Place}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    {arg_llbcs : List LLBC.Val} {v_ret_llbc : LLBC.Val} {hv_ret : HLLC.Val} {backHVs : List HLLC.Val}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hrho₀ : ρ₀.NoTmpVars) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hchg_n : ∀ x, ρ_n.lookup? x ≠ ρ₀.lookup? x → ∃ σ, x = symVar σ ∧ Ω_n.FreshSym σ)
    (hρ_ne_n : ∀ y, (∀ σ, y ≠ symVar σ) → ρ_n.lookup? y = ρ₀.lookup? y)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hty_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hsm_ret : ShrTokMatch shrRets (llbcShrLeaves fd.retTy v_ret_llbc hv_ret))
    (hfa_pi : ∀ r, List.Forall₂ (fun v_τ v_l => ∀ u_in, ProjInput r v_τ.1 v_τ.2 u_in →
        List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
          (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2 v_l))
      (argVals.zip (fd.params.map Prod.snd)) arg_llbcs)
    (hin_bshr : ∀ r us_in, ProjInputs r argVals (fd.params.map Prod.snd) us_in → ∀ ℓ,
      ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0))
    (hpure : HLLC.Iris.pureShrM GF = Bool.true → (!fd.emitBack) = Bool.true) :
    let hasMut := fd.hasMutSignature
    let effBackHVs := if hasMut then backHVs else As.map fun A =>
      .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))
    let ρ_abs := bindValSymsEnv (v_out.expandShrLoans As) hv_ret
      (setList ρ_n ((As.map fun A => backVar A.absId).zip effBackHVs))
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv₁ loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool₁ (shrFold inShrs) qTargets ls_pool L_ext S_ext Ω_n ρ_n -∗
      rawShrTokBag (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      ([∗list] p ∈ fd.regions.zip (if hasMut then backHVs else fd.regions.map fun _ => unitBackHV),
        ConcreteAbsInterpG E prog_hllc (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 (inShrs.map fun x => (x.1, L x.2.1, x.2.2))) p.2 (!fd.emitBack)) -∗
      ∃ (L' : Loan → LLBC.Loan) (S' : ShrCtx) (fracsReq' fracsOut' : AbsId → FracMap)
        (f_pool_abs f_half : FracMap) (ls_pool' : List Loan) (shrs : List RetShrLeaf),
        ⌜(ρ_abs.lookup? (progVar dest.rootVar) = ρ₀.lookup? (progVar dest.rootVar)) ∧
          (∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.lookup? (symVar σ) = ρ₀.lookup? (symVar σ)) ∧
          (∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ) ∧
          (∀ A ∈ As, ∀ ℓ σ τ', .loanShr ℓ (.sym σ τ') ∈ A.vals →
            ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.σ = σ ∧ e.τ = τ') ∧
          (∀ ℓ w, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w →
            ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ w = .sym e.σ e.τ) ∧
          (∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
            some (.sym e.σ e.τ) ∧ ρ_abs.lookup? (symVar e.σ) = some e.hv ∧ OwnPlainValTy e.τ e.u_pl e.hv)⌝ ∗
        OwnValFrac L' S' ρ_abs f_half v_out v_ret_llbc hv_ret ∗
        OwnIntermWith E prog_hllc L' S' uMap bMap fracsEnv₁ loanFracsEnv fracsReq' fracsOut'
          f_pool_abs f_half qTargets ls_pool' L_ext S_ext Ω_abs ρ_abs := by
  intro hasMut effBackHVs ρ_abs
  obtain ⟨absIds, A_in, A_out, hlen_a, had_nd, had_fr, _, hin, hout, hdisj, hAs_eq⟩ := InstSig.abs_spec hinst
  obtain ⟨muts, shrs, syms, hb, hm_rf, he_rf, hsy_fr, hval_synth⟩ :=
    RetOutBundle.exists_of_projOutput (GF := GF) hout hty_ret hsm_ret
  have he_reg : ∀ e ∈ shrs, e.ρ ∈ fd.regions := fun e he => hret_regs e.ρ (he_rf e he).1
  have he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out := fun e he => (he_rf e he).2
  have hm_fl : ∀ m ∈ muts, Ω_n.FreshLoan m.ℓ_out := fun m hm => (hm_rf m hm).2
  have he_fs : ∀ e ∈ shrs, Ω_n.FreshSym e.σ := fun e he => by
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp (hb.shr_plain e he).2.2.2; injection hsq with h1; exact h1 ▸ hsy_fr s hs
  have habs_fsl := callSymbolic_abs_findSharedLoan? hlen_a hin hb he_reg he_fl
  have hent := callSymbolic_abs_entry_facts hlen_a hin hout hdisj hb he_reg hfa_pi hin_bshr
  have hAs_ids : As.map RegionAbs.absId = absIds := by
    rw [hAs_eq, List.map_map]; exact map_fst_zip_eq_of_length_eq hlen_a
  have hAs_nd : (As.map RegionAbs.absId).Nodup := hAs_ids ▸ had_nd
  have hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact had_fr A.absId (hAs_ids ▸ List.mem_map_of_mem hA) ⟨B, hB, hBid⟩
  have hv_exp_sym := projOutput_expandShrLoans_freshSym hout (hAs_eq ▸ habs_fsl.2.2) he_fs
  have hlen_r : As.length = fd.regions.length := by
    rw [hAs_eq, List.length_map, List.length_zip, hlen_a, Nat.min_self]
  have hlen_eff : effBackHVs.length = fd.regions.length := by
    dsimp only [effBackHVs, hasMut]; rw [callSymbolic_effBackHVs_eq hinst]
    cases hm : fd.hasMutSignature
    · simp
    · simp only [hm, ↓reduceIte] at hlen_b ⊢; exact hlen_b
  have hρ_abs := callSymbolic_rho_abs_facts (dest := dest) (hv_ret := hv_ret)
    hrho₀ hchg_n hv_exp_sym hAs_nd hAs_fresh (hlen_r.trans hlen_eff.symm)
  let pairs := (muts.map fun m => (m.ℓ_out, m.ℓ_pl)) ++ (shrs.map fun e => (e.ℓ_out, e.ℓ_pl))
  let L' := overrideLoanMap L pairs
  let S' := overrideShrCtx S shrs
  have hpairs_nd : (pairs.map Prod.fst).Nodup := by
    rw [show pairs.map Prod.fst = muts.map RetMutLeaf.ℓ_out ++ shrs.map RetShrLeaf.ℓ_out from by
      simp [pairs, List.map_append, List.map_map, Function.comp_def], List.nodup_append]
    refine ⟨hb.muts_out_nodup, hb.shrs_out_nodup, fun _ ha _ hb' heq => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb'
    exact hb.out_mut_shr_disj m hm e he heq
  have hL_m : ∀ m ∈ muts, L' m.ℓ_out = m.ℓ_pl := fun m hm => overrideLoanMap_mem hpairs_nd
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun x : RetMutLeaf => (x.ℓ_out, x.ℓ_pl)) hm))
  have hL_e : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl := fun e he => overrideLoanMap_mem hpairs_nd
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun x : RetShrLeaf => (x.ℓ_out, x.ℓ_pl)) he))
  have hS_e : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv) :=
    fun e he => overrideShrCtx_mem hb.shrs_out_nodup he
  have hsy_bind : ∀ s ∈ syms, ρ_abs.lookup? (symVar s.σ) = some s.hv :=
    (hb.bind_syms As _ fun e he => hAs_eq ▸ (habs_fsl.1 e he).1).1
  have he_sym_full : ∀ e ∈ shrs, ρ_abs.lookup? (symVar e.σ) = some e.hv ∧
      OwnPlainValTy e.τ e.u_pl e.hv ∧ e.u_pl.sizeof = e.τ.sizeof := fun e he => by
    obtain ⟨_, hp, hsz, hsm⟩ := hb.shr_plain e he
    obtain ⟨s, hs, hsq⟩ := List.mem_map.mp hsm
    injection hsq with h1 hsq; injection hsq with _ hsq; injection hsq with _ h4
    exact ⟨h1 ▸ h4 ▸ hsy_bind s hs, hp, hsz⟩
  have hLS_in : ∀ x ∈ inShrs, L' x.2.1 = L x.2.1 ∧ S' x.2.1 = S x.2.1 := fun x hx => by
    have hcl := State.containsLoan_of_containsLoanShr (hin_mem x hx).2.1
    refine ⟨overrideLoanMap_not_mem fun hm => ?_, overrideShrCtx_not_mem fun hm => ?_⟩
    · simp only [pairs, List.map_append, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨_, ⟨m, hm', rfl⟩, hm_eq⟩ | ⟨_, ⟨e, he', rfl⟩, he_eq⟩
      · dsimp only at hm_eq; rw [← hm_eq] at hcl; exact hm_fl m hm' hcl
      · dsimp only at he_eq; rw [← he_eq] at hcl; exact he_fl e he' hcl
    · obtain ⟨e, he', he_eq⟩ := List.mem_map.mp hm; rw [← he_eq] at hcl; exact he_fl e he' hcl
  let reqPairs := (absIds.zip fd.regions).map fun p =>
    (p.1, shrFold ((shrs.filter fun e => e.ρ == p.2).map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)))
  let outPairs := (absIds.zip fd.regions).map fun p => (p.1, shrFold (inShrs.filter fun x => x.1 == p.2))
  let fracsReq' := overrideAbsFrac fracsAbsReq reqPairs
  let fracsOut' := overrideAbsFrac fracsAbsOut outPairs
  have hreq_fst : reqPairs.map Prod.fst = absIds := by
    simp only [reqPairs, List.map_map]; exact map_fst_zip_eq_of_length_eq hlen_a
  have hout_fst : outPairs.map Prod.fst = absIds := by
    simp only [outPairs, List.map_map]; exact map_fst_zip_eq_of_length_eq hlen_a
  have hreq_nd : (reqPairs.map Prod.fst).Nodup := by rw [hreq_fst]; exact had_nd
  have hout_nd : (outPairs.map Prod.fst).Nodup := by rw [hout_fst]; exact had_nd
  obtain ⟨hfold_As, hown_As⟩ := concreteAbsInterpG_list_to_ownAbsList
    (GF := GF) (E := E) (prog_hllc := prog_hllc) (L' := L') (S' := S') (ρ_abs := ρ_abs)
    (fracsReq' := fracsReq') (fracsOut' := fracsOut')
    (loansInFn := fun r => llbcLoansAt r fd.retTy v_ret_llbc)
    (borrowsOutFn := fun r => (fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt r q.1.2 q.2)
    (shrInFn := fun r => shrTokAt r shrRets)
    (shrOutFn := fun r => shrTokAt r (inShrs.map fun x => (x.1, L x.2.1, x.2.2)))
    (A_in := A_in) (A_out := A_out) hS_e
    (fun x hx => by rw [(hLS_in x hx).2]; exact (hin_mem x hx).2.2) hpure
    hlen_a hlen_eff
    (fun p hp => overrideAbsFrac_mem hreq_nd (List.mem_map_of_mem hp))
    (fun p hp => overrideAbsFrac_mem hout_nd (List.mem_map_of_mem hp))
    (fun q hq => by
      have hr : q.2.1 ∈ fd.regions := (List.of_mem_zip (List.of_mem_zip hq).2).1
      obtain ⟨hm_eq, hb_eq, hqd, hfd⟩ := hent.1 q.2.1 hr
      have hsi : ((shrs.filter fun e => e.ρ == q.2.1).map fun e => (L' e.ℓ_out, e.q.toShrFrac, e.u_pl)) =
          shrTokAt q.2.1 shrRets := by rw [hb.shrRets_eq]; exact shrTokAt_map_shrs L' q.2.1 shrs hL_e
      have hso : ((inShrs.filter fun x => x.1 == q.2.1).map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
          shrTokAt q.2.1 (inShrs.map fun x => (x.1, L x.2.1, x.2.2)) := by
        rw [shrTokAt_map_inShrs, show (inShrs.map fun x => (x.1, L' x.2.1, x.2.2)) =
          inShrs.map fun x => (x.1, L x.2.1, x.2.2) from List.map_congr_left fun x hx => by rw [(hLS_in x hx).1]]
      refine ⟨hρ_abs.2.2.2.2.2.1 _ (hAs_eq ▸ mem_zip_map_abs_of_mem_zip3 hq), hm_eq, hb_eq, hsi, hso, hqd, hfd,
        fun w hw => ?_⟩
      rcases List.mem_append.mp hw with hw_in | hw_out
      · rcases ProjInputs.vals_in_abs (hin q.2.1 hr) w hw_in with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
      · rcases (hb.out_mem q.2.1 w).mp hw_out with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)
  have hfold_eq : foldAbsFrac As fracsOut' = shrFold inShrs := by
    rw [hAs_eq, hfold_As]; exact foldr_shrFold_filter_eq hnodupR inShrs fun x hx => (hin_mem x hx).1
  have hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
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
          ⟨m.ρ, _, (hb.out_mem m.ρ _).mpr (.inr ⟨m, hm', rfl, rfl⟩), by simp [Val.containsLoan]⟩, hm_fl m hm'⟩
      · obtain ⟨e, he', rfl⟩ := List.mem_map.mp hm_e
        exact ⟨(ProjOutput.containsLoan_abs_iff hout e.ℓ_out).mp
          ⟨e.ρ, _, (hb.out_mem e.ρ _).mpr (.inl ⟨e, he', rfl, rfl⟩), by simp [Val.containsLoan]⟩, he_fl e he'⟩
    rcases hor hargs (hL_ext_dom0 ℓ ℓ_pl hLe) with hn | ⟨v, hv, hvc⟩
    · exact hvo.2 hn
    · rw [hdisj v hv ℓ hvo.1] at hvc; cases hvc
  iintro Hint Hraw Habs_conc
  dsimp only [effBackHVs, hasMut] at hown_As
  irevert Habs_conc
  rw [← callSymbolic_effBackHVs_eq hinst (backHVs := backHVs)]
  iintro Habs_conc
  ihave Habs_As := hown_As $$ Habs_conc
  irevert Habs_As; rw [← hAs_eq]; iintro Habs_As
  irevert Hraw; rw [hb.shrRets_eq, List.map_map]; dsimp only [Function.comp_def]; iintro Hraw
  icases rawShrTokBag_split_half $$ Hraw with ⟨Hraw_v, Hraw_p⟩
  ihave Hv_out := hval_synth L' S' ρ_abs hL_m (fun e he => ⟨hL_e e he, hS_e e he⟩) hsy_bind $$ Hraw_v
  ihave Hint_abs := OwnIntermWith.pushAbsList_call hρ_abs.1 (fun σ hnf => (hρ_abs.2.1 σ hnf).1)
    (fun id _ _ _ => (hρ_abs.2.2.1 id).trans (hρ_ne_n _ (identToHLLC_ne_symVar id)).symm)
    (fun B hB => (hρ_abs.2.2.2.1 B hB).trans (hρ_ne_n _ fun σ => (symVar_ne_backVar σ B.absId).symm).symm)
    hAs_nd hAs_fresh
    (fun B hB => overrideAbsFrac_not_mem fun hm => had_fr B.absId (hreq_fst ▸ hm) ⟨B, hB, rfl⟩)
    (fun B hB => overrideAbsFrac_not_mem fun hm => had_fr B.absId (hout_fst ▸ hm) ⟨B, hB, rfl⟩)
    (fun A hA ℓ => by
      rw [hAs_eq] at hA; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
      rw [overrideAbsFrac_mem hreq_nd (List.mem_map_of_mem hp)]
      exact shrFold_filter_le shrs _ ℓ)
    hfold_eq hm_fl he_fl (fun x hx => (hin_mem x hx).2.1)
    (hAs_eq ▸ hent.2.1) (hAs_eq ▸ hent.2.2)
    (fun e he => hAs_eq ▸ (habs_fsl.1 e he).2) (fun ℓ hnot => hAs_eq ▸ (habs_fsl.2.1 ℓ hnot).2)
    he_sym_full hb.shrs_out_nodup hb.muts_out_nodup hb.out_mut_shr_disj hL_ext_not $$ Hint Habs_As Hraw_p
  irevert Hint_abs; rw [← habs]; iintro Hint_abs
  iexists L', S', fracsReq', fracsOut', _, _, _, shrs
  isplitl []
  · ipureintro
    refine ⟨hρ_abs.2.2.2.2.2.2, fun σ hnf => (hρ_abs.2.1 σ hnf).1.trans (hρ_abs.2.1 σ hnf).2,
      hv_exp_sym, fun A hA ℓ σ τ' hw => ?_, hAs_eq ▸ habs_fsl.2.2,
      fun e he => ⟨hAs_eq ▸ (habs_fsl.1 e he).1, (he_sym_full e he).1, (he_sym_full e he).2.1⟩⟩
    rw [hAs_eq] at hA; obtain ⟨⟨a, r⟩, hz, rfl⟩ := List.mem_map.mp hA
    rcases List.mem_append.mp hw with hw_in | hw_out
    · rcases ProjInputs.vals_in_abs (hin r (List.of_mem_zip hz).2) _ hw_in with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> cases h
    · rcases (hb.out_mem r _).mp hw_out with ⟨e, he, _, heq⟩ | ⟨_, _, _, heq⟩
      · cases heq; exact ⟨e, he, rfl, rfl, rfl⟩
      · cases heq
  · iframe Hv_out Hint_abs

private theorem callSymbolic_post_assign {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {uMap : Unnamed → Option LLBC.Unnamed}
    {fracsEnv₁ loanFracsEnv : Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool₁ qTargets : FracMap} {ls_pool : List Loan}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {ρ₀ ρ_n ρ_pre : HLLCEnv}
    {dest : Place} {args : List Operand} {fd : FunDecl} {argVals : List Val}
    {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : HLLC.Expr}
    {Ψ : HLLC.Iris.Post GF} {arg_llbcs : List LLBC.Val} {vs_ret : PL.PLVal}
    {v_ret_llbc : LLBC.Val} {u_ret : LLBC.Unnamed} {hv_ret hv_p : HLLC.Val}
    {backHVs : List HLLC.Val} {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    (hwf₀ : ReorgWF Ω₀ ρ₀) (hrho₀ : ρ₀.NoTmpVars)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hstep_n : EnvStepRel Ω₀ Ω_n) (habs_n_eq : Ω_n.abs = Ω₀.abs)
    (hchg_n : ∀ x, ρ_n.lookup? x ≠ ρ₀.lookup? x → ∃ σ, x = symVar σ ∧ Ω_n.FreshSym σ)
    (hρ_ne_n : ∀ y, (∀ σ, y ≠ symVar σ) → ρ_n.lookup? y = ρ₀.lookup? y)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (hnodupR : fd.regions.Nodup) (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hL_ext_dom0 : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ)
    (hty_ret : TyMatchesLLBC fd.retTy v_ret_llbc hv_ret)
    (hsm_ret : ShrTokMatch shrRets (llbcShrLeaves fd.retTy v_ret_llbc hv_ret))
    (hfa_pi : ∀ r, List.Forall₂ (fun v_τ v_l => ∀ u_in, ProjInput r v_τ.1 v_τ.2 u_in →
        List.Forall₂ (fun p q => L p.1 = q.1 ∧ p.2 = q.2)
          (u_in.flattenProjInput.flatMap activeBorrowMutTys) (llbcLoansAt r v_τ.2 v_l))
      (argVals.zip (fd.params.map Prod.snd)) arg_llbcs)
    (hin_bshr : ∀ r us_in, ProjInputs r argVals (fd.params.map Prod.snd) us_in → ∀ ℓ,
      ((us_in.flatMap Val.flattenProjInput).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ)
    (hin_mem : ∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s))
    (hlen_b : backHVs.length = (if fd.hasMutSignature then fd.regions.length else 0))
    (hp_pre : ρ_pre = if v_p.isBot = Bool.true then ρ₀ else ρ₀.set (anonVar u) hv_p)
    (hpeek_lu : v_p.isBot = Bool.false → ∃ hv_r, ρ₀.lookup? (progVar dest.rootVar) = some hv_r ∧
      hllcValLookup? hv_r (holeToValHole h) = some hv_p)
    (hno_tmp_k : ∀ idx, k.hasVar (tmpVar idx) = Bool.false)
    (hpure : HLLC.Iris.pureShrM GF = Bool.true → (!fd.emitBack) = Bool.true) :
    let hasMut := fd.hasMutSignature
    let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
    let k_backs := if hasMut then k else As.foldr (fun A acc =>
      HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
    let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k_backs)
    let Ψ_hllc : HLLC.Iris.Post GF := HLLC.Iris.bindVal Ψ fun v_tup =>
      HLLC.Iris.wpM E prog_hllc ((letTuple ((tmpVar 0) :: backVars) (.val v_tup) k_upd 1).substMany ρ_pre) Ψ
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv₁ loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool₁ (shrFold inShrs) qTargets ls_pool L_ext S_ext Ω_n ρ_n -∗
      LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret -∗ (u_ret ↦anon v_ret_llbc) -∗
      rawShrTokBag (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      (|={E}=> Ψ_hllc (.val (if hasMut && !fd.regions.isEmpty then hv_ret.pair (mkTupleVal backHVs) else hv_ret))) -∗
      ([∗list] p ∈ fd.regions.zip (if hasMut then backHVs else fd.regions.map fun _ => unitBackHV),
        ConcreteAbsInterpG E prog_hllc (llbcLoansAt p.1 fd.retTy v_ret_llbc)
          ((fd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          (shrTokAt p.1 shrRets) (shrTokAt p.1 (inShrs.map fun x => (x.1, L x.2.1, x.2.2))) p.2 (!fd.emitBack)) -∗
      WP ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) @ st ; E
        {{ w, |={E}=> BranchPost E prog_hllc bMap qTargets L_ext S_ext [(.unit, Ω'.set (.unnamed u) v_p)] [k] Ψ w }} := by
  intro hasMut backVars k_backs k_upd Ψ_hllc
  obtain ⟨hpwf_fin, hu_fin, hclean_fin, _, _, hAs_wf⟩ :=
    call_assign_wf_gen hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hargs hinst hnodupR habs hres hlook hupd hfresh
  obtain ⟨henv_bor_n, hshr_bor_n, _, _⟩ :=
    EvalArgs.preserves_borrowsHaveLoan hargs hwf₀.uniqueLoanShr hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan
  obtain ⟨henv_bor_abs, hshr_bor_abs, _, hv_bor_out⟩ :=
    InstSig.preserves_borrowsHaveLoan hinst hret_regs henv_bor_n hshr_bor_n
  have hu_abs : Ω_abs.UniqueLoanShr :=
    habs ▸ (call_pushAbsList_wf_gen hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hargs hinst hnodupR).2.1
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  obtain ⟨henv_bor_fin, hshr_bor_fin⟩ :=
    assign_write_borrowsHaveLoan hu_abs (habs ▸ henv_bor_abs) (habs ▸ hshr_bor_abs) hlook hupd hfresh hnotAbs (habs ▸ hv_bor_out)
  obtain ⟨absIds, _, _, hlen_a, had_nd, had_fr, _, _, hout, _, hAs_eq⟩ := InstSig.abs_spec hinst
  obtain ⟨hv_nosh, hv_lmut⟩ := ProjOutput.valHasNoLoanShr_and_noLoanMut hout
  have hlen_r : As.length = fd.regions.length := by
    rw [hAs_eq, List.length_map, List.length_zip, hlen_a, Nat.min_self]
  have hAs_ids : As.map RegionAbs.absId = absIds := by
    rw [hAs_eq, List.map_map]; exact map_fst_zip_eq_of_length_eq hlen_a
  have hAs_nd : (As.map RegionAbs.absId).Nodup := hAs_ids ▸ had_nd
  have hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId := fun A hA hm => by
    obtain ⟨B, hB, hBid⟩ := List.mem_map.mp hm
    exact had_fr A.absId (hAs_ids ▸ List.mem_map_of_mem hA) ⟨B, hB, hBid⟩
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
  let effBackHVs := if hasMut then backHVs else As.map fun A =>
    .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))
  let ρ_abs := bindValSymsEnv (v_out.expandShrLoans As) hv_ret
    (setList ρ_n ((As.map fun A => backVar A.absId).zip effBackHVs))
  iintro Hint #Hvc_ret Hanon_ret Hraw Hfupd_tup Habs_conc
  icases (callSymbolic_push_abs_and_synth (dest := dest) hrho₀ hargs hchg_n hρ_ne_n hinst hnodupR
    hret_regs habs hL_ext_dom0 hty_ret hsm_ret hfa_pi hin_bshr hin_mem hlen_b hpure) $$
    Hint Hraw Habs_conc with ⟨%L', %S', %fracsReq', %fracsOut', %f_pool_abs, %f_half, %ls_pool', %shrs,
      ⟨%hρ_abs_dest, %hρ_abs_nf, %hv_exp_sym, %hAs_ls_inv, %hfsl_inv, %he_sym⟩, Hv_out, Hint_abs⟩
  have hAs_sym_exp : ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, w.containsSym σ = Bool.true →
      (v_out.expandShrLoans As).containsSym σ = Bool.true := fun A hA w hw σ hc => by
    obtain ⟨_, _, ⟨ℓ', τ', hw_eq, hbshr⟩⟩ := (hAs_wf A hA w hw).2 σ hc
    obtain ⟨e, he, rfl, rfl, _⟩ := hAs_ls_inv A hA ℓ' σ τ' (hw_eq ▸ hw)
    exact val_containsSym_expandShrLoans_of_borrowShr (he_sym e he).1 hbshr
  have hρ_dummy := callSymbolic_rho_upd_and_final_facts (dest := dest) (hv_p := hv_p) (hv_ret := hv_ret) (hv_upd := hv_ret)
    habs hrho₀ hchg_n hp_pre hv_exp_sym hAs_sym_exp hAs_nd hAs_fresh hlen_r hlen_b hu_abs_none
  have hno_bv : ∀ x ∈ backVars, x ≠ tmpVar 0 := fun x hx => by
    dsimp only [backVars] at hx; split at hx
    · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx; exact backVar_ne_tmpVar B.absId 0
    · cases hx
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hint_abs
  icases OwnIntermWith.move_root_to_unnamed_ag hroot_abs hu_abs_none $$ Hint_abs with ⟨Hx, Hclose⟩
  ihave Hx' : (∃ bi v_llbc hv_root,
      ⌜bMap dest.rootVar = some bi ∧ (v_root.isBot = Bool.false → ρ_abs.lookup? (progVar dest.rootVar) = some hv_root)⌝ ∗
      (LLBC.Iris.RtLoc.block bi ↦llbc{Iris.DFrac.own 1} v_llbc) ∗
      OwnValLoanFrac L' S' ρ_abs (fracsEnv₁ (.var dest.rootVar)) (loanFracsEnv (.var dest.rootVar))
        v_root v_llbc hv_root) $$ [Hx]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexact Hx
  icases Hx' with ⟨%bi, %v_llbc, %hv_root, ⟨%hb_bi, %hρ_root⟩, Hpt, Hv_root⟩
  icases callSymbolic_translate_upd (E := E) (prog_hllc := prog_hllc) hstep_n hres_n hroot_n hv_look
    hρ_root (hρ_dummy.1.trans hρ_abs_dest.symm)
    (fun σ hc => (hρ_dummy.2.1 σ hc).trans (hρ_abs_nf σ fun hf => hf hc).symm)
    (callSymbolic_lookup_tmpVar0 _ _ _ _ _ hno_bv) $$ Hv_root with ⟨Hv_root, %hv_upd_ex⟩
  obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := hv_upd_ex
  have hρ_fin := callSymbolic_rho_upd_and_final_facts (dest := dest) (hv_p := hv_p) (hv_ret := hv_ret) (hv_upd := hv_upd)
    habs hrho₀ hchg_n hp_pre hv_exp_sym hAs_sym_exp hAs_nd hAs_fresh hlen_r hlen_b hu_abs_none
  have hhu_p : v_p.isBot = Bool.false → hllcValLookup? hv_root (holeToValHole h) = some hv_p := fun hnb => by
    obtain ⟨hv_r, hρ₀_r, hlu⟩ := hpeek_lu hnb
    have hρ_a := hρ_root (val_isBot_false_of_lookup hv_look hnb)
    rw [hρ_abs_dest, hρ₀_r] at hρ_a; cases hρ_a; exact hlu
  let ρ₃ := (bindValSymsEnv (v_out.expandShrLoans As) hv_ret
    (setList ρ_pre ((tmpVar 0 :: backVars).zip (hv_ret :: backHVs)))).set (progVar dest.rootVar) hv_upd
  let ρ_pre_final := if hasMut then ρ₃ else setList ρ₃ (As.map fun A =>
    (backVar A.absId, .lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys)))))
  let ρ_final := ρ_pre_final.erase (tmpVar 0)
  iapply Iris.twp.to_wp
  iapply (stmt_assign_finish_ag (S₁ := { Ω := Ω_abs, ρ := ρ_abs }) (ρ_final := ρ_final)
    hsub hres hlook (by rw [← hΩ'_eq]; exact hupd) hu_abs hroot_abs hv_look hns_vh hoverwrite
    hv_nosh hv_lmut hv_upd_sharp (by rw [← hΩ'_eq]; exact hfresh) hsize_p hsize_v hb_bi
    (henv dest.rootVar bi hb_bi) hhu_upd hhu_p hρ_fin.2.2.2.2.2.1 hρ_fin.2.2.2.2.1 hρ_fin.2.2.2.1
    hρ_fin.2.2.2.2.2.2.1
    (fun σ hc => hρ_fin.2.2.2.2.2.2.2.1 σ (val_containsSym_expandShrLoans_of_containsSym As hc))
    hρ_fin.2.2.2.2.2.2.2.2.1 hρ_fin.2.2.2.2.2.2.2.2.2
    (callSymbolic_L_ext_dom_final hargs hinst habs hroot_abs hv_look hv_upd_sharp hu_abs_none hL_ext_dom0)) $$
    [Hfupd_tup] Hinv Hvc_ret Hanon_ret Hv_out Hpt Hv_root Hclose
  iintro %uMap' %fracsEnv' %loanFracsEnv' Hown_fin
  imod Hfupd_tup
  have hexit := callSymbolic_hllc_exit (E := E) (prog_hllc := prog_hllc) (Ω₀ := Ω₀) (ρ_pre := ρ_pre)
    (dest := dest) (fd := fd) (As := As) (v_out := v_out) (k := k) (Ψ := Ψ)
    (hv_ret := hv_ret) (hv_root := hv_upd) (backHVs := backHVs)
    hlen_r hlen_b (fun j _ => hno_tmp_k j)
    (projOutput_valLiveAgree_expandShrLoans As hout hty_ret fun ℓ w hf => by
      obtain ⟨e, _, _, rfl⟩ := hfsl_inv ℓ w hf; exact ⟨e.σ, e.τ, rfl⟩) hwp_upd
  irevert Hfupd_tup; dsimp only [Ψ_hllc]; rw [hexit, hρ_fin.2.2.1 k (hno_tmp_k 0)]; iintro Hwp_k
  irevert Hown_fin; rw [← hΩ'_eq]; iintro Hown_fin
  ihave Hfr' : OwnStateFrameAt E prog_hllc bMap qTargets L_ext S_ext (Ω'.set (.unnamed u) v_p) ρ_final $$ [Hown_fin]
  · unfold OwnStateFrameAt
    iexists L', S', uMap', fracsEnv', loanFracsEnv', fracsReq', fracsOut', f_pool_abs, ls_pool'; iexact Hown_fin
  have habs_sym := callSymbolic_final_abs_symWT (v_p := v_p) (u := u) habs habs_n_eq hnotAbs hupd
    (fun σ τ hex => hwf₀.symWT σ τ (.inr hex)) hρ_abs_nf hρ_fin.2.2.2.2.2.2.1 hρ_fin.2.2.2.2.2.2.2.1
    (fun A hA w hw σ τ hc => by
      have hcs := valContainsSym_of_valContainsSymWithTy hc
      obtain ⟨_, _, ⟨ℓ', τ', hw_eq, hbshr⟩⟩ := (hAs_wf A hA w hw).2 σ hcs
      rw [hw_eq] at hc; simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨e, he, rfl, rfl, rfl⟩ := hAs_ls_inv A hA ℓ' σ τ' (hw_eq ▸ hw)
      exact ⟨e, he, rfl, hc.2.symm, val_containsSym_expandShrLoans_of_borrowShr (he_sym e he).1 hbshr⟩)
    (fun e he => ⟨(he_sym e he).2.1, (he_sym e he).2.2⟩)
  have habs_nr : ∀ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true :=
    fun A hA w hw => by
      rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs] at hA
      change A ∈ Ω_n.abs ++ As at hA
      exact (List.mem_append.mp hA).elim (fun h₁ => hwf₀.noNestedRef.2 A (habs_n_eq ▸ h₁) w hw)
        (fun h₂ => (hAs_wf A h₂ w hw).1)
  icases ReorgWF.of_frame_and_abs hpwf_fin hu_fin hclean_fin (.inr henv_bor_fin) hshr_bor_fin
    habs_sym habs_nr $$ Hfr' with ⟨%hwf_fin, Hfr'⟩
  imodintro
  unfold BranchPost; iright; iexists 0, (by simp), (by simp), ρ_final
  simp only [List.getElem_cons_zero]
  isplitl []; · ipureintro; exact ⟨rfl, by simp, hwf_fin⟩
  isplitl [Hfr']; · iexact Hfr'
  iexact Hwp_k

private theorem case_callSymbolic {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (henv : EnvMatchesBMap bMap env)
    {Ω₀ Ω_n Ω_abs Ω' : LLBCSharp.State} {dest : Place} {fnName : FunName}
    {args : List Operand} {fd : FunDecl} {argVals : List Val} {As : List RegionAbs}
    {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : HLLC.Expr}
    (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
    (habs : Ω_abs = Ω_n.pushAbsList As) (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p) (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions)
    (hpure : HLLC.Iris.pureShrM GF = Bool.true → (!fd.emitBack) = Bool.true) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω₀
        (.call dest fnName args) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k) := by
  istart; unfold StmtGoal
  iintro #HAll %ρ %Ψ ⟨%hno_tmp_K, %hwf₀⟩ Hfr Hwp
  have hno_tmp_k := hno_tmp_K k (.head _)
  icases OwnStateFrameAt.extract_rhoWF_or_fupd_false hwf₀ $$ Hfr with (⟨%hrho₀, Hfr⟩ | Hfalse)
  · obtain ⟨ρ_n, hargs_env⟩ := EvalArgs.exists_env (S₀ := { Ω := Ω₀, ρ := ρ }) hargs hrho₀
    simp only [EnvState.stepTo] at hargs_env
    obtain ⟨hstep_n, habs_n_eq, hρ_ne_n, _, hchg_n⟩ := evalArgsEnv_props hargs_env
    obtain ⟨hall_n, hu_n, _, _⟩ :=
      hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
    irevert Hfr; unfold OwnStateFrameAt; iintro Hfr
    icases Hfr with ⟨%L, %S, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut, %f_pool, %ls_pool, Hown₀⟩
    icases OwnStateWith.keep_pure_dom $$ Hown₀ with ⟨Hown₀, _, %hL_ext_dom0⟩
    ihave Hown_n := OwnStateWith.to_interm $$ Hown₀
    dsimp only [ofSymbolicStmt]; iapply Iris.wp_fupd
    iapply (wp_call_cps_or_panic (dest := ofSymbolicPlace dest))
    rw [List.map_map, ← List.nil_append (args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)),
      show ([] : List PL.Iris.Expr) = PL.Iris.EctxItem.valExprs [] from rfl]
    iapply (wp_call_eval_args fnName _ _ [])
    obtain ⟨_, _, _, _, _, _, htyped, _, _, _, _⟩ := InstSig.abs_spec hinst
    iapply (evalArgs_sound (Ω_tr := Ω₀) (ρ_tr := ρ) (before := []) hsub henv
      hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hargs_env
      hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.sharedLoansBorrowsHaveLoan
      hrho₀ (EnvStepRel.refl Ω₀) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) $$ Hown_n
    iintro %arg_llbcs %arg_hvs %arg_pls %u_anons %arg_fs %f_pool₁ %fracsEnv₁
      ⟨%hl1, %hl2, %hl3, %hl4, %hl5, _, %hfa_op⟩ Hlist Hown_n
    rw [List.nil_append]
    icases OwnIntermWith.pool_facts $$ Hown_n with ⟨⟨_, _, _, %hval_n⟩, Hown_n⟩
    icases callArgs_extract hval_n hall_n hu_n htyped hl5 hl1 hl2 hl3 hl4 $$ Hlist with
      ⟨%inShrs, ⟨%hfa_m, %hsm_in, %hf_held_eq, %hfa_pi, %hin_bshr, %hin_mem⟩, Hlist, Hraw_in⟩
    irevert Hown_n; rw [hf_held_eq FracMap.empty, FracMap.empty_add]; iintro Hown_n
    have hres_n := resolvePlace_pushAbsList_of_ne_imm (by decide) (habs ▸ hres)
    have hlook_n := (state_lookup_pushAbsList_of_insideAbs_false Ω_n As
      (ResolvePlace.insideAbs_false_of_ne_imm hres (by decide))).symm.trans (habs ▸ hlook)
    icases callSymbolic_peek_dest henv hstep_n hchg_n hres_n hlook_n hoverwrite $$ Hown_n with ⟨Hown_n, %hpeek⟩
    have hex_p : ∃ hv_p : HLLC.Val, (v_p.isBot = Bool.false →
        (∃ hv_r, ρ.lookup? (progVar dest.rootVar) = some hv_r ∧
          hllcValLookup? hv_r (holeToValHole h) = some hv_p) ∧
        ∀ Φ' : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog_hllc ((translatePlace Ω₀ dest).substMany ρ) Φ' = iprop(|={E}=> Φ' (.val hv_p))) := by
      by_cases hbot : v_p.isBot = Bool.true
      · exact ⟨.lit .unit, fun hnb => by rw [hbot] at hnb; cases hnb⟩
      · obtain ⟨hv_p, h1, h2⟩ := hpeek (Bool.eq_false_iff.mpr hbot)
        exact ⟨hv_p, fun _ => ⟨h1, h2⟩⟩
    obtain ⟨hv_p, hpeek'⟩ := hex_p
    obtain ⟨ρ_pre, hp_bot, hp_nbot, hwp_enter⟩ := callSymbolic_hllc_enter
      (fnName := fnName) (fd := fd) (As := As) (v_out := v_out) (u := u) (k := k) (Ψ := Ψ)
      hfa_op (fun hnb => (hpeek' hnb).2)
    have hp_pre : ρ_pre = if v_p.isBot = Bool.true then ρ else ρ.set (anonVar u) hv_p := by
      cases hbot : v_p.isBot <;> simp [hbot, hp_bot, hp_nbot]
    ihave Hwp := hwp_enter $$ Hwp
    let hasMut := fd.hasMutSignature
    let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
    let k_backs := if hasMut then k else As.foldr (fun A acc =>
      HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
    let k_upd := bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
      (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω₀ dest (.var (tmpVar 0))) k_backs)
    let Ψ_hllc : HLLC.Iris.Post GF := HLLC.Iris.bindVal Ψ fun v_tup =>
      HLLC.Iris.wpM E prog_hllc ((letTuple ((tmpVar 0) :: backVars) (.val v_tup) k_upd 1).substMany ρ_pre) Ψ
    have hlen_m := hfa_m.length_eq; rw [List.length_map, List.length_zip] at hlen_m
    have hlen_p : arg_pls.length = fd.params.length := by
      have hlen_z : (arg_llbcs.zip arg_hvs).length = argVals.length := by simp [hl1, hl2]
      omega
    let idx : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc :=
      ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, inShrs.map fun x => (x.1, L x.2.1, x.2.2), hlen_p, Ψ_hllc⟩
    have hfa_fd : List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
        fd.params (arg_llbcs.zip arg_hvs) := by
      let rec go : ∀ {ps : List (Var × Ty)} {zs : List (LLBC.Val × HLLC.Val)},
          List.Forall₂ (fun τ p => TyMatchesLLBC τ p.1 p.2) (ps.map Prod.snd) zs →
          List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps zs
        | [], _, h => by cases h; exact .nil
        | _ :: _, _, h => by cases h with | cons h1 h2 => exact .cons h1 (go h2)
      exact go hfa_m
    have hleaves_eq : ∀ (ps : List (Var × Ty)) (zs : List (LLBC.Val × HLLC.Val)),
        ((ps.map Prod.snd).zip zs).flatMap (fun q => llbcShrLeaves q.1 q.2.1 q.2.2) =
        (ps.zip zs).flatMap (fun q => llbcShrLeaves q.1.2 q.2.1 q.2.2) := by
      intro ps; induction ps with
      | nil => intro _; rfl
      | cons _ tl ih => intro zs; cases zs with | nil => rfl | cons _ ztl => simp [ih ztl]
    ihave Hpre : funSpecPre E idx $$ [Hlist Hraw_in Hwp]
    · unfold funSpecPre; dsimp only [idx]; iexists u_anons
      isplitl []
      · ipureintro; exact ⟨by omega, by omega, by omega, hfa_fd, by rw [← hleaves_eq]; exact hsm_in⟩
      · isplitl [Hlist]; · iexact Hlist
        isplitl [Hraw_in]
        · rw [List.map_map]
          have heq_in : ((fun x : RegionVar × Loan × PosFrac × LLBC.Val => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) =
              fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := rfl
          rw [show ((fun x : RegionVar × LLBC.Loan × PosFrac × LLBC.Val => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∘
            fun x : RegionVar × Loan × PosFrac × LLBC.Val => (x.1, L x.2.1, x.2.2)) =
            fun x => (L x.2.1, x.2.2.1.toShrFrac, x.2.2.2) from heq_in]
          iexact Hraw_in
        · iexact Hwp
    ihave HAll_f : (∀ i : FunSpecIdx (hlc := hlc) (GF := GF) prog prog_hllc,
        funSpecPre E i -∗
        WP (PL.Iris.Expr.call (funSpecFn i) (PL.Iris.EctxItem.valExprs (funSpecArgs i))) @ st ; E
          {{ funSpecPost E i }}) $$ []
    · unfold ProgFnSpecs LLBC.Iris.AllFnSpecs; iexact HAll
    ihave Hcall := HAll_f $$ %idx Hpre
    irevert Hcall; dsimp only [funSpecFn, funSpecArgs]; iintro Hcall
    iapply wp_wand $$ Hcall
    iintro %w_call Hpost
    cases w_call with
    | eff eff =>
      cases eff with
      | panic =>
        ileft; isplitl []
        · ipureintro; rfl
        · irevert Hpost; dsimp only [funSpecPost, idx, Ψ_hllc, HLLC.Iris.bindVal]; iintro Hpost
          imod Hpost; imodintro; unfold BranchPost; ileft; isplitl []
          · ipureintro; rfl
          · iexact Hpost
      | ret | brk _ | cont _ =>
        irevert Hpost; dsimp only [funSpecPost]; iintro Hpost; iexfalso; iexact Hpost
    | val vs_ret =>
      irevert Hpost; dsimp only [funSpecPost, idx]; iintro Hpost
      icases Hpost with ⟨%v_ret_llbc, %u_ret, %hv_ret, %backHVs, %shrRets,
        ⟨_, _, _, %hty_ret, %hlen_b, %hsm_ret⟩, Hvc_ret, Hanon_ret, Hraw_ret, Hfupd_tup, Habs_conc⟩
      iright; iexists vs_ret; isplitl []
      · ipureintro; rfl
      · iapply (callSymbolic_post_assign hsub henv hwf₀ hrho₀.no_tmp hargs hstep_n habs_n_eq hchg_n
          hρ_ne_n hinst (hregions fnName fd hfd) hret_regs habs hres hlook hoverwrite hupd hfresh
          hsize_p hsize_v hL_ext_dom0 hty_ret hsm_ret hfa_pi hin_bshr hin_mem hlen_b hp_pre
          (fun hnb => (hpeek' hnb).1) hno_tmp_k hpure) $$
          Hown_n Hvc_ret Hanon_ret Hraw_ret Hfupd_tup Habs_conc
  · imod Hfalse; icases Hfalse with %hf; exact False.elim hf

end StmtSoundCases

section StmtSoundScaffold

local macro "solve_sym_rec_cases" hsub:term "," hregions:term "," henv:term : tactic =>
  `(tactic| (
    · exact fun hr he ih hs => case_reorg $hsub hr he (ih hs)
    · exact fun Ω k _ => case_skip Ω k
    · exact fun _ hc ih₀ ihc hs => case_seq hc
        (ih₀ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1)
        (ihc fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2)
    · exact fun hcond _ _ ih hs => by
        istart; iapply (case_ifTrue $hsub $henv hcond)
        exact ih fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1
    · exact fun hcond _ _ ih hs => by
        istart; iapply (case_ifFalse $hsub $henv hcond)
        exact ih fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2
    · exact fun hcond hsym he₀ _ _ ih₀ ih₁ hs => by
        istart; iapply (case_ifSymbolic $hsub $henv hcond hsym he₀)
        · exact ih₀ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1
        · exact ih₁ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2
    · exact fun hr hb _ ih hs => by
        istart; iapply (case_matchSum $hsub $henv hr hb)
        exact ih fun hp => by
          rcases hb with ⟨_, _, _, hs_eq⟩ | ⟨_, _, _, hs_eq⟩
          · rw [hs_eq]; exact (Bool.and_eq_true _ _).mp (hs hp) |>.1
          · rw [hs_eq]; exact (Bool.and_eq_true _ _).mp (hs hp) |>.2
    · exact fun hr hsym hf₀ hf₁ he₀ _ ih₀ ih₁ hs => by
        istart; iapply (case_matchSymbolic $hsub $henv hr hsym hf₀ hf₁ he₀)
        · exact ih₀ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.1
        · exact ih₁ fun hp => (Bool.and_eq_true _ _).mp (hs hp) |>.2
    · exact fun hr hc _ => case_output $hsub $henv hr hc
    · exact fun hrv hres hl how hu hfr hsp hsv _ _ _ _ _ => case_assign $hsub $henv hrv hres hl how hu hfr hsp hsv
    · exact fun Ω k _ => case_ret Ω k
    · exact fun Ω k _ => case_panic Ω k
    · exact fun Ω i k _ => case_brk Ω i k
    · exact fun Ω i k _ => case_cont Ω i k
    · exact fun _ hc ihb ihc hs => case_loop hc (ihb hs) (ihc hs)
    · exact fun hfd ha hi habs hr hl how hu hfr hsp hsv _ hrr _ _ _ hs =>
        case_callSymbolic $hsub $hregions $henv hfd ha hi habs hr hl how hu hfr hsp hsv hrr
          (fun hp => by have h := hs hp; simpa [Stmt.noEmitBackCalls, hfd] using h)
    · exact fun _ hl₀ hl hj _ ih hs => case_join $hsub hl₀ hl hj (ih hs)
    · exact fun hinit hb hlb hinv _ hc ihb ihc hs => case_loopFixpoint $hsub hinit hb hlb hinv hc (ihb hs) (ihc hs)
    · exact fun _ hl₀ hl hr _ ih hs => case_postReorg $hsub hl₀ hl hr (ih hs)
    · exact fun s₁ _ => case_cont_nil s₁
    · exact fun h1 _ ih1 ihr hs => case_cont_consUnit h1 (ih1 hs) (ihr hs)
    · exact fun hne _ ihr hs => case_cont_consNonUnit hne (ihr hs)
    · exact fun s _ => case_loopCont_nil s
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
    · exact fun hloop _ ihl ihr hs => case_loopCont_consContinueInner hloop (ihl hs) (ihr hs)
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ hnp => False.elim (hnp rfl))
    · exact fun _ ihr hs => case_loopCont_cons_single (ihr hs) (fun _ _ => ⟨rfl, fun h => by cases h⟩)
  ))

theorem stmt_sound_mutual {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    (henv : EnvMatchesBMap bMap env) :
    (∀ {Ω s S K e}, SymEvalStmtHLLC prog prog_hllc Ω s S K e →
      (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
      ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e) ∧
    (∀ {S₀ s₁ S K K₀}, SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀ →
      (HLLC.Iris.pureShrM GF = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
      ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S₀ s₁ S K K₀) ∧
    (∀ {S_body s S K K_exit}, SymEvalLoopContHLLC prog prog_hllc S_body s S K K_exit →
      (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
      ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S_body s S K K_exit) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine @SymEvalStmtHLLC.rec prog prog_hllc
      (fun Ω s S K e _ => (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e)
      (fun S₀ s₁ S K K₀ _ => (HLLC.Iris.pureShrM GF = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
        ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S₀ s₁ S K K₀)
      (fun S_body s S K K_exit _ => (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S_body s S K K_exit)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ h
    solve_sym_rec_cases hsub, hregions, henv
  · refine @SymEvalContHLLC.rec prog prog_hllc
      (fun Ω s S K e _ => (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e)
      (fun S₀ s₁ S K K₀ _ => (HLLC.Iris.pureShrM GF = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
        ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S₀ s₁ S K K₀)
      (fun S_body s S K K_exit _ => (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S_body s S K K_exit)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ h
    solve_sym_rec_cases hsub, hregions, henv
  · refine @SymEvalLoopContHLLC.rec prog prog_hllc
      (fun Ω s S K e _ => (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e)
      (fun S₀ s₁ S K K₀ _ => (HLLC.Iris.pureShrM GF = Bool.true → s₁.noEmitBackCalls prog = Bool.true) →
        ⊢ ContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S₀ s₁ S K K₀)
      (fun S_body s S K K_exit _ => (HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) →
        ⊢ LoopContGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext S_body s S K K_exit)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ h
    solve_sym_rec_cases hsub, hregions, henv

theorem stmt_sound {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {prog : Prog} {prog_hllc : HLLC.Prog}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {bMap : LLBCSharp.Var → Option PL.BlockId} {env : PL.Iris.VarEnv}
    {qTargets : FracMap} {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    (hregions : ∀ fn fd, prog.findFun? fn = some fd → fd.regions.Nodup)
    (henv : EnvMatchesBMap bMap env) {Ω : LLBCSharp.State} {s : Stmt}
    {S : List (Outcome × LLBCSharp.State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e)
    (hs : HLLC.Iris.pureShrM GF = Bool.true → s.noEmitBackCalls prog = Bool.true) :
    ⊢ StmtGoal (st := st) (E := E) (GF := GF) prog prog_hllc env bMap qTargets L_ext S_ext Ω s S K e :=
  (stmt_sound_mutual hsub hregions henv).1 h hs

end StmtSoundScaffold

end LeanDev.LLBCSharp.IrisWP
