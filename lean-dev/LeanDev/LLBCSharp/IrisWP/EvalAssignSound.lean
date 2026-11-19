import LeanDev.LLBCSharp.IrisWP.OwnState
import LeanDev.LLBCSharp.IrisWP.LLBCBridgeRules
import LeanDev.LLBCSharp.IrisWP.PureReorgRelFacts
import LeanDev.LLBCSharp.StateWF.SemanticsLoanShr

/-!
# Evaluation & Primitive Statement Soundness (`EvalAssignSound`)

Bridges `OwnStateWith` + `LLBCBridgeRules` + `HLLCEvalRules`/`HLLCHelpers`:
1. Environment / block-map matching (`EnvMatchesBMap`), variable focusing, and owned place
   resolution (`resolvePlace_owned_acc`).
2. Runtime anonymous-value repackaging (`llbcInv_alloc_anon_copy`, `llbcInv_anon_left`,
   `llbcInv_anon_right`, `llbcInv_anon_pair`).
3. `EvalOp` and `EvalRval` HLLC + PL Iris WP soundness (owned/concrete/symbolic cases;
   shared-loan / abstraction cases marked incrementally pending invariant alignment).
4. Single-step `Stmt` soundness helpers (`ite`, `assign`, `matchSum`, `output`, leaves).
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Block-Map Matching, Variable Focusing, and Owned Place Resolution -/

section FocusAndPlace

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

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

theorem EnvMatchesBMap.set {bMap : LLBCSharp.Var → Option PL.BlockId}
    {env : PL.Iris.VarEnv} (hm : EnvMatchesBMap bMap env)
    (x : LLBCSharp.Var) (bi : PL.BlockId) :
    EnvMatchesBMap (fun x' => if x' == x then some bi else bMap x')
      (fun x' => if x' == x then some bi else env x') := by
  intro x' bi' hb
  by_cases h : x' = x
  · subst h; simpa using hb
  · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    exact hm x' bi' hb

theorem EnvMatchesBMap.congr {bMap : LLBCSharp.Var → Option PL.BlockId}
    {env env' : PL.Iris.VarEnv} (hm : EnvMatchesBMap bMap env)
    (h : ∀ x bi, bMap x = some bi → env' x = env x) :
    EnvMatchesBMap bMap env' := fun x bi hb => (h x bi hb).trans (hm x bi hb)

/-- Focus variable `x` inside `OwnStateWith` along with `env x = some bi`,
    exposing `((.block bi) ↦llbc v_llbc) ∗ OwnValLoanFrac ...` and the closing wand. -/
theorem OwnStateWith.focus_var_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {env : PL.Iris.VarEnv}
    {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (henv : EnvMatchesBMap bMap env) (hroot : Ω (.var x) = some v_root) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap x = some bi ∧ env x = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc v_llbc) ∗
        OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root ∗
        ((((.block bi) ↦llbc v_llbc) ∗
            OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root) -∗
          OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool qTargets ls_pool L_ext S_ext Ω ρ) := by
  iintro Hst
  icases (OwnStateWith.focus_var hroot) $$ Hst with ⟨Hvar, Hclose⟩
  have h_unfold : OwnVarEntry (GF := GF) L S ρ bMap (fracsEnv (.var x)) (loanFracsEnv (.var x)) x v_root ⊢
      ∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap x = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc v_llbc) ∗
        OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root := by
    dsimp only [OwnVarEntry, pointsToVar]; exact .rfl
  have h_fold : (∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap x = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc v_llbc) ∗
        OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root) ⊢
      OwnVarEntry (GF := GF) L S ρ bMap (fracsEnv (.var x)) (loanFracsEnv (.var x)) x v_root := by
    dsimp only [OwnVarEntry, pointsToVar]; exact .rfl
  icases h_unfold $$ Hvar with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ⟩, Hpt, Hv⟩
  iexists bi, v_llbc, hv_root
  isplit; · ipureintro; exact ⟨hb, henv x bi hb, hρ⟩
  isplitl [Hpt]; · iexact Hpt
  isplitl [Hv]; · iexact Hv
  · iintro ⟨Hpt, Hv⟩
    iapply Hclose
    iapply h_fold
    iexists bi, v_llbc, hv_root
    isplit; · ipureintro; exact ⟨hb, hρ⟩
    iframe Hpt Hv

end FocusAndPlace

/-! ## Section 2: Runtime Anonymous-Value Allocation & Repackaging (`LLBCInv`) -/

section AnonRepack

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Allocate a fresh anonymous LLBC location `u ↦anon v` for any copyable value `v`. -/
theorem llbcInv_alloc_anon_copy {E : CoPset} (hsub : ↑llbcN ⊆ E) {v : LLBC.Val}
    (his : v.isLLBC = Bool.true) (hcopy : LLBC.CopyVal v v) :
    ⊢@{IProp GF} LLBCInv ={E}=∗ ∃ (u : LLBC.Unnamed), (u ↦anon v) := by
  iintro #Hinv
  iapply (llbcInv_open hsub (P := iprop(emp))) $$ Hinv []
  · unfold LLBCInvBody
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ _
    let u := Ω.freshAnon
    have hfresh : Ω (.anon u) = none := Ω.get?_freshAnon
    imod (pointsToAnon_alloc v hfresh) $$ Hloc with ⟨Hloc', Hanon⟩
    have hwf' : LLBCInvWF (Ω.set (.anon u) v) m_addr addrof :=
      ⟨fun loc' w' hget => by
         rw [RtStateLLBC.set_apply] at hget; split at hget
         · cases hget; exact his
         · exact hwf.loc_isLLBC loc' w' hget, hwf.addr_sound⟩
    imodintro
    isplitr [Hanon]
    · iexists (Ω.set (.anon u) v), m_addr, addrof
      iframe Hloc' Haddr
      isplit; · ipureintro; exact hwf'
      · iapply (ownStateCells_insert hfresh).mpr
        isplitr [Hcells]
        · unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt
          isplitl []; · ipureintro; trivial
          · iapply (valCellsNoAddr_of_copyVal his hcopy)
        · iexact Hcells
    · iexists u; iexact Hanon
  · ipureintro; trivial

/-- Wrap an anonymous value `u ↦anon v` into `u ↦anon (.left v τ₁)` in place. -/
theorem llbcInv_anon_left {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {u : LLBC.Unnamed} {v : LLBC.Val} (τ₁ : LLBC.Ty) :
    ⊢@{IProp GF} LLBCInv -∗ (u ↦anon v) ={E}=∗ (u ↦anon (.left v τ₁)) := by
  refine llbcInv_open hsub ?_
  unfold LLBCInvBody pointsToAnon
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hu
  icases pointsToLoc_lookup $$ Hloc Hu with %hget
  have his : v.isLLBC = Bool.true := hwf.loc_isLLBC (.anon u) v hget
  have his' : (LLBC.Val.left v τ₁).isLLBC = Bool.true := by simpa [LLBC.Val.isLLBC] using his
  imod (pointsToLoc_update (.left v τ₁)) $$ Hloc Hu with ⟨Hloc', Hu'⟩
  icases ownStateCells_insert_acc hget $$ Hcells with ⟨Hc, Hclose⟩
  imodintro
  isplitr [Hu']
  · iexists (Ω.set (.anon u) (.left v τ₁)), m_addr, addrof
    iframe Hloc' Haddr
    isplit
    · ipureintro; exact ⟨fun loc' w' hg => by
         rw [RtStateLLBC.set_apply] at hg; split at hg
         · cases hg; exact his'
         · exact hwf.loc_isLLBC loc' w' hg, hwf.addr_sound⟩
    · iapply Hclose $$ %(.left v τ₁)
      have heq : locCells (GF := GF) addrof (.anon u) (.left v τ₁) =
          locCells addrof (.anon u) v := rfl
      rw [heq]; iexact Hc
  · iexact Hu'

/-- Wrap an anonymous value `u ↦anon v` into `u ↦anon (.right v τ₀)` in place. -/
theorem llbcInv_anon_right {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {u : LLBC.Unnamed} {v : LLBC.Val} (τ₀ : LLBC.Ty) :
    ⊢@{IProp GF} LLBCInv -∗ (u ↦anon v) ={E}=∗ (u ↦anon (.right v τ₀)) := by
  refine llbcInv_open hsub ?_
  unfold LLBCInvBody pointsToAnon
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hu
  icases pointsToLoc_lookup $$ Hloc Hu with %hget
  have his : v.isLLBC = Bool.true := hwf.loc_isLLBC (.anon u) v hget
  have his' : (LLBC.Val.right v τ₀).isLLBC = Bool.true := by simpa [LLBC.Val.isLLBC] using his
  imod (pointsToLoc_update (.right v τ₀)) $$ Hloc Hu with ⟨Hloc', Hu'⟩
  icases ownStateCells_insert_acc hget $$ Hcells with ⟨Hc, Hclose⟩
  imodintro
  isplitr [Hu']
  · iexists (Ω.set (.anon u) (.right v τ₀)), m_addr, addrof
    iframe Hloc' Haddr
    isplit
    · ipureintro; exact ⟨fun loc' w' hg => by
         rw [RtStateLLBC.set_apply] at hg; split at hg
         · cases hg; exact his'
         · exact hwf.loc_isLLBC loc' w' hg, hwf.addr_sound⟩
    · iapply Hclose $$ %(.right v τ₀)
      have heq : locCells (GF := GF) addrof (.anon u) (.right v τ₀) =
          locCells addrof (.anon u) v := rfl
      rw [heq]; iexact Hc
  · iexact Hu'

/-- Combine two distinct anonymous values `u₀ ↦anon v₀` and `u₁ ↦anon v₁` into `u₀ ↦anon (.pair v₀ v₁)`. -/
theorem llbcInv_anon_pair {E : CoPset} (hsub : ↑llbcN ⊆ E)
    {u₀ u₁ : LLBC.Unnamed} {v₀ v₁ : LLBC.Val} :
    ⊢@{IProp GF} LLBCInv -∗ (u₀ ↦anon v₀) -∗ (u₁ ↦anon v₁) ={E}=∗ (u₀ ↦anon (.pair v₀ v₁)) := by
  refine llbcInv_open₂ hsub ?_
  unfold LLBCInvBody pointsToAnon
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩ Hu₀ Hu₁
  icases pointsToLoc_ne $$ Hu₀ Hu₁ with %hne
  icases pointsToLoc_lookup $$ Hloc Hu₀ with %hget₀
  icases pointsToLoc_lookup $$ Hloc Hu₁ with %hget₁
  have his₀ : v₀.isLLBC = Bool.true := hwf.loc_isLLBC (.anon u₀) v₀ hget₀
  have his₁ : v₁.isLLBC = Bool.true := hwf.loc_isLLBC (.anon u₁) v₁ hget₁
  have his_pair : (LLBC.Val.pair v₀ v₁).isLLBC = Bool.true := by
    simp [LLBC.Val.isLLBC, his₀, his₁]
  have his_bot : (LLBC.Val.bot v₁.ty).isLLBC = Bool.true := rfl
  icases ownStateCells_insert_acc₂ hne hget₀ hget₁ $$ Hcells with ⟨H₀, H₁, Hclose⟩
  imod (pointsToLoc_update (.pair v₀ v₁)) $$ Hloc Hu₀ with ⟨Hloc₁, Hu₀'⟩
  imod (pointsToLoc_update (.bot v₁.ty)) $$ Hloc₁ Hu₁ with ⟨Hloc₂, Hu₁'⟩
  imodintro
  isplitr [Hu₀']
  · iexists ((Ω.set (.anon u₀) (.pair v₀ v₁)).set (.anon u₁) (.bot v₁.ty)), m_addr, addrof
    iframe Hloc₂ Haddr
    isplit
    · ipureintro; exact ⟨fun loc' w' hg => by
         rw [RtStateLLBC.set_apply] at hg; split at hg
         · cases hg; exact his_bot
         · rw [RtStateLLBC.set_apply] at hg; split at hg
           · cases hg; exact his_pair
           · exact hwf.loc_isLLBC loc' w' hg, hwf.addr_sound⟩
    · iapply Hclose $$ %(.pair v₀ v₁) %(.bot v₁.ty) [H₀ H₁]
      · have h0 : locCells (GF := GF) addrof (.anon u₀) v₀ ⊢ valCellsNoAddr addrof v₀ := by
          dsimp only [locCells, locSizeTok, RtLoc.toAddr?, valCellsOpt]
          iintro ⟨_, H⟩; iexact H
        have h1 : locCells (GF := GF) addrof (.anon u₁) v₁ ⊢ valCellsNoAddr addrof v₁ := by
          dsimp only [locCells, locSizeTok, RtLoc.toAddr?, valCellsOpt]
          iintro ⟨_, H⟩; iexact H
        icases h0 $$ H₀ with Hv₀
        icases h1 $$ H₁ with Hv₁
        have heqp : locCells (GF := GF) addrof (.anon u₀) (.pair v₀ v₁) =
            iprop(⌜True⌝ ∗ (valCellsNoAddr addrof v₀ ∗ valCellsNoAddr addrof v₁)) := rfl
        rw [heqp]
        isplitl []; · ipureintro; trivial
        · iframe Hv₀ Hv₁
      · unfold locCells locSizeTok RtLoc.toAddr? valCellsOpt valCellsNoAddr
        ipureintro; exact ⟨trivial, trivial⟩
  · iexact Hu₀'

end AnonRepack

/-! ## Section 3: Owned Place Resolution in `OwnStateWith` -/

section OwnedPlace

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem twp_place_proj_owned_cps {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {p : LLBC.Place} {f : LLBC.Field}
    {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP (LLBC.Iris.toRuntimePlace env p) @ s; E [{ w,
        ∃ a, ⌜w = .val [.ptr a]⌝ ∗ Φ (.val [.ptr (a.shift (PL.compileFieldOffset p.ty f))]) }] -∗
      WP (LLBC.Iris.toRuntimePlace env (p.proj f)) @ s; E [{ Φ }] := by
  iintro Hwp
  simp only [LLBC.Iris.toRuntimePlace_proj]
  rw [← show (PL.Iris.EctxItem.proj (PL.compileFieldOffset p.ty f)).fillItem
        (LLBC.Iris.toRuntimePlace env p) =
      .proj (LLBC.Iris.toRuntimePlace env p) (PL.compileFieldOffset p.ty f) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj (PL.compileFieldOffset p.ty f)))
  iapply Iris.twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj; iexact HΦ

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem twp_resolvePlace_owned_loanFrac {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} {f_bor f_loan : FracMap} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗
      OwnValLoanFrac L S ρ f_bor f_loan v_root v_loc hv_root -∗
      (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc{dq} v_loc) -∗
        OwnValLoanFrac L S ρ f_bor f_loan v_root v_loc hv_root -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  have haux := (@LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm →
      h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false ∧
      ∀ {Φ : PL.Iris.RtVal → IProp GF},
        Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
        ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗
          OwnValLoanFrac L S ρ f_bor f_loan v_root v_loc hv_root -∗
          (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
            ((.block bi) ↦llbc{dq} v_loc) -∗
            OwnValLoanFrac L S ρ f_bor f_loan v_root v_loc hv_root -∗ Φ (.val [.ptr a])) -∗
          WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    (fun k p h _ => k ≠ .imm →
      h.root = .id (.var p.rootVar) ∧ (holeToValHole h).insideSharedValue = Bool.false ∧
      ∀ {Φ : PL.Iris.RtVal → IProp GF},
        Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
        ⊢@{IProp GF} LLBCInv -∗ ((.block bi) ↦llbc{dq} v_loc) -∗
          OwnValLoanFrac L S ρ f_bor f_loan v_root v_loc hv_root -∗
          (∀ a, HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a -∗
            ((.block bi) ↦llbc{dq} v_loc) -∗
            OwnValLoanFrac L S ρ f_bor f_loan v_root v_loc hv_root -∗ Φ (.val [.ptr a])) -∗
          WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hres hk
  · exact haux.2.2 hroot henv
  · intro _ x τ _ _
    refine ⟨rfl, rfl, fun _ he => ?_⟩
    dsimp only [LLBCSharp.Place.rootVar] at he
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole]
    iintro _ Hloc Hv HΦ; iapply (twp_place_var he); iapply HΦ $$ [] Hloc Hv; iapply HasHoleAddr.block_here
  · intro _ p₀ h₀ _ _ _ _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro #Hinv Hloc Hv HΦ; iapply twp_place_proj_owned_cps
    iapply (ih_wp hr₀ he) $$ Hinv Hloc Hv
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
    iintro #Hinv Hloc Hv HΦ
    have hp_peek : OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v_root v_loc hv_root ⊢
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
    iapply twp_place_proj_owned_cps; iapply (ih_wp hr₀ he) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv; iexists a₀; isplit; · ipureintro; rfl
    rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p₀.ty .snd, ← hv₀_fst]
    iapply HΦ $$ [] Hloc Hv; iapply (HasHoleAddr.step_snd hlu) $$ Hha₀
  · intro _ p₀ h₀ _ _ _ _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro #Hinv Hloc Hv HΦ; iapply twp_place_proj_owned_cps
    iapply (ih_wp hr₀ he) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv; iexists a₀; isplit; · ipureintro; rfl
    rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic p₀.ty .left]
    iapply HΦ $$ [] Hloc Hv; iapply HasHoleAddr.step_left $$ Hha₀
  · intro _ p₀ h₀ _ _ _ _ ih hk'
    obtain ⟨hr, hns, ih_wp⟩ := ih hk'
    refine ⟨hr, hns, fun hr₀ he => ?_⟩
    simp only [ofSymbolicPlace, holeToValHole, toLLBCValHole, toLLBCValStep]
    iintro #Hinv Hloc Hv HΦ; iapply twp_place_proj_owned_cps
    iapply (ih_wp hr₀ he) $$ Hinv Hloc Hv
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
    iintro #Hinv Hloc Hv HΦ
    have hp_peek : OwnValLoanFrac (GF := GF) L S ρ f_bor f_loan v_root v_loc hv_root ⊢
        ⌜∃ v_in, v_loc.lookup (toLLBCValHole (holeToValHole h₀)) = some (.borrowMut (L ℓ) v_in)⌝ := by
      iintro Hv0
      icases OwnValLoanFrac.lookup_update_acc hlook hns $$ Hv0 with
        ⟨%u_llbc, %_, %_, %_, %_, %_, ⟨%hlu, _⟩, Hu, _⟩
      dsimp only [OwnValLoanFrac]
      icases Hu with ⟨%v_in, %heq, _⟩
      ipureintro; subst heq; exact ⟨v_in, hlu⟩
    icases ((BI.and_intro hp_peek .rfl).trans BI.persistent_and_sep_mp) $$ Hv with ⟨%hp, Hv⟩
    rcases hp with ⟨v_in, hlu⟩
    iapply (PL.Iris.twp_bind_fillItem (.load 1))
    iapply (ih_wp hr₀ he) $$ Hinv Hloc Hv
    iintro %a₀ #Hha₀ Hloc Hv
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (twp_deref_mut_load hsub hlu hns_llbc) $$ Hinv Hha₀ Hloc
    iintro %a' Hloc _ #Hha'; iapply HΦ $$ Hha' Hloc Hv
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

/-- Resolve an owned place (`k ≠ .imm`) directly against `OwnStateWith`, yielding the
    runtime pointer address `a`, root block points-to, `HasHoleAddr`, `OwnValLoanFrac`, and
    the closing wand back to `OwnStateWith`. -/
theorem OwnStateWith.resolvePlace_owned_acc {s : Iris.Stuckness} {E : CoPset}
    {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {v_root : LLBCSharp.Val}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (henv : EnvMatchesBMap bMap env) (hroot : Ω (.var p.rootVar) = some v_root) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (∀ (a : PL.Addr) (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap p.rootVar = some bi ∧ env p.rootVar = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar p.rootVar) = some hv_root)⌝ -∗
        LLBC.Iris.HasHoleAddr (.block bi) v_llbc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc v_llbc) -∗
        OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root -∗
        ((((.block bi) ↦llbc v_llbc) ∗
            OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root) -∗
          OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool qTargets ls_pool L_ext S_ext Ω ρ) -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  iintro Hst HΦ
  ihave #Hinv := OwnStateWith.llbcInv $$ Hst
  icases (OwnStateWith.focus_var_env henv hroot) $$ Hst with
    ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %he, %hρ⟩, Hpt, Hv, Hclose⟩
  iapply (twp_resolvePlace_owned_loanFrac hsub hres hk hroot he) $$ Hinv Hpt Hv
  iintro %a #Hha Hpt Hv
  iapply HΦ $$ [] Hha Hpt Hv Hclose
  ipureintro; exact ⟨hb, he, hρ⟩

end OwnedPlace

/-! ## Section 4: Pure & HLLC Place / Update Translation Helpers -/

section HLLCPlaceHelpers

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
    {ρ : HLLCEnv} {u : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : HLLC.Val}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    (hm : ValMatchesLLBC L S ρ u u_pl hu) (hstrip : u.stripLoans = .sym σ τ) :
    ρ.lookup? (symVar σ) = some hu := by
  induction u generalizing u_pl with
  | sym σ' τ' =>
    simp only [LLBCSharp.Val.stripLoans, LLBCSharp.Val.sym.injEq] at hstrip
    rcases hstrip with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ w ih =>
    simp only [LLBCSharp.Val.stripLoans] at hstrip; exact ih hm.2 hstrip
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _
  | pair _ _ | left _ _ | right _ _ | borrowMut _ _ =>
    simp [LLBCSharp.Val.stripLoans] at hstrip

theorem OwnValFrac.lookup?_symVar_of_stripLoans_sym {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f : FracMap} {u : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    (hstrip : u.stripLoans = .sym σ τ) :
    OwnValFrac (GF := GF) L S ρ f u u_llbc hu ⊢ ⌜ρ.lookup? (symVar σ) = some hu⌝ :=
  OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm => valMatchesLLBC_stripLoans_sym hm hstrip)

theorem OwnValFrac.stripLoans_sym_acc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {f : FracMap} {u : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f u u_llbc hu ⊢
      OwnValFrac L S ρ f u u_llbc hu ∗
      ⌜∀ σ τ, u.stripLoans = .sym σ τ → ρ.lookup? (symVar σ) = some hu⌝ := by
  by_cases hex : ∃ σ τ, u.stripLoans = .sym σ τ
  · rcases hex with ⟨σ, τ, hs⟩
    refine (BI.and_intro .rfl ((OwnValFrac.lookup?_symVar_of_stripLoans_sym hs).trans
      (BI.pure_mono fun hl σ' τ' hs' => ?_))).trans BI.persistent_and_sep_mp
    rw [hs] at hs'; cases hs'; exact hl
  · iintro H; isplitl [H]; · iexact H
    · ipureintro; intro σ τ hs; exact False.elim (hex ⟨σ, τ, hs⟩)

theorem hllcValLookup?_step_fst (hv : HLLC.Val) (vh : LLBCSharp.ValHole) :
    hllcValLookup? hv (vh.step .fst) =
      match hllcValLookup? hv vh with | some (.pair a _) => some a | _ => none := rfl

theorem hllcValLookup?_step_snd (hv : HLLC.Val) (vh : LLBCSharp.ValHole) :
    hllcValLookup? hv (vh.step .snd) =
      match hllcValLookup? hv vh with | some (.pair _ b) => some b | _ => none := rfl

theorem hllcValLookup?_step_left (hv : HLLC.Val) (vh : LLBCSharp.ValHole) :
    hllcValLookup? hv (vh.step .left) =
      match hllcValLookup? hv vh with | some (.inl a) => some a | _ => none := rfl

theorem hllcValLookup?_step_right (hv : HLLC.Val) (vh : LLBCSharp.ValHole) :
    hllcValLookup? hv (vh.step .right) =
      match hllcValLookup? hv vh with | some (.inr b) => some b | _ => none := rfl

theorem hllcValLookup?_step_borrowMut (hv : HLLC.Val) (vh : LLBCSharp.ValHole) :
    hllcValLookup? hv (vh.step .borrowMut) = hllcValLookup? hv vh := rfl

theorem ValMatchesLLBC.translatePlace_of_ne_imm {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {Ω : LLBCSharp.State} {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : HLLC.Val}
    (hm_root : ValMatchesLLBC L S ρ v_root u_root hv_root) :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole} {u : LLBCSharp.Val},
      LLBCSharp.ResolvePlace Ω k p h → k ≠ .imm →
      Ω (.var p.rootVar) = some v_root → Ω.lookup h = some u →
      ρ.lookup? (progVar p.rootVar) = some hv_root →
      ∃ hu, hllcValLookup? hv_root (holeToValHole h) = some hu ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlace Ω p).substMany ρ) Ψ =
            iprop(|={E}=> Ψ (.val hu))
  | .var x τ, _, _, _, hres, _, _, _, hρ => by
    cases hres
    exact ⟨hv_root, rfl, fun Ψ => wp_substMany_translatePlace_var hρ Ψ⟩
  | .proj q .fst, k, _, _, hres, hk, hroot, _, hρ => by
    cases hres with | projPairFst hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hl hρ
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _, _⟩
    refine ⟨ha, ?_, fun Ψ => wp_substMany_translatePlace_proj_fst hev_q Ψ⟩
    rw [show holeToValHole (.step _ .fst) = (holeToValHole _).step .fst from rfl,
      hllcValLookup?_step_fst, hlu₀']
  | .proj q .snd, k, _, _, hres, hk, hroot, _, hρ => by
    cases hres with | projPairSnd hp hl _ =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hl hρ
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, _, hb, _, rfl, _, _⟩
    refine ⟨hb, ?_, fun Ψ => wp_substMany_translatePlace_proj_snd hev_q Ψ⟩
    rw [show holeToValHole (.step _ .snd) = (holeToValHole _).step .snd from rfl,
      hllcValLookup?_step_snd, hlu₀']
  | .proj q .left, k, _, u, hres, hk, hroot, hlook, hρ => by
    have hres_orig := hres
    cases hres with | @projSumLeft _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    have hl_u := stateLookup_eq_valLookup_of_ne_imm hres_orig hk hroot hlook
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hl hρ
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _⟩
    have hlu_step : hllcValLookup? hv_root (holeToValHole (h₀.step .left)) = some ha := by
      rw [show holeToValHole (h₀.step .left) = (holeToValHole h₀).step .left from rfl,
        hllcValLookup?_step_left, hlu₀']
    obtain ⟨_, ha', _, hlu_u, hmu⟩ := ValMatchesLLBC.lookup hl_u hm_root
    rw [hlu_step] at hlu_u; cases hlu_u
    refine ⟨ha, hlu_step, fun Ψ => wp_substMany_translatePlace_proj_left ?_ (fun _ => hev_q) Ψ⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    have heq_h := ResolvePlace.imm_eq_of_ne_imm hk hres_orig hres_rd
    subst heq_h; rw [hlook] at hlook_rd; cases hlook_rd
    exact valMatchesLLBC_stripLoans_sym hmu hstrip
  | .proj q .right, k, _, u, hres, hk, hroot, hlook, hρ => by
    have hres_orig := hres
    cases hres with | @projSumRight _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    have hl_u := stateLookup_eq_valLookup_of_ne_imm hres_orig hk hroot hlook
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hl hρ
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, hb, _, _, rfl, _⟩
    have hlu_step : hllcValLookup? hv_root (holeToValHole (h₀.step .right)) = some hb := by
      rw [show holeToValHole (h₀.step .right) = (holeToValHole h₀).step .right from rfl,
        hllcValLookup?_step_right, hlu₀']
    obtain ⟨_, hb', _, hlu_u, hmu⟩ := ValMatchesLLBC.lookup hl_u hm_root
    rw [hlu_step] at hlu_u; cases hlu_u
    refine ⟨hb, hlu_step, fun Ψ => wp_substMany_translatePlace_proj_right ?_ (fun _ => hev_q) Ψ⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    have heq_h := ResolvePlace.imm_eq_of_ne_imm hk hres_orig hres_rd
    subst heq_h; rw [hlook] at hlook_rd; cases hlook_rd
    exact valMatchesLLBC_stripLoans_sym hmu hstrip
  | .deref q, k, _, _, hres, hk, hroot, _, hρ => by
    rcases hres with _ | _ | _ | _ | _ | ⟨_, hp, hl⟩ | _
    · have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
      obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hl hρ
      refine ⟨hv₀, ?_, fun Ψ => ?_⟩
      · rw [show holeToValHole (.step _ .borrowMut) = (holeToValHole _).step .borrowMut from rfl,
          hllcValLookup?_step_borrowMut]; exact hlu₀
      · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlace_deref]; exact hev_q Ψ
    · exact False.elim (hk rfl)

theorem OwnValFrac.translatePlace_of_ne_imm {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap}
    {Ω : LLBCSharp.State} {v_root : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv_root : HLLC.Val}
    {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole} {u : LLBCSharp.Val}
    (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root) (hlook : Ω.lookup h = some u)
    (hρ : ρ.lookup? (progVar p.rootVar) = some hv_root) :
    OwnValFrac (GF := GF) L S ρ f v_root v_llbc hv_root ⊢
      OwnValFrac L S ρ f v_root v_llbc hv_root ∗
      ⌜∃ hu, hllcValLookup? hv_root (holeToValHole h) = some hu ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlace Ω p).substMany ρ) Ψ =
            iprop(|={E}=> Ψ (.val hu))⌝ :=
  (BI.and_intro .rfl (OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
    ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm hres hk hroot hlook hρ))).trans
    BI.persistent_and_sep_mp

theorem hllcValUpdate?_step_fst (hv : HLLC.Val) (vh : LLBCSharp.ValHole) (hw : HLLC.Val) :
    hllcValUpdate? hv (vh.step .fst) hw =
      match hllcValLookup? hv vh with
      | some (.pair _ b) => hllcValUpdate? hv vh (.pair hw b)
      | _ => none := rfl

theorem hllcValUpdate?_step_snd (hv : HLLC.Val) (vh : LLBCSharp.ValHole) (hw : HLLC.Val) :
    hllcValUpdate? hv (vh.step .snd) hw =
      match hllcValLookup? hv vh with
      | some (.pair a _) => hllcValUpdate? hv vh (.pair a hw)
      | _ => none := rfl

theorem hllcValUpdate?_step_left (hv : HLLC.Val) (vh : LLBCSharp.ValHole) (hw : HLLC.Val) :
    hllcValUpdate? hv (vh.step .left) hw =
      match hllcValLookup? hv vh with
      | some (.inl _) => hllcValUpdate? hv vh (.inl hw)
      | _ => none := rfl

theorem hllcValUpdate?_step_right (hv : HLLC.Val) (vh : LLBCSharp.ValHole) (hw : HLLC.Val) :
    hllcValUpdate? hv (vh.step .right) hw =
      match hllcValLookup? hv vh with
      | some (.inr _) => hllcValUpdate? hv vh (.inr hw)
      | _ => none := rfl

theorem hllcValUpdate?_step_borrowMut (hv : HLLC.Val) (vh : LLBCSharp.ValHole) (hw : HLLC.Val) :
    hllcValUpdate? hv (vh.step .borrowMut) hw = hllcValUpdate? hv vh hw := rfl

theorem ValMatchesLLBC.translatePlaceUpdate_of_ne_imm {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {Ω : LLBCSharp.State} {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : HLLC.Val}
    (hm_root : ValMatchesLLBC L S ρ v_root u_root hv_root) :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole}
      {e : HLLC.Expr} {hv_new : HLLC.Val},
      LLBCSharp.ResolvePlace Ω k p h → k ≠ .imm →
      Ω (.var p.rootVar) = some v_root →
      ρ.lookup? (progVar p.rootVar) = some hv_root →
      (∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_new))) →
      ∃ hv_root', hllcValUpdate? hv_root (holeToValHole h) hv_new = some hv_root' ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlaceUpdate Ω p e).substMany ρ) Ψ =
            iprop(|={E}=> Ψ (.val hv_root'))
  | .var x τ, _, _, e, hv_new, hres, _, _, _, he => by
    cases hres
    exact ⟨hv_new, rfl, fun Ψ => wp_substMany_translatePlaceUpdate_var (he Ψ)⟩
  | .proj q .fst, k, _, e, hv_new, hres, hk, hroot, hρ, he => by
    cases hres with | @projPairFst _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hl hρ
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, hb, _, rfl, _, _⟩
    have hpair_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.pair hv_new hb)).substMany ρ) Ψ =
          iprop(|={E}=> Ψ (.val (.pair hv_new hb))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ :=
      ValMatchesLLBC.translatePlaceUpdate_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hρ hpair_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .fst) = (holeToValHole h₀).step .fst from rfl,
        hllcValUpdate?_step_fst, hlu₀']; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_fst he hev_q Ψ]; exact hev_upd Ψ
  | .proj q .snd, k, _, e, hv_new, hres, hk, hroot, hρ, he => by
    cases hres with | @projPairSnd _ _ h₀ _ _ hp hl _ =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hl hρ
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, hb, _, rfl, _, _⟩
    have hpair_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.pair ha hv_new)).substMany ρ) Ψ =
          iprop(|={E}=> Ψ (.val (.pair ha hv_new))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ :=
      ValMatchesLLBC.translatePlaceUpdate_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hρ hpair_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .snd) = (holeToValHole h₀).step .snd from rfl,
        hllcValUpdate?_step_snd, hlu₀']; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_snd he hev_q Ψ]; exact hev_upd Ψ
  | .proj q .left, k, _, e, hv_new, hres, hk, hroot, hρ, he => by
    cases hres with | @projSumLeft _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨_, hv₀, _, hlu₀, hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _⟩
    have hinl_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.inl hv_new)).substMany ρ) Ψ =
          iprop(|={E}=> Ψ (.val (.inl hv_new))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ :=
      ValMatchesLLBC.translatePlaceUpdate_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hρ hinl_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .left) = (holeToValHole h₀).step .left from rfl,
        hllcValUpdate?_step_left, hlu₀]; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_left he Ψ]; exact hev_upd Ψ
  | .proj q .right, k, _, e, hv_new, hres, hk, hroot, hρ, he => by
    cases hres with | @projSumRight _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨_, hv₀, _, hlu₀, hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rcases hm₀ with ⟨_, _, hb, _, _, rfl, _⟩
    have hinr_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.inr hv_new)).substMany ρ) Ψ =
          iprop(|={E}=> Ψ (.val (.inr hv_new))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ :=
      ValMatchesLLBC.translatePlaceUpdate_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hρ hinr_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .right) = (holeToValHole h₀).step .right from rfl,
        hllcValUpdate?_step_right, hlu₀]; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_right he Ψ]; exact hev_upd Ψ
  | .deref q, k, _, e, hv_new, hres, hk, hroot, hρ, he => by
    rcases hres with _ | _ | _ | _ | _ | ⟨_, hp, _⟩ | _
    · have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
      obtain ⟨hv_root', hupd_q, hev_q⟩ :=
        ValMatchesLLBC.translatePlaceUpdate_of_ne_imm (GF := GF) E prog hm_root hq hk hroot hρ he
      refine ⟨hv_root', ?_, fun Ψ => ?_⟩
      · rw [show holeToValHole (.step _ .borrowMut) = (holeToValHole _).step .borrowMut from rfl,
          hllcValUpdate?_step_borrowMut]; exact hupd_q
      · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_deref]; exact hev_q Ψ
    · exact False.elim (hk rfl)

theorem OwnValFrac.translatePlaceUpdate_of_ne_imm {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap}
    {Ω : LLBCSharp.State} {v_root : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv_root : HLLC.Val}
    {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole}
    {e : HLLC.Expr} {hv_new : HLLC.Val}
    (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (hroot : Ω (.var p.rootVar) = some v_root)
    (hρ : ρ.lookup? (progVar p.rootVar) = some hv_root)
    (he : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog (e.substMany ρ) Ψ = iprop(|={E}=> Ψ (.val hv_new))) :
    OwnValFrac (GF := GF) L S ρ f v_root v_llbc hv_root ⊢
      OwnValFrac L S ρ f v_root v_llbc hv_root ∗
      ⌜∃ hv_root', hllcValUpdate? hv_root (holeToValHole h) hv_new = some hv_root' ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlaceUpdate Ω p e).substMany ρ) Ψ =
            iprop(|={E}=> Ψ (.val hv_root'))⌝ :=
  (BI.and_intro .rfl (OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
    ValMatchesLLBC.translatePlaceUpdate_of_ne_imm (GF := GF) E prog hm hres hk hroot hρ he))).trans
    BI.persistent_and_sep_mp

end HLLCPlaceHelpers

/-! ## Section 5: Intermediate Fractional State (`OwnIntermWith`) -/

section IntermState

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

/-- Persistent address-agreement invariant for nested shared sub-loans: whenever `ℓ_s` is a
    shared loan in `Ω` with stripped LLBC payload `u_pl` at address `a_r` and `w_s` contains a
    nested `.loanShr ℓ w` at `vh_sub`, `L ℓ` points to the sub-hole address `a` given by
    `HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a`. -/
def SubLoanAddrsAgree (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (Ω : LLBCSharp.State) : IProp GF :=
  iprop(□ ∀ ℓ_s w_s u_pl hv_s vh_sub ℓ w a_r a,
    ⌜Ω.findSharedLoanVal? ℓ_s = some w_s ∧ S ℓ_s = some (u_pl, hv_s) ∧
      w_s.lookup vh_sub = some (.loanShr ℓ w)⌝ -∗
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
    (L ℓ ↦addr a))

instance instPersistentSubLoanAddrsAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {Ω : LLBCSharp.State} : Persistent (SubLoanAddrsAgree (GF := GF) L S Ω) := by
  unfold SubLoanAddrsAgree; infer_instance

/-- Generalized `OwnStateWith` tracking `f_held : FracMap` for shared-borrow tokens currently held
    outside `Ω` in intermediate `EvalOp`/`EvalRval` result values (`OwnValFrac ... f_held ...`),
    with Option A `loanFracsEnv` and external pins `(L_ext, S_ext)`. -/
def OwnIntermWith (E : CoPset) (prog_hllc : HLLC.Prog)
    (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed)
    (bMap : LLBCSharp.Var → Option PL.BlockId)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool f_held qTargets : FracMap) (ls_pool : List LLBCSharp.Loan)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan)
    (S_ext : ShrCtx)
    (Ω : LLBCSharp.State) (ρ : HLLCEnv) : IProp GF :=
  let f_total := FracMap.add f_held
    (FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)))
  iprop(⌜ρ.NoTmpVars ∧
          (Ω.abs.map RegionAbs.absId).Nodup ∧
          ls_pool.Nodup ∧
          (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
          (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
            f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
          (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
            optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
          (∀ ℓ q, qTargets ℓ = some q →
            (Ω.containsBorrowShrRes ℓ ∨ (f_held ℓ).isSome = Bool.true) ∧
            ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
          (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
          (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
            ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
              ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
          ShrCtxLocalEvalAgree qTargets Ω ρ S ∧
          (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
            ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
          (∀ ℓ us, S_ext ℓ = some us →
            (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)⌝ ∗
      LLBC.Iris.LLBCInv ∗
      ([∗map] id ↦ v ∈ Ω.env, OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id v) ∗
      OwnAbsList E prog_hllc L S ρ fracsAbsReq fracsAbsOut Ω.abs ∗
      shrTokBag L S f_pool ls_pool)

theorem OwnStateWith.to_interm {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith OwnIntermWith
  simp only [FracMap.empty_add, FracMap.empty_apply]
  iintro ⟨%hp, Hrest⟩
  isplitl []
  · ipureintro
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7,
      fun ℓ q hq => ⟨Or.inl (h8 ℓ q hq).1, (h8 ℓ q hq).2⟩,
      h9, h10, h11, fun ℓ ℓ_pl hL => (h12 ℓ ℓ_pl hL).2, h13⟩
  · iexact Hrest

theorem OwnIntermWith.to_state {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω.containsLoan ℓ) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnStateWith OwnIntermWith
  simp only [FracMap.empty_add, FracMap.empty_apply]
  iintro ⟨%hp, Hrest⟩
  isplitl []
  · ipureintro
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7,
      fun ℓ q hq => ⟨(h8 ℓ q hq).1.resolve_right (by simp), (h8 ℓ q hq).2⟩,
      h9, h10, h11, fun ℓ ℓ_pl hL => ⟨hL_ext_dom ℓ ℓ_pl hL, h12 ℓ ℓ_pl hL⟩, h13⟩
  · iexact Hrest

theorem OwnIntermWith.llbcInv {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢ LLBC.Iris.LLBCInv := by
  unfold OwnIntermWith; iintro ⟨_, #Hinv, _, _, _⟩; iexact Hinv

theorem OwnIntermWith.congr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ ρ' : HLLCEnv}
    (hnoTmp : ρ'.NoTmpVars)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ))
    (hid : ∀ id v, Ω id = some v → v.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id))
    (hback : ∀ A ∈ Ω.abs, ρ'.lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId)) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ' := by
  unfold OwnIntermWith
  iintro ⟨⟨%_, %hnd, %hls, %hcov, %hres, %hshr_env, %hshr_abs, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  isplitl []
  · ipureintro
    refine ⟨hnoTmp, hnd, hls, hcov, hres, hshr_env, hshr_abs, hqt, hS, ?_,
      hagree.congr_env (fun σ hnf => (hsym σ hnf).symm), hLext, hSext⟩
    intro ℓ v_shr hfind
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hfind
    exact ⟨u_pl, hv_s, hSℓ, hns,
      ValMatchesLLBC.congr_env (fun σ hc => (hsym σ (not_freshSym_of_findSharedLoanVal? hfind hc)).symm) hm⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_env (hid id v hget) fun σ hcs =>
        (hsym σ (fun hf => hf (Or.inl ⟨id, v, hget, hcs⟩))).symm) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_env hback) $$ Habs
  · iexact Hpool

theorem OwnIntermWith.congr_loanMap {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hL_state : ∀ ℓ, Ω.containsLoan ℓ → L' ℓ = L ℓ)
    (hL_pool : ∀ ℓ ∈ ls_pool, (f_pool ℓ).isSome = Bool.true → L' ℓ = L ℓ)
    (hL_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIntermWith E prog_hllc L' S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hres, %he, %ha, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  isplitl []
  · ipureintro
    refine ⟨hno, hnd, hls, hcov, hres, he, ha, hqt, hS, ?_, hagree,
      fun ℓ ℓ_pl hLe => ⟨(hLext ℓ ℓ_pl hLe).1, (hLext ℓ ℓ_pl hLe).2.1,
        (hL_ext ℓ ℓ_pl hLe).trans (hLext ℓ ℓ_pl hLe).2.2⟩, hSext⟩
    intro ℓ v_shr hfind
    obtain ⟨u_pl, hv_s, hSℓ, hns, hm⟩ := hval ℓ v_shr hfind
    exact ⟨u_pl, hv_s, hSℓ, hns, ValMatchesLLBC.congr_loanMap
      (fun ℓ' hc => (hL_state ℓ' (LLBCSharp.IrisWP.containsLoan_of_findSharedLoanVal? hfind (Or.inr hc))).symm) hm⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · iapply (BI.BigSepM.bigSepM_mono (m := Ω.env) fun {id v} hget =>
      OwnIdEntry.congr_loanMap fun ℓ hc => hL_state ℓ (Or.inl ⟨id, v, hget, hc⟩)) $$ Henv
  isplitl [Habs]
  · iapply (OwnAbsList.congr_loanMap fun A hA ℓ hc => hL_state ℓ (Or.inr ⟨A, hA, hc⟩)) $$ Habs
  · iapply (shrTokBag_congr_loanMap fun ℓ hmem hs => (hL_pool ℓ hmem hs).symm) $$ Hpool

theorem OwnIntermWith.focus_var_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {env : PL.Iris.VarEnv}
    {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (henv : EnvMatchesBMap bMap env) (hroot : Ω (.var x) = some v_root) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap x = some bi ∧ env x = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc v_llbc) ∗
        OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root ∗
        ((((.block bi) ↦llbc v_llbc) ∗
            OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root) -∗
          OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ) := by
  unfold OwnIntermWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_lookup_acc (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hvar, Hclose⟩
  have h_unfold : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ⊢
      ∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap x = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc v_llbc) ∗
        OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root := by
    dsimp only [OwnIdEntry, OwnVarEntry, pointsToVar]; exact .rfl
  have h_fold : (∃ (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap x = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar x) = some hv_root)⌝ ∗
        ((.block bi) ↦llbc v_llbc) ∗
        OwnValLoanFrac L S ρ (fracsEnv (.var x)) (loanFracsEnv (.var x)) v_root v_llbc hv_root) ⊢
      OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root := by
    dsimp only [OwnIdEntry, OwnVarEntry, pointsToVar]; exact .rfl
  icases h_unfold $$ Hvar with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ⟩, Hpt, Hv⟩
  iexists bi, v_llbc, hv_root
  isplit; · ipureintro; exact ⟨hb, henv x bi hb, hρ⟩
  isplitl [Hpt]; · iexact Hpt
  isplitl [Hv]; · iexact Hv
  · iintro ⟨Hpt, Hv⟩
    isplitl []; · ipureintro; exact hp
    isplitl []; · iexact Hinv
    isplitr [Habs Hpool]
    · iapply Hclose; iapply h_fold; iexists bi, v_llbc, hv_root
      isplit; · ipureintro; exact ⟨hb, hρ⟩
      iframe Hpt Hv
    · iframe Habs Hpool

theorem OwnIntermWith.resolvePlace_owned_acc {s : Iris.Stuckness} {E : CoPset}
    {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {v_root : LLBCSharp.Val}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hres : LLBCSharp.ResolvePlace Ω k p h) (hk : k ≠ .imm)
    (henv : EnvMatchesBMap bMap env) (hroot : Ω (.var p.rootVar) = some v_root) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ -∗
      (∀ (a : PL.Addr) (bi : PL.BlockId) (v_llbc : LLBC.Val) (hv_root : HLLC.Val),
        ⌜bMap p.rootVar = some bi ∧ env p.rootVar = some bi ∧
          (v_root.isBot = Bool.false → ρ.lookup? (progVar p.rootVar) = some hv_root)⌝ -∗
        LLBC.Iris.HasHoleAddr (.block bi) v_llbc (toLLBCValHole (holeToValHole h)) a -∗
        ((.block bi) ↦llbc v_llbc) -∗
        OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root -∗
        ((((.block bi) ↦llbc v_llbc) ∗
            OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root) -∗
          OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ) -∗
        Φ (.val [.ptr a])) -∗
      WP (toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  iintro Hst HΦ
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst
  icases (OwnIntermWith.focus_var_env henv hroot) $$ Hst with
    ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %he, %hρ⟩, Hpt, Hv, Hclose⟩
  iapply (twp_resolvePlace_owned_loanFrac hsub hres hk hroot he) $$ Hinv Hpt Hv
  iintro %a #Hha Hpt Hv
  iapply HΦ $$ [] Hha Hpt Hv Hclose
  ipureintro; exact ⟨hb, he, hρ⟩

private theorem fracMap_add_eq_none_iff (f g : FracMap) (ℓ : LLBCSharp.Loan) :
    FracMap.add f g ℓ = none ↔ f ℓ = none ∧ g ℓ = none := by
  cases hf : f ℓ <;> cases hg : g ℓ <;> simp [FracMap.add_apply, optQpAdd, hf, hg]

theorem OwnIntermWith.fresh_none {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {ℓ : LLBCSharp.Loan}
    (hfresh : Ω.FreshLoan ℓ) (hq : qTargets ℓ = none) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜f_held ℓ = none ∧ f_pool ℓ = none ∧
        foldEnvFrac Ω.env fracsEnv ℓ = none ∧ foldAbsFrac Ω.abs fracsAbsOut ℓ = none ∧
        foldEnvFrac Ω.env loanFracsEnv ℓ = none⌝ := by
  unfold OwnIntermWith
  iintro ⟨%hp, #Hinv, Henv, Habs, Hpool⟩
  rcases hp with ⟨hno, hnd, hls, hcov, hres, hshr_e, hshr_a, hqt, hS, hval, hagree, hLext, hSext⟩
  have htot : FracMap.add f_held (FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) ℓ = none := by
    cases hh : FracMap.add f_held (FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) ℓ with
    | none => rfl
    | some _ =>
      have his : (FracMap.add f_held (FracMap.add f_pool
          (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) ℓ).isSome = Bool.true := by
        rw [hh]; rfl
      rcases Option.isSome_iff_exists.mp (hS ℓ his) with ⟨⟨u_pl, hv_s⟩, hSℓ⟩
      obtain ⟨_, hfind, _⟩ := hagree ℓ u_pl hv_s hq hSℓ
      exact False.elim (hfresh (containsLoan_of_findSharedLoanVal? hfind (Or.inl rfl)))
  rw [fracMap_add_eq_none_iff, fracMap_add_eq_none_iff, fracMap_add_eq_none_iff] at htot
  icases (bigSepM_OwnIdEntry_loanFrac_none (fun id v hget => by
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact False.elim (hfresh (Or.inl ⟨id, v, hget, LLBCSharp.Val.containsLoan_of_containsLoanShr hc⟩))))
    $$ Henv with ⟨Henv, %hfl⟩
  isplitl [Hinv Henv Habs Hpool]
  · isplitl []; · ipureintro; exact ⟨hno, hnd, hls, hcov, hres, hshr_e, hshr_a, hqt, hS, hval, hagree, hLext, hSext⟩
    isplitl []; · iexact Hinv
    iframe Henv Habs Hpool
  · ipureintro; exact ⟨htot.1, htot.2.1, htot.2.2.1, htot.2.2.2, hfl⟩

/-- Focus variable `x` inside `OwnIntermWith` for updating `Ω (.var x)` to `w` with `(f_w, fl_w)`,
    updating `f_held` to `f_held'` while holding `bMap`, `uMap`, `f_pool`, `ls_pool` fixed. -/
theorem OwnIntermWith.focus_var_update {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (hroot : Ω (.var x) = some v_root) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
      (∀ w f_w fl_w f_held',
        ⌜let fracs' := fun id' => if id' == .var x then f_w else fracsEnv id'
         let loanFracs' := fun id' => if id' == .var x then fl_w else loanFracsEnv id'
         let f_tot' := FracMap.add f_held' (FracMap.add f_pool
           (FracMap.add (foldEnvFrac (Ω.set (.var x) w).env fracs') (foldAbsFrac Ω.abs fracsAbsOut)))
         (∀ ℓ, (Ω.set (.var x) w).containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
          (∀ ℓ, (∃ id' u', (Ω.set (.var x) w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
            f_tot' ℓ = foldEnvFrac (Ω.set (.var x) w).env loanFracs' ℓ) ∧
          (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true → optQpLe (fracsAbsReq A.absId ℓ) (f_tot' ℓ)) ∧
          (∀ ℓ q, qTargets ℓ = some q →
            ((Ω.set (.var x) w).containsBorrowShrRes ℓ ∨ (f_held' ℓ).isSome = Bool.true) ∧
            ¬ (Ω.set (.var x) w).containsLoanShr ℓ ∧ f_tot' ℓ = some q) ∧
          (∀ ℓ, (f_tot' ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
          (∀ ℓ v_shr, (Ω.set (.var x) w).findSharedLoanVal? ℓ = some v_shr →
            ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
              ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
          ShrCtxLocalEvalAgree qTargets (Ω.set (.var x) w) ρ S ∧
          (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
            ¬ (Ω.set (.var x) w).containsLoanShr ℓ ∧ ¬ (Ω.set (.var x) w).containsLoanMut ℓ ∧ L ℓ = ℓ_pl)⌝ -∗
        OwnIdEntry L S ρ uMap bMap
          (fun id' => if id' == .var x then f_w else fracsEnv id')
          (fun id' => if id' == .var x then fl_w else loanFracsEnv id') (.var x) w -∗
        OwnIntermWith E prog_hllc L S uMap bMap
          (fun id' => if id' == .var x then f_w else fracsEnv id')
          (fun id' => if id' == .var x then fl_w else loanFracsEnv id')
          fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool L_ext S_ext (Ω.set (.var x) w) ρ) := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, _, _, _, _, _, _, _, _, %hSext⟩, #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  isplitl [Hx]; · iexact Hx
  iintro %w %f_w %fl_w %f_held' ⟨%hres', %he', %ha', %hqt', %hS', %hval', %hagree', %hLext'⟩ Hx'
  isplitl []; · ipureintro; exact ⟨hno, hnd, hls, hcov, hres', he', ha', hqt', hS', hval', hagree', hLext', hSext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.set]
  isplitr [Habs Hpool]
  · iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).mpr
    isplitl [Hx']
    · iexact Hx'
    · have hmono :
          ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
            OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u') ⊢
          ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
            OwnIdEntry L S ρ uMap bMap
              (fun id'' => if id'' == .var x then f_w else fracsEnv id'')
              (fun id'' => if id'' == .var x then fl_w else loanFracsEnv id'') id' u') := by
        refine BI.BigSepM.bigSepM_mono fun {id' u'} hdel => ?_
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          exact OwnIdEntry.congr_frac (by simp [Ne.symm hne]) (by simp [Ne.symm hne])
      iapply hmono $$ Hrest
  · iframe Habs Hpool

/-- Insert a fresh anonymous entry `(.unnamed u, w)` into `OwnIntermWith` with mapping `uMap'`
    and fractions `(f_w, fl_w)`, updating `f_held` to `f_held'`. -/
theorem OwnIntermWith.insert_unnamed {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held f_held' qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {u : LLBCSharp.Unnamed} {u_pl? : Option LLBC.Unnamed} {w : LLBCSharp.Val} {f_w fl_w : FracMap}
    (hu_none : Ω (.unnamed u) = none)
    (hres' : ∀ ℓ, (Ω.set (.unnamed u) w).containsLoanShr ℓ → optFracIsPos (f_pool ℓ))
    (he' : ∀ ℓ, (∃ id' u', (Ω.set (.unnamed u) w) id' = some u' ∧ u'.containsLoanShr ℓ = Bool.true) →
      FracMap.add f_held' (FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω.set (.unnamed u) w).env
        (fun id' => if id' == .unnamed u then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut))) ℓ =
      foldEnvFrac (Ω.set (.unnamed u) w).env
        (fun id' => if id' == .unnamed u then fl_w else loanFracsEnv id') ℓ)
    (ha' : ∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
      optQpLe (fracsAbsReq A.absId ℓ)
        (FracMap.add f_held' (FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω.set (.unnamed u) w).env
          (fun id' => if id' == .unnamed u then f_w else fracsEnv id'))
          (foldAbsFrac Ω.abs fracsAbsOut))) ℓ))
    (hqt' : ∀ ℓ q, qTargets ℓ = some q →
      ((Ω.set (.unnamed u) w).containsBorrowShrRes ℓ ∨ (f_held' ℓ).isSome = Bool.true) ∧
      ¬ (Ω.set (.unnamed u) w).containsLoanShr ℓ ∧
      FracMap.add f_held' (FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω.set (.unnamed u) w).env
        (fun id' => if id' == .unnamed u then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut))) ℓ = some q)
    (hS' : ∀ ℓ, (FracMap.add f_held' (FracMap.add f_pool (FracMap.add (foldEnvFrac (Ω.set (.unnamed u) w).env
        (fun id' => if id' == .unnamed u then f_w else fracsEnv id'))
        (foldAbsFrac Ω.abs fracsAbsOut))) ℓ).isSome = Bool.true →
      (S ℓ).isSome = Bool.true)
    (hval' : ∀ ℓ v_shr, (Ω.set (.unnamed u) w).findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBC L S ρ v_shr u_pl hv_s)
    (hagree' : ShrCtxLocalEvalAgree qTargets (Ω.set (.unnamed u) w) ρ S)
    (hLext' : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ¬ (Ω.set (.unnamed u) w).containsLoanShr ℓ ∧ ¬ (Ω.set (.unnamed u) w).containsLoanMut ℓ ∧ L ℓ = ℓ_pl) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ -∗
      OwnIdEntry L S ρ (fun u' => if u' == u then u_pl? else uMap u') bMap
        (fun id' => if id' == .unnamed u then f_w else fracsEnv id')
        (fun id' => if id' == .unnamed u then fl_w else loanFracsEnv id') (.unnamed u) w -∗
      OwnIntermWith E prog_hllc L S (fun u' => if u' == u then u_pl? else uMap u') bMap
        (fun id' => if id' == .unnamed u then f_w else fracsEnv id')
        (fun id' => if id' == .unnamed u then fl_w else loanFracsEnv id')
        fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool L_ext S_ext (Ω.set (.unnamed u) w) ρ := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, _, _, _, _, _, _, _, _, %hSext⟩, #Hinv, Henv, Habs, Hpool⟩ Hu
  isplitl []; · ipureintro; exact ⟨hno, hnd, hls, hcov, hres', he', ha', hqt', hS', hval', hagree', hLext', hSext⟩
  isplitl []; · iexact Hinv
  dsimp only [LLBCSharp.State.set]
  isplitr [Habs Hpool]
  · iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hu_none).mpr
    isplitl [Hu]; · iexact Hu
    · iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id' v'} hget' => ?_) $$ Henv
      have hne : LLBCSharp.Ident.unnamed u ≠ id' := fun heq => by
        have hg : Ω (.unnamed u) = some v' := heq ▸ hget'
        rw [hu_none] at hg; cases hg
      have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' v' ⊢
          OwnIdEntry L S ρ (fun u' => if u' == u then u_pl? else uMap u') bMap fracsEnv loanFracsEnv id' v' :=
        OwnIdEntry.congr_uMap fun u' heq => by
          subst heq
          have hne_u : u' ≠ u := fun h => hne (by subst h; rfl)
          simp [hne_u]
      exact h1.trans (OwnIdEntry.congr_frac (by simp [Ne.symm hne]) (by simp [Ne.symm hne]))
  · iframe Habs Hpool

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem OwnIdEntry.frac_isSome_iff_keep
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      OwnIdEntry L S ρ uMap bMap fracs loanFracs id v ∗
      ⌜∀ ℓ, (fracs id ℓ).isSome = v.containsBorrowShrRes ℓ⌝ := by
  have h : OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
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

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem OwnIdEntry.loanFrac_isSome_iff_keep
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracs loanFracs : LLBCSharp.Ident → FracMap} {id : LLBCSharp.Ident} {v : LLBCSharp.Val} :
    OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      OwnIdEntry L S ρ uMap bMap fracs loanFracs id v ∗
      ⌜∀ ℓ, (loanFracs id ℓ).isSome = v.containsLoanShr ℓ⌝ := by
  have h : OwnIdEntry (GF := GF) L S ρ uMap bMap fracs loanFracs id v ⊢
      ⌜∀ ℓ, (loanFracs id ℓ).isSome = v.containsLoanShr ℓ⌝ := by
    cases id with
    | var x =>
      dsimp only [OwnIdEntry, OwnVarEntry]; iintro ⟨%_, %_, %_, _, _, Hv⟩
      iapply OwnValLoanFrac.frac_loan_isSome_iff $$ Hv
    | unnamed u =>
      dsimp only [OwnIdEntry, OwnAnonEntry]; cases uMap u with
      | some _ => iintro ⟨%_, %_, _, _, Hv⟩; iapply OwnValLoanFrac.frac_loan_isSome_iff $$ Hv
      | none => iintro ⟨%_, %_, _, Hv⟩; iapply OwnValLoanFrac.frac_loan_isSome_iff $$ Hv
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

theorem EnvStepRel.lookup_of_not_insideAbs_not_insideShared {Ω₀ Ω₁ : LLBCSharp.State}
    (hstep : EnvStepRel Ω₀ Ω₁) :
    ∀ {h : LLBCSharp.Hole} {w₁ : LLBCSharp.Val},
      h.insideAbs = false → h.insideSharedValue = false →
      Ω₁.lookup h = some w₁ → ∃ w₀, Ω₀.lookup h = some w₀ ∧ ValUpdateStepRel w₀ w₁
  | .id i, w₁, _, _, hlook => hstep i w₁ hlook
  | .abs _ _, _, hnotAbs, _, _ => by simp only [LLBCSharp.Hole.insideAbs] at hnotAbs; cases hnotAbs
  | .step h δ, w₁, hnotAbs, hnotShr, hlook => by
    have hnotAbs₀ : h.insideAbs = false := hnotAbs
    have hnotShr₀ : h.insideSharedValue = false := by
      cases δ <;> simp only [LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared,
        Bool.true_or, Bool.false_or] at hnotShr ⊢
      all_goals first | exact hnotShr | cases hnotShr
    cases δ
    · have hlook' : (match Ω₁.lookup h with | some (.pair a _) => some a | _ => none) = some w₁ := hlook
      cases hm : Ω₁.lookup h with
      | none => rw [hm] at hlook'; cases hlook'
      | some p =>
        rw [hm] at hlook'; cases p <;> try cases hlook'
        obtain ⟨u₀, hl₀, r₀⟩ :=
          EnvStepRel.lookup_of_not_insideAbs_not_insideShared hstep hnotAbs₀ hnotShr₀ hm
        obtain ⟨a₀, b₀, rfl, ha₀, _⟩ := r₀.eq_pair_of_pair
        exact ⟨a₀, by change (match Ω₀.lookup h with | some (.pair a _) => some a | _ => none) = some a₀; rw [hl₀], ha₀⟩
    · have hlook' : (match Ω₁.lookup h with | some (.pair _ b) => some b | _ => none) = some w₁ := hlook
      cases hm : Ω₁.lookup h with
      | none => rw [hm] at hlook'; cases hlook'
      | some p =>
        rw [hm] at hlook'; cases p <;> try cases hlook'
        obtain ⟨u₀, hl₀, r₀⟩ :=
          EnvStepRel.lookup_of_not_insideAbs_not_insideShared hstep hnotAbs₀ hnotShr₀ hm
        obtain ⟨a₀, b₀, rfl, _, hb₀⟩ := r₀.eq_pair_of_pair
        exact ⟨b₀, by change (match Ω₀.lookup h with | some (.pair _ b) => some b | _ => none) = some b₀; rw [hl₀], hb₀⟩
    · have hlook' : (match Ω₁.lookup h with | some (.left a _) => some a | _ => none) = some w₁ := hlook
      cases hm : Ω₁.lookup h with
      | none => rw [hm] at hlook'; cases hlook'
      | some p =>
        rw [hm] at hlook'; cases p <;> try cases hlook'
        obtain ⟨u₀, hl₀, r₀⟩ :=
          EnvStepRel.lookup_of_not_insideAbs_not_insideShared hstep hnotAbs₀ hnotShr₀ hm
        obtain ⟨a₀, rfl, ha₀⟩ := r₀.eq_left_of_left
        exact ⟨a₀, by change (match Ω₀.lookup h with | some (.left a _) => some a | _ => none) = some a₀; rw [hl₀], ha₀⟩
    · have hlook' : (match Ω₁.lookup h with | some (.right b _) => some b | _ => none) = some w₁ := hlook
      cases hm : Ω₁.lookup h with
      | none => rw [hm] at hlook'; cases hlook'
      | some p =>
        rw [hm] at hlook'; cases p <;> try cases hlook'
        obtain ⟨u₀, hl₀, r₀⟩ :=
          EnvStepRel.lookup_of_not_insideAbs_not_insideShared hstep hnotAbs₀ hnotShr₀ hm
        obtain ⟨b₀, rfl, hb₀⟩ := r₀.eq_right_of_right
        exact ⟨b₀, by change (match Ω₀.lookup h with | some (.right b _) => some b | _ => none) = some b₀; rw [hl₀], hb₀⟩
    · have hlook' : (match Ω₁.lookup h with | some (.borrowMut _ a) => some a | _ => none) = some w₁ := hlook
      cases hm : Ω₁.lookup h with
      | none => rw [hm] at hlook'; cases hlook'
      | some p =>
        rw [hm] at hlook'; cases p <;> try cases hlook'
        obtain ⟨u₀, hl₀, r₀⟩ :=
          EnvStepRel.lookup_of_not_insideAbs_not_insideShared hstep hnotAbs₀ hnotShr₀ hm
        obtain ⟨a₀, rfl, ha₀⟩ := r₀.eq_borrowMut_of_borrowMut
        exact ⟨a₀, by change (match Ω₀.lookup h with | some (.borrowMut _ a) => some a | _ => none) = some a₀; rw [hl₀], ha₀⟩
    · exfalso; simp only [LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared, Bool.true_or] at hnotShr
      cases hnotShr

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
  | .borrowMut _ _, h | .pair _ _, h => by
    simp only [LLBCSharp.Val.stripLoans] at h; cases h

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

theorem State.containsSym_of_lookup_not_insideAbs {Ω : LLBCSharp.State} {σ : LLBCSharp.SymId}
    {h : LLBCSharp.Hole} {w : LLBCSharp.Val}
    (hnotAbs : h.insideAbs = false) (hlook : Ω.lookup h = some w) (hsym : w.containsSym σ = true) :
    Ω.containsSym σ := by
  obtain ⟨i, hi⟩ := hole_root_eq_id_of_insideAbs_false hnotAbs
  have hl := State.lookup_eq_root_valLookup Ω h
  rw [hi, LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl
  cases hr : Ω i with
  | none => change _ = some w at hlook; rw [hlook, hr, Option.bind_none] at hl; cases hl
  | some v_r =>
    rw [hr, Option.bind_some] at hl
    exact Or.inl ⟨i, v_r, hr, Val.containsSym_of_lookup (hlook.symm.trans hl).symm hsym⟩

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

theorem ValMatchesLLBC.translatePlace_of_envStepRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {Ω₀ Ω₁ : LLBCSharp.State} {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : HLLC.Val}
    (hm_root : ValMatchesLLBC L S ρ₁ v_root u_root hv_root) :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole} {u : LLBCSharp.Val},
      EnvStepRel Ω₀ Ω₁ →
      LLBCSharp.ResolvePlace Ω₁ k p h → k ≠ .imm →
      Ω₁ (.var p.rootVar) = some v_root → Ω₁.lookup h = some u →
      u.stripLoans.isBot = false → (∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ) →
      ρ₀.lookup? (progVar p.rootVar) = some hv_root →
      ρ₁.lookup? (progVar p.rootVar) = some hv_root →
      (∀ σ, Ω₁.containsSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) →
      ∃ hu, hllcValLookup? hv_root (holeToValHole h) = some hu ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlace Ω₀ p).substMany ρ₀) Ψ =
            iprop(|={E}=> Ψ (.val hu))
  | .var x τ, _, _, _, _, hres, _, _, _, _, _, hρ₀, _, _ => by
    cases hres
    exact ⟨hv_root, rfl, fun Ψ => wp_substMany_translatePlace_var hρ₀ Ψ⟩
  | .deref q, k, _, _, hstep, hres, hk, hroot, _, _, _, hρ₀, hρ₁, hsym => by
    cases hres with
    | @derefMutBorrow _ _ h₀ ℓ _ _ hp hl =>
      have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
      obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm_root
        hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
      refine ⟨hv₀, ?_, fun Ψ => ?_⟩
      · rw [show holeToValHole (h₀.step .borrowMut) = (holeToValHole h₀).step .borrowMut from rfl,
          hllcValLookup?_step_borrowMut]; exact hlu₀
      · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlace_deref]; exact hev_q Ψ
    | derefSharedBorrow => exact absurd rfl hk
  | .proj q .fst, k, _, _, hstep, hres, hk, hroot, _, _, _, hρ₀, hρ₁, hsym => by
    cases hres with | @projPairFst _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _, _⟩
    refine ⟨ha, ?_, fun Ψ => wp_substMany_translatePlace_proj_fst hev_q Ψ⟩
    rw [show holeToValHole (h₀.step .fst) = (holeToValHole h₀).step .fst from rfl,
      hllcValLookup?_step_fst, hlu₀']
  | .proj q .snd, k, _, _, hstep, hres, hk, hroot, _, _, _, hρ₀, hρ₁, hsym => by
    cases hres with | @projPairSnd _ _ h₀ _ _ hp hl _ =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, _, hb, _, rfl, _, _⟩
    refine ⟨hb, ?_, fun Ψ => wp_substMany_translatePlace_proj_snd hev_q Ψ⟩
    rw [show holeToValHole (h₀.step .snd) = (holeToValHole h₀).step .snd from rfl,
      hllcValLookup?_step_snd, hlu₀']
  | .proj q .left, k, _, u, hstep, hres, hk, hroot, hlook, hnb, hnm, hρ₀, hρ₁, hsym => by
    have hres_orig := hres
    cases hres with | @projSumLeft _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    have hl_u := stateLookup_eq_valLookup_of_ne_imm hres_orig hk hroot hlook
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _⟩
    have hlu_step : hllcValLookup? hv_root (holeToValHole (h₀.step .left)) = some ha := by
      rw [show holeToValHole (h₀.step .left) = (holeToValHole h₀).step .left from rfl,
        hllcValLookup?_step_left, hlu₀']
    obtain ⟨_, ha', _, hlu_u, hmu⟩ := ValMatchesLLBC.lookup hl_u hm_root
    rw [hlu_step] at hlu_u; cases hlu_u
    refine ⟨ha, hlu_step, fun Ψ => wp_substMany_translatePlace_proj_left ?_ (fun _ => hev_q) Ψ⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    obtain ⟨hres₀, hlk₀⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hres_orig
    have heq_h := ResolvePlace.imm_eq_of_ne_imm hk hres₀ hres_rd
    subst heq_h
    obtain ⟨w₀', hlook_w₀', hrel⟩ := hlk₀ u hlook
    rw [hlook_w₀'] at hlook_rd; cases hlook_rd
    have hu_sym := (ValUpdateStepRel.stripLoans_sym_iff hrel hnb hnm σ τ).mp hstrip
    have hcontains : Ω₁.containsSym σ :=
      Or.inl ⟨.var q.rootVar, v_root, hroot, Val.containsSym_of_lookup hl_u (Val.containsSym_of_stripLoans_sym hu_sym)⟩
    rw [hsym σ hcontains]
    exact valMatchesLLBC_stripLoans_sym hmu hu_sym
  | .proj q .right, k, _, u, hstep, hres, hk, hroot, hlook, hnb, hnm, hρ₀, hρ₁, hsym => by
    have hres_orig := hres
    cases hres with | @projSumRight _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    have hl_u := stateLookup_eq_valLookup_of_ne_imm hres_orig hk hroot hlook
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, hb, _, _, rfl, _⟩
    have hlu_step : hllcValLookup? hv_root (holeToValHole (h₀.step .right)) = some hb := by
      rw [show holeToValHole (h₀.step .right) = (holeToValHole h₀).step .right from rfl,
        hllcValLookup?_step_right, hlu₀']
    obtain ⟨_, hb', _, hlu_u, hmu⟩ := ValMatchesLLBC.lookup hl_u hm_root
    rw [hlu_step] at hlu_u; cases hlu_u
    refine ⟨hb, hlu_step, fun Ψ => wp_substMany_translatePlace_proj_right ?_ (fun _ => hev_q) Ψ⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    obtain ⟨hres₀, hlk₀⟩ := ResolvePlace.of_envStepRel_ne_imm hstep hk hres_orig
    have heq_h := ResolvePlace.imm_eq_of_ne_imm hk hres₀ hres_rd
    subst heq_h
    obtain ⟨w₀', hlook_w₀', hrel⟩ := hlk₀ u hlook
    rw [hlook_w₀'] at hlook_rd; cases hlook_rd
    have hu_sym := (ValUpdateStepRel.stripLoans_sym_iff hrel hnb hnm σ τ).mp hstrip
    have hcontains : Ω₁.containsSym σ :=
      Or.inl ⟨.var q.rootVar, v_root, hroot, Val.containsSym_of_lookup hl_u (Val.containsSym_of_stripLoans_sym hu_sym)⟩
    rw [hsym σ hcontains]
    exact valMatchesLLBC_stripLoans_sym hmu hu_sym

theorem OwnValFrac.translatePlace_of_envStepRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv} {f : FracMap}
    {Ω₀ Ω₁ : LLBCSharp.State} {v_root : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv_root : HLLC.Val}
    {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole} {u : LLBCSharp.Val}
    (hstep : EnvStepRel Ω₀ Ω₁)
    (hres : LLBCSharp.ResolvePlace Ω₁ k p h) (hk : k ≠ .imm)
    (hroot : Ω₁ (.var p.rootVar) = some v_root) (hlook : Ω₁.lookup h = some u)
    (hnb : u.stripLoans.isBot = false) (hnm : ∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ)
    (hρ₀ : ρ₀.lookup? (progVar p.rootVar) = some hv_root)
    (hρ₁ : ρ₁.lookup? (progVar p.rootVar) = some hv_root)
    (hsym : ∀ σ, Ω₁.containsSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    OwnValFrac (GF := GF) L S ρ₁ f v_root v_llbc hv_root ⊢
      OwnValFrac L S ρ₁ f v_root v_llbc hv_root ∗
      ⌜∃ hu, hllcValLookup? hv_root (holeToValHole h) = some hu ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlace Ω₀ p).substMany ρ₀) Ψ =
            iprop(|={E}=> Ψ (.val hu))⌝ :=
  (BI.and_intro .rfl (OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
    ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm
      hstep hres hk hroot hlook hnb hnm hρ₀ hρ₁ hsym))).trans
    BI.persistent_and_sep_mp

theorem ValMatchesLLBC.translatePlaceUpdate_of_envStepRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {Ω₀ Ω₁ : LLBCSharp.State} {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : HLLC.Val}
    (hm_root : ValMatchesLLBC L S ρ₁ v_root u_root hv_root) :
    ∀ {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole}
      {e : HLLC.Expr} {hv_new : HLLC.Val},
      EnvStepRel Ω₀ Ω₁ →
      LLBCSharp.ResolvePlace Ω₁ k p h → k ≠ .imm →
      Ω₁ (.var p.rootVar) = some v_root →
      ρ₀.lookup? (progVar p.rootVar) = some hv_root →
      ρ₁.lookup? (progVar p.rootVar) = some hv_root →
      (∀ σ, Ω₁.containsSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) →
      (∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog (e.substMany ρ₀) Ψ = iprop(|={E}=> Ψ (.val hv_new))) →
      ∃ hv_root', hllcValUpdate? hv_root (holeToValHole h) hv_new = some hv_root' ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlaceUpdate Ω₀ p e).substMany ρ₀) Ψ =
            iprop(|={E}=> Ψ (.val hv_root'))
  | .var x τ, _, _, _, hv_new, _, hres, _, _, _, _, _, he => by
    cases hres
    exact ⟨hv_new, rfl, fun Ψ => wp_substMany_translatePlaceUpdate_var (he Ψ)⟩
  | .proj q .fst, k, _, e, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projPairFst _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, _, hb, _, rfl, _, _⟩
    have hpair_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.pair hv_new hb)).substMany ρ₀) Ψ =
          iprop(|={E}=> Ψ (.val (.pair hv_new hb))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF)
      E prog hm_root hstep hq hk hroot hρ₀ hρ₁ hsym hpair_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .fst) = (holeToValHole h₀).step .fst from rfl,
        hllcValUpdate?_step_fst, hlu₀']; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_fst he hev_q Ψ]; exact hev_upd Ψ
  | .proj q .snd, k, _, e, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projPairSnd _ _ h₀ _ _ hp hl _ =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨hv₀, hlu₀, hev_q⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog hm_root
      hstep hq hk hroot hl rfl (fun _ _ hne => by cases hne) hρ₀ hρ₁ hsym
    obtain ⟨_, hv₀', _, hlu₀', hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rw [hlu₀'] at hlu₀; cases hlu₀
    rcases hm₀ with ⟨_, _, ha, _, _, rfl, _, _⟩
    have hpair_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.pair ha hv_new)).substMany ρ₀) Ψ =
          iprop(|={E}=> Ψ (.val (.pair ha hv_new))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF)
      E prog hm_root hstep hq hk hroot hρ₀ hρ₁ hsym hpair_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .snd) = (holeToValHole h₀).step .snd from rfl,
        hllcValUpdate?_step_snd, hlu₀']; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_snd he hev_q Ψ]; exact hev_upd Ψ
  | .proj q .left, k, _, e, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projSumLeft _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨_, _, _, hlu₀, hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rcases hm₀ with ⟨_, _, _, _, _, rfl, _⟩
    have hinl_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.inl hv_new)).substMany ρ₀) Ψ =
          iprop(|={E}=> Ψ (.val (.inl hv_new))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF)
      E prog hm_root hstep hq hk hroot hρ₀ hρ₁ hsym hinl_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .left) = (holeToValHole h₀).step .left from rfl,
        hllcValUpdate?_step_left, hlu₀]; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_left he Ψ]; exact hev_upd Ψ
  | .proj q .right, k, _, e, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    cases hres with | @projSumRight _ _ h₀ _ _ hp hl =>
    have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
    have hl_root := stateLookup_eq_valLookup_of_ne_imm hq hk hroot hl
    obtain ⟨_, _, _, hlu₀, hm₀⟩ := ValMatchesLLBC.lookup hl_root hm_root
    rcases hm₀ with ⟨_, _, _, _, _, rfl, _⟩
    have hinr_val : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((HLLC.Expr.val (.inr hv_new)).substMany ρ₀) Ψ =
          iprop(|={E}=> Ψ (.val (.inr hv_new))) := fun _ => by
      dsimp only [HLLC.Iris.wpM]; rw [substMany_val, HLLC.Iris.wpWith_val]
    obtain ⟨hv_root', hupd_q, hev_upd⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF)
      E prog hm_root hstep hq hk hroot hρ₀ hρ₁ hsym hinr_val
    refine ⟨hv_root', ?_, fun Ψ => ?_⟩
    · rw [show holeToValHole (h₀.step .right) = (holeToValHole h₀).step .right from rfl,
        hllcValUpdate?_step_right, hlu₀]; exact hupd_q
    · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_proj_right he Ψ]; exact hev_upd Ψ
  | .deref q, k, _, e, hv_new, hstep, hres, hk, hroot, hρ₀, hρ₁, hsym, he => by
    rcases hres with _ | _ | _ | _ | _ | ⟨_, hp, _⟩ | _
    · have hq := ResolvePlaceIn.eq_resolvePlace_of_ne_imm hk hp
      obtain ⟨hv_root', hupd_q, hev_q⟩ := ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF)
        E prog hm_root hstep hq hk hroot hρ₀ hρ₁ hsym he
      refine ⟨hv_root', ?_, fun Ψ => ?_⟩
      · rw [show holeToValHole (.step _ .borrowMut) = (holeToValHole _).step .borrowMut from rfl,
          hllcValUpdate?_step_borrowMut]; exact hupd_q
      · dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlaceUpdate_deref]; exact hev_q Ψ
    · exact False.elim (hk rfl)

theorem OwnValFrac.translatePlaceUpdate_of_envStepRel {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv} {f : FracMap}
    {Ω₀ Ω₁ : LLBCSharp.State} {v_root : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv_root : HLLC.Val}
    {p : LLBCSharp.Place} {k : LLBCSharp.Cap} {h : LLBCSharp.Hole}
    {e : HLLC.Expr} {hv_new : HLLC.Val}
    (hstep : EnvStepRel Ω₀ Ω₁)
    (hres : LLBCSharp.ResolvePlace Ω₁ k p h) (hk : k ≠ .imm)
    (hroot : Ω₁ (.var p.rootVar) = some v_root)
    (hρ₀ : ρ₀.lookup? (progVar p.rootVar) = some hv_root)
    (hρ₁ : ρ₁.lookup? (progVar p.rootVar) = some hv_root)
    (hsym : ∀ σ, Ω₁.containsSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (he : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog (e.substMany ρ₀) Ψ = iprop(|={E}=> Ψ (.val hv_new))) :
    OwnValFrac (GF := GF) L S ρ₁ f v_root v_llbc hv_root ⊢
      OwnValFrac L S ρ₁ f v_root v_llbc hv_root ∗
      ⌜∃ hv_root', hllcValUpdate? hv_root (holeToValHole h) hv_new = some hv_root' ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlaceUpdate Ω₀ p e).substMany ρ₀) Ψ =
            iprop(|={E}=> Ψ (.val hv_root'))⌝ :=
  (BI.and_intro .rfl (OwnValFrac.valMatchesLLBC.trans (BI.pure_mono fun hm =>
    ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF) E prog hm
      hstep hres hk hroot hρ₀ hρ₁ hsym he))).trans
    BI.persistent_and_sep_mp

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

private theorem findSome?_filter_ident_eq {f : LLBCSharp.Ident × LLBCSharp.Val → Option LLBCSharp.Val}
    {k : LLBCSharp.Ident} :
    ∀ {l : List (LLBCSharp.Ident × LLBCSharp.Val)},
      (∀ w, (k, w) ∈ l → f (k, w) = none) →
      (l.filter (fun p => p.1 != k)).findSome? f = l.findSome? f
  | [], _ => rfl
  | (id, w) :: t, hf => by
    have iht := findSome?_filter_ident_eq (k := k) (f := f) fun w' hw' =>
      hf w' (List.mem_cons_of_mem _ hw')
    by_cases heq : id = k
    · subst heq
      have hnone := hf w List.mem_cons_self
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.findSome?_cons, hnone]
      exact iht
    · have hbne : (id != k) = true := bne_iff_ne.mpr heq
      simp only [List.filter_cons, hbne, ↓reduceIte, List.findSome?_cons]
      cases f (id, w) <;> simp [iht]

theorem val_findSharedLoan?_eq_none_of_valHasNoLoanShr (ℓ : LLBCSharp.Loan) :
    ∀ {v : LLBCSharp.Val}, valHasNoLoanShr v = true → v.findSharedLoan? ℓ = none
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .borrowRes _ _, _ | .sym _ _, _ | .ignored _, _ => rfl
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

theorem State.findSharedLoanVal?_set_of_none {Ω : LLBCSharp.State} {k : LLBCSharp.Ident}
    {w : LLBCSharp.Val} (hnone : Ω k = none) (hno : valHasNoLoanShr w = true)
    (ℓ : LLBCSharp.Loan) :
    (Ω.set k w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hirr : ∀ a : LLBCSharp.Ident × LLBCSharp.Val, ¬ compare a.1 a.1 = .lt := by
    intro a h; rw [Std.ReflCmp.compare_self (cmp := compare)] at h; cases h
  have htrans : ∀ a b c : LLBCSharp.Ident × LLBCSharp.Val,
      compare a.1 b.1 = .lt → compare b.1 c.1 = .lt → compare a.1 c.1 = .lt :=
    fun a b c hab hbc => Std.TransCmp.lt_trans hab hbc
  have hlist :
      (Iris.Std.FiniteMap.toList (Ω.set k w).env).filter (fun p => p.1 != k) =
      Iris.Std.FiniteMap.toList Ω.env := by
    apply list_eq_of_pairwise_of_iff_mem hirr htrans
    · exact (Std.ExtTreeMap.ordered_keys_toList).filter _
    · exact Std.ExtTreeMap.ordered_keys_toList
    · intro ⟨id, u⟩
      rw [List.mem_filter]
      change (id, u) ∈ (Iris.Std.insert Ω.env k w).toList ∧ _ ↔ (id, u) ∈ Ω.env.toList
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      change (Iris.Std.get? (Iris.Std.insert Ω.env k w) id = some u ∧ (id != k) = true) ↔
        Iris.Std.get? Ω.env id = some u
      constructor
      · rintro ⟨hm, hne⟩
        have hik : id ≠ k := bne_iff_ne.mp hne
        rwa [Iris.Std.LawfulPartialMap.get?_insert_ne (M := LLBCSharp.StateF) (Ne.symm hik)] at hm
      · intro hm
        have hik : id ≠ k := fun h => by subst h; change Ω id = some u at hm; rw [hnone] at hm; cases hm
        exact ⟨by rwa [Iris.Std.LawfulPartialMap.get?_insert_ne (M := LLBCSharp.StateF) (Ne.symm hik)],
          bne_iff_ne.mpr hik⟩
  simp only [LLBCSharp.State.findSharedLoanVal?, LLBCSharp.State.set] at hlist ⊢
  rw [← findSome?_filter_ident_eq (k := k)
    (l := Iris.Std.FiniteMap.toList (Iris.Std.insert Ω.env k w))]
  · rw [hlist]
  · intro w' hw'
    have hget := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hw'
    change Iris.Std.get? (Iris.Std.insert Ω.env k w) k = some w' at hget
    rw [Iris.Std.LawfulPartialMap.get?_insert_eq (M := LLBCSharp.StateF) rfl, Option.some.injEq] at hget
    subst hget; exact val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ hno

theorem val_containsLoanShr_eq_false_of_valHasNoLoanShr (ℓ : LLBCSharp.Loan) :
    ∀ {v : LLBCSharp.Val}, valHasNoLoanShr v = true → v.containsLoanShr ℓ = false
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .borrowRes _ _, _ | .sym _ _, _ | .ignored _, _ => rfl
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

private theorem fracMap_set_var_conserve {Ω : LLBCSharp.State}
    {x : LLBCSharp.Var} {v_root w : LLBCSharp.Val}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_w f_pool f_held f_held' : FracMap}
    (hroot : Ω (.var x) = some v_root)
    (hf_eq : FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x))) :
    FracMap.add f_held' (FracMap.add f_pool
      (foldEnvFrac (Ω.set (.var x) w).env (fun id' => if id' == .var x then f_w else fracsEnv id'))) =
    FracMap.add f_held (FracMap.add f_pool (foldEnvFrac Ω.env fracsEnv)) := by
  dsimp only [LLBCSharp.State.set]
  rw [foldEnvFrac_set_of_some fracsEnv f_w hroot, foldEnvFrac_delete (env := Ω.env) fracsEnv hroot]
  have h1 : ∀ a b c d : FracMap,
      FracMap.add a (FracMap.add b (FracMap.add c d)) = FracMap.add (FracMap.add a c) (FracMap.add b d) := by
    intro a b c d; simp only [← FracMap.add_assoc]; congr 1
    rw [FracMap.add_assoc a b c, FracMap.add_comm b c, ← FracMap.add_assoc a c b]
  rw [h1, h1, hf_eq]

private theorem fracMap_set_var_conserve_tail {Ω : LLBCSharp.State}
    {x : LLBCSharp.Var} {v_root w : LLBCSharp.Val}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_w f_pool f_held f_held' : FracMap} (tail : FracMap)
    (hroot : Ω (.var x) = some v_root)
    (hf_eq : FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x))) :
    FracMap.add f_held' (FracMap.add f_pool
      (FracMap.add (foldEnvFrac (Ω.set (.var x) w).env
        (fun id' => if id' == .var x then f_w else fracsEnv id')) tail)) =
    FracMap.add f_held (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω.env fracsEnv) tail)) := by
  have hc := fracMap_set_var_conserve (w := w) (f_pool := f_pool) hroot hf_eq
  simp only [← FracMap.add_assoc] at hc ⊢
  rw [hc]

private theorem containsBorrowShrRes_or_held_set_var {Ω : LLBCSharp.State}
    {x : LLBCSharp.Var} {v_root w : LLBCSharp.Val}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_w f_held f_held' : FracMap} {ℓ : LLBCSharp.Loan}
    (hroot : Ω (.var x) = some v_root)
    (hf_eq : FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x)))
    (hiff_old : ∀ ℓ', (fracsEnv (.var x) ℓ').isSome = v_root.containsBorrowShrRes ℓ')
    (hiff_new : ∀ ℓ', (f_w ℓ').isSome = w.containsBorrowShrRes ℓ')
    (hor : Ω.containsBorrowShrRes ℓ ∨ (f_held ℓ).isSome = Bool.true) :
    (Ω.set (.var x) w).containsBorrowShrRes ℓ ∨ (f_held' ℓ).isSome = Bool.true := by
  have from_sum : (FracMap.add f_held (fracsEnv (.var x)) ℓ).isSome = Bool.true →
      (Ω.set (.var x) w).containsBorrowShrRes ℓ ∨ (f_held' ℓ).isSome = Bool.true := by
    intro hs; rw [← hf_eq, FracMap.isSome_add, Bool.or_eq_true] at hs
    rcases hs with hh' | hw
    · exact Or.inr hh'
    · refine Or.inl (Or.inl ⟨.var x, w, ?_, (hiff_new ℓ).symm.trans hw⟩)
      change (Ω.set (.var x) w).get? (.var x) = some w; simp [LLBCSharp.State.set_apply]
  rcases hor with (⟨id', u', hu', hc'⟩ | habs) | hheld
  · by_cases heq : id' = .var x
    · subst heq; rw [hroot] at hu'; cases hu'
      exact from_sum (by rw [FracMap.isSome_add, hiff_old ℓ, hc', Bool.or_true])
    · refine Or.inl (Or.inl ⟨id', u', ?_, hc'⟩)
      change (Ω.set (.var x) w).get? id' = some u'
      simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hu'
  · exact Or.inl (Or.inr habs)
  · exact from_sum (by rw [FracMap.isSome_add, hheld, Bool.true_or])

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

theorem OwnIntermWith.focus_var_update_preserve_shr_wand {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (hroot : Ω (.var x) = some v_root) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
      (∀ w f_w f_held',
        ⌜(∀ ℓ, w.containsLoanShr ℓ = v_root.containsLoanShr ℓ) ∧
          (∀ ℓ, w.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ) ∧
          (∀ ℓ, w.containsLoanMut ℓ = Bool.true → v_root.containsLoanMut ℓ = Bool.true) ∧
          FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x))⌝ -∗
        OwnIdEntry L S ρ uMap bMap (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv (.var x) w -∗
        OwnIntermWith E prog_hllc L S uMap bMap
          (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool L_ext S_ext (Ω.set (.var x) w) ρ) := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hres, %he, %ha, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩, #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx with ⟨Hx, %hiff_old⟩
  isplitl [Hx]; · iexact Hx
  iintro %w %f_w %f_held' ⟨%hshr_eq, %hfind_eq, %hmut_imp, %hf_eq⟩ Hx'
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx' with ⟨Hx', %hiff_new⟩
  have hiff_w : ∀ ℓ', (f_w ℓ').isSome = w.containsBorrowShrRes ℓ' := fun ℓ' => by simpa using hiff_new ℓ'
  have hf_total_eq := fracMap_set_var_conserve_tail (w := w) (f_pool := f_pool)
    (foldAbsFrac Ω.abs fracsAbsOut) hroot hf_eq
  have hfl_env_eq : foldEnvFrac (Ω.set (.var x) w).env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv (.var x)) hroot (w := w)
    rw [show (fun id' => if (id' == LLBCSharp.Ident.var x) = Bool.true then loanFracsEnv (.var x) else loanFracsEnv id') =
        loanFracsEnv from funext fun id' => by by_cases h : id' = .var x <;> simp [h]] at hfe
    exact hfe.trans (foldEnvFrac_delete loanFracsEnv hroot).symm
  have hcontains_eq : ∀ ℓ,
      (∃ id' u', (Ω.set (.var x) w) id' = some u' ∧ u'.containsLoanShr ℓ = true) ↔
      (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ = true) := by
    intro ℓ; constructor
    · rintro ⟨id', u', hu', hc'⟩
      change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'
        subst hu'; exact ⟨.var x, v_root, hroot, (hshr_eq ℓ).symm.trans hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact ⟨id', u', hu', hc'⟩
    · rintro ⟨id', u', hu', hc'⟩
      by_cases heq : id' = .var x
      · subst heq; rw [hroot] at hu'; cases hu'
        exact ⟨.var x, w, by change (Ω.set (.var x) w).get? (.var x) = some w; simp [LLBCSharp.State.set_apply], (hshr_eq ℓ).trans hc'⟩
      · exact ⟨id', u', by change (Ω.set (.var x) w).get? id' = some u'; simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hu', hc'⟩
  have hlshr_iff : ∀ ℓ, (Ω.set (.var x) w).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
    fun ℓ => or_congr_left (hcontains_eq ℓ)
  have hlmut_imp : ∀ ℓ, (Ω.set (.var x) w).containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    rintro ℓ (⟨id', u', hu', hc'⟩ | habs)
    · change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'; subst hu'
        exact Or.inl ⟨.var x, v_root, hroot, hmut_imp ℓ hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact Or.inl ⟨id', u', hu', hc'⟩
    · exact Or.inr habs
  have hfind : ∀ ℓ, (Ω.set (.var x) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_set_of_some hroot hfind_eq ℓ
  isplitl []
  · ipureintro
    refine ⟨hno, hnd, hls, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext⟩
    · intro ℓ hc; exact hres ℓ ((hlshr_iff ℓ).mp hc)
    · intro ℓ hℓ; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq, hfl_env_eq]; exact he ℓ ((hcontains_eq ℓ).mp hℓ)
    · intro ℓ A hA hc; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq]; exact ha ℓ A hA hc
    · intro ℓ q hq; obtain ⟨hbor, hnot, hfq⟩ := hqt ℓ q hq
      exact ⟨containsBorrowShrRes_or_held_set_var hroot hf_eq hiff_old hiff_w hbor,
        fun hc => hnot ((hlshr_iff ℓ).mp hc), by rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq]; exact hfq⟩
    · intro ℓ hsome; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq] at hsome; exact hS ℓ hsome
    · intro ℓ v_shr hf_s; rw [hfind ℓ] at hf_s; exact hval ℓ v_shr hf_s
    · exact ShrCtxLocalEvalAgree.congr_state hagree (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ)
    · intro ℓ ℓ_pl hLe; obtain ⟨hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨fun hc => hns ((hlshr_iff ℓ).mp hc), fun hc => hnm (hlmut_imp ℓ hc), hLeq⟩
  · dsimp only [LLBCSharp.State.set]
    isplitl []; · iexact Hinv
    isplitr [Habs Hpool]
    · iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).mpr
      isplitl [Hx']; · iexact Hx'
      · have hmono :
            ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
              OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u') ⊢
            ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
              OwnIdEntry L S ρ uMap bMap (fun id'' => if id'' == .var x then f_w else fracsEnv id'') loanFracsEnv id' u') := by
          refine BI.BigSepM.bigSepM_mono fun {id' u'} hdel => ?_
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
          split at hdel
          · cases hdel
          · rename_i hne; exact OwnIdEntry.congr_frac (by simp [Ne.symm hne])
        iapply hmono $$ Hrest
    · iframe Habs Hpool

theorem OwnIntermWith.focus_var_update_preserve_shr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held f_held' qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {x : LLBCSharp.Var} {v_root w : LLBCSharp.Val} {f_w : FracMap}
    (hroot : Ω (.var x) = some v_root)
    (hshr_eq : ∀ ℓ, w.containsLoanShr ℓ = v_root.containsLoanShr ℓ)
    (hfind_eq : ∀ ℓ, w.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ)
    (hmut_imp : ∀ ℓ, w.containsLoanMut ℓ = Bool.true → v_root.containsLoanMut ℓ = Bool.true)
    (hf_eq : FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x))) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
      (OwnIdEntry L S ρ uMap bMap (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv (.var x) w -∗
        OwnIntermWith E prog_hllc L S uMap bMap
          (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool L_ext S_ext (Ω.set (.var x) w) ρ) := by
  iintro Hst
  icases (OwnIntermWith.focus_var_update_preserve_shr_wand hroot) $$ Hst with ⟨Hx, Hclose⟩
  isplitl [Hx]; · iexact Hx
  iintro Hx'; iapply Hclose $$ %w %f_w %f_held' %⟨hshr_eq, hfind_eq, hmut_imp, hf_eq⟩ Hx'

theorem symVar_ne_progVar (σ : LLBCSharp.SymId) (x : LLBC.Var) :
    LLBCSharp.symVar σ ≠ LLBCSharp.progVar x := by
  intro h
  have h1 := congrArg String.toList h
  simp only [LLBCSharp.symVar, LLBCSharp.progVar, String.toList_append] at h1
  cases h1

theorem symVar_ne_anonVar (σ : LLBCSharp.SymId) (u : LLBCSharp.Unnamed) :
    LLBCSharp.symVar σ ≠ LLBCSharp.anonVar u := by
  intro h
  have h1 := congrArg String.toList h
  simp only [LLBCSharp.symVar, LLBCSharp.anonVar, String.toList_append] at h1
  cases h1

theorem CopyValEnv.isEnvVal {m : LLBCSharp.SymMode} {S : LLBCSharp.EnvState}
    {v v' : LLBCSharp.Val} {ρ' : HLLCEnv} (h : LLBCSharp.CopyValEnv m S v v' ρ') :
    v.isEnvVal = true ∧ v'.isEnvVal = true := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ => exact ⟨rfl, rfl⟩
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨ih₀.1, ih₁.1⟩,
           Bool.and_eq_true _ _ |>.mpr ⟨ih₀.2, ih₁.2⟩⟩

theorem CopyValEnv.lookup?_eq_of_ne_sym {m : LLBCSharp.SymMode} {S : LLBCSharp.EnvState}
    {v v' : LLBCSharp.Val} {ρ' : HLLCEnv} (h : LLBCSharp.CopyValEnv m S v v' ρ')
    {y : LLBC.Var} (hy : ∀ σ, y ≠ LLBCSharp.symVar σ) :
    ρ'.lookup? y = S.ρ.lookup? y := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
  | @sym S σ σ' _ _ _ _ _ =>
    rw [LLBCSharp.HLLCEnv.lookup?_set]; simp [hy σ']

theorem CopyValEnv.lookup?_symVar_of_changed {m : LLBCSharp.SymMode} {S : LLBCSharp.EnvState}
    {v v' : LLBCSharp.Val} {ρ' : HLLCEnv} (h : LLBCSharp.CopyValEnv m S v v' ρ') :
    ∀ {σ : LLBCSharp.SymId}, ρ'.lookup? (LLBCSharp.symVar σ) ≠ S.ρ.lookup? (LLBCSharp.symVar σ) →
      v'.containsSym σ = true ∧ ¬ S.Ω.containsSym σ := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => intro _ hne; exact absurd rfl hne
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih =>
    intro σ hne; exact ih hne
  | sumRight _ ih =>
    intro σ hne; exact ih hne
  | @pair S₀ v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ h₀ h₁ _ ih₀ ih₁ =>
    intro σ hne
    by_cases heq : ρ₁.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ)
    · have hne₁ : ρ₂.lookup? (LLBCSharp.symVar σ) ≠ ρ₁.lookup? (LLBCSharp.symVar σ) := by
        intro h2; exact hne (h2.trans heq)
      obtain ⟨hc, hfr⟩ := ih₁ hne₁
      exact ⟨by change (v'₀.containsSym σ || v'₁.containsSym σ) = true; simp [hc], hfr⟩
    · obtain ⟨hc, hfr⟩ := ih₀ heq
      exact ⟨by change (v'₀.containsSym σ || v'₁.containsSym σ) = true; simp [hc], hfr⟩
  | @sym S σ₀ σ' τ hv _ hfresh _ =>
    intro σ hne
    rw [LLBCSharp.HLLCEnv.lookup?_set] at hne
    by_cases heq : LLBCSharp.symVar σ = LLBCSharp.symVar σ'
    · have hσ : σ = σ' := LLBCSharp.symVar_inj.mp heq
      subst hσ
      exact ⟨by change (σ == σ) = true; exact beq_self_eq_true σ, hfresh⟩
    · simp only [heq, ↓reduceIte] at hne; exact absurd rfl hne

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

theorem EvalOpEnv.containsSym_removed {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S₀ op v S₁) :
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

theorem EvalOpEnv.lookup?_eq_of_ne_sym {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S₀ op v S₁)
    {y : LLBC.Var} (hy : ∀ σ, y ≠ LLBCSharp.symVar σ) :
    S₁.ρ.lookup? y = S₀.ρ.lookup? y := by
  induction h with
  | const _ | move _ _ _ _ _ => rfl
  | copy _ hcopy => exact CopyValEnv.lookup?_eq_of_ne_sym hcopy hy
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀

theorem EvalOpEnv.lookup?_symVar_of_changed {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S₀ op v S₁) :
    ∀ {σ : LLBCSharp.SymId},
      S₁.ρ.lookup? (LLBCSharp.symVar σ) ≠ S₀.ρ.lookup? (LLBCSharp.symVar σ) →
      v.containsSym σ = true ∧ ¬ S₀.Ω.containsSym σ := by
  induction h with
  | const _ | move _ _ _ _ _ => intro _ hne; exact absurd rfl hne
  | copy _ hcopy => exact CopyValEnv.lookup?_symVar_of_changed hcopy
  | sumLeft _ ih | sumRight _ ih => exact ih
  | @pair S₀ S₁ S₂ op₀ op₁ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro σ hne
    by_cases heq : S₁.ρ.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ)
    · have hne₁ : S₂.ρ.lookup? (LLBCSharp.symVar σ) ≠ S₁.ρ.lookup? (LLBCSharp.symVar σ) := by
        intro h2; exact hne (h2.trans heq)
      obtain ⟨hc₁, hfr₁⟩ := ih₁ hne₁
      refine ⟨by change (v₀.containsSym σ || v₁.containsSym σ) = true; simp [hc₁], ?_⟩
      intro hc₀
      have hv₀ := EvalOpEnv.containsSym_removed h₀ hc₀ hfr₁
      have hfalse := hdisj σ hv₀ fun id w hw => by
        cases hc : w.containsSym σ with
        | false => rfl
        | true => exact absurd (Or.inl ⟨id, w, hw, hc⟩) hfr₁
      rw [hfalse] at hc₁; cases hc₁
    · obtain ⟨hc₀, hfr₀⟩ := ih₀ heq
      exact ⟨by change (v₀.containsSym σ || v₁.containsSym σ) = true; simp [hc₀], hfr₀⟩

theorem EvalOpEnv.lookup?_symVar_eq_of_containsSym {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalOpEnv m S₀ op v S₁) {σ : LLBCSharp.SymId} (hcon : S₀.Ω.containsSym σ) :
    S₁.ρ.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ) :=
  Classical.byContradiction fun hne => (EvalOpEnv.lookup?_symVar_of_changed h hne).2 hcon

theorem EvalOpEnv.pair_sym_stable {m : LLBCSharp.SymMode} {S₁ S₂ : LLBCSharp.EnvState}
    {op₁ : LLBCSharp.Operand} {v₀ v₁ : LLBCSharp.Val}
    (h₁ : LLBCSharp.EvalOpEnv m S₁ op₁ v₁ S₂)
    (hdisj : ∀ σ, v₀.containsSym σ = true →
      (∀ id w, S₁.Ω.get? id = some w → w.containsSym σ = false) → v₁.containsSym σ = false)
    {σ : LLBCSharp.SymId} (hv₀ : v₀.containsSym σ = true) :
    S₂.ρ.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ) :=
  Classical.byContradiction fun hne => by
    obtain ⟨hc₁, hfr₁⟩ := EvalOpEnv.lookup?_symVar_of_changed h₁ hne
    have hfalse := hdisj σ hv₀ fun id w hw => by
      cases hc : w.containsSym σ with
      | false => rfl
      | true => exact absurd (Or.inl ⟨id, w, hw, hc⟩) hfr₁
    rw [hfalse] at hc₁; cases hc₁

theorem ResolvePlace.to_imm {Ω : LLBCSharp.State} :
    ∀ {p : LLBCSharp.Place} {h : LLBCSharp.Hole},
      LLBCSharp.ResolvePlace Ω .mut p h → LLBCSharp.ResolvePlace Ω .imm p h
  | .var x τ, _, .base hin => .base hin
  | .proj q .fst, _, .projPairFst hq hl =>
    .projPairFst (.sub (ResolvePlace.to_imm (ResolvePlaceIn.eq_resolvePlace_of_ne_imm (by decide) hq))) hl
  | .proj q .snd, _, .projPairSnd hq hl hsz =>
    .projPairSnd (.sub (ResolvePlace.to_imm (ResolvePlaceIn.eq_resolvePlace_of_ne_imm (by decide) hq))) hl hsz
  | .proj q .left, _, .projSumLeft hq hl =>
    .projSumLeft (.sub (ResolvePlace.to_imm (ResolvePlaceIn.eq_resolvePlace_of_ne_imm (by decide) hq))) hl
  | .proj q .right, _, .projSumRight hq hl =>
    .projSumRight (.sub (ResolvePlace.to_imm (ResolvePlaceIn.eq_resolvePlace_of_ne_imm (by decide) hq))) hl
  | .deref q, _, .derefMutBorrow _ hq hl =>
    .derefMutBorrow (Or.inl rfl) (.sub (ResolvePlace.to_imm (ResolvePlaceIn.eq_resolvePlace_of_ne_imm (by decide) hq))) hl

theorem canTakeMutBor_props :
    ∀ {v : LLBCSharp.Val}, v.canTakeMutBor = true →
      v.hasOuterLoan = false ∧ valHasNoLoanShr v = true ∧ v.isEnvVal = true ∧
      v.stripLoans.isBot = false ∧ ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ
  | .lit _, _ | .rawPtr _ _ _, _ | .borrowShr _ _, _ | .sym _ _, _ =>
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

theorem CopyValEnv.stripLoans_props {m : LLBCSharp.SymMode} {S : LLBCSharp.EnvState}
    {v v' : LLBCSharp.Val} {ρ' : HLLCEnv} (h : LLBCSharp.CopyValEnv m S v v' ρ') :
    v.stripLoans.isBot = false ∧ ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sumLeft _ _ | sumRight _ _ | pair _ _ _ _ _ | sym _ _ _ =>
    exact ⟨rfl, fun _ _ hne => by cases hne⟩
  | sharedLoan _ ih => exact ih

/-- Unblocked operand evaluation judgment: all `EvalOpEnv` derivations that do not
    dereference a shared borrow or read inside/across a `.loanShr`. -/
inductive EvalOpEnvNoShr (m : LLBCSharp.SymMode) :
    LLBCSharp.EnvState → LLBCSharp.Operand → LLBCSharp.Val → LLBCSharp.EnvState → Prop where
  | const (S : LLBCSharp.EnvState) (l : LLBCSharp.Lit) :
      EvalOpEnvNoShr m S (.lit l) (.lit l) S
  | move {S : LLBCSharp.EnvState} {Ω' : LLBCSharp.State} {p : LLBCSharp.Place}
      {h : LLBCSharp.Hole} {v : LLBCSharp.Val} :
      LLBCSharp.ResolvePlace S.Ω .mov p h → S.Ω.lookup h = some v → v.canMove = true →
      S.Ω.update h (.bot p.ty) = some Ω' → v.sizeof = p.ty.sizeof →
      EvalOpEnvNoShr m S (.move p) v (S.stepTo Ω')
  | copy {S : LLBCSharp.EnvState} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
      {v v' : LLBCSharp.Val} {ρ' : HLLCEnv} :
      LLBCSharp.ResolvePlace S.Ω .mut p h → S.Ω.lookup h = some v → v.sizeof = p.ty.sizeof →
      valHasNoLoanShr v = true → LLBCSharp.CopyValEnv m S v v' ρ' →
      EvalOpEnvNoShr m S (.copy p) v' (S.stepTo S.Ω ρ')
  | sumLeft {S S' : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {τ₁ : LLBCSharp.Ty} {v : LLBCSharp.Val} :
      EvalOpEnvNoShr m S op v S' →
      EvalOpEnvNoShr m S (.left op τ₁) (.left v τ₁) S'
  | sumRight {S S' : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {τ₀ : LLBCSharp.Ty} {v : LLBCSharp.Val} :
      EvalOpEnvNoShr m S op v S' →
      EvalOpEnvNoShr m S (.right op τ₀) (.right v τ₀) S'
  | pair {S₀ S₁ S₂ : LLBCSharp.EnvState} {op₀ op₁ : LLBCSharp.Operand} {v₀ v₁ : LLBCSharp.Val} :
      EvalOpEnvNoShr m S₀ op₀ v₀ S₁ → EvalOpEnvNoShr m S₁ op₁ v₁ S₂ →
      (∀ σ, v₀.containsSym σ = true →
        (∀ id w, S₁.Ω.get? id = some w → w.containsSym σ = false) → v₁.containsSym σ = false) →
      EvalOpEnvNoShr m S₀ (.pair op₀ op₁) (.pair v₀ v₁) S₂

theorem EvalOpEnvNoShr.to_evalOpEnv {m : LLBCSharp.SymMode} {S S' : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : EvalOpEnvNoShr m S op v S') :
    LLBCSharp.EvalOpEnv m S op v S' := by
  induction h with
  | const S l => exact .const l
  | move hr hl hm hu hsz => exact .move hr hl hm hu hsz
  | copy hr hl hsz _ hcopy => exact .copy (.mk (ResolvePlace.to_imm hr) hl hsz) hcopy
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hd ih₀ ih₁ => exact .pair ih₀ ih₁ hd

theorem EvalOpEnvNoShr.envStepRel {m : LLBCSharp.SymMode} {S S' : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : EvalOpEnvNoShr m S op v S') :
    EnvStepRel S.Ω S'.Ω := by
  induction h with
  | const _ _ | copy _ _ _ _ _ => exact EnvStepRel.refl _
  | @move S Ω' p h v hr hl _ hu hsz =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    exact EnvStepRel.of_update_not_insideAbs hnotAbs hl hu (.mkBot hsz)
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact EnvStepRel.trans ih₀ ih₁

theorem EvalOpEnvNoShr.sizeof_eq_compileOperand {m : LLBCSharp.SymMode} {S S' : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : EvalOpEnvNoShr m S op v S') :
    v.sizeof = (PL.compileOperand (ofSymbolicOperand op)).sizeof := by
  induction h with
  | const _ _ => rfl
  | @move _ _ p _ _ _ _ _ _ hsz =>
    change _ = (ofSymbolicPlace p).ty.sizeof
    rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]; exact hsz
  | @copy _ p _ _ _ _ _ _ hsz _ hcopy =>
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
  | .lit l, vs => by
    change iprop(⌜vs = [PL.Cell.lit (PL.compileLit l)]⌝) ⊢ _
    iintro %heq; subst heq; ipureintro; rfl
  | .rawPtr bi off, vs => by
    change iprop(⌜vs = [PL.Cell.ptr ⟨bi, off⟩]⌝) ⊢ _
    iintro %heq; subst heq; ipureintro; rfl
  | .bot τ, vs => by
    change iprop(⌜vs.length = τ.sizeof⌝) ⊢ _
    iintro %hlen; ipureintro; exact hlen
  | .borrowMut _ _, vs | .borrowShr _, vs | .borrowRes _, vs => by
    change iprop(∃ a, ⌜vs = [PL.Cell.ptr a]⌝ ∗ _) ⊢ _
    iintro ⟨%a, %heq, _⟩; subst heq; ipureintro; rfl
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _ => by
    change iprop(False) ⊢ _; iintro h; iexfalso; iexact h
  | .pair v₀ v₁, vs => by
    change iprop(∃ vs₀ vs₁, ⌜vs = vs₀ ++ vs₁⌝ ∗ _ ∗ _) ⊢ _
    iintro ⟨%vs₀, %vs₁, %heq, H₀, H₁⟩
    ihave %h₀ := hasValConcretizes_length_eq v₀ vs₀ $$ H₀
    ihave %h₁ := hasValConcretizes_length_eq v₁ vs₁ $$ H₁
    ipureintro; subst heq; simp only [List.length_append, h₀, h₁]; rfl
  | .left v τ₁, vs => by
    change iprop(∃ vs₀ pad, ⌜vs = PL.Cell.false :: (vs₀ ++ pad) ∧ pad.length = τ₁.sizeof - v.sizeof⌝ ∗ _) ⊢ _
    iintro ⟨%vs₀, %pad, ⟨%heq, %hpad⟩, H₀⟩
    ihave %h₀ := hasValConcretizes_length_eq v vs₀ $$ H₀
    ipureintro; subst heq; simp only [List.length_cons, List.length_append, h₀, hpad]
    change v.sizeof + (τ₁.sizeof - v.sizeof) + 1 = 1 + max v.sizeof τ₁.sizeof; omega
  | .right v τ₀, vs => by
    change iprop(∃ vs₀ pad, ⌜vs = PL.Cell.true :: (vs₀ ++ pad) ∧ pad.length = τ₀.sizeof - v.sizeof⌝ ∗ _) ⊢ _
    iintro ⟨%vs₀, %pad, ⟨%heq, %hpad⟩, H₀⟩
    ihave %h₀ := hasValConcretizes_length_eq v vs₀ $$ H₀
    ipureintro; subst heq; simp only [List.length_cons, List.length_append, h₀, hpad]
    change v.sizeof + (τ₀.sizeof - v.sizeof) + 1 = 1 + max τ₀.sizeof v.sizeof; omega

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

theorem EvalOpEnv.envStepRel_and_abs {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S₀ op v S₁) :
    EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs := by
  induction h with
  | const _ | copy _ _ => exact ⟨EnvStepRel.refl _, rfl⟩
  | @move S Ω' p h u hr hl _ hu hsz =>
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id, vh, v_r, v_r', _, _, _, _, rfl⟩ := stateUpdate_hole_env hnotAbs hl hu
    exact ⟨EnvStepRel.of_update_not_insideAbs hnotAbs hl hu (.mkBot hsz), rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ⟨EnvStepRel.trans ih₀.1 ih₁.1, ih₁.2.trans ih₀.2⟩

theorem EvalOpEnv.containsSym_mono_rev {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S₀ op v S₁)
    {σ : LLBCSharp.SymId} (h₁ : S₁.Ω.containsSym σ) : S₀.Ω.containsSym σ := by
  obtain ⟨hrel, habs⟩ := EvalOpEnv.envStepRel_and_abs h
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

theorem symVar_ne_backVar (σ : LLBCSharp.SymId) (aid : LLBCSharp.AbsId) :
    LLBCSharp.symVar σ ≠ LLBCSharp.backVar aid := by
  intro h
  have h1 := congrArg String.toList h
  simp only [LLBCSharp.symVar, LLBCSharp.backVar, String.toList_append] at h1
  cases h1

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

theorem evalOpNoShr_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} :
    ∀ {S₀ S₁ : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
      {fracsEnv : LLBCSharp.Ident → FracMap} {f_held : FracMap}
      {Ω_tr : LLBCSharp.State} {ρ_tr : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF},
      ↑LLBC.Iris.llbcN ⊆ E →
      EvalOpEnvNoShr m S₀ op v S₁ →
      S₀.RhoWF →
      EnvStepRel Ω_tr S₀.Ω →
      (∀ x, ρ_tr.lookup? (progVar x) = S₀.ρ.lookup? (progVar x)) →
      (∀ σ, S₀.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ)) →
      EnvMatchesBMap bMap env →
      ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
        (∀ (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
           (hv : HLLC.Val) (f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
          ⌜v_llbc.sizeof = v.sizeof ∧ vs.length = v.sizeof ∧
            (∀ Ψ : HLLC.Iris.Post GF,
              HLLC.Iris.wpM E prog_hllc ((translateOperand Ω_tr op).substMany ρ_tr) Ψ =
                iprop(|={E}=> Ψ (.val hv)))⌝ -∗
          LLBC.Iris.HasValConcretizes v_llbc vs -∗
          (u_anon ↦anon v_llbc) -∗
          OwnValFrac L S S₁.ρ f_res v v_llbc hv -∗
          OwnIntermWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ -∗
          Φ (.val vs)) -∗
        WP (toRuntimeOperand env (ofSymbolicOperand op)) @ s; E [{ Φ }] := by
  intro S₀ S₁ op v fracsEnv f_held Ω_tr ρ_tr Φ hsub heval hwf hstep_tr hprog_tr hsym_tr henv
  induction heval generalizing fracsEnv f_held Ω_tr ρ_tr Φ with
  | const S_cur l =>
    iintro Hst HΦ
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst
    have hc : LLBC.CopyVal (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) := .scalar _
    ihave Ha_m := llbcInv_alloc_anon_copy hsub (v := .lit (toLLBCLit l)) rfl hc $$ Hinv
    imod Ha_m with ⟨%u_anon, Ha⟩
    rw [show ofSymbolicOperand (.lit l) = LLBC.Operand.lit (ofSymbolicLit l) from rfl,
      toLLBCLit_ofSymbolicLit]
    iapply LLBC.Iris.twp_operand_lit
    iintro Hconc
    have hev_hllc : ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog_hllc ((translateOperand Ω_tr (.lit l)).substMany ρ_tr) Ψ =
          iprop(|={E}=> Ψ (.val (.lit (toLLBCLit l)))) := fun Ψ =>
      wp_substMany_translateOperand_lit l Ψ
    ihave Hvf : OwnValFrac L S S_cur.ρ FracMap.empty (.lit l)
        (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) $$ []
    · iapply OwnValFrac.of_lit
    ihave Hst' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held FracMap.empty) qTargets ls_pool L_ext S_ext S_cur.Ω S_cur.ρ $$ [Hst]
    · rw [FracMap.add_empty]; iexact Hst
    iapply HΦ $$ [] Hconc Ha Hvf Hst'
    ipureintro; exact ⟨rfl, rfl, hev_hllc⟩
  | @move S_cur Ω' p h u hr hl hm hu hsz =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    have hnotShr_h := ResolvePlace.insideSharedValue_false_of_ne_imm hr (by decide)
    have hnotShr_vh : (holeToValHole h).insideSharedValue = false := by
      rw [holeToValHole_insideSharedValue]; exact hnotShr_h
    have hnotShr_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = false := by
      rw [toLLBCValHole_insideSharedValue]; exact hnotShr_vh
    have hm_props := canTakeMutBor_props hm
    obtain ⟨id, vh, v_root, v_root', h_eq, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hl hu
    have hr_root := (ResolvePlace.root_of_ne_imm hr (by decide)).symm.trans
      ((congrArg LLBCSharp.Hole.root h_eq).trans (LLBCSharp.Hole.root_append _ _))
    cases hr_root
    have hvh_eq : vh = holeToValHole h := by subst h_eq; exact (holeToValHole_append_id _ _).symm
    subst hvh_eq
    have hu_nb_val : u.isBot = false := by cases u with | bot _ => cases hm | _ => rfl
    have hv_root_nb := val_isBot_false_of_lookup hv_lk hu_nb_val
    iintro Hst HΦ
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst
    icases OwnIntermWith.focus_var_update_preserve_shr_wand hid $$ Hst with ⟨Hx, Hclose⟩
    unfold OwnIdEntry OwnVarEntry pointsToVar
    icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
    have he_bi := henv.lookup hb
    have hρ_r := hρ_root hv_root_nb
    have hρ_tr_r := (hprog_tr p.rootVar).trans hρ_r
    ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
    obtain ⟨hu_val, hlu_hv, hev_place⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF)
      E prog_hllc hm_root hstep_tr hr (by decide) hid hl hm_props.2.2.2.1 hm_props.2.2.2.2 hρ_tr_r hρ_r hsym_tr
    rw [show ofSymbolicOperand (.move p) = LLBC.Operand.move (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeOperand_move,
      ← show (PL.Iris.EctxItem.load (ofSymbolicPlace p).ty.sizeof).fillItem
          (toRuntimePlace env (ofSymbolicPlace p)) =
        (toRuntimePlace env (ofSymbolicPlace p)).load (ofSymbolicPlace p).ty.sizeof from rfl]
    iapply (PL.Iris.twp_bind_fillItem (.load (ofSymbolicPlace p).ty.sizeof))
    iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hid he_bi) $$ Hinv Hpt Hv
    iintro %a #Hha Hpt Hv
    dsimp only [PL.Iris.EctxItem.fillItem]
    icases OwnValLoanFrac.lookup_update_acc hv_lk hnotShr_vh $$ Hv with
      ⟨%u_llbc, %hu', %f_u, %f_ctx, %fl_u, %fl_ctx, ⟨%hlu_llbc, %hlu_hv', %hfrac, %hlfrac, _⟩, Hu, Hrestore⟩
    rw [hlu_hv] at hlu_hv'; cases hlu_hv'
    ihave %hu_out := OwnValLoanFrac.hasOuterLoan_false hm_props.1 $$ Hu
    ihave %hu_sz := OwnValLoanFrac.sizeof_eq $$ Hu
    ihave %hfl_u := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hm_props.2.1 $$ Hu
    subst hfl_u; rw [FracMap.empty_add] at hlfrac; subst hlfrac
    have hu_sz_place : u_llbc.sizeof = (ofSymbolicPlace p).ty.sizeof := by
      rw [hu_sz, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
    obtain ⟨v_llbc', hupd_llbc⟩ :=
      llbc_val_update_exists_of_lookup hlu_llbc (w := .bot (ofSymbolicPlace p).ty)
    iapply (LLBC.Iris.twp_operand_move_load (loc := .block bi) (Φ := Φ)
      hsub hlu_llbc hu_out hupd_llbc hu_sz_place hnotShr_llbc) $$ Hinv Hha Hpt
    iintro %vs %u_anon %hlen Hpt' Ha Hconc
    ihave Hbot : OwnValLoanFrac L S S_cur.ρ FracMap.empty FracMap.empty (.bot p.ty)
        (.bot (ofSymbolicPlace p).ty) hu_val $$ []
    · dsimp only [OwnValLoanFrac]; iexists (ofSymbolicPlace p).ty
      ipureintro; exact ⟨rfl, by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy], rfl, rfl⟩
    icases Hrestore $$ %L %S %S_cur.ρ %(.bot p.ty) %(.bot (ofSymbolicPlace p).ty) %hu_val
        %FracMap.empty %FracMap.empty %v_root' [] Hbot with
      ⟨%v_llbc2, %hv_root2, ⟨%hupd_llbc2, %hupd_hv2⟩, Hv'⟩
    · ipureintro; exact ⟨hv_upd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [hupd_llbc] at hupd_llbc2; cases hupd_llbc2
    rw [hllcValUpdate?_self hv_root _ hlu_hv] at hupd_hv2; cases hupd_hv2
    rw [FracMap.empty_add, FracMap.empty_add]
    ihave Hst' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap
        (fun id' => if id' == .var p.rootVar then f_ctx else fracsEnv id') loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held f_u) qTargets ls_pool L_ext S_ext Ω' S_cur.ρ $$ [Hclose Hpt' Hv']
    · rw [hΩ']; iapply Hclose
      · ipureintro
        exact ⟨val_containsLoanShr_update_of_valHasNoLoanShr hm_props.2.1 rfl hv_lk hv_upd,
          val_findSharedLoan?_update_of_valHasNoLoanShr hm_props.2.1 rfl hnotShr_vh hv_lk hv_upd,
          fun ℓ hc => val_containsLoanMut_update_of_false hv_lk hv_upd rfl hc,
          by rw [hfrac, FracMap.add_assoc]⟩
      · iexists bi, v_llbc', hv_root
        isplit; · ipureintro; exact ⟨hb, fun _ => hρ_r⟩
        simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt' Hv'
    iapply HΦ $$ [] Hconc Ha [Hu] Hst'
    · ipureintro
      exact ⟨hu_sz, hlen.trans (by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]; exact hsz.symm),
        fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translateOperand_move]; exact hev_place Ψ⟩
    · unfold OwnValFrac; iexists FracMap.empty; iexact Hu
  | @copy S_cur p h u v_copy ρ' hr hl hsz hnoShr hcopy =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    have hnotShr_h := ResolvePlace.insideSharedValue_false_of_ne_imm hr (by decide)
    have hnotShr_vh : (holeToValHole h).insideSharedValue = false := by
      rw [holeToValHole_insideSharedValue]; exact hnotShr_h
    have hnotShr_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = false := by
      rw [toLLBCValHole_insideSharedValue]; exact hnotShr_vh
    obtain ⟨id, vh, v_root, h_eq, hid, hv_lk⟩ := stateLookup_hole_env hnotAbs hl
    have hr_root := (ResolvePlace.root_of_ne_imm hr (by decide)).symm.trans
      ((congrArg LLBCSharp.Hole.root h_eq).trans (LLBCSharp.Hole.root_append _ _))
    cases hr_root
    have hvh_eq : vh = holeToValHole h := by subst h_eq; exact (holeToValHole_append_id _ _).symm
    subst hvh_eq
    have hstrip := CopyValEnv.stripLoans_props hcopy
    have hu_nb : u.isBot = false := by cases u with | bot _ => cases hstrip.1 | _ => rfl
    have hv_root_nb := val_isBot_false_of_lookup hv_lk hu_nb
    have hev_op := LLBCSharp.EvalOpEnv.copy (.mk (ResolvePlace.to_imm hr) hl hsz) hcopy
    have hclosed : ∀ σ, u.containsSym σ = true → ¬ S_cur.FreshSym σ :=
      fun σ hc hfr => hfr (State.containsSym_of_lookup_not_insideAbs hnotAbs hl hc)
    have hnoTmp' : ρ'.NoTmpVars := (EvalOpEnv.preserves_rhoWF hev_op hwf).no_tmp
    have hsym' : ∀ σ, ¬ S_cur.Ω.FreshSym σ → ρ'.lookup? (symVar σ) = S_cur.ρ.lookup? (symVar σ) :=
      fun σ hnf => EvalOpEnv.lookup?_symVar_eq_of_containsSym hev_op (Classical.not_not.mp hnf)
    have hid' : ∀ id w, S_cur.Ω id = some w → w.isBot = false →
        ρ'.lookup? (identToHLLC id) = S_cur.ρ.lookup? (identToHLLC id) := fun id _ _ _ => by
      cases id
      · exact EvalOpEnv.lookup?_eq_of_ne_sym hev_op (fun σ => (symVar_ne_progVar σ _).symm)
      · exact EvalOpEnv.lookup?_eq_of_ne_sym hev_op (fun σ => (symVar_ne_anonVar σ _).symm)
    have hback' : ∀ A ∈ S_cur.Ω.abs, ρ'.lookup? (backVar A.absId) = S_cur.ρ.lookup? (backVar A.absId) :=
      fun A _ => EvalOpEnv.lookup?_eq_of_ne_sym hev_op (fun σ => (symVar_ne_backVar σ _).symm)
    iintro Hst HΦ
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst
    icases OwnIntermWith.focus_var_update_preserve_shr_wand hid $$ Hst with ⟨Hx, Hclose⟩
    unfold OwnIdEntry OwnVarEntry pointsToVar
    icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
    have he_bi := henv.lookup hb
    have hρ_r := hρ_root hv_root_nb
    have hρ_tr_r := (hprog_tr p.rootVar).trans hρ_r
    ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
    obtain ⟨hu_val, hlu_hv, hev_place⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF)
      E prog_hllc hm_root hstep_tr hr (by decide) hid hl hstrip.1 hstrip.2 hρ_tr_r hρ_r hsym_tr
    rw [show ofSymbolicOperand (.copy p) = LLBC.Operand.copy (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeOperand_copy,
      ← show (PL.Iris.EctxItem.load (ofSymbolicPlace p).ty.sizeof).fillItem
          (toRuntimePlace env (ofSymbolicPlace p)) =
        (toRuntimePlace env (ofSymbolicPlace p)).load (ofSymbolicPlace p).ty.sizeof from rfl]
    iapply (PL.Iris.twp_bind_fillItem (.load (ofSymbolicPlace p).ty.sizeof))
    iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hid he_bi) $$ Hinv Hpt Hv
    iintro %a #Hha Hpt Hv
    dsimp only [PL.Iris.EctxItem.fillItem]
    icases OwnValLoanFrac.lookup_update_acc hv_lk hnotShr_vh $$ Hv with
      ⟨%u_llbc, %hu', %f_u, %f_ctx, %fl_u, %fl_ctx, ⟨%hlu_llbc, %hlu_hv', %hfrac, %hlfrac, _⟩, Hu, Hrestore⟩
    rw [hlu_hv] at hlu_hv'; cases hlu_hv'
    ihave %hu_noShr := OwnValLoanFrac.hasNoLoanShr hnoShr $$ Hu
    ihave %hu_sz := OwnValLoanFrac.sizeof_eq $$ Hu
    have hu_sz_place : u_llbc.sizeof = (ofSymbolicPlace p).ty.sizeof := by
      rw [hu_sz, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
    icases (OwnValLoanFrac.copyValEnv hcopy hclosed) $$ Hu with ⟨%v_llbc', %hcopy_llbc, Hu_half, Hv_copy⟩
    ihave %hv_copy_llbc := OwnValLoanFrac.isLLBC $$ Hv_copy
    icases Hrestore $$ %L %S %S_cur.ρ %u %u_llbc %hu_val %f_u.half %fl_u %v_root []
        [Hu_half] with ⟨%v_llbc2, %hv_root2, ⟨%hupd_llbc2, %hupd_hv2⟩, Hv'⟩
    · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hv_lk, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · iapply (OwnValLoanFrac.congr_env (ρ₀ := ρ') (ρ₁ := S_cur.ρ) (fun σ hc =>
        EvalOpEnv.lookup?_symVar_eq_of_containsSym hev_op
          (State.containsSym_of_lookup_not_insideAbs hnotAbs hl hc))) $$ Hu_half
    rw [LLBC.Val.update_self_of_lookup hlu_llbc] at hupd_llbc2; cases hupd_llbc2
    rw [hllcValUpdate?_self hv_root _ hlu_hv] at hupd_hv2; cases hupd_hv2
    rw [← hlfrac]
    iapply Iris.twp.twp_fupd
    iapply (LLBC.Iris.twp_operand_copy_load (loc := .block bi) (Φ := fun r => iprop(|={E}=> Φ r))
      hsub hlu_llbc hcopy_llbc hu_sz_place hu_noShr hnotShr_llbc) $$ Hinv Hha Hpt
    iintro %vs %hlen Hpt Hconc
    ihave Ha_m := llbcInv_alloc_anon_copy hsub hv_copy_llbc (LLBC.CopyVal.copy_self_of_copyVal hcopy_llbc) $$ Hinv
    imod Ha_m with ⟨%u_anon, Ha⟩
    imodintro
    ihave Hst_cur : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap
        (fun id' => if id' == .var p.rootVar then f_ctx.add f_u.half else fracsEnv id') loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held f_u.half) qTargets ls_pool L_ext S_ext
        (S_cur.Ω.set (.var p.rootVar) v_root) S_cur.ρ
        $$ [Hclose Hpt Hv']
    · iapply Hclose
      · ipureintro
        refine ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, ?_⟩
        rw [hfrac]; conv => rhs; rw [← FracMap.half_add_half f_u]
        rw [FracMap.add_comm f_ctx f_u.half, ← FracMap.add_assoc (f_held.add f_u.half) f_u.half f_ctx,
          ← FracMap.add_assoc f_held (f_u.half.add f_u.half) f_ctx, ← FracMap.add_assoc f_held f_u.half f_u.half]
      · iexists bi, v_llbc, hv_root
        isplit; · ipureintro; exact ⟨hb, hρ_root⟩
        simp only [beq_self_eq_true, ↓reduceIte]; rw [FracMap.add_comm f_ctx f_u.half]; iframe Hpt Hv'
    rw [state_set_eq_self hid]
    ihave Hst' := OwnIntermWith.congr_env hnoTmp' hsym' hid' hback' $$ Hst_cur
    iapply HΦ $$ [] Hconc Ha [Hv_copy] Hst'
    · ipureintro
      exact ⟨hcopy_llbc.sizeof_eq.trans (hu_sz.trans hcopy.toCopyVal.sizeof_eq.symm),
        hlen.trans (by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]; exact hsz.symm.trans hcopy.toCopyVal.sizeof_eq.symm),
        fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translateOperand_copy]; exact hev_place Ψ⟩
    · unfold OwnValFrac; iexists FracMap.empty; iexact Hv_copy
  | @sumLeft S_cur S_next op_sub τ₁ v_sub hev_op ih =>
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.left op_sub τ₁) =
      (ofSymbolicOperand op_sub).left (ofSymbolicTy τ₁) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_operand_left_cps
    iapply (ih hwf hstep_tr hprog_tr hsym_tr) $$ Hst
    iintro %u_anon %v_llbc %vs₀ %hv %f_res %fracsEnv' ⟨%hsz_llbc, _, %hev_hllc⟩ Hconc Ha Hvf Hst'
    iexists v_llbc, vs₀
    isplit; · ipureintro; exact ⟨rfl, hsz_llbc.trans hev_op.sizeof_eq_compileOperand⟩
    isplitl [Hconc]; · iexact Hconc
    iintro Hconc_l
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    ihave Ha_m := llbcInv_anon_left hsub (ofSymbolicTy τ₁) $$ Hinv Ha
    imod Ha_m with Ha_l
    ihave %hlen_l := hasValConcretizes_length_eq (.left v_llbc (ofSymbolicTy τ₁)) _ $$ Hconc_l
    have hsz_l : (LLBC.Val.left v_llbc (ofSymbolicTy τ₁)).sizeof = (LLBCSharp.Val.left v_sub τ₁).sizeof := by
      change 1 + max v_llbc.sizeof (ofSymbolicTy τ₁).sizeof = 1 + max v_sub.sizeof τ₁.sizeof
      rw [hsz_llbc, toLLBCTy_ofSymbolicTy]
    ihave Hvf_l : OwnValFrac L S S_next.ρ f_res (.left v_sub τ₁)
        (.left v_llbc (ofSymbolicTy τ₁)) (.inl hv) $$ [Hvf]
    · unfold OwnValFrac; icases Hvf with ⟨%fl, Hvf⟩
      iexists fl; dsimp only [OwnValLoanFrac]; iexists v_llbc, ofSymbolicTy τ₁, hv
      isplit; · ipureintro; exact ⟨rfl, toLLBCTy_ofSymbolicTy τ₁, rfl⟩
      · iexact Hvf
    imodintro
    iapply HΦ $$ [] Hconc_l Ha_l Hvf_l Hst'
    ipureintro
    exact ⟨hsz_l, hlen_l.trans hsz_l, fun Ψ => wp_substMany_translateOperand_left hev_hllc Ψ⟩
  | @sumRight S_cur S_next op_sub τ₀ v_sub hev_op ih =>
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.right op_sub τ₀) =
      (ofSymbolicOperand op_sub).right (ofSymbolicTy τ₀) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_operand_right_cps
    iapply (ih hwf hstep_tr hprog_tr hsym_tr) $$ Hst
    iintro %u_anon %v_llbc %vs₀ %hv %f_res %fracsEnv' ⟨%hsz_llbc, _, %hev_hllc⟩ Hconc Ha Hvf Hst'
    iexists v_llbc, vs₀
    isplit; · ipureintro; exact ⟨rfl, hsz_llbc.trans hev_op.sizeof_eq_compileOperand⟩
    isplitl [Hconc]; · iexact Hconc
    iintro Hconc_r
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    ihave Ha_m := llbcInv_anon_right hsub (ofSymbolicTy τ₀) $$ Hinv Ha
    imod Ha_m with Ha_r
    ihave %hlen_r := hasValConcretizes_length_eq (.right v_llbc (ofSymbolicTy τ₀)) _ $$ Hconc_r
    have hsz_r : (LLBC.Val.right v_llbc (ofSymbolicTy τ₀)).sizeof = (LLBCSharp.Val.right v_sub τ₀).sizeof := by
      change 1 + max (ofSymbolicTy τ₀).sizeof v_llbc.sizeof = 1 + max τ₀.sizeof v_sub.sizeof
      rw [hsz_llbc, toLLBCTy_ofSymbolicTy]
    ihave Hvf_r : OwnValFrac L S S_next.ρ f_res (.right v_sub τ₀)
        (.right v_llbc (ofSymbolicTy τ₀)) (.inr hv) $$ [Hvf]
    · unfold OwnValFrac; icases Hvf with ⟨%fl, Hvf⟩
      iexists fl; dsimp only [OwnValLoanFrac]; iexists v_llbc, ofSymbolicTy τ₀, hv
      isplit; · ipureintro; exact ⟨rfl, toLLBCTy_ofSymbolicTy τ₀, rfl⟩
      · iexact Hvf
    imodintro
    iapply HΦ $$ [] Hconc_r Ha_r Hvf_r Hst'
    ipureintro
    exact ⟨hsz_r, hlen_r.trans hsz_r, fun Ψ => wp_substMany_translateOperand_right hev_hllc Ψ⟩
  | @pair S_a S_b S_c op₀ op₁ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.pair op₀ op₁) =
      (ofSymbolicOperand op₀).pair (ofSymbolicOperand op₁) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_operand_pair_cps
    iapply (ih₀ hwf hstep_tr hprog_tr hsym_tr) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f₀ %fracsEnv₁ ⟨%hsz₀, _, %hev₀⟩ Hconc₀ Ha₀ Hvf₀ Hst₁
    iexists v₀_llbc, vs₀
    isplit; · ipureintro; rfl
    isplitl [Hconc₀]; · iexact Hconc₀
    have hwf₁ := EvalOpEnv.preserves_rhoWF h₀.to_evalOpEnv hwf
    have hstep₁ := EnvStepRel.trans hstep_tr h₀.envStepRel
    have hprog₁ : ∀ x, ρ_tr.lookup? (progVar x) = S_b.ρ.lookup? (progVar x) := fun x =>
      (hprog_tr x).trans (EvalOpEnv.lookup?_eq_of_ne_sym h₀.to_evalOpEnv
        (fun σ => (symVar_ne_progVar σ x).symm)).symm
    have hsym₁ : ∀ σ, S_b.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ) :=
      fun σ hcon =>
        (hsym_tr σ (EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hcon)).trans
          (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀.to_evalOpEnv
            (EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hcon)).symm
    iapply (ih₁ hwf₁ hstep₁ hprog₁ hsym₁) $$ Hst₁
    iintro %u₁ %v₁_llbc %vs₁ %hv₁ %f₁ %fracsEnv₂ ⟨%hsz₁, _, %hev₁⟩ Hconc₁ Ha₁ Hvf₁ Hst₂
    iexists v₁_llbc, vs₁
    isplit; · ipureintro; rfl
    isplitl [Hconc₁]; · iexact Hconc₁
    iintro Hconc_p
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst₂
    ihave Ha_m := llbcInv_anon_pair hsub $$ Hinv Ha₀ Ha₁
    imod Ha_m with Ha_p
    ihave %hlen_p := hasValConcretizes_length_eq (.pair v₀_llbc v₁_llbc) (vs₀ ++ vs₁) $$ Hconc_p
    ihave Hvf₀ := OwnValFrac.congr_env
      (fun σ hc => (EvalOpEnv.pair_sym_stable h₁.to_evalOpEnv hdisj hc).symm) $$ Hvf₀
    have hsz_p : (LLBC.Val.pair v₀_llbc v₁_llbc).sizeof = (LLBCSharp.Val.pair v₀ v₁).sizeof := by
      change v₀_llbc.sizeof + v₁_llbc.sizeof = v₀.sizeof + v₁.sizeof; rw [hsz₀, hsz₁]
    ihave Hvf_p : OwnValFrac L S S_c.ρ (f₀.add f₁) (.pair v₀ v₁)
        (.pair v₀_llbc v₁_llbc) (.pair hv₀ hv₁) $$ [Hvf₀ Hvf₁]
    · unfold OwnValFrac; icases Hvf₀ with ⟨%fl₀, Hvf₀⟩; icases Hvf₁ with ⟨%fl₁, Hvf₁⟩
      iexists (fl₀.add fl₁); dsimp only [OwnValLoanFrac]
      iexists v₀_llbc, v₁_llbc, hv₀, hv₁, f₀, f₁, fl₀, fl₁
      isplit; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
      iframe Hvf₀ Hvf₁
    ihave Hst₂' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv₂ loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held (f₀.add f₁)) qTargets ls_pool L_ext S_ext S_c.Ω S_c.ρ $$ [Hst₂]
    · rw [← FracMap.add_assoc]; iexact Hst₂
    imodintro
    iapply HΦ $$ [] Hconc_p Ha_p Hvf_p Hst₂'
    ipureintro
    exact ⟨hsz_p, hlen_p.trans hsz_p, fun Ψ => wp_substMany_translateOperand_pair hev₀ hev₁ Ψ⟩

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

theorem OwnIntermWith.focus_var_update_loanMap_wand {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    {ℓ_new : LLBCSharp.Loan}
    (hroot : Ω (.var x) = some v_root) (hfresh : Ω.FreshLoan ℓ_new) (hnone : f_pool ℓ_new = none)
    (hL_ext_fresh : L_ext ℓ_new = none) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
      (∀ L' w f_w f_held',
        ⌜(∀ ℓ', ℓ' ≠ ℓ_new → L' ℓ' = L ℓ') ∧
          (∀ ℓ, w.containsLoanShr ℓ = v_root.containsLoanShr ℓ) ∧
          (∀ ℓ, w.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ) ∧
          (∀ ℓ', ℓ' ≠ ℓ_new → w.containsLoanMut ℓ' = Bool.true → v_root.containsLoanMut ℓ' = Bool.true) ∧
          FracMap.add f_held' f_w = FracMap.add f_held (fracsEnv (.var x))⌝ -∗
        OwnIdEntry L' S ρ uMap bMap (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv (.var x) w -∗
        OwnIntermWith E prog_hllc L' S uMap bMap
          (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool L_ext S_ext (Ω.set (.var x) w) ρ) := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hres, %he, %ha, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩, #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx with ⟨Hx, %hiff_old⟩
  isplitl [Hx]; · iexact Hx
  iintro %L' %w %f_w %f_held' ⟨%hL', %hshr_eq, %hfind_eq, %hmut_imp, %hf_eq⟩ Hx'
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx' with ⟨Hx', %hiff_new⟩
  have hiff_w : ∀ ℓ', (f_w ℓ').isSome = w.containsBorrowShrRes ℓ' := fun ℓ' => by simpa using hiff_new ℓ'
  have hf_total_eq := fracMap_set_var_conserve_tail (w := w) (f_pool := f_pool)
    (foldAbsFrac Ω.abs fracsAbsOut) hroot hf_eq
  have hfl_env_eq : foldEnvFrac (Ω.set (.var x) w).env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv (.var x)) hroot (w := w)
    rw [show (fun id' => if (id' == LLBCSharp.Ident.var x) = Bool.true then loanFracsEnv (.var x) else loanFracsEnv id') =
        loanFracsEnv from funext fun id' => by by_cases h : id' = .var x <;> simp [h]] at hfe
    exact hfe.trans (foldEnvFrac_delete loanFracsEnv hroot).symm
  have hcontains_eq : ∀ ℓ,
      (∃ id' u', (Ω.set (.var x) w) id' = some u' ∧ u'.containsLoanShr ℓ = true) ↔
      (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ = true) := by
    intro ℓ; constructor
    · rintro ⟨id', u', hu', hc'⟩
      change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'
        subst hu'; exact ⟨.var x, v_root, hroot, (hshr_eq ℓ).symm.trans hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact ⟨id', u', hu', hc'⟩
    · rintro ⟨id', u', hu', hc'⟩
      by_cases heq : id' = .var x
      · subst heq; rw [hroot] at hu'; cases hu'
        exact ⟨.var x, w, by change (Ω.set (.var x) w).get? (.var x) = some w; simp [LLBCSharp.State.set_apply], (hshr_eq ℓ).trans hc'⟩
      · exact ⟨id', u', by change (Ω.set (.var x) w).get? id' = some u'; simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hu', hc'⟩
  have hlshr_iff : ∀ ℓ, (Ω.set (.var x) w).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
    fun ℓ => or_congr_left (hcontains_eq ℓ)
  have hlmut_imp : ∀ ℓ, ℓ ≠ ℓ_new → (Ω.set (.var x) w).containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    rintro ℓ hne (⟨id', u', hu', hc'⟩ | habs)
    · change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'; subst hu'
        exact Or.inl ⟨.var x, v_root, hroot, hmut_imp ℓ hne hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact Or.inl ⟨id', u', hu', hc'⟩
    · exact Or.inr habs
  have hfind : ∀ ℓ, (Ω.set (.var x) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_set_of_some hroot hfind_eq ℓ
  isplitl []
  · ipureintro
    refine ⟨hno, hnd, hls, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext⟩
    · intro ℓ hc; exact hres ℓ ((hlshr_iff ℓ).mp hc)
    · intro ℓ hℓ; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq, hfl_env_eq]; exact he ℓ ((hcontains_eq ℓ).mp hℓ)
    · intro ℓ A hA hc; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq]; exact ha ℓ A hA hc
    · intro ℓ q hq; obtain ⟨hbor, hnot, hfq⟩ := hqt ℓ q hq
      exact ⟨containsBorrowShrRes_or_held_set_var hroot hf_eq hiff_old hiff_w hbor,
        fun hc => hnot ((hlshr_iff ℓ).mp hc), by rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq]; exact hfq⟩
    · intro ℓ hsome; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_total_eq] at hsome; exact hS ℓ hsome
    · intro ℓ v_shr hf_s; rw [hfind ℓ] at hf_s
      obtain ⟨u_pl, hv_s, hSℓ, hnoShr_u, hm⟩ := hval ℓ v_shr hf_s
      exact ⟨u_pl, hv_s, hSℓ, hnoShr_u, ValMatchesLLBC.congr_loanMap
        (fun ℓ' hc => (hL' ℓ' fun heq => hfresh (heq ▸ LLBCSharp.IrisWP.containsLoan_of_findSharedLoanVal? hf_s (Or.inr hc))).symm) hm⟩
    · exact ShrCtxLocalEvalAgree.congr_state hagree (fun ℓ _ _ => hfind ℓ) (fun ℓ _ => hfind ℓ)
    · intro ℓ ℓ_pl hLe
      have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; rw [hL_ext_fresh] at hLe; cases hLe
      obtain ⟨hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨fun hc => hns ((hlshr_iff ℓ).mp hc), fun hc => hnm (hlmut_imp ℓ hne hc), (hL' ℓ hne).trans hLeq⟩
  · dsimp only [LLBCSharp.State.set]
    isplitl []; · iexact Hinv
    isplitr [Habs Hpool]
    · iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).mpr
      isplitl [Hx']; · iexact Hx'
      · have hmono :
            ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
              OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u') ⊢
            ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
              OwnIdEntry L' S ρ uMap bMap (fun id'' => if id'' == .var x then f_w else fracsEnv id'') loanFracsEnv id' u') := by
          refine BI.BigSepM.bigSepM_mono fun {id' u'} hdel => ?_
          rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
          split at hdel
          · cases hdel
          · rename_i hne
            have h1 := OwnIdEntry.congr_frac (GF := GF) (L := L) (S := S) (ρ := ρ)
              (uMap := uMap) (bMap := bMap) (id := id') (v := u')
              (fracs := fracsEnv) (fracs' := fun id'' => if id'' == .var x then f_w else fracsEnv id'')
              (loanFracs := loanFracsEnv) (loanFracs' := loanFracsEnv)
              (by simp [Ne.symm hne])
            have h2 := OwnIdEntry.congr_loanMap (GF := GF) (S := S) (ρ := ρ)
              (uMap := uMap) (bMap := bMap) (id := id') (v := u')
              (fracsEnv := fun id'' => if id'' == .var x then f_w else fracsEnv id'')
              (loanFracsEnv := loanFracsEnv)
              (fun ℓ' hc => hL' ℓ' fun heq => by subst heq; exact hfresh (Or.inl ⟨id', u', hdel, hc⟩))
            exact h1.trans h2
        iapply hmono $$ Hrest
    · isplitl [Habs]
      · iapply (OwnAbsList.congr_loanMap fun A hA ℓ' hc =>
          hL' ℓ' fun heq => by subst heq; exact hfresh (Or.inr ⟨A, hA, hc⟩)) $$ Habs
      · iapply (shrTokBag_congr_loanMap fun ℓ' _ hs =>
          (hL' ℓ' fun heq => by subst heq; rw [hnone] at hs; cases hs).symm) $$ Hpool

/-- Unblocked rvalue evaluation judgment: all `EvalRvalEnv` derivations excluding
    `.sharedBorrow` and `.reservedBorrow`. -/
inductive EvalRvalEnvNoShr (m : LLBCSharp.SymMode) :
    LLBCSharp.EnvState → LLBCSharp.Rval → LLBCSharp.Val → LLBCSharp.EnvState → Prop where
  | op {S S' : LLBCSharp.EnvState} {o : LLBCSharp.Operand} {v : LLBCSharp.Val} :
      EvalOpEnvNoShr m S o v S' → EvalRvalEnvNoShr m S (.op o) v S'
  | mutBorrow {S : LLBCSharp.EnvState} {Ω' : LLBCSharp.State} {p : LLBCSharp.Place}
      {h : LLBCSharp.Hole} {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty} :
      LLBCSharp.ResolvePlace S.Ω .mut p h → S.Ω.lookup h = some v → v.canTakeMutBor = true →
      S.FreshLoan ℓ → S.Ω.update h (.loanMut ℓ τ) = some Ω' →
      v.sizeof = τ.sizeof → LLBCSharp.EqUpToRegions v.ty τ →
      EvalRvalEnvNoShr m S (.mutBorrow p) (.borrowMut ℓ v) (S.stepTo Ω')
  | unOpNeg {S S' : LLBCSharp.EnvState} {o : LLBCSharp.Operand} {n : Int} :
      EvalOpEnvNoShr m S o (.int n) S' →
      EvalRvalEnvNoShr m S (.unop .neg o) (.int (-n)) S'
  | unOpNot {S S' : LLBCSharp.EnvState} {o : LLBCSharp.Operand} {b : Bool} :
      EvalOpEnvNoShr m S o (.lit (.bool b)) S' →
      EvalRvalEnvNoShr m S (.unop .not o) (.lit (.bool !b)) S'
  | binOpAdd {S₀ S₁ S₂ : LLBCSharp.EnvState} {o₀ o₁ : LLBCSharp.Operand} {n₀ n₁ : Int} :
      EvalOpEnvNoShr m S₀ o₀ (.int n₀) S₁ → EvalOpEnvNoShr m S₁ o₁ (.int n₁) S₂ →
      EvalRvalEnvNoShr m S₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) S₂
  | binOpSub {S₀ S₁ S₂ : LLBCSharp.EnvState} {o₀ o₁ : LLBCSharp.Operand} {n₀ n₁ : Int} :
      EvalOpEnvNoShr m S₀ o₀ (.int n₀) S₁ → EvalOpEnvNoShr m S₁ o₁ (.int n₁) S₂ →
      EvalRvalEnvNoShr m S₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) S₂
  | binOpMul {S₀ S₁ S₂ : LLBCSharp.EnvState} {o₀ o₁ : LLBCSharp.Operand} {n₀ n₁ : Int} :
      EvalOpEnvNoShr m S₀ o₀ (.int n₀) S₁ → EvalOpEnvNoShr m S₁ o₁ (.int n₁) S₂ →
      EvalRvalEnvNoShr m S₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) S₂
  | binOpLe {S₀ S₁ S₂ : LLBCSharp.EnvState} {o₀ o₁ : LLBCSharp.Operand} {n₀ n₁ : Int} :
      EvalOpEnvNoShr m S₀ o₀ (.int n₀) S₁ → EvalOpEnvNoShr m S₁ o₁ (.int n₁) S₂ →
      EvalRvalEnvNoShr m S₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) S₂
  | binOpEq {S₀ S₁ S₂ : LLBCSharp.EnvState} {o₀ o₁ : LLBCSharp.Operand} {n₀ n₁ : Int} :
      EvalOpEnvNoShr m S₀ o₀ (.int n₀) S₁ → EvalOpEnvNoShr m S₁ o₁ (.int n₁) S₂ →
      EvalRvalEnvNoShr m S₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) S₂
  | unOpNegSym {S S' : LLBCSharp.EnvState} {o : LLBCSharp.Operand} {σ σ' : LLBCSharp.SymId} :
      m = .llbcPlus ∨ m = .llbcSharp →
      EvalOpEnvNoShr m S o (.sym σ .int) S' → S'.FreshSym σ' →
      EvalRvalEnvNoShr m S (.unop .neg o) (.sym σ' .int)
        (S'.stepTo S'.Ω (S'.ρ.set (LLBCSharp.symVar σ')
          (match S'.ρ.lookup? (LLBCSharp.symVar σ) with
          | some w => (HLLC.evalUnOp .neg w).getD (LLBCSharp.defaultHLLCVal .int)
          | none => LLBCSharp.defaultHLLCVal .int)))
  | unOpNotSym {S S' : LLBCSharp.EnvState} {o : LLBCSharp.Operand} {σ σ' : LLBCSharp.SymId} :
      m = .llbcPlus ∨ m = .llbcSharp →
      EvalOpEnvNoShr m S o (.sym σ .bool) S' → S'.FreshSym σ' →
      EvalRvalEnvNoShr m S (.unop .not o) (.sym σ' .bool)
        (S'.stepTo S'.Ω (S'.ρ.set (LLBCSharp.symVar σ')
          (match S'.ρ.lookup? (LLBCSharp.symVar σ) with
          | some w => (HLLC.evalUnOp .not w).getD (LLBCSharp.defaultHLLCVal .bool)
          | none => LLBCSharp.defaultHLLCVal .bool)))
  | binOpArithSym {S₀ S₁ S₂ : LLBCSharp.EnvState} {bop : LLBCSharp.BinOp}
      {o₀ o₁ : LLBCSharp.Operand} {v₀ v₁ : LLBCSharp.Val} {σ' : LLBCSharp.SymId}
      {hv₀? hv₁? : Option HLLC.Val} :
      m = .llbcPlus ∨ m = .llbcSharp →
      bop = .add ∨ bop = .sub ∨ bop = .mul →
      EvalOpEnvNoShr m S₀ o₀ v₀ S₁ → EvalOpEnvNoShr m S₁ o₁ v₁ S₂ →
      v₀.isIntOrSymInt = true → v₁.isIntOrSymInt = true →
      v₀.isConcrete = false ∨ v₁.isConcrete = false → S₂.FreshSym σ' →
      ∀ (hev₀ : LLBCSharp.EvalVal S₁.Ω S₁.ρ v₀ hv₀?)
        (hev₁ : LLBCSharp.EvalVal S₂.Ω S₂.ρ v₁ hv₁?),
      EvalRvalEnvNoShr m S₀ (.binop bop o₀ o₁) (.sym σ' .int)
        (S₂.stepTo S₂.Ω (S₂.ρ.set (LLBCSharp.symVar σ')
          (match hv₀?, hv₁?, hev₀, hev₁ with
          | some w₀, some w₁, _, _ =>
            (HLLC.evalBinOp (LLBCSharp.translateBinOp bop) w₀ w₁).getD (LLBCSharp.defaultHLLCVal .int)
          | _, _, _, _ => LLBCSharp.defaultHLLCVal .int)))
  | binOpCmpSym {S₀ S₁ S₂ : LLBCSharp.EnvState} {bop : LLBCSharp.BinOp}
      {o₀ o₁ : LLBCSharp.Operand} {v₀ v₁ : LLBCSharp.Val} {σ' : LLBCSharp.SymId}
      {hv₀? hv₁? : Option HLLC.Val} :
      m = .llbcPlus ∨ m = .llbcSharp →
      bop = .le ∨ bop = .eq →
      EvalOpEnvNoShr m S₀ o₀ v₀ S₁ → EvalOpEnvNoShr m S₁ o₁ v₁ S₂ →
      v₀.isIntOrSymInt = true → v₁.isIntOrSymInt = true →
      v₀.isConcrete = false ∨ v₁.isConcrete = false → S₂.FreshSym σ' →
      ∀ (hev₀ : LLBCSharp.EvalVal S₁.Ω S₁.ρ v₀ hv₀?)
        (hev₁ : LLBCSharp.EvalVal S₂.Ω S₂.ρ v₁ hv₁?),
      EvalRvalEnvNoShr m S₀ (.binop bop o₀ o₁) (.sym σ' .bool)
        (S₂.stepTo S₂.Ω (S₂.ρ.set (LLBCSharp.symVar σ')
          (match hv₀?, hv₁?, hev₀, hev₁ with
          | some w₀, some w₁, _, _ =>
            (HLLC.evalBinOp (LLBCSharp.translateBinOp bop) w₀ w₁).getD (LLBCSharp.defaultHLLCVal .bool)
          | _, _, _, _ => LLBCSharp.defaultHLLCVal .bool)))

theorem EvalRvalEnvNoShr.to_evalRvalEnv {m : LLBCSharp.SymMode} {S S' : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S rv v S') :
    LLBCSharp.EvalRvalEnv m S rv v S' := by
  cases h with
  | op h => exact .op h.to_evalOpEnv
  | mutBorrow hr hl hc hf hu hsz heq => exact .mutBorrow hr hl hc hf hu hsz heq
  | unOpNeg h => exact .unOpNeg h.to_evalOpEnv
  | unOpNot h => exact .unOpNot h.to_evalOpEnv
  | binOpAdd h₀ h₁ => exact .binOpAdd h₀.to_evalOpEnv h₁.to_evalOpEnv
  | binOpSub h₀ h₁ => exact .binOpSub h₀.to_evalOpEnv h₁.to_evalOpEnv
  | binOpMul h₀ h₁ => exact .binOpMul h₀.to_evalOpEnv h₁.to_evalOpEnv
  | binOpLe h₀ h₁ => exact .binOpLe h₀.to_evalOpEnv h₁.to_evalOpEnv
  | binOpEq h₀ h₁ => exact .binOpEq h₀.to_evalOpEnv h₁.to_evalOpEnv
  | unOpNegSym hm h hf => exact .unOpNegSym hm h.to_evalOpEnv hf
  | unOpNotSym hm h hf => exact .unOpNotSym hm h.to_evalOpEnv hf
  | binOpArithSym hm hb h₀ h₁ hi₀ hi₁ hc hf hev₀ hev₁ =>
    exact .binOpArithSym hm hb h₀.to_evalOpEnv h₁.to_evalOpEnv hi₀ hi₁ hc hf hev₀ hev₁
  | binOpCmpSym hm hb h₀ h₁ hi₀ hi₁ hc hf hev₀ hev₁ =>
    exact .binOpCmpSym hm hb h₀.to_evalOpEnv h₁.to_evalOpEnv hi₀ hi₁ hc hf hev₀ hev₁

theorem EvalRvalEnvNoShr.envStepRel_and_abs {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S₀ rv v S₁) :
    EnvStepRel S₀.Ω S₁.Ω ∧ S₁.Ω.abs = S₀.Ω.abs := by
  cases h with
  | op h => exact EvalOpEnv.envStepRel_and_abs h.to_evalOpEnv
  | mutBorrow hr hl _ _ hu hsz _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := stateUpdate_hole_env hnotAbs hl hu
    exact ⟨EnvStepRel.of_update_not_insideAbs hnotAbs hl hu (.mkLoanMut hsz), rfl⟩
  | unOpNeg h | unOpNot h => exact EvalOpEnv.envStepRel_and_abs h.to_evalOpEnv
  | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    exact EvalOpEnv.envStepRel_and_abs h.to_evalOpEnv
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    have r₀ := EvalOpEnv.envStepRel_and_abs h₀.to_evalOpEnv
    have r₁ := EvalOpEnv.envStepRel_and_abs h₁.to_evalOpEnv
    exact ⟨EnvStepRel.trans r₀.1 r₁.1, r₁.2.trans r₀.2⟩
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    have r₀ := EvalOpEnv.envStepRel_and_abs h₀.to_evalOpEnv
    have r₁ := EvalOpEnv.envStepRel_and_abs h₁.to_evalOpEnv
    exact ⟨EnvStepRel.trans r₀.1 r₁.1, r₁.2.trans r₀.2⟩

theorem EvalRvalEnvNoShr.envStepRel {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S₀ rv v S₁) :
    EnvStepRel S₀.Ω S₁.Ω :=
  h.envStepRel_and_abs.1

theorem EvalRvalEnvNoShr.containsSym_mono_rev {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S₀ rv v S₁)
    {σ : LLBCSharp.SymId} (h₁ : S₁.Ω.containsSym σ) : S₀.Ω.containsSym σ := by
  obtain ⟨hrel, habs⟩ := h.envStepRel_and_abs
  rcases h₁ with ⟨id, w, hw, hc⟩ | ⟨A, hA, hAs⟩
  · obtain ⟨w₀, hw₀, r₀⟩ := hrel id w hw
    exact Or.inl ⟨id, w₀, hw₀, r₀.containsSym_mono_rev hc⟩
  · rw [habs] at hA; exact Or.inr ⟨A, hA, hAs⟩

theorem EvalRvalEnvNoShr.lookup?_eq_of_ne_sym {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S₀ rv v S₁)
    {y : LLBC.Var} (hy : ∀ σ, y ≠ LLBCSharp.symVar σ) :
    S₁.ρ.lookup? y = S₀.ρ.lookup? y := by
  cases h with
  | op h | unOpNeg h | unOpNot h => exact EvalOpEnv.lookup?_eq_of_ne_sym h.to_evalOpEnv hy
  | mutBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact (EvalOpEnv.lookup?_eq_of_ne_sym h₁.to_evalOpEnv hy).trans
      (EvalOpEnv.lookup?_eq_of_ne_sym h₀.to_evalOpEnv hy)
  | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right_iff.mpr fun heq => absurd heq (hy _)]
    exact EvalOpEnv.lookup?_eq_of_ne_sym h.to_evalOpEnv hy
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right_iff.mpr fun heq => absurd heq (hy _)]
    exact (EvalOpEnv.lookup?_eq_of_ne_sym h₁.to_evalOpEnv hy).trans
      (EvalOpEnv.lookup?_eq_of_ne_sym h₀.to_evalOpEnv hy)

theorem EvalRvalEnvNoShr.lookup?_symVar_eq_of_containsSym {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvState} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : EvalRvalEnvNoShr m S₀ rv v S₁) {σ : LLBCSharp.SymId} (hc : S₁.Ω.containsSym σ) :
    S₁.ρ.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ) := by
  cases h with
  | op h | unOpNeg h | unOpNot h =>
    exact EvalOpEnv.lookup?_symVar_eq_of_containsSym h.to_evalOpEnv
      (EvalOpEnv.containsSym_mono_rev h.to_evalOpEnv hc)
  | mutBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    have hc₁ := EvalOpEnv.containsSym_mono_rev h₁.to_evalOpEnv hc
    have hc₀ := EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hc₁
    exact (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₁.to_evalOpEnv hc₁).trans
      (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀.to_evalOpEnv hc₀)
  | unOpNegSym _ h hfr | unOpNotSym _ h hfr =>
    dsimp only [LLBCSharp.EnvState.stepTo] at hc ⊢
    rw [LLBCSharp.HLLCEnv.lookup?_set]
    split
    · exfalso; rename_i heq; exact hfr (by rw [LLBCSharp.symVar_inj.mp heq] at hc; exact hc)
    · exact EvalOpEnv.lookup?_symVar_eq_of_containsSym h.to_evalOpEnv
        (EvalOpEnv.containsSym_mono_rev h.to_evalOpEnv hc)
  | binOpArithSym _ _ h₀ h₁ _ _ _ hfr _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ hfr _ _ =>
    dsimp only [LLBCSharp.EnvState.stepTo] at hc ⊢
    rw [LLBCSharp.HLLCEnv.lookup?_set]
    split
    · exfalso; rename_i heq; exact hfr (by rw [LLBCSharp.symVar_inj.mp heq] at hc; exact hc)
    · have hc₁ := EvalOpEnv.containsSym_mono_rev h₁.to_evalOpEnv hc
      have hc₀ := EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hc₁
      exact (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₁.to_evalOpEnv hc₁).trans
        (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀.to_evalOpEnv hc₀)

private theorem evalVal_lit_eq {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {l : LLBCSharp.Lit}
    {hv? : Option HLLC.Val} (h : LLBCSharp.EvalVal Ω ρ (.lit l) hv?) :
    hv? = some (.lit (toLLBCLit l)) := by
  cases h; simp only [show LLBCSharp.evalLit l = toLLBCLit l by cases l <;> rfl]

private theorem evalVal_sym_eq {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {σ : LLBCSharp.SymId}
    {τ : LLBCSharp.Ty} {hv? : Option HLLC.Val} (h : LLBCSharp.EvalVal Ω ρ (.sym σ τ) hv?) :
    hv? = ρ.lookup? (LLBCSharp.symVar σ) := by
  cases h; rfl

private theorem ownValFrac_isIntOrSymInt {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap}
    {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    (hi : v.isIntOrSymInt = true) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜f = FracMap.empty ∧ (∃ n : Int, v_llbc = .lit (.int n) ∧ hv = .lit (.int n)) ∧
        (∀ {Ω : LLBCSharp.State} {hv? : Option HLLC.Val},
          LLBCSharp.EvalVal Ω ρ v hv? → hv? = some hv)⌝ := by
  cases v with
  | lit l =>
    cases l with
    | int n =>
      unfold OwnValFrac; iintro ⟨%_, H⟩; dsimp only [OwnValLoanFrac]; icases H with ⟨%hvl, %hhv, %hf, _⟩; ipureintro
      refine ⟨hf, ⟨n, hvl, hhv⟩, fun hev => ?_⟩
      rw [evalVal_lit_eq hev, hhv]
    | _ => simp [LLBCSharp.Val.isIntOrSymInt] at hi
  | sym σ τ =>
    cases τ with
    | int =>
      unfold OwnValFrac; iintro ⟨%_, H⟩; dsimp only [OwnValLoanFrac]; icases H with ⟨%hρ, %hplain, _, %hf, _⟩; ipureintro
      rcases OwnPlainValTy.inv_int hplain with ⟨n, rfl, rfl⟩
      exact ⟨hf, ⟨n, rfl, rfl⟩, fun hev => by rw [evalVal_sym_eq hev, hρ]⟩
    | _ => simp [LLBCSharp.Val.isIntOrSymInt] at hi
  | _ => simp [LLBCSharp.Val.isIntOrSymInt] at hi

private theorem ownValFrac_sym_bool {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap}
    {σ : LLBCSharp.SymId} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.sym σ .bool) v_llbc hv ⊢
      ⌜f = FracMap.empty ∧ (∃ b : Bool, v_llbc = .lit (.bool b) ∧ hv = .lit (.bool b)) ∧
        ρ.lookup? (LLBCSharp.symVar σ) = some hv⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; dsimp only [OwnValLoanFrac]; icases H with ⟨%hρ, %hplain, _, %hf, _⟩; ipureintro
  rcases OwnPlainValTy.inv_bool hplain with ⟨b, rfl, rfl⟩
  exact ⟨hf, ⟨b, rfl, rfl⟩, hρ⟩

private theorem evalRval_binOp_concrete_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode}
    {S₀ S₁ S₂ : LLBCSharp.EnvState} {bop : LLBCSharp.BinOp} {o₀ o₁ : LLBCSharp.Operand}
    {n₀ n₁ : Int} {l_res : LLBCSharp.Lit} {vs_res : PL.PLVal}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_held : FracMap}
    {Ω_tr : LLBCSharp.State} {ρ_tr : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (h₀ : EvalOpEnvNoShr m S₀ o₀ (.int n₀) S₁)
    (h₁ : EvalOpEnvNoShr m S₁ o₁ (.int n₁) S₂)
    (hwf : S₀.RhoWF)
    (hstep_tr : EnvStepRel Ω_tr S₀.Ω)
    (hprog_tr : ∀ x, ρ_tr.lookup? (progVar x) = S₀.ρ.lookup? (progVar x))
    (hsym_tr : ∀ σ, S₀.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ))
    (henv : EnvMatchesBMap bMap env)
    (hlen_res : vs_res.length = (LLBCSharp.Val.lit l_res).sizeof)
    (hpl_res : PL.Iris.evalBinOp (PL.compileBinOp (LLBCSharp.translateBinOp bop)) n₀ n₁ = vs_res)
    (hhllc_res : HLLC.evalBinOp (LLBCSharp.translateBinOp bop) (.lit (.int n₀)) (.lit (.int n₁)) =
      some (.lit (toLLBCLit l_res)))
    (hconc_res : ⊢@{IProp GF} LLBC.Iris.HasValConcretizes (.lit (toLLBCLit l_res)) vs_res) :
    ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
         (hv : HLLC.Val) (f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜(∀ ℓ, S₀.Ω.containsLoan ℓ → L' ℓ = L ℓ) ∧
          v_llbc.sizeof = (LLBCSharp.Val.lit l_res).sizeof ∧ vs.length = (LLBCSharp.Val.lit l_res).sizeof ∧
          (∀ Ψ : HLLC.Iris.Post GF,
            HLLC.Iris.wpM E prog_hllc ((translateRval Ω_tr (.binop bop o₀ o₁)).substMany ρ_tr) Ψ =
              iprop(|={E}=> Ψ (.val hv)))⌝ -∗
        LLBC.Iris.HasValConcretizes v_llbc vs -∗
        (u_anon ↦anon v_llbc) -∗
        OwnValFrac L' S S₂.ρ f_res (.lit l_res) v_llbc hv -∗
        OwnIntermWith E prog_hllc L' S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext S₂.Ω S₂.ρ -∗
        Φ (.val vs)) -∗
      WP (toRuntimeRval env (ofSymbolicRval (.binop bop o₀ o₁))) @ s; E [{ Φ }] := by
  iintro Hst HΦ
  rw [show ofSymbolicRval (.binop bop o₀ o₁) =
    LLBC.Rval.binop (LLBCSharp.translateBinOp bop) (ofSymbolicOperand o₀) (ofSymbolicOperand o₁) from rfl]
  iapply Iris.twp.twp_fupd
  iapply twp_rval_binop_cps
  iapply (evalOpNoShr_sound hsub h₀ hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
  iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f₀ %fracsEnv₁ ⟨_, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst₁
  unfold OwnValFrac; icases Hvf₀ with ⟨%_, Hvf₀⟩; dsimp only [OwnValLoanFrac]; icases Hvf₀ with ⟨%hv₀_llbc, %hhv₀, %hf₀, _⟩
  subst hf₀; rw [show toLLBCLit (.int n₀) = .int n₀ from rfl] at hv₀_llbc hhv₀
  subst hv₀_llbc; subst hhv₀; dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
  iexists n₀; isplit; · ipureintro; rfl
  have hwf₁ := EvalOpEnv.preserves_rhoWF h₀.to_evalOpEnv hwf
  have hstep₁ := EnvStepRel.trans hstep_tr h₀.envStepRel
  have hprog₁ : ∀ x, ρ_tr.lookup? (progVar x) = S₁.ρ.lookup? (progVar x) := fun x =>
    (hprog_tr x).trans (EvalOpEnv.lookup?_eq_of_ne_sym h₀.to_evalOpEnv (fun σ => (symVar_ne_progVar σ x).symm)).symm
  have hsym₁ : ∀ σ, S₁.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ) :=
    fun σ hc => (hsym_tr σ (EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hc)).trans
      (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀.to_evalOpEnv
        (EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hc)).symm
  ihave Hst₁' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv₁ loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool f_held qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hst₁]
  · rw [FracMap.add_empty] at *; iexact Hst₁
  iapply (evalOpNoShr_sound hsub h₁ hwf₁ hstep₁ hprog₁ hsym₁ henv) $$ Hst₁'
  iintro %u₁ %v₁_llbc %vs₁ %hv₁ %f₁ %fracsEnv₂ ⟨_, _, %hev₁⟩ Hconc₁ _ Hvf₁ Hst₂
  unfold OwnValFrac; icases Hvf₁ with ⟨%_, Hvf₁⟩; dsimp only [OwnValLoanFrac]; icases Hvf₁ with ⟨%hv₁_llbc, %hhv₁, %hf₁, _⟩
  subst hf₁; rw [show toLLBCLit (.int n₁) = .int n₁ from rfl] at hv₁_llbc hhv₁
  subst hv₁_llbc; subst hhv₁; dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₁ with %hvs₁; subst hvs₁
  iexists n₁; isplit; · ipureintro; rfl
  rw [hpl_res]
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst₂
  imod (llbcInv_alloc_anon_copy hsub (v := .lit (toLLBCLit l_res)) (by cases l_res <;> rfl) (.scalar _))
    $$ Hinv with ⟨%u_anon, Ha⟩
  imodintro
  iapply HΦ $$ %L %u_anon %(.lit (toLLBCLit l_res)) %vs_res %(.lit (toLLBCLit l_res)) %FracMap.empty %fracsEnv₂ [] [] Ha [] Hst₂
  · ipureintro
    exact ⟨fun _ _ => rfl, rfl, hlen_res, fun Ψ => wp_substMany_translateRval_binop hev₀ hev₁ hhllc_res Ψ⟩
  · iapply hconc_res
  · iexists FracMap.empty; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩

theorem symVar_ne_tmpVar (σ : LLBCSharp.SymId) (idx : Nat) :
    LLBCSharp.symVar σ ≠ LLBCSharp.tmpVar idx := by
  intro h
  have h1 := congrArg String.toList h
  simp only [LLBCSharp.symVar, LLBCSharp.tmpVar, String.toList_append] at h1
  cases h1

private theorem OwnIntermWith.set_fresh_symVar {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {σ' : LLBCSharp.SymId} (hv_s : HLLC.Val)
    (hfr : Ω.FreshSym σ') :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext Ω (ρ.set (LLBCSharp.symVar σ') hv_s) := by
  have hno_get : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢ ⌜ρ.NoTmpVars⌝ := by
    unfold OwnIntermWith; iintro ⟨%hp, _⟩; ipureintro; exact hp.1
  iintro H0
  icases ((BI.and_intro .rfl hno_get).trans BI.persistent_and_sep_mp) $$ H0 with ⟨Hst, %hno⟩
  have hno' : (ρ.set (LLBCSharp.symVar σ') hv_s).NoTmpVars := fun idx => by
    rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right_iff.mpr fun h => absurd h (symVar_ne_tmpVar σ' idx).symm]
    exact hno idx
  have hsym' : ∀ σ, ¬ Ω.FreshSym σ →
      (ρ.set (LLBCSharp.symVar σ') hv_s).lookup? (symVar σ) = ρ.lookup? (symVar σ) := fun σ hnf => by
    rw [LLBCSharp.HLLCEnv.lookup?_set]
    split
    · rename_i heq; exfalso; exact hnf (by rw [LLBCSharp.symVar_inj.mp heq]; exact hfr)
    · rfl
  have hid' : ∀ id w, Ω id = some w → w.isBot = false →
      (ρ.set (LLBCSharp.symVar σ') hv_s).lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) :=
    fun id _ _ _ => by
      rw [LLBCSharp.HLLCEnv.lookup?_set]
      cases id
      · exact ite_eq_right_iff.mpr fun h => absurd h (symVar_ne_progVar σ' _).symm
      · exact ite_eq_right_iff.mpr fun h => absurd h (symVar_ne_anonVar σ' _).symm
  have hback' : ∀ A ∈ Ω.abs,
      (ρ.set (LLBCSharp.symVar σ') hv_s).lookup? (backVar A.absId) = ρ.lookup? (backVar A.absId) :=
    fun A _ => by
      rw [LLBCSharp.HLLCEnv.lookup?_set]
      exact ite_eq_right_iff.mpr fun h => absurd h (symVar_ne_backVar σ' _).symm
  iapply (OwnIntermWith.congr_env hno' hsym' hid' hback') $$ Hst

private theorem evalRval_binOpSym_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode}
    {S₀ S₁ S₂ : LLBCSharp.EnvState} {bop : LLBCSharp.BinOp} {o₀ o₁ : LLBCSharp.Operand}
    {v₀ v₁ : LLBCSharp.Val} {σ' : LLBCSharp.SymId} {τ_res : LLBCSharp.Ty}
    {hv₀? hv₁? : Option HLLC.Val}
    {hev₀ : LLBCSharp.EvalVal S₁.Ω S₁.ρ v₀ hv₀?}
    {hev₁ : LLBCSharp.EvalVal S₂.Ω S₂.ρ v₁ hv₁?}
    {mkLit : Int → Int → LLBCSharp.Lit} {vs_res : Int → Int → PL.PLVal}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_held : FracMap}
    {Ω_tr : LLBCSharp.State} {ρ_tr : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (h₀ : EvalOpEnvNoShr m S₀ o₀ v₀ S₁) (h₁ : EvalOpEnvNoShr m S₁ o₁ v₁ S₂)
    (hi₀ : v₀.isIntOrSymInt = true) (hi₁ : v₁.isIntOrSymInt = true)
    (hfr : S₂.FreshSym σ')
    (hwf : S₀.RhoWF)
    (hstep_tr : EnvStepRel Ω_tr S₀.Ω)
    (hprog_tr : ∀ x, ρ_tr.lookup? (progVar x) = S₀.ρ.lookup? (progVar x))
    (hsym_tr : ∀ σ, S₀.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ))
    (henv : EnvMatchesBMap bMap env)
    (hsz_lit : ∀ n₀ n₁, (LLBC.Val.lit (toLLBCLit (mkLit n₀ n₁))).sizeof = (LLBCSharp.Val.sym σ' τ_res).sizeof)
    (hlen_res : ∀ n₀ n₁, (vs_res n₀ n₁).length = (LLBCSharp.Val.sym σ' τ_res).sizeof)
    (hpl : ∀ n₀ n₁, PL.Iris.evalBinOp (PL.compileBinOp (LLBCSharp.translateBinOp bop)) n₀ n₁ = vs_res n₀ n₁)
    (hhllc : ∀ n₀ n₁, HLLC.evalBinOp (LLBCSharp.translateBinOp bop) (.lit (.int n₀)) (.lit (.int n₁)) =
      some (.lit (toLLBCLit (mkLit n₀ n₁))))
    (hplain : ∀ n₀ n₁, OwnPlainValTy τ_res (.lit (toLLBCLit (mkLit n₀ n₁))) (.lit (toLLBCLit (mkLit n₀ n₁))))
    (hconc : ∀ n₀ n₁, ⊢@{IProp GF} LLBC.Iris.HasValConcretizes (.lit (toLLBCLit (mkLit n₀ n₁))) (vs_res n₀ n₁))
    {S_out : LLBCSharp.EnvState}
    (hSout : S_out = S₂.stepTo S₂.Ω (S₂.ρ.set (LLBCSharp.symVar σ')
      (match hv₀?, hv₁?, hev₀, hev₁ with
      | some w₀, some w₁, _, _ =>
        (HLLC.evalBinOp (LLBCSharp.translateBinOp bop) w₀ w₁).getD (LLBCSharp.defaultHLLCVal τ_res)
      | _, _, _, _ => LLBCSharp.defaultHLLCVal τ_res))) :
    ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
         (hv : HLLC.Val) (f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜(∀ ℓ, S₀.Ω.containsLoan ℓ → L' ℓ = L ℓ) ∧
          v_llbc.sizeof = (LLBCSharp.Val.sym σ' τ_res).sizeof ∧ vs.length = (LLBCSharp.Val.sym σ' τ_res).sizeof ∧
          (∀ Ψ : HLLC.Iris.Post GF,
            HLLC.Iris.wpM E prog_hllc ((translateRval Ω_tr (.binop bop o₀ o₁)).substMany ρ_tr) Ψ =
              iprop(|={E}=> Ψ (.val hv)))⌝ -∗
        LLBC.Iris.HasValConcretizes v_llbc vs -∗
        (u_anon ↦anon v_llbc) -∗
        OwnValFrac L' S S_out.ρ f_res (.sym σ' τ_res) v_llbc hv -∗
        OwnIntermWith E prog_hllc L' S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext S_out.Ω S_out.ρ -∗
        Φ (.val vs)) -∗
      WP (toRuntimeRval env (ofSymbolicRval (.binop bop o₀ o₁))) @ s; E [{ Φ }] := by
  subst hSout
  dsimp only [LLBCSharp.EnvState.stepTo]
  iintro Hst HΦ
  rw [show ofSymbolicRval (.binop bop o₀ o₁) =
    LLBC.Rval.binop (LLBCSharp.translateBinOp bop) (ofSymbolicOperand o₀) (ofSymbolicOperand o₁) from rfl]
  iapply Iris.twp.twp_fupd
  iapply twp_rval_binop_cps
  iapply (evalOpNoShr_sound hsub h₀ hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
  iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f₀ %fracsEnv₁ ⟨_, _, %hev₀_hllc⟩ Hconc₀ _ Hvf₀ Hst₁
  icases ownValFrac_isIntOrSymInt hi₀ $$ Hvf₀ with ⟨%hf₀, ⟨%n₀, %hv₀l, %hhv₀⟩, %h_ev₀⟩
  subst hf₀; subst hv₀l; subst hhv₀
  dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
  iexists n₀; isplit; · ipureintro; rfl
  have hwf₁ := EvalOpEnv.preserves_rhoWF h₀.to_evalOpEnv hwf
  have hstep₁ := EnvStepRel.trans hstep_tr h₀.envStepRel
  have hprog₁ : ∀ x, ρ_tr.lookup? (progVar x) = S₁.ρ.lookup? (progVar x) := fun x =>
    (hprog_tr x).trans (EvalOpEnv.lookup?_eq_of_ne_sym h₀.to_evalOpEnv (fun σ => (symVar_ne_progVar σ x).symm)).symm
  have hsym₁ : ∀ σ, S₁.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ) :=
    fun σ hc => (hsym_tr σ (EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hc)).trans
      (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀.to_evalOpEnv
        (EvalOpEnv.containsSym_mono_rev h₀.to_evalOpEnv hc)).symm
  ihave Hst₁' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv₁ loanFracsEnv
      fracsAbsReq fracsAbsOut f_pool f_held qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hst₁]
  · rw [FracMap.add_empty] at *; iexact Hst₁
  iapply (evalOpNoShr_sound hsub h₁ hwf₁ hstep₁ hprog₁ hsym₁ henv) $$ Hst₁'
  iintro %u₁ %v₁_llbc %vs₁ %hv₁ %f₁ %fracsEnv₂ ⟨_, _, %hev₁_hllc⟩ Hconc₁ _ Hvf₁ Hst₂
  icases ownValFrac_isIntOrSymInt hi₁ $$ Hvf₁ with ⟨%hf₁, ⟨%n₁, %hv₁l, %hhv₁⟩, %h_ev₁⟩
  subst hf₁; subst hv₁l; subst hhv₁
  dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₁ with %hvs₁; subst hvs₁
  iexists n₁; isplit; · ipureintro; rfl
  rw [hpl n₀ n₁]
  have h_hv₀ : hv₀? = some (.lit (.int n₀)) := h_ev₀ hev₀
  have h_hv₁ : hv₁? = some (.lit (.int n₁)) := h_ev₁ hev₁
  revert hev₀; rw [h_hv₀]; intro hev₀
  revert hev₁; rw [h_hv₁]; intro hev₁
  dsimp only; rw [hhllc n₀ n₁]; dsimp only [Option.getD]
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst₂
  imod (llbcInv_alloc_anon_copy hsub (v := .lit (toLLBCLit (mkLit n₀ n₁)))
    (by cases mkLit n₀ n₁ <;> rfl) (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
  ihave Hst₂' := OwnIntermWith.set_fresh_symVar (.lit (toLLBCLit (mkLit n₀ n₁))) hfr $$ Hst₂
  imodintro
  iapply HΦ $$ %L %u_anon %(.lit (toLLBCLit (mkLit n₀ n₁))) %(vs_res n₀ n₁)
    %(.lit (toLLBCLit (mkLit n₀ n₁))) %FracMap.empty %fracsEnv₂ [] [] Ha [] Hst₂'
  · ipureintro
    exact ⟨fun _ _ => rfl, hsz_lit n₀ n₁, hlen_res n₀ n₁,
      fun Ψ => wp_substMany_translateRval_binop hev₀_hllc hev₁_hllc (hhllc n₀ n₁) Ψ⟩
  · iapply (hconc n₀ n₁)
  · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro
    refine ⟨?_, hplain n₀ n₁, hsz_lit n₀ n₁, rfl, rfl⟩
    rw [LLBCSharp.HLLCEnv.lookup?_set]; simp

theorem evalRvalNoShr_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvState} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    {fracsEnv : LLBCSharp.Ident → FracMap} {f_held : FracMap}
    {Ω_tr : LLBCSharp.State} {ρ_tr : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (heval : EvalRvalEnvNoShr m S₀ rv v S₁)
    (hwf : S₀.RhoWF)
    (hstep_tr : EnvStepRel Ω_tr S₀.Ω)
    (hprog_tr : ∀ x, ρ_tr.lookup? (progVar x) = S₀.ρ.lookup? (progVar x))
    (hsym_tr : ∀ σ, S₀.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ))
    (henv : EnvMatchesBMap bMap env)
    (hq_bor : ∀ ℓ q, qTargets ℓ = some q → S₀.Ω.containsBorrowShrRes ℓ)
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₀.Ω.containsLoan ℓ) :
    ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
         (hv : HLLC.Val) (f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜(∀ ℓ, S₀.Ω.containsLoan ℓ → L' ℓ = L ℓ) ∧
          v_llbc.sizeof = v.sizeof ∧ vs.length = v.sizeof ∧
          (∀ Ψ : HLLC.Iris.Post GF,
            HLLC.Iris.wpM E prog_hllc ((translateRval Ω_tr rv).substMany ρ_tr) Ψ =
              iprop(|={E}=> Ψ (.val hv)))⌝ -∗
        LLBC.Iris.HasValConcretizes v_llbc vs -∗
        (u_anon ↦anon v_llbc) -∗
        OwnValFrac L' S S₁.ρ f_res v v_llbc hv -∗
        OwnIntermWith E prog_hllc L' S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ -∗
        Φ (.val vs)) -∗
      WP (toRuntimeRval env (ofSymbolicRval rv)) @ s; E [{ Φ }] := by
  cases heval with
  | op h =>
    iintro Hst HΦ
    rw [show ofSymbolicRval (.op _) = LLBC.Rval.op (ofSymbolicOperand _) from rfl]
    iapply twp_rval_op_cps
    iapply (evalOpNoShr_sound hsub h hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u_anon %v_llbc %vs %hv %f_res %fracsEnv' ⟨%hsz, %hlen, %hev⟩ Hconc Ha Hvf Hst'
    iapply HΦ $$ [] Hconc Ha Hvf Hst'
    ipureintro
    exact ⟨fun _ _ => rfl, hsz, hlen, fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translateRval_op]; exact hev Ψ⟩
  | mutBorrow hr hl hc hfr hu hsz heq_ty =>
    rename_i p h u ℓ τ
    dsimp only [LLBCSharp.EnvState.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    have hnotShr_h := ResolvePlace.insideSharedValue_false_of_ne_imm hr (by decide)
    have hnotShr_vh : (holeToValHole h).insideSharedValue = false := by
      rw [holeToValHole_insideSharedValue]; exact hnotShr_h
    have hnotShr_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = false := by
      rw [toLLBCValHole_insideSharedValue]; exact hnotShr_vh
    have hm_props := canTakeMutBor_props hc
    obtain ⟨id, vh, v_root, v_root', h_eq, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hl hu
    have hr_root := (ResolvePlace.root_of_ne_imm hr (by decide)).symm.trans
      ((congrArg LLBCSharp.Hole.root h_eq).trans (LLBCSharp.Hole.root_append _ _))
    cases hr_root
    have hvh_eq : vh = holeToValHole h := by subst h_eq; exact (holeToValHole_append_id _ _).symm
    subst hvh_eq
    subst hΩ'
    have hu_nb_val : u.isBot = false := by cases u with | bot _ => cases hc | _ => rfl
    have hv_root_nb := val_isBot_false_of_lookup hv_lk hu_nb_val
    have hL_ext_fr : L_ext ℓ = none := by
      cases hLe : L_ext ℓ with
      | none => rfl
      | some ℓ_pl => exact False.elim (hfr (hL_ext_dom ℓ ℓ_pl hLe))
    iintro Hst HΦ
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst
    have hq_ℓ : qTargets ℓ = none := by
      cases hqt : qTargets ℓ with
      | none => rfl
      | some q =>
        exfalso; apply hfr
        rcases hq_bor ℓ q hqt with ⟨id₀, v₀, hg₀, hcb⟩ | ⟨A, hA, hcb⟩
        · exact Or.inl ⟨id₀, v₀, hg₀, valContainsLoan_of_containsBorrowShrRes ((valContainsBorrowShrRes_eq ℓ v₀).trans hcb)⟩
        · exact Or.inr ⟨A, hA, regionAbs_containsLoan_of_containsBorrowShrRes hcb⟩
    icases OwnIntermWith.fresh_none hfr hq_ℓ $$ Hst with ⟨Hst, %hnone⟩
    icases OwnIntermWith.focus_var_update_loanMap_wand hid hfr hnone.2.1 hL_ext_fr $$ Hst with ⟨Hx, Hclose⟩
    unfold OwnIdEntry OwnVarEntry pointsToVar
    icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
    have he_bi := henv.lookup hb
    have hρ_r := hρ_root hv_root_nb
    have hρ_tr_r := (hprog_tr p.rootVar).trans hρ_r
    ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
    obtain ⟨hu_val, hlu_hv, hev_place⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF)
      E prog_hllc hm_root hstep_tr hr (by decide) hid hl hm_props.2.2.2.1 hm_props.2.2.2.2 hρ_tr_r hρ_r hsym_tr
    rw [show ofSymbolicRval (.mutBorrow p) = LLBC.Rval.mutBorrow (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeRval_mutBorrow]
    iapply twp_place_proj_zero_fupd_cps
    iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hid he_bi) $$ Hinv Hpt Hv
    iintro %a #Hha Hpt Hv
    iexists a; isplit; · ipureintro; rfl
    icases OwnValLoanFrac.lookup_update_acc hv_lk hnotShr_vh $$ Hv with
      ⟨%u_llbc, %hu2, %f_u, %f_ctx, %fl_u, %fl_ctx, ⟨%hlu_llbc, %hlu_hv2, %hfrac, %hlfrac, _⟩, Hu, Hrestore⟩
    rw [hlu_hv] at hlu_hv2; cases hlu_hv2
    ihave %hfl_u := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hm_props.2.1 $$ Hu
    subst hfl_u; rw [FracMap.empty_add] at hlfrac; subst hlfrac
    ihave %hu_sz := OwnValLoanFrac.sizeof_eq $$ Hu
    have hu_sz_τ : u_llbc.sizeof = (ofSymbolicTy τ).sizeof := by
      rw [hu_sz, hsz, toLLBCTy_ofSymbolicTy]
    imod (LLBC.Iris.llbcInv_mutBorrow hsub hlu_llbc hu_sz_τ hnotShr_llbc) $$ Hinv [Hpt] with
      ⟨%ℓ_pl, %u_anon, %v_llbc', %hupd_llbc, Hpt', Ha, #Haddr, #Hvc⟩
    · iframe Hha Hpt
    let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
    have hL'_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
    have hL'_state : ∀ ℓ', S₀.Ω.containsLoan ℓ' → L' ℓ' = L ℓ' :=
      fun ℓ' hcon => hL'_ne ℓ' (fun heq => hfr (heq ▸ hcon))
    have hL'_root : ∀ ℓ', v_root.containsLoan ℓ' = true → L' ℓ' = L ℓ' :=
      fun ℓ' hcon => hL'_state ℓ' (Or.inl ⟨.var p.rootVar, v_root, hid, hcon⟩)
    have hL'_u : ∀ ℓ', u.containsLoan ℓ' = true → L' ℓ' = L ℓ' :=
      fun ℓ' hcon => hL'_root ℓ' (Val.containsLoan_of_lookup hv_lk hcon)
    ihave Hu' := OwnValLoanFrac.congr_loanMap (fun ℓ' hc => (hL'_u ℓ' hc).symm) $$ Hu
    ihave Hloan : OwnValLoanFrac L' S S₀.ρ FracMap.empty FracMap.empty (.loanMut ℓ τ)
        (.loanMut ℓ_pl (ofSymbolicTy τ)) hu_val $$ []
    · dsimp only [OwnValLoanFrac]; iexists (ofSymbolicTy τ)
      ipureintro; exact ⟨by simp [L'], toLLBCTy_ofSymbolicTy τ, rfl, rfl⟩
    icases Hrestore $$ %L' %S %S₀.ρ %(.loanMut ℓ τ) %(.loanMut ℓ_pl (ofSymbolicTy τ)) %hu_val
        %FracMap.empty %FracMap.empty %v_root' [] Hloan with
      ⟨%v_llbc2, %hv_root2, ⟨%hupd_llbc2, %hupd_hv2⟩, Hv'⟩
    · ipureintro
      exact ⟨hv_upd,
        fun ℓ' hc => hL'_root ℓ' hc,
        fun _ _ => rfl,
        fun _ _ => rfl⟩
    rw [hupd_llbc] at hupd_llbc2; cases hupd_llbc2
    rw [hllcValUpdate?_self hv_root _ hlu_hv] at hupd_hv2; cases hupd_hv2
    rw [FracMap.empty_add, FracMap.empty_add]
    ihave Hst' : OwnIntermWith (GF := GF) E prog_hllc L' S uMap bMap
        (fun id' => if id' == .var p.rootVar then f_ctx else fracsEnv id') loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held f_u) qTargets ls_pool L_ext S_ext
        (S₀.Ω.set (.var p.rootVar) v_root') S₀.ρ $$ [Hclose Hpt' Hv']
    · iapply Hclose
      · ipureintro
        refine ⟨hL'_ne,
          val_containsLoanShr_update_of_valHasNoLoanShr hm_props.2.1 rfl hv_lk hv_upd,
          val_findSharedLoan?_update_of_valHasNoLoanShr hm_props.2.1 rfl hnotShr_vh hv_lk hv_upd,
          fun ℓ' hne hc' => val_containsLoanMut_update_of_false hv_lk hv_upd
            (by simp [LLBCSharp.Val.containsLoanMut, beq_false_of_ne hne]) hc',
          by rw [hfrac, FracMap.add_assoc]⟩
      · iexists bi, v_llbc', hv_root
        isplit; · ipureintro; exact ⟨hb, fun _ => hρ_r⟩
        simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt' Hv'
    ihave Hvf_bm : OwnValFrac L' S S₀.ρ f_u (.borrowMut ℓ u) (.borrowMut ℓ_pl u_llbc) hu_val $$ [Hu']
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]
      iexists u_llbc; isplit; · ipureintro; simp [L']
      · iexact Hu'
    imodintro
    iapply HΦ $$ %L' %u_anon %(.borrowMut ℓ_pl u_llbc) %([PL.Cell.ptr a]) %hu_val %f_u
      %(fun id' => if id' == .var p.rootVar then f_ctx else fracsEnv id') [] Hvc Ha Hvf_bm Hst'
    ipureintro
    exact ⟨hL'_state, rfl, rfl, fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translateRval_mutBorrow]; exact hev_place Ψ⟩
  | unOpNeg h =>
    rename_i o n
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .neg _) = LLBC.Rval.unop .neg (ofSymbolicOperand _) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOpNoShr_sound hsub h hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_res %fracsEnv' ⟨_, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    unfold OwnValFrac
    icases Hvf₀ with ⟨%_, Hvf₀⟩; dsimp only [OwnValLoanFrac]; icases Hvf₀ with ⟨%hv_llbc, %hhv, %hf_res, _⟩
    subst hf_res
    rw [show toLLBCLit (.int n) = .int n from rfl] at hv_llbc hhv
    subst hv_llbc; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]
    icases Hconc₀ with %hvs₀; subst hvs₀
    iexists n; isplit; · ipureintro; rfl
    rw [evalUnOp_neg]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.int (-n))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    ihave Hst'' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held FracMap.empty) qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hst']
    · rw [FracMap.add_empty]; iexact Hst'
    imodintro
    iapply HΦ $$ %L %u_anon %(.lit (.int (-n))) %(PL.PLVal.int (-n))
      %(.lit (.int (-n))) %FracMap.empty %fracsEnv' [] [] Ha [] Hst''
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · iexists FracMap.empty; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | unOpNot h =>
    rename_i o b
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .not _) = LLBC.Rval.unop .not (ofSymbolicOperand _) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOpNoShr_sound hsub h hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_res %fracsEnv' ⟨_, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    unfold OwnValFrac
    icases Hvf₀ with ⟨%_, Hvf₀⟩; dsimp only [OwnValLoanFrac]; icases Hvf₀ with ⟨%hv_llbc, %hhv, %hf_res, _⟩
    subst hf_res
    rw [show toLLBCLit (.bool b) = .bool b from rfl] at hv_llbc hhv
    subst hv_llbc; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]
    icases Hconc₀ with %hvs₀; subst hvs₀
    iexists (if b then 1 else 0); isplit; · ipureintro; rfl
    rw [evalUnOp_not]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.bool (!b))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    ihave Hst'' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held FracMap.empty) qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hst']
    · rw [FracMap.add_empty]; iexact Hst'
    imodintro
    iapply HΦ $$ %L %u_anon %(.lit (.bool (!b))) %(PL.PLVal.int (if (!b) = true then 1 else 0))
      %(.lit (.bool (!b))) %FracMap.empty %fracsEnv' [] [] Ha [] Hst''
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · iexists FracMap.empty; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | binOpAdd h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound hsub h₀ h₁ hwf hstep_tr hprog_tr hsym_tr henv
      (l_res := .int (n₀ + n₁)) (vs_res := PL.PLVal.int (n₀ + n₁))
      rfl (evalBinOp_add n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpSub h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound hsub h₀ h₁ hwf hstep_tr hprog_tr hsym_tr henv
      (l_res := .int (n₀ - n₁)) (vs_res := PL.PLVal.int (n₀ - n₁))
      rfl (evalBinOp_sub n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpMul h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound hsub h₀ h₁ hwf hstep_tr hprog_tr hsym_tr henv
      (l_res := .int (n₀ * n₁)) (vs_res := PL.PLVal.int (n₀ * n₁))
      rfl (evalBinOp_mul n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpLe h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound hsub h₀ h₁ hwf hstep_tr hprog_tr hsym_tr henv
      (l_res := .bool (decide (n₀ ≤ n₁))) (vs_res := PL.PLVal.int (if decide (n₀ ≤ n₁) = true then 1 else 0))
      rfl (evalBinOp_le n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpEq h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound hsub h₀ h₁ hwf hstep_tr hprog_tr hsym_tr henv
      (l_res := .bool (decide (n₀ = n₁))) (vs_res := PL.PLVal.int (if decide (n₀ = n₁) = true then 1 else 0))
      rfl (evalBinOp_eq n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | unOpNegSym hm h hfr =>
    rename_i S' o σ σ'
    dsimp only [LLBCSharp.EnvState.stepTo]
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .neg o) = LLBC.Rval.unop .neg (ofSymbolicOperand o) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOpNoShr_sound hsub h hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_res %fracsEnv' ⟨_, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    icases ownValFrac_isIntOrSymInt rfl $$ Hvf₀ with ⟨%hf_res, ⟨%n, %hvl, %hhv⟩, %h_ev⟩
    subst hf_res; subst hvl; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
    iexists n; isplit; · ipureintro; rfl
    rw [evalUnOp_neg]
    have hρσ : S'.ρ.lookup? (symVar σ) = some (.lit (.int n)) :=
      h_ev (LLBCSharp.EvalVal.sym (Ω := S'.Ω) (ρ := S'.ρ) σ .int)
    rw [hρσ]
    dsimp only [HLLC.evalUnOp, Option.getD]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.int (-n))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    ihave Hst'' := OwnIntermWith.set_fresh_symVar (.lit (.int (-n))) hfr $$ Hst'
    imodintro
    iapply HΦ $$ %L %u_anon %(.lit (.int (-n))) %(PL.PLVal.int (-n))
      %(.lit (.int (-n))) %FracMap.empty %fracsEnv' [] [] Ha [] Hst''
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro
      refine ⟨?_, OwnPlainValTy.int (-n), rfl, rfl, rfl⟩
      rw [LLBCSharp.HLLCEnv.lookup?_set]; simp
  | unOpNotSym hm h hfr =>
    rename_i S' o σ σ'
    dsimp only [LLBCSharp.EnvState.stepTo]
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .not o) = LLBC.Rval.unop .not (ofSymbolicOperand o) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOpNoShr_sound hsub h hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_res %fracsEnv' ⟨_, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    icases ownValFrac_sym_bool $$ Hvf₀ with ⟨%hf_res, ⟨%b, %hvl, %hhv⟩, %hρσ⟩
    subst hf_res; subst hvl; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
    iexists (if b then 1 else 0); isplit; · ipureintro; rfl
    rw [evalUnOp_not, hρσ]
    dsimp only [HLLC.evalUnOp, Option.getD]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.bool (!b))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    ihave Hst'' := OwnIntermWith.set_fresh_symVar (.lit (.bool (!b))) hfr $$ Hst'
    imodintro
    iapply HΦ $$ %L %u_anon %(.lit (.bool (!b))) %(PL.PLVal.int (if (!b) = true then 1 else 0))
      %(.lit (.bool (!b))) %FracMap.empty %fracsEnv' [] [] Ha [] Hst''
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro
      refine ⟨?_, OwnPlainValTy.bool (!b), rfl, rfl, rfl⟩
      rw [LLBCSharp.HLLCEnv.lookup?_set]; simp
  | binOpArithSym _ hb h₀ h₁ hi₀ hi₁ _ hfr hev₀ hev₁ =>
    rcases hb with rfl | rfl | rfl
    · exact evalRval_binOpSym_sound (bop := .add) (hev₀ := hev₀) (hev₁ := hev₁) hsub h₀ h₁ hi₀ hi₁ hfr
        hwf hstep_tr hprog_tr hsym_tr henv (mkLit := fun n₀ n₁ => .int (n₀ + n₁))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (n₀ + n₁)) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun n₀ n₁ => evalBinOp_add n₀ n₁) (fun _ _ => rfl) (fun _ _ => .int _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl) rfl
    · exact evalRval_binOpSym_sound (bop := .sub) (hev₀ := hev₀) (hev₁ := hev₁) hsub h₀ h₁ hi₀ hi₁ hfr
        hwf hstep_tr hprog_tr hsym_tr henv (mkLit := fun n₀ n₁ => .int (n₀ - n₁))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (n₀ - n₁)) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun n₀ n₁ => evalBinOp_sub n₀ n₁) (fun _ _ => rfl) (fun _ _ => .int _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl) rfl
    · exact evalRval_binOpSym_sound (bop := .mul) (hev₀ := hev₀) (hev₁ := hev₁) hsub h₀ h₁ hi₀ hi₁ hfr
        hwf hstep_tr hprog_tr hsym_tr henv (mkLit := fun n₀ n₁ => .int (n₀ * n₁))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (n₀ * n₁)) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun n₀ n₁ => evalBinOp_mul n₀ n₁) (fun _ _ => rfl) (fun _ _ => .int _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl) rfl
  | binOpCmpSym _ hb h₀ h₁ hi₀ hi₁ _ hfr hev₀ hev₁ =>
    rcases hb with rfl | rfl
    · exact evalRval_binOpSym_sound (bop := .le) (hev₀ := hev₀) (hev₁ := hev₁) hsub h₀ h₁ hi₀ hi₁ hfr
        hwf hstep_tr hprog_tr hsym_tr henv (mkLit := fun n₀ n₁ => .bool (decide (n₀ ≤ n₁)))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (if decide (n₀ ≤ n₁) = true then 1 else 0))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun n₀ n₁ => evalBinOp_le n₀ n₁) (fun _ _ => rfl)
        (fun _ _ => .bool _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl) rfl
    · exact evalRval_binOpSym_sound (bop := .eq) (hev₀ := hev₀) (hev₁ := hev₁) hsub h₀ h₁ hi₀ hi₁ hfr
        hwf hstep_tr hprog_tr hsym_tr henv (mkLit := fun n₀ n₁ => .bool (decide (n₀ = n₁)))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (if decide (n₀ = n₁) = true then 1 else 0))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun n₀ n₁ => evalBinOp_eq n₀ n₁) (fun _ _ => rfl)
        (fun _ _ => .bool _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl) rfl

end EvalRvalSound

/-! ## Section 9: Primitive Statement Soundness (`ite`, `matchSum`, `assign`, `skip`, `output`) -/
section StmtSound

private theorem val_substSym_isBot {σ : LLBCSharp.SymId} {w : LLBCSharp.Val} (hw : w.isBot = false) :
    ∀ (v : LLBCSharp.Val), (LLBCSharp.Val.substSym σ w v).isBot = v.isBot
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _
  | .pair _ _ | .left _ _ | .right _ _ | .borrowMut _ _ | .loanShr _ _ => rfl
  | .sym σ' τ => by
    simp only [LLBCSharp.Val.substSym]; split
    · exact hw
    · rfl

private theorem val_substSym_containsLoanShr {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsLoanShr ℓ = false) (ℓ : LLBCSharp.Loan) :
    ∀ (v : LLBCSharp.Val), (LLBCSharp.Val.substSym σ w v).containsLoanShr ℓ = v.containsLoanShr ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .sym σ' τ => by
    simp only [LLBCSharp.Val.substSym]; split
    · exact hw ℓ
    · rfl
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoanShr]
    rw [val_substSym_containsLoanShr hw ℓ v₀, val_substSym_containsLoanShr hw ℓ v₁]
  | .left v _ | .right v _ | .borrowMut _ v => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoanShr]
    exact val_substSym_containsLoanShr hw ℓ v
  | .loanShr ℓ' v => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoanShr]
    rw [val_substSym_containsLoanShr hw ℓ v]

private theorem val_substSym_findSharedLoan? {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.findSharedLoan? ℓ = none) (ℓ : LLBCSharp.Loan) :
    ∀ (v : LLBCSharp.Val),
      (LLBCSharp.Val.substSym σ w v).findSharedLoan? ℓ =
        Option.map (LLBCSharp.Val.substSym σ w) (v.findSharedLoan? ℓ)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .sym σ' τ => by
    simp only [LLBCSharp.Val.substSym]; split
    · exact hw ℓ
    · rfl
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.findSharedLoan?]
    rw [val_substSym_findSharedLoan? hw ℓ v₀, val_substSym_findSharedLoan? hw ℓ v₁]
    cases v₀.findSharedLoan? ℓ <;> cases v₁.findSharedLoan? ℓ <;> rfl
  | .left v _ | .right v _ | .borrowMut _ v => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.findSharedLoan?]
    exact val_substSym_findSharedLoan? hw ℓ v
  | .loanShr ℓ' v => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.findSharedLoan?]
    split
    · rfl
    · exact val_substSym_findSharedLoan? hw ℓ v

private theorem list_findSome?_option_map {α β γ : Type} (l : List α)
    (f : α → Option β) (g : β → γ) :
    l.findSome? (fun a => (f a).map g) = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases f a with
    | none => exact ih
    | some b => rfl

private theorem state_findSharedLoanVal?_substSym (Ω : LLBCSharp.State)
    {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.findSharedLoan? ℓ = none) (ℓ : LLBCSharp.Loan) :
    (Ω.substSym σ w).findSharedLoanVal? ℓ =
      Option.map (LLBCSharp.Val.substSym σ w) (Ω.findSharedLoanVal? ℓ) := by
  have hirr : ∀ a : LLBCSharp.Ident × LLBCSharp.Val, ¬ compare a.1 a.1 = .lt := by
    intro a h; rw [Std.ReflCmp.compare_self (cmp := compare)] at h; cases h
  have htrans : ∀ a b c : LLBCSharp.Ident × LLBCSharp.Val,
      compare a.1 b.1 = .lt → compare b.1 c.1 = .lt → compare a.1 c.1 = .lt :=
    fun a b c hab hbc => Std.TransCmp.lt_trans hab hbc
  have hlist :
      Iris.Std.FiniteMap.toList (Ω.substSym σ w).env =
      (Iris.Std.FiniteMap.toList Ω.env).map (fun p => (p.1, LLBCSharp.Val.substSym σ w p.2)) := by
    apply list_eq_of_pairwise_of_iff_mem hirr htrans
    · exact Std.ExtTreeMap.ordered_keys_toList
    · exact Std.ExtTreeMap.ordered_keys_toList.map _ (fun _ _ h => h)
    · intro ⟨id, u'⟩
      change (id, u') ∈ (Ω.substSym σ w).env.toList ↔ (id, u') ∈ Ω.env.toList.map _
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_map]
      change (Ω.substSym σ w).get? id = some u' ↔
        ∃ p ∈ Ω.env.toList, (p.1, LLBCSharp.Val.substSym σ w p.2) = (id, u')
      rw [LLBCSharp.State.substSym_apply]
      constructor
      · intro hm
        cases hget : Ω id with
        | none => change Option.map _ (Ω id) = some u' at hm; rw [hget] at hm; cases hm
        | some u =>
          change Option.map _ (Ω id) = some u' at hm; rw [hget] at hm; cases hm
          exact ⟨(id, u), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl⟩
      · rintro ⟨⟨id', u⟩, hm, heq⟩
        cases heq
        have hget : Ω id' = some u := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        change Option.map _ (Ω id') = some (LLBCSharp.Val.substSym σ w u)
        rw [hget]; rfl
  have h1 :
      List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ)
        (Iris.Std.FiniteMap.toList (Ω.substSym σ w).env) =
      Option.map (LLBCSharp.Val.substSym σ w)
        (List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ)
          (Iris.Std.FiniteMap.toList Ω.env)) := by
    rw [hlist, List.findSome?_map, ← list_findSome?_option_map]
    congr 1; funext p; exact val_substSym_findSharedLoan? hw ℓ p.2
  have h2 :
      List.findSome? (fun A : LLBCSharp.RegionAbs => List.findSome? (LLBCSharp.Val.findSharedLoan? ℓ) A.vals)
        (Ω.substSym σ w).abs =
      Option.map (LLBCSharp.Val.substSym σ w)
        (List.findSome? (fun A : LLBCSharp.RegionAbs => List.findSome? (LLBCSharp.Val.findSharedLoan? ℓ) A.vals)
          Ω.abs) := by
    change List.findSome? (fun A : LLBCSharp.RegionAbs => List.findSome? (LLBCSharp.Val.findSharedLoan? ℓ) A.vals)
        (List.map (LLBCSharp.RegionAbs.substSym σ w) Ω.abs) = _
    rw [List.findSome?_map, ← list_findSome?_option_map]
    congr 1; funext A
    simp only [Function.comp_def, LLBCSharp.RegionAbs.substSym, List.findSome?_map]
    rw [← list_findSome?_option_map]
    congr 1; funext v; exact val_substSym_findSharedLoan? hw ℓ v
  unfold LLBCSharp.State.findSharedLoanVal?
  dsimp only []
  rw [h1, h2]
  cases List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ)
    (Iris.Std.FiniteMap.toList Ω.env) <;> rfl

/-- Every occurrence of `.sym σ τ'` in value `v` has type `τ`. -/
def ValHasSymTy (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (v : LLBCSharp.Val) : Prop :=
  ∀ τ', (σ, τ') ∈ valAllSymTys v → τ' = τ

/-- Every occurrence of `.sym σ τ'` in state `Ω` (`env` or `abs`) has type `τ`. -/
def StateHasSymTy (Ω : LLBCSharp.State) (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) : Prop :=
  (∀ id v, Ω.get? id = some v → ValHasSymTy σ τ v) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, ValHasSymTy σ τ v)

private theorem val_substSym_valHasNoBorrowMutAndLoans {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : valHasNoBorrowMutAndLoans w = true) :
    ∀ (v : LLBCSharp.Val),
      valHasNoBorrowMutAndLoans (LLBCSharp.Val.substSym σ w v) = valHasNoBorrowMutAndLoans v
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .sym σ' τ => by
    simp only [LLBCSharp.Val.substSym]; split
    · exact hw
    · rfl
  | .left v _ | .right v _ => by
    simp only [LLBCSharp.Val.substSym, valHasNoBorrowMutAndLoans]
    exact val_substSym_valHasNoBorrowMutAndLoans hw v
  | .borrowMut _ _ | .loanShr _ _ => rfl
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.substSym, valHasNoBorrowMutAndLoans]
    rw [val_substSym_valHasNoBorrowMutAndLoans hw v₀, val_substSym_valHasNoBorrowMutAndLoans hw v₁]

private theorem val_substSym_activeLoanMutTys {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : activeLoanMutTys w = []) :
    ∀ (v : LLBCSharp.Val), activeLoanMutTys (LLBCSharp.Val.substSym σ w v) = activeLoanMutTys v
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .sym σ' τ => by
    simp only [LLBCSharp.Val.substSym]; split
    · exact hw
    · rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => by
    simp only [LLBCSharp.Val.substSym, activeLoanMutTys]
    exact val_substSym_activeLoanMutTys hw v
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.substSym, activeLoanMutTys]
    rw [val_substSym_activeLoanMutTys hw v₀, val_substSym_activeLoanMutTys hw v₁]

private theorem val_substSym_ty_of_hasSymTy {σ : LLBCSharp.SymId} {w : LLBCSharp.Val} {τ : LLBCSharp.Ty}
    (hw : w.ty = τ) : ∀ {v : LLBCSharp.Val}, ValHasSymTy σ τ v →
      (LLBCSharp.Val.substSym σ w v).ty = v.ty
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .ignored _, _ => rfl
  | .sym σ' τ', hv => by
    simp only [LLBCSharp.Val.substSym]; split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hty := hv τ' (by simp [valAllSymTys, h.1])
      rw [hw, hty]; rfl
    · rfl
  | .left v τ₁, hv => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.ty]
    rw [val_substSym_ty_of_hasSymTy hw (v := v) fun τ' hm => hv τ' (by simpa [valAllSymTys] using hm)]
  | .right v τ₀, hv => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.ty]
    rw [val_substSym_ty_of_hasSymTy hw (v := v) fun τ' hm => hv τ' (by simpa [valAllSymTys] using hm)]
  | .borrowMut ℓ v, hv => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.ty]
    rw [val_substSym_ty_of_hasSymTy hw (v := v) fun τ' hm => hv τ' (by simpa [valAllSymTys] using hm)]
  | .loanShr ℓ v, hv => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.ty]
    exact val_substSym_ty_of_hasSymTy hw (v := v) fun τ' hm => hv τ' (by simpa [valAllSymTys] using hm)
  | .pair v₀ v₁, hv => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.ty]
    rw [val_substSym_ty_of_hasSymTy hw (v := v₀) fun τ' hm => hv τ' (by simp [valAllSymTys, hm]),
      val_substSym_ty_of_hasSymTy hw (v := v₁) fun τ' hm => hv τ' (by simp [valAllSymTys, hm])]

private theorem val_substSym_activeBorrowMutTys {σ : LLBCSharp.SymId} {w : LLBCSharp.Val} {τ : LLBCSharp.Ty}
    (hw_nil : activeBorrowMutTys w = []) (hw_ty : w.ty = τ) :
    ∀ {v : LLBCSharp.Val}, ValHasSymTy σ τ v →
      activeBorrowMutTys (LLBCSharp.Val.substSym σ w v) = activeBorrowMutTys v
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .ignored _, _ => rfl
  | .sym σ' τ', _ => by
    simp only [LLBCSharp.Val.substSym]; split
    · exact hw_nil
    · rfl
  | .left v _, hv | .right v _, hv | .loanShr _ v, hv => by
    simp only [LLBCSharp.Val.substSym, activeBorrowMutTys]
    exact val_substSym_activeBorrowMutTys hw_nil hw_ty (v := v) fun τ' hm => hv τ' (by simpa [valAllSymTys] using hm)
  | .borrowMut ℓ v, hv => by
    simp only [LLBCSharp.Val.substSym, activeBorrowMutTys]
    rw [val_substSym_ty_of_hasSymTy hw_ty (v := v) fun τ' hm => hv τ' (by simpa [valAllSymTys] using hm)]
  | .pair v₀ v₁, hv => by
    simp only [LLBCSharp.Val.substSym, activeBorrowMutTys]
    rw [val_substSym_activeBorrowMutTys hw_nil hw_ty (v := v₀) fun τ' hm => hv τ' (by simp [valAllSymTys, hm]),
      val_substSym_activeBorrowMutTys hw_nil hw_ty (v := v₁) fun τ' hm => hv τ' (by simp [valAllSymTys, hm])]

private theorem val_substSym_containsBorrowShrRes {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (ℓ : LLBCSharp.Loan) :
    ∀ (v : LLBCSharp.Val),
      (LLBCSharp.Val.substSym σ w v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .sym σ' _ => by
    simp only [LLBCSharp.Val.substSym]; split
    · exact hw ℓ
    · rfl
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsBorrowShrRes]
    exact val_substSym_containsBorrowShrRes hw ℓ v
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsBorrowShrRes]
    rw [val_substSym_containsBorrowShrRes hw ℓ v₀, val_substSym_containsBorrowShrRes hw ℓ v₁]

private theorem state_env_toList_substSym (Ω : LLBCSharp.State) (σ : LLBCSharp.SymId) (w : LLBCSharp.Val) :
    Iris.Std.FiniteMap.toList (Ω.substSym σ w).env =
      (Iris.Std.FiniteMap.toList Ω.env).map (fun p => (p.1, LLBCSharp.Val.substSym σ w p.2)) := by
  have hirr : ∀ a : LLBCSharp.Ident × LLBCSharp.Val, ¬ compare a.1 a.1 = .lt := by
    intro a h; rw [Std.ReflCmp.compare_self (cmp := compare)] at h; cases h
  have htrans : ∀ a b c : LLBCSharp.Ident × LLBCSharp.Val,
      compare a.1 b.1 = .lt → compare b.1 c.1 = .lt → compare a.1 c.1 = .lt :=
    fun a b c hab hbc => Std.TransCmp.lt_trans hab hbc
  apply list_eq_of_pairwise_of_iff_mem hirr htrans
  · exact Std.ExtTreeMap.ordered_keys_toList
  · exact Std.ExtTreeMap.ordered_keys_toList.map _ (fun _ _ h => h)
  · intro ⟨id, u'⟩
    change (id, u') ∈ (Ω.substSym σ w).env.toList ↔ (id, u') ∈ Ω.env.toList.map _
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_map]
    change (Ω.substSym σ w).get? id = some u' ↔
      ∃ p ∈ Ω.env.toList, (p.1, LLBCSharp.Val.substSym σ w p.2) = (id, u')
    rw [LLBCSharp.State.substSym_apply]
    constructor
    · intro hm
      cases hget : Ω id with
      | none => change Option.map _ (Ω id) = some u' at hm; rw [hget] at hm; cases hm
      | some u =>
        change Option.map _ (Ω id) = some u' at hm; rw [hget] at hm; cases hm
        exact ⟨(id, u), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl⟩
    · rintro ⟨⟨id', u⟩, hm, heq⟩
      cases heq
      have hget : Ω id' = some u := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
      change Option.map _ (Ω id') = some (LLBCSharp.Val.substSym σ w u)
      rw [hget]; rfl

private theorem foldEnvFrac_substSym (Ω : LLBCSharp.State) (σ : LLBCSharp.SymId) (w : LLBCSharp.Val)
    (fracs : LLBCSharp.Ident → FracMap) :
    foldEnvFrac (Ω.substSym σ w).env fracs = foldEnvFrac Ω.env fracs := by
  simp only [foldEnvFrac, state_env_toList_substSym]
  induction Iris.Std.FiniteMap.toList Ω.env with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.foldr_cons, ih]

private theorem foldAbsFrac_substSym (abs : List LLBCSharp.RegionAbs) (σ : LLBCSharp.SymId) (w : LLBCSharp.Val)
    (fracs : AbsId → FracMap) :
    foldAbsFrac (abs.map (LLBCSharp.RegionAbs.substSym σ w)) fracs = foldAbsFrac abs fracs := by
  induction abs with
  | nil => rfl
  | cons A l ih =>
    simp only [foldAbsFrac, List.map_cons, List.foldr_cons, LLBCSharp.RegionAbs.substSym] at ih ⊢
    rw [ih]

private theorem state_containsLoanShr_substSym (Ω : LLBCSharp.State) {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsLoanShr ℓ = false) (ℓ : LLBCSharp.Loan) :
    (Ω.substSym σ w).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ := by
  have habs : (Ω.substSym σ w).abs = Ω.abs.map (LLBCSharp.RegionAbs.substSym σ w) := rfl
  unfold LLBCSharp.State.containsLoanShr
  rw [habs]
  simp only [LLBCSharp.State.substSym_apply, List.mem_map]
  constructor
  · rintro (⟨id, u', hm, hc⟩ | ⟨A', ⟨A, hA, rfl⟩, hc⟩)
    · cases hget : Ω id with
      | none => change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
      | some u =>
        change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
        left; exact ⟨id, u, hget, (val_substSym_containsLoanShr hw ℓ u).symm.trans hc⟩
    · right; refine ⟨A, hA, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsLoanShr hw ℓ] using hc
  · rintro (⟨id, u, hget, hc⟩ | ⟨A, hA, hc⟩)
    · left; refine ⟨id, LLBCSharp.Val.substSym σ w u, ?_, ?_⟩
      · change Option.map _ (Ω.get? id) = _; rw [hget]; rfl
      · rw [val_substSym_containsLoanShr hw ℓ u]; exact hc
    · right; refine ⟨LLBCSharp.RegionAbs.substSym σ w A, ⟨A, hA, rfl⟩, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsLoanShr hw ℓ] using hc

private theorem containsSym_of_findSharedLoan? {ℓ : LLBCSharp.Loan} :
    ∀ {v w : LLBCSharp.Val}, v.findSharedLoan? ℓ = some w →
      ∀ σ, w.containsSym σ = true → v.containsSym σ = true
  | .lit _, _, h => by cases h
  | .rawPtr _ _ _, _, h => by cases h
  | .bot _, _, h => by cases h
  | .loanMut _ _, _, h => by cases h
  | .borrowShr _ _, _, h => by cases h
  | .borrowRes _ _, _, h => by cases h
  | .sym _ _, _, h => by cases h
  | .ignored _, _, h => by cases h
  | .left v _, w, h => by
    simp only [LLBCSharp.Val.findSharedLoan?] at h
    intro σ hc; exact containsSym_of_findSharedLoan? h σ hc
  | .right v _, w, h => by
    simp only [LLBCSharp.Val.findSharedLoan?] at h
    intro σ hc; exact containsSym_of_findSharedLoan? h σ hc
  | .borrowMut _ v, w, h => by
    simp only [LLBCSharp.Val.findSharedLoan?] at h
    intro σ hc; exact containsSym_of_findSharedLoan? h σ hc
  | .pair v₀ v₁, w, h => by
    simp only [LLBCSharp.Val.findSharedLoan?] at h
    intro σ hc
    cases h0 : v₀.findSharedLoan? ℓ with
    | some u =>
      have : some u = some w := by simpa [h0] using h
      cases this
      simp [LLBCSharp.Val.containsSym, containsSym_of_findSharedLoan? h0 σ hc]
    | none =>
      have h1 : v₁.findSharedLoan? ℓ = some w := by simpa [h0] using h
      simp [LLBCSharp.Val.containsSym, containsSym_of_findSharedLoan? h1 σ hc]
  | .loanShr ℓ' v, w, h => by
    simp only [LLBCSharp.Val.findSharedLoan?] at h
    intro σ hc
    split at h
    · cases h; simp [LLBCSharp.Val.containsSym, hc]
    · simp [LLBCSharp.Val.containsSym, containsSym_of_findSharedLoan? h σ hc]

private theorem list_mem_of_findSome?_eq_some {α β : Type} {f : α → Option β} {b : β} :
    ∀ {l : List α}, l.findSome? f = some b → ∃ a ∈ l, f a = some b
  | [], h => by simp at h
  | a :: l, h => by
    simp only [List.findSome?_cons] at h
    cases ha : f a with
    | some b' =>
      rw [ha] at h; cases h
      exact ⟨a, List.mem_cons_self, ha⟩
    | none =>
      rw [ha] at h
      rcases list_mem_of_findSome?_eq_some h with ⟨x, hx, hfx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

private theorem state_freshSym_of_findSharedLoanVal? {Ω : LLBCSharp.State} {ℓ : LLBCSharp.Loan}
    {w : LLBCSharp.Val} (hfind : Ω.findSharedLoanVal? ℓ = some w) :
    ∀ σ, w.containsSym σ = true → ¬ Ω.FreshSym σ := by
  intro σ hc hfr
  unfold LLBCSharp.State.findSharedLoanVal? at hfind
  dsimp only [] at hfind
  cases henv : List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ)
      (Iris.Std.FiniteMap.toList Ω.env) with
  | some w' =>
    have : some w' = some w := by simpa [henv] using hfind
    cases this
    rcases list_mem_of_findSome?_eq_some henv with ⟨⟨id, v⟩, hm, hf⟩
    have hget : Ω id = some v := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
    exact hfr (Or.inl ⟨id, v, hget, containsSym_of_findSharedLoan? hf σ hc⟩)
  | none =>
    have habs : List.findSome? (fun A : LLBCSharp.RegionAbs => List.findSome? (LLBCSharp.Val.findSharedLoan? ℓ) A.vals)
        Ω.abs = some w := by simpa [henv] using hfind
    rcases list_mem_of_findSome?_eq_some habs with ⟨A, hA, hfA⟩
    rcases list_mem_of_findSome?_eq_some hfA with ⟨v, hv, hf⟩
    have hAc : A.containsSym σ = true := List.any_eq_true.mpr ⟨v, hv, containsSym_of_findSharedLoan? hf σ hc⟩
    exact hfr (Or.inr ⟨A, hA, hAc⟩)

private theorem evalVal_substSym {Ω : LLBCSharp.State} {ρ ρ' : LLBCSharp.HLLCEnv}
    {σ : LLBCSharp.SymId} {w : LLBCSharp.Val} {hv_σ : HLLC.Val}
    (hw_sh : ∀ ℓ, w.findSharedLoan? ℓ = none)
    (hρ_σ : ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ)
    (hw_eval : LLBCSharp.EvalVal (Ω.substSym σ w) ρ' w (some hv_σ))
    (hρ_agree : ∀ σ', ¬ Ω.FreshSym σ' → ρ'.lookup? (LLBCSharp.symVar σ') = ρ.lookup? (LLBCSharp.symVar σ'))
    {u : LLBCSharp.Val} {hv? : Option HLLC.Val}
    (heval : LLBCSharp.EvalVal Ω ρ u hv?) :
    (∀ σ', u.containsSym σ' = true → ¬ Ω.FreshSym σ') →
    ∀ hv, hv? = some hv → LLBCSharp.EvalVal (Ω.substSym σ w) ρ' (LLBCSharp.Val.substSym σ w u) (some hv) := by
  induction heval with
  | lit l => intro _ hv hs; cases hs; exact .lit l
  | rawPtr bi off τ => intro _ hv hs; cases hs; exact .rawPtr bi off τ
  | bot _ | loanMut _ _ | ignored _ => intro _ hv hs; cases hs
  | sym σ' τ' =>
    intro hu hv hs
    simp only [LLBCSharp.Val.substSym]; split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have h1 : some hv = ρ.lookup? (LLBCSharp.symVar σ) := hs.symm.trans (by rw [h.1])
      rw [hρ_σ] at h1; cases h1
      exact hw_eval
    next h =>
      have hfr := hu σ' (by simp [LLBCSharp.Val.containsSym])
      have hlu : ρ'.lookup? (LLBCSharp.symVar σ') = some hv := (hρ_agree σ' hfr).trans hs
      simpa [hlu] using (LLBCSharp.EvalVal.sym (Ω := Ω.substSym σ w) (ρ := ρ') σ' τ')
  | pair _ _ ih₀ ih₁ =>
    intro hu hv hs
    dsimp only [LLBCSharp.pairHLLCOpt] at hs
    split at hs
    · cases hs
      exact .pair (ih₀ (fun σ' hc => hu σ' (by simp [LLBCSharp.Val.containsSym, hc])) _ rfl)
        (ih₁ (fun σ' hc => hu σ' (by simp [LLBCSharp.Val.containsSym, hc])) _ rfl)
    · cases hs
  | left τ _ ih =>
    intro hu hv hs
    rcases Option.map_eq_some_iff.mp hs with ⟨hv₀, h0, rfl⟩
    exact .left τ (ih hu _ h0)
  | right τ _ ih =>
    intro hu hv hs
    rcases Option.map_eq_some_iff.mp hs with ⟨hv₁, h0, rfl⟩
    exact .right τ (ih hu _ h0)
  | borrowMut ℓ _ ih => intro hu hv hs; exact .borrowMut ℓ (ih hu hv hs)
  | loanShr ℓ _ ih => intro hu hv hs; exact .loanShr ℓ (ih hu hv hs)
  | borrowShr τ hfind _ ih =>
    intro _ hv hs
    refine .borrowShr τ ?_ (ih (fun σ' hc => state_freshSym_of_findSharedLoanVal? hfind σ' hc) hv hs)
    rw [state_findSharedLoanVal?_substSym Ω hw_sh _ , hfind]; rfl
  | borrowRes τ hfind _ ih =>
    intro _ hv hs
    refine .borrowRes τ ?_ (ih (fun σ' hc => state_freshSym_of_findSharedLoanVal? hfind σ' hc) hv hs)
    rw [state_findSharedLoanVal?_substSym Ω hw_sh _ , hfind]; rfl

private theorem val_substSym_containsLoanMut {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsLoanMut ℓ = false) (ℓ : LLBCSharp.Loan) :
    ∀ (v : LLBCSharp.Val), (LLBCSharp.Val.substSym σ w v).containsLoanMut ℓ = v.containsLoanMut ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .sym _ _ => by simp only [LLBCSharp.Val.substSym]; split <;> first | exact hw ℓ | rfl
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoanMut,
      val_substSym_containsLoanMut hw ℓ v₀, val_substSym_containsLoanMut hw ℓ v₁]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoanMut]
    exact val_substSym_containsLoanMut hw ℓ v

private theorem val_substSym_containsLoan {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsLoan ℓ = false) (ℓ : LLBCSharp.Loan) :
    ∀ (v : LLBCSharp.Val), (LLBCSharp.Val.substSym σ w v).containsLoan ℓ = v.containsLoan ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => rfl
  | .sym _ _ => by simp only [LLBCSharp.Val.substSym]; split <;> first | exact hw ℓ | rfl
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoan,
      val_substSym_containsLoan hw ℓ v₀, val_substSym_containsLoan hw ℓ v₁]
  | .left v _ | .right v _ => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoan]
    exact val_substSym_containsLoan hw ℓ v
  | .borrowMut _ v | .loanShr _ v => by
    simp only [LLBCSharp.Val.substSym, LLBCSharp.Val.containsLoan, val_substSym_containsLoan hw ℓ v]

private theorem state_containsLoanMut_substSym (Ω : LLBCSharp.State) {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsLoanMut ℓ = false) (ℓ : LLBCSharp.Loan) :
    (Ω.substSym σ w).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  have habs : (Ω.substSym σ w).abs = Ω.abs.map (LLBCSharp.RegionAbs.substSym σ w) := rfl
  unfold LLBCSharp.State.containsLoanMut
  rw [habs]; simp only [LLBCSharp.State.substSym_apply, List.mem_map]
  constructor
  · rintro (⟨id, u', hm, hc⟩ | ⟨A', ⟨A, hA, rfl⟩, hc⟩)
    · cases hget : Ω id with
      | none => change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
      | some u =>
        change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
        left; exact ⟨id, u, hget, (val_substSym_containsLoanMut hw ℓ u).symm.trans hc⟩
    · right; refine ⟨A, hA, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsLoanMut hw ℓ] using hc
  · rintro (⟨id, u, hget, hc⟩ | ⟨A, hA, hc⟩)
    · left; refine ⟨id, LLBCSharp.Val.substSym σ w u, by change Option.map _ (Ω.get? id) = _; rw [hget]; rfl, ?_⟩
      rw [val_substSym_containsLoanMut hw ℓ u]; exact hc
    · right; refine ⟨LLBCSharp.RegionAbs.substSym σ w A, ⟨A, hA, rfl⟩, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsLoanMut, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsLoanMut hw ℓ] using hc

private theorem state_containsLoan_substSym (Ω : LLBCSharp.State) {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsLoan ℓ = false) (ℓ : LLBCSharp.Loan) :
    (Ω.substSym σ w).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  have habs : (Ω.substSym σ w).abs = Ω.abs.map (LLBCSharp.RegionAbs.substSym σ w) := rfl
  unfold LLBCSharp.State.containsLoan
  rw [habs]; simp only [LLBCSharp.State.substSym_apply, List.mem_map]
  constructor
  · rintro (⟨id, u', hm, hc⟩ | ⟨A', ⟨A, hA, rfl⟩, hc⟩)
    · cases hget : Ω id with
      | none => change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
      | some u =>
        change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
        left; exact ⟨id, u, hget, (val_substSym_containsLoan hw ℓ u).symm.trans hc⟩
    · right; refine ⟨A, hA, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsLoan hw ℓ] using hc
  · rintro (⟨id, u, hget, hc⟩ | ⟨A, hA, hc⟩)
    · left; refine ⟨id, LLBCSharp.Val.substSym σ w u, by change Option.map _ (Ω.get? id) = _; rw [hget]; rfl, ?_⟩
      rw [val_substSym_containsLoan hw ℓ u]; exact hc
    · right; refine ⟨LLBCSharp.RegionAbs.substSym σ w A, ⟨A, hA, rfl⟩, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsLoan hw ℓ] using hc

private theorem state_containsBorrowShrRes_substSym (Ω : LLBCSharp.State)
    {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    (hw : ∀ ℓ, w.containsBorrowShrRes ℓ = false) (ℓ : LLBCSharp.Loan) :
    (Ω.substSym σ w).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  have habs : (Ω.substSym σ w).abs = Ω.abs.map (LLBCSharp.RegionAbs.substSym σ w) := rfl
  unfold LLBCSharp.State.containsBorrowShrRes
  rw [habs]
  simp only [LLBCSharp.State.substSym_apply, List.mem_map]
  constructor
  · rintro (⟨id, u', hm, hc⟩ | ⟨A', ⟨A, hA, rfl⟩, hc⟩)
    · cases hget : Ω id with
      | none => change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
      | some u =>
        change Option.map _ (Ω.get? id) = some u' at hm; rw [hget] at hm; cases hm
        left; exact ⟨id, u, hget, (val_substSym_containsBorrowShrRes hw ℓ u).symm.trans hc⟩
    · right; refine ⟨A, hA, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsBorrowShrRes hw ℓ] using hc
  · rintro (⟨id, u, hget, hc⟩ | ⟨A, hA, hc⟩)
    · left; refine ⟨id, LLBCSharp.Val.substSym σ w u, ?_, ?_⟩
      · change Option.map _ (Ω.get? id) = _; rw [hget]; rfl
      · rw [val_substSym_containsBorrowShrRes hw ℓ u]; exact hc
    · right; refine ⟨LLBCSharp.RegionAbs.substSym σ w A, ⟨A, hA, rfl⟩, ?_⟩
      simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.RegionAbs.substSym, List.any_map] at hc ⊢
      simpa [Function.comp_def, val_substSym_containsBorrowShrRes hw ℓ] using hc

private theorem valMatchesLLBC_substSym_bool {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {σ : LLBCSharp.SymId} {b : Bool}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some (HLLC.Val.lit (LLBC.Lit.bool b))) :
    ∀ {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv_s : HLLC.Val},
      ValMatchesLLBC L S ρ v u_pl hv_s →
      ValMatchesLLBC L S ρ (LLBCSharp.Val.substSym σ (.lit (.bool b)) v) u_pl hv_s
  | .lit _, _, _, h | .rawPtr _ _ _, _, _, h | .bot _, _, _, h | .loanMut _ _, _, _, h
  | .borrowShr _ _, _, _, h | .borrowRes _ _, _, _, h | .ignored _, _, _, h => by
    simpa [LLBCSharp.Val.substSym] using h
  | .sym σ' τ, u_pl, hv_s, h => by
    simp only [LLBCSharp.Val.substSym]; split
    next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, _⟩
      rcases h with ⟨hlu, hpt, _⟩
      rw [hρ] at hlu; cases hlu; cases hpt
      exact ⟨rfl, rfl⟩
    · exact h
  | .pair v₀ v₁, _, _, ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩ =>
    ⟨u₀, u₁, h₀, h₁, rfl, rfl, valMatchesLLBC_substSym_bool hρ hm₀, valMatchesLLBC_substSym_bool hρ hm₁⟩
  | .left v _, _, _, ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩ =>
    ⟨u₀, τ', h₀, rfl, hsz, rfl, valMatchesLLBC_substSym_bool hρ hm₀⟩
  | .right v _, _, _, ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩ =>
    ⟨u₀, τ', h₀, rfl, hsz, rfl, valMatchesLLBC_substSym_bool hρ hm₀⟩
  | .borrowMut _ v, _, _, ⟨u₀, rfl, hm₀⟩ =>
    ⟨u₀, rfl, valMatchesLLBC_substSym_bool hρ hm₀⟩
  | .loanShr _ v, _, _, ⟨hSℓ, hm₀⟩ =>
    ⟨hSℓ, valMatchesLLBC_substSym_bool hρ hm₀⟩

private theorem ownShrPayload_substSym_bool {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {σ : LLBCSharp.SymId} {b : Bool}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some (HLLC.Val.lit (LLBC.Lit.bool b))) :
    ∀ (v : LLBCSharp.Val) (q_amb : PosFrac) (a : PL.Addr) (fb fl : FracMap) (v_llbc : LLBC.Val) (hv : HLLC.Val),
      OwnShrPayload (GF := GF) L S ρ q_amb a fb fl v v_llbc hv ⊢
        OwnShrPayload L S ρ q_amb a fb fl (LLBCSharp.Val.substSym σ (.lit (.bool b)) v) v_llbc hv
  | .lit _, _, _, _, _, _, _ | .rawPtr _ _ _, _, _, _, _, _, _ | .bot _, _, _, _, _, _, _ | .loanMut _ _, _, _, _, _, _, _
  | .borrowShr _ _, _, _, _, _, _, _ | .borrowRes _ _, _, _, _, _, _, _ | .ignored _, _, _, _, _, _, _ => by
    simp only [LLBCSharp.Val.substSym]; exact .rfl
  | .sym σ' τ, q_amb, a, fb, fl, v_llbc, hv => by
    simp only [LLBCSharp.Val.substSym]; split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, _⟩
      dsimp only [OwnShrPayload]
      iintro ⟨⟨%hlu, %hpt, _, %hfb, %hfl⟩, Hc⟩
      rw [hρ] at hlu; cases hlu; cases hpt
      isplitl []; · ipureintro; exact ⟨rfl, rfl, hfb, hfl⟩
      · iexact Hc
    · exact .rfl
  | .pair v₀ v₁, q_amb, a, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%v₀_l, %v₁_l, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists v₀_l, v₁_l, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ownShrPayload_substSym_bool hρ v₀ _ _ _ _ _ _) $$ H₀
    · iapply (ownShrPayload_substSym_bool hρ v₁ _ _ _ _ _ _) $$ H₁
  | .left v _, q_amb, a, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%v₀_l, %τ₁_l, %hv₀, %hp, Htag, H₀, Hpad⟩
    iexists v₀_l, τ₁_l, hv₀
    isplitl []; · ipureintro; exact hp
    iframe Htag Hpad
    iapply (ownShrPayload_substSym_bool hρ v _ _ _ _ _ _) $$ H₀
  | .right v _, q_amb, a, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%v₀_l, %τ₀_l, %hv₀, %hp, Htag, H₀, Hpad⟩
    iexists v₀_l, τ₀_l, hv₀
    isplitl []; · ipureintro; exact hp
    iframe Htag Hpad
    iapply (ownShrPayload_substSym_bool hρ v _ _ _ _ _ _) $$ H₀
  | .borrowMut ℓ v, q_amb, a, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%a', %v_in, %hp, Had, Hc, H₀⟩
    iexists a', v_in
    isplitl []; · ipureintro; exact hp
    iframe Had Hc
    iapply (ownShrPayload_substSym_bool hρ v _ _ _ _ _ _) $$ H₀
  | .loanShr ℓ v, q_amb, a, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, Had, H₀⟩
    iexists q_k, q_o, v_in, fl_in
    isplitl []; · ipureintro; exact hp
    iframe Had
    iapply (ownShrPayload_substSym_bool hρ v _ _ _ _ _ _) $$ H₀

private theorem ownValLoanFrac_substSym_bool {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {σ : LLBCSharp.SymId} {b : Bool}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some (HLLC.Val.lit (LLBC.Lit.bool b))) :
    ∀ (v : LLBCSharp.Val) (fb fl : FracMap) (v_llbc : LLBC.Val) (hv : HLLC.Val),
      OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hv ⊢
        OwnValLoanFrac L S ρ fb fl (LLBCSharp.Val.substSym σ (.lit (.bool b)) v) v_llbc hv
  | .lit _, _, _, _, _ | .rawPtr _ _ _, _, _, _, _ | .bot _, _, _, _, _ | .loanMut _ _, _, _, _, _
  | .borrowShr _ _, _, _, _, _ | .borrowRes _ _, _, _, _, _ | .ignored _, _, _, _, _ => by
    simp only [LLBCSharp.Val.substSym]; exact .rfl
  | .sym σ' τ, fb, fl, v_llbc, hv => by
    simp only [LLBCSharp.Val.substSym]; split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, _⟩
      dsimp only [OwnValLoanFrac]
      iintro ⟨%hlu, %hpt, _, %hfb, %hfl⟩
      rw [hρ] at hlu; cases hlu; cases hpt
      ipureintro; exact ⟨rfl, rfl, hfb, hfl⟩
    · exact .rfl
  | .pair v₀ v₁, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v₀_l, %v₁_l, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists v₀_l, v₁_l, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ownValLoanFrac_substSym_bool hρ v₀ _ _ _ _) $$ H₀
    · iapply (ownValLoanFrac_substSym_bool hρ v₁ _ _ _ _) $$ H₁
  | .left v _, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v₀_l, %τ₁_l, %hv₀, %hp, H₀⟩
    iexists v₀_l, τ₁_l, hv₀
    isplitl []; · ipureintro; exact hp
    iapply (ownValLoanFrac_substSym_bool hρ v _ _ _ _) $$ H₀
  | .right v _, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v₀_l, %τ₀_l, %hv₀, %hp, H₀⟩
    iexists v₀_l, τ₀_l, hv₀
    isplitl []; · ipureintro; exact hp
    iapply (ownValLoanFrac_substSym_bool hρ v _ _ _ _) $$ H₀
  | .borrowMut ℓ v, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v_in, %hp, H₀⟩
    iexists v_in
    isplitl []; · ipureintro; exact hp
    iapply (ownValLoanFrac_substSym_bool hρ v _ _ _ _) $$ H₀
  | .loanShr ℓ v, fb, fl, v_llbc, hv => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, Had, H₀⟩
    iexists q_k, q_o, a, v_in, fl_in
    isplitl []; · ipureintro; exact hp
    iframe Had
    iapply (ownShrPayload_substSym_bool hρ v _ _ _ _ _ _) $$ H₀

theorem OwnStateWith.substSym_bool {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    {σ : LLBCSharp.SymId} {b : Bool}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some (HLLC.Val.lit (LLBC.Lit.bool b)))
    (habs_sym : ∀ A ∈ Ω.abs, ∀ v ∈ A.vals, ValHasSymTy σ .bool v) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ (.lit (.bool b))) ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hno, %hnd, %hls, %hpool, %hres, %henv_l, %habs_l, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  have habs_map : (Ω.substSym σ (.lit (.bool b))).abs =
      Ω.abs.map (LLBCSharp.RegionAbs.substSym σ (.lit (.bool b))) := rfl
  isplitl []
  · ipureintro
    refine ⟨hno, ?_, hls, hpool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext⟩
    · rw [habs_map, List.map_map]; simpa [Function.comp_def, LLBCSharp.RegionAbs.substSym] using hnd
    · intro ℓ hc; exact hres ℓ ((state_containsLoanShr_substSym Ω (fun _ => rfl) ℓ).mp hc)
    · rintro ℓ ⟨id, v', hm, hc⟩
      rw [foldEnvFrac_substSym, foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym]
      rw [LLBCSharp.State.substSym_apply] at hm
      cases hget : Ω id with
      | none => change Option.map _ (Ω id) = some v' at hm; rw [hget] at hm; cases hm
      | some v =>
        change Option.map _ (Ω id) = some v' at hm; rw [hget] at hm; cases hm
        exact henv_l ℓ ⟨id, v, hget,
          (val_substSym_containsLoanShr (w := .lit (.bool b)) (fun _ => rfl) ℓ v).symm.trans hc⟩
    · rintro ℓ A' hA' hc
      rw [foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym]
      rw [habs_map, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.substSym, List.any_map] at hc
      exact habs_l ℓ A hA (List.any_eq_true.mpr
        (by simpa [Function.comp_def, val_substSym_containsLoanShr (w := .lit (.bool b)) (fun _ => rfl)] using hc))
    · intro ℓ q hq
      obtain ⟨hbor, hnl, hfq⟩ := hqt ℓ q hq
      refine ⟨(state_containsBorrowShrRes_substSym Ω (fun _ => rfl) ℓ).mpr hbor,
        fun hc => hnl ((state_containsLoanShr_substSym Ω (fun _ => rfl) ℓ).mp hc), ?_⟩
      rw [foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym]; exact hfq
    · intro ℓ hs
      rw [foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym] at hs
      exact hS ℓ hs
    · intro ℓ v_shr' hf'
      rw [state_findSharedLoanVal?_substSym Ω (fun _ => rfl) ℓ, Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hnoShr_u, hm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hnoShr_u, valMatchesLLBC_substSym_bool hρ hm⟩
    · intro ℓ u_pl hv_s hq0 hS_eq
      rcases hagree ℓ u_pl hv_s hq0 hS_eq with ⟨u, hfind, hev⟩
      refine ⟨LLBCSharp.Val.substSym σ (.lit (.bool b)) u, ?_, ?_⟩
      · rw [state_findSharedLoanVal?_substSym Ω (fun _ => rfl) ℓ, hfind]; rfl
      · exact evalVal_substSym (fun _ => rfl) hρ (.lit (.bool b)) (fun _ _ => rfl) hev
          (fun σ' hc => state_freshSym_of_findSharedLoanVal? hfind σ' hc) hv_s rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨(state_containsLoan_substSym Ω (fun _ => rfl) ℓ).mpr hcl,
        fun hc => hns ((state_containsLoanShr_substSym Ω (fun _ => rfl) ℓ).mp hc),
        fun hc => hnm ((state_containsLoanMut_substSym Ω (fun _ => rfl) ℓ).mp hc), hLeq⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · rw [show (Ω.substSym σ (.lit (.bool b))).env =
        Std.PartialMap.map (LLBCSharp.Val.substSym σ (.lit (.bool b))) Ω.env from rfl,
      BI.BigSepM.bigSepM_map]
    iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id v} _ => ?_) $$ Henv
    cases id with
    | var x =>
      dsimp only [OwnIdEntry, OwnVarEntry]
      iintro ⟨%bi, %v_llbc, %hv, ⟨%hb, %hbot⟩, Hpt, Hov⟩
      iexists bi, v_llbc, hv
      isplitl []
      · ipureintro; exact ⟨hb, fun hnb => hbot (by simpa [val_substSym_isBot (w := .lit (.bool b)) rfl] using hnb)⟩
      isplitl [Hpt]; · iexact Hpt
      · iapply (ownValLoanFrac_substSym_bool hρ v _ _ v_llbc hv) $$ Hov
    | unnamed u =>
      dsimp only [OwnIdEntry, OwnAnonEntry]
      cases hu_pl : uMap u with
      | some u_pl =>
        dsimp only []
        iintro ⟨%v_llbc, %hv, %hbot, Hpt, Hov⟩
        iexists v_llbc, hv
        isplitl []
        · ipureintro; exact fun hnb => hbot (by simpa [val_substSym_isBot (w := .lit (.bool b)) rfl] using hnb)
        isplitl [Hpt]; · iexact Hpt
        · iapply (ownValLoanFrac_substSym_bool hρ v _ _ v_llbc hv) $$ Hov
      | none =>
        dsimp only []
        iintro ⟨%v_llbc, %hv, ⟨%hnob, %hbot⟩, Hov⟩
        iexists v_llbc, hv
        isplitl []
        · ipureintro
          exact ⟨by simpa [val_substSym_valHasNoBorrowMutAndLoans (w := .lit (.bool b)) rfl v] using hnob,
            fun hnb => hbot (by simpa [val_substSym_isBot (w := .lit (.bool b)) rfl] using hnb)⟩
        · iapply (ownValLoanFrac_substSym_bool hρ v _ _ v_llbc hv) $$ Hov
  isplitr [Hpool]
  · unfold OwnAbsList
    rw [habs_map, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono fun {k A} hlook => ?_) $$ Habs
    have hA := List.mem_of_getElem? hlook
    unfold OwnAbsEntry
    iintro ⟨#Hag, %v_back, %rawHeld, ⟨%hlu, %hreq⟩, Hraw, Hint⟩
    have hcon := OwnAbsEntry.congr_abs (GF := GF) (E := E) (prog_hllc := prog_hllc) (L := L) (S := S) (ρ := ρ)
      (q_req := fracsAbsReq A.absId) (f_out := fracsAbsOut A.absId)
      (A := A) (A' := LLBCSharp.RegionAbs.substSym σ (.lit (.bool b)) A) rfl ?_ ?_ ?_ ?_ ?_
    · rw [show (LLBCSharp.RegionAbs.substSym σ (.lit (.bool b)) A).absId = A.absId from rfl]
      unfold OwnAbsEntry at hcon
      rw [show (LLBCSharp.RegionAbs.substSym σ (.lit (.bool b)) A).absId = A.absId from rfl] at hcon
      iapply hcon
      isplitl []; · iexact Hag
      iexists v_back, rawHeld
      isplitl []
      · ipureintro; exact ⟨hlu, hreq⟩
      · iframe Hraw Hint
    · simp only [regionAbsLoanMutTys, LLBCSharp.RegionAbs.substSym, List.flatMap_map]
      congr 1; funext v; exact val_substSym_activeLoanMutTys rfl v
    · simp only [regionAbsBorrowMutTys, LLBCSharp.RegionAbs.substSym]
      have hfm : ∀ vs, (∀ v ∈ vs, ValHasSymTy σ .bool v) →
          List.flatMap activeBorrowMutTys (vs.map (LLBCSharp.Val.substSym σ (.lit (.bool b)))) =
          List.flatMap activeBorrowMutTys vs := by
        intro vs hvs; induction vs with
        | nil => rfl
        | cons v vs ih =>
          simp only [List.map_cons, List.flatMap_cons]
          rw [val_substSym_activeBorrowMutTys rfl rfl (hvs v List.mem_cons_self),
            ih fun v' hv' => hvs v' (List.mem_cons_of_mem v hv')]
      exact hfm A.vals (habs_sym A hA)
    · intro ℓ
      simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.RegionAbs.substSym, List.any_map]
      congr 1; funext v; exact val_substSym_containsBorrowShrRes (fun _ => rfl) ℓ v
    · intro ℓ hq
      simp only [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.substSym, List.any_map]
      have : ∃ x ∈ A.vals, x.containsLoanShr ℓ = true := List.any_eq_true.mp (hreq ℓ hq)
      simpa [Function.comp_def, val_substSym_containsLoanShr (w := .lit (.bool b)) (fun _ => rfl)] using this
    · exact NestedShrTriple.map_of_le (ShrSkelLe.substSym rfl)
  · iexact Hpool

private theorem hasValConcretizes_lit {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {l : LLBC.Lit} {vs : PL.PLVal} :
    LLBC.Iris.HasValConcretizes (GF := GF) (LLBC.Val.lit l) vs ⊢ ⌜vs = [PL.Cell.lit (PL.compileLit l)]⌝ := by
  dsimp only [LLBC.Iris.HasValConcretizes]; iintro H; iexact H

private theorem val_containsLoan_update_or {ℓ : LLBCSharp.Loan} {P : Prop} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (u.containsLoan ℓ = Bool.true → w.containsLoan ℓ = Bool.true ∨ P) →
      v.containsLoan ℓ = Bool.true → v'.containsLoan ℓ = Bool.true ∨ P
  | .here, _, _, _, _, hl, hu, hw, hc => by cases hl; cases hu; exact hw hc
  | .step vh δ, v, u, w, v', hl, hu, hw, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hu
    all_goals
      rcases hm : v.lookup vh with _ | p
      · rw [hm] at hl; cases hl
      rw [hm] at hl hu
    · cases p <;> try cases hl
      refine val_containsLoan_update_or hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => (hw h).imp_left Or.inl) (fun h => Or.inl (Or.inr h))
    · cases p <;> try cases hl
      refine val_containsLoan_update_or hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      exact val_containsLoan_update_or hm hu hw hc
    · cases p <;> try cases hl
      exact val_containsLoan_update_or hm hu hw hc
    · cases p <;> try cases hl
      refine val_containsLoan_update_or hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)
    · cases p <;> try cases hl
      refine val_containsLoan_update_or hm hu ?_ hc
      simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
      exact fun hor => hor.elim (fun h => Or.inl (Or.inl h)) (fun h => (hw h).imp_left Or.inr)

private theorem val_containsLoan_lookup_or_update {ℓ : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val}
    (hl : v.lookup vh = some u) (hu : v.update vh w = some v')
    (hc : v.containsLoan ℓ = Bool.true) :
    v'.containsLoan ℓ = Bool.true ∨ u.containsLoan ℓ = Bool.true :=
  val_containsLoan_update_or hl hu Or.inr hc

private theorem EvalOpEnv.containsLoan_sub {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (hev : LLBCSharp.EvalOpEnv m S₀ op v S₁)
    {ℓ : LLBCSharp.Loan} (hc : S₀.Ω.containsLoan ℓ) :
    S₁.Ω.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  induction hev with
  | const _ => exact Or.inl hc
  | copy _ _ => exact Or.inl hc
  | @move S Ω' p h u hr hl _ hu _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ :=
      stateUpdate_hole_env hnotAbs (hl : S.Ω.lookup h = some u) hu
    subst hΩ'
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        rcases val_containsLoan_lookup_or_update hv_lk hv_upd hwc with hc' | hu_c
        · exact Or.inl (Or.inl ⟨id', v_root', by change (S.Ω.set id' v_root').get? id' = some v_root'; simp [LLBCSharp.State.set_apply], hc'⟩)
        · exact Or.inr hu_c
      · exact Or.inl (Or.inl ⟨id', w, by change (S.Ω.set id_r v_root').get? id' = some w; simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hw, hwc⟩)
    · exact Or.inl (Or.inr habs)
  | sumLeft _ ih =>
    rcases ih hc with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  | sumRight _ ih =>
    rcases ih hc with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  | pair _ _ _ ih₀ ih₁ =>
    rcases ih₀ hc with h1 | h2
    · rcases ih₁ h1 with h1' | h2'
      · exact Or.inl h1'
      · exact Or.inr (by simp [LLBCSharp.Val.containsLoan, h2'])
    · exact Or.inr (by simp [LLBCSharp.Val.containsLoan, h2])

private theorem OwnStateWith.keep_pure_dom {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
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

private theorem ownValFrac_stripLoans_lit_concretizes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {f : FracMap} {v_llbc : LLBC.Val} {hv : HLLC.Val} {vs : PL.PLVal}
    {l : LLBCSharp.Lit} :
    ∀ (v : LLBCSharp.Val), v.stripLoans = LLBCSharp.Val.lit l →
      LLBC.Iris.HasValConcretizes (GF := GF) v_llbc vs -∗
      OwnValFrac (GF := GF) L S ρ f v v_llbc hv -∗
        ⌜v = LLBCSharp.Val.lit l ∧ v_llbc = LLBC.Val.lit (toLLBCLit l) ∧ hv = HLLC.Val.lit (toLLBCLit l) ∧ f = FracMap.empty⌝ ∗
          LLBC.Iris.HasValConcretizes (GF := GF) v_llbc vs
  | .lit l', hs => by
    simp only [LLBCSharp.Val.stripLoans] at hs
    cases hs; unfold OwnValFrac; iintro Hconc ⟨%_, H⟩; dsimp only [OwnValLoanFrac]
    icases H with ⟨%h1, %h2, %h3, _⟩
    isplitl []; · ipureintro; exact ⟨rfl, h1, h2, h3⟩
    · iexact Hconc
  | .loanShr _ _, _ => by
    unfold OwnValFrac; iintro Hconc ⟨%_, H⟩; dsimp only [OwnValLoanFrac]
    icases H with ⟨%_, %_, %_, %v_in, %_, ⟨_, %heq, _⟩, _⟩
    subst heq; irevert Hconc; dsimp only [LLBC.Iris.HasValConcretizes]
    iintro Hfalse; iexfalso; iexact Hfalse
  | .bot _, hs | .loanMut _ _, hs | .borrowShr _ _, hs | .borrowRes _ _, hs
  | .sym _ _, hs | .ignored _, hs | .left _ _, hs | .right _ _, hs
  | .pair _ _, hs | .borrowMut _ _, hs => by
    simp [LLBCSharp.Val.stripLoans] at hs

private theorem ownValFrac_stripLoans_sym_concretizes {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {f : FracMap} {v_llbc : LLBC.Val} {hv : HLLC.Val} {vs : PL.PLVal}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} :
    ∀ (v : LLBCSharp.Val), v.stripLoans = LLBCSharp.Val.sym σ τ →
      LLBC.Iris.HasValConcretizes (GF := GF) v_llbc vs -∗
      OwnValFrac (GF := GF) L S ρ f v v_llbc hv -∗
        ⌜v = LLBCSharp.Val.sym σ τ ∧ ρ.lookup? (LLBCSharp.symVar σ) = some hv ∧
          OwnPlainValTy τ v_llbc hv ∧ v_llbc.sizeof = τ.sizeof ∧ f = FracMap.empty⌝ ∗
          LLBC.Iris.HasValConcretizes (GF := GF) v_llbc vs
  | .sym σ' τ', hs => by
    simp only [LLBCSharp.Val.stripLoans] at hs
    cases hs; unfold OwnValFrac; iintro Hconc ⟨%_, H⟩; dsimp only [OwnValLoanFrac]
    icases H with ⟨%h1, %h2, %h3, %h4, _⟩
    isplitl []; · ipureintro; exact ⟨rfl, h1, h2, h3, h4⟩
    · iexact Hconc
  | .loanShr _ _, _ => by
    unfold OwnValFrac; iintro Hconc ⟨%_, H⟩; dsimp only [OwnValLoanFrac]
    icases H with ⟨%_, %_, %_, %v_in, %_, ⟨_, %heq, _⟩, _⟩
    subst heq; irevert Hconc; dsimp only [LLBC.Iris.HasValConcretizes]
    iintro Hfalse; iexfalso; iexact Hfalse
  | .rawPtr _ _ _, hs | .bot _, hs | .loanMut _ _, hs | .borrowShr _ _, hs | .borrowRes _ _, hs
  | .ignored _, hs | .left _ _, hs | .right _ _, hs | .pair _ _, hs | .borrowMut _ _, hs => by
    simp [LLBCSharp.Val.stripLoans] at hs

theorem stmt_ite_concrete_noShr_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {b : Bool} {s₀ s₁ : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hop : EvalOpEnvNoShr .llbcSharp S₀ op (LLBCSharp.Val.lit (.bool b)) S₁)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ fracsEnv',
        ⌜∀ (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
              iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b))))⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.ite (LLBCSharp.ofSymbolicOperand op) s₀ s₁)) @ s ; E [{ Φ }] := by
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  iapply twp_ite_cps
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  iapply (evalOpNoShr_sound hsub hop hwf (EnvStepRel.refl S₀.Ω) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst0
  iintro %u_anon %v_llbc %vs %hv %f_res %fracsEnv' ⟨_, _, %hwp_op⟩ Hconc _ Hov Hint
  ihave ⟨%hf_res, Hconc⟩ := ownValFrac_stripLoans_lit_concretizes (LLBCSharp.Val.lit (.bool b)) rfl $$ Hconc Hov
  rcases hf_res with ⟨_, hv_llbc, hhv, hf_emp⟩
  subst hv_llbc
  ihave %hvs := hasValConcretizes_lit $$ Hconc
  rw [hvs]
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOpEnv.containsLoan_sub hop.to_evalOpEnv (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right (by simp [LLBCSharp.Val.containsLoan])
  ihave Hst1 : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hint]
  · rw [hf_emp, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hint
  have hwp_op' : ∀ (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
        iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b)))) := by
    simpa [hhv, toLLBCLit] using hwp_op
  iexists (if b = true then 1 else 0)
  isplitl []
  · ipureintro; cases b <;> rfl
  · ihave Hres : WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }] $$ [Hcont Hst1]
    · iapply Hcont $$ %fracsEnv' [] Hst1
      ipureintro; exact hwp_op'
    cases b <;> simp <;> iexact Hres

theorem stmt_ite_sym_noShr_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {v : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hop : EvalOpEnvNoShr .llbcSharp S₀ op v S₁)
    (hsym : v.stripLoans = LLBCSharp.Val.sym σ .bool)
    (habs_sym : ∀ A ∈ S₁.Ω.abs, ∀ w ∈ A.vals, ValHasSymTy σ .bool w)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (b : Bool) fracsEnv',
        ⌜(∀ (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
              iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b))))) ∧
          (∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translateOperand S₀.Ω op).ite e₀ e₁).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc ((if b then e₀ else e₁).substMany S₀.ρ) Ψ)⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (S₁.Ω.substSym σ (.lit (.bool b))) S₁.ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.ite (LLBCSharp.ofSymbolicOperand op) s₀ s₁)) @ s ; E [{ Φ }] := by
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  iapply twp_ite_cps
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  iapply (evalOpNoShr_sound hsub hop hwf (EnvStepRel.refl S₀.Ω) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst0
  iintro %u_anon %v_llbc %vs %hv %f_res %fracsEnv' ⟨_, _, %hwp_op⟩ Hconc _ Hov Hint
  ihave ⟨%hf_res, Hconc⟩ := ownValFrac_stripLoans_sym_concretizes v hsym $$ Hconc Hov
  rcases hf_res with ⟨hv_eq, hlu, hpt, _, hf_emp⟩
  rcases OwnPlainValTy.inv_bool hpt with ⟨b, hv_llbc, hhv⟩
  subst hv_llbc
  ihave %hvs := hasValConcretizes_lit $$ Hconc
  rw [hvs]
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOpEnv.containsLoan_sub hop.to_evalOpEnv (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right
      (by rw [hv_eq]; simp [LLBCSharp.Val.containsLoan])
  ihave Hst1 : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hint]
  · rw [hf_emp, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hint
  have hlu' : S₁.ρ.lookup? (LLBCSharp.symVar σ) = some (HLLC.Val.lit (LLBC.Lit.bool b)) := by
    simpa [hhv] using hlu
  ihave Hst2 : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext (S₁.Ω.substSym σ (.lit (.bool b))) S₁.ρ $$ [Hst1]
  · iapply (OwnStateWith.substSym_bool hlu' habs_sym); iexact Hst1
  have hwp_op' : ∀ (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
        iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b)))) := by
    simpa [hhv] using hwp_op
  have hwp_ite : ∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translateOperand S₀.Ω op).ite e₀ e₁).substMany S₀.ρ) Ψ =
        HLLC.Iris.wpM E prog_hllc ((if b then e₀ else e₁).substMany S₀.ρ) Ψ :=
    fun e₀ e₁ Ψ => wp_substMany_ite_translateOperand_bool S₀.Ω op e₀ e₁ b hwp_op' Ψ
  iexists (if b = true then 1 else 0)
  isplitl []
  · ipureintro; cases b <;> rfl
  · ihave Hres : WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }] $$ [Hcont Hst2]
    · iapply Hcont $$ %b %fracsEnv' [] Hst2
      ipureintro; exact ⟨hwp_op', hwp_ite⟩
    cases b <;> simp <;> iexact Hres

private theorem symVar_inj_local {σ₀ σ₁ : LLBCSharp.SymId}
    (h : LLBCSharp.symVar σ₀ = LLBCSharp.symVar σ₁) : σ₀ = σ₁ := by
  have h1 : (LLBCSharp.symVar σ₀).toList.length = (LLBCSharp.symVar σ₁).toList.length :=
    congrArg (fun s : String => s.toList.length) h
  simpa [LLBCSharp.symVar] using h1

theorem OwnStateWith.set_fresh_symVar {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    {σ_new : LLBCSharp.SymId} (hv_new : HLLC.Val) (hfr : Ω.FreshSym σ_new) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω (ρ.set (LLBCSharp.symVar σ_new) hv_new) := by
  iintro Hst
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  iapply (OwnIntermWith.to_state hL_ext_dom)
  iapply (OwnIntermWith.set_fresh_symVar hv_new hfr)
  iapply OwnStateWith.to_interm; iexact Hst

private theorem ownShrPayload_substSym_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {σ : LLBCSharp.SymId} {w : LLBCSharp.Val} {τ_σ : LLBCSharp.Ty}
    {hv_σ : HLLC.Val}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ)
    (hw_shr : ∀ (q_amb : PosFrac) a v_llbc, OwnPlainValTy τ_σ v_llbc hv_σ →
      shrValCellsN q_amb.val a v_llbc ⊢
        OwnShrPayload (GF := GF) L S ρ q_amb a FracMap.empty FracMap.empty w v_llbc hv_σ) :
    ∀ (v : LLBCSharp.Val) (q_amb : PosFrac) (a : PL.Addr) (fb fl : FracMap) (v_llbc : LLBC.Val) (hv : HLLC.Val),
      ValHasSymTy σ τ_σ v →
      OwnShrPayload (GF := GF) L S ρ q_amb a fb fl v v_llbc hv ⊢
        OwnShrPayload L S ρ q_amb a fb fl (LLBCSharp.Val.substSym σ w v) v_llbc hv
  | .lit _, _, _, _, _, _, _, _ | .rawPtr _ _ _, _, _, _, _, _, _, _ | .bot _, _, _, _, _, _, _, _ | .loanMut _ _, _, _, _, _, _, _, _
  | .borrowShr _ _, _, _, _, _, _, _, _ | .borrowRes _ _, _, _, _, _, _, _, _ | .ignored _, _, _, _, _, _, _, _ => by
    simp only [LLBCSharp.Val.substSym]; exact .rfl
  | .sym σ' τ', q_amb, a, fb, fl, v_llbc, hv, hsym => by
    simp only [LLBCSharp.Val.substSym]; split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hτ : τ' = τ_σ := hsym τ' (by simp [valAllSymTys, h.1])
      subst hτ; dsimp only [OwnShrPayload]
      iintro ⟨⟨%hlu, %hpt, _, %hfb, %hfl⟩, Hc⟩
      rw [h.1, hρ] at hlu; cases hlu; subst hfb; subst hfl
      iapply (hw_shr q_amb a v_llbc hpt) $$ Hc
    · exact .rfl
  | .pair v₀ v₁, q_amb, a, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%v₀_l, %v₁_l, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists v₀_l, v₁_l, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ownShrPayload_substSym_plain hρ hw_shr v₀ _ _ _ _ _ _ fun τ' hm => hsym τ' (by simp [valAllSymTys, hm])) $$ H₀
    · iapply (ownShrPayload_substSym_plain hρ hw_shr v₁ _ _ _ _ _ _ fun τ' hm => hsym τ' (by simp [valAllSymTys, hm])) $$ H₁
  | .left v _, q_amb, a, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%v₀_l, %τ₁_l, %hv₀, %hp, Htag, H₀, Hpad⟩
    iexists v₀_l, τ₁_l, hv₀
    isplitl []; · ipureintro; exact hp
    iframe Htag Hpad
    iapply (ownShrPayload_substSym_plain hρ hw_shr v _ _ _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀
  | .right v _, q_amb, a, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%v₀_l, %τ₀_l, %hv₀, %hp, Htag, H₀, Hpad⟩
    iexists v₀_l, τ₀_l, hv₀
    isplitl []; · ipureintro; exact hp
    iframe Htag Hpad
    iapply (ownShrPayload_substSym_plain hρ hw_shr v _ _ _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀
  | .borrowMut ℓ v, q_amb, a, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%a', %v_in, %hp, Had, Hc, H₀⟩
    iexists a', v_in
    isplitl []; · ipureintro; exact hp
    iframe Had Hc
    iapply (ownShrPayload_substSym_plain hρ hw_shr v _ _ _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀
  | .loanShr ℓ v, q_amb, a, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnShrPayload]
    iintro ⟨%q_k, %q_o, %v_in, %fl_in, %hp, Had, H₀⟩
    iexists q_k, q_o, v_in, fl_in
    isplitl []; · ipureintro; exact hp
    iframe Had
    iapply (ownShrPayload_substSym_plain hρ hw_shr v _ _ _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀

private theorem ownValLoanFrac_substSym_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {σ : LLBCSharp.SymId} {w : LLBCSharp.Val} {τ_σ : LLBCSharp.Ty}
    {hv_σ : HLLC.Val}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ)
    (hw_shr : ∀ (q_amb : PosFrac) a v_llbc, OwnPlainValTy τ_σ v_llbc hv_σ →
      shrValCellsN q_amb.val a v_llbc ⊢
        OwnShrPayload (GF := GF) L S ρ q_amb a FracMap.empty FracMap.empty w v_llbc hv_σ)
    (hw_own : ∀ v_llbc, OwnPlainValTy τ_σ v_llbc hv_σ →
      ⊢ OwnValLoanFrac (GF := GF) L S ρ FracMap.empty FracMap.empty w v_llbc hv_σ) :
    ∀ (v : LLBCSharp.Val) (fb fl : FracMap) (v_llbc : LLBC.Val) (hv : HLLC.Val),
      ValHasSymTy σ τ_σ v →
      OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hv ⊢
        OwnValLoanFrac L S ρ fb fl (LLBCSharp.Val.substSym σ w v) v_llbc hv
  | .lit _, _, _, _, _, _ | .rawPtr _ _ _, _, _, _, _, _ | .bot _, _, _, _, _, _ | .loanMut _ _, _, _, _, _, _
  | .borrowShr _ _, _, _, _, _, _ | .borrowRes _ _, _, _, _, _, _ | .ignored _, _, _, _, _, _ => by
    simp only [LLBCSharp.Val.substSym]; exact .rfl
  | .sym σ' τ', fb, fl, v_llbc, hv, hsym => by
    simp only [LLBCSharp.Val.substSym]; split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hτ : τ' = τ_σ := hsym τ' (by simp [valAllSymTys, h.1])
      subst hτ; dsimp only [OwnValLoanFrac]
      iintro ⟨%hlu, %hpt, _, %hfb, %hfl⟩
      rw [h.1, hρ] at hlu; cases hlu; subst hfb; subst hfl
      iapply (hw_own v_llbc hpt)
    · exact .rfl
  | .pair v₀ v₁, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v₀_l, %v₁_l, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists v₀_l, v₁_l, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    isplitl [H₀]
    · iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v₀ _ _ _ _ fun τ' hm => hsym τ' (by simp [valAllSymTys, hm])) $$ H₀
    · iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v₁ _ _ _ _ fun τ' hm => hsym τ' (by simp [valAllSymTys, hm])) $$ H₁
  | .left v _, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v₀_l, %τ₁_l, %hv₀, %hp, H₀⟩
    iexists v₀_l, τ₁_l, hv₀
    isplitl []; · ipureintro; exact hp
    iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀
  | .right v _, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v₀_l, %τ₀_l, %hv₀, %hp, H₀⟩
    iexists v₀_l, τ₀_l, hv₀
    isplitl []; · ipureintro; exact hp
    iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀
  | .borrowMut ℓ v, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%v_in, %hp, H₀⟩
    iexists v_in
    isplitl []; · ipureintro; exact hp
    iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀
  | .loanShr ℓ v, fb, fl, v_llbc, hv, hsym => by
    dsimp only [LLBCSharp.Val.substSym, OwnValLoanFrac]
    iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, Had, H₀⟩
    iexists q_k, q_o, a, v_in, fl_in
    isplitl []; · ipureintro; exact hp
    iframe Had
    iapply (ownShrPayload_substSym_plain hρ hw_shr v _ _ _ _ _ _ fun τ' hm => hsym τ' (by simpa [valAllSymTys] using hm)) $$ H₀

private theorem valAllSymTys_of_findSharedLoan? {v w : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hf : v.findSharedLoan? ℓ = some w) : ∀ p ∈ valAllSymTys w, p ∈ valAllSymTys v := by
  induction v with
  | loanShr ℓ₀ u ih =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hf; split at hf
    · cases hf; exact fun _ hp => hp
    · exact ih hf
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.findSharedLoan?] at hf
    cases h0 : v₀.findSharedLoan? ℓ with
    | some u =>
      have heq : some u = some w := by simpa [h0] using hf
      cases heq; exact fun p hp => List.mem_append_left _ (ih₀ h0 p hp)
    | none =>
      have h1 : v₁.findSharedLoan? ℓ = some w := by simpa [h0] using hf
      exact fun p hp => List.mem_append_right _ (ih₁ h1 p hp)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [LLBCSharp.Val.findSharedLoan?] using hf)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    cases hf

private theorem valHasSymTy_of_findSharedLoanVal? {Ω : LLBCSharp.State} {σ : LLBCSharp.SymId}
    {τ_σ : LLBCSharp.Ty} {ℓ : LLBCSharp.Loan} {v_shr : LLBCSharp.Val}
    (hsym_ty : StateHasSymTy Ω σ τ_σ) (hfind : Ω.findSharedLoanVal? ℓ = some v_shr) :
    ValHasSymTy σ τ_σ v_shr := by
  unfold LLBCSharp.State.findSharedLoanVal? at hfind
  dsimp only [] at hfind
  cases henv : List.findSome? (fun x : LLBCSharp.Ident × LLBCSharp.Val => x.2.findSharedLoan? ℓ)
      (Iris.Std.FiniteMap.toList Ω.env) with
  | some w' =>
    have heq : some w' = some v_shr := by simpa [henv] using hfind
    cases heq
    rcases list_mem_of_findSome?_eq_some henv with ⟨⟨id, v⟩, hm, hf⟩
    have hget : Ω.get? id = some v := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
    exact fun τ' hp => hsym_ty.1 id v hget τ' (valAllSymTys_of_findSharedLoan? hf _ hp)
  | none =>
    have habs : List.findSome? (fun A : LLBCSharp.RegionAbs => List.findSome? (LLBCSharp.Val.findSharedLoan? ℓ) A.vals)
        Ω.abs = some v_shr := by simpa [henv] using hfind
    rcases list_mem_of_findSome?_eq_some habs with ⟨A, hA, hfA⟩
    rcases list_mem_of_findSome?_eq_some hfA with ⟨v, hv, hf⟩
    exact fun τ' hp => hsym_ty.2 A hA v hv τ' (valAllSymTys_of_findSharedLoan? hf _ hp)

private theorem valMatchesLLBC_substSym_plain {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} {σ : LLBCSharp.SymId} {w : LLBCSharp.Val}
    {τ_σ : LLBCSharp.Ty} {hv_σ : HLLC.Val}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ)
    (hw_vml : ∀ v_llbc, OwnPlainValTy τ_σ v_llbc hv_σ → ValMatchesLLBC L S ρ w v_llbc hv_σ) :
    ∀ {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv_s : HLLC.Val},
      ValHasSymTy σ τ_σ v →
      ValMatchesLLBC L S ρ v u_pl hv_s →
      ValMatchesLLBC L S ρ (LLBCSharp.Val.substSym σ w v) u_pl hv_s
  | .lit _, _, _, _, h | .rawPtr _ _ _, _, _, _, h | .bot _, _, _, _, h | .loanMut _ _, _, _, _, h
  | .borrowShr _ _, _, _, _, h | .borrowRes _ _, _, _, _, h | .ignored _, _, _, _, h => by
    simpa [LLBCSharp.Val.substSym] using h
  | .sym σ' τ', u_pl, hv_s, hsym, h => by
    simp only [LLBCSharp.Val.substSym]; split
    next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hτ : τ' = τ_σ := hsym τ' (by simp [valAllSymTys, hc.1])
      subst hτ; rcases h with ⟨hlu, hpt, _⟩
      rw [hc.1, hρ] at hlu; cases hlu
      exact hw_vml u_pl hpt
    · exact h
  | .pair v₀ v₁, _, _, hsym, ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩ =>
    ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      valMatchesLLBC_substSym_plain hρ hw_vml (fun τ' hm => hsym τ' (by simp [valAllSymTys, hm])) hm₀,
      valMatchesLLBC_substSym_plain hρ hw_vml (fun τ' hm => hsym τ' (by simp [valAllSymTys, hm])) hm₁⟩
  | .left v _, _, _, hsym, ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩ =>
    ⟨u₀, τ', h₀, rfl, hsz, rfl,
      valMatchesLLBC_substSym_plain hρ hw_vml (fun τ'' hm => hsym τ'' (by simpa [valAllSymTys] using hm)) hm₀⟩
  | .right v _, _, _, hsym, ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩ =>
    ⟨u₀, τ', h₀, rfl, hsz, rfl,
      valMatchesLLBC_substSym_plain hρ hw_vml (fun τ'' hm => hsym τ'' (by simpa [valAllSymTys] using hm)) hm₀⟩
  | .borrowMut _ v, _, _, hsym, ⟨u₀, rfl, hm₀⟩ =>
    ⟨u₀, rfl, valMatchesLLBC_substSym_plain hρ hw_vml (fun τ'' hm => hsym τ'' (by simpa [valAllSymTys] using hm)) hm₀⟩
  | .loanShr _ v, _, _, hsym, ⟨hSℓ, hm₀⟩ =>
    ⟨hSℓ, valMatchesLLBC_substSym_plain hρ hw_vml (fun τ'' hm => hsym τ'' (by simpa [valAllSymTys] using hm)) hm₀⟩

private theorem OwnStateWith.substSym_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    {σ : LLBCSharp.SymId} {w : LLBCSharp.Val} {τ_σ : LLBCSharp.Ty} {hv_σ : HLLC.Val}
    (hw_bot : w.isBot = false) (hw_nob : valHasNoBorrowMutAndLoans w = true)
    (hw_mut : activeLoanMutTys w = []) (hw_bor : activeBorrowMutTys w = [])
    (hw_bshr : ∀ ℓ, w.containsBorrowShrRes ℓ = false)
    (hw_lshr : ∀ ℓ, w.containsLoanShr ℓ = false)
    (hw_lmut : ∀ ℓ, w.containsLoanMut ℓ = false)
    (hw_loan : ∀ ℓ, w.containsLoan ℓ = false)
    (hw_sh : ∀ ℓ, w.findSharedLoan? ℓ = none) (hw_ty : w.ty = τ_σ)
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ)
    (hw_eval : LLBCSharp.EvalVal (Ω.substSym σ w) ρ w (some hv_σ))
    (hw_vml : ∀ v_llbc, OwnPlainValTy τ_σ v_llbc hv_σ → ValMatchesLLBC L S ρ w v_llbc hv_σ)
    (hw_shr : ∀ (q_amb : PosFrac) a v_llbc, OwnPlainValTy τ_σ v_llbc hv_σ →
      shrValCellsN q_amb.val a v_llbc ⊢
        OwnShrPayload (GF := GF) L S ρ q_amb a FracMap.empty FracMap.empty w v_llbc hv_σ)
    (hw_own : ∀ v_llbc, OwnPlainValTy τ_σ v_llbc hv_σ →
      ⊢ OwnValLoanFrac (GF := GF) L S ρ FracMap.empty FracMap.empty w v_llbc hv_σ)
    (hsym_ty : StateHasSymTy Ω σ τ_σ) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ w) ρ := by
  unfold OwnStateWith
  iintro ⟨⟨%hno, %hnd, %hls, %hpool, %hres, %henv_l, %habs_l, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  have habs_map : (Ω.substSym σ w).abs = Ω.abs.map (LLBCSharp.RegionAbs.substSym σ w) := rfl
  isplitl []
  · ipureintro
    refine ⟨hno, ?_, hls, hpool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext⟩
    · rw [habs_map, List.map_map]; simpa [Function.comp_def, LLBCSharp.RegionAbs.substSym] using hnd
    · intro ℓ hc; exact hres ℓ ((state_containsLoanShr_substSym Ω hw_lshr ℓ).mp hc)
    · rintro ℓ ⟨id, v', hm, hc⟩
      rw [foldEnvFrac_substSym, foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym]
      rw [LLBCSharp.State.substSym_apply] at hm
      cases hget : Ω id with
      | none => change Option.map _ (Ω id) = some v' at hm; rw [hget] at hm; cases hm
      | some v =>
        change Option.map _ (Ω id) = some v' at hm; rw [hget] at hm; cases hm
        exact henv_l ℓ ⟨id, v, hget, (val_substSym_containsLoanShr hw_lshr ℓ v).symm.trans hc⟩
    · rintro ℓ A' hA' hc
      rw [foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym]
      rw [habs_map, List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
      simp only [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.substSym, List.any_map] at hc
      exact habs_l ℓ A hA (List.any_eq_true.mpr (by simpa [Function.comp_def, val_substSym_containsLoanShr hw_lshr] using hc))
    · intro ℓ q hq
      obtain ⟨hbor, hnl, hfq⟩ := hqt ℓ q hq
      refine ⟨(state_containsBorrowShrRes_substSym Ω hw_bshr ℓ).mpr hbor,
        fun hc => hnl ((state_containsLoanShr_substSym Ω hw_lshr ℓ).mp hc), ?_⟩
      rw [foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym]; exact hfq
    · intro ℓ hs
      rw [foldEnvFrac_substSym, habs_map, foldAbsFrac_substSym] at hs; exact hS ℓ hs
    · intro ℓ v_shr' hf'
      rw [state_findSharedLoanVal?_substSym Ω hw_sh ℓ, Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hnoShr_u, hm⟩ := hval ℓ v_shr hf
      exact ⟨u_pl, hv_s, hSℓ, hnoShr_u,
        valMatchesLLBC_substSym_plain hρ hw_vml (valHasSymTy_of_findSharedLoanVal? hsym_ty hf) hm⟩
    · intro ℓ u_pl hv_s hq0 hS_eq
      rcases hagree ℓ u_pl hv_s hq0 hS_eq with ⟨u, hfind, hev⟩
      refine ⟨LLBCSharp.Val.substSym σ w u, ?_, ?_⟩
      · rw [state_findSharedLoanVal?_substSym Ω hw_sh ℓ, hfind]; rfl
      · exact evalVal_substSym hw_sh hρ hw_eval (fun _ _ => rfl) hev
          (fun σ' hc => state_freshSym_of_findSharedLoanVal? hfind σ' hc) hv_s rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨(state_containsLoan_substSym Ω hw_loan ℓ).mpr hcl,
        fun hc => hns ((state_containsLoanShr_substSym Ω hw_lshr ℓ).mp hc),
        fun hc => hnm ((state_containsLoanMut_substSym Ω hw_lmut ℓ).mp hc), hLeq⟩
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · rw [show (Ω.substSym σ w).env = Std.PartialMap.map (LLBCSharp.Val.substSym σ w) Ω.env from rfl,
      BI.BigSepM.bigSepM_map]
    iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id v} hget => ?_) $$ Henv
    have hv_ty := hsym_ty.1 id v hget
    cases id with
    | var x =>
      dsimp only [OwnIdEntry, OwnVarEntry]
      iintro ⟨%bi, %v_llbc, %hv, ⟨%hb, %hbot⟩, Hpt, Hov⟩
      iexists bi, v_llbc, hv
      isplitl []
      · ipureintro; exact ⟨hb, fun hnb => hbot (by simpa [val_substSym_isBot hw_bot] using hnb)⟩
      isplitl [Hpt]; · iexact Hpt
      · iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v _ _ v_llbc hv hv_ty) $$ Hov
    | unnamed u =>
      dsimp only [OwnIdEntry, OwnAnonEntry]
      cases hu_pl : uMap u with
      | some u_pl =>
        dsimp only []
        iintro ⟨%v_llbc, %hv, %hbot, Hpt, Hov⟩
        iexists v_llbc, hv
        isplitl []
        · ipureintro; exact fun hnb => hbot (by simpa [val_substSym_isBot hw_bot] using hnb)
        isplitl [Hpt]; · iexact Hpt
        · iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v _ _ v_llbc hv hv_ty) $$ Hov
      | none =>
        dsimp only []
        iintro ⟨%v_llbc, %hv, ⟨%hnob, %hbot⟩, Hov⟩
        iexists v_llbc, hv
        isplitl []
        · ipureintro; exact ⟨by simpa [val_substSym_valHasNoBorrowMutAndLoans hw_nob v] using hnob,
            fun hnb => hbot (by simpa [val_substSym_isBot hw_bot] using hnb)⟩
        · iapply (ownValLoanFrac_substSym_plain hρ hw_shr hw_own v _ _ v_llbc hv hv_ty) $$ Hov
  isplitr [Hpool]
  · unfold OwnAbsList
    rw [habs_map, BI.BigSepL.bigSepL_map]
    iapply (BI.BigSepL.bigSepL_mono fun {k A} hlook => ?_) $$ Habs
    have hA := List.mem_of_getElem? hlook
    unfold OwnAbsEntry
    iintro ⟨#Hag, %v_back, %rawHeld, ⟨%hlu, %hreq⟩, Hraw, Hint⟩
    have hcon := OwnAbsEntry.congr_abs (GF := GF) (E := E) (prog_hllc := prog_hllc) (L := L) (S := S) (ρ := ρ)
      (q_req := fracsAbsReq A.absId) (f_out := fracsAbsOut A.absId)
      (A := A) (A' := LLBCSharp.RegionAbs.substSym σ w A) rfl ?_ ?_ ?_ ?_ ?_
    · rw [show (LLBCSharp.RegionAbs.substSym σ w A).absId = A.absId from rfl]
      unfold OwnAbsEntry at hcon
      rw [show (LLBCSharp.RegionAbs.substSym σ w A).absId = A.absId from rfl] at hcon
      iapply hcon
      isplitl []; · iexact Hag
      iexists v_back, rawHeld
      isplitl []; · ipureintro; exact ⟨hlu, hreq⟩
      · iframe Hraw Hint
    · simp only [regionAbsLoanMutTys, LLBCSharp.RegionAbs.substSym, List.flatMap_map]
      congr 1; funext v; exact val_substSym_activeLoanMutTys hw_mut v
    · simp only [regionAbsBorrowMutTys, LLBCSharp.RegionAbs.substSym]
      have hfm : ∀ vs, (∀ v ∈ vs, ValHasSymTy σ τ_σ v) →
          List.flatMap activeBorrowMutTys (vs.map (LLBCSharp.Val.substSym σ w)) = List.flatMap activeBorrowMutTys vs := by
        intro vs hvs; induction vs with
        | nil => rfl
        | cons v vs ih =>
          simp only [List.map_cons, List.flatMap_cons]
          rw [val_substSym_activeBorrowMutTys hw_bor hw_ty (hvs v List.mem_cons_self),
            ih fun v' hv' => hvs v' (List.mem_cons_of_mem v hv')]
      exact hfm A.vals (hsym_ty.2 A hA)
    · intro ℓ
      simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, LLBCSharp.RegionAbs.substSym, List.any_map]
      congr 1; funext v; exact val_substSym_containsBorrowShrRes hw_bshr ℓ v
    · intro ℓ hq
      simp only [LLBCSharp.RegionAbs.containsLoanShr, LLBCSharp.RegionAbs.substSym, List.any_map]
      have : ∃ x ∈ A.vals, x.containsLoanShr ℓ = true := List.any_eq_true.mp (hreq ℓ hq)
      simpa [Function.comp_def, val_substSym_containsLoanShr hw_lshr] using this
    · exact NestedShrTriple.map_of_le (ShrSkelLe.substSym (valHasNoLoanShr_of_valHasNoBorrowMutAndLoans hw_nob))
  · iexact Hpool

theorem OwnStateWith.substSym_sum_left {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    {σ σ₀ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty} {hv₀ : HLLC.Val}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some hv₀.inl)
    (hfr : Ω.FreshSym σ₀) (hne : σ ≠ σ₀)
    (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((LLBCSharp.Val.sym σ₀ τ₀).left τ₁))
        (ρ.set (LLBCSharp.symVar σ₀) hv₀) := by
  refine (OwnStateWith.set_fresh_symVar hv₀ hfr).trans ?_
  refine OwnStateWith.substSym_plain (hv_σ := hv₀.inl) rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl ?_ ?_ ?_ ?_ ?_ hsym_ty
  · rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (fun heq => absurd (symVar_inj_local heq) hne)]; exact hρ
  · exact .left τ₁ (by simpa [LLBCSharp.HLLCEnv.lookup?_set] using
      (LLBCSharp.EvalVal.sym (Ω := Ω.substSym σ ((LLBCSharp.Val.sym σ₀ τ₀).left τ₁))
        (ρ := ρ.set (LLBCSharp.symVar σ₀) hv₀) σ₀ τ₀))
  · intro v_llbc hpt
    rcases OwnPlainValTy.inv_sum_left hpt with ⟨v₀, τ₁_llbc, rfl, hsz₁, hpt₀⟩
    exact ⟨v₀, τ₁_llbc, hv₀, rfl, hsz₁, rfl, by simp [LLBCSharp.HLLCEnv.lookup?_set], hpt₀, OwnPlainValTy.sizeof_eq hpt₀⟩
  · intro q_amb a v_llbc hpt
    rcases OwnPlainValTy.inv_sum_left hpt with ⟨v₀, τ₁_llbc, rfl, hsz₁, hpt₀⟩
    dsimp only [shrValCellsN, OwnShrPayload]
    rw [show q_amb.val.here = Qnn.ofQp q_amb.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
      ← PosFrac.step_val]
    iintro ⟨Htag, Hc, Hpad⟩
    iexists v₀, τ₁_llbc, hv₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz₁, rfl⟩
    iframe Htag Hpad
    isplitl []
    · ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set], hpt₀, OwnPlainValTy.sizeof_eq hpt₀, rfl, rfl⟩
    · iexact Hc
  · intro v_llbc hpt
    rcases OwnPlainValTy.inv_sum_left hpt with ⟨v₀, τ₁_llbc, rfl, hsz₁, hpt₀⟩
    dsimp only [OwnValLoanFrac]
    iexists v₀, τ₁_llbc, hv₀
    isplitl []; · ipureintro; exact ⟨rfl, hsz₁, rfl⟩
    · ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set], hpt₀, OwnPlainValTy.sizeof_eq hpt₀, rfl, rfl⟩

theorem OwnStateWith.substSym_sum_right {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    {σ σ₁ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty} {hv₁ : HLLC.Val}
    (hρ : ρ.lookup? (LLBCSharp.symVar σ) = some hv₁.inr)
    (hfr : Ω.FreshSym σ₁) (hne : σ ≠ σ₁)
    (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁)) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((LLBCSharp.Val.sym σ₁ τ₁).right τ₀))
        (ρ.set (LLBCSharp.symVar σ₁) hv₁) := by
  refine (OwnStateWith.set_fresh_symVar hv₁ hfr).trans ?_
  refine OwnStateWith.substSym_plain (hv_σ := hv₁.inr) rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl ?_ ?_ ?_ ?_ ?_ hsym_ty
  · rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (fun heq => absurd (symVar_inj_local heq) hne)]; exact hρ
  · exact .right τ₀ (by simpa [LLBCSharp.HLLCEnv.lookup?_set] using
      (LLBCSharp.EvalVal.sym (Ω := Ω.substSym σ ((LLBCSharp.Val.sym σ₁ τ₁).right τ₀))
        (ρ := ρ.set (LLBCSharp.symVar σ₁) hv₁) σ₁ τ₁))
  · intro v_llbc hpt
    rcases OwnPlainValTy.inv_sum_right hpt with ⟨v₁, τ₀_llbc, rfl, hsz₀, hpt₁⟩
    exact ⟨v₁, τ₀_llbc, hv₁, rfl, hsz₀, rfl, by simp [LLBCSharp.HLLCEnv.lookup?_set], hpt₁, OwnPlainValTy.sizeof_eq hpt₁⟩
  · intro q_amb a v_llbc hpt
    rcases OwnPlainValTy.inv_sum_right hpt with ⟨v₁, τ₀_llbc, rfl, hsz₀, hpt₁⟩
    dsimp only [shrValCellsN, OwnShrPayload]
    rw [show q_amb.val.here = Qnn.ofQp q_amb.here from rfl, pointsToCellQnn_ofQp, pointsToSizedSliceQnn_ofQp,
      ← PosFrac.step_val]
    iintro ⟨Htag, Hc, Hpad⟩
    iexists v₁, τ₀_llbc, hv₁
    isplitl []; · ipureintro; exact ⟨rfl, hsz₀, rfl⟩
    iframe Htag Hpad
    isplitl []
    · ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set], hpt₁, OwnPlainValTy.sizeof_eq hpt₁, rfl, rfl⟩
    · iexact Hc
  · intro v_llbc hpt
    rcases OwnPlainValTy.inv_sum_right hpt with ⟨v₁, τ₀_llbc, rfl, hsz₀, hpt₁⟩
    dsimp only [OwnValLoanFrac]
    iexists v₁, τ₀_llbc, hv₁
    isplitl []; · ipureintro; exact ⟨rfl, hsz₀, rfl⟩
    · ipureintro; exact ⟨by simp [LLBCSharp.HLLCEnv.lookup?_set], hpt₁, OwnPlainValTy.sizeof_eq hpt₁, rfl, rfl⟩

private theorem state_lookup_var_root {Ω : LLBCSharp.State} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {u : LLBCSharp.Val} (hr : LLBCSharp.ResolvePlace Ω .mut p h) (hlook : Ω.lookup h = some u) :
    ∃ v_root, Ω.get? (.var p.rootVar) = some v_root ∧
      v_root.lookup (holeToValHole h) = some u ∧
      (toLLBCValHole (holeToValHole h)).insideSharedValue = false := by
  have hf := resolvePlace_owned_hole_facts hr (by decide)
  have hroot_id : Hole.ofRoot h.root = .id (.var p.rootVar) := by rw [hf.1]; rfl
  rw [State.lookup_eq_root_valLookup, hroot_id] at hlook
  cases hget : Ω.get? (.var p.rootVar) with
  | none =>
    have hb : (Ω.lookup (.id (.var p.rootVar))) = none := hget
    rw [hb, Option.bind_none] at hlook; cases hlook
  | some v_root =>
    have hb : Ω.lookup (.id (.var p.rootVar)) = some v_root := hget
    rw [hb, Option.bind_some] at hlook
    refine ⟨v_root, rfl, hlook, ?_⟩
    rw [toLLBCValHole_insideSharedValue]; exact hf.2

private theorem OwnValLoanFrac.lookup_peek {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {v u : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val}
    {vh : LLBCSharp.ValHole} (hlook : v.lookup vh = some u)
    (hnotShr : vh.insideSharedValue = Bool.false) :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hv ⊢
      ∃ u_llbc hu fb_u fl_u,
        ⌜v_llbc.lookup (toLLBCValHole vh) = some u_llbc ∧ hllcValLookup? hv vh = some hu⌝ ∗
        OwnValLoanFrac L S ρ fb_u fl_u u u_llbc hu ∗
        (OwnValLoanFrac L S ρ fb_u fl_u u u_llbc hu -∗ OwnValLoanFrac L S ρ fb fl v v_llbc hv) := by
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
  rw [hllcValUpdate?_self hv vh hlh] at hh_upd'; cases hh_upd'
  rw [← hfb, ← hfl]; iexact Hv'

private theorem ownValLoanFrac_left_tag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv} {fb fl : FracMap}
    {v : LLBCSharp.Val} {τ₁ : LLBCSharp.Ty} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (v.left τ₁) u_llbc hu ⊢
      ⌜∃ (v_in : LLBC.Val) (τ₁_llbc : LLBC.Ty), u_llbc = v_in.left τ₁_llbc⌝ ∗
        OwnValLoanFrac (GF := GF) L S ρ fb fl (v.left τ₁) u_llbc hu := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%v₀, %τ₁_l, %hv₀, ⟨%h1, %h2, %h3⟩, H0⟩
  isplitl []
  · ipureintro; exact ⟨v₀, τ₁_l, h1⟩
  · iexists v₀, τ₁_l, hv₀
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3⟩
    · iexact H0

private theorem ownValLoanFrac_right_tag {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv} {fb fl : FracMap}
    {v : LLBCSharp.Val} {τ₀ : LLBCSharp.Ty} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (v.right τ₀) u_llbc hu ⊢
      ⌜∃ (v_in : LLBC.Val) (τ₀_llbc : LLBC.Ty), u_llbc = v_in.right τ₀_llbc⌝ ∗
        OwnValLoanFrac (GF := GF) L S ρ fb fl (v.right τ₀) u_llbc hu := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%v₀, %τ₀_l, %hv₀, ⟨%h1, %h2, %h3⟩, H0⟩
  isplitl []
  · ipureintro; exact ⟨v₀, τ₀_l, h1⟩
  · iexists v₀, τ₀_l, hv₀
    isplitl []
    · ipureintro; exact ⟨h1, h2, h3⟩
    · iexact H0

theorem stmt_matchSum_left_noShr_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v : LLBCSharp.Val} {τ₁ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hr : LLBCSharp.ResolvePlace Ω .mut p h)
    (hlook : Ω.lookup h = some (v.left τ₁))
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env s₀) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (LLBCSharp.ofSymbolicPlace p) s₀ s₁)) @ s ; E [{ Φ }] := by
  rcases state_lookup_var_root hr hlook with ⟨v_root, hroot, hv_look, hns⟩
  have hns_vh : (holeToValHole h).insideSharedValue = false := by
    rwa [toLLBCValHole_insideSharedValue] at hns
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst0
  icases (OwnIntermWith.focus_var_env henv hroot) $$ Hst0 with
    ⟨%bi, %v_llbc, %hv_root, ⟨_, %henv_eq, _⟩, Hpt, Hov, Hrestore_st⟩
  icases (OwnValLoanFrac.lookup_peek hv_look hns_vh) $$ Hov with
    ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hllbc_look, _⟩, Hu, Hrestore_val⟩
  ihave ⟨%heq_u, Hu⟩ := ownValLoanFrac_left_tag $$ Hu
  rcases heq_u with ⟨v_in, τ₁_llbc, rfl⟩
  ihave Hov : OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root $$ [Hrestore_val Hu]
  · iapply Hrestore_val; iexact Hu
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  rw [show (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hroot henv_eq) $$ Hinv Hpt Hov
  iintro %a Hha Hpt Hov
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (LLBC.Iris.twp_sum_tag_left hsub hllbc_look hns) $$ Hinv Hha Hpt
  iintro Hpt
  iapply PL.Iris.twp_ite_false
  ihave Hst0' : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hrestore_st Hpt Hov]
  · iapply Hrestore_st; iframe Hpt Hov
  ihave Hst' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst0']
  · iapply (OwnIntermWith.to_state hL_ext_dom); iexact Hst0'
  iapply Hcont; iexact Hst'

theorem stmt_matchSum_right_noShr_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v : LLBCSharp.Val} {τ₀ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hr : LLBCSharp.ResolvePlace Ω .mut p h)
    (hlook : Ω.lookup h = some (v.right τ₀))
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env s₁) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (LLBCSharp.ofSymbolicPlace p) s₀ s₁)) @ s ; E [{ Φ }] := by
  rcases state_lookup_var_root hr hlook with ⟨v_root, hroot, hv_look, hns⟩
  have hns_vh : (holeToValHole h).insideSharedValue = false := by
    rwa [toLLBCValHole_insideSharedValue] at hns
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst0
  icases (OwnIntermWith.focus_var_env henv hroot) $$ Hst0 with
    ⟨%bi, %v_llbc, %hv_root, ⟨_, %henv_eq, _⟩, Hpt, Hov, Hrestore_st⟩
  icases (OwnValLoanFrac.lookup_peek hv_look hns_vh) $$ Hov with
    ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hllbc_look, _⟩, Hu, Hrestore_val⟩
  ihave ⟨%heq_u, Hu⟩ := ownValLoanFrac_right_tag $$ Hu
  rcases heq_u with ⟨v_in, τ₀_llbc, rfl⟩
  ihave Hov : OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root $$ [Hrestore_val Hu]
  · iapply Hrestore_val; iexact Hu
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  rw [show (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hroot henv_eq) $$ Hinv Hpt Hov
  iintro %a Hha Hpt Hov
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (LLBC.Iris.twp_sum_tag_right hsub hllbc_look hns) $$ Hinv Hha Hpt
  iintro Hpt
  iapply (PL.Iris.twp_ite_true (n := 1) (by decide))
  ihave Hst0' : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hrestore_st Hpt Hov]
  · iapply Hrestore_st; iframe Hpt Hov
  ihave Hst' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst0']
  · iapply (OwnIntermWith.to_state hL_ext_dom); iexact Hst0'
  iapply Hcont; iexact Hst'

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

private theorem ownValLoanFrac_sym_inv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv} {fb fl : FracMap}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.sym σ τ) u_llbc hu ⊢
      ⌜ρ.lookup? (LLBCSharp.symVar σ) = some hu ∧ OwnPlainValTy τ u_llbc hu⌝ ∗
        OwnValLoanFrac (GF := GF) L S ρ fb fl (.sym σ τ) u_llbc hu := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%h1, %h2, %h3, %h4, %h5⟩
  isplitl []
  · ipureintro; exact ⟨h1, h2⟩
  · ipureintro; exact ⟨h1, h2, h3, h4, h5⟩

theorem stmt_matchSum_sym_noShr_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {σ σ₀ σ₁ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hr : LLBCSharp.ResolvePlace Ω .mut p h)
    (hlook : Ω.lookup h = some (.sym σ (τ₀.sum τ₁)))
    (hfr₀ : Ω.FreshSym σ₀) (hfr₁ : Ω.FreshSym σ₁)
    (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁))
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (∀ (hv₀ : HLLC.Val),
        ⌜∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translatePlace Ω p).matchSum
                (LLBCSharp.symVar σ₀) e₀ (LLBCSharp.symVar σ₁) e₁).substMany ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (e₀.substMany (ρ.set (LLBCSharp.symVar σ₀) hv₀)) Ψ⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((LLBCSharp.Val.sym σ₀ τ₀).left τ₁))
          (ρ.set (LLBCSharp.symVar σ₀) hv₀) -∗
        WP (LLBC.Iris.toRuntimeStmt env s₀) @ s ; E [{ Φ }]) -∗
      (∀ (hv₁ : HLLC.Val),
        ⌜∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translatePlace Ω p).matchSum
                (LLBCSharp.symVar σ₀) e₀ (LLBCSharp.symVar σ₁) e₁).substMany ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (e₁.substMany (ρ.set (LLBCSharp.symVar σ₁) hv₁)) Ψ⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((LLBCSharp.Val.sym σ₁ τ₁).right τ₀))
          (ρ.set (LLBCSharp.symVar σ₁) hv₁) -∗
        WP (LLBC.Iris.toRuntimeStmt env s₁) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (LLBCSharp.ofSymbolicPlace p) s₀ s₁)) @ s ; E [{ Φ }] := by
  rcases state_lookup_var_root hr hlook with ⟨v_root, hroot, hv_look, hns⟩
  have hns_vh : (holeToValHole h).insideSharedValue = false := by
    rwa [toLLBCValHole_insideSharedValue] at hns
  have hnotfr : ¬ Ω.FreshSym σ := fun hfr =>
    hfr (Or.inl ⟨.var p.rootVar, v_root, hroot,
      val_containsSym_of_lookup (holeToValHole h) hv_look (by simp [LLBCSharp.Val.containsSym])⟩)
  have hne₀ : σ ≠ σ₀ := fun heq => hnotfr (heq ▸ hfr₀)
  have hne₁ : σ ≠ σ₁ := fun heq => hnotfr (heq ▸ hfr₁)
  have hnb_root : v_root.isBot = false := val_isBot_false_of_lookup hv_look rfl
  iintro Hst Hcont₀ Hcont₁
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst0
  icases (OwnIntermWith.focus_var_env henv hroot) $$ Hst0 with
    ⟨%bi, %v_llbc, %hv_root, ⟨_, %henv_eq, %hroot_lu⟩, Hpt, Hov, Hrestore_st⟩
  have hρ_root := hroot_lu hnb_root
  ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hov
  obtain ⟨hu_tr, hhu_tr, hwp_pl⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog_hllc hm_root
    (EnvStepRel.refl Ω) hr (by decide) hroot hlook rfl (fun _ _ h => by cases h) hρ_root hρ_root (fun _ _ => rfl)
  icases (OwnValLoanFrac.lookup_peek hv_look hns_vh) $$ Hov with
    ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hllbc_look, %hhu_look⟩, Hu, Hrestore_val⟩
  have hhu_eq : hu_tr = hu := by rw [hhu_tr] at hhu_look; cases hhu_look; rfl
  subst hhu_eq
  ihave ⟨%hsym_info, Hu⟩ := ownValLoanFrac_sym_inv $$ Hu
  rcases hsym_info with ⟨hρ_σ, hpt⟩
  ihave Hov : OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root $$ [Hrestore_val Hu]
  · iapply Hrestore_val; iexact Hu
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  rw [show (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hroot henv_eq) $$ Hinv Hpt Hov
  iintro %a Hha Hpt Hov
  dsimp only [PL.Iris.EctxItem.fillItem]
  rcases OwnPlainValTy.inv_sum hpt with
    ⟨u_llbc₀, τ₁_llbc, hv₀, rfl, rfl, _, _, _⟩ | ⟨u_llbc₁, τ₀_llbc, hv₁, rfl, rfl, _, _, _⟩
  · iapply (LLBC.Iris.twp_sum_tag_left hsub hllbc_look hns) $$ Hinv Hha Hpt
    iintro Hpt
    iapply PL.Iris.twp_ite_false
    ihave Hst' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Hrestore_st Hpt Hov]
    · iapply (OwnIntermWith.to_state hL_ext_dom); iapply Hrestore_st; iframe Hpt Hov
    ihave Hst_l := (OwnStateWith.substSym_sum_left hρ_σ hfr₀ hne₀ hsym_ty) $$ Hst'
    iapply Hcont₀ $$ %hv₀ [] Hst_l
    ipureintro; intro e₀ e₁ Ψ; exact wp_substMany_matchSum_translatePlace_inl Ω p σ₀ σ₁ e₀ e₁ hwp_pl Ψ
  · iapply (LLBC.Iris.twp_sum_tag_right hsub hllbc_look hns) $$ Hinv Hha Hpt
    iintro Hpt
    iapply (PL.Iris.twp_ite_true (n := 1) (by decide))
    ihave Hst' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Hrestore_st Hpt Hov]
    · iapply (OwnIntermWith.to_state hL_ext_dom); iapply Hrestore_st; iframe Hpt Hov
    ihave Hst_r := (OwnStateWith.substSym_sum_right hρ_σ hfr₁ hne₁ hsym_ty) $$ Hst'
    iapply Hcont₁ $$ %hv₁ [] Hst_r
    ipureintro; intro e₀ e₁ Ψ; exact wp_substMany_matchSum_translatePlace_inr Ω p σ₀ σ₁ e₀ e₁ hwp_pl Ψ

private theorem tmpAssnVar_ne_tmpVar (i j : Nat) :
    LLBCSharp.tmpAssnVar i ≠ LLBCSharp.tmpVar j := by
  intro h
  have h1 := congrArg String.toList h
  simp only [LLBCSharp.tmpAssnVar, LLBCSharp.tmpVar, String.toList_append, String.toList_ofList] at h1
  cases j with
  | zero => simp at h1
  | succ j' => simp [List.replicate_succ] at h1

private theorem tmpAssnVar_ne_progVar (i : Nat) (x : LLBC.Var) :
    LLBCSharp.tmpAssnVar i ≠ LLBCSharp.progVar x := by
  intro h; have h1 := congrArg String.toList h
  simp [LLBCSharp.tmpAssnVar, LLBCSharp.progVar] at h1

private theorem tmpAssnVar_ne_anonVar (i : Nat) (u : LLBCSharp.Unnamed) :
    LLBCSharp.tmpAssnVar i ≠ LLBCSharp.anonVar u := by
  intro h; have h1 := congrArg String.toList h
  simp [LLBCSharp.tmpAssnVar, LLBCSharp.anonVar] at h1

private theorem tmpAssnVar_ne_symVar (i : Nat) (σ : LLBCSharp.SymId) :
    LLBCSharp.tmpAssnVar i ≠ LLBCSharp.symVar σ := by
  intro h; have h1 := congrArg String.toList h
  simp [LLBCSharp.tmpAssnVar, LLBCSharp.symVar] at h1

private theorem tmpAssnVar_ne_backVar (i : Nat) (aid : LLBCSharp.AbsId) :
    LLBCSharp.tmpAssnVar i ≠ LLBCSharp.backVar aid := by
  intro h; have h1 := congrArg String.toList h
  simp [LLBCSharp.tmpAssnVar, LLBCSharp.backVar] at h1

private theorem anonVar_ne_progVar (u : LLBCSharp.Unnamed) (x : LLBC.Var) :
    LLBCSharp.anonVar u ≠ LLBCSharp.progVar x := by
  intro h; have h1 := congrArg String.toList h
  simp [LLBCSharp.anonVar, LLBCSharp.progVar] at h1

private theorem anonVar_ne_tmpVar (u : LLBCSharp.Unnamed) (i : Nat) :
    LLBCSharp.anonVar u ≠ LLBCSharp.tmpVar i := by
  intro h; have h1 := congrArg String.toList h
  simp [LLBCSharp.anonVar, LLBCSharp.tmpVar] at h1

private theorem anonVar_ne_backVar (u : LLBCSharp.Unnamed) (aid : LLBCSharp.AbsId) :
    LLBCSharp.anonVar u ≠ LLBCSharp.backVar aid := by
  intro h; have h1 := congrArg String.toList h
  simp [LLBCSharp.anonVar, LLBCSharp.backVar] at h1

private theorem valMatchesLLBC_valLiveAgree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv} :
    ∀ {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val},
      ValMatchesLLBC L S ρ v u_pl hv → LLBCSharp.ValLiveAgree v hv hv
  | .lit l, _, hv, _ => .lit l hv
  | .rawPtr bi off τ, _, hv, _ => .rawPtr bi off τ hv
  | .sym σ τ, _, hv, _ => .sym σ τ hv
  | .bot τ, _, hv, _ => .bot τ hv hv
  | .loanMut ℓ τ, _, hv, _ => .loanMut ℓ τ hv hv
  | .ignored τ, _, hv, _ => .ignored τ hv hv
  | .borrowShr ℓ τ, _, hv, _ => .borrowShr ℓ τ hv
  | .borrowRes ℓ τ, _, hv, _ => .borrowRes ℓ τ hv
  | .pair _ _, _, _, ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩ =>
    .pair (valMatchesLLBC_valLiveAgree hm₀) (valMatchesLLBC_valLiveAgree hm₁)
  | .left _ τ₁, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .left τ₁ (valMatchesLLBC_valLiveAgree hm₀)
  | .right _ τ₀, _, _, ⟨_, _, _, _, _, rfl, hm₀⟩ => .right τ₀ (valMatchesLLBC_valLiveAgree hm₀)
  | .borrowMut ℓ _, _, _, ⟨_, _, hm₀⟩ => .borrowMut ℓ (valMatchesLLBC_valLiveAgree hm₀)
  | .loanShr ℓ _, _, _, ⟨_, hm₀⟩ => .loanShr ℓ (valMatchesLLBC_valLiveAgree hm₀)

private theorem ownValFrac_valLiveAgree {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv}
    (v : LLBCSharp.Val) (f : FracMap) (v_llbc : LLBC.Val) (hv : HLLC.Val) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜LLBCSharp.ValLiveAgree v hv hv⌝ ∗ OwnValFrac (GF := GF) L S ρ f v v_llbc hv := by
  iintro H
  ihave %hm := OwnValFrac.valMatchesLLBC $$ H
  isplitl []; · ipureintro; exact valMatchesLLBC_valLiveAgree hm
  · iexact H

private theorem valMatchesLLBC_bindValSymsEnv_agree {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv} :
    ∀ {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val} (ρ' : LLBCSharp.HLLCEnv),
      ValMatchesLLBC L S ρ v u_pl hv →
      (∀ σ, σ ∈ v.allSyms →
        (LLBCSharp.bindValSymsEnv v hv ρ').lookup? (LLBCSharp.symVar σ) = ρ.lookup? (LLBCSharp.symVar σ)) ∧
      (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) →
        (LLBCSharp.bindValSymsEnv v hv ρ').lookup? y = ρ'.lookup? y)
  | .lit _, _, _, _, _ | .rawPtr _ _ _, _, _, _, _ | .bot _, _, _, _, _ | .loanMut _ _, _, _, _, _
  | .borrowShr _ _, _, _, _, _ | .borrowRes _ _, _, _, _, _ | .ignored _, _, _, _, _ =>
    ⟨fun _ h => by simp [LLBCSharp.Val.allSyms] at h, fun _ _ => rfl⟩
  | .sym σ' _, _, _, _, ⟨h1, _, _⟩ => by
    simp only [LLBCSharp.Val.allSyms, List.mem_singleton, LLBCSharp.bindValSymsEnv]
    refine ⟨fun σ hs => ?_, fun y hy => ?_⟩
    · cases hs; simp [LLBCSharp.HLLCEnv.lookup?_set]; exact h1.symm
    · rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (fun heq => absurd heq (hy σ' rfl))]
  | .pair v₀ v₁, _, _, ρ', ⟨_, _, hv₀, _, _, rfl, hm₀, hm₁⟩ => by
    have ha₀ := valMatchesLLBC_bindValSymsEnv_agree ρ' hm₀
    have ha₁ := valMatchesLLBC_bindValSymsEnv_agree (LLBCSharp.bindValSymsEnv v₀ hv₀ ρ') hm₁
    simp only [LLBCSharp.Val.allSyms, List.mem_append, LLBCSharp.bindValSymsEnv]
    refine ⟨fun σ hm => ?_, fun y hy => ?_⟩
    · by_cases h1m : σ ∈ v₁.allSyms
      · exact ha₁.1 σ h1m
      · exact (ha₁.2 (LLBCSharp.symVar σ) fun σ' hm' heq => h1m (symVar_inj_local heq ▸ hm')).trans
          (ha₀.1 σ (hm.resolve_right h1m))
    · exact (ha₁.2 y fun σ hm => hy σ (Or.inr hm)).trans (ha₀.2 y fun σ hm => hy σ (Or.inl hm))
  | .left _ _, _, _, ρ', ⟨_, _, _, _, _, rfl, hm₀⟩ => by
    simpa [LLBCSharp.Val.allSyms, LLBCSharp.bindValSymsEnv] using valMatchesLLBC_bindValSymsEnv_agree ρ' hm₀
  | .right _ _, _, _, ρ', ⟨_, _, _, _, _, rfl, hm₀⟩ => by
    simpa [LLBCSharp.Val.allSyms, LLBCSharp.bindValSymsEnv] using valMatchesLLBC_bindValSymsEnv_agree ρ' hm₀
  | .borrowMut _ _, _, _, ρ', ⟨_, _, hm₀⟩ => by
    simpa [LLBCSharp.Val.allSyms, LLBCSharp.bindValSymsEnv] using valMatchesLLBC_bindValSymsEnv_agree ρ' hm₀
  | .loanShr _ _, _, _, ρ', ⟨_, hm₀⟩ => by
    simpa [LLBCSharp.Val.allSyms, LLBCSharp.bindValSymsEnv] using valMatchesLLBC_bindValSymsEnv_agree ρ' hm₀

private theorem ownValFrac_bindValSymsEnv_agree {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv}
    (v : LLBCSharp.Val) (f : FracMap) (v_llbc : LLBC.Val) (hv : HLLC.Val) (ρ' : LLBCSharp.HLLCEnv) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜(∀ σ, σ ∈ v.allSyms →
            (LLBCSharp.bindValSymsEnv v hv ρ').lookup? (LLBCSharp.symVar σ) = ρ.lookup? (LLBCSharp.symVar σ)) ∧
       (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) →
            (LLBCSharp.bindValSymsEnv v hv ρ').lookup? y = ρ'.lookup? y)⌝ ∗
        OwnValFrac (GF := GF) L S ρ f v v_llbc hv := by
  iintro H
  ihave %hm := OwnValFrac.valMatchesLLBC $$ H
  isplitl []; · ipureintro; exact valMatchesLLBC_bindValSymsEnv_agree ρ' hm
  · iexact H

private theorem copyValEnv_valHasNoLoanShr {m : LLBCSharp.SymMode} {S : LLBCSharp.EnvState}
    {v v' : LLBCSharp.Val} {ρ' : LLBCSharp.HLLCEnv} (h : LLBCSharp.CopyValEnv m S v v' ρ') :
    valHasNoLoanShr v' = true := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => simpa [valHasNoLoanShr] using ih
  | pair _ _ _ ih₀ ih₁ => simp [valHasNoLoanShr, ih₀, ih₁]

private theorem evalOpEnvNoShr_valHasNoLoanShr {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : EvalOpEnvNoShr m S₀ op v S₁) :
    valHasNoLoanShr v = true := by
  induction h with
  | const _ _ => rfl
  | move _ _ hm _ _ => exact (canTakeMutBor_props hm).2.1
  | copy _ _ _ _ hc => exact copyValEnv_valHasNoLoanShr hc
  | sumLeft _ ih | sumRight _ ih => simpa [valHasNoLoanShr] using ih
  | pair _ _ _ ih₀ ih₁ => simp [valHasNoLoanShr, ih₀, ih₁]

private theorem evalRvalEnvNoShr_rho_and_noLoanShr {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S₀ rv v S₁) :
    valHasNoLoanShr v = true ∧
      (rvalBindsSyms rv = false →
        S₁.ρ = S₀.ρ ∧ ∀ σ, v.containsSym σ = true → S₀.Ω.containsSym σ) := by
  cases h with
  | op hop =>
    exact ⟨evalOpEnvNoShr_valHasNoLoanShr hop, fun hf => by cases hf⟩
  | unOpNeg _ | unOpNot _ | binOpAdd _ _ | binOpSub _ _ | binOpMul _ _ | binOpLe _ _ | binOpEq _ _
  | unOpNegSym _ _ _ | unOpNotSym _ _ _ | binOpArithSym _ _ _ _ _ _ _ _ _ _ | binOpCmpSym _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨rfl, fun hf => by cases hf⟩
  | mutBorrow hr hl hc _ _ _ _ =>
    refine ⟨(canTakeMutBor_props hc).2.1, fun _ => ⟨rfl, fun σ hs => ?_⟩⟩
    rcases state_lookup_var_root hr hl with ⟨v_root, hroot, hv_look, _⟩
    exact Or.inl ⟨.var _, v_root, hroot,
      val_containsSym_of_lookup (holeToValHole _) hv_look (by simpa [LLBCSharp.Val.containsSym] using hs)⟩

private theorem val_containsSym_iff_mem_allSyms {σ : LLBCSharp.SymId} :
    ∀ (v : LLBCSharp.Val), v.containsSym σ = true ↔ σ ∈ v.allSyms
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => by
    simp [LLBCSharp.Val.containsSym, LLBCSharp.Val.allSyms]
  | .sym σ' _ => by
    simp only [LLBCSharp.Val.containsSym, LLBCSharp.Val.allSyms, List.mem_singleton]
    exact beq_iff_eq
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => by
    simp only [LLBCSharp.Val.containsSym, LLBCSharp.Val.allSyms]
    exact val_containsSym_iff_mem_allSyms v
  | .pair v₀ v₁ => by
    simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true, LLBCSharp.Val.allSyms, List.mem_append]
    rw [val_containsSym_iff_mem_allSyms v₀, val_containsSym_iff_mem_allSyms v₁]

private theorem evalVal_congr_state_env {Ω Ω' : LLBCSharp.State} {ρ ρ' : LLBCSharp.HLLCEnv}
    (hfind_eq : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    (hρ_agree : ∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (LLBCSharp.symVar σ) = ρ.lookup? (LLBCSharp.symVar σ))
    {u : LLBCSharp.Val} {hv? : Option HLLC.Val} (heval : LLBCSharp.EvalVal Ω ρ u hv?) :
    (∀ σ, u.containsSym σ = true → ¬ Ω.FreshSym σ) →
    ∀ hv, hv? = some hv → LLBCSharp.EvalVal Ω' ρ' u (some hv) := by
  induction heval with
  | lit l => intro _ hv hs; cases hs; exact .lit l
  | rawPtr bi off τ => intro _ hv hs; cases hs; exact .rawPtr bi off τ
  | bot _ | loanMut _ _ | ignored _ => intro _ hv hs; cases hs
  | sym σ' τ' =>
    intro hu hv hs
    have hfr := hu σ' (by simp [LLBCSharp.Val.containsSym])
    have hlu : ρ'.lookup? (LLBCSharp.symVar σ') = some hv := (hρ_agree σ' hfr).trans hs
    simpa [hlu] using (LLBCSharp.EvalVal.sym (Ω := Ω') (ρ := ρ') σ' τ')
  | pair _ _ ih₀ ih₁ =>
    intro hu hv hs
    dsimp only [LLBCSharp.pairHLLCOpt] at hs; split at hs
    · cases hs
      exact .pair (ih₀ (fun σ' hc => hu σ' (by simp [LLBCSharp.Val.containsSym, hc])) _ rfl)
        (ih₁ (fun σ' hc => hu σ' (by simp [LLBCSharp.Val.containsSym, hc])) _ rfl)
    · cases hs
  | left τ _ ih =>
    intro hu hv hs
    rcases Option.map_eq_some_iff.mp hs with ⟨hv₀, h0, rfl⟩
    exact .left τ (ih hu _ h0)
  | right τ _ ih =>
    intro hu hv hs
    rcases Option.map_eq_some_iff.mp hs with ⟨hv₁, h0, rfl⟩
    exact .right τ (ih hu _ h0)
  | borrowMut ℓ _ ih => intro hu hv hs; exact .borrowMut ℓ (ih hu hv hs)
  | loanShr ℓ _ ih => intro hu hv hs; exact .loanShr ℓ (ih hu hv hs)
  | borrowShr τ hfind _ ih =>
    intro _ hv hs
    exact .borrowShr τ (by rw [hfind_eq]; exact hfind)
      (ih (fun σ' hc => state_freshSym_of_findSharedLoanVal? hfind σ' hc) hv hs)
  | borrowRes τ hfind _ ih =>
    intro _ hv hs
    exact .borrowRes τ (by rw [hfind_eq]; exact hfind)
      (ih (fun σ' hc => state_freshSym_of_findSharedLoanVal? hfind σ' hc) hv hs)

private theorem stateF_delete_insert (m : LLBCSharp.StateF LLBCSharp.Val)
    (k : LLBCSharp.Ident) (v : LLBCSharp.Val) :
    Iris.Std.delete (Iris.Std.insert m k v) k = Iris.Std.delete m k := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k'
  change Iris.Std.get? (Iris.Std.delete (Iris.Std.insert m k v) k) k' =
    Iris.Std.get? (Iris.Std.delete m k) k'
  by_cases hk : k = k'
  · simp [Iris.Std.LawfulPartialMap.get?_delete, hk]
  · simp [Iris.Std.LawfulPartialMap.get?_delete, Iris.Std.get?_insert_ne hk, hk]

private theorem OwnIntermWith.focus_var_update_and_set_env {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {x : LLBC.Var} {v_root : LLBCSharp.Val}
    (hroot : Ω.get? (.var x) = some v_root) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
        ∀ w f_w f_held' ρ',
          ⌜(∀ ℓ, w.containsLoanShr ℓ = v_root.containsLoanShr ℓ) ∧
            (∀ ℓ, w.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ) ∧
            (∀ ℓ, w.containsLoanMut ℓ = Bool.true → v_root.containsLoanMut ℓ = Bool.true) ∧
            f_held'.add f_w = f_held.add (fracsEnv (.var x)) ∧
            ρ'.NoTmpVars ∧
            (∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (LLBCSharp.symVar σ) = ρ.lookup? (LLBCSharp.symVar σ)) ∧
            (∀ id u, Ω.get? id = some u → id ≠ .var x → u.isBot = false →
              ρ'.lookup? (LLBCSharp.identToHLLC id) = ρ.lookup? (LLBCSharp.identToHLLC id)) ∧
            (∀ A, A ∈ Ω.abs → ρ'.lookup? (LLBCSharp.backVar A.absId) = ρ.lookup? (LLBCSharp.backVar A.absId))⌝ -∗
          OwnIdEntry L S ρ' uMap bMap (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv (.var x) w -∗
          OwnIntermWith E prog_hllc L S uMap bMap (fun id' => if id' == .var x then f_w else fracsEnv id') loanFracsEnv
            fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool L_ext S_ext (Ω.set (.var x) w) ρ' := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hpool, %hres, %henv_l, %habs_l, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).mp $$ Henv with ⟨Hx, Hrest⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx with ⟨Hx, %hiff_old⟩
  isplitl [Hx]; · iexact Hx
  iintro %w %f_w %f_held' %ρ' ⟨%hw_lshr, %hw_find, %hw_lmut, %hf_eq, %hno', %hsym_eq, %hid_eq, %hback_eq⟩ Hw
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hw with ⟨Hw, %hiff_new⟩
  have hiff_w : ∀ ℓ', (f_w ℓ').isSome = w.containsBorrowShrRes ℓ' := fun ℓ' => by simpa using hiff_new ℓ'
  have hf_tot := fracMap_set_var_conserve_tail (w := w) (f_pool := f_pool)
    (foldAbsFrac Ω.abs fracsAbsOut) hroot hf_eq
  have hfl_env_eq : foldEnvFrac (Ω.set (.var x) w).env loanFracsEnv = foldEnvFrac Ω.env loanFracsEnv := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some loanFracsEnv (loanFracsEnv (.var x)) hroot (w := w)
    rw [show (fun id' => if (id' == LLBCSharp.Ident.var x) = Bool.true then loanFracsEnv (.var x) else loanFracsEnv id') =
        loanFracsEnv from funext fun id' => by by_cases h : id' = .var x <;> simp [h]] at hfe
    exact hfe.trans (foldEnvFrac_delete loanFracsEnv hroot).symm
  have hcontains_eq : ∀ ℓ,
      (∃ id' u', (Ω.set (.var x) w) id' = some u' ∧ u'.containsLoanShr ℓ = true) ↔
      (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ = true) := by
    intro ℓ; constructor
    · rintro ⟨id', u', hu', hc'⟩
      change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'
        subst hu'; exact ⟨.var x, v_root, hroot, (hw_lshr ℓ).symm.trans hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact ⟨id', u', hu', hc'⟩
    · rintro ⟨id', u', hu', hc'⟩
      by_cases heq : id' = .var x
      · subst heq; rw [hroot] at hu'; cases hu'
        exact ⟨.var x, w, by change (Ω.set (.var x) w).get? (.var x) = some w; simp [LLBCSharp.State.set_apply], (hw_lshr ℓ).trans hc'⟩
      · exact ⟨id', u', by change (Ω.set (.var x) w).get? id' = some u'; simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hu', hc'⟩
  have hlshr_iff : ∀ ℓ, (Ω.set (.var x) w).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
    fun ℓ => or_congr_left (hcontains_eq ℓ)
  have hlmut_imp : ∀ ℓ, (Ω.set (.var x) w).containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    rintro ℓ (⟨id', u', hu', hc'⟩ | habs)
    · change (Ω.set (.var x) w).get? id' = some u' at hu'; rw [LLBCSharp.State.set_apply] at hu'
      by_cases heq : id' = .var x
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu'; subst hu'
        exact Or.inl ⟨.var x, v_root, hroot, hw_lmut ℓ hc'⟩
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hu'; exact Or.inl ⟨id', u', hu', hc'⟩
    · exact Or.inr habs
  have hfind : ∀ ℓ, (Ω.set (.var x) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_set_of_some hroot hw_find ℓ
  isplitl []
  · ipureintro
    refine ⟨hno', hnd, hls, hpool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext⟩
    · intro ℓ hc; exact hres ℓ ((hlshr_iff ℓ).mp hc)
    · intro ℓ hℓ; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_tot, hfl_env_eq]
      exact henv_l ℓ ((hcontains_eq ℓ).mp hℓ)
    · intro ℓ A hA hc; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_tot]; exact habs_l ℓ A hA hc
    · intro ℓ q hq; obtain ⟨hbor, hnl, hfq⟩ := hqt ℓ q hq
      refine ⟨containsBorrowShrRes_or_held_set_var hroot hf_eq hiff_old hiff_w hbor,
        fun hc => hnl ((hlshr_iff ℓ).mp hc), ?_⟩
      rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_tot]; exact hfq
    · intro ℓ hs; rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl, hf_tot] at hs; exact hS ℓ hs
    · intro ℓ v_shr hf_s; rw [hfind ℓ] at hf_s
      obtain ⟨u_pl, hv_s, hSℓ, hnoShr_u, hm⟩ := hval ℓ v_shr hf_s
      exact ⟨u_pl, hv_s, hSℓ, hnoShr_u, ValMatchesLLBC.congr_env
        (fun σ hc => (hsym_eq σ (not_freshSym_of_findSharedLoanVal? hf_s hc)).symm) hm⟩
    · intro ℓ u_pl hv_s hq0 hS_eq
      rcases hagree ℓ u_pl hv_s hq0 hS_eq with ⟨u, hfind_u, hev⟩
      refine ⟨u, (hfind ℓ).trans hfind_u, ?_⟩
      exact evalVal_congr_state_env hfind hsym_eq hev
        (fun σ hc => state_freshSym_of_findSharedLoanVal? hfind_u σ hc) hv_s rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨fun hc => hns ((hlshr_iff ℓ).mp hc), fun hc => hnm (hlmut_imp ℓ hc), hLeq⟩
  isplitl []; · iexact Hinv
  isplitl [Hrest Hw]
  · rw [show (Ω.set (.var x) w).env = Iris.Std.insert Ω.env (.var x) w from rfl]
    iapply (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Iris.Std.insert Ω.env (.var x) w)
      (i := .var x) (x := w) (Iris.Std.get?_insert_eq rfl)).mpr
    isplitl [Hw]; · iexact Hw
    · rw [stateF_delete_insert]
      iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id' u'} hget' => ?_) $$ Hrest
      have hne : id' ≠ .var x := fun heq => by
        rw [heq, Iris.Std.LawfulPartialMap.get?_delete] at hget'; simp at hget'
      have hg_orig : Ω.get? id' = some u' := by
        change Iris.Std.get? (Iris.Std.delete Ω.env (.var x)) id' = some u' at hget'
        rwa [Iris.Std.LawfulPartialMap.get?_delete, ite_eq_right (fun heq => absurd heq hne.symm)] at hget'
      have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv id' u' :=
        OwnIdEntry.congr_env (fun hnb => hid_eq id' u' hg_orig hne hnb)
          (fun σ hc => (hsym_eq σ fun hfr => hfr (Or.inl ⟨id', u', hg_orig, hc⟩)).symm)
      exact h1.trans (OwnIdEntry.congr_frac (by simp [hne]))
  isplitr [Hpool]
  · rw [show (Ω.set (.var x) w).abs = Ω.abs from rfl]
    iapply (OwnAbsList.congr_env hback_eq); iexact Habs
  · iexact Hpool

private theorem OwnIntermWith.insert_unnamed_noShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    {u : LLBCSharp.Unnamed} {u_pl : LLBC.Unnamed} {w : LLBCSharp.Val} {f_w : FracMap}
    (hu_none : Ω.get? (.unnamed u) = none) (hw_nosh : valHasNoLoanShr w = true)
    (hw_lmut_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → w.containsLoanMut ℓ = Bool.false)
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω.set (.unnamed u) w).containsLoan ℓ) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_w qTargets ls_pool L_ext S_ext Ω ρ -∗
      OwnIdEntry L S ρ (fun u' => if u' == u then some u_pl else uMap u') bMap
        (fun id' => if id' == .unnamed u then f_w else fracsEnv id')
        (fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id') (.unnamed u) w -∗
      OwnStateWith E prog_hllc L S (fun u' => if u' == u then some u_pl else uMap u') bMap
        (fun id' => if id' == .unnamed u then f_w else fracsEnv id')
        (fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id') fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω.set (.unnamed u) w) ρ := by
  iintro Hst Hu
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hu with ⟨Hu, %hiff_u⟩
  have hiff_w : ∀ ℓ', (f_w ℓ').isSome = w.containsBorrowShrRes ℓ' := fun ℓ' => by simpa using hiff_u ℓ'
  unfold OwnIntermWith
  icases Hst with ⟨⟨%hno, %hnd, %hls, %hpool, %hres, %henv_l, %habs_l, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  let fracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .unnamed u then f_w else fracsEnv id'
  let loanFracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id'
  have hf_congr : foldEnvFrac Ω.env fracs' = foldEnvFrac Ω.env fracsEnv := by
    apply foldEnvFrac_congr; intro id' v' hg'
    have hne : id' ≠ .unnamed u := fun heq => by rw [heq] at hg'; change Ω.get? (.unnamed u) = some v' at hg'; rw [hu_none] at hg'; cases hg'
    simp [fracs', hne]
  have hfl_congr : foldEnvFrac Ω.env loanFracs' = foldEnvFrac Ω.env loanFracsEnv := by
    apply foldEnvFrac_congr; intro id' v' hg'
    have hne : id' ≠ .unnamed u := fun heq => by rw [heq] at hg'; change Ω.get? (.unnamed u) = some v' at hg'; rw [hu_none] at hg'; cases hg'
    simp [loanFracs', hne]
  have hfl_ins : foldEnvFrac (Ω.set (.unnamed u) w).env loanFracs' = foldEnvFrac Ω.env loanFracsEnv := by
    rw [show (Ω.set (.unnamed u) w).env = Iris.Std.insert Ω.env (.unnamed u) w from rfl,
      foldEnvFrac_insert loanFracs' hu_none, hfl_congr, show loanFracs' (.unnamed u) = FracMap.empty by simp [loanFracs'],
      FracMap.empty_add]
  have hf_env_ins :
      FracMap.empty.add (f_pool.add (foldEnvFrac (Ω.set (.unnamed u) w).env fracs')) =
      f_w.add (f_pool.add (foldEnvFrac Ω.env fracsEnv)) := by
    rw [FracMap.empty_add, show (Ω.set (.unnamed u) w).env = Iris.Std.insert Ω.env (.unnamed u) w from rfl,
      foldEnvFrac_insert fracs' hu_none, hf_congr, show fracs' (.unnamed u) = f_w by simp [fracs']]
    rw [← FracMap.add_assoc f_pool f_w, FracMap.add_comm f_pool f_w, FracMap.add_assoc f_w f_pool]
  have hf_ins_tail : ∀ tail : FracMap,
      FracMap.empty.add (f_pool.add ((foldEnvFrac (Ω.set (.unnamed u) w).env fracs').add tail)) =
      f_w.add (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add tail)) := fun tail => by
    have hc := hf_env_ins; simp only [← FracMap.add_assoc] at hc ⊢; rw [hc]
  have hf_ins := hf_ins_tail (foldAbsFrac Ω.abs fracsAbsOut)
  have hlshr_imp : ∀ ℓ, (Ω.set (.unnamed u) w).containsLoanShr ℓ → Ω.containsLoanShr ℓ := by
    rintro ℓ (⟨id', u', hm, hc⟩ | hab)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [show (Ω.set (.unnamed u) w).get? (.unnamed u) = some w from Iris.Std.get?_insert_eq rfl] at hm
        cases hm; rw [val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ hw_nosh] at hc; cases hc
      · rw [show (Ω.set (.unnamed u) w).get? id' = Ω.get? id' from Iris.Std.get?_insert_ne (Ne.symm hid)] at hm
        exact Or.inl ⟨id', u', hm, hc⟩
    · exact Or.inr hab
  have hfind_eq : ∀ ℓ, (Ω.set (.unnamed u) w).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
    fun ℓ => State.findSharedLoanVal?_set_of_none hu_none hw_nosh ℓ
  ihave Hst_re : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_w qTargets ls_pool L_ext S_ext Ω ρ $$ [Henv Habs Hpool]
  · unfold OwnIntermWith
    isplitl []; · ipureintro; exact ⟨hno, hnd, hls, hpool, hres, henv_l, habs_l, hqt, hS, hval, hagree, hLext, hSext⟩
    isplitl []; · iexact Hinv
    · iframe Henv Habs Hpool
  iapply (OwnIntermWith.to_state hL_ext_dom)
  iapply (OwnIntermWith.insert_unnamed (u_pl? := some u_pl) (fl_w := FracMap.empty) hu_none ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) $$ Hst_re Hu
  · intro ℓ hc; exact hres ℓ (hlshr_imp ℓ hc)
  · rintro ℓ ⟨id', u', hm, hc⟩; rw [hf_ins, hfl_ins]
    by_cases hid : id' = .unnamed u
    · subst hid; rw [show (Ω.set (.unnamed u) w).get? (.unnamed u) = some w from Iris.Std.get?_insert_eq rfl] at hm
      cases hm; rw [val_containsLoanShr_eq_false_of_valHasNoLoanShr ℓ hw_nosh] at hc; cases hc
    · rw [show (Ω.set (.unnamed u) w).get? id' = Ω.get? id' from Iris.Std.get?_insert_ne (Ne.symm hid)] at hm
      exact henv_l ℓ ⟨id', u', hm, hc⟩
  · intro ℓ A hA hc; rw [hf_ins]; exact habs_l ℓ A hA hc
  · intro ℓ q hq; obtain ⟨hbor, hnl, hfq⟩ := hqt ℓ q hq; rw [hf_ins]
    refine ⟨?_, fun hc => hnl (hlshr_imp ℓ hc), hfq⟩
    rcases hbor with (⟨id', u', hu', hc'⟩ | habs) | hfw
    · refine Or.inl (Or.inl ⟨id', u', ?_, hc'⟩)
      have hne : id' ≠ .unnamed u := fun heq => by rw [heq, hu_none] at hu'; cases hu'
      exact (Iris.Std.get?_insert_ne (Ne.symm hne)).trans hu'
    · exact Or.inl (Or.inr habs)
    · exact Or.inl (Or.inl ⟨.unnamed u, w, Iris.Std.get?_insert_eq rfl, (hiff_w ℓ).symm.trans hfw⟩)
  · intro ℓ hs; rw [hf_ins] at hs; exact hS ℓ hs
  · intro ℓ v_shr hf_s; rw [hfind_eq ℓ] at hf_s; exact hval ℓ v_shr hf_s
  · intro ℓ u_pl' hv_s hq hS_eq
    rcases hagree ℓ u_pl' hv_s hq hS_eq with ⟨u_s, hfind, hev⟩
    refine ⟨u_s, (hfind_eq ℓ).trans hfind, ?_⟩
    exact evalVal_congr_state_env hfind_eq (fun _ _ => rfl) hev
      (fun σ hc => state_freshSym_of_findSharedLoanVal? hfind σ hc) hv_s rfl
  · intro ℓ ℓ_pl hLe
    obtain ⟨hns, hnm, hLeq⟩ := hLext ℓ ℓ_pl hLe
    refine ⟨fun hc => hns (hlshr_imp ℓ hc), ?_, hLeq⟩
    rintro (⟨id', u', hm, hc⟩ | hab)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [show (Ω.set (.unnamed u) w).get? (.unnamed u) = some w from Iris.Std.get?_insert_eq rfl] at hm
        cases hm; rw [hw_lmut_ext ℓ ℓ_pl hLe] at hc; cases hc
      · rw [show (Ω.set (.unnamed u) w).get? id' = Ω.get? id' from Iris.Std.get?_insert_ne (Ne.symm hid)] at hm
        exact hnm (Or.inl ⟨id', u', hm, hc⟩)
    · exact hnm (Or.inr hab)

private theorem hasVar_anonVar_translateRval (Ω : LLBCSharp.State) (rv : LLBCSharp.Rval)
    (u : LLBCSharp.Unnamed) :
    HLLC.Expr.hasVar (LLBCSharp.anonVar u) (LLBCSharp.translateRval Ω rv) = false := by
  cases rv with
  | op op => exact hasVar_anonVar_translateOperand Ω op u
  | unop uop op =>
    change HLLC.Expr.hasVar (LLBCSharp.anonVar u) (LLBCSharp.translateOperand Ω op) = false
    exact hasVar_anonVar_translateOperand Ω op u
  | binop bop op₀ op₁ =>
    change (HLLC.Expr.hasVar (LLBCSharp.anonVar u) (LLBCSharp.translateOperand Ω op₀) ||
      HLLC.Expr.hasVar (LLBCSharp.anonVar u) (LLBCSharp.translateOperand Ω op₁)) = false
    simp [hasVar_anonVar_translateOperand]
  | mutBorrow p | sharedBorrow p | reservedBorrow p | rawPtr p =>
    exact hasVar_anonVar_translatePlace Ω p u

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

private theorem valMatchesLLBC_containsSym_lookup? {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : LLBCSharp.HLLCEnv} :
    ∀ {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val},
      ValMatchesLLBC L S ρ v v_llbc hv →
      ∀ σ, v.containsSym σ = true → ∃ hv_σ, ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ
  | .lit _, _, _, _ | .rawPtr _ _ _, _, _, _ | .bot _, _, _, _ | .loanMut _ _, _, _, _
  | .borrowShr _ _, _, _, _ | .borrowRes _ _, _, _, _ | .ignored _, _, _, _ =>
    fun σ hc => by cases hc
  | .sym _ _, _, hv, ⟨h1, _⟩ =>
    fun σ hc => by simp only [LLBCSharp.Val.containsSym, beq_iff_eq] at hc; subst hc; exact ⟨hv, h1⟩
  | .pair _ _, _, _, ⟨_, _, _, _, _, _, hm₀, hm₁⟩ =>
    fun σ hc => by
      simp only [LLBCSharp.Val.containsSym, Bool.or_eq_true] at hc
      exact hc.elim (valMatchesLLBC_containsSym_lookup? hm₀ σ) (valMatchesLLBC_containsSym_lookup? hm₁ σ)
  | .left v _, _, _, ⟨_, _, _, _, _, _, hm₀⟩ => valMatchesLLBC_containsSym_lookup? (v := v) hm₀
  | .right v _, _, _, ⟨_, _, _, _, _, _, hm₀⟩ => valMatchesLLBC_containsSym_lookup? (v := v) hm₀
  | .borrowMut _ v, _, _, ⟨_, _, hm₀⟩ => valMatchesLLBC_containsSym_lookup? (v := v) hm₀
  | .loanShr _ v, _, _, ⟨_, hm₀⟩ => valMatchesLLBC_containsSym_lookup? (v := v) hm₀

private theorem ownValFrac_containsSym_lookup? {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : LLBCSharp.HLLCEnv}
    (v : LLBCSharp.Val) (f : FracMap) (v_llbc : LLBC.Val) (hv : HLLC.Val) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      ⌜∀ σ, v.containsSym σ = true → ∃ hv_σ, ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ⌝ ∗
        OwnValFrac (GF := GF) L S ρ f v v_llbc hv := by
  iintro H
  ihave %hm := OwnValFrac.valMatchesLLBC $$ H
  isplitl []
  · ipureintro; exact valMatchesLLBC_containsSym_lookup? hm
  · iexact H

private theorem resolvePlace_mut_here_eq_var {Ω : LLBCSharp.State} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    (hr : LLBCSharp.ResolvePlace Ω .mut p h) (hh : holeToValHole h = .here) :
    ∃ τ, p = .var p.rootVar τ ∧ h = .id (.var p.rootVar) := by
  cases hr with
  | base _ => exact ⟨_, rfl, rfl⟩
  | projPairFst | projPairSnd | projSumLeft | projSumRight | derefMutBorrow => cases hh

private theorem assign_rho_final_props {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v v_p v_root w_root : LLBCSharp.Val} {p : LLBCSharp.Place}
    {h : LLBCSharp.Hole} {Ω'' : LLBCSharp.State} {u : LLBCSharp.Unnamed} {tmpIdx : Nat}
    {hv_p hv_rv hv_upd : HLLC.Val}
    (hev : EvalRvalEnvNoShr m S₀ rv v S₁) (hwf : S₀.RhoWF)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hv_upd_sharp : v_root.update (holeToValHole h) v = some w_root)
    (hΩ'' : Ω'' = S₁.Ω.set (.var p.rootVar) w_root) (hu_none : Ω''.get? (.unnamed u) = none)
    (hv_sym : ∀ σ, v.containsSym σ = true → ∃ hv_σ, S₁.ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ)
    (hbind : rvalBindsSyms rv = true →
      let ρ_pre := if v_p.isBot = true then S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
        else (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
      (∀ σ, σ ∈ v.allSyms → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
      (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? y = ρ_pre.lookup? y)) :
    let ρ_pre := if v_p.isBot = true then S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
      else (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
    let ρ_sym := applyAssignHLLCSymEnv rv v hv_rv ρ_pre
    let ρ_final := ρ_sym.set (LLBCSharp.progVar p.rootVar) hv_upd
    S₁.Ω.get? (.unnamed u) = none ∧ ρ_sym.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv ∧
      ρ_final.NoTmpVars ∧
      (∀ σ, S₁.Ω.containsSym σ ∨ v.containsSym σ = true →
        ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
      (∀ id' u', S₁.Ω.get? id' = some u' → id' ≠ .var p.rootVar → u'.isBot = false →
        ρ_final.lookup? (LLBCSharp.identToHLLC id') = S₁.ρ.lookup? (LLBCSharp.identToHLLC id')) ∧
      (∀ A, A ∈ S₁.Ω.abs → ρ_final.lookup? (LLBCSharp.backVar A.absId) = S₁.ρ.lookup? (LLBCSharp.backVar A.absId)) ∧
      ({ Ω := Ω''.set (.unnamed u) v_p, ρ := ρ_final } : LLBCSharp.EnvState).RhoWF := by
  intro ρ_pre ρ_sym ρ_final
  have hne_uid : LLBCSharp.Ident.unnamed u ≠ .var p.rootVar := fun h => by cases h
  have hu_S₁ : S₁.Ω.get? (.unnamed u) = none := by
    rw [hΩ'', show (S₁.Ω.set (.var p.rootVar) w_root).get? (.unnamed u) = S₁.Ω.get? (.unnamed u) from
      Iris.Std.get?_insert_ne hne_uid.symm] at hu_none; exact hu_none
  have hpre_eq : ∀ y, y ≠ LLBCSharp.anonVar u → y ≠ LLBCSharp.tmpAssnVar tmpIdx →
      ρ_pre.lookup? y = S₀.ρ.lookup? y := fun y h1 h2 => by
    by_cases hbot : v_p.isBot = true
    · simp only [ρ_pre, hbot, ↓reduceIte, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right h2]
    · simp only [ρ_pre, ite_eq_right hbot, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right h2, ite_eq_right h1]
  have hsym_eq : ∀ y, y ≠ LLBCSharp.progVar p.rootVar → y ≠ LLBCSharp.anonVar u →
      y ≠ LLBCSharp.tmpAssnVar tmpIdx → (∀ σ, y ≠ LLBCSharp.symVar σ) →
      ρ_final.lookup? y = S₁.ρ.lookup? y := fun y h1 h2 h3 h4 => by
    have hpre := hpre_eq y h2 h3
    have hr := (EvalRvalEnvNoShr.lookup?_eq_of_ne_sym hev h4).symm
    rw [show ρ_final.lookup? y = ρ_sym.lookup? y from by simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set, h1]]
    cases hrv : rvalBindsSyms rv with
    | false => simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]; exact hpre.trans hr
    | true => simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]; rw [(hbind hrv).2 y (fun σ _ => h4 σ)]; exact hpre.trans hr
  have hsym_tmp : ρ_sym.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
    have hpre_tmp : ρ_pre.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
      by_cases hbot : v_p.isBot = true <;> simp [ρ_pre, hbot, LLBCSharp.HLLCEnv.lookup?_set]
    cases hrv : rvalBindsSyms rv with
    | false => simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]; exact hpre_tmp
    | true =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]
      rw [(hbind hrv).2 _ (fun σ _ => tmpAssnVar_ne_symVar tmpIdx σ)]; exact hpre_tmp
  have hsym_sym : ∀ σ, S₁.Ω.containsSym σ ∨ v.containsSym σ = true →
      ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ) := by
    intro σ hmem
    rw [show ρ_final.lookup? (LLBCSharp.symVar σ) = ρ_sym.lookup? (LLBCSharp.symVar σ) from by
      simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set, (LLBCSharp.progVar_ne_symVar p.rootVar σ).symm]]
    cases hrv : rvalBindsSyms rv with
    | false =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]
      rw [hpre_eq _ (symVar_ne_anonVar σ u) (tmpAssnVar_ne_symVar tmpIdx σ).symm]
      exact (congrArg (fun ρ' : LLBCSharp.HLLCEnv => ρ'.lookup? (LLBCSharp.symVar σ))
        ((evalRvalEnvNoShr_rho_and_noLoanShr hev).2 hrv).1).symm
    | true =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]
      by_cases hc : v.containsSym σ = true
      · exact (hbind hrv).1 σ ((val_containsSym_iff_mem_allSyms v).mp hc)
      · have hS₁ : S₁.Ω.containsSym σ := hmem.resolve_right hc
        rw [(hbind hrv).2 _ (fun σ' hm' heq => by
            have hσ' : σ' = σ := (symVar_inj_local heq).symm; subst hσ'
            exact hc ((val_containsSym_iff_mem_allSyms v).mpr hm')),
          hpre_eq _ (symVar_ne_anonVar σ u) (tmpAssnVar_ne_symVar tmpIdx σ).symm]
        exact (EvalRvalEnvNoShr.lookup?_symVar_eq_of_containsSym hev hS₁).symm
  refine ⟨hu_S₁, hsym_tmp, ?_, hsym_sym, ?_, ?_, ?_⟩
  · intro idx; rw [hsym_eq _ (LLBCSharp.progVar_ne_tmpVar p.rootVar idx).symm
      (anonVar_ne_tmpVar u idx).symm (tmpAssnVar_ne_tmpVar tmpIdx idx).symm (fun σ => (symVar_ne_tmpVar σ idx).symm)]
    rw [EvalRvalEnvNoShr.lookup?_eq_of_ne_sym hev (fun σ => (symVar_ne_tmpVar σ idx).symm)]; exact hwf.no_tmp idx
  · intro id' u' hg' hne' _
    cases id' with
    | var y =>
      have hy : y ≠ p.rootVar := fun heq => hne' (heq ▸ rfl)
      exact hsym_eq _ (fun h => hy (LLBCSharp.progVar_inj.mp h)) (LLBCSharp.progVar_ne_anonVar y u)
        (tmpAssnVar_ne_progVar tmpIdx y).symm (LLBCSharp.progVar_ne_symVar y)
    | unnamed u_id =>
      have hu' : u_id ≠ u := fun heq => by rw [heq] at hg'; change S₁.Ω.get? (.unnamed u) = some u' at hg'; rw [hu_S₁] at hg'; cases hg'
      exact hsym_eq _ (LLBCSharp.progVar_ne_anonVar p.rootVar u_id).symm (fun h => hu' (LLBCSharp.anonVar_inj.mp h))
        (tmpAssnVar_ne_anonVar tmpIdx u_id).symm (fun σ => (symVar_ne_anonVar σ u_id).symm)
  · intro A hA
    exact hsym_eq _ (LLBCSharp.progVar_ne_backVar p.rootVar A.absId).symm (anonVar_ne_backVar u A.absId).symm
      (tmpAssnVar_ne_backVar tmpIdx A.absId).symm (fun σ => (symVar_ne_backVar σ A.absId).symm)
  · refine ⟨fun σ hnfr => ?_, fun A hA => ?_, fun idx => ?_⟩
    · have hc_final : (Ω''.set (.unnamed u) v_p).containsSym σ := Classical.not_not.mp hnfr
      have hor : S₁.Ω.containsSym σ ∨ v.containsSym σ = true := by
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
      rw [hsym_sym σ hor]
      rcases hor with hS₁ | hv_c
      · obtain ⟨hv₀, hρ₀⟩ := hwf.sym_bound σ (Classical.not_not.mpr (EvalRvalEnvNoShr.containsSym_mono_rev hev hS₁))
        exact ⟨hv₀, (EvalRvalEnvNoShr.lookup?_symVar_eq_of_containsSym hev hS₁).trans hρ₀⟩
      · exact hv_sym σ hv_c
    · rw [show (Ω''.set (.unnamed u) v_p).abs = S₁.Ω.abs from by simp [hΩ'', LLBCSharp.State.set]] at hA
      rw [hsym_eq _ (LLBCSharp.progVar_ne_backVar p.rootVar A.absId).symm (anonVar_ne_backVar u A.absId).symm
        (tmpAssnVar_ne_backVar tmpIdx A.absId).symm (fun σ => (symVar_ne_backVar σ A.absId).symm)]
      rw [EvalRvalEnvNoShr.lookup?_eq_of_ne_sym hev (fun σ => (symVar_ne_backVar σ A.absId).symm)]
      exact hwf.abs_bound A (by rwa [← hev.envStepRel_and_abs.2])
    · rw [hsym_eq _ (LLBCSharp.progVar_ne_tmpVar p.rootVar idx).symm (anonVar_ne_tmpVar u idx).symm
        (tmpAssnVar_ne_tmpVar tmpIdx idx).symm (fun σ => (symVar_ne_tmpVar σ idx).symm)]
      rw [EvalRvalEnvNoShr.lookup?_eq_of_ne_sym hev (fun σ => (symVar_ne_tmpVar σ idx).symm)]; exact hwf.no_tmp idx

private theorem canTakeMutBor_containsLoanMut_false {ℓ : LLBCSharp.Loan} :
    ∀ {v : LLBCSharp.Val}, v.canTakeMutBor = true → v.containsLoanMut ℓ = false
  | .lit _, _ | .rawPtr _ _ _, _ | .borrowShr _ _, _ | .sym _ _, _ => rfl
  | .bot _, h | .loanMut _ _, h | .loanShr _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp only [LLBCSharp.Val.canTakeMutBor] at h; cases h
  | .left v _, h | .right v _, h | .borrowMut _ v, h =>
    canTakeMutBor_containsLoanMut_false (v := v) h
  | .pair v₀ v₁, h => by
    change (v₀.canTakeMutBor && v₁.canTakeMutBor) = true at h
    simp only [Bool.and_eq_true] at h
    simp [LLBCSharp.Val.containsLoanMut,
      canTakeMutBor_containsLoanMut_false h.1, canTakeMutBor_containsLoanMut_false h.2]

private theorem copyValEnv_containsLoanMut_false {m : LLBCSharp.SymMode} {S : LLBCSharp.EnvState}
    {v v' : LLBCSharp.Val} {ρ' : LLBCSharp.HLLCEnv} (h : LLBCSharp.CopyValEnv m S v v' ρ')
    (ℓ : LLBCSharp.Loan) : v'.containsLoanMut ℓ = false := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => simpa [LLBCSharp.Val.containsLoanMut] using ih
  | pair _ _ _ ih₀ ih₁ => simp [LLBCSharp.Val.containsLoanMut, ih₀, ih₁]

private theorem evalOpEnvNoShr_containsLoanMut_false {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : EvalOpEnvNoShr m S₀ op v S₁)
    (ℓ : LLBCSharp.Loan) : v.containsLoanMut ℓ = false := by
  induction h with
  | const _ _ => rfl
  | move _ _ hm _ _ => exact canTakeMutBor_containsLoanMut_false hm
  | copy _ _ _ _ hc => exact copyValEnv_containsLoanMut_false hc ℓ
  | sumLeft _ ih | sumRight _ ih => simpa [LLBCSharp.Val.containsLoanMut] using ih
  | pair _ _ _ ih₀ ih₁ => simp [LLBCSharp.Val.containsLoanMut, ih₀, ih₁]

private theorem evalRvalEnvNoShr_containsLoanMut_false {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S₀ rv v S₁)
    (ℓ : LLBCSharp.Loan) : v.containsLoanMut ℓ = false := by
  cases h with
  | op hop => exact evalOpEnvNoShr_containsLoanMut_false hop ℓ
  | mutBorrow _ _ hc _ _ _ _ => exact canTakeMutBor_containsLoanMut_false hc
  | unOpNeg _ | unOpNot _ | binOpAdd _ _ | binOpSub _ _ | binOpMul _ _ | binOpLe _ _ | binOpEq _ _
  | unOpNegSym _ _ _ | unOpNotSym _ _ _ | binOpArithSym _ _ _ _ _ _ _ _ _ _ | binOpCmpSym _ _ _ _ _ _ _ _ _ _ =>
    rfl

private theorem val_containsLoanMut_of_lookup {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → u.containsLoanMut ℓ = true → v.containsLoanMut ℓ = true
  | .here, _, _, hl, hc => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
  | .step vh δ, v, u, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      rcases hm : v.lookup vh with _ | w <;> rw [hm] at hl
      · cases hl
      · cases w <;> cases hl
        exact val_containsLoanMut_of_lookup hm (by simp_all [LLBCSharp.Val.containsLoanMut])

private theorem val_containsLoan_of_update_rhs {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v w v' : LLBCSharp.Val},
      v.update vh w = some v' → w.containsLoan ℓ = true → v'.containsLoan ℓ = true
  | .here, _, _, _, hu, hc => by simp only [LLBCSharp.Val.update, Option.some.injEq] at hu; subst hu; exact hc
  | .step vh δ, v, w, v', hu, hc => by
    cases δ <;> dsimp only [LLBCSharp.Val.update] at hu <;>
      (split at hu <;> try cases hu) <;>
      exact val_containsLoan_of_update_rhs hu (by simp [LLBCSharp.Val.containsLoan, hc])

private theorem isIntOrSymInt_containsLoan_false (ℓ : LLBCSharp.Loan) :
    ∀ {v : LLBCSharp.Val}, v.isIntOrSymInt = true → v.containsLoan ℓ = false
  | .lit _, _ | .sym _ _, _ => rfl
  | .rawPtr _ _ _, h | .pair _ _, h | .left _ _, h | .right _ _, h | .bot _, h | .loanMut _ _, h
  | .loanShr _ _, h | .borrowMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .ignored _, h => by
    cases h

private theorem EvalRvalEnvNoShr.containsLoan_sub {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : EvalRvalEnvNoShr m S₀ rv v S₁)
    {ℓ : LLBCSharp.Loan} (hc : S₀.Ω.containsLoan ℓ) :
    S₁.Ω.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  cases h with
  | op hop => exact EvalOpEnv.containsLoan_sub hop.to_evalOpEnv hc
  | mutBorrow hr hl _ _ hu _ _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ :=
      stateUpdate_hole_env hnotAbs hl hu
    subst hΩ'
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        rcases val_containsLoan_lookup_or_update hv_lk hv_upd hwc with hc' | hu_c
        · exact Or.inl (Or.inl ⟨id', v_root', by change (S₀.Ω.set id' v_root').get? id' = some v_root'; simp [LLBCSharp.State.set_apply], hc'⟩)
        · exact Or.inr (by simp [LLBCSharp.Val.containsLoan, hu_c])
      · exact Or.inl (Or.inl ⟨id', w, by change (S₀.Ω.set id_r v_root').get? id' = some w; simpa [LLBCSharp.State.set_apply, beq_false_of_ne heq] using hw, hwc⟩)
    · exact Or.inl (Or.inr habs)
  | unOpNeg hop | unOpNot hop | unOpNegSym _ hop _ | unOpNotSym _ hop _ =>
    rcases EvalOpEnv.containsLoan_sub hop.to_evalOpEnv hc with h1 | h2
    · exact Or.inl h1
    · cases h2
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    rcases EvalOpEnv.containsLoan_sub h₀.to_evalOpEnv hc with h1 | h2
    · rcases EvalOpEnv.containsLoan_sub h₁.to_evalOpEnv h1 with h1' | h2'
      · exact Or.inl h1'
      · cases h2'
    · cases h2
  | binOpArithSym _ _ h₀ h₁ i₀ i₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ i₀ i₁ _ _ _ _ =>
    rcases EvalOpEnv.containsLoan_sub h₀.to_evalOpEnv hc with h1 | h2
    · rcases EvalOpEnv.containsLoan_sub h₁.to_evalOpEnv h1 with h1' | h2'
      · exact Or.inl h1'
      · rw [isIntOrSymInt_containsLoan_false ℓ i₁] at h2'; cases h2'
    · rw [isIntOrSymInt_containsLoan_false ℓ i₀] at h2; cases h2

private theorem stmt_assign_noShr_finish {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv_rv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₁ : LLBCSharp.EnvState} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v v_p v_root w_root : LLBCSharp.Val} {Ω'' : LLBCSharp.State} {u : LLBCSharp.Unnamed}
    {bi : PL.BlockId} {v_llbc v_llbc_rv : LLBC.Val} {hv_root hv_rv hv_p hv_upd : HLLC.Val}
    {vs_rv : PL.PLVal} {u_anon : LLBC.Unnamed} {f_res : FracMap} {ρ_final : LLBCSharp.HLLCEnv}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = false)
    (hv_p_ow : v_p.canOverwriteInAssign = true) (hv_p_nosh : valHasNoLoanShr v_p = true)
    (hv_nosh : valHasNoLoanShr v = true) (hv_lmut : ∀ ℓ, v.containsLoanMut ℓ = false)
    (hv_upd_sharp : v_root.update (holeToValHole h) v = some w_root)
    (hΩ'' : Ω'' = S₁.Ω.set (.var p.rootVar) w_root) (hu_none : Ω''.get? (.unnamed u) = none)
    (hv_p_sz : v_p.sizeof = p.ty.sizeof) (hv_sz : v.sizeof = p.ty.sizeof)
    (hb : bMap p.rootVar = some bi) (he_bi : env p.rootVar = some bi)
    (hhu_upd : hllcValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd)
    (hhu_p : v_p.isBot = false → hllcValLookup? hv_root (holeToValHole h) = some hv_p)
    (hρ_anon : v_p.isBot = false → ρ_final.lookup? (LLBCSharp.anonVar u) = some hv_p)
    (hρ_root_upd : ρ_final.lookup? (LLBCSharp.progVar p.rootVar) = some hv_upd)
    (hno_tmp : ρ_final.NoTmpVars)
    (hρ_sym_S₁ : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ))
    (hρ_sym_v : ∀ σ, v.containsSym σ = true → ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ))
    (hρ_id : ∀ id' u', S₁.Ω.get? id' = some u' → id' ≠ .var p.rootVar → u'.isBot = false →
      ρ_final.lookup? (LLBCSharp.identToHLLC id') = S₁.ρ.lookup? (LLBCSharp.identToHLLC id'))
    (hρ_back : ∀ A, A ∈ S₁.Ω.abs → ρ_final.lookup? (LLBCSharp.backVar A.absId) = S₁.ρ.lookup? (LLBCSharp.backVar A.absId))
    (hv_p_lmut_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → v_p.containsLoanMut ℓ = Bool.false)
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω''.set (.unnamed u) v_p).containsLoan ℓ) :
    (∀ (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed) (fracsEnv' loanFracsEnv' : LLBCSharp.Ident → FracMap),
      OwnStateWith (GF := GF) E prog_hllc L' S uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext (Ω''.set (.unnamed u) v_p) ρ_final -∗ Φ .unit) -∗
      LLBC.Iris.LLBCInv -∗ LLBC.Iris.HasValConcretizes v_llbc_rv vs_rv -∗
      (u_anon ↦anon v_llbc_rv) -∗ OwnValFrac L' S S₁.ρ f_res v v_llbc_rv hv_rv -∗
      (LLBC.Iris.RtLoc.block bi ↦llbc{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac L' S S₁.ρ (fracsEnv_rv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root -∗
      (∀ w f_w f_held' ρ',
        ⌜(∀ ℓ, w.containsLoanShr ℓ = v_root.containsLoanShr ℓ) ∧
          (∀ ℓ, w.findSharedLoan? ℓ = v_root.findSharedLoan? ℓ) ∧
          (∀ ℓ, w.containsLoanMut ℓ = Bool.true → v_root.containsLoanMut ℓ = Bool.true) ∧
          f_held'.add f_w = f_res.add (fracsEnv_rv (.var p.rootVar)) ∧
          ρ'.NoTmpVars ∧
          (∀ σ, ¬ S₁.Ω.FreshSym σ → ρ'.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
          (∀ id' u', S₁.Ω.get? id' = some u' → id' ≠ .var p.rootVar → u'.isBot = false →
            ρ'.lookup? (LLBCSharp.identToHLLC id') = S₁.ρ.lookup? (LLBCSharp.identToHLLC id')) ∧
          (∀ A, A ∈ S₁.Ω.abs → ρ'.lookup? (LLBCSharp.backVar A.absId) = S₁.ρ.lookup? (LLBCSharp.backVar A.absId))⌝ -∗
        OwnIdEntry L' S ρ' uMap bMap (fun id' => if id' == .var p.rootVar then f_w else fracsEnv_rv id') loanFracsEnv (.var p.rootVar) w -∗
        OwnIntermWith E prog_hllc L' S uMap bMap (fun id' => if id' == .var p.rootVar then f_w else fracsEnv_rv id')
          loanFracsEnv fracsAbsReq fracsAbsOut f_pool f_held' qTargets ls_pool L_ext S_ext (S₁.Ω.set (.var p.rootVar) w) ρ') -∗
      WP ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (.val (.val vs_rv))) @ s ; E [{ Φ }] := by
  iintro Hpost_p #Hinv #Hvc_rv Hanon Hvf_rv Hpt Hv Hclose
  have hvh_ns : (holeToValHole h).insideSharedValue = false := by rwa [← toLLBCValHole_insideSharedValue]
  irevert Hvf_rv; unfold OwnValFrac; iintro ⟨%fl_rv, Hvf_rv⟩
  ihave %hfl_rv := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_nosh $$ Hvf_rv
  subst hfl_rv
  rw [← show (PL.Iris.EctxItem.storeL vs_rv).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (.val (.val vs_rv)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hroot he_bi) $$ Hinv Hpt Hv
  iintro %a #Hha Hpt Hv
  dsimp only [PL.Iris.EctxItem.fillItem]
  icases OwnValLoanFrac.lookup_update_acc hv_look hvh_ns $$ Hv with
    ⟨%v_old, %hu_old, %f_old, %f_ctx, %fl_old, %fl_ctx, ⟨%hllbc_lk, %hhu_lk, %hfrac_eq, %hlfrac_eq, _⟩, Hold, Hrestore⟩
  ihave %hfl_old := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_p_nosh $$ Hold
  subst hfl_old; rw [FracMap.empty_add] at hlfrac_eq; subst hlfrac_eq
  have hv_p_outer : v_p.hasOuterLoan = false := by
    cases h_ow : v_p.hasOuterLoan with
    | false => rfl
    | true => exfalso; simp [LLBCSharp.Val.canOverwriteInAssign, h_ow] at hv_p_ow
  ihave %houter_old := OwnValLoanFrac.hasOuterLoan_false hv_p_outer $$ Hold
  ihave %hsz_old := OwnValLoanFrac.sizeof_eq $$ Hold
  ihave %hsz_rv := OwnValLoanFrac.sizeof_eq $$ Hvf_rv
  have hsz_eq : v_llbc_rv.sizeof = v_old.sizeof := by rw [hsz_rv, hsz_old, hv_sz, hv_p_sz]
  icases Hrestore $$ %L' %S %S₁.ρ %v %v_llbc_rv %hv_rv %f_res %FracMap.empty %w_root [] Hvf_rv with
    ⟨%v_llbc_upd, %hv_upd', ⟨%hllbc_upd, %hhu_upd'⟩, Hw_root⟩
  · ipureintro; exact ⟨hv_upd_sharp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  irevert Hw_root; rw [FracMap.empty_add]; iintro Hw_root
  rw [hhu_upd] at hhu_upd'; cases hhu_upd'
  iapply (LLBC.Iris.twp_assign_from_anon_store hsub hllbc_lk houter_old hllbc_upd hsz_eq hns_vh) $$
    Hinv Hha Hvc_rv Hpt Hanon
  iintro Hpt' Hanon'
  ihave Hw_entry : OwnIdEntry L' S ρ_final uMap bMap
      (fun id' => if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id') loanFracsEnv (.var p.rootVar) w_root $$ [Hpt' Hw_root]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexists bi, v_llbc_upd, hv_upd; simp only [beq_self_eq_true, ↓reduceIte]
    isplitl []
    · ipureintro; exact ⟨hb, fun _ => hρ_root_upd⟩
    · isplitl [Hpt']; · iexact Hpt'
      · iapply OwnValLoanFrac.congr_env ?_ $$ Hw_root
        intro σ hc; rcases val_containsSym_update hv_upd_sharp hc with hvr | hv_c
        · exact (hρ_sym_S₁ σ (Classical.not_not.mpr (Or.inl ⟨.var p.rootVar, v_root, hroot, hvr⟩))).symm
        · exact (hρ_sym_v σ hv_c).symm
  ihave Hint' := Hclose $$ %w_root %(f_res.add f_ctx) %f_old %ρ_final [] Hw_entry
  · ipureintro; refine ⟨val_containsLoanShr_update_of_valHasNoLoanShr hv_p_nosh hv_nosh hv_look hv_upd_sharp,
      val_findSharedLoan?_update_of_valHasNoLoanShr hv_p_nosh hv_nosh hvh_ns hv_look hv_upd_sharp,
      fun ℓ hc => val_containsLoanMut_update_of_false hv_look hv_upd_sharp (hv_lmut ℓ) hc, ?_,
      hno_tmp, hρ_sym_S₁, hρ_id, hρ_back⟩
    rw [hfrac_eq, ← FracMap.add_assoc, FracMap.add_comm f_old f_res, FracMap.add_assoc]
  subst hΩ''
  ihave Hu_entry : OwnIdEntry L' S ρ_final (fun u' => if u' == u then some u_anon else uMap u') bMap
      (fun id' => if id' == .unnamed u then f_old else if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fun id' => if id' == .unnamed u then FracMap.empty else loanFracsEnv id')
      (.unnamed u) v_p $$ [Hanon' Hold]
  · unfold OwnIdEntry OwnAnonEntry; simp only [beq_self_eq_true, ↓reduceIte]
    iexists v_old, hu_old
    isplitl []
    · ipureintro; intro hnb
      have heq_p := hhu_p hnb; rw [heq_p] at hhu_lk; cases hhu_lk; exact hρ_anon hnb
    · isplitl [Hanon']; · iexact Hanon'
      · iapply OwnValLoanFrac.congr_env ?_ $$ Hold
        intro σ hc
        exact (hρ_sym_S₁ σ (Classical.not_not.mpr (Or.inl ⟨.var p.rootVar, v_root, hroot, val_containsSym_of_lookup _ hv_look hc⟩))).symm
  iapply Hpost_p
  iapply (OwnIntermWith.insert_unnamed_noShr hu_none hv_p_nosh hv_p_lmut_ext hL_ext_dom) $$ Hint' Hu_entry

private theorem applyAssignHLLCSymEnv_lookup?_of_ne_sym {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    {hv_rv : HLLC.Val} {ρ_pre : LLBCSharp.HLLCEnv}
    (hbind : rvalBindsSyms rv = true →
      ∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) →
        (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? y = ρ_pre.lookup? y)
    {y : LLBC.Var} (hy : ∀ σ, y ≠ LLBCSharp.symVar σ) :
    (applyAssignHLLCSymEnv rv v hv_rv ρ_pre).lookup? y = ρ_pre.lookup? y := by
  cases hrv : rvalBindsSyms rv with
  | false => simp [applyAssignHLLCSymEnv, hrv]
  | true => simp only [applyAssignHLLCSymEnv, hrv, ↓reduceIte]; exact hbind hrv y fun σ _ => hy σ

private theorem assign_translate_upd {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog_hllc : HLLC.Prog)
    {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState} {rv : LLBCSharp.Rval}
    {v v_root : LLBCSharp.Val} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v_llbc : LLBC.Val} {hv_root hv_rv : HLLC.Val} {ρ_pre : LLBCSharp.HLLCEnv} {tmpIdx : Nat}
    (hm_root : ValMatchesLLBC L' S S₁.ρ v_root v_llbc hv_root)
    (hev : EvalRvalEnvNoShr m S₀ rv v S₁) (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hρ_r : S₁.ρ.lookup? (LLBCSharp.progVar p.rootVar) = some hv_root)
    (hpre_prog : ρ_pre.lookup? (LLBCSharp.progVar p.rootVar) = S₀.ρ.lookup? (LLBCSharp.progVar p.rootVar))
    (hpre_tmp : ρ_pre.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv)
    (hpre_sym : ∀ σ, ρ_pre.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ))
    (hbind : rvalBindsSyms rv = true →
      (∀ σ, σ ∈ v.allSyms → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
      (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? y = ρ_pre.lookup? y)) :
    ∃ hv_upd, hllcValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd ∧
      ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog_hllc
          ((LLBCSharp.translatePlaceUpdate S₀.Ω p (.var (LLBCSharp.tmpAssnVar tmpIdx))).substMany
            (applyAssignHLLCSymEnv rv v hv_rv ρ_pre)) Ψ =
          iprop(|={E}=> Ψ (.val hv_upd)) := by
  let ρ_sym := applyAssignHLLCSymEnv rv v hv_rv ρ_pre
  have hρ_sym_prog : ρ_sym.lookup? (LLBCSharp.progVar p.rootVar) = some hv_root := by
    rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun hrv => (hbind hrv).2) (LLBCSharp.progVar_ne_symVar p.rootVar),
      hpre_prog, ← EvalRvalEnvNoShr.lookup?_eq_of_ne_sym hev (LLBCSharp.progVar_ne_symVar p.rootVar)]; exact hρ_r
  have hρ_sym_tmp : ρ_sym.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
    rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun hrv => (hbind hrv).2) (tmpAssnVar_ne_symVar tmpIdx)]; exact hpre_tmp
  have hρ_sym_sym : ∀ σ, S₁.Ω.containsSym σ → ρ_sym.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ) := by
    intro σ hS₁
    cases hrv : rvalBindsSyms rv with
    | false =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte, hpre_sym]
      exact (EvalRvalEnvNoShr.lookup?_symVar_eq_of_containsSym hev hS₁).symm
    | true =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]
      by_cases hm : σ ∈ v.allSyms
      · exact (hbind hrv).1 σ hm
      · rw [(hbind hrv).2 _ (fun σ' hm' heq => by
            have hσ' : σ' = σ := (symVar_inj_local heq).symm; subst hσ'
            exact hm hm'), hpre_sym]
        exact (EvalRvalEnvNoShr.lookup?_symVar_eq_of_containsSym hev hS₁).symm
  have hwp_tmp : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((HLLC.Expr.var (LLBCSharp.tmpAssnVar tmpIdx)).substMany ρ_sym) Ψ =
        iprop(|={E}=> Ψ (.val hv_rv)) := fun Ψ => by
    dsimp only [HLLC.Iris.wpM]; rw [substMany_var_of_lookup?_some hρ_sym_tmp, HLLC.Iris.wpWith_val]
  exact ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF) E prog_hllc hm_root hev.envStepRel hr (by decide)
    hroot hρ_sym_prog hρ_r hρ_sym_sym hwp_tmp

private theorem OwnIntermWith.keep_L_ext_noLoanMut {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ∗
      ⌜∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ¬ Ω.containsLoanMut ℓ⌝ := by
  have h : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ¬ Ω.containsLoanMut ℓ⌝ := by
    unfold OwnIntermWith
    iintro ⟨⟨_, _, _, _, _, _, _, _, _, _, _, %hLext, _⟩, _⟩
    ipureintro; intro ℓ ℓ_pl hLe; exact (hLext ℓ ℓ_pl hLe).2.1
  exact (BI.and_intro .rfl h).trans BI.persistent_and_sep_mp

theorem stmt_assign_noShr_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvState} {p : LLBCSharp.Place} {rv : LLBCSharp.Rval}
    {h : LLBCSharp.Hole} {v v_p : LLBCSharp.Val} {Ω'' : LLBCSharp.State} {u : LLBCSharp.Unnamed}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hev : EvalRvalEnvNoShr .llbcSharp S₀ rv v S₁)
    (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h) (hlook : S₁.Ω.lookup h = some v_p)
    (hv_p_ow : v_p.canOverwriteInAssign = true) (hv_p_nosh : valHasNoLoanShr v_p = true)
    (hupd : S₁.Ω.update h v = some Ω'') (hu_none : Ω''.get? (.unnamed u) = none)
    (hv_p_sz : v_p.sizeof = p.ty.sizeof) (hv_sz : v.sizeof = p.ty.sizeof)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env)
    (hq_bor : ∀ ℓ q, qTargets ℓ = some q → S₀.Ω.containsBorrowShrRes ℓ) (tmpIdx : Nat := u) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
         (fracsEnv' loanFracsEnv' : LLBCSharp.Ident → FracMap) (ρ_final : LLBCSharp.HLLCEnv),
        ⌜(∀ ℓ, S₀.Ω.containsLoan ℓ → L' ℓ = L ℓ) ∧
          ({ Ω := Ω''.set (.unnamed u) v_p, ρ := ρ_final } : LLBCSharp.EnvState).RhoWF ∧
          (∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (k.substMany ρ_final) Ψ)⌝ -∗
        OwnStateWith (GF := GF) E prog_hllc L' S uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω''.set (.unnamed u) v_p) ρ_final -∗
        Φ .unit) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.assign (ofSymbolicPlace p) (ofSymbolicRval rv))) @ s ; E [{ Φ }] := by
  iintro Hst HΦ
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, ⟨_, %hL_ext_dom0⟩⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  rw [LLBC.Iris.toRuntimeStmt_assign,
    ← show (PL.Iris.EctxItem.storeR (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p))).fillItem
        (LLBC.Iris.toRuntimeRval env (ofSymbolicRval rv)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (LLBC.Iris.toRuntimeRval env (ofSymbolicRval rv)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  iapply (evalRvalNoShr_sound hsub hev hwf (EnvStepRel.refl S₀.Ω) (fun _ => rfl) (fun _ _ => rfl) henv hq_bor hL_ext_dom0) $$ Hst0
  iintro %L' %u_anon %v_llbc_rv %vs_rv %hv_rv %f_res %fracsEnv_rv ⟨%hL', _, _, %hwp_rv⟩ #Hvc_rv Hanon Hvf_rv Hint
  dsimp only [PL.Iris.EctxItem.fillItem]
  ihave Hint1 : OwnIntermWith E prog_hllc L' S uMap bMap fracsEnv_rv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_res qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hint]
  · rw [FracMap.empty_add]; iexact Hint
  icases OwnIntermWith.keep_L_ext_noLoanMut $$ Hint1 with ⟨Hint1, %hLext_nm1⟩
  ihave ⟨%hv_la, Hvf_rv⟩ := ownValFrac_valLiveAgree v f_res v_llbc_rv hv_rv $$ Hvf_rv
  ihave ⟨%hv_sym, Hvf_rv⟩ := ownValFrac_containsSym_lookup? v f_res v_llbc_rv hv_rv $$ Hvf_rv
  have hv_nosh : valHasNoLoanShr v = true := (evalRvalEnvNoShr_rho_and_noLoanShr hev).1
  have hv_lmut : ∀ ℓ, v.containsLoanMut ℓ = false := evalRvalEnvNoShr_containsLoanMut_false hev
  obtain ⟨v_root, hroot, hv_look, hns_vh⟩ := state_lookup_var_root hr hlook
  have hroot_hole : S₁.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some v_root := by
    rw [ResolvePlace.root_of_ne_imm hr (by decide)]; exact hroot
  obtain ⟨w_root, hv_upd_sharp, hΩ''_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_hole).mp hupd
  have hΩ'' : Ω'' = S₁.Ω.set (.var p.rootVar) w_root := by
    rw [ResolvePlace.root_of_ne_imm hr (by decide)] at hΩ''_pre
    change some (S₁.Ω.set (.var p.rootVar) w_root) = some Ω'' at hΩ''_pre; cases hΩ''_pre; rfl
  have hv_p_lmut_ext : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → v_p.containsLoanMut ℓ = Bool.false := by
    intro ℓ ℓ_pl hLe
    cases hcm : v_p.containsLoanMut ℓ with
    | false => rfl
    | true =>
      exact False.elim (hLext_nm1 ℓ ℓ_pl hLe (Or.inl ⟨.var p.rootVar, v_root, hroot, val_containsLoanMut_of_lookup hv_look hcm⟩))
  have hL_ext_dom_final : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω''.set (.unnamed u) v_p).containsLoan ℓ := by
    intro ℓ ℓ_pl hLe
    have hne_ur : LLBCSharp.Ident.var p.rootVar ≠ .unnamed u := fun hh => by cases hh
    have hget_w : (Ω''.set (.unnamed u) v_p).get? (.var p.rootVar) = some w_root := by
      rw [show (Ω''.set (.unnamed u) v_p).get? (.var p.rootVar) = Ω''.get? (.var p.rootVar) from
          Iris.Std.get?_insert_ne hne_ur.symm, hΩ'',
        show (S₁.Ω.set (.var p.rootVar) w_root).get? (.var p.rootVar) = some w_root from Iris.Std.get?_insert_eq rfl]
    have hget_u : (Ω''.set (.unnamed u) v_p).get? (.unnamed u) = some v_p := Iris.Std.get?_insert_eq rfl
    rcases EvalRvalEnvNoShr.containsLoan_sub hev (hL_ext_dom0 ℓ ℓ_pl hLe) with hS₁_c | hv_c
    · rcases hS₁_c with ⟨id', val', hg', hval_c⟩ | ⟨A, hA, hAs⟩
      · by_cases hvar : id' = .var p.rootVar
        · subst hvar; rw [hroot] at hg'; cases hg'
          rcases val_containsLoan_lookup_or_update hv_look hv_upd_sharp hval_c with hw_c | hvp_c
          · exact Or.inl ⟨.var p.rootVar, w_root, hget_w, hw_c⟩
          · exact Or.inl ⟨.unnamed u, v_p, hget_u, hvp_c⟩
        · have hne_u : id' ≠ .unnamed u := fun hh => by
            subst hh; rw [hΩ'', show (S₁.Ω.set (.var p.rootVar) w_root).get? (.unnamed u) = S₁.Ω.get? (.unnamed u) from
              Iris.Std.get?_insert_ne hne_ur] at hu_none; rw [hu_none] at hg'; cases hg'
          refine Or.inl ⟨id', val', ?_, hval_c⟩
          rw [show (Ω''.set (.unnamed u) v_p).get? id' = Ω''.get? id' from Iris.Std.get?_insert_ne (Ne.symm hne_u),
            hΩ'', show (S₁.Ω.set (.var p.rootVar) w_root).get? id' = S₁.Ω.get? id' from Iris.Std.get?_insert_ne (Ne.symm hvar)]
          exact hg'
      · refine Or.inr ⟨A, ?_, hAs⟩
        simpa [hΩ'', LLBCSharp.State.set] using hA
    · exact Or.inl ⟨.var p.rootVar, w_root, hget_w, val_containsLoan_of_update_rhs hv_upd_sharp hv_c⟩
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hint1
  icases OwnIntermWith.focus_var_update_and_set_env hroot $$ Hint1 with ⟨Hx, Hclose⟩
  ihave Hx' : (∃ bi v_llbc hv_root,
      ⌜bMap p.rootVar = some bi ∧ (v_root.isBot = false → S₁.ρ.lookup? (LLBCSharp.progVar p.rootVar) = some hv_root)⌝ ∗
      (LLBC.Iris.RtLoc.block bi ↦llbc{Iris.DFrac.own 1} v_llbc) ∗
      OwnValLoanFrac L' S S₁.ρ (fracsEnv_rv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root) $$ [Hx]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexact Hx
  icases Hx' with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
  let ρ_pre_fn : HLLC.Val → LLBCSharp.HLLCEnv := fun hv_p =>
    if v_p.isBot = true then S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
    else (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
  ihave Hbr : (∃ hv_p hv_upd : HLLC.Val,
      ⌜hllcValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd ∧
        (v_p.isBot = false → hllcValLookup? hv_root (holeToValHole h) = some hv_p) ∧
        (rvalBindsSyms rv = true →
          (∀ σ, σ ∈ v.allSyms → (LLBCSharp.bindValSymsEnv v hv_rv (ρ_pre_fn hv_p)).lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
          (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) → (LLBCSharp.bindValSymsEnv v hv_rv (ρ_pre_fn hv_p)).lookup? y = (ρ_pre_fn hv_p).lookup? y)) ∧
        (∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
          HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
            HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).set (LLBCSharp.progVar p.rootVar) hv_upd)) Ψ)⌝ ∗
      OwnValFrac L' S S₁.ρ f_res v v_llbc_rv hv_rv) $$ [Hvf_rv]
  · by_cases hbot : v_p.isBot = true
    · have hpre_eq : ρ_pre_fn hv_root = S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv := ite_eq_left hbot
      ihave ⟨%hbind, Hvf_rv⟩ := ownValFrac_bindValSymsEnv_agree v f_res v_llbc_rv hv_rv (ρ_pre_fn hv_root) $$ Hvf_rv
      by_cases hrbot : v_root.isBot = true
      · have hh_here : holeToValHole h = .here := by
          cases hvh : holeToValHole h with | here => rfl | step vh' δ =>
            cases v_root with | bot τr => rw [hvh, val_lookup_bot_step] at hv_look; cases hv_look | _ => cases hrbot
        obtain ⟨τp, hp_var, _⟩ := resolvePlace_mut_here_eq_var hr hh_here
        have htmp : (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root)).lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
          rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun _ => hbind.2) (tmpAssnVar_ne_symVar tmpIdx), hpre_eq, LLBCSharp.HLLCEnv.lookup?_set]; simp
        have hwp_upd : ∀ Ψ : HLLC.Iris.Post GF, HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translatePlaceUpdate S₀.Ω p (.var (LLBCSharp.tmpAssnVar tmpIdx))).substMany (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root))) Ψ = iprop(|={E}=> Ψ (.val hv_rv)) := fun Ψ => by
          rw [hp_var]; dsimp only [LLBCSharp.translatePlaceUpdate]; dsimp only [HLLC.Iris.wpM]; rw [substMany_var_of_lookup?_some htmp, HLLC.Iris.wpWith_val]
        have hwp_f : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root)).set (LLBCSharp.progVar p.rootVar) hv_rv)) Ψ :=
          fun k Ψ => by rw [hpre_eq]; exact wp_substMany_applyAssignHLLC_isBot (u := u) (k := k) hbot hwp_rv (fun _ => hv_la) (by rw [← hpre_eq]; exact hwp_upd) Ψ
        iexists hv_root, hv_rv; isplitl []
        · ipureintro; refine ⟨by rw [hh_here]; rfl, ?_, fun _ => hbind, hwp_f⟩
          intro hf; rw [hbot] at hf; cases hf
        · iexact Hvf_rv
      · have hρ_r := hρ_root (Bool.eq_false_iff.mpr hrbot)
        obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := assign_translate_upd (GF := GF) E prog_hllc hm_root (ρ_pre := ρ_pre_fn hv_root) hev hr hroot hρ_r
          (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_progVar tmpIdx p.rootVar).symm])
          (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_left rfl])
          (fun σ => by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_symVar tmpIdx σ).symm]) (fun _ => hbind)
        have hwp_f : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root)).set (LLBCSharp.progVar p.rootVar) hv_upd)) Ψ :=
          fun k Ψ => by rw [hpre_eq]; exact wp_substMany_applyAssignHLLC_isBot (u := u) (k := k) hbot hwp_rv (fun _ => hv_la) (by rw [← hpre_eq]; exact hwp_upd) Ψ
        iexists hv_root, hv_upd; isplitl []
        · ipureintro; refine ⟨hhu_upd, ?_, fun _ => hbind, hwp_f⟩
          intro hf; rw [hbot] at hf; cases hf
        · iexact Hvf_rv
    · have hv_p_nb : v_p.isBot = false := Bool.eq_false_iff.mpr hbot
      have hρ_r := hρ_root (val_isBot_false_of_lookup hv_look hv_p_nb)
      have hv_strip : v_p.stripLoans = v_p := by cases v_p with | loanShr _ _ => cases hv_p_nosh | _ => rfl
      have hv_no_lm : ∀ ℓ τ, v_p.stripLoans ≠ .loanMut ℓ τ := fun ℓ τ heq => by rw [hv_strip] at heq; subst heq; cases hv_p_ow
      obtain ⟨hv_p, hhu_p, hwp_p⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog_hllc hm_root hev.envStepRel hr (by decide)
        hroot hlook (by rw [hv_strip]; exact hv_p_nb) hv_no_lm
        (by rw [← EvalRvalEnvNoShr.lookup?_eq_of_ne_sym hev (LLBCSharp.progVar_ne_symVar p.rootVar)]; exact hρ_r) hρ_r
        (fun σ hs => (EvalRvalEnvNoShr.lookup?_symVar_eq_of_containsSym hev hs).symm)
      have hpre_eq : ρ_pre_fn hv_p = (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv := ite_eq_right hbot
      ihave ⟨%hbind, Hvf_rv⟩ := ownValFrac_bindValSymsEnv_agree v f_res v_llbc_rv hv_rv (ρ_pre_fn hv_p) $$ Hvf_rv
      obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := assign_translate_upd (GF := GF) E prog_hllc hm_root (ρ_pre := ρ_pre_fn hv_p) hev hr hroot hρ_r
        (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_progVar tmpIdx p.rootVar).symm, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (LLBCSharp.progVar_ne_anonVar p.rootVar u)])
        (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_left rfl])
        (fun σ => by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_symVar tmpIdx σ).symm, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (symVar_ne_anonVar σ u)]) (fun _ => hbind)
      have hwp_rv' : ∀ Ψ : HLLC.Iris.Post GF, HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateRval S₀.Ω rv).substMany (S₀.ρ.set (LLBCSharp.anonVar u) hv_p)) Ψ = iprop(|={E}=> Ψ (.val hv_rv)) := fun Ψ => by
        rw [substMany_set_of_hasVar_false (hasVar_anonVar_translateRval S₀.Ω rv u)]; exact hwp_rv Ψ
      have hwp_f : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
          HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
            HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).set (LLBCSharp.progVar p.rootVar) hv_upd)) Ψ :=
        fun k Ψ => by rw [hpre_eq]; exact wp_substMany_applyAssignHLLC_notBot (k := k) hv_p_nb hwp_p hwp_rv' (fun _ => hv_la) (by rw [← hpre_eq]; exact hwp_upd) Ψ
      iexists hv_p, hv_upd; isplitl []; · ipureintro; refine ⟨hhu_upd, fun _ => hhu_p, fun _ => hbind, hwp_f⟩
      · iexact Hvf_rv
  icases Hbr with ⟨%hv_p, %hv_upd, ⟨%hhu_upd, %hhu_p, %hbind, %hwp_final⟩, Hvf_rv⟩
  obtain ⟨_, _, hno_tmp, hρ_sym_all, hρ_id, hρ_back, hwf_final⟩ :=
    assign_rho_final_props hev hwf hroot hv_look hv_upd_sharp hΩ'' hu_none hv_sym hbind (hv_upd := hv_upd)
  let ρ_final := (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).set (LLBCSharp.progVar p.rootVar) hv_upd
  have hρ_anon : v_p.isBot = false → ρ_final.lookup? (LLBCSharp.anonVar u) = some hv_p := fun hnb => by
    have hpre_eq : ρ_pre_fn hv_p = (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv := by simp [ρ_pre_fn, hnb]
    rw [show ρ_final.lookup? (LLBCSharp.anonVar u) = (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).lookup? (LLBCSharp.anonVar u) from by
      simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set, (LLBCSharp.progVar_ne_anonVar p.rootVar u).symm]]
    rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun hrv => (hbind hrv).2) (fun σ => (symVar_ne_anonVar σ u).symm),
      hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_anonVar tmpIdx u).symm, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_left rfl]
  iapply (stmt_assign_noShr_finish hsub hr hroot hv_look hns_vh hv_p_ow hv_p_nosh hv_nosh hv_lmut hv_upd_sharp hΩ'' hu_none
    hv_p_sz hv_sz hb (henv.lookup hb) hhu_upd hhu_p hρ_anon
    (by simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set]) hno_tmp
    (fun σ hnfr => hρ_sym_all σ (Or.inl (Classical.not_not.mp hnfr))) (fun σ hc => hρ_sym_all σ (Or.inr hc))
    hρ_id hρ_back hv_p_lmut_ext hL_ext_dom_final) $$ [HΦ] Hinv Hvc_rv Hanon Hvf_rv Hpt Hv Hclose
  iintro %uMap' %fracsEnv' %loanFracsEnv' Hst_out
  iapply HΦ $$ %L' %uMap' %fracsEnv' %loanFracsEnv' %ρ_final [] Hst_out
  ipureintro; exact ⟨hL', hwf_final, hwp_final⟩

private theorem hasHoleAddr_block_bound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] :
    ∀ (vh : LLBCSharp.ValHole) {bi : PL.BlockId} {v_loc u_llbc : LLBC.Val} {a : PL.Addr},
      vh.insideBorrowedValue = false →
      v_loc.lookup (toLLBCValHole vh) = some u_llbc →
      LLBC.Iris.HasHoleAddr (GF := GF) (.block bi) v_loc (toLLBCValHole vh) a ⊢
        ⌜a.blockId = bi ∧ a.offset + u_llbc.sizeof ≤ v_loc.sizeof⌝
  | .here, bi, v_loc, u_llbc, a, _, hlook => by
    simp only [toLLBCValHole, LLBC.Val.lookup, Option.some.injEq] at hlook
    subst hlook
    dsimp only [toLLBCValHole, LLBC.Iris.HasHoleAddr, LLBC.Iris.RtLoc.toAddr?]
    iintro %ha; cases ha; ipureintro; exact ⟨rfl, by simp⟩
  | .step vh δ, bi, v_loc, u_llbc, a, hnb, hlook => by
    simp only [LLBCSharp.ValHole.insideBorrowedValue, Bool.or_eq_false_iff] at hnb
    dsimp only [toLLBCValHole, toLLBCValStep] at hlook ⊢
    cases δ with
    | borrowMut | loanShr => cases hnb.1
    | fst =>
      dsimp only [LLBC.Val.lookup] at hlook
      cases hlk : v_loc.lookup (toLLBCValHole vh) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        cases w with
        | pair v₀ v₁ =>
          rw [hlk] at hlook; cases hlook
          dsimp only [LLBC.Iris.HasHoleAddr]
          iintro Hha
          ihave ⟨%hbi, %hoff⟩ := hasHoleAddr_block_bound vh hnb.2 hlk $$ Hha
          have hle : a.offset + u_llbc.sizeof ≤ a.offset + (u_llbc.pair v₁).sizeof := by
            change a.offset + u_llbc.sizeof ≤ a.offset + (u_llbc.sizeof + v₁.sizeof)
            exact Nat.add_le_add_left (Nat.le_add_right _ _) _
          ipureintro; exact ⟨hbi, Nat.le_trans hle hoff⟩
        | _ => rw [hlk] at hlook; cases hlook
    | snd =>
      dsimp only [LLBC.Val.lookup] at hlook
      cases hlk : v_loc.lookup (toLLBCValHole vh) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        cases w with
        | pair v₀ v₁ =>
          rw [hlk] at hlook; cases hlook
          dsimp only [LLBC.Iris.HasHoleAddr]; rw [hlk]
          iintro ⟨%a₀, Hha, %ha⟩
          ihave ⟨%hbi, %hoff⟩ := hasHoleAddr_block_bound vh hnb.2 hlk $$ Hha
          subst ha
          have hle : (a₀.shift v₀.sizeof).offset + u_llbc.sizeof ≤ a₀.offset + (v₀.pair u_llbc).sizeof := by
            change (a₀.offset + v₀.sizeof) + u_llbc.sizeof ≤ a₀.offset + (v₀.sizeof + u_llbc.sizeof)
            exact Nat.le_of_eq (Nat.add_assoc _ _ _)
          ipureintro; exact ⟨hbi, Nat.le_trans hle hoff⟩
        | _ => rw [hlk] at hlook; cases hlook
    | left =>
      dsimp only [LLBC.Val.lookup] at hlook
      cases hlk : v_loc.lookup (toLLBCValHole vh) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        cases w with
        | left v₀ τ₁ =>
          rw [hlk] at hlook; cases hlook
          dsimp only [LLBC.Iris.HasHoleAddr]
          iintro ⟨%a₀, Hha, %ha⟩
          ihave ⟨%hbi, %hoff⟩ := hasHoleAddr_block_bound vh hnb.2 hlk $$ Hha
          subst ha
          have hle : (a₀.shift 1).offset + u_llbc.sizeof ≤ a₀.offset + (u_llbc.left τ₁).sizeof := by
            change (a₀.offset + 1) + u_llbc.sizeof ≤ a₀.offset + (1 + max u_llbc.sizeof τ₁.sizeof)
            rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_max_left _ _) 1) _
          ipureintro; exact ⟨hbi, Nat.le_trans hle hoff⟩
        | _ => rw [hlk] at hlook; cases hlook
    | right =>
      dsimp only [LLBC.Val.lookup] at hlook
      cases hlk : v_loc.lookup (toLLBCValHole vh) with
      | none => rw [hlk] at hlook; cases hlook
      | some w =>
        cases w with
        | right v₀ τ₀ =>
          rw [hlk] at hlook; cases hlook
          dsimp only [LLBC.Iris.HasHoleAddr]
          iintro ⟨%a₀, Hha, %ha⟩
          ihave ⟨%hbi, %hoff⟩ := hasHoleAddr_block_bound vh hnb.2 hlk $$ Hha
          subst ha
          have hle : (a₀.shift 1).offset + u_llbc.sizeof ≤ a₀.offset + (u_llbc.right τ₀).sizeof := by
            change (a₀.offset + 1) + u_llbc.sizeof ≤ a₀.offset + (1 + max τ₀.sizeof u_llbc.sizeof)
            rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_max_right _ _) 1) _
          ipureintro; exact ⟨hbi, Nat.le_trans hle hoff⟩
        | _ => rw [hlk] at hlook; cases hlook

theorem stmt_skip_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {s : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {Φ : PL.Iris.RtVal → Iris.IProp GF} :
    Φ .unit ⊢ WP (LLBC.Iris.toRuntimeStmt env .skip) @ s ; E [{ Φ }] := by
  rw [LLBC.Iris.toRuntimeStmt_skip]
  iintro HΦ
  iapply PL.Iris.twp_val
  iexact HΦ

theorem stmt_output_direct_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v : LLBCSharp.Val} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hr : LLBCSharp.ResolvePlace Ω .mut p h)
    (hbor_ns : h.insideBorrowedValue = false)
    (hlook : Ω.lookup h = some v)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ Φ .unit) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.output (ofSymbolicPlace p))) @ s ; E [{ Φ }] := by
  rcases state_lookup_var_root hr hlook with ⟨v_root, hroot, hv_look, hns⟩
  have hns_vh : (holeToValHole h).insideSharedValue = false := by rwa [← toLLBCValHole_insideSharedValue]
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, ⟨_, %hL_ext_dom⟩⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst0
  icases (OwnIntermWith.focus_var_env henv hroot) $$ Hst0 with
    ⟨%bi, %v_llbc, %hv_root, ⟨_, %henv_eq, _⟩, Hpt, Hov, Hrestore_st⟩
  icases (OwnValLoanFrac.lookup_peek hv_look hns_vh) $$ Hov with
    ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hllbc_look, _⟩, Hu, Hrestore_val⟩
  ihave Hov : OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root $$ [Hrestore_val Hu]
  · iapply Hrestore_val; iexact Hu
  rw [LLBC.Iris.toRuntimeStmt_output,
    ← show PL.Iris.EctxItem.output.fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).output from rfl]
  iapply (PL.Iris.twp_bind_fillItem .output)
  iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hroot henv_eq) $$ Hinv Hpt Hov
  iintro %a #Hha Hpt Hov
  dsimp only [PL.Iris.EctxItem.fillItem]
  ihave ⟨%hbi, %hoff⟩ := hasHoleAddr_block_bound (holeToValHole h)
    (by rw [holeToValHole_insideBorrowedValue]; exact hbor_ns) hllbc_look $$ Hha
  iapply (LLBC.Iris.twp_output_ptr hsub (Nat.le_trans (Nat.le_add_right _ _) hoff)) $$ Hinv [Hpt]
  · rw [hbi]; unfold LLBC.Iris.pointsToVar; iexact Hpt
  iintro Hpt'
  ihave Hpt : (LLBC.Iris.RtLoc.block bi ↦llbc{Iris.DFrac.own 1} v_llbc) $$ [Hpt']
  · rw [← hbi]; unfold LLBC.Iris.pointsToVar; iexact Hpt'
  ihave Hst0' : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hrestore_st Hpt Hov]
  · iapply Hrestore_st; iframe Hpt Hov
  ihave Hst' : OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst0']
  · iapply (OwnIntermWith.to_state hL_ext_dom); iexact Hst0'
  iapply Hcont; iexact Hst'

theorem hasVar_tmpVar_translateRval (Ω : LLBCSharp.State) (rv : LLBCSharp.Rval)
    (idx : Nat) :
    HLLC.Expr.hasVar (LLBCSharp.tmpVar idx) (LLBCSharp.translateRval Ω rv) = false := by
  cases rv with
  | op op => exact hasVar_tmpVar_translateOperand Ω op idx
  | unop uop op =>
    change HLLC.Expr.hasVar (LLBCSharp.tmpVar idx) (LLBCSharp.translateOperand Ω op) = false
    exact hasVar_tmpVar_translateOperand Ω op idx
  | binop bop op₀ op₁ =>
    change (HLLC.Expr.hasVar (LLBCSharp.tmpVar idx) (LLBCSharp.translateOperand Ω op₀) ||
      HLLC.Expr.hasVar (LLBCSharp.tmpVar idx) (LLBCSharp.translateOperand Ω op₁)) = false
    simp [hasVar_tmpVar_translateOperand]
  | mutBorrow p | sharedBorrow p | reservedBorrow p | rawPtr p =>
    exact hasVar_tmpVar_translatePlace Ω p idx

theorem hasVar_tmpVar_applyAssignHLLC (Ω : LLBCSharp.State) (p : LLBCSharp.Place)
    (rv : LLBCSharp.Rval) (v v_p : LLBCSharp.Val) (u : LLBCSharp.Unnamed)
    {k : HLLC.Expr} {idx : Nat} (tmpIdx : Nat := u)
    (hk : HLLC.Expr.hasVar (LLBCSharp.tmpVar idx) k = false) :
    HLLC.Expr.hasVar (LLBCSharp.tmpVar idx)
      (LLBCSharp.applyAssignHLLC Ω p rv v v_p u k tmpIdx) = false := by
  dsimp only [LLBCSharp.applyAssignHLLC]
  have hret_var :
      HLLC.Expr.hasVar (LLBCSharp.tmpVar idx) (.var (LLBCSharp.tmpAssnVar tmpIdx)) = false :=
    beq_false_of_ne (tmpAssnVar_ne_tmpVar tmpIdx idx)
  have hupd :
      HLLC.Expr.hasVar (LLBCSharp.tmpVar idx)
        (.letIn (LLBCSharp.progVar p.rootVar)
          (LLBCSharp.translatePlaceUpdate Ω p (.var (LLBCSharp.tmpAssnVar tmpIdx))) k) = false := by
    simp [HLLC.Expr.hasVar, hasVar_tmpVar_translatePlaceUpdate Ω p hret_var, hk]
  let k_sym :=
    match rv with
    | .op _ | .unop _ _ | .binop _ _ _ =>
      LLBCSharp.bindValSyms v (.var (LLBCSharp.tmpAssnVar tmpIdx))
        (.letIn (LLBCSharp.progVar p.rootVar)
          (LLBCSharp.translatePlaceUpdate Ω p (.var (LLBCSharp.tmpAssnVar tmpIdx))) k)
    | _ =>
      .letIn (LLBCSharp.progVar p.rootVar)
        (LLBCSharp.translatePlaceUpdate Ω p (.var (LLBCSharp.tmpAssnVar tmpIdx))) k
  have hsym : HLLC.Expr.hasVar (LLBCSharp.tmpVar idx) k_sym = false := by
    cases rv <;> first | exact bindValSyms_hasVar_tmpVar_false _ _ _ idx hret_var hupd | exact hupd
  have heval :
      HLLC.Expr.hasVar (LLBCSharp.tmpVar idx)
        (.letIn (LLBCSharp.tmpAssnVar tmpIdx) (LLBCSharp.translateRval Ω rv) k_sym) = false := by
    simp [HLLC.Expr.hasVar, hasVar_tmpVar_translateRval Ω rv idx, hsym]
  dsimp only [k_sym] at heval
  by_cases hbot : v_p.isBot = true
  · simp [hbot]; exact heval
  · simp [hbot, HLLC.Expr.hasVar, hasVar_tmpVar_translatePlace Ω p idx,
      hasVar_tmpVar_translateRval Ω rv idx]
    intro _ _; exact hsym

end StmtSound

/-! ## Section 10: General Place Resolution & HLLC Place Translation (with Shared Loans) -/

section GeneralPlaceRes

/-- Every `.borrowShr` or `.borrowRes` nested inside a shared-loan payload `w_s` in `Ω`
    has a backing `.loanShr` in `Ω`. -/
def State.SharedLoansBorrowsHaveLoan (Ω : LLBCSharp.State) : Prop :=
  ∀ ℓ_s w_s ℓ, Ω.findSharedLoanVal? ℓ_s = some w_s →
    w_s.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ

theorem State.SharedLoansBorrowsHaveLoan.of_wf {Ω : LLBCSharp.State} (hwf : Ω.WF) :
    State.SharedLoansBorrowsHaveLoan Ω :=
  fun _ _ ℓ hfind hb => hwf.borrowShrResHasLoan ℓ (containsBorrowShrRes_of_findSharedLoanVal? hfind hb)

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

theorem ValMatchesLLBC.stripLoans_sym {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {u : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val}
    {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty}
    (hm : ValMatchesLLBC L S ρ u u_llbc hu) (hsym : u.stripLoans = .sym σ τ) :
    ρ.lookup? (symVar σ) = some hu := by
  induction u generalizing u_llbc with
  | sym σ' τ' =>
    simp only [LLBCSharp.Val.stripLoans, LLBCSharp.Val.sym.injEq] at hsym
    rcases hsym with ⟨rfl, rfl⟩; exact hm.1
  | loanShr _ w ih =>
    exact ih hm.2 (by simpa [LLBCSharp.Val.stripLoans] using hsym)
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | bot _ | loanMut _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [LLBCSharp.Val.stripLoans] at hsym

private theorem val_stripLoans_idem : ∀ (w : LLBCSharp.Val), w.stripLoans.stripLoans = w.stripLoans
  | .loanShr _ w => val_stripLoans_idem w
  | .lit _ | .rawPtr _ _ _ | .pair _ _ | .left _ _ | .right _ _ | .bot _ | .loanMut _ _
  | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => rfl

theorem translatePlace_of_valMatches {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] (E : CoPset) (prog : HLLC.Prog)
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ₀ ρ₁ : HLLCEnv}
    {Ω₀ Ω₁ : LLBCSharp.State}
    (hstep : EnvStepRel Ω₀ Ω₁)
    (hfind : ∀ ℓ, Ω₁.findSharedLoanVal? ℓ = Ω₀.findSharedLoanVal? ℓ)
    (hall₀ : Ω₀.AllUniqueAbs) (huniq₀ : Ω₀.UniqueLoanShr)
    (hall₁ : Ω₁.AllUniqueAbs) (huniq₁ : Ω₁.UniqueLoanShr)
    (hsym : ∀ σ, Ω₁.containsSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ))
    (hval₁ : ∀ ℓ v_shr, Ω₁.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ₁ v_shr u_pl hv_s)
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {u : LLBCSharp.Val}
    (hres : LLBCSharp.ResolvePlace Ω₁ k p h) (hlook : Ω₁.lookup h = some u)
    (hnb : u.stripLoans.isBot = Bool.false) (hnm : ∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ)
    {v_root : LLBCSharp.Val} {u_root : LLBC.Val} {hv_root : HLLC.Val}
    (hroot : Ω₁ (.var p.rootVar) = some v_root)
    (hρ₀ : ρ₀.lookup? (progVar p.rootVar) = some hv_root)
    (hm_root : ValMatchesLLBC L S ρ₁ v_root u_root hv_root) :
    ∃ u_llbc hu, ValMatchesLLBC L S ρ₁ u u_llbc hu ∧
      ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog ((translatePlace Ω₀ p).substMany ρ₀) Ψ =
          iprop(|={E}=> Ψ (.val hu)) := by
  have haux := @LLBCSharp.ResolvePlace.rec Ω₁
    (fun k p h hres' => ∀ {u : LLBCSharp.Val},
      Ω₁.lookup h = some u → u.stripLoans.isBot = Bool.false →
      (∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ) →
      Ω₁ (.var p.rootVar) = some v_root →
      ρ₀.lookup? (progVar p.rootVar) = some hv_root →
      ∃ u_llbc hu, ValMatchesLLBC L S ρ₁ u u_llbc hu ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlace Ω₀ p).substMany ρ₀) Ψ =
            iprop(|={E}=> Ψ (.val hu)))
    (fun k p h _ => ∀ {u : LLBCSharp.Val},
      Ω₁.lookup h = some u → u.stripLoans.isBot = Bool.false →
      (∀ ℓ τ, u.stripLoans ≠ .loanMut ℓ τ) →
      Ω₁ (.var p.rootVar) = some v_root →
      ρ₀.lookup? (progVar p.rootVar) = some hv_root →
      ∃ u_llbc hu, ValMatchesLLBC L S ρ₁ u u_llbc hu ∧
        ∀ Ψ : HLLC.Iris.Post GF,
          HLLC.Iris.wpM E prog ((translatePlace Ω₀ p).substMany ρ₀) Ψ =
            iprop(|={E}=> Ψ (.val hu)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · exact haux hlook hnb hnm hroot hρ₀
  · intro _ x _ _ _ hl _ _ hr hp₀
    change Ω₁ (.var x) = some _ at hl hr
    rw [hr] at hl; cases hl
    exact ⟨u_root, hv_root, hm_root, fun Ψ => wp_substMany_translatePlace_var hp₀ Ψ⟩
  · intro _ q h₀ a b _ hlq ih _ hl _ _ hr hp₀
    change (match Ω₁.lookup h₀ with | some (.pair a _) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, ⟨u₀_l, _, hu₀, _, rfl, rfl, hm₀, _⟩, hevq⟩ :=
      ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    exact ⟨u₀_l, hu₀, hm₀, fun Ψ => wp_substMany_translatePlace_proj_fst hevq Ψ⟩
  · intro _ q h₀ a b _ hlq _ ih _ hl _ _ hr hp₀
    change (match Ω₁.lookup h₀ with | some (.pair _ b) => some b | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, ⟨_, u₁_l, _, hu₁, rfl, rfl, _, hm₁⟩, hevq⟩ :=
      ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    exact ⟨u₁_l, hu₁, hm₁, fun Ψ => wp_substMany_translatePlace_proj_snd hevq Ψ⟩
  · intro k' q h₀ a τ₁ hpin hlq ih u' hl hnb' hnm' hr hp₀
    have hres_cur : LLBCSharp.ResolvePlace Ω₁ k' (.proj q .left) (h₀.step .left) := .projSumLeft hpin hlq
    have hl_orig := hl
    change (match Ω₁.lookup h₀ with | some (.left a _) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, ⟨u₀_l, _, hu₀, rfl, _, rfl, hm₀⟩, hevq⟩ :=
      ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    refine ⟨u₀_l, hu₀, hm₀, fun Ψ => wp_substMany_translatePlace_proj_left ?_ (fun _ => hevq) Ψ⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
      hres_rd hlook_rd hres_cur hl_orig hnb' hnm'
    have hu_sym := (hrel.stripLoans_sym_iff (by rw [val_stripLoans_idem]; exact hnb')
      (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
    rw [val_stripLoans_idem] at hu_sym
    rw [hsym σ (EnvState.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_sym hu_sym))]
    exact hm₀.stripLoans_sym hu_sym
  · intro k' q h₀ b τ₀ hpin hlq ih u' hl hnb' hnm' hr hp₀
    have hres_cur : LLBCSharp.ResolvePlace Ω₁ k' (.proj q .right) (h₀.step .right) := .projSumRight hpin hlq
    have hl_orig := hl
    change (match Ω₁.lookup h₀ with | some (.right b _) => some b | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, _, ⟨u₀_l, _, hu₀, rfl, _, rfl, hm₀⟩, hevq⟩ :=
      ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    refine ⟨u₀_l, hu₀, hm₀, fun Ψ => wp_substMany_translatePlace_proj_right ?_ (fun _ => hevq) Ψ⟩
    intro v_rd σ τ hrd hstrip
    obtain ⟨hres_rd, hlook_rd, _⟩ := LLBCSharp.readPlace_of_readPlace? hrd
    have hrel := ResolvePlace.stripLoans_rel_of_envStepRel hstep hfind hall₀ huniq₀ hall₁ huniq₁
      hres_rd hlook_rd hres_cur hl_orig hnb' hnm'
    have hu_sym := (hrel.stripLoans_sym_iff (by rw [val_stripLoans_idem]; exact hnb')
      (by rw [val_stripLoans_idem]; exact hnm') σ τ).mp (by rw [val_stripLoans_idem]; exact hstrip)
    rw [val_stripLoans_idem] at hu_sym
    rw [hsym σ (EnvState.containsSym_of_lookup hl_orig (Val.containsSym_of_stripLoans_sym hu_sym))]
    exact hm₀.stripLoans_sym hu_sym
  · intro _ q h₀ ℓ a _ _ hlq ih _ hl _ _ hr hp₀
    change (match Ω₁.lookup h₀ with | some (.borrowMut _ a) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨_, hu, ⟨a_l, rfl, hma⟩, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    exact ⟨a_l, hu, hma, fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlace_deref]; exact hevq Ψ⟩
  · intro q h₀ h_loan ℓ τ_b w _ hlq hln ih _ hl _ _ hr hp₀
    rw [hln] at hl; cases hl
    obtain ⟨_, hu, ⟨u_pl_b, rfl, hS_b⟩, hevq⟩ := ih hlq rfl (fun _ _ h => by cases h) hr hp₀
    have hf₁ : Ω₁.findSharedLoanVal? ℓ = some w :=
      State.findSharedLoanVal?_of_lookup (huniq₁ ℓ) hln (hall₁.uniqueAbsIn h_loan)
        (by simp [LLBCSharp.Val.findSharedLoan?])
    obtain ⟨u_pl, hv_s, hS_s, hmw⟩ := hval₁ ℓ w hf₁
    rw [hS_b] at hS_s; cases hS_s
    exact ⟨u_pl_b, hu, ⟨hS_b, hmw⟩,
      fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translatePlace_deref]; exact hevq Ψ⟩
  · intro _ _ _ _ ih; exact ih
  · intro _ h₀ ℓ w _ hlq ih _ hl hnb' hnm' hr hp₀
    change (match Ω₁.lookup h₀ with | some (.loanShr _ a) => some a | _ => none) = some _ at hl
    rw [hlq] at hl; cases hl
    obtain ⟨w_l, hu, ⟨_, hmw⟩, hevq⟩ := ih hlq hnb' hnm' hr hp₀
    exact ⟨w_l, hu, hmw, hevq⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem OwnValLoanFrac.peek_pair {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {v₀ v₁ : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.pair v₀ v₁) u_llbc hu ⊢
      ∃ u₀ u₁, ⌜u_llbc = .pair u₀ u₁ ∧ u₀.sizeof = v₀.sizeof⌝ ∗
        OwnValLoanFrac L S ρ fb fl (.pair v₀ v₁) u_llbc hu := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%u₀, %u₁, %h₀, %h₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
  icases OwnValLoanFrac.sizeof_eq $$ H₀ with %hsz₀
  iexists u₀, u₁; isplitl []; · ipureintro; exact ⟨hp.1, hsz₀⟩
  iexists u₀, u₁, h₀, h₁, fb₀, fb₁, fl₀, fl₁; iframe H₀ H₁; ipureintro; exact hp

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem OwnValLoanFrac.peek_borrowMut {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {ℓ : LLBCSharp.Loan} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.borrowMut ℓ v) u_llbc hu ⊢
      ∃ u_in, ⌜u_llbc = .borrowMut (L ℓ) u_in⌝ ∗
        OwnValLoanFrac L S ρ fb fl (.borrowMut ℓ v) u_llbc hu := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%u_in, %heq, Hin⟩
  iexists u_in; isplitl []; · ipureintro; exact heq
  iexists u_in; iframe Hin; ipureintro; exact heq

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem OwnValLoanFrac.peek_borrowShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.borrowShr ℓ τ) u_llbc hu ⊢
      ∃ a_pl u_pl hv_s,
        ⌜u_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_pl, hv_s) ∧ hu = hv_s⌝ ∗
        (L ℓ ↦addr a_pl) ∗
        OwnValLoanFrac L S ρ fb fl (.borrowShr ℓ τ) u_llbc hu := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
  iexists a_pl, u_pl, hv_s
  isplitl []; · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  isplitl []; · iexact Haddr
  iexists q, a_pl, u_pl, hv_s; iframe Hshr Haddr; ipureintro; exact hp

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem OwnValLoanFrac.peek_loanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {fb fl : FracMap} {ℓ : LLBCSharp.Loan} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl (.loanShr ℓ v) u_llbc hu ⊢
      ∃ a v_in_llbc,
        ⌜u_llbc = .loanShr (L ℓ) v_in_llbc ∧ S ℓ = some (v_in_llbc.stripShrLoans, hu) ∧
          ValMatchesLLBC L S ρ v v_in_llbc.stripShrLoans hu⌝ ∗
        (L ℓ ↦addr a) ∗
        OwnValLoanFrac L S ρ fb fl (.loanShr ℓ v) u_llbc hu := by
  dsimp only [OwnValLoanFrac]
  iintro ⟨%q_k, %q_o, %a, %v_in, %fl_in, %hp, #Haddr, Hpay⟩
  icases OwnShrPayload.valMatchesLLBC $$ Hpay with %hm
  iexists a, v_in
  isplitl []; · ipureintro; exact ⟨hp.2.1, hp.2.2.1, hm⟩
  isplitl []; · iexact Haddr
  iexists q_k, q_o, a, v_in, fl_in; iframe Haddr Hpay; ipureintro; exact hp

/-- Option-A shared-loan accessor focusing a positive pool fraction `(L ℓ) ↦shr{q} u_pl` and
    pure `ValMatchesLLBC L S ρ w u_pl hv_s` for any `.loanShr ℓ w` in `Ω`. -/
def HasShrLoanAccM (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (Ω : LLBCSharp.State) (P_all : IProp GF) : Prop :=
  ∀ (h_loan : LLBCSharp.Hole) (ℓ : LLBCSharp.Loan) (w : LLBCSharp.Val),
    Ω.lookup h_loan = some (.loanShr ℓ w) →
    P_all ⊢ ∃ (q : Qp) (u_pl : LLBC.Val) (hv_s : HLLC.Val),
      ⌜S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ w u_pl hv_s⌝ ∗
      ((L ℓ) ↦shr{q} u_pl) ∗
      (((L ℓ) ↦shr{q} u_pl) -∗ P_all)

/-- Option-A place-resolution focus result: either an owned root hole (`insideSharedValue = false`)
    or a shared-loan payload hole carrying `(L ℓ_s) ↦shr{q_s} u_pl` and pure `ValMatchesLLBC` at
    `stripShrValHole vh_sub`. -/
def PlaceFocusM (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (Ω : LLBCSharp.State) (bi : PL.BlockId) (p_root : LLBCSharp.Var)
    (v_root : LLBCSharp.Val) (dq : Iris.DFrac) (v_loc : LLBC.Val) (hv_root : HLLC.Val)
    (f fl : FracMap) (P_rest : IProp GF) (h : LLBCSharp.Hole) (a : PL.Addr) : IProp GF := iprop(
  (⌜h.root = .id (.var p_root) ∧ (holeToValHole h).insideSharedValue = Bool.false⌝ ∗
    LLBC.Iris.HasHoleAddr (.block bi) v_loc (toLLBCValHole (holeToValHole h)) a ∗
    ((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest) ∨
  (∃ (ℓ_s : LLBCSharp.Loan) (q_s : Qp) (a_r : PL.Addr) (u_pl : LLBC.Val) (hv_s : HLLC.Val)
      (h_loan : LLBCSharp.Hole) (w_s : LLBCSharp.Val) (atLoan : Bool) (vh_sub : LLBCSharp.ValHole),
    ⌜Ω.lookup h_loan = some (.loanShr ℓ_s w_s) ∧ S ℓ_s = some (u_pl, hv_s) ∧
      ValMatchesLLBC L S ρ w_s u_pl hv_s ∧
      (if atLoan then h = h_loan ∧ vh_sub = .here
       else h = (h_loan.step .loanShr).append vh_sub)⌝ ∗
    ((L ℓ_s) ↦addr a_r) ∗
    ((L ℓ_s) ↦shr{q_s} u_pl) ∗
    LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a ∗
    (((L ℓ_s) ↦shr{q_s} u_pl) -∗
      (((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest))))

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem hasShrLoanAccM_of_pool {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {Ω : LLBCSharp.State} {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f_root fl_root : FracMap} {P_extra : IProp GF}
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ))
    (hval : ∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ v_shr u_pl hv_s) :
    HasShrLoanAccM L S ρ Ω
      iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗
        OwnValLoanFrac L S ρ f_root fl_root v_root v_loc hv_root ∗
        (shrTokBag L S f_pool ls_pool ∗ P_extra)) := by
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
  icases (shrTokBag_extract_single L S hfp hmem hls).mp $$ Hpool with ⟨Htok, Hpool_rest⟩
  dsimp only [optShrTok]
  icases Htok with ⟨%a_pl, %u_pl', %hv_s', %hS', Hshr, #Haddr⟩
  rw [hSℓ] at hS'; cases hS'
  icases shrLoanTokFrac_extract_uniform (L ℓ) q u_pl $$ Hshr with ⟨%q_unif, Hshr_unif, Hclose_unif⟩
  iexists q_unif, u_pl, hv_s
  isplitl []; · ipureintro; exact ⟨hSℓ, hmw⟩
  isplitl [Hshr_unif]; · iexact Hshr_unif
  iintro Hshr
  ihave Hshr_back := Hclose_unif $$ Hshr
  iframe Hloc Hv Hextra
  iapply (shrTokBag_extract_single L S hfp hmem hls).mpr
  iframe Hpool_rest
  dsimp only [optShrTok]
  iexists a_pl, u_pl, hv_s; iframe Hshr_back Haddr; ipureintro; exact hSℓ

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem twp_place_projM_cps {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {p : LLBC.Place} {f : LLBC.Field}
    {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP (LLBC.Iris.toRuntimePlace env p) @ s; E [{ w,
        ∃ a, ⌜w = .val [.ptr a]⌝ ∗ Φ (.val [.ptr (a.shift (PL.compileFieldOffset p.ty f))]) }] -∗
      WP (LLBC.Iris.toRuntimePlace env (p.proj f)) @ s; E [{ Φ }] := by
  iintro Hwp
  simp only [LLBC.Iris.toRuntimePlace_proj]
  rw [← show (PL.Iris.EctxItem.proj (PL.compileFieldOffset p.ty f)).fillItem
        (LLBC.Iris.toRuntimePlace env p) =
      .proj (LLBC.Iris.toRuntimePlace env p) (PL.compileFieldOffset p.ty f) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.proj (PL.compileFieldOffset p.ty f)))
  iapply Iris.twp.wand $$ Hwp
  iintro %w ⟨%a, %hw, HΦ⟩; subst hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply PL.Iris.twp_proj
  iexact HΦ

private theorem lookup_step_loanShr_appendM {Ω : LLBCSharp.State} {h_loan : LLBCSharp.Hole}
    {ℓ : LLBCSharp.Loan} {w : LLBCSharp.Val} {vh : LLBCSharp.ValHole}
    (hl : Ω.lookup h_loan = some (.loanShr ℓ w)) :
    Ω.lookup ((h_loan.step .loanShr).append vh) = w.lookup vh :=
  LLBCSharp.State.lookup_append (by simp only [LLBCSharp.State.lookup, hl]) vh

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem twp_resolvePlaceM_simple_proj {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f fl : FracMap} {P_rest : IProp GF}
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
      HasShrLoanAccM L S ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ ((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) -∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root -∗ P_rest -∗
        (∀ a, PlaceFocusM L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h₀ a -∗ Ψ (.val [.ptr a])) -∗
        WP (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Ψ }])
    (hacc : HasShrLoanAccM L S ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest))
    (hroot : Ω (.var (p.proj f_cs).rootVar) = some v_root)
    (henv : env (p.proj f_cs).rootVar = some bi) :
    ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ ((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) -∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root -∗ P_rest -∗
      (∀ a, PlaceFocusM L S ρ Ω bi (p.proj f_cs).rootVar v_root dq v_loc hv_root f fl P_rest (h₀.step δ) a -∗
        Φ (.val [.ptr a])) -∗
      WP (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace (p.proj f_cs))) @ s; E [{ Φ }] := by
  iintro #Hinv Hloc Hv Hrest HΦ
  dsimp only [ofSymbolicPlace]
  iapply twp_place_projM_cps
  iapply (ih_wp hacc hroot henv) $$ Hinv Hloc Hv Hrest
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

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem twp_resolvePlaceM_cps {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f fl : FracMap} {P_rest : IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    (hres : LLBCSharp.ResolvePlace Ω k p h)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hacc : HasShrLoanAccM L S ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest))
    (hroot : Ω (.var p.rootVar) = some v_root)
    (henv : env p.rootVar = some bi) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      ((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) -∗
      OwnValLoanFrac L S ρ f fl v_root v_loc hv_root -∗
      P_rest -∗
      (∀ a, PlaceFocusM L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗
        Φ (.val [.ptr a])) -∗
      WP (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }] := by
  have haux := @LLBCSharp.ResolvePlace.rec Ω
    (fun k p h _ => ∀ {Φ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAccM L S ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ ((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) -∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root -∗ P_rest -∗
        (∀ a, PlaceFocusM L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗ Φ (.val [.ptr a])) -∗
        WP (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    (fun k p h _ => ∀ {Φ : PL.Iris.RtVal → IProp GF},
      HasShrLoanAccM L S ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest) →
      Ω (.var p.rootVar) = some v_root → env p.rootVar = some bi →
      ⊢@{IProp GF} LLBC.Iris.LLBCInv -∗ ((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) -∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root -∗ P_rest -∗
        (∀ a, PlaceFocusM L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗ Φ (.val [.ptr a])) -∗
        WP (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · exact haux hacc hroot henv
  · intro _ x _ _ _ _ _ henv'
    dsimp only [LLBCSharp.Place.rootVar] at henv'
    simp only [ofSymbolicPlace]
    iintro _ Hloc Hv Hrest HΦ
    iapply (LLBC.Iris.twp_place_var henv')
    iapply HΦ
    dsimp only [PlaceFocusM, holeToValHole, toLLBCValHole]; ileft
    isplit; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []; · iapply LLBC.Iris.HasHoleAddr.block_here
    · iframe Hloc Hv Hrest
  · intro _ q h₀ _ _ _ hlook ih _ hacc' hr' he'
    refine twp_resolvePlaceM_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .fst, PL.Addr.shift_zero]
        exact LLBC.Iris.HasHoleAddr.step_fst)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .fst, PL.Addr.shift_zero]
        exact LLBC.Iris.HasShrHoleAddr.step_fst)
      ih hacc' hr' he'
  · intro _ q h₀ v₀ v₁ _ hlook hfst ih _ hacc' hr' he'
    dsimp only [LLBCSharp.Place.rootVar] at hr'
    iintro #Hinv Hloc Hv Hrest HΦ
    dsimp only [ofSymbolicPlace, ofSymbolicField]
    iapply twp_place_projM_cps
    iapply (ih hacc' hr' he') $$ Hinv Hloc Hv Hrest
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
        obtain ⟨u_llbc, _, hlu, _, hmp⟩ := ValMatchesLLBC.lookup hlook_w hmw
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
    refine twp_resolvePlaceM_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
      (fun vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .left]
        exact LLBC.Iris.HasHoleAddr.step_left)
      (fun a_r u_pl vh a => by
        rw [ofSymbolicPlace_ty, compileFieldOffset_ofSymbolic q.ty .left]
        exact LLBC.Iris.HasShrHoleAddr.step_left)
      ih hacc' hr' he'
  · intro _ q h₀ _ _ _ hlook ih _ hacc' hr' he'
    refine twp_resolvePlaceM_simple_proj (fun _ _ hl => by rw [hlook] at hl; cases hl) rfl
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
    iintro #Hinv Hloc Hv Hrest HΦ
    iapply (PL.Iris.twp_bind_fillItem (.load 1))
    iapply (ih hacc' hr' he') $$ Hinv Hloc Hv Hrest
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
      iapply (LLBC.Iris.twp_deref_mut_load hsub hlu (by simpa using hns)) $$ Hinv Hha Hloc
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
        obtain ⟨_, _, hlu, _, ⟨_, rfl, _⟩⟩ := ValMatchesLLBC.lookup hlook_w hmw
        iapply (LLBC.Iris.twp_shr_deref_mut_load hlu (stripShrValHole_insideSharedValue_false vh_sub)) $$ Haddr_s Hsha Hshr_s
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
    iintro #Hinv Hloc Hv Hrest HΦ
    iapply (PL.Iris.twp_bind_fillItem (.load 1))
    iapply (ih hacc' hr' he') $$ Hinv Hloc Hv Hrest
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
      iapply (LLBC.Iris.twp_deref_shr_load hsub hlu (by simpa using hns)) $$ Hinv Hha Hloc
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
        obtain ⟨_, _, hlu, _, ⟨_, rfl, _⟩⟩ := ValMatchesLLBC.lookup hlook_w hmw_s
        iapply (LLBC.Iris.twp_shr_deref_shr_load hlu (stripShrValHole_insideSharedValue_false vh_sub)) $$ Haddr_s Hsha Hshr_s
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
    iintro #Hinv Hloc Hv Hrest HΦ
    iapply Iris.twp.twp_fupd
    iapply (ih hacc' hr' he') $$ Hinv Hloc Hv Hrest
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
      imod (LLBC.Iris.llbcInv_loanShr_addr hsub hlu (by simpa using hns)) $$ Hinv [Hloc] with ⟨Hloc, #Haddr⟩
      · iframe Hha Hloc
      icases hacc' h₀ ℓ w hlook_orig $$ [Hloc Hv Hrest] with
        ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hmw_new⟩, Hshr_new, Hclose_new⟩
      · iframe Hloc Hv Hrest
      imodintro; iapply HΦ; iright
      iexists ℓ, q_new, a₀, u_pl_new, hv_s_new, h₀, w, Bool.false, .here
      isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hlook_orig, hS_new, hmw_new, rfl⟩
      isplitl []; · iexact Haddr
      isplitl [Hshr_new]; · iexact Hshr_new
      isplitl []; · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
      · iexact Hclose_new
    · cases atLoan with
      | true =>
        obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
        imodintro; iapply HΦ; iright
        iexists ℓ, q_s, a_r, u_pl, hv_s, h₀, w, Bool.false, .here
        isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hl_loan, hS, hmw, rfl⟩
        isplitl []; · iexact Haddr_s
        isplitl [Hshr_s]; · iexact Hshr_s
        isplitl []; · iexact Hsha
        · iexact Hclose
      | false =>
        imodintro; iapply HΦ; iright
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
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    exact ⟨h, hin, hlook⟩

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem twp_resolvePlaceInM_cps {s : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {bi : PL.BlockId} {v_root : LLBCSharp.Val} {dq : Iris.DFrac}
    {v_loc : LLBC.Val} {hv_root : HLLC.Val} {f fl : FracMap} {P_rest : IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) :
    ∀ {k : LLBCSharp.Cap} {p : LLBCSharp.Place} {h : LLBCSharp.Hole},
      LLBCSharp.ResolvePlaceIn Ω k p h →
      ∀ {Φ : PL.Iris.RtVal → IProp GF},
        HasShrLoanAccM L S ρ Ω iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) ∗ OwnValLoanFrac L S ρ f fl v_root v_loc hv_root ∗ P_rest) →
        Ω (.var p.rootVar) = some v_root →
        env p.rootVar = some bi →
        ⊢@{IProp GF}
          LLBC.Iris.LLBCInv -∗
          ((LLBC.Iris.RtLoc.block bi) ↦llbc{dq} v_loc) -∗
          OwnValLoanFrac L S ρ f fl v_root v_loc hv_root -∗
          P_rest -∗
          (∀ a, PlaceFocusM L S ρ Ω bi p.rootVar v_root dq v_loc hv_root f fl P_rest h a -∗
            Φ (.val [.ptr a])) -∗
          WP (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) @ s; E [{ Φ }]
  | _, _, .id _, .sub hres, _, hacc, hroot, henv => twp_resolvePlaceM_cps hsub hres hacc hroot henv
  | _, _, .abs _ _, .sub hres, _, hacc, hroot, henv => twp_resolvePlaceM_cps hsub hres hacc hroot henv
  | _, _, .step h₀ _, hin, _, hacc, hroot, henv => by
    cases hin with
    | sub hres => exact twp_resolvePlaceM_cps hsub hres hacc hroot henv
    | @sharedLoan _ _ ℓ w hin' hlook =>
      iintro #Hinv Hloc Hv Hrest HΦ
      iapply Iris.twp.twp_fupd
      iapply (twp_resolvePlaceInM_cps hsub hin' hacc hroot henv) $$ Hinv Hloc Hv Hrest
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
        imod (LLBC.Iris.llbcInv_loanShr_addr hsub hlu (by simpa using hns)) $$ Hinv [Hloc] with ⟨Hloc, #Haddr⟩
        · iframe Hha Hloc
        icases hacc h₀ ℓ w hlook_orig $$ [Hloc Hv Hrest] with
          ⟨%q_new, %u_pl_new, %hv_s_new, ⟨%hS_new, %hmw_new⟩, Hshr_new, Hclose_new⟩
        · iframe Hloc Hv Hrest
        imodintro; iapply HΦ; iright
        iexists ℓ, q_new, a₀, u_pl_new, hv_s_new, h₀, w, Bool.false, .here
        isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hlook_orig, hS_new, hmw_new, rfl⟩
        isplitl []; · iexact Haddr
        isplitl [Hshr_new]; · iexact Hshr_new
        isplitl []; · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
        · iexact Hclose_new
      · cases atLoan with
        | true =>
          obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hlook; cases hlook
          imodintro; iapply HΦ; iright
          iexists ℓ, q_s, a_r, u_pl, hv_s, h₀, w, Bool.false, .here
          isplit; · ipureintro; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hl_loan, hS, hmw, rfl⟩
          isplitl []; · iexact Haddr_s
          isplitl [Hshr_s]; · iexact Hshr_s
          isplitl []; · iexact Hsha
          · iexact Hclose
        | false =>
          imodintro; iapply HΦ; iright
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

private theorem readSlice_append_eq {σ : PL.Iris.RtState} {addr : PL.Addr} {vs₁ vs₂ : PL.PLVal}
    (h₁ : σ.readSlice addr vs₁.length = some vs₁)
    (h₂ : σ.readSlice (addr.shift vs₁.length) vs₂.length = some vs₂) :
    σ.readSlice addr (vs₁ ++ vs₂).length = some (vs₁ ++ vs₂) := by
  induction vs₁ generalizing addr with
  | nil => simpa [PL.Addr.shift_zero] using h₂
  | cons c rest ih =>
    obtain ⟨hc, hrest⟩ := PL.Iris.RtState.readSlice_cons_iff.mp h₁
    refine PL.Iris.RtState.readSlice_cons_iff.mpr ⟨hc, ih hrest ?_⟩
    simpa [PL.Addr.shift_shift, Nat.add_comm] using h₂

private theorem ownPlainVal_hasNoLoanShr {u_llbc : LLBC.Val} {hu : HLLC.Val}
    (hp : OwnPlainVal u_llbc hu) : u_llbc.hasNoLoanShr = Bool.true := by
  induction hp <;> simp_all [LLBC.Val.hasNoLoanShr]

private theorem valMatchesLLBC_hasNoLoanShr {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hv : HLLC.Val}
    (hm : ValMatchesLLBC L S ρ v u_pl hv) : u_pl.hasNoLoanShr = Bool.true :=
  hm.hasNoLoanShr

private theorem llbc_copyVal_stripShrLoans {u vc : LLBC.Val} (h : LLBC.CopyVal u vc) :
    LLBC.CopyVal u.stripShrLoans vc :=
  h.to_stripShrLoans

theorem ValMatchesLLBC.copyValEnv {m : LLBCSharp.SymMode} {S_env : LLBCSharp.EnvState}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {u v_copy : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val} {ρ' : HLLCEnv}
    (hcopy : LLBCSharp.CopyValEnv m S_env u v_copy ρ')
    (hclosed : ∀ σ, u.containsSym σ = Bool.true → ¬ S_env.FreshSym σ)
    (hm : ValMatchesLLBC L S S_env.ρ u u_llbc hu) :
    ∃ v_copy_llbc,
      LLBC.CopyVal u_llbc v_copy_llbc ∧
      LLBC.CopyVal v_copy_llbc v_copy_llbc ∧
      v_copy_llbc.hasNoLoanShr = Bool.true ∧
      ValMatchesLLBC L S ρ' v_copy v_copy_llbc hu := by
  induction hcopy generalizing u_llbc hu with
  | scalar l =>
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨_, .scalar _, .scalar _, rfl, rfl, rfl⟩
  | rawPtr _ bi off _ =>
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨_, .rawPtr bi off, .rawPtr bi off, rfl, rfl, rfl⟩
  | sharedBorrow ℓ τ =>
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
    have hm₁' := ValMatchesLLBC.congr_env
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_fresh hcopy₀ (hc₁ σ h)).symm) hm₁
    obtain ⟨vc₁, hllbc₁, hself₁, hns₁, hmc₁⟩ := ih₁ hc₁ hm₁'
    have hmc₀' := ValMatchesLLBC.congr_env (ρ₀ := ρ₁)
      (fun σ h => (CopyValEnv.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ h)).symm) hmc₀
    exact ⟨.pair vc₀ vc₁, .pair hllbc₀ hllbc₁, .pair hself₀ hself₁,
      by simp [LLBC.Val.hasNoLoanShr, hns₀, hns₁], vc₀, vc₁, h₀, h₁, rfl, rfl, hmc₀', hmc₁⟩
  | @sym S_e σ σ' τ hv_s _ hfresh hlook_ρ =>
    rcases hm with ⟨hlook, hp, hsz⟩
    rw [hlook] at hlook_ρ; cases hlook_ρ
    exact ⟨u_llbc, hp.copy_self, hp.copy_self, ownPlainVal_hasNoLoanShr hp.to_ownPlainVal,
      by simp [LLBCSharp.HLLCEnv.lookup?_set], hp, hsz⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem shrTokBag_copyValEnv_loanFrac {m : LLBCSharp.SymMode} {S_env : LLBCSharp.EnvState}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {u v_copy : LLBCSharp.Val} {v_copy_llbc : LLBC.Val} {hu : HLLC.Val} {ρ' : HLLCEnv}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    (hcopy : LLBCSharp.CopyValEnv m S_env u v_copy ρ')
    (hm_copy : ValMatchesLLBC L S ρ' v_copy v_copy_llbc hu)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hbor : ∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    shrTokBag (GF := GF) L S f_pool ls_pool ⊢
      ∃ f_pool' f_res,
        ⌜f_pool'.add f_res = f_pool ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
        shrTokBag L S f_pool' ls_pool ∗
        OwnValLoanFrac L S ρ' f_res FracMap.empty v_copy v_copy_llbc hu := by
  induction hcopy generalizing v_copy_llbc hu f_pool with
  | scalar _ | rawPtr _ _ _ =>
    rcases hm_copy with ⟨rfl, rfl⟩
    iintro Hpool; iexists f_pool, FracMap.empty
    isplitl []; · ipureintro; exact ⟨FracMap.add_empty f_pool, fun _ => rfl, fun _ h => h⟩
    iframe Hpool; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | @sym _ _ σ' τ _ _ _ _ =>
    rcases hm_copy with ⟨hlook, hp, hsz⟩
    iintro Hpool; iexists f_pool, FracMap.empty
    isplitl []; · ipureintro; exact ⟨FracMap.add_empty f_pool, fun _ => rfl, fun _ h => h⟩
    iframe Hpool; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨hlook, hp, hsz, rfl, rfl⟩
  | sharedBorrow _ ℓ τ =>
    rcases hm_copy with ⟨u_pl, rfl, hSℓ⟩
    have hpos : optFracIsPos (f_pool ℓ) := hbor ℓ (by simp [LLBCSharp.Val.containsBorrowShrRes])
    iintro Hpool
    icases shrTokBag_split_half_pos L S hpos hls hcov $$ Hpool with ⟨%q, %hfp, Htok, Hpool'⟩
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
    have hmc₀_ρ₁ := ValMatchesLLBC.congr_env
      (fun σ hc => CopyValEnv.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ hc)) hmc₀
    iintro Hpool
    icases ih₀ hmc₀_ρ₁ hcov (fun ℓ hb => hbor ℓ (by simp [LLBCSharp.Val.containsBorrowShrRes, hb])) $$ Hpool with
      ⟨%f_pool₁, %f_res₀, ⟨%hadd₀, %hsome₀, %hpos₀⟩, Hpool₁, Hv₀⟩
    have hcov₁ : ∀ ℓ, (f_pool₁ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => hcov ℓ (hsome₀ ℓ ▸ hs)
    have hbor₁ : ∀ ℓ, v₁.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool₁ ℓ) :=
      fun ℓ hb => hpos₀ ℓ (hbor ℓ (by simp [LLBCSharp.Val.containsBorrowShrRes, hb]))
    icases ih₁ hmc₁ hcov₁ hbor₁ $$ Hpool₁ with ⟨%f_pool₂, %f_res₁, ⟨%hadd₁, %hsome₁, %hpos₁⟩, Hpool₂, Hv₁⟩
    ihave Hv₀' := OwnValLoanFrac.congr_env (ρ₀ := ρ₁)
      (fun σ hc => (CopyValEnv.lookup?_sym_of_not_containsSym hcopy₁ (hdisj σ hc)).symm) $$ Hv₀
    iexists f_pool₂, (f_res₀.add f_res₁)
    isplitl []
    · ipureintro; refine ⟨?_, fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ), fun ℓ hp => hpos₁ ℓ (hpos₀ ℓ hp)⟩
      rw [FracMap.add_comm f_res₀ f_res₁, ← FracMap.add_assoc, hadd₁, hadd₀]
    iframe Hpool₂; dsimp only [OwnValLoanFrac]
    iexists vc₀, vc₁, hv₀, hv₁, f_res₀, f_res₁, FracMap.empty, FracMap.empty
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, by simp⟩
    iframe Hv₀' Hv₁

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem shrTokBag_copyValEnv {m : LLBCSharp.SymMode} {S_env : LLBCSharp.EnvState}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {u v_copy : LLBCSharp.Val} {v_copy_llbc : LLBC.Val} {hu : HLLC.Val} {ρ' : HLLCEnv}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    (hcopy : LLBCSharp.CopyValEnv m S_env u v_copy ρ')
    (hm_copy : ValMatchesLLBC L S ρ' v_copy v_copy_llbc hu)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hbor : ∀ ℓ, u.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    shrTokBag (GF := GF) L S f_pool ls_pool ⊢
      ∃ f_pool' f_res,
        ⌜f_pool'.add f_res = f_pool ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ ∗
        shrTokBag L S f_pool' ls_pool ∗
        OwnValFrac L S ρ' f_res v_copy v_copy_llbc hu := by
  iintro Hpool
  icases shrTokBag_copyValEnv_loanFrac hcopy hm_copy hls hcov hbor $$ Hpool with
    ⟨%f_pool', %f_res, %hp, Hpool', Hv⟩
  iexists f_pool', f_res; isplitl []; · ipureintro; exact hp
  iframe Hpool'; unfold OwnValFrac; iexists FracMap.empty; iexact Hv

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem plStateInterp_cell_peek {σ : PL.Iris.RtState} {a : PL.Addr}
    {dq : Iris.DFrac} {c : PL.Cell} :
    ⊢@{IProp GF} PL.Iris.PLStateInterp σ -∗ (a ↦cell{dq} c) -∗
      PL.Iris.PLStateInterp σ ∗ ⌜σ.readSlice a 1 = some [c]⌝ := by
  have hp : iprop(PL.Iris.PLStateInterp (GF := GF) σ ∗ (a ↦cell{dq} c)) ⊢
      ⌜σ.readSlice a 1 = some [c]⌝ := by
    iintro ⟨Hσ, Hc⟩; iapply PL.Iris.plStateInterp_cell_lookup $$ Hσ Hc
  have hk := (BI.and_intro hp .rfl).trans BI.persistent_and_sep_mp
  iintro Hσ Hc
  icases hk $$ [Hσ Hc] with ⟨%hr, Hσ, _⟩
  · iframe Hσ Hc
  iframe Hσ; ipureintro; exact hr

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem plStateInterp_slice_peek {σ : PL.Iris.RtState} {a : PL.Addr}
    {dq : Iris.DFrac} {vs : PL.PLVal} (hne : vs ≠ []) :
    ⊢@{IProp GF} PL.Iris.PLStateInterp σ -∗ (a ↦slice{dq} vs) -∗
      PL.Iris.PLStateInterp σ ∗ ⌜σ.readSlice a vs.length = some vs⌝ := by
  have hp : iprop(PL.Iris.PLStateInterp (GF := GF) σ ∗ (a ↦slice{dq} vs)) ⊢
      ⌜σ.readSlice a vs.length = some vs⌝ := by
    iintro ⟨Hσ, Hsl⟩; iapply (PL.Iris.plStateInterp_slice_lookup hne) $$ Hσ Hsl
  have hk := (BI.and_intro hp .rfl).trans BI.persistent_and_sep_mp
  iintro Hσ Hsl
  icases hk $$ [Hσ Hsl] with ⟨%hr, Hσ, _⟩
  · iframe Hσ Hsl
  iframe Hσ; ipureintro; exact hr

private theorem val_countLoanShr_pos_of_containsLoanShr {ℓ : LLBCSharp.Loan}
    {v : LLBCSharp.Val} (h : v.containsLoanShr ℓ = Bool.true) :
    1 ≤ v.countLoanShr ℓ := by
  induction v with
  | loanShr ℓ' w ih =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true] at h ⊢
    rcases h with heq | hw
    · simp [heq]
    · have := ih hw; split <;> omega
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsLoanShr, LLBCSharp.Val.countLoanShr, Bool.or_eq_true] at h ⊢
    rcases h with h₀ | h₁
    · have := ih₀ h₀; omega
    · have := ih₁ h₁; omega
  | left w _ ih | right w _ ih | borrowMut _ w ih =>
    exact ih (by simpa [LLBCSharp.Val.containsLoanShr] using h)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [LLBCSharp.Val.containsLoanShr] at h

private def OwnExactMatchesLLBC (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv) :
    LLBCSharp.Val → LLBC.Val → HLLC.Val → Prop
  | .lit l, u_llbc, hv => u_llbc = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l)
  | .rawPtr bi off _, u_llbc, hv => u_llbc = .rawPtr bi off ∧ hv = .rawPtr bi off
  | .pair v₀ v₁, u_llbc, hv =>
      ∃ u₀ u₁ hv₀ hv₁, u_llbc = .pair u₀ u₁ ∧ hv = .pair hv₀ hv₁ ∧
        OwnExactMatchesLLBC L S ρ v₀ u₀ hv₀ ∧ OwnExactMatchesLLBC L S ρ v₁ u₁ hv₁
  | .left v τ₁, u_llbc, hv =>
      ∃ u₀ τ₁_l hv₀, u_llbc = .left u₀ τ₁_l ∧ τ₁_l.sizeof = τ₁.sizeof ∧ hv = .inl hv₀ ∧
        OwnExactMatchesLLBC L S ρ v u₀ hv₀
  | .right v τ₀, u_llbc, hv =>
      ∃ u₀ τ₀_l hv₀, u_llbc = .right u₀ τ₀_l ∧ τ₀_l.sizeof = τ₀.sizeof ∧ hv = .inr hv₀ ∧
        OwnExactMatchesLLBC L S ρ v u₀ hv₀
  | .bot τ, u_llbc, _ => ∃ τ_l, u_llbc = .bot τ_l ∧ τ_l.sizeof = τ.sizeof
  | .loanMut ℓ τ, u_llbc, _ => ∃ τ_l, u_llbc = .loanMut (L ℓ) τ_l ∧ τ_l.sizeof = τ.sizeof
  | .borrowMut ℓ v, u_llbc, hv => ∃ u_in, u_llbc = .borrowMut (L ℓ) u_in ∧ OwnExactMatchesLLBC L S ρ v u_in hv
  | .loanShr ℓ v, u_llbc, hv =>
      ∃ v_in, u_llbc = .loanShr (L ℓ) v_in ∧ v_in.isLLBC = Bool.true ∧
        S ℓ = some (v_in.stripShrLoans, hv) ∧
        ValMatchesLLBC L S ρ v v_in.stripShrLoans hv
  | .borrowShr ℓ _, u_llbc, hv => ∃ u_s, u_llbc = .borrowShr (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .borrowRes ℓ _, u_llbc, hv => ∃ u_s, u_llbc = .borrowRes (L ℓ) ∧ S ℓ = some (u_s, hv)
  | .sym σ τ, u_llbc, hv => ρ.lookup? (symVar σ) = some hv ∧ OwnPlainValTy τ u_llbc hv ∧ u_llbc.sizeof = τ.sizeof
  | .ignored τ, u_llbc, _ =>
      u_llbc.isLLBC = Bool.true ∧ u_llbc.hasOuterLoan = Bool.false ∧
        u_llbc.hasNoLoanShr = Bool.true ∧ u_llbc.sizeof = τ.sizeof

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem OwnValLoanFrac.ownExactMatchesLLBC {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {fb fl : FracMap} {v : LLBCSharp.Val} {u_llbc : LLBC.Val} {hv : HLLC.Val},
      OwnValLoanFrac (GF := GF) L S ρ fb fl v u_llbc hv ⊢ ⌜OwnExactMatchesLLBC L S ρ v u_llbc hv⌝
  | _, _, .lit _, _, _ | _, _, .rawPtr _ _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1⟩
  | _, _, .bot _, _, _ | _, _, .loanMut _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro ⟨%τ_l, %hp⟩; ipureintro; exact ⟨τ_l, hp.1, hp.2.1⟩
  | _, _, .borrowShr _ _, _, _ | _, _, .borrowRes _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro ⟨%_, %_, %u_s, %_, %hp, _⟩
    ipureintro; exact ⟨u_s, hp.1, hp.2.2.1 ▸ hp.2.1⟩
  | _, _, .sym _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  | _, _, .ignored _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro %hp; ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  | _, _, .borrowMut _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro ⟨%u_in, %heq, Hin⟩
    icases OwnValLoanFrac.ownExactMatchesLLBC $$ Hin with %hm; ipureintro; exact ⟨u_in, heq, hm⟩
  | _, _, .left _ _, _, _ | _, _, .right _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro ⟨%u₀, %τ_l, %hv₀, %hp, Hsub⟩
    icases OwnValLoanFrac.ownExactMatchesLLBC $$ Hsub with %hm
    ipureintro; exact ⟨u₀, τ_l, hv₀, hp.1, hp.2.1, hp.2.2, hm⟩
  | _, _, .pair _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro ⟨%u₀, %u₁, %h₀, %h₁, %_, %_, %_, %_, %hp, H₀, H₁⟩
    icases OwnValLoanFrac.ownExactMatchesLLBC $$ H₀ with %hm₀
    icases OwnValLoanFrac.ownExactMatchesLLBC $$ H₁ with %hm₁
    ipureintro; exact ⟨u₀, u₁, h₀, h₁, hp.1, hp.2.1, hm₀, hm₁⟩
  | _, _, .loanShr _ _, _, _ => by
    dsimp only [OwnValLoanFrac, OwnExactMatchesLLBC]; iintro ⟨%_, %_, %_, %v_in, %_, %hp, _, Hpay⟩
    icases OwnShrPayload.isLLBC $$ Hpay with %his
    icases OwnShrPayload.valMatchesLLBC $$ Hpay with %hm
    ipureintro; exact ⟨v_in, hp.2.1, his, hp.2.2.1, hm⟩

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem shrValCells_copy_noShr_peek_aux {u_llbc v_copy_llbc : LLBC.Val} {σ : PL.Iris.RtState}
    {q : Qp} {a : PL.Addr}
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hnoShr : u_llbc.hasNoLoanShr = Bool.true) :
    ⊢@{IProp GF} PL.Iris.PLStateInterp σ -∗
      LLBC.Iris.shrValCells q a u_llbc -∗
      PL.Iris.PLStateInterp σ ∗
        ∃ vs, ⌜vs.length = u_llbc.sizeof ∧ σ.readSlice a vs.length = some vs⌝ ∗
          LLBC.Iris.HasValConcretizes v_copy_llbc vs := by
  iintro Hσ Hu
  icases LLBC.Iris.shrValCells_copy_acc hcopy_llbc hnoShr $$ Hu with ⟨%vs, %hlen, #Hvc, Hsl, _⟩
  have hne : vs ≠ [] := fun hnil => by
    rw [hnil, List.length_nil] at hlen; have := u_llbc.sizeof_pos; omega
  icases plStateInterp_slice_peek hne $$ Hσ Hsl with ⟨Hσ, %hr⟩
  iframe Hσ Hvc; ipureintro; exact ⟨hlen, hr⟩

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem shrValCells_copy_noShr_peek {u_llbc v_copy_llbc : LLBC.Val} {σ : PL.Iris.RtState}
    {q : Qp} {a : PL.Addr}
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hnoShr : u_llbc.hasNoLoanShr = Bool.true) :
    ⊢@{IProp GF} PL.Iris.PLStateInterp σ -∗
      LLBC.Iris.shrValCells q a u_llbc -∗
      (∃ vs, ⌜vs.length = u_llbc.sizeof ∧ σ.readSlice a vs.length = some vs⌝ ∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs) ∗
      PL.Iris.PLStateInterp σ ∗
      LLBC.Iris.shrValCells q a u_llbc := by
  have hp : iprop(PL.Iris.PLStateInterp (GF := GF) σ ∗ LLBC.Iris.shrValCells q a u_llbc) ⊢
      ∃ vs, ⌜vs.length = u_llbc.sizeof ∧ σ.readSlice a vs.length = some vs⌝ ∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs := by
    iintro ⟨Hσ, Hu⟩
    icases shrValCells_copy_noShr_peek_aux hcopy_llbc hnoShr $$ Hσ Hu with ⟨_, Hres⟩
    iexact Hres
  have hkeep := (BI.and_intro hp .rfl).trans BI.persistent_and_sep_mp
  iintro Hσ Hu
  icases hkeep $$ [Hσ Hu] with ⟨#Hres, Hσ, Hu⟩
  · iframe Hσ Hu
  iframe Hres Hσ Hu

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem shrValCells_copyShr_peek_aux {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {u v_copy : LLBCSharp.Val} {u_llbc v_copy_llbc : LLBC.Val} {hu : HLLC.Val}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan} {σ : PL.Iris.RtState}
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : OwnExactMatchesLLBC L S ρ u u_llbc hu)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ∀ {q : Qp} {a : PL.Addr},
      ⊢@{IProp GF} PL.Iris.PLStateInterp σ -∗
        LLBC.Iris.shrValCells q a u_llbc -∗
        shrTokBag L S f_pool ls_pool -∗
        PL.Iris.PLStateInterp σ ∗
          ∃ vs, ⌜vs.length = u_llbc.sizeof ∧ σ.readSlice a vs.length = some vs⌝ ∗
            LLBC.Iris.HasValConcretizes v_copy_llbc vs := by
  induction hcopy generalizing u_llbc v_copy_llbc hu f_pool with
  | scalar _ | rawPtr _ _ _ =>
    intro q a; rcases hm with ⟨rfl, _⟩
    iintro Hσ Hu _; iapply (shrValCells_copy_noShr_peek_aux hcopy_llbc rfl) $$ Hσ Hu
  | sharedBorrow ℓ τ =>
    intro q a; rcases hm with ⟨_, rfl, _⟩
    iintro Hσ Hu _; iapply (shrValCells_copy_noShr_peek_aux hcopy_llbc rfl) $$ Hσ Hu
  | sym _ _ =>
    intro q a; rcases hm with ⟨_, hp, _⟩
    iintro Hσ Hu _
    iapply (shrValCells_copy_noShr_peek_aux hcopy_llbc (ownPlainVal_hasNoLoanShr hp.to_ownPlainVal)) $$ Hσ Hu
  | @sharedLoan ℓ w _ _ _ =>
    intro q a; rcases hm with ⟨w_in, rfl, _, hSℓ, hmw⟩
    cases hcopy_llbc with | sharedLoan hc_w =>
    obtain ⟨q_ℓ, hfp⟩ := optFracIsPos_iff.mp (hres ℓ (by simp [LLBCSharp.Val.containsLoanShr]))
    have hmem : ℓ ∈ ls_pool := hcov ℓ (by simp [hfp])
    dsimp only [LLBC.Iris.shrValCells, LLBC.Val.sizeof]
    iintro Hσ #Haddr Hpool
    icases (shrTokBag_extract_single L S hfp hmem hls).mp $$ Hpool with ⟨Htok, _⟩
    dsimp only [optShrTok]
    icases Htok with ⟨%_, %u_pl', %_, %hS', Hshr, _⟩
    rw [hSℓ] at hS'; cases hS'
    icases shrLoanTokFrac_extract_uniform (L ℓ) q_ℓ w_in.stripShrLoans $$ Hshr with ⟨%q_unif, Hshr_unif, _⟩
    icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a)).mp $$ [Hshr_unif] with ⟨_, Hcells_w⟩
    · iframe Haddr Hshr_unif
    rw [← LLBC.Val.sizeof_stripShrLoans w_in]
    iapply (shrValCells_copy_noShr_peek_aux (llbc_copyVal_stripShrLoans hc_w) (valMatchesLLBC_hasNoLoanShr hmw)) $$ Hσ Hcells_w
  | @sumLeft w w' τ₁ hsub ih =>
    intro q a; rcases hm with ⟨w_llbc, τ₁', _, rfl, _, _, hmw⟩
    cases hcopy_llbc with | sumLeft hc_w =>
    dsimp only [LLBC.Iris.shrValCells, LLBC.Iris.HasValConcretizes]
    iintro Hσ ⟨Htag, Hw, %pad, %hpad, Hpad⟩ Hpool
    icases plStateInterp_cell_peek $$ Hσ Htag with ⟨Hσ, %htag⟩
    icases ih hmw hc_w (fun ℓ => by simpa [LLBCSharp.Val.countLoanShr] using hcnt ℓ) hcov
      (fun ℓ hc => hres ℓ (by simpa [LLBCSharp.Val.containsLoanShr] using hc)) $$ Hσ Hw Hpool
      with ⟨Hσ, %vs₀, ⟨%hlen₀, %hr₀⟩, #Hvc₀⟩
    by_cases hnil : pad = []
    · subst hnil; simp only [List.length_nil] at hpad ⊢
      iframe Hσ; iexists (.false :: vs₀)
      isplitl []
      · ipureintro; refine ⟨by simp [LLBC.Val.sizeof, hlen₀]; omega, PL.Iris.RtState.readSlice_cons_iff.mpr ⟨htag, hr₀⟩⟩
      iexists vs₀, []; iframe Hvc₀; ipureintro; exact ⟨by simp, by rw [hc_w.sizeof_eq, ← hpad]; rfl⟩
    · icases plStateInterp_slice_peek hnil $$ Hσ Hpad with ⟨Hσ, %hr_pad⟩
      rw [← PL.Addr.shift_shift, ← hlen₀] at hr_pad
      iframe Hσ; iexists (.false :: (vs₀ ++ pad))
      isplitl []
      · ipureintro; refine ⟨by simp [LLBC.Val.sizeof, hlen₀, hpad]; omega,
          PL.Iris.RtState.readSlice_cons_iff.mpr ⟨htag, readSlice_append_eq hr₀ hr_pad⟩⟩
      iexists vs₀, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hc_w.sizeof_eq, hpad]⟩
  | @sumRight w w' τ₀ hsub ih =>
    intro q a; rcases hm with ⟨w_llbc, τ₀', _, rfl, _, _, hmw⟩
    cases hcopy_llbc with | sumRight hc_w =>
    dsimp only [LLBC.Iris.shrValCells, LLBC.Iris.HasValConcretizes]
    iintro Hσ ⟨Htag, Hw, %pad, %hpad, Hpad⟩ Hpool
    icases plStateInterp_cell_peek $$ Hσ Htag with ⟨Hσ, %htag⟩
    icases ih hmw hc_w (fun ℓ => by simpa [LLBCSharp.Val.countLoanShr] using hcnt ℓ) hcov
      (fun ℓ hc => hres ℓ (by simpa [LLBCSharp.Val.containsLoanShr] using hc)) $$ Hσ Hw Hpool
      with ⟨Hσ, %vs₀, ⟨%hlen₀, %hr₀⟩, #Hvc₀⟩
    by_cases hnil : pad = []
    · subst hnil; simp only [List.length_nil] at hpad ⊢
      iframe Hσ; iexists (.true :: vs₀)
      isplitl []
      · ipureintro; refine ⟨by simp [LLBC.Val.sizeof, hlen₀]; omega, PL.Iris.RtState.readSlice_cons_iff.mpr ⟨htag, hr₀⟩⟩
      iexists vs₀, []; iframe Hvc₀; ipureintro; exact ⟨by simp, by rw [hc_w.sizeof_eq, ← hpad]; rfl⟩
    · icases plStateInterp_slice_peek hnil $$ Hσ Hpad with ⟨Hσ, %hr_pad⟩
      rw [← PL.Addr.shift_shift, ← hlen₀] at hr_pad
      iframe Hσ; iexists (.true :: (vs₀ ++ pad))
      isplitl []
      · ipureintro; refine ⟨by simp [LLBC.Val.sizeof, hlen₀, hpad]; omega,
          PL.Iris.RtState.readSlice_cons_iff.mpr ⟨htag, readSlice_append_eq hr₀ hr_pad⟩⟩
      iexists vs₀, pad; iframe Hvc₀; ipureintro; exact ⟨rfl, by rw [hc_w.sizeof_eq, hpad]⟩
  | @pair u₀ _ u₁ _ _ _ _ ih₀ ih₁ =>
    intro q a; rcases hm with ⟨u₀_llbc, u₁_llbc, _, _, rfl, _, hm₀, hm₁⟩
    cases hcopy_llbc with | pair hc₀ hc₁ =>
    let f₀ : FracMap := fun ℓ => if u₀.containsLoanShr ℓ then f_pool ℓ else none
    let f₁ : FracMap := fun ℓ => if u₀.containsLoanShr ℓ then none else f_pool ℓ
    have hf_add : f_pool = FracMap.add f₀ f₁ := by
      funext ℓ; dsimp only [FracMap.add, f₀, f₁]
      cases u₀.containsLoanShr ℓ
      · simp [optQpAdd_none_left]
      · simp [optQpAdd_none_right]
    have hcov₀ : ∀ ℓ, (f₀ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
      dsimp only [f₀] at hs; split at hs
      · exact hcov ℓ hs
      · cases hs
    have hcov₁ : ∀ ℓ, (f₁ ℓ).isSome = Bool.true → ℓ ∈ ls_pool := fun ℓ hs => by
      dsimp only [f₁] at hs; split at hs
      · cases hs
      · exact hcov ℓ hs
    have hres₀ : ∀ ℓ, u₀.containsLoanShr ℓ = Bool.true → optFracIsPos (f₀ ℓ) := fun ℓ hc => by
      simpa [f₀, hc] using hres ℓ (by simp [LLBCSharp.Val.containsLoanShr, hc])
    have hres₁ : ∀ ℓ, u₁.containsLoanShr ℓ = Bool.true → optFracIsPos (f₁ ℓ) := fun ℓ hc => by
      have hno₀ : u₀.containsLoanShr ℓ = Bool.false := by
        cases h0 : u₀.containsLoanShr ℓ; · rfl
        · have := val_countLoanShr_pos_of_containsLoanShr h0
          have := val_countLoanShr_pos_of_containsLoanShr hc
          have := hcnt ℓ; simp only [LLBCSharp.Val.countLoanShr] at this; omega
      simpa [f₁, hno₀] using hres ℓ (by simp [LLBCSharp.Val.containsLoanShr, hc])
    dsimp only [LLBC.Iris.shrValCells, LLBC.Iris.HasValConcretizes, LLBC.Val.sizeof]
    iintro Hσ ⟨Hv₀, Hv₁⟩ Hpool
    rw [hf_add]
    icases (shrTokBag_add L S f₀ f₁ ls_pool).mp $$ Hpool with ⟨Hpool₀, Hpool₁⟩
    icases ih₀ hm₀ hc₀ (fun ℓ => by have := hcnt ℓ; simp only [LLBCSharp.Val.countLoanShr] at this; omega)
      hcov₀ hres₀ $$ Hσ Hv₀ Hpool₀ with ⟨Hσ, %vs₀, ⟨%hlen₀, %hr₀⟩, #Hvc₀⟩
    icases ih₁ hm₁ hc₁ (fun ℓ => by have := hcnt ℓ; simp only [LLBCSharp.Val.countLoanShr] at this; omega)
      hcov₁ hres₁ $$ Hσ Hv₁ Hpool₁ with ⟨Hσ, %vs₁, ⟨%hlen₁, %hr₁⟩, #Hvc₁⟩
    rw [← hlen₀] at hr₁
    iframe Hσ; iexists (vs₀ ++ vs₁)
    isplitl []; · ipureintro; exact ⟨by simp [hlen₀, hlen₁], readSlice_append_eq hr₀ hr₁⟩
    iexists vs₀, vs₁; iframe Hvc₀ Hvc₁; ipureintro; rfl

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem shrValCells_copyShr_peek {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {u v_copy : LLBCSharp.Val} {u_llbc v_copy_llbc : LLBC.Val} {hu : HLLC.Val}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan} {σ : PL.Iris.RtState}
    {q : Qp} {a : PL.Addr}
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : OwnExactMatchesLLBC L S ρ u u_llbc hu)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ⊢@{IProp GF} PL.Iris.PLStateInterp σ -∗
      LLBC.Iris.shrValCells q a u_llbc -∗
      shrTokBag L S f_pool ls_pool -∗
      (∃ vs, ⌜vs.length = u_llbc.sizeof ∧ σ.readSlice a vs.length = some vs⌝ ∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs) ∗
      PL.Iris.PLStateInterp σ ∗
      LLBC.Iris.shrValCells q a u_llbc ∗
      shrTokBag L S f_pool ls_pool := by
  have hp : iprop(PL.Iris.PLStateInterp (GF := GF) σ ∗
      LLBC.Iris.shrValCells q a u_llbc ∗ shrTokBag L S f_pool ls_pool) ⊢
      ∃ vs, ⌜vs.length = u_llbc.sizeof ∧ σ.readSlice a vs.length = some vs⌝ ∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs := by
    iintro ⟨Hσ, Hu, Hpool⟩
    icases shrValCells_copyShr_peek_aux hcopy hm hcopy_llbc hcnt hls hcov hres $$ Hσ Hu Hpool
      with ⟨_, Hres⟩
    iexact Hres
  have hkeep := (BI.and_intro hp .rfl).trans BI.persistent_and_sep_mp
  iintro Hσ Hu Hpool
  icases hkeep $$ [Hσ Hu Hpool] with ⟨#Hres, Hσ, Hu, Hpool⟩
  · iframe Hσ Hu Hpool
  iframe Hres Hσ Hu Hpool

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem twp_shr_copyShr_load {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_s : Qp} {ℓ_s : LLBC.Loan} {a_root a : PL.Addr}
    {u_pl u_llbc v_copy_llbc : LLBC.Val} {u v_copy : LLBCSharp.Val} {hu : HLLC.Val}
    {vh_sub : LLBC.ValHole} {sz : Nat}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : u_pl.lookup vh_sub = some u_llbc)
    (hnotShr : vh_sub.insideSharedValue = Bool.false)
    (_hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : ValMatchesLLBC L S ρ u u_llbc hu)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hsz : u_llbc.sizeof = sz)
    (_hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (_hls : ls_pool.Nodup)
    (_hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (_hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → (f_pool ℓ).isSome = Bool.true) :
    ⊢@{IProp GF}
      (ℓ_s ↦addr a_root) -∗
      LLBC.Iris.HasShrHoleAddr a_root u_pl vh_sub a -∗
      (ℓ_s ↦shr{q_s} u_pl) -∗
      shrTokBag L S f_pool ls_pool -∗
      (∀ vs, ⌜vs.length = sz⌝ -∗
        (ℓ_s ↦shr{q_s} u_pl) -∗
        shrTokBag L S f_pool ls_pool -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        Φ (.val vs)) -∗
      WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr Hpool HΦ
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  icases LLBC.Iris.shrValCells_lookup_self_acc_at vh_sub hlook hnotShr $$ Hha Hcells with ⟨Hu, Hclose_v⟩
  iapply Iris.ProgramLogic.twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %_ %_ %_ Hσ
  icases shrValCells_copy_noShr_peek hcopy_llbc (valMatchesLLBC_hasNoLoanShr hm) $$ Hσ Hu
    with ⟨⟨%vs, ⟨%hlen, %hread⟩, #Hvc⟩, Hσ, Hu⟩
  have hlen_sz : vs.length = sz := hlen.trans hsz
  rw [hlen_sz] at hread
  imodintro
  isplit; · ipureintro; exact ⟨.val (.val vs), σ₁, [], .loadS hread⟩
  iintro %_ %_ %_ %_ %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.loadS hread).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists (.val vs); isplit; · ipureintro; rfl
  ihave Hcells' := Hclose_v $$ Hu
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mpr $$ [Hcells'] with ⟨_, Hshr⟩
  · iframe Htok Hcells'
  iapply HΦ $$ %vs %hlen_sz Hshr Hpool Hvc

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem twp_owned_copyShr_load {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {loc : LLBC.Iris.RtLoc} {dq : Iris.DFrac} {v_loc u_llbc v_copy_llbc : LLBC.Val}
    {u v_copy : LLBCSharp.Val} {hu : HLLC.Val} {vh : LLBC.ValHole} {a : PL.Addr} {sz : Nat}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u_llbc)
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : OwnExactMatchesLLBC L S ρ u u_llbc hu)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hsz : u_llbc.sizeof = sz)
    (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.HasHoleAddr loc v_loc vh a -∗
      (loc ↦llbc{dq} v_loc) -∗
      shrTokBag L S f_pool ls_pool -∗
      (∀ vs, ⌜vs.length = sz⌝ -∗
        (loc ↦llbc{dq} v_loc) -∗
        shrTokBag L S f_pool ls_pool -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        Φ (.val vs)) -∗
      WP (PL.Iris.Expr.load (.val (.val [.ptr a])) sz) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt Hpool HΦ
  iapply (LLBC.Iris.twp_open_llbcInv hsub) $$ Hinv
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω_rt, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases LLBC.Iris.ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases LLBC.Iris.ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases LLBC.Iris.valCellsOpt_lookup_self_acc vh hlook hvh hnotShr $$ Hv with ⟨Hu, Hclose_v⟩
  iapply Iris.ProgramLogic.twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %_ %_ %_ Hσ
  imod (LLBC.Iris.valCells_to_shrValCells hwf.addr_sound) $$ Haddr Hu with ⟨%m_addr', %haddr', Haddr', Hshr_u⟩
  icases shrValCells_copyShr_peek hcopy hm hcopy_llbc hcnt hls hcov hres $$ Hσ Hshr_u Hpool
    with ⟨⟨%vs, ⟨%hlen, %hread⟩, #Hvc⟩, Hσ, Hshr_u, Hpool⟩
  icases LLBC.Iris.shrValCells_to_valCells haddr' $$ Haddr' Hshr_u with ⟨Haddr', Hu⟩
  have hlen_sz : vs.length = sz := hlen.trans hsz
  rw [hlen_sz] at hread
  imodintro
  isplit; · ipureintro; exact ⟨.val (.val vs), σ₁, [], .loadS hread⟩
  iintro %_ %_ %_ %_ %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.loadS hread).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists (.val vs); isplit; · ipureintro; rfl
  imodintro
  isplitr [Hloc_pt Hpool HΦ]
  · iexists Ω_rt, m_addr', addrof; iframe Hloc Haddr'
    isplit; · ipureintro; exact ⟨hwf.loc_isLLBC, haddr'⟩
    iapply Hclose_s $$ Hsz; iapply Hclose_v $$ Hu
  · imodintro; iapply HΦ $$ %vs %hlen_sz Hloc_pt Hpool Hvc

omit [HLLC.Iris.HasMagicSpecs GF] in
theorem twp_shr_output_copyShr {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {q_s : Qp} {ℓ_s : LLBC.Loan} {a_root a : PL.Addr}
    {u_pl u_llbc v_copy_llbc : LLBC.Val} {u v_copy : LLBCSharp.Val} {hu : HLLC.Val}
    {vh_sub : LLBC.ValHole} {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hlook : u_pl.lookup vh_sub = some u_llbc)
    (hnotShr : vh_sub.insideSharedValue = Bool.false)
    (_hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : ValMatchesLLBC L S ρ u u_llbc hu)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (_hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (_hls : ls_pool.Nodup)
    (_hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (_hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → (f_pool ℓ).isSome = Bool.true) :
    ⊢@{IProp GF}
      (ℓ_s ↦addr a_root) -∗
      LLBC.Iris.HasShrHoleAddr a_root u_pl vh_sub a -∗
      (ℓ_s ↦shr{q_s} u_pl) -∗
      shrTokBag L S f_pool ls_pool -∗
      ((ℓ_s ↦shr{q_s} u_pl) -∗ shrTokBag L S f_pool ls_pool -∗ Φ .unit) -∗
      WP (PL.Iris.Expr.output (.val (.val [.ptr a]))) @ s; E [{ Φ }] := by
  iintro #Htok #Hha Hshr Hpool HΦ
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mp $$ [Hshr] with ⟨_, Hcells⟩
  · iframe Htok Hshr
  icases LLBC.Iris.shrValCells_lookup_self_acc_at vh_sub hlook hnotShr $$ Hha Hcells with ⟨Hu, Hclose_v⟩
  iapply Iris.ProgramLogic.twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %_ %_ %_ Hσ
  icases shrValCells_copy_noShr_peek hcopy_llbc (valMatchesLLBC_hasNoLoanShr hm) $$ Hσ Hu
    with ⟨⟨%vs, ⟨_, %hread⟩, _⟩, Hσ, Hu⟩
  imodintro
  isplit; · ipureintro; exact ⟨.val .unit, σ₁, [], .outputS hread⟩
  iintro %_ %_ %_ %_ %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.outputS hread).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists .unit; isplit; · ipureintro; rfl
  ihave Hcells' := Hclose_v $$ Hu
  icases (LLBC.Iris.shrLoanTok_addr_equiv (a := a_root)).mpr $$ [Hcells'] with ⟨_, Hshr⟩
  · iframe Htok Hcells'
  iapply HΦ $$ Hshr Hpool

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem twp_owned_output_copyShr {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {loc : LLBC.Iris.RtLoc} {dq : Iris.DFrac} {v_loc u_llbc v_copy_llbc : LLBC.Val}
    {u v_copy : LLBCSharp.Val} {hu : HLLC.Val} {vh : LLBC.ValHole} {a : PL.Addr}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hlook : v_loc.lookup vh = some u_llbc)
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm : OwnExactMatchesLLBC L S ρ u u_llbc hu)
    (hcopy_llbc : LLBC.CopyVal u_llbc v_copy_llbc)
    (hcnt : ∀ ℓ, u.countLoanShr ℓ ≤ 1)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool ℓ)) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.HasHoleAddr loc v_loc vh a -∗
      (loc ↦llbc{dq} v_loc) -∗
      shrTokBag L S f_pool ls_pool -∗
      ((loc ↦llbc{dq} v_loc) -∗ shrTokBag L S f_pool ls_pool -∗ Φ .unit) -∗
      WP (PL.Iris.Expr.output (.val (.val [.ptr a]))) @ s; E [{ Φ }] := by
  iintro #Hinv #Hha Hloc_pt Hpool HΦ
  iapply (LLBC.Iris.twp_open_llbcInv hsub) $$ Hinv
  unfold LLBC.Iris.LLBCInvBody
  iintro ⟨%Ω_rt, %m_addr, %addrof, %hwf, Hloc, Haddr, Hcells⟩
  icases LLBC.Iris.pointsToLoc_lookup $$ Hloc Hloc_pt with %hget
  icases LLBC.Iris.ownAddrMap_hasHoleAddr_valHoleAddr? hwf.addr_sound $$ Haddr Hha with %hvh
  icases LLBC.Iris.ownStateCells_valCellsOpt_lookup_acc hget $$ Hcells with ⟨Hsz, Hv, Hclose_s⟩
  icases LLBC.Iris.valCellsOpt_lookup_self_acc vh hlook hvh hnotShr $$ Hv with ⟨Hu, Hclose_v⟩
  iapply Iris.ProgramLogic.twp.lift_atomic_base_step_no_fork rfl
  iintro %σ₁ %_ %_ %_ Hσ
  imod (LLBC.Iris.valCells_to_shrValCells hwf.addr_sound) $$ Haddr Hu with ⟨%m_addr', %haddr', Haddr', Hshr_u⟩
  icases shrValCells_copyShr_peek hcopy hm hcopy_llbc hcnt hls hcov hres $$ Hσ Hshr_u Hpool
    with ⟨⟨%vs, ⟨_, %hread⟩, _⟩, Hσ, Hshr_u, Hpool⟩
  icases LLBC.Iris.shrValCells_to_valCells haddr' $$ Haddr' Hshr_u with ⟨Haddr', Hu⟩
  imodintro
  isplit; · ipureintro; exact ⟨.val .unit, σ₁, [], .outputS hread⟩
  iintro %_ %_ %_ %_ %hstep !>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.outputS hread).deterministic hstep
  isplit; · itrivial
  isplit; · itrivial
  iframe Hσ
  iexists .unit; isplit; · ipureintro; rfl
  imodintro
  isplitr [Hloc_pt Hpool HΦ]
  · iexists Ω_rt, m_addr', addrof; iframe Hloc Haddr'
    isplit; · ipureintro; exact ⟨hwf.loc_isLLBC, haddr'⟩
    iapply Hclose_s $$ Hsz; iapply Hclose_v $$ Hu
  · imodintro; iapply HΦ $$ Hloc_pt Hpool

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

theorem OwnIntermWith.focus_var_and_pool {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {x : LLBCSharp.Var} {v_root : LLBCSharp.Val}
    (hroot : Ω (.var x) = some v_root) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      ⌜ls_pool.Nodup ∧
        (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ v_shr u_pl hv_s)⌝ ∗
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
      shrTokBag L S f_pool ls_pool ∗
      (∀ f_x' f_pool' f_res,
        ⌜(∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ)) ∧
          FracMap.add (FracMap.add f_held f_res) (FracMap.add f_pool' f_x') =
            FracMap.add f_held (FracMap.add f_pool (fracsEnv (.var x)))⌝ -∗
        OwnIdEntry L S ρ uMap bMap (fun id' => if id' == .var x then f_x' else fracsEnv id') loanFracsEnv (.var x) v_root -∗
        shrTokBag L S f_pool' ls_pool -∗
        OwnIntermWith E prog_hllc L S uMap bMap
          (fun id' => if id' == .var x then f_x' else fracsEnv id') loanFracsEnv
          fracsAbsReq fracsAbsOut f_pool' (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext Ω ρ) := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hres, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).1 $$ Henv with ⟨Hx, Hrest⟩
  isplitl []
  · ipureintro; exact ⟨hls, hcov, hres, fun ℓ v_shr hf =>
      let ⟨u_pl, hv_s, hSℓ, _, hm⟩ := hval ℓ v_shr hf; ⟨u_pl, hv_s, hSℓ, hm⟩⟩
  isplitl [Hx]; · iexact Hx
  isplitl [Hpool]; · iexact Hpool
  iintro %f_x' %f_pool' %f_res ⟨%hsome_p, %hpos_p, %hsum⟩ Hx' Hpool'
  let fracs' : LLBCSharp.Ident → FracMap := fun id' => if id' == .var x then f_x' else fracsEnv id'
  have hdel_eq : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) fracs' =
      foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)) fracsEnv := by
    refine foldEnvFrac_congr fun id' _ hdel => ?_
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
    split at hdel
    · cases hdel
    · rename_i hne; simp [fracs', Ne.symm hne]
  have hhp_env : FracMap.add (FracMap.add f_held f_res) (FracMap.add f_pool' (foldEnvFrac Ω.env fracs')) =
      FracMap.add f_held (FracMap.add f_pool (foldEnvFrac Ω.env fracsEnv)) := by
    rw [foldEnvFrac_delete fracs' hroot, foldEnvFrac_delete fracsEnv hroot, hdel_eq]
    have hx_eq : fracs' (.var x) = f_x' := by simp [fracs']
    rw [hx_eq, ← FracMap.add_assoc f_pool', ← FracMap.add_assoc (f_held.add f_res), hsum,
      FracMap.add_assoc f_held, FracMap.add_assoc f_pool]
  have htot_eq : FracMap.add (FracMap.add f_held f_res) (FracMap.add f_pool'
      (FracMap.add (foldEnvFrac Ω.env fracs') (foldAbsFrac Ω.abs fracsAbsOut))) =
      FracMap.add f_held (FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) := by
    rw [← FracMap.add_assoc f_pool', ← FracMap.add_assoc (f_held.add f_res), hhp_env,
      FracMap.add_assoc f_held, FracMap.add_assoc f_pool]
  isplitl []
  · ipureintro
    refine ⟨hno, hnd, hls,
      fun ℓ hs => hcov ℓ ((hsome_p ℓ).symm ▸ hs),
      fun ℓ hc => hpos_p ℓ (hres ℓ hc),
      fun ℓ hc => by rw [htot_eq]; exact hshr_e ℓ hc,
      fun ℓ A hA hc => by rw [htot_eq]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ?_,
      fun ℓ hs => by rw [htot_eq] at hs; exact hS ℓ hs,
      hval, hagree, hLext, hSext⟩
    obtain ⟨hbor_or, hno_l, htot_q⟩ := hqt ℓ q hq
    refine ⟨hbor_or.imp_right fun hs => ?_, hno_l, by rw [htot_eq]; exact htot_q⟩
    obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp hs
    cases hfr : f_res ℓ <;> simp [FracMap.add, hq₀, hfr, optQpAdd]
  isplitl []; · iexact Hinv
  isplitr [Habs Hpool']
  · have h_env_ins : Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) Ω.env (.var x) v_root = Ω.env :=
      congrArg LLBCSharp.State.env (state_set_eq_self hroot)
    have hins := (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)
      (Φ := OwnIdEntry (GF := GF) L S ρ uMap bMap fracs' loanFracsEnv) (m := Ω.env) (i := .var x) (x := v_root)).mpr
    rw [h_env_ins] at hins
    iapply hins
    isplitl [Hx']; · iexact Hx'
    · have hmono :
          ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
            OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u') ⊢
          ([∗map] id' ↦ u' ∈ (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env (.var x)),
            OwnIdEntry L S ρ uMap bMap fracs' loanFracsEnv id' u') := by
        refine BI.BigSepM.bigSepM_mono fun {id' u'} hdel => ?_
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne; exact OwnIdEntry.congr_frac (by simp [fracs', Ne.symm hne])
      iapply hmono $$ Hrest
  · iframe Habs Hpool'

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

theorem EvalOpEnv.sizeof_eq_compileOperand {m : LLBCSharp.SymMode} {S S' : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S op v S') :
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

private theorem fracMap_isSome_half (f : FracMap) (ℓ : LLBCSharp.Loan) :
    (f.half ℓ).isSome = (f ℓ).isSome := by
  dsimp only [FracMap.half]; cases f ℓ <;> rfl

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

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem ownValLoanFrac_valMatchesLLBC_peek {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} {fb fl : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValLoanFrac (GF := GF) L S ρ fb fl v v_llbc hv ⊢
      OwnValLoanFrac L S ρ fb fl v v_llbc hv ∗ ⌜ValMatchesLLBC L S ρ v v_llbc.stripShrLoans hv⌝ := by
  iintro H; ihave %hm' := OwnValLoanFrac.valMatchesLLBC $$ H
  iframe H; ipureintro; exact hm'

theorem ValMatchesLLBC.copyVal_hllc_unique {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {u v_copy : LLBCSharp.Val} {u₁ u₂ : LLBC.Val} {hu₁ hu₂ : HLLC.Val}
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (hm₁ : ValMatchesLLBC L S ρ u u₁ hu₁) (hm₂ : ValMatchesLLBC L S ρ u u₂ hu₂) :
    hu₁ = hu₂ := by
  induction hcopy generalizing u₁ u₂ hu₁ hu₂ with
  | scalar _ | rawPtr _ _ _ => exact hm₁.2.trans hm₂.2.symm
  | sym _ _ => have h := hm₁.1.symm.trans hm₂.1; cases h; rfl
  | sharedBorrow _ _ =>
    rcases hm₁ with ⟨_, _, hS₁⟩; rcases hm₂ with ⟨_, _, hS₂⟩
    rw [hS₁] at hS₂; cases hS₂; rfl
  | sharedLoan _ ih => exact ih hm₁.2 hm₂.2
  | sumLeft _ ih =>
    rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩
    rw [ih h₁ h₂]
  | sumRight _ ih =>
    rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂⟩
    rw [ih h₁ h₂]
  | pair _ _ _ ih₀ ih₁ =>
    rcases hm₁ with ⟨_, _, _, _, _, rfl, h₁₀, h₁₁⟩; rcases hm₂ with ⟨_, _, _, _, _, rfl, h₂₀, h₂₁⟩
    rw [ih₀ h₁₀ h₂₀, ih₁ h₁₁ h₂₁]

private theorem evalOpEnv_toEvalOp {m : LLBCSharp.SymMode} {S S' : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S op v S') :
    LLBCSharp.EvalOp m S.Ω op v S'.Ω := by
  induction h with
  | const l => exact .const l
  | move hr hl hm hu hsz => exact .move hr hl hm hu hsz
  | copy hrd hc => exact .copy hrd hc.toCopyVal
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hd ih₀ ih₁ => exact .pair ih₀ ih₁ hd

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem evalOp_copy_shr_step {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {S_cur : LLBCSharp.EnvState}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {p : LLBCSharp.Place} {h h_loan : LLBCSharp.Hole} {u v_copy w_s : LLBCSharp.Val} {ρ' : HLLCEnv}
    {ℓ_s : LLBCSharp.Loan} {q_s : Qp} {a_r a : PL.Addr} {u_pl u_llbc_tr : LLBC.Val}
    {hv_s hu_val : HLLC.Val} {atLoan : Bool} {vh_sub : LLBCSharp.ValHole}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan} {P_foc : IProp GF}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hl : S_cur.Ω.lookup h = some u)
    (hsz : u.sizeof = p.ty.sizeof)
    (hcopy : LLBCSharp.CopyValEnv m S_cur u v_copy ρ')
    (hall : S_cur.Ω.AllUniqueAbs) (huniq : S_cur.Ω.UniqueLoanShr)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S_cur.Ω)
    (hm_u : ValMatchesLLBC L S S_cur.ρ u u_llbc_tr hu_val)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, S_cur.Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ))
    (hl_loan : S_cur.Ω.lookup h_loan = some (.loanShr ℓ_s w_s))
    (hS_s : S ℓ_s = some (u_pl, hv_s))
    (hmw : ValMatchesLLBC L S S_cur.ρ w_s u_pl hv_s)
    (hh_eq : if atLoan then h = h_loan ∧ vh_sub = .here else h = (h_loan.step .loanShr).append vh_sub) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      ((L ℓ_s) ↦addr a_r) -∗
      ((L ℓ_s) ↦shr{q_s} u_pl) -∗
      LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
      (((L ℓ_s) ↦shr{q_s} u_pl) -∗ P_foc ∗ shrTokBag L S f_pool.half ls_pool) -∗
      shrTokBag L S f_pool.half ls_pool -∗
      (∀ (u_anon : LLBC.Unnamed) (v_copy_llbc : LLBC.Val) (vs : PL.PLVal) (f_pool' f_res : FracMap),
        ⌜v_copy_llbc.sizeof = v_copy.sizeof ∧ vs.length = v_copy.sizeof ∧
          f_pool = FracMap.add f_pool' f_res ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ))⌝ -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        (u_anon ↦anon v_copy_llbc) -∗
        OwnValFrac L S ρ' f_res v_copy v_copy_llbc hu_val -∗
        P_foc -∗
        shrTokBag L S f_pool' ls_pool -∗
        Φ (.val vs)) -∗
      WP (PL.Iris.Expr.load (.val (.val [.ptr a])) (ofSymbolicPlace p).ty.sizeof) @ s; E [{ Φ }] := by
  have hfind_s : S_cur.Ω.findSharedLoanVal? ℓ_s = some w_s :=
    State.findSharedLoanVal?_of_lookup (huniq ℓ_s) hl_loan (hall.uniqueAbsIn h_loan)
      (by simp [LLBCSharp.Val.findSharedLoan?])
  have hsub_data : ∃ u_sub u_sub_llbc,
      LLBCSharp.CopyValEnv m S_cur u_sub v_copy ρ' ∧
      ValMatchesLLBC L S S_cur.ρ u_sub u_sub_llbc hu_val ∧
      u_pl.lookup (stripShrValHole vh_sub) = some u_sub_llbc ∧
      u_sub.sizeof = u.sizeof ∧
      (∀ σ, u_sub.containsSym σ = Bool.true → ¬ S_cur.FreshSym σ) ∧
      (∀ ℓ, u_sub.countLoanShr ℓ ≤ 1) ∧
      (∀ ℓ, u_sub.containsLoanShr ℓ = Bool.true → S_cur.Ω.containsLoanShr ℓ) ∧
      (∀ ℓ, u_sub.containsBorrowShrRes ℓ = Bool.true → optFracIsPos (f_pool ℓ)) := by
    cases atLoan with
    | true =>
      obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hl; cases hl
      cases hcopy with | sharedLoan hcopy_w =>
      have hhv_eq := ValMatchesLLBC.copyVal_hllc_unique hcopy_w.toCopyVal.sharedLoan ⟨hS_s, hmw⟩ hm_u
      subst hhv_eq
      refine ⟨w_s, u_pl, hcopy_w, hmw, rfl, rfl,
        fun σ hc hfr => hfr (EnvState.containsSym_of_lookup hl_loan (by simpa [LLBCSharp.Val.containsSym] using hc)),
        fun ℓ => Nat.le_trans (by simp only [LLBCSharp.Val.countLoanShr]; split <;> omega)
          (lookup_countLoanShr_le_one huniq hl_loan ℓ),
        fun ℓ hc => (LLBCSharp.State.containsLoanShr_iff_anyValTree S_cur.Ω ℓ).mpr
          (LLBCSharp.State.AnyValTree.of_lookup hl_loan
            (by have := (LLBCSharp.Val.containsLoanShr_iff_treeSum_pos ℓ w_s).mp hc
                simp only [LLBCSharp.Val.treeSum, LLBCSharp.fLoanShr]; omega)),
        fun ℓ hb => hres ℓ (hshr_bor ℓ_s w_s ℓ hfind_s hb)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
      have hl_w : w_s.lookup vh_sub = some u := by
        rw [← lookup_step_loanShr_appendM hl_loan, ← hh_eq]; exact hl
      obtain ⟨u_sub_llbc, hu_sub, hlu_pl, _, hm_sub₀⟩ := ValMatchesLLBC.lookup hl_w hmw
      have hhv_eq := ValMatchesLLBC.copyVal_hllc_unique hcopy.toCopyVal hm_sub₀ hm_u
      subst hhv_eq
      refine ⟨u, u_sub_llbc, hcopy, hm_sub₀, hlu_pl, rfl,
        fun σ hc hfr => hfr (EnvState.containsSym_of_lookup hl hc),
        lookup_countLoanShr_le_one huniq hl,
        fun ℓ hc => (LLBCSharp.State.containsLoanShr_iff_anyValTree S_cur.Ω ℓ).mpr
          (LLBCSharp.State.AnyValTree.of_lookup hl ((LLBCSharp.Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc)),
        fun ℓ hb => hres ℓ (hshr_bor ℓ_s w_s ℓ hfind_s (val_containsBorrowShrRes_of_lookup hl_w hb))⟩
  obtain ⟨u_sub, u_sub_llbc, hcopy_sub, hm_sub, hlu_pl, hsz_sub, hclosed_sub, hcnt_sub, hres_sub, hbor_sub⟩ := hsub_data
  obtain ⟨v_copy_llbc, hcopy_llbc, hcopy_self, _, hm_copy⟩ := ValMatchesLLBC.copyValEnv hcopy_sub hclosed_sub hm_sub
  have hcov_h : ∀ ℓ, (f_pool.half ℓ).isSome = Bool.true → ℓ ∈ ls_pool :=
    fun ℓ hs => hcov ℓ ((fracMap_isSome_half f_pool ℓ).symm.trans hs)
  have hres_h : ∀ ℓ, u_sub.containsLoanShr ℓ = Bool.true → (f_pool.half ℓ).isSome = Bool.true :=
    fun ℓ hc => (fracMap_isSome_half f_pool ℓ).trans (hres ℓ (hres_sub ℓ hc)).isSome
  have hsz_pl : u_sub_llbc.sizeof = (ofSymbolicPlace p).ty.sizeof := by
    rw [hm_sub.sizeof_eq, hsz_sub, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
  iintro #Hinv #Haddr_s Hshr_s #Hsha Hclose_foc Hpool_B HΦ
  iapply Iris.twp.twp_fupd
  iapply (twp_shr_copyShr_load (Φ := fun r => iprop(|={E}=> Φ r))
    hlu_pl (stripShrValHole_insideSharedValue_false vh_sub) hcopy_sub.toCopyVal hm_sub hcopy_llbc hsz_pl hcnt_sub hls hcov_h hres_h) $$ Haddr_s Hsha Hshr_s Hpool_B
  iintro %vs %hlen Hshr_s Hpool_B #Hconc
  icases Hclose_foc $$ Hshr_s with ⟨HP_foc, Hpool_A⟩
  ihave Hpool : shrTokBag L S f_pool ls_pool $$ [Hpool_A Hpool_B]
  · rw [show shrTokBag (GF := GF) L S f_pool ls_pool = shrTokBag L S (f_pool.half.add f_pool.half) ls_pool from
        congrArg (fun g => shrTokBag L S g ls_pool) (FracMap.half_add_half f_pool).symm]
    iapply (shrTokBag_add L S f_pool.half f_pool.half ls_pool).mpr
    iframe Hpool_A Hpool_B
  icases shrTokBag_copyValEnv hcopy_sub hm_copy hls hcov hbor_sub $$ Hpool with
    ⟨%f_pool', %f_res, ⟨%hadd_p, %hsome_p, %hpos_p⟩, Hpool', Hv_copy⟩
  imod (llbcInv_alloc_anon_copy hsub hm_copy.isLLBC hcopy_self) $$ Hinv
    with ⟨%u_anon, Ha⟩
  imodintro
  iapply HΦ $$ %u_anon %v_copy_llbc %vs %f_pool' %f_res [] Hconc Ha Hv_copy HP_foc Hpool'
  ipureintro
  exact ⟨hm_copy.sizeof_eq,
    hlen.trans (by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy, ← hsz, ← hcopy.sizeof_eq]),
    hadd_p.symm, hsome_p, hpos_p⟩

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem evalOp_copy_owned_step {s : Iris.Stuckness} {E : CoPset}
    {m : LLBCSharp.SymMode} {S_cur : LLBCSharp.EnvState}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {v_root u v_copy : LLBCSharp.Val} {ρ' : HLLCEnv}
    {bi : PL.BlockId} {v_llbc u_llbc_tr : LLBC.Val} {hv_root hu_val : HLLC.Val}
    {a : PL.Addr} {f_x fl_x f_pool : FracMap} {ls_pool : List LLBCSharp.Loan}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hr : LLBCSharp.ResolvePlace S_cur.Ω .imm p h)
    (hl : S_cur.Ω.lookup h = some u)
    (hsz : u.sizeof = p.ty.sizeof)
    (hcopy : LLBCSharp.CopyValEnv m S_cur u v_copy ρ')
    (huniq : S_cur.Ω.UniqueLoanShr)
    (hid : S_cur.Ω (.var p.rootVar) = some v_root)
    (hm_u : ValMatchesLLBC L S S_cur.ρ u u_llbc_tr hu_val)
    (hls : ls_pool.Nodup)
    (hcov : ∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool)
    (hres : ∀ ℓ, S_cur.Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ))
    (hr_root : h.root = .id (.var p.rootVar))
    (hns_vh : (holeToValHole h).insideSharedValue = Bool.false) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      LLBC.Iris.HasHoleAddr (.block bi) v_llbc (toLLBCValHole (holeToValHole h)) a -∗
      ((LLBC.Iris.RtLoc.block bi) ↦llbc{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac L S S_cur.ρ f_x fl_x v_root v_llbc hv_root -∗
      shrTokBag L S f_pool.half ls_pool -∗
      shrTokBag L S f_pool.half ls_pool -∗
      (∀ (u_anon : LLBC.Unnamed) (v_copy_llbc : LLBC.Val) (vs : PL.PLVal) (f_x' f_res : FracMap),
        ⌜v_copy_llbc.sizeof = v_copy.sizeof ∧ vs.length = v_copy.sizeof ∧
          f_x = FracMap.add f_res (FracMap.add f_x' FracMap.empty) ∧
          (∃ f_ctx, f_x = FracMap.add (FracMap.add f_res f_res) f_ctx ∧ f_x' = FracMap.add f_res f_ctx)⌝ -∗
        LLBC.Iris.HasValConcretizes v_copy_llbc vs -∗
        (u_anon ↦anon v_copy_llbc) -∗
        OwnValFrac L S ρ' f_res v_copy v_copy_llbc hu_val -∗
        ((LLBC.Iris.RtLoc.block bi) ↦llbc{Iris.DFrac.own 1} v_llbc) -∗
        OwnValLoanFrac L S S_cur.ρ f_x' fl_x v_root v_llbc hv_root -∗
        shrTokBag L S f_pool ls_pool -∗
        Φ (.val vs)) -∗
      WP (PL.Iris.Expr.load (.val (.val [.ptr a])) (ofSymbolicPlace p).ty.sizeof) @ s; E [{ Φ }] := by
  have hv_lk : v_root.lookup (holeToValHole h) = some u := by
    have hl' := hl; rw [State.lookup_eq_root_valLookup, hr_root] at hl'
    simpa [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hid] using hl'
  have hnotShr_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
    rw [toLLBCValHole_insideSharedValue]; exact hns_vh
  have hclosed : ∀ σ, u.containsSym σ = Bool.true → ¬ S_cur.FreshSym σ :=
    fun σ hc hfr => hfr (EnvState.containsSym_of_lookup hl hc)
  have hev_op := LLBCSharp.EvalOpEnv.copy (.mk hr hl hsz) hcopy
  have hcov_h : ∀ ℓ, (f_pool.half ℓ).isSome = Bool.true → ℓ ∈ ls_pool :=
    fun ℓ hs => hcov ℓ ((fracMap_isSome_half f_pool ℓ).symm.trans hs)
  have hres_h : ∀ ℓ, u.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool.half ℓ) :=
    fun ℓ hc => optFracIsPos_map_half (hres ℓ
      ((LLBCSharp.State.containsLoanShr_iff_anyValTree S_cur.Ω ℓ).mpr
        (LLBCSharp.State.AnyValTree.of_lookup hl ((LLBCSharp.Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc))))
  iintro #Hinv #Hha Hpt Hv Hpool_A Hpool_B HΦ
  icases OwnValLoanFrac.lookup_update_acc hv_lk hns_vh $$ Hv with
    ⟨%u_llbc', %hu', %f_u, %f_ctx, %fl_u, %fl_ctx, ⟨%hlu_llbc, %hlu_hv', %hfrac, %hlfrac, _⟩, Hu, Hrestore⟩
  icases ownValLoanFrac_valMatchesLLBC_peek $$ Hu with ⟨Hu, %hm_u'⟩
  ihave %hex_u' := OwnValLoanFrac.ownExactMatchesLLBC $$ Hu
  have hhu_eq := ValMatchesLLBC.copyVal_hllc_unique hcopy.toCopyVal hm_u' hm_u
  subst hhu_eq
  have hsz_pl : u_llbc'.sizeof = (ofSymbolicPlace p).ty.sizeof := by
    rw [← LLBC.Val.sizeof_stripShrLoans u_llbc', hm_u'.sizeof_eq, hsz, ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy]
  icases OwnValLoanFrac.copyValEnv hcopy hclosed $$ Hu with ⟨%v_copy_llbc, %hcopy_llbc, Hu_half, Hv_copy_lf⟩
  ihave %hv_copy_llbc := OwnValLoanFrac.isLLBC $$ Hv_copy_lf
  ihave Hv_copy : OwnValFrac L S ρ' f_u.half v_copy v_copy_llbc hu' $$ [Hv_copy_lf]
  · unfold OwnValFrac; iexists FracMap.empty; iexact Hv_copy_lf
  ihave Hu_half' := OwnValLoanFrac.congr_env (ρ₀ := ρ') (ρ₁ := S_cur.ρ)
    (fun σ hc => EvalOpEnv.lookup?_symVar_eq_of_containsSym hev_op
      (EnvState.containsSym_of_lookup hl hc)) $$ Hu_half
  icases Hrestore $$ %L %S %S_cur.ρ %u %u_llbc' %hu' %f_u.half %fl_u %v_root [] Hu_half'
    with ⟨%v_llbc2, %hv_root2, ⟨%hupd_l, %hupd_h⟩, Hv'⟩
  · ipureintro; exact ⟨LLBCSharp.Val.update_self_of_lookup hv_lk, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [LLBC.Val.update_self_of_lookup hlu_llbc] at hupd_l; cases hupd_l
  rw [hllcValUpdate?_self hv_root _ hlu_hv'] at hupd_h; cases hupd_h
  rw [← hlfrac]
  iapply Iris.twp.twp_fupd
  iapply (twp_owned_copyShr_load (Φ := fun r => iprop(|={E}=> Φ r))
    hsub hlu_llbc hnotShr_llbc hcopy.toCopyVal hex_u' hcopy_llbc hsz_pl
    (lookup_countLoanShr_le_one huniq hl) hls hcov_h hres_h) $$ Hinv Hha Hpt Hpool_B
  iintro %vs %hlen Hpt Hpool_B #Hconc
  ihave Hpool : shrTokBag L S f_pool ls_pool $$ [Hpool_A Hpool_B]
  · rw [show shrTokBag (GF := GF) L S f_pool ls_pool = shrTokBag L S (f_pool.half.add f_pool.half) ls_pool from
        congrArg (fun g => shrTokBag L S g ls_pool) (FracMap.half_add_half f_pool).symm]
    iapply (shrTokBag_add L S f_pool.half f_pool.half ls_pool).mpr; iframe Hpool_A Hpool_B
  imod (llbcInv_alloc_anon_copy hsub hv_copy_llbc (LLBC.CopyVal.copy_self_of_copyVal hcopy_llbc)) $$ Hinv
    with ⟨%u_anon, Ha⟩
  imodintro
  iapply HΦ $$ %u_anon %v_copy_llbc %vs %(f_u.half.add f_ctx) %f_u.half [] Hconc Ha Hv_copy Hpt Hv' Hpool
  ipureintro
  refine ⟨hcopy_llbc.sizeof_eq.trans ((LLBC.Val.sizeof_stripShrLoans u_llbc').symm.trans (hm_u'.sizeof_eq.trans hcopy.sizeof_eq.symm)),
    hlen.trans (by rw [ofSymbolicPlace_ty, toLLBCTy_ofSymbolicTy, ← hsz, ← hcopy.sizeof_eq]), ?_, ?_⟩
  · rw [FracMap.add_empty, ← FracMap.add_assoc, FracMap.half_add_half]; exact hfrac
  · exact ⟨f_ctx, by rw [FracMap.half_add_half]; exact hfrac, rfl⟩

private theorem evalOp_copy_sound {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {S_cur : LLBCSharp.EnvState}
    {p : LLBCSharp.Place} {u v_copy : LLBCSharp.Val} {ρ' : HLLCEnv}
    {Ω_tr : LLBCSharp.State} {ρ_tr : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : LLBCSharp.ReadPlace S_cur.Ω .imm p u)
    (hcopy : LLBCSharp.CopyValEnv m S_cur u v_copy ρ')
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr)
    (hall : S_cur.Ω.AllUniqueAbs) (huniq : S_cur.Ω.UniqueLoanShr)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S_cur.Ω)
    (hwf : S_cur.RhoWF)
    (hstep_tr : EnvStepRel Ω_tr S_cur.Ω)
    (hfind_tr : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_cur.Ω.findSharedLoanVal? ℓ)
    (hprog_tr : ∀ x, ρ_tr.lookup? (progVar x) = S_cur.ρ.lookup? (progVar x))
    (hsym_tr : ∀ σ, S_cur.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S_cur.ρ.lookup? (symVar σ))
    (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
         (hv : HLLC.Val) (f_pool' f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜v_llbc.sizeof = v_copy.sizeof ∧ vs.length = v_copy.sizeof ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ Ψ : HLLC.Iris.Post GF,
            HLLC.Iris.wpM E prog_hllc ((translateOperand Ω_tr (.copy p)).substMany ρ_tr) Ψ =
              iprop(|={E}=> Ψ (.val hv)))⌝ -∗
        LLBC.Iris.HasValConcretizes v_llbc vs -∗
        (u_anon ↦anon v_llbc) -∗
        OwnValFrac L S ρ' f_res v_copy v_llbc hv -∗
        OwnIntermWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext S_cur.Ω ρ' -∗
        Φ (.val vs)) -∗
      WP (toRuntimeOperand env (ofSymbolicOperand (.copy p))) @ s; E [{ Φ }] := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hr
  have hstrip := CopyValEnv.stripLoans_props hcopy
  have hv_root_nb := ResolvePlace.root_isBot_false hr hl hstrip.1 hid
  have hev_op := LLBCSharp.EvalOpEnv.copy (.mk hr hl hsz) hcopy
  have hnoTmp' : ρ'.NoTmpVars := (EvalOpEnv.preserves_rhoWF hev_op hwf).no_tmp
  have hsym' : ∀ σ, ¬ S_cur.Ω.FreshSym σ → ρ'.lookup? (symVar σ) = S_cur.ρ.lookup? (symVar σ) :=
    fun σ hnf => EvalOpEnv.lookup?_symVar_eq_of_containsSym hev_op (Classical.not_not.mp hnf)
  have hid' : ∀ id_w w, S_cur.Ω id_w = some w → w.isBot = Bool.false →
      ρ'.lookup? (identToHLLC id_w) = S_cur.ρ.lookup? (identToHLLC id_w) := fun id_w _ _ _ => by
    cases id_w
    · exact EvalOpEnv.lookup?_eq_of_ne_sym hev_op (fun σ => (symVar_ne_progVar σ _).symm)
    · exact EvalOpEnv.lookup?_eq_of_ne_sym hev_op (fun σ => (symVar_ne_anonVar σ _).symm)
  have hback' : ∀ A ∈ S_cur.Ω.abs, ρ'.lookup? (backVar A.absId) = S_cur.ρ.lookup? (backVar A.absId) :=
    fun A _ => EvalOpEnv.lookup?_eq_of_ne_sym hev_op (fun σ => (symVar_ne_backVar σ _).symm)
  iintro Hst HΦ
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst
  icases OwnIntermWith.focus_var_and_pool hid $$ Hst with ⟨⟨%hls, %hcov, %hres, %hval⟩, Hx, Hpool, Hclose_st⟩
  unfold OwnIdEntry OwnVarEntry pointsToVar
  icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  icases ownValLoanFrac_valMatchesLLBC_peek $$ Hv with ⟨Hv, %hm_root⟩
  have he_bi := henv.lookup hb
  have hρ_tr_r := (hprog_tr p.rootVar).trans (hρ_root hv_root_nb)
  obtain ⟨u_llbc_tr, hu_val, hm_u, hev_place⟩ := translatePlace_of_valMatches (GF := GF) (E := E) (prog := prog_hllc)
    hstep_tr (fun ℓ => (hfind_tr ℓ).symm) hall_tr huniq_tr hall huniq hsym_tr hval
    hr hl hstrip.1 hstrip.2 hid hρ_tr_r hm_root
  have hcov_h : ∀ ℓ, (f_pool.half ℓ).isSome = Bool.true → ℓ ∈ ls_pool :=
    fun ℓ hs => hcov ℓ ((fracMap_isSome_half f_pool ℓ).symm.trans hs)
  have hres_h : ∀ ℓ, S_cur.Ω.containsLoanShr ℓ → optFracIsPos (f_pool.half ℓ) :=
    fun ℓ hc => optFracIsPos_map_half (hres ℓ hc)
  have hacc := hasShrLoanAccM_of_pool (GF := GF) (bi := bi) (v_root := v_root) (dq := Iris.DFrac.own 1)
    (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True))
    hall huniq hls hcov_h hres_h hval
  ihave Hsplit : (shrTokBag L S f_pool.half ls_pool ∗ shrTokBag L S f_pool.half ls_pool) $$ [Hpool]
  · iapply (shrTokBag_add L S f_pool.half f_pool.half ls_pool).mp
    rw [FracMap.half_add_half f_pool]; iexact Hpool
  icases Hsplit with ⟨Hpool_A, Hpool_B⟩
  rw [show ofSymbolicOperand (.copy p) = LLBC.Operand.copy (ofSymbolicPlace p) from rfl,
    LLBC.Iris.toRuntimeOperand_copy,
    ← show (PL.Iris.EctxItem.load (ofSymbolicPlace p).ty.sizeof).fillItem
        (toRuntimePlace env (ofSymbolicPlace p)) =
      (toRuntimePlace env (ofSymbolicPlace p)).load (ofSymbolicPlace p).ty.sizeof from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.load (ofSymbolicPlace p).ty.sizeof))
  iapply (twp_resolvePlaceM_cps hsub hr hacc hid he_bi) $$ Hinv Hpt Hv [Hpool_A]
  · iframe Hpool_A
  iintro %a Hfocus; dsimp only [PL.Iris.EctxItem.fillItem, PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool_A, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · iapply (evalOp_copy_owned_step hsub hr hl hsz hcopy huniq hid hm_u hls hcov hres hr_root hns_vh)
      $$ Hinv Hha Hpt Hv Hpool_A Hpool_B
    iintro %u_anon %vc_llbc %vs %f_x' %f_res ⟨%hsz_vc, %hlen, %hfx_sum, _⟩ #Hconc Ha Hv_copy Hpt Hv' Hpool
    ihave Hst_cur := Hclose_st $$ %f_x' %f_pool %f_res [] [Hpt Hv'] Hpool
    · ipureintro; refine ⟨fun _ => rfl, fun _ h => h, ?_⟩
      rw [FracMap.add_empty] at hfx_sum; rw [hfx_sum]
      rw [FracMap.add_assoc f_held f_res, ← FracMap.add_assoc f_res f_pool f_x',
        FracMap.add_comm f_res f_pool, FracMap.add_assoc f_pool f_res f_x']
    · iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt Hv'
    ihave Hst' := OwnIntermWith.congr_env hnoTmp' hsym' hid' hback' $$ Hst_cur
    iapply HΦ $$ %u_anon %vc_llbc %vs %hu_val %f_pool %f_res
      %(fun id' => if id' == .var p.rootVar then f_x' else fracsEnv id') [] Hconc Ha Hv_copy Hst'
    ipureintro; exact ⟨hsz_vc, hlen, fun _ => rfl,
      fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translateOperand_copy]; exact hev_place Ψ⟩
  · iapply (evalOp_copy_shr_step
      (P_foc := iprop(((LLBC.Iris.RtLoc.block bi) ↦llbc{Iris.DFrac.own 1} v_llbc) ∗
        OwnValLoanFrac L S S_cur.ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root))
      hsub hl hsz hcopy hall huniq hshr_bor hm_u hls hcov hres
      hl_loan hS_s hmw hh_eq) $$ Hinv Haddr_s Hshr_s Hsha [Hclose_foc] Hpool_B
    · iintro Hshr_s; icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool_A, _⟩
      isplitr [Hpool_A]; · iframe Hpt Hv
      · iexact Hpool_A
    iintro %u_anon %vc_llbc %vs %f_pool' %f_res ⟨%hsz_vc, %hlen, %hadd_p, %hsome_p, %hpos_p⟩ #Hconc Ha Hv_copy ⟨Hpt, Hv⟩ Hpool'
    ihave Hst_cur := Hclose_st $$ %(fracsEnv (.var p.rootVar)) %f_pool' %f_res [] [Hpt Hv] Hpool'
    · ipureintro; refine ⟨hsome_p, hpos_p, ?_⟩
      rw [hadd_p, FracMap.add_assoc f_held f_res, ← FracMap.add_assoc f_res f_pool',
        FracMap.add_comm f_res f_pool', FracMap.add_assoc f_pool' f_res]
    · iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt Hv
    ihave Hst' := OwnIntermWith.congr_env hnoTmp' hsym' hid' hback' $$ Hst_cur
    iapply HΦ $$ %u_anon %vc_llbc %vs %hu_val %f_pool' %f_res
      %(fun id' => if id' == .var p.rootVar then fracsEnv (.var p.rootVar) else fracsEnv id') [] Hconc Ha Hv_copy Hst'
    ipureintro; exact ⟨hsz_vc, hlen, hsome_p,
      fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translateOperand_copy]; exact hev_place Ψ⟩

private theorem evalOp_move_sound {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S_cur : LLBCSharp.EnvState} {Ω' : LLBCSharp.State}
    {p : LLBCSharp.Place} {h : LLBCSharp.Hole} {u : LLBCSharp.Val}
    {Ω_tr : LLBCSharp.State} {ρ_tr : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hr : LLBCSharp.ResolvePlace S_cur.Ω .mov p h)
    (hl : S_cur.Ω.lookup h = some u) (hm : u.canMove = Bool.true)
    (hu : S_cur.Ω.update h (.bot p.ty) = some Ω') (hsz : u.sizeof = p.ty.sizeof)
    (hwf : S_cur.RhoWF)
    (hstep_tr : EnvStepRel Ω_tr S_cur.Ω)
    (hprog_tr : ∀ x, ρ_tr.lookup? (progVar x) = S_cur.ρ.lookup? (progVar x))
    (hsym_tr : ∀ σ, S_cur.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S_cur.ρ.lookup? (symVar σ))
    (henv : EnvMatchesBMap bMap env) :
    ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
         (hv : HLLC.Val) (f_pool' f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜v_llbc.sizeof = u.sizeof ∧ vs.length = u.sizeof ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ Ψ : HLLC.Iris.Post GF,
            HLLC.Iris.wpM E prog_hllc ((translateOperand Ω_tr (.move p)).substMany ρ_tr) Ψ =
              iprop(|={E}=> Ψ (.val hv)))⌝ -∗
        LLBC.Iris.HasValConcretizes v_llbc vs -∗
        (u_anon ↦anon v_llbc) -∗
        OwnValFrac L S S_cur.ρ f_res u v_llbc hv -∗
        OwnIntermWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext Ω' S_cur.ρ -∗
        Φ (.val vs)) -∗
      WP (toRuntimeOperand env (ofSymbolicOperand (.move p))) @ s; E [{ Φ }] := by
  iintro Hst HΦ
  iapply (evalOpNoShr_sound (m := .llbcSharp) hsub (.move hr hl hm hu hsz) hwf hstep_tr hprog_tr hsym_tr henv) $$ Hst
  iintro %u_anon %v_llbc %vs %hv %f_res %fracsEnv' ⟨%hsz_l, %hlen, %hev_hllc⟩ Hconc Ha Hvf Hst'
  irevert Hvf Hst'; dsimp only [LLBCSharp.EnvState.stepTo]; iintro Hvf Hst'
  iapply HΦ $$ %u_anon %v_llbc %vs %hv %f_pool %f_res %fracsEnv' [] Hconc Ha Hvf Hst'
  ipureintro; exact ⟨hsz_l, hlen, fun _ => rfl, hev_hllc⟩

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem ownValFrac_left {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} (τ₁ : LLBCSharp.Ty) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S ρ f (.left v τ₁) (.left v_llbc (ofSymbolicTy τ₁)) (.inl hv) := by
  unfold OwnValFrac; iintro ⟨%fl, H⟩; iexists fl
  dsimp only [OwnValLoanFrac]; iexists v_llbc, ofSymbolicTy τ₁, hv
  isplit; · ipureintro; exact ⟨rfl, toLLBCTy_ofSymbolicTy τ₁, rfl⟩
  · iexact H

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem ownValFrac_right {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f : FracMap} {v : LLBCSharp.Val} {v_llbc : LLBC.Val} {hv : HLLC.Val} (τ₀ : LLBCSharp.Ty) :
    OwnValFrac (GF := GF) L S ρ f v v_llbc hv ⊢
      OwnValFrac L S ρ f (.right v τ₀) (.right v_llbc (ofSymbolicTy τ₀)) (.inr hv) := by
  unfold OwnValFrac; iintro ⟨%fl, H⟩; iexists fl
  dsimp only [OwnValLoanFrac]; iexists v_llbc, ofSymbolicTy τ₀, hv
  isplit; · ipureintro; exact ⟨rfl, toLLBCTy_ofSymbolicTy τ₀, rfl⟩
  · iexact H

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem ownValFrac_pair {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {f₀ f₁ : FracMap} {v₀ v₁ : LLBCSharp.Val} {v₀_llbc v₁_llbc : LLBC.Val} {hv₀ hv₁ : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f₀ v₀ v₀_llbc hv₀ -∗
    OwnValFrac L S ρ f₁ v₁ v₁_llbc hv₁ -∗
      OwnValFrac L S ρ (f₀.add f₁) (.pair v₀ v₁) (.pair v₀_llbc v₁_llbc) (.pair hv₀ hv₁) := by
  unfold OwnValFrac; iintro ⟨%fl₀, H₀⟩ ⟨%fl₁, H₁⟩; iexists (fl₀.add fl₁)
  dsimp only [OwnValLoanFrac]; iexists v₀_llbc, v₁_llbc, hv₀, hv₁, f₀, f₁, fl₀, fl₁
  isplit; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  iframe H₀ H₁

theorem evalOp_sound {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {Ω_tr : LLBCSharp.State}
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr) :
    ∀ {S₀ S₁ : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {v : LLBCSharp.Val}
      {fracsEnv : LLBCSharp.Ident → FracMap} {f_pool f_held : FracMap}
      {ρ_tr : HLLCEnv} {Φ : PL.Iris.RtVal → IProp GF},
      ↑LLBC.Iris.llbcN ⊆ E →
      LLBCSharp.EvalOpEnv m S₀ op v S₁ →
      S₀.Ω.AllUniqueAbs →
      S₀.Ω.UniqueLoanShr →
      S₀.Ω.LoanShrClean →
      State.SharedLoansBorrowsHaveLoan S₀.Ω →
      S₀.RhoWF →
      EnvStepRel Ω_tr S₀.Ω →
      (∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S₀.Ω.findSharedLoanVal? ℓ) →
      (∀ x, ρ_tr.lookup? (progVar x) = S₀.ρ.lookup? (progVar x)) →
      (∀ σ, S₀.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ)) →
      EnvMatchesBMap bMap env →
      ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
        (∀ (u_anon : LLBC.Unnamed) (v_llbc : LLBC.Val) (vs : PL.PLVal)
           (hv : HLLC.Val) (f_pool' f_res : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
          ⌜v_llbc.sizeof = v.sizeof ∧ vs.length = v.sizeof ∧
            (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
            (∀ Ψ : HLLC.Iris.Post GF,
              HLLC.Iris.wpM E prog_hllc ((translateOperand Ω_tr op).substMany ρ_tr) Ψ =
                iprop(|={E}=> Ψ (.val hv)))⌝ -∗
          LLBC.Iris.HasValConcretizes v_llbc vs -∗
          (u_anon ↦anon v_llbc) -∗
          OwnValFrac L S S₁.ρ f_res v v_llbc hv -∗
          OwnIntermWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool' (FracMap.add f_held f_res) qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ -∗
          Φ (.val vs)) -∗
        WP (toRuntimeOperand env (ofSymbolicOperand op)) @ s; E [{ Φ }] := by
  intro S₀ S₁ op v fracsEnv f_pool f_held ρ_tr Φ hsub heval hall huniq hclean hshr_bor hwf
    hstep_tr hfind_tr hprog_tr hsym_tr henv
  induction heval generalizing fracsEnv f_pool f_held ρ_tr Φ with
  | @const S_cur l =>
    iintro Hst HΦ
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (toLLBCLit l)) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    rw [show ofSymbolicOperand (.lit l) = LLBC.Operand.lit (ofSymbolicLit l) from rfl, toLLBCLit_ofSymbolicLit]
    iapply LLBC.Iris.twp_operand_lit; iintro Hconc
    ihave Hvf : OwnValFrac L S S_cur.ρ FracMap.empty (.lit l) (.lit (toLLBCLit l)) (.lit (toLLBCLit l)) $$ []
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    ihave Hst' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool (FracMap.add f_held FracMap.empty) qTargets ls_pool L_ext S_ext S_cur.Ω S_cur.ρ $$ [Hst]
    · rw [FracMap.add_empty]; iexact Hst
    iapply HΦ $$ [] Hconc Ha Hvf Hst'
    ipureintro; exact ⟨rfl, rfl, fun _ => rfl, fun Ψ => wp_substMany_translateOperand_lit l Ψ⟩
  | move hr hl hm hu hsz =>
    exact evalOp_move_sound hsub hr hl hm hu hsz hwf hstep_tr hprog_tr hsym_tr henv
  | copy hrd hcopy =>
    exact evalOp_copy_sound hsub hrd hcopy hall_tr huniq_tr hall huniq hshr_bor hwf
      hstep_tr hfind_tr hprog_tr hsym_tr henv
  | @sumLeft _ S_next op_sub τ₁ v_sub hev_op ih =>
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.left op_sub τ₁) = (ofSymbolicOperand op_sub).left (ofSymbolicTy τ₁) from rfl]
    iapply Iris.twp.twp_fupd; iapply twp_operand_left_cps
    iapply (ih hall huniq hclean hshr_bor hwf hstep_tr hfind_tr hprog_tr hsym_tr) $$ Hst
    iintro %u_anon %v_llbc %vs₀ %hv %f_pool' %f_res %fracsEnv' ⟨%hsz_l0, _, %hsome_p, %hev_hllc⟩ Hconc Ha Hvf Hst'
    iexists v_llbc, vs₀
    isplit; · ipureintro; exact ⟨rfl, hsz_l0.trans (EvalOpEnv.sizeof_eq_compileOperand hev_op)⟩
    isplitl [Hconc]; · iexact Hconc
    iintro Hconc_l
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_anon_left hsub (ofSymbolicTy τ₁)) $$ Hinv Ha with Ha_l
    ihave %hlen_l := hasValConcretizes_length_eq (.left v_llbc (ofSymbolicTy τ₁)) _ $$ Hconc_l
    have hsz_l : (LLBC.Val.left v_llbc (ofSymbolicTy τ₁)).sizeof = (LLBCSharp.Val.left v_sub τ₁).sizeof := by
      change 1 + max v_llbc.sizeof (ofSymbolicTy τ₁).sizeof = 1 + max v_sub.sizeof τ₁.sizeof
      rw [hsz_l0, toLLBCTy_ofSymbolicTy]
    ihave Hvf_l := ownValFrac_left τ₁ $$ Hvf
    imodintro; iapply HΦ $$ [] Hconc_l Ha_l Hvf_l Hst'
    ipureintro; exact ⟨hsz_l, hlen_l.trans hsz_l, hsome_p, fun Ψ => wp_substMany_translateOperand_left hev_hllc Ψ⟩
  | @sumRight _ S_next op_sub τ₀ v_sub hev_op ih =>
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.right op_sub τ₀) = (ofSymbolicOperand op_sub).right (ofSymbolicTy τ₀) from rfl]
    iapply Iris.twp.twp_fupd; iapply twp_operand_right_cps
    iapply (ih hall huniq hclean hshr_bor hwf hstep_tr hfind_tr hprog_tr hsym_tr) $$ Hst
    iintro %u_anon %v_llbc %vs₀ %hv %f_pool' %f_res %fracsEnv' ⟨%hsz_r0, _, %hsome_p, %hev_hllc⟩ Hconc Ha Hvf Hst'
    iexists v_llbc, vs₀
    isplit; · ipureintro; exact ⟨rfl, hsz_r0.trans (EvalOpEnv.sizeof_eq_compileOperand hev_op)⟩
    isplitl [Hconc]; · iexact Hconc
    iintro Hconc_r
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_anon_right hsub (ofSymbolicTy τ₀)) $$ Hinv Ha with Ha_r
    ihave %hlen_r := hasValConcretizes_length_eq (.right v_llbc (ofSymbolicTy τ₀)) _ $$ Hconc_r
    have hsz_r : (LLBC.Val.right v_llbc (ofSymbolicTy τ₀)).sizeof = (LLBCSharp.Val.right v_sub τ₀).sizeof := by
      change 1 + max (ofSymbolicTy τ₀).sizeof v_llbc.sizeof = 1 + max τ₀.sizeof v_sub.sizeof
      rw [hsz_r0, toLLBCTy_ofSymbolicTy]
    ihave Hvf_r := ownValFrac_right τ₀ $$ Hvf
    imodintro; iapply HΦ $$ [] Hconc_r Ha_r Hvf_r Hst'
    ipureintro; exact ⟨hsz_r, hlen_r.trans hsz_r, hsome_p, fun Ψ => wp_substMany_translateOperand_right hev_hllc Ψ⟩
  | @pair S_a S_b S_c op₀ op₁ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    have h₀_op := evalOpEnv_toEvalOp h₀
    have h₀_rel := EvalOpEnv.envStepRel_and_abs h₀
    have hall₁ : S_b.Ω.AllUniqueAbs := by unfold LLBCSharp.State.AllUniqueAbs; rw [h₀_rel.2]; exact hall
    obtain ⟨huniq₁, hclean₁, hf₀⟩ := h₀_op.preserves_loanShr hall huniq hclean
    have hshr_bor₁ := EvalOp.preserves_sharedLoansBorrowsHaveLoan h₀_op hall huniq hclean hshr_bor
    have hwf₁ := EvalOpEnv.preserves_rhoWF h₀ hwf
    have hstep₁ := EnvStepRel.trans hstep_tr h₀_rel.1
    have hfind₁ : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_b.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (hfind_tr ℓ).trans (hf₀ ℓ).symm
    have hprog₁ : ∀ x, ρ_tr.lookup? (progVar x) = S_b.ρ.lookup? (progVar x) := fun x =>
      (hprog_tr x).trans (EvalOpEnv.lookup?_eq_of_ne_sym h₀ (fun σ => (symVar_ne_progVar σ x).symm)).symm
    have hsym₁ : ∀ σ, S_b.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ) := fun σ hcon =>
      (hsym_tr σ (EvalOpEnv.containsSym_mono_rev h₀ hcon)).trans
        (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀ (EvalOpEnv.containsSym_mono_rev h₀ hcon)).symm
    iintro Hst HΦ
    rw [show ofSymbolicOperand (.pair op₀ op₁) = (ofSymbolicOperand op₀).pair (ofSymbolicOperand op₁) from rfl]
    iapply Iris.twp.twp_fupd; iapply twp_operand_pair_cps
    iapply (ih₀ hall huniq hclean hshr_bor hwf hstep_tr hfind_tr hprog_tr hsym_tr) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool₁ %f₀ %fracsEnv₁ ⟨%hsz₀, _, %hsome₀, %hev₀⟩ Hconc₀ Ha₀ Hvf₀ Hst₁
    iexists v₀_llbc, vs₀; isplit; · ipureintro; rfl
    isplitl [Hconc₀]; · iexact Hconc₀
    iapply (ih₁ hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁ hfind₁ hprog₁ hsym₁) $$ Hst₁
    iintro %u₁ %v₁_llbc %vs₁ %hv₁ %f_pool₂ %f₁ %fracsEnv₂ ⟨%hsz₁, _, %hsome₁, %hev₁⟩ Hconc₁ Ha₁ Hvf₁ Hst₂
    iexists v₁_llbc, vs₁; isplit; · ipureintro; rfl
    isplitl [Hconc₁]; · iexact Hconc₁
    iintro Hconc_p
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst₂
    imod (llbcInv_anon_pair hsub) $$ Hinv Ha₀ Ha₁ with Ha_p
    ihave %hlen_p := hasValConcretizes_length_eq (.pair v₀_llbc v₁_llbc) (vs₀ ++ vs₁) $$ Hconc_p
    ihave Hvf₀ := OwnValFrac.congr_env (fun σ hc => (EvalOpEnv.pair_sym_stable h₁ hdisj hc).symm) $$ Hvf₀
    have hsz_p : (LLBC.Val.pair v₀_llbc v₁_llbc).sizeof = (LLBCSharp.Val.pair v₀ v₁).sizeof := by
      change v₀_llbc.sizeof + v₁_llbc.sizeof = v₀.sizeof + v₁.sizeof; rw [hsz₀, hsz₁]
    ihave Hvf_p := ownValFrac_pair $$ Hvf₀ Hvf₁
    ihave Hst₂' : OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv₂ loanFracsEnv
        fracsAbsReq fracsAbsOut f_pool₂ (FracMap.add f_held (f₀.add f₁)) qTargets ls_pool L_ext S_ext S_c.Ω S_c.ρ $$ [Hst₂]
    · rw [← FracMap.add_assoc]; iexact Hst₂
    imodintro; iapply HΦ $$ [] Hconc_p Ha_p Hvf_p Hst₂'
    ipureintro; exact ⟨hsz_p, hlen_p.trans hsz_p, fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ),
      fun Ψ => wp_substMany_translateOperand_pair hev₀ hev₁ Ψ⟩

theorem evalArgs_sound {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {Ω_tr : LLBCSharp.State} {fnName : LLBCSharp.FunName}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (henv : EnvMatchesBMap bMap env)
    (hall_tr : Ω_tr.AllUniqueAbs) (huniq_tr : Ω_tr.UniqueLoanShr) :
    ∀ {S_cur S_fin : LLBCSharp.EnvState} {ops : List LLBCSharp.Operand} {vs : List LLBCSharp.Val}
      {fracsEnv : LLBCSharp.Ident → FracMap} {f_pool f_held : FracMap}
      {ρ_tr : HLLCEnv} {before : List PL.PLVal},
      LLBCSharp.EvalArgsEnv m S_cur ops vs S_fin →
      S_cur.Ω.AllUniqueAbs →
      S_cur.Ω.UniqueLoanShr →
      S_cur.Ω.LoanShrClean →
      State.SharedLoansBorrowsHaveLoan S_cur.Ω →
      S_cur.RhoWF →
      EnvStepRel Ω_tr S_cur.Ω →
      (∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_cur.Ω.findSharedLoanVal? ℓ) →
      (∀ x, ρ_tr.lookup? (progVar x) = S_cur.ρ.lookup? (progVar x)) →
      (∀ σ, S_cur.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S_cur.ρ.lookup? (symVar σ)) →
      OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool f_held qTargets ls_pool L_ext S_ext S_cur.Ω S_cur.ρ -∗
      (∀ (arg_llbcs : List LLBC.Val) (arg_hvs : List HLLC.Val)
         (arg_pls : List PL.PLVal) (u_anons : List LLBC.Unnamed) (arg_fs : List FracMap)
         (f_pool' : FracMap) (fracsEnv' : LLBCSharp.Ident → FracMap),
        ⌜arg_llbcs.length = vs.length ∧ arg_hvs.length = vs.length ∧
          arg_pls.length = vs.length ∧ u_anons.length = vs.length ∧ arg_fs.length = vs.length ∧
          (∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          List.Forall₂ (fun op hv => ∀ Ψ : HLLC.Iris.Post GF,
            HLLC.Iris.wpM E prog_hllc ((translateOperand Ω_tr op).substMany ρ_tr) Ψ =
              iprop(|={E}=> Ψ (.val hv))) ops arg_hvs⌝ -∗
        ([∗list] p ∈ vs.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))),
          LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗
          (p.2.2.2.2.2 ↦anon p.2.2.1) ∗
          (∃ ρ_arg, OwnValFrac L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1)) -∗
        OwnIntermWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' (arg_fs.foldl FracMap.add f_held) qTargets ls_pool L_ext S_ext S_fin.Ω S_fin.ρ -∗
        WP (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs (before ++ arg_pls))) @ s ; E {{ Φ }}) -∗
      CallArgsWP (s := s) (E := E) fnName Φ before
        (ops.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)) := by
  intro S_cur S_fin ops vs fracsEnv f_pool f_held ρ_tr before heval hall huniq hclean hshr_bor
    hwf hstep_tr hfind_tr hprog_tr hsym_tr
  induction heval generalizing fracsEnv f_pool f_held before with
  | nil S_e =>
    simp only [List.map_nil]; dsimp only [CallArgsWP]
    iintro Hst Hcont
    ihave Hcall := Hcont $$ %([] : List LLBC.Val) %([] : List HLLC.Val) %([] : List PL.PLVal)
      %([] : List LLBC.Unnamed) %([] : List FracMap) %f_pool %fracsEnv
    irevert Hcall; dsimp only [List.foldl]; rw [List.append_nil]; iintro Hcall
    iapply Hcall $$ [] [] Hst
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .nil⟩
    · simp; ipureintro; trivial
  | @cons S_a S_b S_c op ops' v vs' he₀ hrest ih =>
    simp only [List.map_cons, Function.comp_apply]; dsimp only [CallArgsWP]
    iintro Hst Hcont
    iapply Iris.twp.to_wp
    iapply (evalOp_sound hall_tr huniq_tr hsub he₀ hall huniq hclean hshr_bor hwf
      hstep_tr hfind_tr hprog_tr hsym_tr henv) $$ Hst
    iintro %u_anon %v_llbc %vs_pl %hv %f_pool₁ %f_res %fracsEnv₁ ⟨%hsz, %hv_len, %hsome₀, %hev_hv⟩
      #Hconc Hanon Hvf Hst₁
    iexists vs_pl; isplitl []; · ipureintro; rfl
    have he₀_op := evalOpEnv_toEvalOp he₀
    have he₀_rel := EvalOpEnv.envStepRel_and_abs he₀
    have hall₁ : S_b.Ω.AllUniqueAbs := by unfold LLBCSharp.State.AllUniqueAbs; rw [he₀_rel.2]; exact hall
    obtain ⟨huniq₁, hclean₁, hf₀⟩ := he₀_op.preserves_loanShr hall huniq hclean
    have hshr_bor₁ := EvalOp.preserves_sharedLoansBorrowsHaveLoan he₀_op hall huniq hclean hshr_bor
    have hwf₁ := EvalOpEnv.preserves_rhoWF he₀ hwf
    have hstep₁ := EnvStepRel.trans hstep_tr he₀_rel.1
    have hfind₁ : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S_b.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => (hfind_tr ℓ).trans (hf₀ ℓ).symm
    have hprog₁ : ∀ x, ρ_tr.lookup? (progVar x) = S_b.ρ.lookup? (progVar x) := fun x =>
      (hprog_tr x).trans (EvalOpEnv.lookup?_eq_of_ne_sym he₀ (fun σ => (symVar_ne_progVar σ x).symm)).symm
    have hsym₁ : ∀ σ, S_b.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S_b.ρ.lookup? (symVar σ) := fun σ hcon =>
      (hsym_tr σ (EvalOpEnv.containsSym_mono_rev he₀ hcon)).trans
        (EvalOpEnv.lookup?_symVar_eq_of_containsSym he₀ (EvalOpEnv.containsSym_mono_rev he₀ hcon)).symm
    iapply (ih hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁ hfind₁ hprog₁ hsym₁) $$ Hst₁
    iintro %r_llbcs %r_hvs %r_pls %r_anons %r_fs %f_pool₂ %fracsEnv_fin
      ⟨%hl1, %hl2, %hl3, %hl4, %hl5, %hsome₁, %hfa_op⟩ Hlist Hst_fin
    have heq_b : (before ++ [vs_pl]) ++ r_pls = before ++ vs_pl :: r_pls := by simp
    rw [heq_b]
    ihave Hres := Hcont $$ %(v_llbc :: r_llbcs) %(hv :: r_hvs) %(vs_pl :: r_pls)
      %(u_anon :: r_anons) %(f_res :: r_fs) %f_pool₂ %fracsEnv_fin
    irevert Hres; dsimp only [List.foldl]; iintro Hres
    iapply Hres $$ [] [Hanon Hvf Hlist] Hst_fin
    · ipureintro; exact ⟨by simp [hl1], by simp [hl2], by simp [hl3], by simp [hl4],
        by simp [hl5], fun ℓ => (hsome₁ ℓ).trans (hsome₀ ℓ), .cons hev_hv hfa_op⟩
    · simp only [List.zip_cons_cons]
      isplitl [Hanon Hvf]
      · isplitl []; · iexact Hconc
        isplitl [Hanon]; · iexact Hanon
        · iexists S_b.ρ; iexact Hvf
      · iexact Hlist

end GeneralEvalOp

/-! ## Section 13: General primitive statement soundness (shared loans allowed) -/

section GeneralStmtSound

theorem stmt_ite_concrete_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {b : Bool} {s₀ s₁ : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hop : LLBCSharp.EvalOpEnv .llbcSharp S₀ op (LLBCSharp.Val.lit (.bool b)) S₁)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ fracsEnv' f_pool',
        ⌜(∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          ∀ (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
              iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b))))⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.ite (LLBCSharp.ofSymbolicOperand op) s₀ s₁)) @ s ; E [{ Φ }] := by
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  iapply twp_ite_cps
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  iapply (evalOp_sound hall huniq hsub hop hall huniq hclean hshr_bor hwf (EnvStepRel.refl S₀.Ω)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst0
  iintro %u_anon %v_llbc %vs %hv %f_pool' %f_res %fracsEnv' ⟨_, _, %hsome, %hwp_op⟩ Hconc _ Hov Hint
  ihave ⟨%hf_res, Hconc⟩ := ownValFrac_stripLoans_lit_concretizes (LLBCSharp.Val.lit (.bool b)) rfl $$ Hconc Hov
  rcases hf_res with ⟨_, hv_llbc, hhv, hf_emp⟩
  subst hv_llbc
  ihave %hvs := hasValConcretizes_lit $$ Hconc
  rw [hvs]
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOpEnv.containsLoan_sub hop (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right (by simp [LLBCSharp.Val.containsLoan])
  ihave Hst1 : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hint]
  · rw [hf_emp, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hint
  have hwp_op' : ∀ (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
        iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b)))) := by
    simpa [hhv, toLLBCLit] using hwp_op
  iexists (if b = true then 1 else 0)
  isplitl []
  · ipureintro; cases b <;> rfl
  · ihave Hres : WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }] $$ [Hcont Hst1]
    · iapply Hcont $$ %fracsEnv' %f_pool' [] Hst1
      ipureintro; exact ⟨hsome, hwp_op'⟩
    cases b <;> simp <;> iexact Hres

theorem stmt_ite_sym_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvState} {op : LLBCSharp.Operand} {v : LLBCSharp.Val} {σ : LLBCSharp.SymId}
    {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hop : LLBCSharp.EvalOpEnv .llbcSharp S₀ op v S₁)
    (hsym : v.stripLoans = LLBCSharp.Val.sym σ .bool)
    (habs_sym : ∀ A ∈ S₁.Ω.abs, ∀ w ∈ A.vals, ValHasSymTy σ .bool w)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (b : Bool) fracsEnv' f_pool',
        ⌜(∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome) ∧
          (∀ (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
              iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b))))) ∧
          (∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translateOperand S₀.Ω op).ite e₀ e₁).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc ((if b then e₀ else e₁).substMany S₀.ρ) Ψ)⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' qTargets ls_pool L_ext S_ext (S₁.Ω.substSym σ (.lit (.bool b))) S₁.ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.ite (LLBCSharp.ofSymbolicOperand op) s₀ s₁)) @ s ; E [{ Φ }] := by
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  iapply twp_ite_cps
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  iapply (evalOp_sound hall huniq hsub hop hall huniq hclean hshr_bor hwf (EnvStepRel.refl S₀.Ω)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst0
  iintro %u_anon %v_llbc %vs %hv %f_pool' %f_res %fracsEnv' ⟨_, _, %hsome, %hwp_op⟩ Hconc _ Hov Hint
  ihave ⟨%hf_res, Hconc⟩ := ownValFrac_stripLoans_sym_concretizes v hsym $$ Hconc Hov
  rcases hf_res with ⟨hv_eq, hlu, hpt, _, hf_emp⟩
  rcases OwnPlainValTy.inv_bool hpt with ⟨b, hv_llbc, hhv⟩
  subst hv_llbc
  ihave %hvs := hasValConcretizes_lit $$ Hconc
  rw [hvs]
  have hL_ext_dom₁ : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₁.Ω.containsLoan ℓ := fun ℓ ℓ_pl hLe =>
    (EvalOpEnv.containsLoan_sub hop (hL_ext_dom ℓ ℓ_pl hLe)).resolve_right
      (by rw [hv_eq]; simp [LLBCSharp.Val.containsLoan])
  ihave Hst1 : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext S₁.Ω S₁.ρ $$ [Hint]
  · rw [hf_emp, FracMap.empty_add]; iapply (OwnIntermWith.to_state hL_ext_dom₁); iexact Hint
  have hlu' : S₁.ρ.lookup? (LLBCSharp.symVar σ) = some (HLLC.Val.lit (LLBC.Lit.bool b)) := by
    simpa [hhv] using hlu
  ihave Hst2 : OwnStateWith E prog_hllc L S uMap bMap fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' qTargets ls_pool L_ext S_ext (S₁.Ω.substSym σ (.lit (.bool b))) S₁.ρ $$ [Hst1]
  · iapply (OwnStateWith.substSym_bool hlu' habs_sym); iexact Hst1
  have hwp_op' : ∀ (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateOperand S₀.Ω op).substMany S₀.ρ) Ψ =
        iprop(|={E}=> Ψ (HLLC.Iris.RtVal.val (HLLC.Val.lit (LLBC.Lit.bool b)))) := by
    simpa [hhv] using hwp_op
  have hwp_ite : ∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
      HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translateOperand S₀.Ω op).ite e₀ e₁).substMany S₀.ρ) Ψ =
        HLLC.Iris.wpM E prog_hllc ((if b then e₀ else e₁).substMany S₀.ρ) Ψ :=
    fun e₀ e₁ Ψ => wp_substMany_ite_translateOperand_bool S₀.Ω op e₀ e₁ b hwp_op' Ψ
  iexists (if b = true then 1 else 0)
  isplitl []
  · ipureintro; cases b <;> rfl
  · ihave Hres : WP (LLBC.Iris.toRuntimeStmt env (if b then s₀ else s₁)) @ s ; E [{ Φ }] $$ [Hcont Hst2]
    · iapply Hcont $$ %b %fracsEnv' %f_pool' [] Hst2
      ipureintro; exact ⟨hsome, hwp_op', hwp_ite⟩
    cases b <;> simp <;> iexact Hres

theorem ValMatchesLLBC.copyVal_llbc {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {u v_copy : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val}
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy) (hm : ValMatchesLLBC L S ρ u u_llbc hu) :
    ∃ v_copy_llbc, LLBC.CopyVal u_llbc v_copy_llbc := by
  induction hcopy generalizing u_llbc hu with
  | scalar l => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .scalar _⟩
  | rawPtr bi off _ => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .rawPtr bi off⟩
  | sharedBorrow ℓ τ => rcases hm with ⟨u_pl, rfl, _⟩; exact ⟨_, .sharedBorrow _⟩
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
  | sym _ _ =>
    rcases hm with ⟨_, hp, _⟩; exact ⟨u_llbc, hp.copy_self⟩

private theorem llbc_copyVal_of_stripShrLoans {u vc : LLBC.Val}
    (his : u.isLLBC = Bool.true) (h : LLBC.CopyVal u.stripShrLoans vc) :
    LLBC.CopyVal u vc := by
  induction u generalizing vc with
  | lit _ | rawPtr _ _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ptr _ => exact h
  | loc _ _ => cases his
  | borrowMut _ _ => cases h
  | loanShr _ w ih =>
    simp only [LLBC.Val.isLLBC] at his
    exact .sharedLoan (ih his h)
  | left w _ ih =>
    simp only [LLBC.Val.isLLBC] at his
    cases h with | sumLeft h₀ => exact .sumLeft (ih his h₀)
  | right w _ ih =>
    simp only [LLBC.Val.isLLBC] at his
    cases h with | sumRight h₀ => exact .sumRight (ih his h₀)
  | pair w₀ w₁ ih₀ ih₁ =>
    simp only [LLBC.Val.isLLBC, Bool.and_eq_true] at his
    cases h with | pair h₀ h₁ => exact .pair (ih₀ his.1 h₀) (ih₁ his.2 h₁)

private theorem OwnExactMatchesLLBC.copyVal_llbc {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {u v_copy : LLBCSharp.Val} {u_llbc : LLBC.Val} {hu : HLLC.Val}
    (hcopy : LLBCSharp.CopyVal m Ω u v_copy) (hm : OwnExactMatchesLLBC L S ρ u u_llbc hu) :
    ∃ v_copy_llbc, LLBC.CopyVal u_llbc v_copy_llbc := by
  induction hcopy generalizing u_llbc hu with
  | scalar l => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .scalar _⟩
  | rawPtr bi off _ => rcases hm with ⟨rfl, rfl⟩; exact ⟨_, .rawPtr bi off⟩
  | sharedBorrow ℓ τ => rcases hm with ⟨u_pl, rfl, _⟩; exact ⟨_, .sharedBorrow _⟩
  | sharedLoan hcopy_w _ =>
    rcases hm with ⟨w_llbc, rfl, his, _, hmw⟩
    obtain ⟨vc, hc⟩ := ValMatchesLLBC.copyVal_llbc hcopy_w hmw
    exact ⟨vc, .sharedLoan (llbc_copyVal_of_stripShrLoans his hc)⟩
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
  | sym _ _ =>
    rcases hm with ⟨_, hp, _⟩; exact ⟨u_llbc, hp.copy_self⟩

private theorem output_shr_subdata {m : LLBCSharp.SymMode} {Ω : LLBCSharp.State}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {h h_loan : LLBCSharp.Hole} {u v_copy w_s : LLBCSharp.Val} {ℓ_s : LLBCSharp.Loan}
    {u_pl : LLBC.Val} {hv_s : HLLC.Val} {atLoan : Bool} {vh_sub : LLBCSharp.ValHole}
    (hl : Ω.lookup h = some u) (hcopy : LLBCSharp.CopyVal m Ω u v_copy)
    (huniq : Ω.UniqueLoanShr)
    (hl_loan : Ω.lookup h_loan = some (.loanShr ℓ_s w_s))
    (hmw : ValMatchesLLBC L S ρ w_s u_pl hv_s)
    (hh_eq : if atLoan then h = h_loan ∧ vh_sub = .here else h = (h_loan.step .loanShr).append vh_sub) :
    ∃ u_sub v_sub u_sub_llbc hu_sub,
      LLBCSharp.CopyVal m Ω u_sub v_sub ∧
      ValMatchesLLBC L S ρ u_sub u_sub_llbc hu_sub ∧
      u_pl.lookup (stripShrValHole vh_sub) = some u_sub_llbc ∧
      (∀ ℓ, u_sub.countLoanShr ℓ ≤ 1) ∧
      (∀ ℓ, u_sub.containsLoanShr ℓ = Bool.true → Ω.containsLoanShr ℓ) := by
  cases atLoan with
  | true =>
    obtain ⟨rfl, rfl⟩ := hh_eq; rw [hl_loan] at hl; cases hl
    cases hcopy with | sharedLoan hcopy_w =>
    refine ⟨w_s, _, u_pl, hv_s, hcopy_w, hmw, rfl,
      fun ℓ => Nat.le_trans (by simp only [LLBCSharp.Val.countLoanShr]; split <;> omega)
        (lookup_countLoanShr_le_one huniq hl_loan ℓ),
      fun ℓ hc => (LLBCSharp.State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (LLBCSharp.State.AnyValTree.of_lookup hl_loan
          (by have := (LLBCSharp.Val.containsLoanShr_iff_treeSum_pos ℓ w_s).mp hc
              simp only [LLBCSharp.Val.treeSum, LLBCSharp.fLoanShr]; omega))⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
    have hl_w : w_s.lookup vh_sub = some u := by
      rw [← lookup_step_loanShr_appendM hl_loan, ← hh_eq]; exact hl
    obtain ⟨u_sub_llbc, hu_sub, hlu_pl, _, hm_sub₀⟩ := ValMatchesLLBC.lookup hl_w hmw
    exact ⟨u, v_copy, u_sub_llbc, hu_sub, hcopy, hm_sub₀, hlu_pl,
      lookup_countLoanShr_le_one huniq hl,
      fun ℓ hc => (LLBCSharp.State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (LLBCSharp.State.AnyValTree.of_lookup hl ((LLBCSharp.Val.containsLoanShr_iff_treeSum_pos ℓ u).mp hc))⟩

private theorem fracsEnv_if_self (fracsEnv : LLBCSharp.Ident → FracMap) (x : LLBCSharp.Ident) :
    (fun id' => if id' == x then fracsEnv x else fracsEnv id') = fracsEnv := by
  funext id'
  split
  · rename_i h; rw [eq_of_beq h]
  · rfl

theorem stmt_output_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {m : LLBCSharp.SymMode}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place}
    {v v' : LLBCSharp.Val} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : LLBCSharp.ReadPlace Ω .imm p v) (hcopy : LLBCSharp.CopyVal m Ω v v')
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ Φ .unit) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.output (ofSymbolicPlace p))) @ s ; E [{ Φ }] := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hr
  iintro Hst Hcont
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst0
  icases OwnIntermWith.focus_var_and_pool hid $$ Hst0 with ⟨⟨%hls, %hcov, %hres, %hval⟩, Hx, Hpool, Hclose_st⟩
  unfold OwnIdEntry OwnVarEntry pointsToVar
  icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  have he_bi := henv.lookup hb
  have hcov_h : ∀ ℓ, (f_pool.half ℓ).isSome = Bool.true → ℓ ∈ ls_pool :=
    fun ℓ hs => hcov ℓ ((fracMap_isSome_half f_pool ℓ).symm.trans hs)
  have hres_h : ∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool.half ℓ) :=
    fun ℓ hc => optFracIsPos_map_half (hres ℓ hc)
  have hacc := hasShrLoanAccM_of_pool (GF := GF) (bi := bi) (v_root := v_root) (dq := Iris.DFrac.own 1)
    (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True))
    hall huniq hls hcov_h hres_h hval
  ihave Hsplit : (shrTokBag L S f_pool.half ls_pool ∗ shrTokBag L S f_pool.half ls_pool) $$ [Hpool]
  · iapply (shrTokBag_add L S f_pool.half f_pool.half ls_pool).mp
    rw [FracMap.half_add_half f_pool]; iexact Hpool
  icases Hsplit with ⟨Hpool_A, Hpool_B⟩
  ihave Hfin : ((LLBC.Iris.RtLoc.block bi) ↦llbc{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root -∗
      shrTokBag L S f_pool.half ls_pool -∗ shrTokBag L S f_pool.half ls_pool -∗ Φ .unit $$ [Hclose_st Hcont]
  · iintro Hpt Hv Hpool_A Hpool_B
    ihave Hpool : shrTokBag L S f_pool ls_pool $$ [Hpool_A Hpool_B]
    · rw [show shrTokBag (GF := GF) L S f_pool ls_pool = shrTokBag L S (f_pool.half.add f_pool.half) ls_pool from
          congrArg (fun g => shrTokBag L S g ls_pool) (FracMap.half_add_half f_pool).symm]
      iapply (shrTokBag_add L S f_pool.half f_pool.half ls_pool).mpr; iframe Hpool_A Hpool_B
    ihave Hst_cur := Hclose_st $$ %(fracsEnv (.var p.rootVar)) %f_pool %FracMap.empty [] [Hpt Hv] Hpool
    · ipureintro; exact ⟨fun _ => rfl, fun _ h => h, by rw [FracMap.add_empty]⟩
    · iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt Hv
    rw [fracsEnv_if_self, FracMap.add_empty]
    iapply Hcont; iapply (OwnIntermWith.to_state hL_ext_dom); iexact Hst_cur
  rw [LLBC.Iris.toRuntimeStmt_output,
    ← show PL.Iris.EctxItem.output.fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).output from rfl]
  iapply (PL.Iris.twp_bind_fillItem .output)
  iapply (twp_resolvePlaceM_cps hsub hr hacc hid he_bi) $$ Hinv Hpt Hv [Hpool_A]
  · iframe Hpool_A
  iintro %a Hfocus; dsimp only [PL.Iris.EctxItem.fillItem, PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool_A, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · have hv_lk : v_root.lookup (holeToValHole h) = some v := by
      have hl' := hl; rw [State.lookup_eq_root_valLookup, hr_root] at hl'
      simpa [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hid] using hl'
    icases (OwnValLoanFrac.lookup_peek hv_lk hns_vh) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore_v⟩
    ihave %hex_u := OwnValLoanFrac.ownExactMatchesLLBC $$ Hu
    ihave Hv := Hrestore_v $$ Hu
    obtain ⟨vc_llbc, hcopy_llbc⟩ := OwnExactMatchesLLBC.copyVal_llbc hcopy hex_u
    have hres_v : ∀ ℓ, v.containsLoanShr ℓ = Bool.true → optFracIsPos (f_pool.half ℓ) :=
      fun ℓ hc => hres_h ℓ ((LLBCSharp.State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (LLBCSharp.State.AnyValTree.of_lookup hl ((LLBCSharp.Val.containsLoanShr_iff_treeSum_pos ℓ v).mp hc)))
    iapply (twp_owned_output_copyShr hsub hlu (by rw [toLLBCValHole_insideSharedValue]; exact hns_vh)
      hcopy hex_u hcopy_llbc (lookup_countLoanShr_le_one huniq hl) hls hcov_h hres_v) $$ Hinv Hha Hpt Hpool_B
    iintro Hpt Hpool_B
    iapply Hfin $$ Hpt Hv Hpool_A Hpool_B
  · obtain ⟨u_sub, v_sub, u_sub_llbc, hu_sub, hcopy_sub, hm_sub, hlu_pl, hcnt_sub, hres_sub⟩ :=
      output_shr_subdata hl hcopy huniq hl_loan hmw hh_eq
    obtain ⟨vc_llbc, hcopy_llbc⟩ := ValMatchesLLBC.copyVal_llbc hcopy_sub hm_sub
    iapply (twp_shr_output_copyShr hlu_pl (stripShrValHole_insideSharedValue_false vh_sub) hcopy_sub hm_sub
      hcopy_llbc hcnt_sub hls hcov_h (fun ℓ hc => (hres_h ℓ (hres_sub ℓ hc)).isSome)) $$ Haddr_s Hsha Hshr_s Hpool_B
    iintro Hshr_s Hpool_B
    icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool_A, _⟩
    iapply Hfin $$ Hpt Hv Hpool_A Hpool_B

private theorem val_stripLoans_ne_loanShr :
    ∀ (v : LLBCSharp.Val) (ℓ : LLBCSharp.Loan) (w : LLBCSharp.Val), v.stripLoans ≠ .loanShr ℓ w
  | .loanShr _ v, ℓ, w => val_stripLoans_ne_loanShr v ℓ w
  | .lit _, _, _ | .rawPtr _ _ _, _, _ | .pair _ _, _, _ | .left _ _, _, _ | .right _ _, _, _ | .bot _, _, _
  | .loanMut _ _, _, _ | .borrowMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _
  | .sym _ _, _, _ | .ignored _, _, _ => by simp [LLBCSharp.Val.stripLoans]

/-- Root-variable facts exposed by `twp_readPlace_focus_cps` (for HLLC `translatePlace`). -/
def ReadRootFacts (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx) (ρ : HLLCEnv)
    (Ω : LLBCSharp.State) (x : LLBCSharp.Var) : Prop :=
  ∃ v_root u_root hv_root, Ω (.var x) = some v_root ∧
    (v_root.isBot = Bool.false → ρ.lookup? (progVar x) = some hv_root) ∧
    ValMatchesLLBC L S ρ v_root u_root hv_root ∧
    (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
      ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ v_shr u_pl hv_s)

/-- Read-only focus on `v.stripLoans` at place `p`: either an owned hole or a hole inside a
    shared-loan payload. The closing wand restores the full `OwnStateWith`. -/
theorem twp_readPlace_focus_cps {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place}
    {v : LLBCSharp.Val} {Ψ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : LLBCSharp.ReadPlace Ω .imm p v)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (∀ a, ⌜ReadRootFacts L S ρ Ω p.rootVar⌝ -∗
        ((∃ (loc : LLBC.Iris.RtLoc) (dq : Iris.DFrac) (v_loc : LLBC.Val) (vh : LLBC.ValHole)
            (u_llbc : LLBC.Val) (hu : HLLC.Val),
          ⌜v_loc.lookup vh = some u_llbc ∧ vh.insideSharedValue = Bool.false ∧
            OwnExactMatchesLLBC L S ρ v.stripLoans u_llbc hu⌝ ∗
          LLBC.Iris.LLBCInv ∗ LLBC.Iris.HasHoleAddr loc v_loc vh a ∗ (loc ↦llbc{dq} v_loc) ∗
          ((loc ↦llbc{dq} v_loc) -∗ OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ)) ∨
         (∃ (ℓ : LLBC.Loan) (q : Qp) (a_r : PL.Addr) (u_pl : LLBC.Val) (vh : LLBC.ValHole)
            (u_llbc : LLBC.Val) (hu : HLLC.Val),
          ⌜u_pl.lookup vh = some u_llbc ∧ vh.insideSharedValue = Bool.false ∧
            ValMatchesLLBC L S ρ v.stripLoans u_llbc hu⌝ ∗
          (ℓ ↦addr a_r) ∗ LLBC.Iris.HasShrHoleAddr a_r u_pl vh a ∗ (ℓ ↦shr{q} u_pl) ∗
          ((ℓ ↦shr{q} u_pl) -∗ OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ))) -∗
        Ψ (.val [.ptr a])) -∗
      WP (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) @ s ; E [{ Ψ }] := by
  cases hrd with | @mk h hr hl hsz =>
  obtain ⟨h', hin', hl'⟩ := ResolvePlaceIn.stripSharedLoans (.sub hr) hl
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hr
  iintro Hst HΨ
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst0
  icases OwnIntermWith.focus_var_and_pool hid $$ Hst0 with ⟨⟨%hls, %hcov, %hres, %hval⟩, Hx, Hpool, Hclose_st⟩
  unfold OwnIdEntry OwnVarEntry pointsToVar
  icases Hx with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  icases ownValLoanFrac_valMatchesLLBC_peek $$ Hv with ⟨Hv, %hm_root⟩
  have he_bi := henv.lookup hb
  have hrf : ReadRootFacts L S ρ Ω p.rootVar := ⟨v_root, v_llbc.stripShrLoans, hv_root, hid, hρ_root, hm_root, hval⟩
  have hacc := hasShrLoanAccM_of_pool (GF := GF) (bi := bi) (v_root := v_root) (dq := Iris.DFrac.own 1)
    (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True))
    hall huniq hls hcov hres hval
  ihave Hfin : ((LLBC.Iris.RtLoc.block bi) ↦llbc{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac L S ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root -∗
      shrTokBag L S f_pool ls_pool -∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ $$ [Hclose_st]
  · iintro Hpt Hv Hpool
    ihave Hst_cur := Hclose_st $$ %(fracsEnv (.var p.rootVar)) %f_pool %FracMap.empty [] [Hpt Hv] Hpool
    · ipureintro; exact ⟨fun _ => rfl, fun _ h => h, by rw [FracMap.add_empty]⟩
    · iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      simp only [beq_self_eq_true, ↓reduceIte]; iframe Hpt Hv
    rw [fracsEnv_if_self, FracMap.add_empty]
    iapply (OwnIntermWith.to_state hL_ext_dom); iexact Hst_cur
  iapply (twp_resolvePlaceInM_cps hsub hin' hacc hid he_bi) $$ Hinv Hpt Hv [Hpool]
  · iframe Hpool
  iintro %a Hfocus; dsimp only [PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · have hv_lk : v_root.lookup (holeToValHole h') = some v.stripLoans := by
      have hl'' := hl'; rw [State.lookup_eq_root_valLookup, hr_root] at hl''
      simpa [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hid] using hl''
    icases (OwnValLoanFrac.lookup_peek hv_lk hns_vh) $$ Hv with
      ⟨%u_llbc, %hu, %fb_u, %fl_u, ⟨%hlu, _⟩, Hu, Hrestore_v⟩
    ihave %hex_u := OwnValLoanFrac.ownExactMatchesLLBC $$ Hu
    ihave Hv := Hrestore_v $$ Hu
    iapply HΨ $$ %a %hrf; ileft
    iexists (LLBC.Iris.RtLoc.block bi), (Iris.DFrac.own 1), v_llbc, toLLBCValHole (holeToValHole h'), u_llbc, hu
    isplit; · ipureintro; exact ⟨hlu, by rw [toLLBCValHole_insideSharedValue]; exact hns_vh, hex_u⟩
    isplitl []; · iexact Hinv
    isplitl []; · iexact Hha
    isplitl [Hpt]; · iexact Hpt
    iintro Hpt; iapply Hfin $$ Hpt Hv Hpool
  · cases atLoan with
    | true =>
      obtain ⟨rfl, _⟩ := hh_eq; rw [hl_loan] at hl'
      exact absurd (Option.some.inj hl') (fun he => val_stripLoans_ne_loanShr v ℓ_s w_s he.symm)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
      have hl_w : w_s.lookup vh_sub = some v.stripLoans := by
        rw [← lookup_step_loanShr_appendM hl_loan, ← hh_eq]; exact hl'
      obtain ⟨u_llbc, hu, hlu, _, hm_u⟩ := ValMatchesLLBC.lookup hl_w hmw
      iapply HΨ $$ %a %hrf; iright
      iexists (L ℓ_s), q_s, a_r, u_pl, stripShrValHole vh_sub, u_llbc, hu
      isplit; · ipureintro; exact ⟨hlu, stripShrValHole_insideSharedValue_false vh_sub, hm_u⟩
      isplitl []; · iexact Haddr_s
      isplitl []; · iexact Hsha
      isplitl [Hshr_s]; · iexact Hshr_s
      iintro Hshr_s; icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool, _⟩
      iapply Hfin $$ Hpt Hv Hpool

theorem stmt_matchSum_left_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place}
    {v v' : LLBCSharp.Val} {τ₁ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : LLBCSharp.ReadPlace Ω .imm p v) (hleft : v.stripLoans = .left v' τ₁)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env s₀) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (LLBCSharp.ofSymbolicPlace p) s₀ s₁)) @ s ; E [{ Φ }] := by
  iintro Hst Hcont
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  rw [show (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_readPlace_focus_cps hsub hrd hall huniq henv) $$ Hst
  iintro %a _ Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
  icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hinv, #Hha, Hpt, Hclose⟩ |
    ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
  · rw [hleft] at hm; rcases hm with ⟨w_llbc, τ', hv₀, rfl, _, rfl, _⟩
    iapply (LLBC.Iris.twp_sum_tag_left hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply PL.Iris.twp_ite_false; iapply Hcont; iapply Hclose $$ Hpt
  · rw [hleft] at hm; rcases hm with ⟨w_llbc, τ', hv₀, rfl, _, rfl, _⟩
    iapply (LLBC.Iris.twp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply PL.Iris.twp_ite_false; iapply Hcont; iapply Hclose $$ Hshr

theorem stmt_matchSum_right_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place}
    {v v' : LLBCSharp.Val} {τ₀ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt} {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : LLBCSharp.ReadPlace Ω .imm p v) (hright : v.stripLoans = .right v' τ₀)
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
        WP (LLBC.Iris.toRuntimeStmt env s₁) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (LLBCSharp.ofSymbolicPlace p) s₀ s₁)) @ s ; E [{ Φ }] := by
  iintro Hst Hcont
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  rw [show (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_readPlace_focus_cps hsub hrd hall huniq henv) $$ Hst
  iintro %a _ Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
  icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hinv, #Hha, Hpt, Hclose⟩ |
    ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
  · rw [hright] at hm; rcases hm with ⟨w_llbc, τ', hv₀, rfl, _, rfl, _⟩
    iapply (LLBC.Iris.twp_sum_tag_right hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply (PL.Iris.twp_ite_true (n := 1) (by decide)); iapply Hcont; iapply Hclose $$ Hpt
  · rw [hright] at hm; rcases hm with ⟨w_llbc, τ', hv₀, rfl, _, rfl, _⟩
    iapply (LLBC.Iris.twp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply (PL.Iris.twp_ite_true (n := 1) (by decide)); iapply Hcont; iapply Hclose $$ Hshr

private theorem val_containsSym_of_stripLoans_sym {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} :
    ∀ (v : LLBCSharp.Val), v.stripLoans = .sym σ τ → v.containsSym σ = Bool.true
  | .loanShr _ w, h => by
    simp only [LLBCSharp.Val.stripLoans] at h
    simpa [LLBCSharp.Val.containsSym] using val_containsSym_of_stripLoans_sym w h
  | .sym σ' τ', h => by
    simp only [LLBCSharp.Val.stripLoans, LLBCSharp.Val.sym.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [LLBCSharp.Val.containsSym]
  | .lit _, h | .rawPtr _ _ _, h | .pair _ _, h | .left _ _, h | .right _ _, h | .bot _, h | .loanMut _ _, h
  | .borrowMut _ _, h | .borrowShr _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp [LLBCSharp.Val.stripLoans] at h

/-- Pure HLLC facts for a symbolic `matchSum` scrutinee read through `ReadRootFacts`. -/
private theorem matchSum_sym_translate {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    {p : LLBCSharp.Place} {v : LLBCSharp.Val} {σ : LLBCSharp.SymId} {τ : LLBCSharp.Ty} {hu : HLLC.Val}
    (hrd : LLBCSharp.ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ τ)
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

theorem stmt_matchSum_sym_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {p : LLBCSharp.Place} {v : LLBCSharp.Val}
    {σ σ₀ σ₁ : LLBCSharp.SymId} {τ₀ τ₁ : LLBCSharp.Ty} {s₀ s₁ : LLBC.Stmt}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hrd : LLBCSharp.ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (τ₀.sum τ₁))
    (hfr₀ : Ω.FreshSym σ₀) (hfr₁ : Ω.FreshSym σ₁)
    (hsym_ty : StateHasSymTy Ω σ (τ₀.sum τ₁))
    (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (henv : EnvMatchesBMap bMap env) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗
      (∀ (hv₀ : HLLC.Val),
        ⌜∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translatePlace Ω p).matchSum
                (LLBCSharp.symVar σ₀) e₀ (LLBCSharp.symVar σ₁) e₁).substMany ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (e₀.substMany (ρ.set (LLBCSharp.symVar σ₀) hv₀)) Ψ⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((LLBCSharp.Val.sym σ₀ τ₀).left τ₁))
          (ρ.set (LLBCSharp.symVar σ₀) hv₀) -∗
        WP (LLBC.Iris.toRuntimeStmt env s₀) @ s ; E [{ Φ }]) -∗
      (∀ (hv₁ : HLLC.Val),
        ⌜∀ (e₀ e₁ : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc (((LLBCSharp.translatePlace Ω p).matchSum
                (LLBCSharp.symVar σ₀) e₀ (LLBCSharp.symVar σ₁) e₁).substMany ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (e₁.substMany (ρ.set (LLBCSharp.symVar σ₁) hv₁)) Ψ⌝ -∗
        OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool qTargets ls_pool L_ext S_ext (Ω.substSym σ ((LLBCSharp.Val.sym σ₁ τ₁).right τ₀))
          (ρ.set (LLBCSharp.symVar σ₁) hv₁) -∗
        WP (LLBC.Iris.toRuntimeStmt env s₁) @ s ; E [{ Φ }]) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.matchSum (LLBCSharp.ofSymbolicPlace p) s₀ s₁)) @ s ; E [{ Φ }] := by
  have hnotfr : ¬ Ω.FreshSym σ := by
    cases hrd with | @mk h _ hl _ =>
    exact fun hfr => hfr (EnvState.containsSym_of_lookup hl (val_containsSym_of_stripLoans_sym v hsym))
  have hne₀ : σ ≠ σ₀ := fun heq => hnotfr (heq ▸ hfr₀)
  have hne₁ : σ ≠ σ₁ := fun heq => hnotfr (heq ▸ hfr₁)
  iintro Hst Hcont₀ Hcont₁
  rw [LLBC.Iris.toRuntimeStmt_matchSum]
  rw [show (((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1).ite
      (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)) =
      (PL.Iris.EctxItem.ite (LLBC.Iris.toRuntimeStmt env s₁) (LLBC.Iris.toRuntimeStmt env s₀)).fillItem
        ((LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  rw [show (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)).load 1 =
      (PL.Iris.EctxItem.load 1).fillItem (LLBC.Iris.toRuntimePlace env (LLBCSharp.ofSymbolicPlace p)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_readPlace_focus_cps hsub hrd hall huniq henv) $$ Hst
  iintro %a %hrf Hfoc; dsimp only [PL.Iris.EctxItem.fillItem]
  ihave Hleft : ∀ hv₀, ⌜ρ.lookup? (symVar σ) = some (.inl hv₀)⌝ -∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ WP (LLBC.Iris.toRuntimeStmt env s₀) @ s ; E [{ Φ }] $$ [Hcont₀]
  · iintro %hv₀ %hρσ Hst'
    ihave Hst_l := (OwnStateWith.substSym_sum_left hρσ hfr₀ hne₀ hsym_ty) $$ Hst'
    iapply Hcont₀ $$ %hv₀ [] Hst_l
    ipureintro; intro e₀ e₁ Ψ
    exact wp_substMany_matchSum_translatePlace_inl Ω p σ₀ σ₁ e₀ e₁
      (matchSum_sym_translate hrd hsym hall huniq hrf hρσ) Ψ
  ihave Hright : ∀ hv₁, ⌜ρ.lookup? (symVar σ) = some (.inr hv₁)⌝ -∗
      OwnStateWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext Ω ρ -∗ WP (LLBC.Iris.toRuntimeStmt env s₁) @ s ; E [{ Φ }] $$ [Hcont₁]
  · iintro %hv₁ %hρσ Hst'
    ihave Hst_r := (OwnStateWith.substSym_sum_right hρσ hfr₁ hne₁ hsym_ty) $$ Hst'
    iapply Hcont₁ $$ %hv₁ [] Hst_r
    ipureintro; intro e₀ e₁ Ψ
    exact wp_substMany_matchSum_translatePlace_inr Ω p σ₀ σ₁ e₀ e₁
      (matchSum_sym_translate hrd hsym hall huniq hrf hρσ) Ψ
  icases Hfoc with (⟨%loc, %dq, %v_loc, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Hinv, #Hha, Hpt, Hclose⟩ |
    ⟨%ℓ, %q, %a_r, %u_pl, %vh, %u_llbc, %hu, ⟨%hlu, %hns, %hm⟩, #Haddr, #Hsha, Hshr, Hclose⟩)
  all_goals
    rw [hsym] at hm; rcases hm with ⟨hρσ, hpt, _⟩
    rcases OwnPlainValTy.inv_sum hpt with
      ⟨u_llbc₀, τ₁_llbc, hv₀, rfl, rfl, _, _, _⟩ | ⟨u_llbc₁, τ₀_llbc, hv₁, rfl, rfl, _, _, _⟩
  · iapply (LLBC.Iris.twp_sum_tag_left hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply PL.Iris.twp_ite_false; iapply Hleft $$ %hv₀ %hρσ; iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.twp_sum_tag_right hsub hlu hns) $$ Hinv Hha Hpt
    iintro Hpt; iapply (PL.Iris.twp_ite_true (n := 1) (by decide)); iapply Hright $$ %hv₁ %hρσ
    iapply Hclose $$ Hpt
  · iapply (LLBC.Iris.twp_shr_sum_tag_left hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply PL.Iris.twp_ite_false; iapply Hleft $$ %hv₀ %hρσ; iapply Hclose $$ Hshr
  · iapply (LLBC.Iris.twp_shr_sum_tag_right hlu hns) $$ Haddr Hsha Hshr
    iintro Hshr; iapply (PL.Iris.twp_ite_true (n := 1) (by decide)); iapply Hright $$ %hv₁ %hρσ
    iapply Hclose $$ Hshr

end GeneralStmtSound

/-! ## Section 12: General `EvalRvalEnv` soundness (shared loans / shared & reserved borrows) -/

section GeneralEvalRval

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

/-- Continuation of the general `evalRval_sound`: after evaluating `rv` to `v` (from `Ω₀` to
    `(Ω₁, ρ₁)`), the loan map / shared context / fraction maps / pool may all be extended
    (fresh shared loans), the result value is owned with fractions `f_res`, and `f_res` is the
    held fraction of the intermediate state (`f_held = FracMap.empty` at entry). -/
def EvalRvalCont (E : CoPset) (prog_hllc : HLLC.Prog)
    (uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed) (bMap : LLBCSharp.Var → Option PL.BlockId)
    (qTargets : FracMap) (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (L : LLBCSharp.Loan → LLBC.Loan) (_S : ShrCtx)
    (Ω₀ Ω_tr : LLBCSharp.State) (ρ_tr : HLLCEnv) (rv : LLBCSharp.Rval) (v : LLBCSharp.Val)
    (Ω₁ : LLBCSharp.State) (ρ₁ : HLLCEnv) (Φ : PL.Iris.RtVal → IProp GF) : IProp GF :=
  iprop(∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (u_anon : LLBC.Unnamed)
      (v_llbc : LLBC.Val) (vs : PL.PLVal) (hv : HLLC.Val)
      (fracsEnv' loanFracsEnv' : LLBCSharp.Ident → FracMap)
      (fracsAbsReq' fracsAbsOut' : AbsId → FracMap) (f_pool' f_res : FracMap)
      (ls_pool' : List LLBCSharp.Loan),
    ⌜(∀ ℓ, Ω₀.containsLoan ℓ → L' ℓ = L ℓ) ∧
      v_llbc.sizeof = v.sizeof ∧ vs.length = v.sizeof ∧
      (∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog_hllc ((translateRval Ω_tr rv).substMany ρ_tr) Ψ =
          iprop(|={E}=> Ψ (.val hv)))⌝ -∗
    LLBC.Iris.HasValConcretizes v_llbc vs -∗
    (u_anon ↦anon v_llbc) -∗
    OwnValFrac L' S' ρ₁ f_res v v_llbc hv -∗
    OwnIntermWith E prog_hllc L' S' uMap bMap fracsEnv' loanFracsEnv' fracsAbsReq' fracsAbsOut'
      f_pool' f_res qTargets ls_pool' L_ext S_ext Ω₁ ρ₁ -∗
    Φ (.val vs))

/-- Move fractions `f_mv` from the pool to the held map, detaching their tokens. -/
theorem OwnIntermWith.pool_to_held {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_pool' f_mv f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hadd : f_pool = FracMap.add f_pool' f_mv)
    (hsome : ∀ ℓ, (f_pool' ℓ).isSome = (f_pool ℓ).isSome)
    (hpos : ∀ ℓ, optFracIsPos (f_pool ℓ) → optFracIsPos (f_pool' ℓ)) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
    shrTokBag L S f_mv ls_pool ∗
    OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' (FracMap.add f_held f_mv) qTargets ls_pool L_ext S_ext Ω ρ := by
  have hpp : ∀ X : FracMap, FracMap.add (FracMap.add f_held f_mv) (FracMap.add f_pool' X) =
      FracMap.add f_held (FracMap.add f_pool X) := by
    intro X; rw [hadd, FracMap.add_assoc f_held f_mv, FracMap.add_assoc f_pool' f_mv X,
      ← FracMap.add_assoc f_mv f_pool' X, FracMap.add_comm f_mv f_pool', FracMap.add_assoc f_pool' f_mv X]
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hres, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  rw [hadd]
  icases (shrTokBag_add L S f_pool' f_mv ls_pool).mp $$ Hpool with ⟨Hpool', Hmv⟩
  isplitl [Hmv]; · iexact Hmv
  isplitl []
  · ipureintro
    refine ⟨hno, hnd, hls,
      fun ℓ hs => hcov ℓ ((hsome ℓ).symm.trans hs),
      fun ℓ hc => hpos ℓ (hres ℓ hc),
      fun ℓ hc => by rw [hpp]; exact hshr_e ℓ hc,
      fun ℓ A hA hc => by rw [hpp]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ?_,
      fun ℓ hs => by rw [hpp] at hs; exact hS ℓ hs,
      hval, hagree, hLext, hSext⟩
    obtain ⟨hbor_or, hno_l, htot_q⟩ := hqt ℓ q hq
    refine ⟨hbor_or.imp_right fun hs => ?_, hno_l, by rw [hpp]; exact htot_q⟩
    obtain ⟨q₀, hq₀⟩ := Option.isSome_iff_exists.mp hs
    cases hfr : f_mv ℓ <;> simp [FracMap.add, hq₀, hfr, optQpAdd]
  iframe Hinv Henv Habs Hpool'

end GeneralEvalRval


/-! ## GeneralEvalRvalOps (merged from helper scratch file) -/

section GeneralEvalRvalOps

/-- Invariant transport across a first operand evaluation (with fixed `Ω_tr`, `ρ_tr`). -/
private theorem evalOp_step_inv_ro {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {o : LLBCSharp.Operand} {v : LLBCSharp.Val} {Ω_tr : LLBCSharp.State} {ρ_tr : HLLCEnv}
    (h₀ : LLBCSharp.EvalOpEnv m S₀ o v S₁)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω) (hwf : S₀.RhoWF)
    (hstep_tr : EnvStepRel Ω_tr S₀.Ω)
    (hfind_tr : ∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S₀.Ω.findSharedLoanVal? ℓ)
    (hprog_tr : ∀ x, ρ_tr.lookup? (progVar x) = S₀.ρ.lookup? (progVar x))
    (hsym_tr : ∀ σ, S₀.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ)) :
    S₁.Ω.AllUniqueAbs ∧ S₁.Ω.UniqueLoanShr ∧ S₁.Ω.LoanShrClean ∧
      State.SharedLoansBorrowsHaveLoan S₁.Ω ∧ S₁.RhoWF ∧ EnvStepRel Ω_tr S₁.Ω ∧
      (∀ ℓ, Ω_tr.findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ) ∧
      (∀ x, ρ_tr.lookup? (progVar x) = S₁.ρ.lookup? (progVar x)) ∧
      (∀ σ, S₁.Ω.containsSym σ → ρ_tr.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ)) := by
  have h₀_op := evalOpEnv_toEvalOp h₀
  have h₀_rel := EvalOpEnv.envStepRel_and_abs h₀
  have hall₁ : S₁.Ω.AllUniqueAbs := by unfold LLBCSharp.State.AllUniqueAbs; rw [h₀_rel.2]; exact hall
  obtain ⟨huniq₁, hclean₁, hf₀⟩ := h₀_op.preserves_loanShr hall huniq hclean
  refine ⟨hall₁, huniq₁, hclean₁,
    EvalOp.preserves_sharedLoansBorrowsHaveLoan h₀_op hall huniq hclean hshr_bor,
    EvalOpEnv.preserves_rhoWF h₀ hwf, EnvStepRel.trans hstep_tr h₀_rel.1,
    fun ℓ => (hfind_tr ℓ).trans (hf₀ ℓ).symm, fun x => ?_, fun σ hcon => ?_⟩
  · exact (hprog_tr x).trans (EvalOpEnv.lookup?_eq_of_ne_sym h₀ (fun σ => (symVar_ne_progVar σ x).symm)).symm
  · exact (hsym_tr σ (EvalOpEnv.containsSym_mono_rev h₀ hcon)).trans
      (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀ (EvalOpEnv.containsSym_mono_rev h₀ hcon)).symm

private theorem ownValFrac_lit_inv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv} {f : FracMap}
    {l : LLBCSharp.Lit} {v_llbc : LLBC.Val} {hv : HLLC.Val} :
    OwnValFrac (GF := GF) L S ρ f (.lit l) v_llbc hv ⊢
      ⌜v_llbc = .lit (toLLBCLit l) ∧ hv = .lit (toLLBCLit l) ∧ f = FracMap.empty⌝ := by
  unfold OwnValFrac; iintro ⟨%_, H⟩; dsimp only [OwnValLoanFrac]
  icases H with ⟨%h1, %h2, %h3, _⟩; ipureintro; exact ⟨h1, h2, h3⟩

private theorem evalRval_binOp_concrete_sound_ro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode}
    {S₀ S₁ S₂ : LLBCSharp.EnvState} {bop : LLBCSharp.BinOp} {o₀ o₁ : LLBCSharp.Operand}
    {n₀ n₁ : Int} {l_res : LLBCSharp.Lit} {vs_res : PL.PLVal}
    {fracsEnv : LLBCSharp.Ident → FracMap} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (h₀ : LLBCSharp.EvalOpEnv m S₀ o₀ (.int n₀) S₁)
    (h₁ : LLBCSharp.EvalOpEnv m S₁ o₁ (.int n₁) S₂)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω) (hwf : S₀.RhoWF)
    (henv : EnvMatchesBMap bMap env)
    (hlen_res : vs_res.length = (LLBCSharp.Val.lit l_res).sizeof)
    (hpl_res : PL.Iris.evalBinOp (PL.compileBinOp (LLBCSharp.translateBinOp bop)) n₀ n₁ = vs_res)
    (hhllc_res : HLLC.evalBinOp (LLBCSharp.translateBinOp bop) (.lit (.int n₀)) (.lit (.int n₁)) =
      some (.lit (toLLBCLit l_res)))
    (hconc_res : ⊢@{IProp GF} LLBC.Iris.HasValConcretizes (.lit (toLLBCLit l_res)) vs_res) :
    ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      EvalRvalCont E prog_hllc uMap bMap qTargets L_ext S_ext L S S₀.Ω S₀.Ω S₀.ρ (.binop bop o₀ o₁)
        (.lit l_res) S₂.Ω S₂.ρ Φ -∗
      WP (toRuntimeRval env (ofSymbolicRval (.binop bop o₀ o₁))) @ s; E [{ Φ }] := by
  unfold EvalRvalCont
  iintro Hst HΦ
  rw [show ofSymbolicRval (.binop bop o₀ o₁) =
    LLBC.Rval.binop (LLBCSharp.translateBinOp bop) (ofSymbolicOperand o₀) (ofSymbolicOperand o₁) from rfl]
  iapply Iris.twp.twp_fupd
  iapply twp_rval_binop_cps
  iapply (evalOp_sound hall huniq hsub h₀ hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst
  iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool₁ %f₀ %fracsEnv₁ ⟨_, _, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst₁
  icases ownValFrac_lit_inv $$ Hvf₀ with ⟨%hv₀_llbc, %hhv₀, %hf₀⟩
  subst hf₀; rw [show toLLBCLit (.int n₀) = .int n₀ from rfl] at hv₀_llbc hhv₀
  subst hv₀_llbc; subst hhv₀; dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
  iexists n₀; isplit; · ipureintro; rfl
  obtain ⟨hall₁, huniq₁, hclean₁, hshr_bor₁, hwf₁, hstep₁, hfind₁, hprog₁, hsym₁⟩ :=
    evalOp_step_inv_ro (ρ_tr := S₀.ρ) h₀ hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  iapply (evalOp_sound hall huniq hsub h₁ hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁
    hfind₁ hprog₁ hsym₁ henv) $$ Hst₁
  iintro %u₁ %v₁_llbc %vs₁ %hv₁ %f_pool₂ %f₁ %fracsEnv₂ ⟨_, _, _, %hev₁⟩ Hconc₁ _ Hvf₁ Hst₂
  icases ownValFrac_lit_inv $$ Hvf₁ with ⟨%hv₁_llbc, %hhv₁, %hf₁⟩
  subst hf₁; rw [show toLLBCLit (.int n₁) = .int n₁ from rfl] at hv₁_llbc hhv₁
  subst hv₁_llbc; subst hhv₁; dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₁ with %hvs₁; subst hvs₁
  iexists n₁; isplit; · ipureintro; rfl
  rw [hpl_res]
  simp only [FracMap.add_empty]
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst₂
  imod (llbcInv_alloc_anon_copy hsub (v := .lit (toLLBCLit l_res)) (by cases l_res <;> rfl) (.scalar _))
    $$ Hinv with ⟨%u_anon, Ha⟩
  imodintro
  iapply HΦ $$ %L %S %u_anon %(.lit (toLLBCLit l_res)) %vs_res %(.lit (toLLBCLit l_res)) %fracsEnv₂ %loanFracsEnv
    %fracsAbsReq %fracsAbsOut %f_pool₂ %FracMap.empty %ls_pool [] [] Ha [] Hst₂
  · ipureintro
    exact ⟨fun _ _ => rfl, rfl, hlen_res, fun Ψ => wp_substMany_translateRval_binop hev₀ hev₁ hhllc_res Ψ⟩
  · iapply hconc_res
  · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem evalRval_binOpSym_sound_ro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
    {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode}
    {S₀ S₁ S₂ : LLBCSharp.EnvState} {bop : LLBCSharp.BinOp} {o₀ o₁ : LLBCSharp.Operand}
    {v₀ v₁ : LLBCSharp.Val} {σ' : LLBCSharp.SymId} {τ_res : LLBCSharp.Ty}
    {hv₀? hv₁? : Option HLLC.Val}
    {mkLit : Int → Int → LLBCSharp.Lit} {vs_res : Int → Int → PL.PLVal}
    {fracsEnv : LLBCSharp.Ident → FracMap} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (h₀ : LLBCSharp.EvalOpEnv m S₀ o₀ v₀ S₁) (h₁ : LLBCSharp.EvalOpEnv m S₁ o₁ v₁ S₂)
    (hi₀ : v₀.isIntOrSymInt = true) (hi₁ : v₁.isIntOrSymInt = true)
    (hfr : S₂.FreshSym σ')
    (hev₀ : LLBCSharp.EvalVal S₁.Ω S₁.ρ v₀ hv₀?) (hev₁ : LLBCSharp.EvalVal S₂.Ω S₂.ρ v₁ hv₁?)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω) (hwf : S₀.RhoWF)
    (henv : EnvMatchesBMap bMap env)
    (hsz_lit : ∀ n₀ n₁, (LLBC.Val.lit (toLLBCLit (mkLit n₀ n₁))).sizeof = (LLBCSharp.Val.sym σ' τ_res).sizeof)
    (hlen_res : ∀ n₀ n₁, (vs_res n₀ n₁).length = (LLBCSharp.Val.sym σ' τ_res).sizeof)
    (hpl : ∀ n₀ n₁, PL.Iris.evalBinOp (PL.compileBinOp (LLBCSharp.translateBinOp bop)) n₀ n₁ = vs_res n₀ n₁)
    (hhllc : ∀ n₀ n₁, HLLC.evalBinOp (LLBCSharp.translateBinOp bop) (.lit (.int n₀)) (.lit (.int n₁)) =
      some (.lit (toLLBCLit (mkLit n₀ n₁))))
    (hplain : ∀ n₀ n₁, OwnPlainValTy τ_res (.lit (toLLBCLit (mkLit n₀ n₁))) (.lit (toLLBCLit (mkLit n₀ n₁))))
    (hconc : ∀ n₀ n₁, ⊢@{IProp GF} LLBC.Iris.HasValConcretizes (.lit (toLLBCLit (mkLit n₀ n₁))) (vs_res n₀ n₁))
    {ρ_out : HLLCEnv}
    (hρ_out : ∀ n₀ n₁, hv₀? = some (.lit (.int n₀)) → hv₁? = some (.lit (.int n₁)) →
      ρ_out = S₂.ρ.set (LLBCSharp.symVar σ') (.lit (toLLBCLit (mkLit n₀ n₁)))) :
    ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      EvalRvalCont E prog_hllc uMap bMap qTargets L_ext S_ext L S S₀.Ω S₀.Ω S₀.ρ (.binop bop o₀ o₁)
        (.sym σ' τ_res) S₂.Ω ρ_out Φ -∗
      WP (toRuntimeRval env (ofSymbolicRval (.binop bop o₀ o₁))) @ s; E [{ Φ }] := by
  unfold EvalRvalCont
  iintro Hst HΦ
  rw [show ofSymbolicRval (.binop bop o₀ o₁) =
    LLBC.Rval.binop (LLBCSharp.translateBinOp bop) (ofSymbolicOperand o₀) (ofSymbolicOperand o₁) from rfl]
  iapply Iris.twp.twp_fupd
  iapply twp_rval_binop_cps
  iapply (evalOp_sound hall huniq hsub h₀ hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst
  iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool₁ %f₀ %fracsEnv₁ ⟨_, _, _, %hev₀_hllc⟩ Hconc₀ _ Hvf₀ Hst₁
  icases ownValFrac_isIntOrSymInt hi₀ $$ Hvf₀ with ⟨%hf₀, ⟨%n₀, %hv₀l, %hhv₀⟩, %h_ev₀⟩
  subst hf₀; subst hv₀l; subst hhv₀
  dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
  iexists n₀; isplit; · ipureintro; rfl
  obtain ⟨hall₁, huniq₁, hclean₁, hshr_bor₁, hwf₁, hstep₁, hfind₁, hprog₁, hsym₁⟩ :=
    evalOp_step_inv_ro (ρ_tr := S₀.ρ) h₀ hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  iapply (evalOp_sound hall huniq hsub h₁ hall₁ huniq₁ hclean₁ hshr_bor₁ hwf₁ hstep₁
    hfind₁ hprog₁ hsym₁ henv) $$ Hst₁
  iintro %u₁ %v₁_llbc %vs₁ %hv₁ %f_pool₂ %f₁ %fracsEnv₂ ⟨_, _, _, %hev₁_hllc⟩ Hconc₁ _ Hvf₁ Hst₂
  icases ownValFrac_isIntOrSymInt hi₁ $$ Hvf₁ with ⟨%hf₁, ⟨%n₁, %hv₁l, %hhv₁⟩, %h_ev₁⟩
  subst hf₁; subst hv₁l; subst hhv₁
  dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₁ with %hvs₁; subst hvs₁
  iexists n₁; isplit; · ipureintro; rfl
  rw [hpl n₀ n₁]
  obtain rfl := hρ_out n₀ n₁ (h_ev₀ hev₀) (h_ev₁ hev₁)
  simp only [FracMap.add_empty]
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hst₂
  imod (llbcInv_alloc_anon_copy hsub (v := .lit (toLLBCLit (mkLit n₀ n₁)))
    (by cases mkLit n₀ n₁ <;> rfl) (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
  ihave Hst₂' := OwnIntermWith.set_fresh_symVar (.lit (toLLBCLit (mkLit n₀ n₁))) hfr $$ Hst₂
  imodintro
  iapply HΦ $$ %L %S %u_anon %(.lit (toLLBCLit (mkLit n₀ n₁))) %(vs_res n₀ n₁)
    %(.lit (toLLBCLit (mkLit n₀ n₁))) %fracsEnv₂ %loanFracsEnv %fracsAbsReq %fracsAbsOut %f_pool₂
    %FracMap.empty %ls_pool [] [] Ha [] Hst₂'
  · ipureintro
    exact ⟨fun _ _ => rfl, hsz_lit n₀ n₁, hlen_res n₀ n₁,
      fun Ψ => wp_substMany_translateRval_binop hev₀_hllc hev₁_hllc (hhllc n₀ n₁) Ψ⟩
  · iapply (hconc n₀ n₁)
  · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro
    refine ⟨?_, hplain n₀ n₁, hsz_lit n₀ n₁, rfl, rfl⟩
    rw [LLBCSharp.HLLCEnv.lookup?_set]; simp

theorem evalRval_ops_sound {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]
  {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog} {env : PL.Iris.VarEnv}
  {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {uMap} {bMap}
  {loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
  {qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
  {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx} {m : LLBCSharp.SymMode}
  {S₀ S₁ : LLBCSharp.EnvState} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
  {fracsEnv : LLBCSharp.Ident → FracMap} {f_pool : FracMap} {Φ : PL.Iris.RtVal → IProp GF}
  (hsub : ↑LLBC.Iris.llbcN ⊆ E) (heval : LLBCSharp.EvalRvalEnv m S₀ rv v S₁)
  (hnot : ∀ p, rv ≠ .sharedBorrow p ∧ rv ≠ .reservedBorrow p)
  (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
  (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω) (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env)
  (hq_bor : ∀ ℓ q, qTargets ℓ = some q → S₀.Ω.containsBorrowShrRes ℓ)
  (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₀.Ω.containsLoan ℓ) :
  ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
    EvalRvalCont E prog_hllc uMap bMap qTargets L_ext S_ext L S S₀.Ω S₀.Ω S₀.ρ rv v S₁.Ω S₁.ρ Φ -∗
    WP (toRuntimeRval env (ofSymbolicRval rv)) @ s; E [{ Φ }] := by
  cases heval with
  | sharedBorrow => exact ((hnot _).1 rfl).elim
  | reservedBorrow => exact ((hnot _).2 rfl).elim
  | op h =>
    unfold EvalRvalCont
    iintro Hst HΦ
    rw [show ofSymbolicRval (.op _) = LLBC.Rval.op (ofSymbolicOperand _) from rfl]
    iapply twp_rval_op_cps
    iapply (evalOp_sound hall huniq hsub h hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst
    iintro %u_anon %v_llbc %vs %hv %f_pool' %f_res %fracsEnv' ⟨%hsz, %hlen, _, %hev⟩ Hconc Ha Hvf Hst'
    simp only [FracMap.empty_add]
    iapply HΦ $$ %L %S %u_anon %v_llbc %vs %hv %fracsEnv' %loanFracsEnv %fracsAbsReq %fracsAbsOut
      %f_pool' %f_res %ls_pool [] Hconc Ha Hvf Hst'
    ipureintro
    exact ⟨fun _ _ => rfl, hsz, hlen, fun Ψ => by dsimp only [HLLC.Iris.wpM]; rw [wp_substMany_translateRval_op]; exact hev Ψ⟩
  | mutBorrow hr hl hc hfr hu hsz heq_ty =>
    have hns : EvalRvalEnvNoShr m S₀ (.mutBorrow _) _ _ := .mutBorrow hr hl hc hfr hu hsz heq_ty
    unfold EvalRvalCont
    iintro Hst HΦ
    iapply (evalRvalNoShr_sound (Ω_tr := S₀.Ω) (ρ_tr := S₀.ρ) hsub hns hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ _ => rfl) henv hq_bor hL_ext_dom) $$ Hst
    iintro %L' %u_anon %v_llbc %vs %hv %f_res %fracsEnv' ⟨%hL', %hsz', %hlen, %hev⟩ Hconc Ha Hvf Hst'
    simp only [FracMap.empty_add]
    iapply HΦ $$ %L' %S %u_anon %v_llbc %vs %hv %fracsEnv' %loanFracsEnv %fracsAbsReq %fracsAbsOut
      %f_pool %f_res %ls_pool [] Hconc Ha Hvf Hst'
    ipureintro; exact ⟨hL', hsz', hlen, hev⟩
  | unOpNeg h =>
    rename_i o n
    unfold EvalRvalCont
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .neg _) = LLBC.Rval.unop .neg (ofSymbolicOperand _) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOp_sound hall huniq hsub h hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool' %f_res %fracsEnv' ⟨_, _, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    icases ownValFrac_lit_inv $$ Hvf₀ with ⟨%hv_llbc, %hhv, %hf_res⟩
    subst hf_res
    rw [show toLLBCLit (.int n) = .int n from rfl] at hv_llbc hhv
    subst hv_llbc; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]
    icases Hconc₀ with %hvs₀; subst hvs₀
    iexists n; isplit; · ipureintro; rfl
    rw [evalUnOp_neg]
    simp only [FracMap.add_empty]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.int (-n))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    imodintro
    iapply HΦ $$ %L %S %u_anon %(.lit (.int (-n))) %(PL.PLVal.int (-n)) %(.lit (.int (-n))) %fracsEnv' %loanFracsEnv
      %fracsAbsReq %fracsAbsOut %f_pool' %FracMap.empty %ls_pool [] [] Ha [] Hst'
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | unOpNot h =>
    rename_i o b
    unfold EvalRvalCont
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .not _) = LLBC.Rval.unop .not (ofSymbolicOperand _) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOp_sound hall huniq hsub h hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool' %f_res %fracsEnv' ⟨_, _, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    icases ownValFrac_lit_inv $$ Hvf₀ with ⟨%hv_llbc, %hhv, %hf_res⟩
    subst hf_res
    rw [show toLLBCLit (.bool b) = .bool b from rfl] at hv_llbc hhv
    subst hv_llbc; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]
    icases Hconc₀ with %hvs₀; subst hvs₀
    iexists (if b then 1 else 0); isplit; · ipureintro; rfl
    rw [evalUnOp_not]
    simp only [FracMap.add_empty]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.bool (!b))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    imodintro
    iapply HΦ $$ %L %S %u_anon %(.lit (.bool (!b))) %(PL.PLVal.int (if (!b) = true then 1 else 0))
      %(.lit (.bool (!b))) %fracsEnv' %loanFracsEnv %fracsAbsReq %fracsAbsOut %f_pool' %FracMap.empty
      %ls_pool [] [] Ha [] Hst'
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  | binOpAdd h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound_ro hsub h₀ h₁ hall huniq hclean hshr_bor hwf henv
      (l_res := .int (n₀ + n₁)) (vs_res := PL.PLVal.int (n₀ + n₁))
      rfl (evalBinOp_add n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpSub h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound_ro hsub h₀ h₁ hall huniq hclean hshr_bor hwf henv
      (l_res := .int (n₀ - n₁)) (vs_res := PL.PLVal.int (n₀ - n₁))
      rfl (evalBinOp_sub n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpMul h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound_ro hsub h₀ h₁ hall huniq hclean hshr_bor hwf henv
      (l_res := .int (n₀ * n₁)) (vs_res := PL.PLVal.int (n₀ * n₁))
      rfl (evalBinOp_mul n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpLe h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound_ro hsub h₀ h₁ hall huniq hclean hshr_bor hwf henv
      (l_res := .bool (decide (n₀ ≤ n₁))) (vs_res := PL.PLVal.int (if decide (n₀ ≤ n₁) = true then 1 else 0))
      rfl (evalBinOp_le n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | binOpEq h₀ h₁ =>
    rename_i n₀ n₁
    exact evalRval_binOp_concrete_sound_ro hsub h₀ h₁ hall huniq hclean hshr_bor hwf henv
      (l_res := .bool (decide (n₀ = n₁))) (vs_res := PL.PLVal.int (if decide (n₀ = n₁) = true then 1 else 0))
      rfl (evalBinOp_eq n₀ n₁) rfl (by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
  | unOpNegSym hm h hfr =>
    rename_i S' o σ σ'
    dsimp only [LLBCSharp.EnvState.stepTo]
    unfold EvalRvalCont
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .neg o) = LLBC.Rval.unop .neg (ofSymbolicOperand o) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOp_sound hall huniq hsub h hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool' %f_res %fracsEnv' ⟨_, _, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    icases ownValFrac_isIntOrSymInt rfl $$ Hvf₀ with ⟨%hf_res, ⟨%n, %hvl, %hhv⟩, %h_ev⟩
    subst hf_res; subst hvl; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
    iexists n; isplit; · ipureintro; rfl
    rw [evalUnOp_neg]
    have hρσ : S'.ρ.lookup? (symVar σ) = some (.lit (.int n)) :=
      h_ev (LLBCSharp.EvalVal.sym (Ω := S'.Ω) (ρ := S'.ρ) σ .int)
    rw [hρσ]
    dsimp only [HLLC.evalUnOp, Option.getD]
    simp only [FracMap.add_empty]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.int (-n))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    ihave Hst'' := OwnIntermWith.set_fresh_symVar (.lit (.int (-n))) hfr $$ Hst'
    imodintro
    iapply HΦ $$ %L %S %u_anon %(.lit (.int (-n))) %(PL.PLVal.int (-n)) %(.lit (.int (-n))) %fracsEnv' %loanFracsEnv
      %fracsAbsReq %fracsAbsOut %f_pool' %FracMap.empty %ls_pool [] [] Ha [] Hst''
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro
      refine ⟨?_, OwnPlainValTy.int (-n), rfl, rfl, rfl⟩
      rw [LLBCSharp.HLLCEnv.lookup?_set]; simp
  | unOpNotSym hm h hfr =>
    rename_i S' o σ σ'
    dsimp only [LLBCSharp.EnvState.stepTo]
    unfold EvalRvalCont
    iintro Hst HΦ
    rw [show ofSymbolicRval (.unop .not o) = LLBC.Rval.unop .not (ofSymbolicOperand o) from rfl]
    iapply Iris.twp.twp_fupd
    iapply twp_rval_unop_cps
    iapply (evalOp_sound hall huniq hsub h hall huniq hclean hshr_bor hwf (EnvStepRel.refl _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) henv) $$ Hst
    iintro %u₀ %v₀_llbc %vs₀ %hv₀ %f_pool' %f_res %fracsEnv' ⟨_, _, _, %hev₀⟩ Hconc₀ _ Hvf₀ Hst'
    icases ownValFrac_sym_bool $$ Hvf₀ with ⟨%hf_res, ⟨%b, %hvl, %hhv⟩, %hρσ⟩
    subst hf_res; subst hvl; subst hhv
    dsimp only [LLBC.Iris.HasValConcretizes]; icases Hconc₀ with %hvs₀; subst hvs₀
    iexists (if b then 1 else 0); isplit; · ipureintro; rfl
    rw [evalUnOp_not, hρσ]
    dsimp only [HLLC.evalUnOp, Option.getD]
    simp only [FracMap.add_empty]
    ihave #Hinv := OwnIntermWith.llbcInv $$ Hst'
    imod (llbcInv_alloc_anon_copy hsub (v := .lit (.bool (!b))) rfl (.scalar _)) $$ Hinv with ⟨%u_anon, Ha⟩
    ihave Hst'' := OwnIntermWith.set_fresh_symVar (.lit (.bool (!b))) hfr $$ Hst'
    imodintro
    iapply HΦ $$ %L %S %u_anon %(.lit (.bool (!b))) %(PL.PLVal.int (if (!b) = true then 1 else 0))
      %(.lit (.bool (!b))) %fracsEnv' %loanFracsEnv %fracsAbsReq %fracsAbsOut %f_pool' %FracMap.empty
      %ls_pool [] [] Ha [] Hst''
    · ipureintro; exact ⟨fun _ _ => rfl, rfl, rfl, fun Ψ => wp_substMany_translateRval_unop hev₀ rfl Ψ⟩
    · dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl
    · unfold OwnValFrac; iexists FracMap.empty; dsimp only [OwnValLoanFrac]; ipureintro
      refine ⟨?_, OwnPlainValTy.bool (!b), rfl, rfl, rfl⟩
      rw [LLBCSharp.HLLCEnv.lookup?_set]; simp
  | binOpArithSym _ hb h₀ h₁ hi₀ hi₁ _ hfr hev₀ hev₁ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    rcases hb with rfl | rfl | rfl
    · exact evalRval_binOpSym_sound_ro (bop := .add) hsub h₀ h₁ hi₀ hi₁ hfr hev₀ hev₁
        hall huniq hclean hshr_bor hwf henv (mkLit := fun n₀ n₁ => .int (n₀ + n₁))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (n₀ + n₁)) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun n₀ n₁ => evalBinOp_add n₀ n₁) (fun _ _ => rfl) (fun _ _ => .int _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
        (fun _ _ h0 h1 => by subst h0; subst h1; rfl)
    · exact evalRval_binOpSym_sound_ro (bop := .sub) hsub h₀ h₁ hi₀ hi₁ hfr hev₀ hev₁
        hall huniq hclean hshr_bor hwf henv (mkLit := fun n₀ n₁ => .int (n₀ - n₁))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (n₀ - n₁)) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun n₀ n₁ => evalBinOp_sub n₀ n₁) (fun _ _ => rfl) (fun _ _ => .int _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
        (fun _ _ h0 h1 => by subst h0; subst h1; rfl)
    · exact evalRval_binOpSym_sound_ro (bop := .mul) hsub h₀ h₁ hi₀ hi₁ hfr hev₀ hev₁
        hall huniq hclean hshr_bor hwf henv (mkLit := fun n₀ n₁ => .int (n₀ * n₁))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (n₀ * n₁)) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun n₀ n₁ => evalBinOp_mul n₀ n₁) (fun _ _ => rfl) (fun _ _ => .int _)
        (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
        (fun _ _ h0 h1 => by subst h0; subst h1; rfl)
  | binOpCmpSym _ hb h₀ h₁ hi₀ hi₁ _ hfr hev₀ hev₁ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    rcases hb with rfl | rfl
    · exact evalRval_binOpSym_sound_ro (bop := .le) hsub h₀ h₁ hi₀ hi₁ hfr hev₀ hev₁
        hall huniq hclean hshr_bor hwf henv (mkLit := fun n₀ n₁ => .bool (decide (n₀ ≤ n₁)))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (if decide (n₀ ≤ n₁) = true then 1 else 0))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun n₀ n₁ => evalBinOp_le n₀ n₁) (fun _ _ => rfl)
        (fun _ _ => .bool _) (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
        (fun _ _ h0 h1 => by subst h0; subst h1; rfl)
    · exact evalRval_binOpSym_sound_ro (bop := .eq) hsub h₀ h₁ hi₀ hi₁ hfr hev₀ hev₁
        hall huniq hclean hshr_bor hwf henv (mkLit := fun n₀ n₁ => .bool (decide (n₀ = n₁)))
        (vs_res := fun n₀ n₁ => PL.PLVal.int (if decide (n₀ = n₁) = true then 1 else 0))
        (fun _ _ => rfl) (fun _ _ => rfl) (fun n₀ n₁ => evalBinOp_eq n₀ n₁) (fun _ _ => rfl)
        (fun _ _ => .bool _) (fun _ _ => by dsimp only [LLBC.Iris.HasValConcretizes]; ipureintro; rfl)
        (fun _ _ h0 h1 => by subst h0; subst h1; rfl)

end GeneralEvalRvalOps

/-! ## Section 12b: Shared / reserved borrows -/

section GeneralShrBorrow

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

theorem OwnIntermWith.pool_facts {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
    ⌜ls_pool.Nodup ∧ (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
      (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
      (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
        ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S ρ v_shr u_pl hv_s)⌝ ∗
    OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hcov, %hres, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩, Hrest⟩
  isplitl []
  · ipureintro
    exact ⟨hls, hcov, hres, fun ℓ v_shr hf =>
      let ⟨u_pl, hv_s, hSℓ, _, hm⟩ := hval ℓ v_shr hf; ⟨u_pl, hv_s, hSℓ, hm⟩⟩
  isplitl []
  · ipureintro; exact ⟨hno, hnd, hls, hcov, hres, hshr_e, hshr_a, hqt, hS, hval, hagree, hLext, hSext⟩
  iexact Hrest

/-- Common finish for all shared/reserved-borrow REUSE cases (state unchanged): split half of
    the pool fraction of `ℓ` into the result value. -/
theorem evalRval_shrBorrow_reuse_finish {E : CoPset} {prog_hllc : HLLC.Prog}
    {L₀ L : LLBCSharp.Loan → LLBC.Loan} {S₀ S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_tr Ω : LLBCSharp.State} {ρ_tr ρ : HLLCEnv} {rv : LLBCSharp.Rval}
    {ℓ : LLBCSharp.Loan} {τ : LLBCSharp.Ty} {isRes : Bool} {u_pl : LLBC.Val} {hu : HLLC.Val}
    {a : PL.Addr} {u_anon : LLBC.Unnamed} {Φ : PL.Iris.RtVal → IProp GF}
    (hcl : Ω.containsLoanShr ℓ) (hS : S ℓ = some (u_pl, hu))
    (hwp : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((translateRval Ω_tr rv).substMany ρ_tr) Ψ = iprop(|={E}=> Ψ (.val hu)))
    (hL' : ∀ ℓ', Ω₀.containsLoan ℓ' → L ℓ' = L₀ ℓ' := by intros; rfl) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ -∗
    (u_anon ↦anon LLBC.Iris.borrowShrResVal isRes (L ℓ)) -∗
    LLBC.Iris.HasValConcretizes (LLBC.Iris.borrowShrResVal isRes (L ℓ)) [.ptr a] -∗
    EvalRvalCont E prog_hllc uMap bMap qTargets L_ext S_ext L₀ S₀ Ω₀ Ω_tr ρ_tr rv
      (if isRes then .borrowRes ℓ τ else .borrowShr ℓ τ) Ω ρ Φ -∗
    Φ (.val [.ptr a]) := by
  iintro Hst Hanon #Hvc HΦ
  icases OwnIntermWith.pool_facts $$ Hst with ⟨⟨%hls, %hcov, %hres, _⟩, Hst⟩
  obtain ⟨q, hq⟩ := optFracIsPos_iff.mp (hres ℓ hcl)
  let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then some q.half.toShrFrac else f_pool ℓ'
  have hadd : f_pool = FracMap.add f_pool' (FracMap.single ℓ q.half.toShrFrac) := by
    funext ℓ'
    by_cases h : ℓ' = ℓ
    · subst h; simp [FracMap.add, FracMap.single, f_pool', hq, optQpAdd]
    · simp [f_pool', h, optQpAdd_none_right]
  have hsome : ∀ ℓ', (f_pool' ℓ').isSome = (f_pool ℓ').isSome := fun ℓ' => by
    by_cases h : ℓ' = ℓ
    · subst h; simp [f_pool', hq]
    · simp [f_pool', h]
  have hpos : ∀ ℓ', optFracIsPos (f_pool ℓ') → optFracIsPos (f_pool' ℓ') := fun ℓ' hp => by
    by_cases h : ℓ' = ℓ
    · subst h; simp only [f_pool', beq_self_eq_true, ↓reduceIte]; exact optFracIsPos_some_toShrFrac q.half
    · simp only [f_pool', beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; exact hp
  icases OwnIntermWith.pool_to_held hadd hsome hpos $$ Hst with ⟨Hmv, Hst⟩
  icases (shrTokBag_single (hcov ℓ (by simp [hq])) hls).mp $$ Hmv with Htok
  dsimp only [optShrTok]
  icases Htok with ⟨%a_pl, %u_pl', %hv_s', %hS', Hshr, #Haddr⟩
  rw [hS] at hS'; cases hS'
  rw [FracMap.empty_add]
  ihave Hvf : OwnValFrac L S ρ (FracMap.single ℓ q.half.toShrFrac) (if isRes then .borrowRes ℓ τ else .borrowShr ℓ τ)
      (LLBC.Iris.borrowShrResVal isRes (L ℓ)) hu $$ [Hshr]
  · cases isRes
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold OwnValFrac; iexists FracMap.empty
      dsimp only [OwnValLoanFrac, LLBC.Iris.borrowShrResVal]
      iexists q.half, a_pl, u_pl, hu
      isplitl []; · ipureintro; exact ⟨rfl, hS, rfl, rfl, rfl⟩
      iframe Hshr Haddr
  unfold EvalRvalCont
  iapply HΦ $$ %L %S %u_anon %(LLBC.Iris.borrowShrResVal isRes (L ℓ)) %([PL.Cell.ptr a] : PL.PLVal) %hu
    %fracsEnv %loanFracsEnv %fracsAbsReq %fracsAbsOut %f_pool' %(FracMap.single ℓ q.half.toShrFrac) %ls_pool [] Hvc Hanon Hvf Hst
  ipureintro
  exact ⟨hL', by cases isRes <;> rfl, by cases isRes <;> rfl, hwp⟩

private theorem canTakeImmBor_stripLoans :
    ∀ {v : LLBCSharp.Val}, v.canTakeImmBor = Bool.true →
      v.stripLoans.isBot = Bool.false ∧ ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ
  | .loanShr _ w, h => by
    simp only [LLBCSharp.Val.canTakeImmBor] at h
    simpa [LLBCSharp.Val.stripLoans] using canTakeImmBor_stripLoans (v := w) h
  | .bot _, h | .loanMut _ _, h | .borrowRes _ _, h | .ignored _, h => by
    simp [LLBCSharp.Val.canTakeImmBor] at h
  | .lit _, _ | .rawPtr _ _ _, _ | .borrowShr _ _, _ | .sym _ _, _ | .left _ _, _ | .right _ _, _
  | .borrowMut _ _, _ | .pair _ _, _ => by
    simp [LLBCSharp.Val.stripLoans, LLBCSharp.Val.isBot]

private theorem toRuntimeRval_shrRes (env : PL.Iris.VarEnv) (p : LLBCSharp.Place) (isRes : Bool) :
    LLBC.Iris.toRuntimeRval env
        (ofSymbolicRval (if isRes then .reservedBorrow p else .sharedBorrow p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).proj 0 := by
  cases isRes
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show ofSymbolicRval (.sharedBorrow p) = LLBC.Rval.sharedBorrow (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeRval_sharedBorrow]
  · simp only [↓reduceIte]
    rw [show ofSymbolicRval (.reservedBorrow p) = LLBC.Rval.reservedBorrow (ofSymbolicPlace p) from rfl,
      LLBC.Iris.toRuntimeRval_reservedBorrow]

theorem ValMatchesLLBC.hllc_unique_of_canTakeImmBor {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : HLLCEnv} :
    ∀ {v : LLBCSharp.Val} {u₁ u₂ : LLBC.Val} {h₁ h₂ : HLLC.Val},
      v.canTakeImmBor = Bool.true → ValMatchesLLBC L S ρ v u₁ h₁ → ValMatchesLLBC L S ρ v u₂ h₂ → h₁ = h₂
  | .lit _, _, _, _, _, _, hm₁, hm₂ | .rawPtr _ _ _, _, _, _, _, _, hm₁, hm₂ => hm₁.2.trans hm₂.2.symm
  | .sym _ _, _, _, _, _, _, hm₁, hm₂ => Option.some.inj (hm₁.1.symm.trans hm₂.1)
  | .borrowShr _ _, _, _, _, _, _, ⟨_, _, hS₁⟩, ⟨_, _, hS₂⟩ => by
    rw [hS₁] at hS₂; cases hS₂; rfl
  | .pair v₀ v₁, _, _, _, _, hc, ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩, ⟨_, _, _, _, _, rfl, hm₀', hm₁'⟩ => by
    simp only [LLBCSharp.Val.canTakeImmBor, Bool.and_eq_true] at hc
    rw [ValMatchesLLBC.hllc_unique_of_canTakeImmBor hc.1 hm₀ hm₀',
      ValMatchesLLBC.hllc_unique_of_canTakeImmBor hc.2 hm₁ hm₁']
  | .left _ _, _, _, _, _, hc, ⟨_, _, _, _, _, rfl, hm⟩, ⟨_, _, _, _, _, rfl, hm'⟩ => by
    simp only [LLBCSharp.Val.canTakeImmBor] at hc
    rw [ValMatchesLLBC.hllc_unique_of_canTakeImmBor hc hm hm']
  | .right _ _, _, _, _, _, hc, ⟨_, _, _, _, _, rfl, hm⟩, ⟨_, _, _, _, _, rfl, hm'⟩ => by
    simp only [LLBCSharp.Val.canTakeImmBor] at hc
    rw [ValMatchesLLBC.hllc_unique_of_canTakeImmBor hc hm hm']
  | .borrowMut _ _, _, _, _, _, hc, ⟨_, _, hm⟩, ⟨_, _, hm'⟩ => by
    simp only [LLBCSharp.Val.canTakeImmBor] at hc
    exact ValMatchesLLBC.hllc_unique_of_canTakeImmBor hc hm hm'
  | .loanShr _ _, _, _, _, _, hc, ⟨_, hm⟩, ⟨_, hm'⟩ => by
    simp only [LLBCSharp.Val.canTakeImmBor] at hc
    exact ValMatchesLLBC.hllc_unique_of_canTakeImmBor hc hm hm'
  | .bot _, _, _, _, _, hc, _, _ | .loanMut _ _, _, _, _, _, hc, _, _
  | .borrowRes _ _, _, _, _, _, hc, _, _ | .ignored _, _, _, _, _, hc, _, _ => by
    simp [LLBCSharp.Val.canTakeImmBor] at hc

theorem val_findSharedLoan?_lookup_none {ℓ : LLBCSharp.Loan} {vh : LLBCSharp.ValHole}
    {v p : LLBCSharp.Val} (hl : v.lookup vh = some p) (hn : v.findSharedLoan? ℓ = none) :
    p.findSharedLoan? ℓ = none := by
  rw [LLBCSharp.Val.findSharedLoan?_eq_none_iff] at hn ⊢
  have := val_countLoanShr_le_of_lookup (ℓ := ℓ) hl; omega

theorem val_findSharedLoan?_update_fresh {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      vh.insideSharedValue = false → v.lookup vh = some u → v.update vh w = some v' →
      v.findSharedLoan? ℓ = none → v'.findSharedLoan? ℓ = w.findSharedLoan? ℓ
  | .here, v, u, w, v', _, hl, hupd, _ => by
    simp only [LLBCSharp.Val.update, Option.some.injEq] at hupd; subst hupd; rfl
  | .step vh δ, v, u, w, v', hnotShr, hl, hupd, hn => by
    have hnotShr₀ : vh.insideSharedValue = false := by
      cases δ <;> simp only [LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared,
        Bool.true_or, Bool.false_or] at hnotShr ⊢
      all_goals first | exact hnotShr | cases hnotShr
    cases δ
    case loanShr =>
      simp only [LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared, Bool.true_or] at hnotShr
      cases hnotShr
    all_goals
      simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd
        have hp := val_findSharedLoan?_lookup_none hm hn
        cases p <;> try cases hl
        dsimp only at hupd
        rw [val_findSharedLoan?_update_fresh hnotShr₀ hm hupd hn]
        rw [LLBCSharp.Val.findSharedLoan?_eq_none_iff] at hp
        simp only [LLBCSharp.Val.countLoanShr] at hp
        simp only [LLBCSharp.Val.findSharedLoan?] <;> first
          | rfl
          | (rename_i b; rw [LLBCSharp.Val.findSharedLoan?_eq_none_iff.mpr (show b.countLoanShr ℓ = 0 by omega)]
             cases LLBCSharp.Val.findSharedLoan? ℓ w <;> rfl)
          | (rename_i a; rw [LLBCSharp.Val.findSharedLoan?_eq_none_iff.mpr (show a.countLoanShr ℓ = 0 by omega)]
             rfl)

theorem val_findSharedLoan?_update_pt {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      vh.insideSharedValue = false → v.lookup vh = some u → v.update vh w = some v' →
      w.findSharedLoan? ℓ = u.findSharedLoan? ℓ → v'.findSharedLoan? ℓ = v.findSharedLoan? ℓ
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
    case loanShr =>
      simp only [LLBCSharp.ValHole.insideSharedValue, LLBCSharp.ValStep.isShared, Bool.true_or] at hnotShr
      cases hnotShr
    all_goals
      simp only [LLBCSharp.Val.lookup] at hl; simp only [LLBCSharp.Val.update] at hupd
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hupd; cases p <;> try cases hl
        dsimp only at hupd
        exact val_findSharedLoan?_update_pt hnotShr₀ hm hupd (by
          simp only [LLBCSharp.Val.findSharedLoan?]; rw [heq])

end GeneralShrBorrow


/-! ## GeneralAssign (merged from helper scratch file) -/

section GeneralAssign

theorem evalOpEnv_valHasNoLoanShr_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S₀ op v S₁) :
    valHasNoLoanShr v = true := by
  induction h with
  | move _ _ hm _ _ => exact (canTakeMutBor_props hm).2.1
  | copy _ hc => exact copyValEnv_valHasNoLoanShr hc
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => simpa [valHasNoLoanShr] using ih
  | pair _ _ _ ih₀ ih₁ => simp [valHasNoLoanShr, ih₀, ih₁]

theorem evalRvalEnv_valHasNoLoanShr_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : LLBCSharp.EvalRvalEnv m S₀ rv v S₁) :
    valHasNoLoanShr v = true := by
  cases h with
  | op h => exact evalOpEnv_valHasNoLoanShr_ag h
  | mutBorrow _ _ hc _ _ _ _ => exact (canTakeMutBor_props hc).2.1
  | _ => rfl

theorem evalRvalEnv_lookup?_eq_of_ne_sym_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : LLBCSharp.EvalRvalEnv m S₀ rv v S₁)
    {y : LLBC.Var} (hy : ∀ σ, y ≠ LLBCSharp.symVar σ) :
    S₁.ρ.lookup? y = S₀.ρ.lookup? y := by
  cases h with
  | op h | unOpNeg h | unOpNot h => exact EvalOpEnv.lookup?_eq_of_ne_sym h hy
  | mutBorrow | sharedBorrow | reservedBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact (EvalOpEnv.lookup?_eq_of_ne_sym h₁ hy).trans (EvalOpEnv.lookup?_eq_of_ne_sym h₀ hy)
  | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right_iff.mpr fun heq => absurd heq (hy _)]
    exact EvalOpEnv.lookup?_eq_of_ne_sym h hy
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    rw [LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right_iff.mpr fun heq => absurd heq (hy _)]
    exact (EvalOpEnv.lookup?_eq_of_ne_sym h₁ hy).trans (EvalOpEnv.lookup?_eq_of_ne_sym h₀ hy)

theorem evalRvalEnv_lookup?_symVar_eq_of_containsSym_ag {m : LLBCSharp.SymMode}
    {S₀ S₁ : LLBCSharp.EnvState} {rv : LLBCSharp.Rval} {v : LLBCSharp.Val}
    (h : LLBCSharp.EvalRvalEnv m S₀ rv v S₁) {σ : LLBCSharp.SymId} (hc : S₁.Ω.containsSym σ) :
    S₁.ρ.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ) := by
  cases h with
  | op h | unOpNeg h | unOpNot h =>
    exact EvalOpEnv.lookup?_symVar_eq_of_containsSym h (EvalOpEnv.containsSym_mono_rev h hc)
  | mutBorrow | sharedBorrow | reservedBorrow => rfl
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    have hc₁ := EvalOpEnv.containsSym_mono_rev h₁ hc
    have hc₀ := EvalOpEnv.containsSym_mono_rev h₀ hc₁
    exact (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₁ hc₁).trans
      (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀ hc₀)
  | unOpNegSym _ h hfr | unOpNotSym _ h hfr =>
    dsimp only [LLBCSharp.EnvState.stepTo] at hc ⊢
    rw [LLBCSharp.HLLCEnv.lookup?_set]
    split
    · exfalso; rename_i heq; exact hfr (by rw [LLBCSharp.symVar_inj.mp heq] at hc; exact hc)
    · exact EvalOpEnv.lookup?_symVar_eq_of_containsSym h (EvalOpEnv.containsSym_mono_rev h hc)
  | binOpArithSym _ _ h₀ h₁ _ _ _ hfr _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ hfr _ _ =>
    dsimp only [LLBCSharp.EnvState.stepTo] at hc ⊢
    rw [LLBCSharp.HLLCEnv.lookup?_set]
    split
    · exfalso; rename_i heq; exact hfr (by rw [LLBCSharp.symVar_inj.mp heq] at hc; exact hc)
    · have hc₁ := EvalOpEnv.containsSym_mono_rev h₁ hc
      have hc₀ := EvalOpEnv.containsSym_mono_rev h₀ hc₁
      exact (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₁ hc₁).trans
        (EvalOpEnv.lookup?_symVar_eq_of_containsSym h₀ hc₀)

theorem evalRvalEnv_envStepRel_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : LLBCSharp.EvalRvalEnv m S₀ rv v S₁) :
    EnvStepRel S₀.Ω S₁.Ω := by
  cases h with
  | op h | unOpNeg h | unOpNot h => exact (EvalOpEnv.envStepRel_and_abs h).1
  | unOpNegSym _ h _ | unOpNotSym _ h _ => exact (EvalOpEnv.envStepRel_and_abs h).1
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact EnvStepRel.trans (EvalOpEnv.envStepRel_and_abs h₀).1 (EvalOpEnv.envStepRel_and_abs h₁).1
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    exact EnvStepRel.trans (EvalOpEnv.envStepRel_and_abs h₀).1 (EvalOpEnv.envStepRel_and_abs h₁).1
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

theorem evalRvalEnv_rho_eq_of_not_binds_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : LLBCSharp.EvalRvalEnv m S₀ rv v S₁)
    (hb : rvalBindsSyms rv = false) : S₁.ρ = S₀.ρ := by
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

theorem OwnIntermWith.move_root_to_unnamed_ag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv} {x : LLBC.Var} {v_root : LLBCSharp.Val}
    {u : LLBCSharp.Unnamed}
    (hroot : Ω.get? (.var x) = some v_root) (hu_none : Ω.get? (.unnamed u) = none) :
    OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv (.var x) v_root ∗
        ∀ (w w_u : LLBCSharp.Val) (f_w f_u fl_w fl_u : FracMap) (ρ' : LLBCSharp.HLLCEnv) (u_pl : LLBC.Unnamed),
          ⌜(∀ ℓ, (w.containsLoanShr ℓ || w_u.containsLoanShr ℓ) = v_root.containsLoanShr ℓ) ∧
            (∀ ℓ, w.containsLoanMut ℓ = Bool.true ∨ w_u.containsLoanMut ℓ = Bool.true →
              v_root.containsLoanMut ℓ = Bool.true) ∧
            (∀ ℓ, ((Ω.set (.var x) w).set (.unnamed u) w_u).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ) ∧
            (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ((Ω.set (.var x) w).set (.unnamed u) w_u).containsLoan ℓ) ∧
            f_w.add f_u = f_held.add (fracsEnv (.var x)) ∧
            fl_w.add fl_u = loanFracsEnv (.var x) ∧
            ρ'.NoTmpVars ∧
            (∀ σ, ¬ Ω.FreshSym σ → ρ'.lookup? (LLBCSharp.symVar σ) = ρ.lookup? (LLBCSharp.symVar σ)) ∧
            (∀ id u', Ω.get? id = some u' → id ≠ .var x → u'.isBot = false →
              ρ'.lookup? (LLBCSharp.identToHLLC id) = ρ.lookup? (LLBCSharp.identToHLLC id)) ∧
            (∀ A, A ∈ Ω.abs → ρ'.lookup? (LLBCSharp.backVar A.absId) = ρ.lookup? (LLBCSharp.backVar A.absId))⌝ -∗
          OwnIdEntry L S ρ' (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id')
            (.var x) w -∗
          OwnIdEntry L S ρ' (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id')
            (.unnamed u) w_u -∗
          OwnStateWith E prog_hllc L S (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var x then f_w else fracsEnv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id')
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
            ((Ω.set (.var x) w).set (.unnamed u) w_u) ρ' := by
  unfold OwnIntermWith
  iintro ⟨⟨%hno, %hnd, %hls, %hpool, %hres, %henv_l, %habs_l, %hqt, %hS, %hval, %hagree, %hLext, %hSext⟩,
    #Hinv, Henv, Habs, Hpool⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hroot).mp $$ Henv with ⟨Hx, Hrest⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hx with ⟨Hx, %hiff_old⟩
  isplitl [Hx]; · iexact Hx
  iintro %w %w_u %f_w %f_u %fl_w %fl_u %ρ' %u_pl
    ⟨%hlshr, %hlmut, %hfind, %hL_ext_dom, %hf_eq, %hfl_eq, %hno', %hsym_eq, %hid_eq, %hback_eq⟩ Hw Hu
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hw with ⟨Hw, %hiff_w⟩
  icases OwnIdEntry.frac_isSome_iff_keep $$ Hu with ⟨Hu, %hiff_u⟩
  have hiff_w' : ∀ ℓ, (f_w ℓ).isSome = w.containsBorrowShrRes ℓ := fun ℓ => by simpa using hiff_w ℓ
  have hiff_u' : ∀ ℓ, (f_u ℓ).isSome = w_u.containsBorrowShrRes ℓ := fun ℓ => by simpa using hiff_u ℓ
  have hcons := foldEnvFrac_move_ag (w := w) (w_u := w_u) (f_pool := f_pool) hroot hu_none hf_eq
  have hcons_loan : foldEnvFrac ((Ω.set (.var x) w).set (.unnamed u) w_u).env
      (fun id' => if id' == .unnamed u then fl_u else if id' == .var x then fl_w else loanFracsEnv id') =
      foldEnvFrac Ω.env loanFracsEnv := by
    have hfl' : fl_w.add fl_u = FracMap.empty.add (loanFracsEnv (.var x)) := by
      rw [FracMap.empty_add]; exact hfl_eq
    have h := foldEnvFrac_move0_ag (w := w) (w_u := w_u) (f_pool := FracMap.empty) hroot hu_none hfl'
    simpa only [FracMap.empty_add] using h
  have hg_u : ((Ω.set (.var x) w).set (.unnamed u) w_u).get? (.unnamed u) = some w_u :=
    LLBCSharp.State.set_self _ _ _
  have hg_x : ((Ω.set (.var x) w).set (.unnamed u) w_u).get? (.var x) = some w := by
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h), LLBCSharp.State.set_self]
  have hcontains_eq : ∀ ℓ,
      (∃ id' u', ((Ω.set (.var x) w).set (.unnamed u) w_u) id' = some u' ∧ u'.containsLoanShr ℓ = true) ↔
      (∃ id' u', Ω id' = some u' ∧ u'.containsLoanShr ℓ = true) := by
    intro ℓ; constructor
    · rintro ⟨id', u', hu', hc'⟩
      rcases state_get?_move_ag hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hu''⟩
      · exact ⟨.var x, v_root, hroot, by rw [← hlshr ℓ, hc', Bool.or_true]⟩
      · exact ⟨.var x, v_root, hroot, by rw [← hlshr ℓ, hc', Bool.true_or]⟩
      · exact ⟨id', u', hu'', hc'⟩
    · rintro ⟨id', u', hu', hc'⟩
      by_cases hx : id' = .var x
      · subst hx; rw [hroot] at hu'; cases hu'
        rw [← hlshr ℓ, Bool.or_eq_true] at hc'
        rcases hc' with hc' | hc'
        · exact ⟨.var x, w, hg_x, hc'⟩
        · exact ⟨.unnamed u, w_u, hg_u, hc'⟩
      · have hne : id' ≠ .unnamed u := fun heq => by
          rw [heq] at hu'; change Ω.get? (.unnamed u) = some u' at hu'; rw [hu_none] at hu'; cases hu'
        exact ⟨id', u', (state_get?_move_of_ne_ag hne hx).trans hu', hc'⟩
  have hlshr_iff : ∀ ℓ, ((Ω.set (.var x) w).set (.unnamed u) w_u).containsLoanShr ℓ ↔ Ω.containsLoanShr ℓ :=
    fun ℓ => or_congr_left (hcontains_eq ℓ)
  have hbor : ∀ ℓ, (Ω.containsBorrowShrRes ℓ ∨ (f_held ℓ).isSome = true) →
      ((Ω.set (.var x) w).set (.unnamed u) w_u).containsBorrowShrRes ℓ ∨
        (FracMap.empty ℓ).isSome = true := by
    intro ℓ hor
    have from_sum : (FracMap.add f_held (fracsEnv (.var x)) ℓ).isSome = true →
        ((Ω.set (.var x) w).set (.unnamed u) w_u).containsBorrowShrRes ℓ := by
      intro hs; rw [← hf_eq, FracMap.isSome_add, Bool.or_eq_true] at hs
      rcases hs with hw' | hu'
      · exact Or.inl ⟨.var x, w, hg_x, (hiff_w' ℓ).symm.trans hw'⟩
      · exact Or.inl ⟨.unnamed u, w_u, hg_u, (hiff_u' ℓ).symm.trans hu'⟩
    refine Or.inl ?_
    rcases hor with (⟨id', u', hu', hc'⟩ | habs) | hheld
    · by_cases hx : id' = .var x
      · subst hx; rw [hroot] at hu'; cases hu'
        exact from_sum (by rw [FracMap.isSome_add, hiff_old ℓ, hc', Bool.or_true])
      · have hne : id' ≠ .unnamed u := fun heq => by
          rw [heq] at hu'; change Ω.get? (.unnamed u) = some u' at hu'; rw [hu_none] at hu'; cases hu'
        exact Or.inl ⟨id', u', (state_get?_move_of_ne_ag hne hx).trans hu', hc'⟩
    · exact Or.inr habs
    · exact from_sum (by rw [FracMap.isSome_add, hheld, Bool.true_or])
  have habs_eq : ((Ω.set (.var x) w).set (.unnamed u) w_u).abs = Ω.abs := rfl
  have hlmut_imp : ∀ ℓ, ((Ω.set (.var x) w).set (.unnamed u) w_u).containsLoanMut ℓ → Ω.containsLoanMut ℓ := by
    intro ℓ hm
    rcases hm with ⟨id', u', hu', hc'⟩ | habs
    · rcases state_get?_move_ag hu' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hu''⟩
      · exact Or.inl ⟨.var x, v_root, hroot, hlmut ℓ (Or.inr hc')⟩
      · exact Or.inl ⟨.var x, v_root, hroot, hlmut ℓ (Or.inl hc')⟩
      · exact Or.inl ⟨id', u', hu'', hc'⟩
    · exact Or.inr habs
  iapply (OwnIntermWith.to_state hL_ext_dom)
  unfold OwnIntermWith
  isplitl []
  · ipureintro
    refine ⟨hno', hnd, hls, hpool, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSext⟩
    · intro ℓ hc; exact hres ℓ ((hlshr_iff ℓ).mp hc)
    · intro ℓ hℓ; rw [habs_eq, hcons, hcons_loan]; exact henv_l ℓ ((hcontains_eq ℓ).mp hℓ)
    · intro ℓ A hA hc; rw [habs_eq, hcons]; exact habs_l ℓ A hA hc
    · intro ℓ q hq; obtain ⟨hb, hnl, hfq⟩ := hqt ℓ q hq
      refine ⟨hbor ℓ hb, fun hc => hnl ((hlshr_iff ℓ).mp hc), ?_⟩
      rw [habs_eq, hcons]; exact hfq
    · intro ℓ hs; rw [habs_eq, hcons] at hs; exact hS ℓ hs
    · intro ℓ v_shr hf_s; rw [hfind ℓ] at hf_s
      obtain ⟨u_pl', hv_s, hSℓ, hns_pl, hm⟩ := hval ℓ v_shr hf_s
      exact ⟨u_pl', hv_s, hSℓ, hns_pl, ValMatchesLLBC.congr_env
        (fun σ hc => (hsym_eq σ (not_freshSym_of_findSharedLoanVal? hf_s hc)).symm) hm⟩
    · intro ℓ u_pl' hv_s hq0 hS_eq
      rcases hagree ℓ u_pl' hv_s hq0 hS_eq with ⟨u_s, hfind_u, hev⟩
      refine ⟨u_s, (hfind ℓ).trans hfind_u, ?_⟩
      exact evalVal_congr_state_env hfind hsym_eq hev
        (fun σ hc => not_freshSym_of_findSharedLoanVal? hfind_u hc) hv_s rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hnls, hnlm, hLeq⟩ := hLext ℓ ℓ_pl hLe
      exact ⟨fun hc => hnls ((hlshr_iff ℓ).mp hc), fun hc => hnlm (hlmut_imp ℓ hc), hLeq⟩
  isplitl []; · iexact Hinv
  have hnone : (Ω.set (.var x) w).get? (.unnamed u) = none := by
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h)]; exact hu_none
  isplitl [Hrest Hw Hu]
  · rw [show ((Ω.set (.var x) w).set (.unnamed u) w_u).env =
        Iris.Std.insert (Ω.set (.var x) w).env (.unnamed u) w_u from rfl]
    iapply (BI.BigSepM.bigSepM_insert (M := LLBCSharp.StateF) hnone).mpr
    isplitl [Hu]; · iexact Hu
    rw [show (Ω.set (.var x) w).env = Iris.Std.insert Ω.env (.var x) w from rfl]
    iapply (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) (m := Iris.Std.insert Ω.env (.var x) w)
      (i := .var x) (x := w) (Iris.Std.get?_insert_eq rfl)).mpr
    isplitl [Hw]; · iexact Hw
    · rw [stateF_delete_insert]
      iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id' u'} hget' => ?_) $$ Hrest
      have hne : id' ≠ .var x := fun heq => by
        rw [heq, Iris.Std.LawfulPartialMap.get?_delete] at hget'; simp at hget'
      have hg_orig : Ω.get? id' = some u' := by
        change Iris.Std.get? (Iris.Std.delete Ω.env (.var x)) id' = some u' at hget'
        rwa [Iris.Std.LawfulPartialMap.get?_delete, ite_eq_right (fun heq => absurd heq hne.symm)] at hget'
      have hneu : id' ≠ .unnamed u := fun heq => by rw [heq, hu_none] at hg_orig; cases hg_orig
      have h1 : OwnIdEntry (GF := GF) L S ρ uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry L S ρ' uMap bMap fracsEnv loanFracsEnv id' u' :=
        OwnIdEntry.congr_env (fun hnb => hid_eq id' u' hg_orig hne hnb)
          (fun σ hc => (hsym_eq σ fun hfr => hfr (Or.inl ⟨id', u', hg_orig, hc⟩)).symm)
      have h2 : OwnIdEntry (GF := GF) L S ρ' uMap bMap fracsEnv loanFracsEnv id' u' ⊢
          OwnIdEntry L S ρ' (fun u'' => if u'' == u then some u_pl else uMap u'') bMap fracsEnv loanFracsEnv id' u' :=
        OwnIdEntry.congr_uMap fun u'' heq => by
          subst heq; have hne_u : u'' ≠ u := fun h => hneu (by rw [h]); simp [hne_u]
      exact h1.trans (h2.trans (OwnIdEntry.congr_frac (by simp [hne, hneu]) (by simp [hne, hneu])))
  isplitr [Hpool]
  · rw [habs_eq]; iapply (OwnAbsList.congr_env hback_eq); iexact Habs
  · iexact Hpool

/-! ## Part D: HLLC translation and final-environment facts (abstracted over the rvalue step) -/

theorem assign_translate_upd_ag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {E : CoPset} {prog_hllc : HLLC.Prog}
    {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvState} {rv : LLBCSharp.Rval}
    {v v_root : LLBCSharp.Val} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {u_root : LLBC.Val} {hv_root hv_rv : HLLC.Val} {ρ_pre : LLBCSharp.HLLCEnv} {tmpIdx : Nat}
    (hm_root : ValMatchesLLBC L' S S₁.ρ v_root u_root hv_root)
    (hrel : EnvStepRel S₀.Ω S₁.Ω)
    (hρ_ne : ∀ y, (∀ σ, y ≠ LLBCSharp.symVar σ) → S₁.ρ.lookup? y = S₀.ρ.lookup? y)
    (hρ_sym : ∀ σ, S₁.Ω.containsSym σ →
      S₁.ρ.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ))
    (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hρ_r : S₁.ρ.lookup? (LLBCSharp.progVar p.rootVar) = some hv_root)
    (hpre_prog : ρ_pre.lookup? (LLBCSharp.progVar p.rootVar) = S₀.ρ.lookup? (LLBCSharp.progVar p.rootVar))
    (hpre_tmp : ρ_pre.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv)
    (hpre_sym : ∀ σ, ρ_pre.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ))
    (hbind : rvalBindsSyms rv = true →
      (∀ σ, σ ∈ v.allSyms → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
      (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? y = ρ_pre.lookup? y)) :
    ∃ hv_upd, hllcValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd ∧
      ∀ Ψ : HLLC.Iris.Post GF,
        HLLC.Iris.wpM E prog_hllc
          ((LLBCSharp.translatePlaceUpdate S₀.Ω p (.var (LLBCSharp.tmpAssnVar tmpIdx))).substMany
            (applyAssignHLLCSymEnv rv v hv_rv ρ_pre)) Ψ =
          iprop(|={E}=> Ψ (.val hv_upd)) := by
  let ρ_sym := applyAssignHLLCSymEnv rv v hv_rv ρ_pre
  have hρ_sym_prog : ρ_sym.lookup? (LLBCSharp.progVar p.rootVar) = some hv_root := by
    rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun hrv => (hbind hrv).2) (LLBCSharp.progVar_ne_symVar p.rootVar),
      hpre_prog, ← hρ_ne _ (LLBCSharp.progVar_ne_symVar p.rootVar)]; exact hρ_r
  have hρ_sym_tmp : ρ_sym.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
    rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun hrv => (hbind hrv).2) (tmpAssnVar_ne_symVar tmpIdx)]; exact hpre_tmp
  have hρ_sym_sym : ∀ σ, S₁.Ω.containsSym σ → ρ_sym.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ) := by
    intro σ hS₁
    cases hrv : rvalBindsSyms rv with
    | false =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte, hpre_sym]
      exact (hρ_sym σ hS₁).symm
    | true =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]
      by_cases hm : σ ∈ v.allSyms
      · exact (hbind hrv).1 σ hm
      · rw [(hbind hrv).2 _ (fun σ' hm' heq => by
            have hσ' : σ' = σ := (symVar_inj_local heq).symm; subst hσ'
            exact hm hm'), hpre_sym]
        exact (hρ_sym σ hS₁).symm
  have hwp_tmp : ∀ Ψ : HLLC.Iris.Post GF,
      HLLC.Iris.wpM E prog_hllc ((HLLC.Expr.var (LLBCSharp.tmpAssnVar tmpIdx)).substMany ρ_sym) Ψ =
        iprop(|={E}=> Ψ (.val hv_rv)) := fun Ψ => by
    dsimp only [HLLC.Iris.wpM]; rw [substMany_var_of_lookup?_some hρ_sym_tmp, HLLC.Iris.wpWith_val]
  exact ValMatchesLLBC.translatePlaceUpdate_of_envStepRel (GF := GF) E prog_hllc hm_root hrel hr (by decide)
    hroot hρ_sym_prog hρ_r hρ_sym_sym hwp_tmp

theorem assign_rho_final_props_ag {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v v_p v_root w_root : LLBCSharp.Val} {p : LLBCSharp.Place}
    {h : LLBCSharp.Hole} {Ω'' : LLBCSharp.State} {u : LLBCSharp.Unnamed} {tmpIdx : Nat}
    {hv_p hv_rv hv_upd : HLLC.Val}
    (hρ_ne : ∀ y, (∀ σ, y ≠ LLBCSharp.symVar σ) → S₁.ρ.lookup? y = S₀.ρ.lookup? y)
    (hρ_sym : ∀ σ, S₁.Ω.containsSym σ →
      S₁.ρ.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ))
    (hρ_eq : rvalBindsSyms rv = false → S₁.ρ = S₀.ρ) (hwf₁ : S₁.RhoWF)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hv_upd_sharp : v_root.update (holeToValHole h) v = some w_root)
    (hΩ'' : Ω'' = S₁.Ω.set (.var p.rootVar) w_root) (hu_none : Ω''.get? (.unnamed u) = none)
    (hv_sym : ∀ σ, v.containsSym σ = true → ∃ hv_σ, S₁.ρ.lookup? (LLBCSharp.symVar σ) = some hv_σ)
    (hbind : rvalBindsSyms rv = true →
      let ρ_pre := if v_p.isBot = true then S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
        else (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
      (∀ σ, σ ∈ v.allSyms → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
      (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) → (LLBCSharp.bindValSymsEnv v hv_rv ρ_pre).lookup? y = ρ_pre.lookup? y)) :
    let ρ_pre := if v_p.isBot = true then S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
      else (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
    let ρ_sym := applyAssignHLLCSymEnv rv v hv_rv ρ_pre
    let ρ_final := ρ_sym.set (LLBCSharp.progVar p.rootVar) hv_upd
    S₁.Ω.get? (.unnamed u) = none ∧ ρ_sym.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv ∧
      ρ_final.NoTmpVars ∧
      (∀ σ, S₁.Ω.containsSym σ ∨ v.containsSym σ = true →
        ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
      (∀ id' u', S₁.Ω.get? id' = some u' → id' ≠ .var p.rootVar → u'.isBot = false →
        ρ_final.lookup? (LLBCSharp.identToHLLC id') = S₁.ρ.lookup? (LLBCSharp.identToHLLC id')) ∧
      (∀ A, A ∈ S₁.Ω.abs → ρ_final.lookup? (LLBCSharp.backVar A.absId) = S₁.ρ.lookup? (LLBCSharp.backVar A.absId)) ∧
      ({ Ω := Ω''.set (.unnamed u) v_p, ρ := ρ_final } : LLBCSharp.EnvState).RhoWF := by
  intro ρ_pre ρ_sym ρ_final
  have hne_uid : LLBCSharp.Ident.unnamed u ≠ .var p.rootVar := fun h => by cases h
  have hu_S₁ : S₁.Ω.get? (.unnamed u) = none := by
    rw [hΩ'', show (S₁.Ω.set (.var p.rootVar) w_root).get? (.unnamed u) = S₁.Ω.get? (.unnamed u) from
      Iris.Std.get?_insert_ne hne_uid.symm] at hu_none; exact hu_none
  have hpre_eq : ∀ y, y ≠ LLBCSharp.anonVar u → y ≠ LLBCSharp.tmpAssnVar tmpIdx →
      ρ_pre.lookup? y = S₀.ρ.lookup? y := fun y h1 h2 => by
    by_cases hbot : v_p.isBot = true
    · simp only [ρ_pre, hbot, ↓reduceIte, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right h2]
    · simp only [ρ_pre, ite_eq_right hbot, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right h2, ite_eq_right h1]
  have hsym_eq : ∀ y, y ≠ LLBCSharp.progVar p.rootVar → y ≠ LLBCSharp.anonVar u →
      y ≠ LLBCSharp.tmpAssnVar tmpIdx → (∀ σ, y ≠ LLBCSharp.symVar σ) →
      ρ_final.lookup? y = S₁.ρ.lookup? y := fun y h1 h2 h3 h4 => by
    have hpre := hpre_eq y h2 h3
    have hr := (hρ_ne y h4).symm
    rw [show ρ_final.lookup? y = ρ_sym.lookup? y from by simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set, h1]]
    cases hrv : rvalBindsSyms rv with
    | false => simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]; exact hpre.trans hr
    | true => simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]; rw [(hbind hrv).2 y (fun σ _ => h4 σ)]; exact hpre.trans hr
  have hsym_tmp : ρ_sym.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
    have hpre_tmp : ρ_pre.lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
      by_cases hbot : v_p.isBot = true <;> simp [ρ_pre, hbot, LLBCSharp.HLLCEnv.lookup?_set]
    cases hrv : rvalBindsSyms rv with
    | false => simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]; exact hpre_tmp
    | true =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]
      rw [(hbind hrv).2 _ (fun σ _ => tmpAssnVar_ne_symVar tmpIdx σ)]; exact hpre_tmp
  have hsym_sym : ∀ σ, S₁.Ω.containsSym σ ∨ v.containsSym σ = true →
      ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ) := by
    intro σ hmem
    rw [show ρ_final.lookup? (LLBCSharp.symVar σ) = ρ_sym.lookup? (LLBCSharp.symVar σ) from by
      simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set, (LLBCSharp.progVar_ne_symVar p.rootVar σ).symm]]
    cases hrv : rvalBindsSyms rv with
    | false =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, Bool.false_eq_true, ↓reduceIte]
      rw [hpre_eq _ (symVar_ne_anonVar σ u) (tmpAssnVar_ne_symVar tmpIdx σ).symm]
      exact (congrArg (fun ρ' : LLBCSharp.HLLCEnv => ρ'.lookup? (LLBCSharp.symVar σ)) (hρ_eq hrv)).symm
    | true =>
      simp only [ρ_sym, applyAssignHLLCSymEnv, hrv, ↓reduceIte]
      by_cases hc : v.containsSym σ = true
      · exact (hbind hrv).1 σ ((val_containsSym_iff_mem_allSyms v).mp hc)
      · have hS₁ : S₁.Ω.containsSym σ := hmem.resolve_right hc
        rw [(hbind hrv).2 _ (fun σ' hm' heq => by
            have hσ' : σ' = σ := (symVar_inj_local heq).symm; subst hσ'
            exact hc ((val_containsSym_iff_mem_allSyms v).mpr hm')),
          hpre_eq _ (symVar_ne_anonVar σ u) (tmpAssnVar_ne_symVar tmpIdx σ).symm]
        exact (hρ_sym σ hS₁).symm
  have hno_tmp : ρ_final.NoTmpVars := by
    intro idx; rw [hsym_eq _ (LLBCSharp.progVar_ne_tmpVar p.rootVar idx).symm
      (anonVar_ne_tmpVar u idx).symm (tmpAssnVar_ne_tmpVar tmpIdx idx).symm (fun σ => (symVar_ne_tmpVar σ idx).symm)]
    exact hwf₁.no_tmp idx
  have hback : ∀ A : LLBCSharp.RegionAbs, ρ_final.lookup? (LLBCSharp.backVar A.absId) = S₁.ρ.lookup? (LLBCSharp.backVar A.absId) :=
    fun A => hsym_eq _ (LLBCSharp.progVar_ne_backVar p.rootVar A.absId).symm (anonVar_ne_backVar u A.absId).symm
      (tmpAssnVar_ne_backVar tmpIdx A.absId).symm (fun σ => (symVar_ne_backVar σ A.absId).symm)
  refine ⟨hu_S₁, hsym_tmp, hno_tmp, hsym_sym, ?_, fun A _ => hback A, ?_⟩
  · intro id' u' hg' hne' _
    cases id' with
    | var y =>
      have hy : y ≠ p.rootVar := fun heq => hne' (heq ▸ rfl)
      exact hsym_eq _ (fun h => hy (LLBCSharp.progVar_inj.mp h)) (LLBCSharp.progVar_ne_anonVar y u)
        (tmpAssnVar_ne_progVar tmpIdx y).symm (LLBCSharp.progVar_ne_symVar y)
    | unnamed u_id =>
      have hu' : u_id ≠ u := fun heq => by rw [heq] at hg'; change S₁.Ω.get? (.unnamed u) = some u' at hg'; rw [hu_S₁] at hg'; cases hg'
      exact hsym_eq _ (LLBCSharp.progVar_ne_anonVar p.rootVar u_id).symm (fun h => hu' (LLBCSharp.anonVar_inj.mp h))
        (tmpAssnVar_ne_anonVar tmpIdx u_id).symm (fun σ => (symVar_ne_anonVar σ u_id).symm)
  · refine ⟨fun σ hnfr => ?_, fun A hA => ?_, hno_tmp⟩
    · have hc_final : (Ω''.set (.unnamed u) v_p).containsSym σ := Classical.not_not.mp hnfr
      have hor : S₁.Ω.containsSym σ ∨ v.containsSym σ = true := by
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
      change ∃ v, ρ_final.lookup? (LLBCSharp.symVar σ) = some v
      rw [hsym_sym σ hor]
      rcases hor with hS₁ | hv_c
      · exact hwf₁.sym_bound σ (Classical.not_not.mpr hS₁)
      · exact hv_sym σ hv_c
    · rw [show (Ω''.set (.unnamed u) v_p).abs = S₁.Ω.abs from by simp [hΩ'', LLBCSharp.State.set]] at hA
      change ∃ x body, ρ_final.lookup? (LLBCSharp.backVar A.absId) = some (.lam x body)
      rw [hback A]; exact hwf₁.abs_bound A hA

/-! ## Part E: the store step (general, `v_p` may contain shared loans under `borrow^m`) -/

theorem stmt_assign_finish_ag {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L' : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv_rv loanFracsEnv_rv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₁ : LLBCSharp.EnvState} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v v_p v_root w_root : LLBCSharp.Val} {u : LLBCSharp.Unnamed}
    {bi : PL.BlockId} {v_llbc v_llbc_rv : LLBC.Val} {hv_root hv_rv hv_p hv_upd : HLLC.Val}
    {vs_rv : PL.PLVal} {u_anon : LLBC.Unnamed} {f_res : FracMap} {ρ_final : LLBCSharp.HLLCEnv}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h)
    (hlook : S₁.Ω.lookup h = some v_p) (hupd : S₁.Ω.update h v = some (S₁.Ω.set (.var p.rootVar) w_root))
    (huniq : S₁.Ω.UniqueLoanShr)
    (hroot : S₁.Ω.get? (.var p.rootVar) = some v_root)
    (hv_look : v_root.lookup (holeToValHole h) = some v_p)
    (hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = false)
    (hv_p_ow : v_p.canOverwriteInAssign = true)
    (hv_nosh : valHasNoLoanShr v = true) (hv_lmut : ∀ ℓ, v.containsLoanMut ℓ = Bool.false)
    (hv_upd_sharp : v_root.update (holeToValHole h) v = some w_root)
    (hu_none : (S₁.Ω.set (.var p.rootVar) w_root).get? (.unnamed u) = none)
    (hv_p_sz : v_p.sizeof = p.ty.sizeof) (hv_sz : v.sizeof = p.ty.sizeof)
    (hb : bMap p.rootVar = some bi) (he_bi : env p.rootVar = some bi)
    (hhu_upd : hllcValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd)
    (hhu_p : v_p.isBot = false → hllcValLookup? hv_root (holeToValHole h) = some hv_p)
    (hρ_anon : v_p.isBot = false → ρ_final.lookup? (LLBCSharp.anonVar u) = some hv_p)
    (hρ_root_upd : ρ_final.lookup? (LLBCSharp.progVar p.rootVar) = some hv_upd)
    (hno_tmp : ρ_final.NoTmpVars)
    (hρ_sym_S₁ : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ))
    (hρ_sym_v : ∀ σ, v.containsSym σ = true → ρ_final.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ))
    (hρ_id : ∀ id' u', S₁.Ω.get? id' = some u' → id' ≠ .var p.rootVar → u'.isBot = false →
      ρ_final.lookup? (LLBCSharp.identToHLLC id') = S₁.ρ.lookup? (LLBCSharp.identToHLLC id'))
    (hρ_back : ∀ A, A ∈ S₁.Ω.abs → ρ_final.lookup? (LLBCSharp.backVar A.absId) = S₁.ρ.lookup? (LLBCSharp.backVar A.absId))
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).containsLoan ℓ) :
    (∀ (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
       (fracsEnv' loanFracsEnv' : LLBCSharp.Ident → FracMap),
      OwnStateWith (GF := GF) E prog_hllc L' S uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq fracsAbsOut
        f_pool qTargets ls_pool L_ext S_ext ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p) ρ_final -∗ Φ .unit) -∗
      LLBC.Iris.LLBCInv -∗ LLBC.Iris.HasValConcretizes v_llbc_rv vs_rv -∗
      (u_anon ↦anon v_llbc_rv) -∗ OwnValFrac L' S S₁.ρ f_res v v_llbc_rv hv_rv -∗
      (LLBC.Iris.RtLoc.block bi ↦llbc{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac L' S S₁.ρ (fracsEnv_rv (.var p.rootVar)) (loanFracsEnv_rv (.var p.rootVar)) v_root v_llbc hv_root -∗
      (∀ (w w_u : LLBCSharp.Val) (f_w f_u fl_w fl_u : FracMap) (ρ' : LLBCSharp.HLLCEnv) (u_pl : LLBC.Unnamed),
          ⌜(∀ ℓ, (w.containsLoanShr ℓ || w_u.containsLoanShr ℓ) = v_root.containsLoanShr ℓ) ∧
            (∀ ℓ, w.containsLoanMut ℓ = Bool.true ∨ w_u.containsLoanMut ℓ = Bool.true →
              v_root.containsLoanMut ℓ = Bool.true) ∧
            (∀ ℓ, ((S₁.Ω.set (.var p.rootVar) w).set (.unnamed u) w_u).findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ) ∧
            (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ((S₁.Ω.set (.var p.rootVar) w).set (.unnamed u) w_u).containsLoan ℓ) ∧
            f_w.add f_u = f_res.add (fracsEnv_rv (.var p.rootVar)) ∧
            fl_w.add fl_u = loanFracsEnv_rv (.var p.rootVar) ∧
            ρ'.NoTmpVars ∧
            (∀ σ, ¬ S₁.Ω.FreshSym σ → ρ'.lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
            (∀ id u', S₁.Ω.get? id = some u' → id ≠ .var p.rootVar → u'.isBot = false →
              ρ'.lookup? (LLBCSharp.identToHLLC id) = S₁.ρ.lookup? (LLBCSharp.identToHLLC id)) ∧
            (∀ A, A ∈ S₁.Ω.abs → ρ'.lookup? (LLBCSharp.backVar A.absId) = S₁.ρ.lookup? (LLBCSharp.backVar A.absId))⌝ -∗
          OwnIdEntry L' S ρ' (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var p.rootVar then f_w else fracsEnv_rv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var p.rootVar then fl_w else loanFracsEnv_rv id')
            (.var p.rootVar) w -∗
          OwnIdEntry L' S ρ' (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var p.rootVar then f_w else fracsEnv_rv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var p.rootVar then fl_w else loanFracsEnv_rv id')
            (.unnamed u) w_u -∗
          OwnStateWith E prog_hllc L' S (fun u' => if u' == u then some u_pl else uMap u') bMap
            (fun id' => if id' == .unnamed u then f_u else if id' == .var p.rootVar then f_w else fracsEnv_rv id')
            (fun id' => if id' == .unnamed u then fl_u else if id' == .var p.rootVar then fl_w else loanFracsEnv_rv id')
            fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext
            ((S₁.Ω.set (.var p.rootVar) w).set (.unnamed u) w_u) ρ') -∗
      WP ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (.val (.val vs_rv))) @ s ; E [{ Φ }] := by
  iintro Hpost_p #Hinv #Hvc_rv Hanon Hvf_rv Hpt Hv Hclose
  have hvh_ns : (holeToValHole h).insideSharedValue = false := by rwa [← toLLBCValHole_insideSharedValue]
  irevert Hvf_rv; unfold OwnValFrac; iintro ⟨%fl_rv, Hvf_rv⟩
  ihave %hfl_rv := OwnValLoanFrac.frac_loan_eq_empty_of_valHasNoLoanShr hv_nosh $$ Hvf_rv
  subst hfl_rv
  rw [← show (PL.Iris.EctxItem.storeL vs_rv).fillItem (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (.val (.val vs_rv)) from rfl]
  iapply PL.Iris.twp_bind_fillItem
  iapply (twp_resolvePlace_owned_loanFrac hsub hr (by decide) hroot he_bi) $$ Hinv Hpt Hv
  iintro %a #Hha Hpt Hv
  dsimp only [PL.Iris.EctxItem.fillItem]
  icases OwnValLoanFrac.lookup_update_acc hv_look hvh_ns $$ Hv with
    ⟨%v_old, %hu_old, %f_old, %f_ctx, %fl_old, %fl_ctx, ⟨%hllbc_lk, %hhu_lk, %hfrac_eq, %hlfrac_eq, _⟩, Hold, Hrestore⟩
  have hv_p_outer : v_p.hasOuterLoan = false := by
    cases h_ow : v_p.hasOuterLoan with
    | false => rfl
    | true => exfalso; simp [LLBCSharp.Val.canOverwriteInAssign, h_ow] at hv_p_ow
  ihave %houter_old := OwnValLoanFrac.hasOuterLoan_false hv_p_outer $$ Hold
  ihave %hsz_old := OwnValLoanFrac.sizeof_eq $$ Hold
  ihave %hsz_rv := OwnValLoanFrac.sizeof_eq $$ Hvf_rv
  have hsz_eq : v_llbc_rv.sizeof = v_old.sizeof := by rw [hsz_rv, hsz_old, hv_sz, hv_p_sz]
  icases Hrestore $$ %L' %S %S₁.ρ %v %v_llbc_rv %hv_rv %f_res %FracMap.empty %w_root [] Hvf_rv with
    ⟨%v_llbc_upd, %hv_upd', ⟨%hllbc_upd, %hhu_upd'⟩, Hw_root⟩
  · ipureintro; exact ⟨hv_upd_sharp, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  irevert Hw_root; rw [FracMap.empty_add]; iintro Hw_root
  rw [hhu_upd] at hhu_upd'; cases hhu_upd'
  iapply (LLBC.Iris.twp_assign_from_anon_store hsub hllbc_lk houter_old hllbc_upd hsz_eq hns_vh) $$
    Hinv Hha Hvc_rv Hpt Hanon
  iintro Hpt' Hanon'
  ihave Hw_entry0 : OwnIdEntry L' S ρ_final uMap bMap
      (fun id' => if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fun id' => if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (.var p.rootVar) w_root $$ [Hpt' Hw_root]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexists bi, v_llbc_upd, hv_upd; simp only [beq_self_eq_true, ↓reduceIte]
    isplitl []
    · ipureintro; exact ⟨hb, fun _ => hρ_root_upd⟩
    · isplitl [Hpt']; · iexact Hpt'
      · iapply OwnValLoanFrac.congr_env ?_ $$ Hw_root
        intro σ hc; rcases val_containsSym_update hv_upd_sharp hc with hvr | hv_c
        · exact (hρ_sym_S₁ σ (Classical.not_not.mpr (Or.inl ⟨.var p.rootVar, v_root, hroot, hvr⟩))).symm
        · exact (hρ_sym_v σ hv_c).symm
  ihave Hw_entry : OwnIdEntry L' S ρ_final (fun u' => if u' == u then some u_anon else uMap u') bMap
      (fun id' => if id' == .unnamed u then f_old else if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fun id' => if id' == .unnamed u then fl_old else if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (.var p.rootVar) w_root $$ [Hw_entry0]
  · iapply (OwnIdEntry.congr_uMap (fun _ heq => by cases heq))
    iapply (OwnIdEntry.congr_frac
      (fracs := fun id' => if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fracs' := fun id' => if id' == .unnamed u then f_old else if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (loanFracs := fun id' => if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (loanFracs' := fun id' => if id' == .unnamed u then fl_old else if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (by simp) (by simp)); iexact Hw_entry0
  ihave Hu_entry : OwnIdEntry L' S ρ_final (fun u' => if u' == u then some u_anon else uMap u') bMap
      (fun id' => if id' == .unnamed u then f_old else if id' == .var p.rootVar then f_res.add f_ctx else fracsEnv_rv id')
      (fun id' => if id' == .unnamed u then fl_old else if id' == .var p.rootVar then fl_ctx else loanFracsEnv_rv id')
      (.unnamed u) v_p $$ [Hanon' Hold]
  · unfold OwnIdEntry OwnAnonEntry; simp only [beq_self_eq_true, ↓reduceIte]
    iexists v_old, hu_old
    isplitl []
    · ipureintro; intro hnb
      have heq_p := hhu_p hnb; rw [heq_p] at hhu_lk; cases hhu_lk; exact hρ_anon hnb
    · isplitl [Hanon']; · iexact Hanon'
      · iapply OwnValLoanFrac.congr_env ?_ $$ Hold
        intro σ hc
        exact (hρ_sym_S₁ σ (Classical.not_not.mpr (Or.inl ⟨.var p.rootVar, v_root, hroot, val_containsSym_of_lookup _ hv_look hc⟩))).symm
  have hv0 : ∀ ℓ, v.countLoanShr ℓ = 0 := countLoanShr_zero_of_valHasNoLoanShr_ag hv_nosh
  have hbal : ∀ ℓ, w_root.countLoanShr ℓ + v_p.countLoanShr ℓ = v_root.countLoanShr ℓ := fun ℓ => by
    have := val_countLoanShr_update_add_ag hv_look hv_upd_sharp ℓ; rw [hv0 ℓ] at this; omega
  have hu_S₁ : S₁.Ω.get? (.unnamed u) = none := by
    rw [LLBCSharp.State.set_ne _ _ (fun h => by cases h)] at hu_none; exact hu_none
  have huniq_h : h.UniqueAbsIn S₁.Ω := LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false
    (hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide)))
  have hfind : ∀ ℓ, ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).findSharedLoanVal? ℓ =
      S₁.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_move_ag hroot hu_S₁ (hbal ℓ) (huniq ℓ)
      (LLBCSharp.AtMostOneOf.of_hole_move_to_set (LLBCSharp.valHoleAdditive_countLoanShr ℓ) (huniq ℓ)
        hlook hupd huniq_h (hv0 ℓ) hu_none (Nat.le_refl _))
      (fun w₁ hf => LLBCSharp.State.findSharedLoanVal?_of_lookup (huniq ℓ) hlook huniq_h hf)
      (fun h0 => val_findSharedLoan?_update_of_eq_at_ag ℓ hvh_ns hv_look hv_upd_sharp (by
        rw [val_findSharedLoan?_eq_none_of_valHasNoLoanShr ℓ hv_nosh,
          LLBCSharp.Val.findSharedLoan?_eq_none_iff.mpr h0]))
  have hlmut : ∀ ℓ, w_root.containsLoanMut ℓ = Bool.true ∨ v_p.containsLoanMut ℓ = Bool.true →
      v_root.containsLoanMut ℓ = Bool.true := fun ℓ hor =>
    hor.elim (val_containsLoanMut_update_of_false hv_look hv_upd_sharp (hv_lmut ℓ))
      (val_containsLoanMut_of_lookup hv_look)
  iapply Hpost_p
  iapply Hclose $$ %w_root %v_p %(f_res.add f_ctx) %f_old %fl_ctx %fl_old %ρ_final %u_anon [] Hw_entry Hu_entry
  ipureintro
  refine ⟨fun ℓ => containsLoanShr_eq_of_count_ag (hbal ℓ), hlmut, hfind, hL_ext_dom, ?_, ?_,
    hno_tmp, hρ_sym_S₁, hρ_id, hρ_back⟩
  · rw [hfrac_eq]; ac_rfl
  · rw [hlfrac_eq, FracMap.add_comm]

/-! ## Part F: general assignment soundness -/

private theorem copyValEnv_containsLoanMut_false_ag {m : LLBCSharp.SymMode} {S : LLBCSharp.EnvState}
    {u vc : LLBCSharp.Val} {ρ' : HLLCEnv} (h : LLBCSharp.CopyValEnv m S u vc ρ') (ℓ : LLBCSharp.Loan) :
    vc.containsLoanMut ℓ = Bool.false := by
  induction h <;> simp_all [LLBCSharp.Val.containsLoanMut]

private theorem evalOpEnv_containsLoanMut_false_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {op : LLBCSharp.Operand} {v : LLBCSharp.Val} (h : LLBCSharp.EvalOpEnv m S₀ op v S₁)
    (ℓ : LLBCSharp.Loan) : v.containsLoanMut ℓ = Bool.false := by
  induction h with
  | move _ _ hm _ _ => exact canTakeMutBor_containsLoanMut_false hm
  | copy _ hc => exact copyValEnv_containsLoanMut_false_ag hc ℓ
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => simpa [LLBCSharp.Val.containsLoanMut] using ih
  | pair _ _ _ ih₀ ih₁ => simp [LLBCSharp.Val.containsLoanMut, ih₀, ih₁]

private theorem evalRvalEnv_containsLoanMut_false_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : LLBCSharp.EvalRvalEnv m S₀ rv v S₁)
    (ℓ : LLBCSharp.Loan) : v.containsLoanMut ℓ = Bool.false := by
  cases h with
  | op hop => exact evalOpEnv_containsLoanMut_false_ag hop ℓ
  | mutBorrow _ _ hc _ _ _ _ => exact canTakeMutBor_containsLoanMut_false hc
  | _ => rfl

private theorem state_update_mono_containsLoan_ag {ℓ : LLBCSharp.Loan} :
    ∀ {h : LLBCSharp.Hole} {Ω Ω' : LLBCSharp.State} {u w : LLBCSharp.Val},
      Ω.lookup h = some u → Ω.update h w = some Ω' → h.UniqueAbsIn Ω →
      (u.containsLoan ℓ = Bool.true → w.containsLoan ℓ = Bool.true) →
      Ω.containsLoan ℓ → Ω'.containsLoan ℓ
  | .id id_r, Ω, Ω', u, w, hl, hu, _, hmono, hc => by
    simp only [LLBCSharp.State.lookup] at hl
    simp only [LLBCSharp.State.update, Option.some.injEq] at hu; subst hu
    rcases hc with ⟨id', z, hz, hzc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hl] at hz; cases hz
        exact Or.inl ⟨id', w, LLBCSharp.State.set_self _ _ _, hmono hzc⟩
      · exact Or.inl ⟨id', z, by rw [LLBCSharp.State.set_ne _ _ heq]; exact hz, hzc⟩
    · exact Or.inr habs
  | .abs absId idx, Ω, Ω', u, w, hl, hu, huniq, hmono, hc => by
    dsimp only [LLBCSharp.State.lookup, LLBCSharp.State.update] at hl hu
    cases hf : Ω.findAbs? absId with
    | none => rw [hf] at hl; cases hl
    | some A =>
      rw [hf] at hl hu; dsimp only at hl hu
      cases hidx : A.vals[idx]? with
      | none => rw [hidx] at hl; cases hl
      | some z₀ =>
        rw [hidx, Option.some.injEq] at hl; subst hl
        have hu_eq : Ω.updateAbsVals absId (A.vals.set idx w) = Ω' := by
          split at hu
          · exact Option.some.inj hu
          · cases hu
        subst hu_eq
        rcases hc with henv | ⟨B, hB, hBc⟩
        · exact Or.inl henv
        · by_cases hb : (B.absId == absId) = Bool.true
          · have hAB : A = B := (eq_of_find?_of_countP_le_one hf huniq hB hb).symm
            subst hAB
            simp only [LLBCSharp.RegionAbs.containsLoan, List.any_eq_true] at hBc
            obtain ⟨y, hy_mem, hyc⟩ := hBc
            obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hy_mem
            have hmem' : ({ A with vals := A.vals.set idx w } : LLBCSharp.RegionAbs) ∈
                (Ω.updateAbsVals absId (A.vals.set idx w)).abs := by
              simp only [LLBCSharp.State.updateAbsVals]
              exact List.mem_map.mpr ⟨A, hB, by simp [hb]⟩
            refine Or.inr ⟨_, hmem', List.any_eq_true.mpr ?_⟩
            have hj_len : j < (A.vals.set idx w).length := by simp [hj_lt]
            refine ⟨(A.vals.set idx w)[j], List.getElem_mem hj_len, ?_⟩
            by_cases hji : j = idx
            · subst hji
              have hz_eq : A.vals[j] = z₀ := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hidx)
              rw [List.getElem_set_self]; exact hmono (hz_eq ▸ hyc)
            · rw [List.getElem_set_ne (Ne.symm hji)]; exact hyc
          · refine Or.inr ⟨B, ?_, hBc⟩
            simp only [LLBCSharp.State.updateAbsVals]
            exact List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hb]⟩
  | .step h₀ δ, Ω, Ω', u, w, hl, hu, huniq, hmono, hc => by
    cases δ <;> simp only [LLBCSharp.State.lookup] at hl <;> simp only [LLBCSharp.State.update] at hu
    all_goals
      rcases hm : Ω.lookup h₀ with _ | p <;> rw [hm] at hl hu
      · cases hl
      · cases p <;> cases hl
        refine state_update_mono_containsLoan_ag hm hu huniq ?_ hc
        simp only [LLBCSharp.Val.containsLoan, Bool.or_eq_true]
        first | exact Or.imp_left hmono | exact Or.imp_right hmono | exact hmono

private theorem evalRvalEnv_containsLoan_sub_ag {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} (h : LLBCSharp.EvalRvalEnv m S₀ rv v S₁)
    {ℓ : LLBCSharp.Loan} (hc : S₀.Ω.containsLoan ℓ) :
    S₁.Ω.containsLoan ℓ ∨ v.containsLoan ℓ = Bool.true := by
  cases h with
  | op hop => exact EvalOpEnv.containsLoan_sub hop hc
  | mutBorrow hr hl _ _ hu _ _ =>
    dsimp only [LLBCSharp.EnvState.stepTo]
    have hnotAbs := hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide))
    obtain ⟨id_r, vh, v_root, v_root', _, hid, hv_lk, hv_upd, hΩ'⟩ := stateUpdate_hole_env hnotAbs hl hu
    subst hΩ'
    rcases hc with ⟨id', w, hw, hwc⟩ | habs
    · by_cases heq : id' = id_r
      · subst heq; rw [hid] at hw; cases hw
        rcases val_containsLoan_lookup_or_update hv_lk hv_upd hwc with hc' | hu_c
        · exact Or.inl (Or.inl ⟨id', v_root', LLBCSharp.State.set_self _ _ _, hc'⟩)
        · exact Or.inr (by simp [LLBCSharp.Val.containsLoan, hu_c])
      · exact Or.inl (Or.inl ⟨id', w, by rw [LLBCSharp.State.set_ne _ _ heq]; exact hw, hwc⟩)
    · exact Or.inl (Or.inr habs)
  | sharedBorrow _ hl _ hloan hu huniq =>
    refine Or.inl (state_update_mono_containsLoan_ag hl hu huniq (fun huc => ?_) hc)
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact huc
    · simp [LLBCSharp.Val.containsLoan, huc]
  | reservedBorrow hr hl _ hloan hu =>
    have huniq := LLBCSharp.Hole.uniqueAbsIn_of_insideAbs_false (Ω := S₀.Ω)
      (hole_insideAbs_false_of_root_id (ResolvePlace.root_of_ne_imm hr (by decide)))
    refine Or.inl (state_update_mono_containsLoan_ag hl hu huniq (fun huc => ?_) hc)
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact huc
    · simp [LLBCSharp.Val.containsLoan, huc]
  | unOpNeg hop | unOpNot hop | unOpNegSym _ hop _ | unOpNotSym _ hop _ =>
    exact (EvalOpEnv.containsLoan_sub hop hc).elim Or.inl (fun h2 => by cases h2)
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    rcases EvalOpEnv.containsLoan_sub h₀ hc with h1 | h2
    · exact (EvalOpEnv.containsLoan_sub h₁ h1).elim Or.inl (fun h2' => by cases h2')
    · cases h2
  | binOpArithSym _ _ h₀ h₁ i₀ i₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ i₀ i₁ _ _ _ _ =>
    rcases EvalOpEnv.containsLoan_sub h₀ hc with h1 | h2
    · rcases EvalOpEnv.containsLoan_sub h₁ h1 with h1' | h2'
      · exact Or.inl h1'
      · rw [isIntOrSymInt_containsLoan_false ℓ i₁] at h2'; cases h2'
    · rw [isIntOrSymInt_containsLoan_false ℓ i₀] at h2; cases h2

/-- General (shared-loan aware) assignment soundness. The rvalue is evaluated through the abstract
    spec `hrv` (instantiated by the general `evalRval_sound`); the overwritten `v_p` may contain
    shared loans (under `borrow^m`) and is moved to `.unnamed u`. -/
theorem stmt_assign_sound {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF] {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ S₁ : LLBCSharp.EnvState} {p : LLBCSharp.Place} {rv : LLBCSharp.Rval}
    {h : LLBCSharp.Hole} {v v_p : LLBCSharp.Val} {Ω'' : LLBCSharp.State} {u : LLBCSharp.Unnamed}
    {Φ : PL.Iris.RtVal → Iris.IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hev : LLBCSharp.EvalRvalEnv .llbcSharp S₀ rv v S₁)
    (hr : LLBCSharp.ResolvePlace S₁.Ω .mut p h) (hlook : S₁.Ω.lookup h = some v_p)
    (hv_p_ow : v_p.canOverwriteInAssign = true)
    (hupd : S₁.Ω.update h v = some Ω'') (hu_none : Ω''.get? (.unnamed u) = none)
    (hv_p_sz : v_p.sizeof = p.ty.sizeof) (hv_sz : v.sizeof = p.ty.sizeof)
    (hwf : S₀.RhoWF) (henv : EnvMatchesBMap bMap env) (huniq₁ : S₁.Ω.UniqueLoanShr)
    (hrv : (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₀.Ω.containsLoan ℓ) →
      ∀ Φ' : PL.Iris.RtVal → Iris.IProp GF,
        ⊢ OwnIntermWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
            f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
          EvalRvalCont E prog_hllc uMap bMap qTargets L_ext S_ext L S S₀.Ω S₀.Ω S₀.ρ rv v S₁.Ω S₁.ρ Φ' -∗
          WP (LLBC.Iris.toRuntimeRval env (ofSymbolicRval rv)) @ s ; E [{ Φ' }])
    (tmpIdx : Nat := u) :
    OwnStateWith (GF := GF) E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      (∀ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (uMap' : LLBCSharp.Unnamed → Option LLBC.Unnamed)
         (fracsEnv' loanFracsEnv' : LLBCSharp.Ident → FracMap)
         (fracsAbsReq' fracsAbsOut' : AbsId → FracMap)
         (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan) (ρ_final : LLBCSharp.HLLCEnv),
        ⌜(∀ ℓ, S₀.Ω.containsLoan ℓ → L' ℓ = L ℓ) ∧
          ({ Ω := Ω''.set (.unnamed u) v_p, ρ := ρ_final } : LLBCSharp.EnvState).RhoWF ∧
          (∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (k.substMany ρ_final) Ψ)⌝ -∗
        OwnStateWith (GF := GF) E prog_hllc L' S' uMap' bMap fracsEnv' loanFracsEnv' fracsAbsReq' fracsAbsOut'
          f_pool' qTargets ls_pool' L_ext S_ext (Ω''.set (.unnamed u) v_p) ρ_final -∗
        Φ .unit) -∗
      WP (LLBC.Iris.toRuntimeStmt env (.assign (ofSymbolicPlace p) (ofSymbolicRval rv))) @ s ; E [{ Φ }] := by
  iintro Hst HΦ
  icases OwnStateWith.keep_pure_dom $$ Hst with ⟨Hst, _, %hL_ext_dom0⟩
  ihave Hst0 : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ $$ [Hst]
  · iapply OwnStateWith.to_interm; iexact Hst
  rw [LLBC.Iris.toRuntimeStmt_assign,
    ← show (PL.Iris.EctxItem.storeR (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p))).fillItem
        (LLBC.Iris.toRuntimeRval env (ofSymbolicRval rv)) =
      (LLBC.Iris.toRuntimePlace env (ofSymbolicPlace p)).store (LLBC.Iris.toRuntimeRval env (ofSymbolicRval rv)) from rfl]
  iapply (PL.Iris.twp_bind_fillItem (.storeR _))
  iapply (hrv hL_ext_dom0 _) $$ Hst0
  unfold EvalRvalCont
  iintro %L' %S' %u_anon %v_llbc_rv %vs_rv %hv_rv %fracsEnv_rv %loanFracsEnv_rv %fracsAbsReq' %fracsAbsOut'
    %f_pool' %f_res %ls_pool' ⟨%hL', _, _, %hwp_rv⟩ #Hvc_rv Hanon Hvf_rv Hint1
  dsimp only [PL.Iris.EctxItem.fillItem]
  ihave ⟨%hv_la, Hvf_rv⟩ := ownValFrac_valLiveAgree v f_res v_llbc_rv hv_rv $$ Hvf_rv
  ihave ⟨%hv_sym, Hvf_rv⟩ := ownValFrac_containsSym_lookup? v f_res v_llbc_rv hv_rv $$ Hvf_rv
  have hv_nosh : valHasNoLoanShr v = true := evalRvalEnv_valHasNoLoanShr_ag hev
  have hv_lmut : ∀ ℓ, v.containsLoanMut ℓ = false := evalRvalEnv_containsLoanMut_false_ag hev
  have hrel : EnvStepRel S₀.Ω S₁.Ω := evalRvalEnv_envStepRel_ag hev
  have hρ_ne : ∀ y, (∀ σ, y ≠ LLBCSharp.symVar σ) → S₁.ρ.lookup? y = S₀.ρ.lookup? y :=
    fun _ hy => evalRvalEnv_lookup?_eq_of_ne_sym_ag hev hy
  have hρ_sym : ∀ σ, S₁.Ω.containsSym σ →
      S₁.ρ.lookup? (LLBCSharp.symVar σ) = S₀.ρ.lookup? (LLBCSharp.symVar σ) :=
    fun _ hc => evalRvalEnv_lookup?_symVar_eq_of_containsSym_ag hev hc
  have hρ_eq : rvalBindsSyms rv = false → S₁.ρ = S₀.ρ := evalRvalEnv_rho_eq_of_not_binds_ag hev
  have hwf₁ : S₁.RhoWF := LLBCSharp.EvalRvalEnv.preserves_rhoWF hev hwf
  obtain ⟨v_root, hroot, hv_look, hns_vh⟩ := state_lookup_var_root hr hlook
  have hroot_hole : S₁.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some v_root := by
    rw [ResolvePlace.root_of_ne_imm hr (by decide)]; exact hroot
  obtain ⟨w_root, hv_upd_sharp, hΩ''_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_hole).mp hupd
  have hΩ'' : Ω'' = S₁.Ω.set (.var p.rootVar) w_root := by
    rw [ResolvePlace.root_of_ne_imm hr (by decide)] at hΩ''_pre
    change some (S₁.Ω.set (.var p.rootVar) w_root) = some Ω'' at hΩ''_pre; cases hΩ''_pre; rfl
  have hL_ext_dom_final : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
      ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).containsLoan ℓ := by
    intro ℓ ℓ_pl hLe
    have hne_ur : LLBCSharp.Ident.var p.rootVar ≠ .unnamed u := fun hh => by cases hh
    have hget_w : ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).get? (.var p.rootVar) = some w_root := by
      rw [LLBCSharp.State.set_ne _ _ hne_ur, LLBCSharp.State.set_self]
    have hget_u : ((S₁.Ω.set (.var p.rootVar) w_root).set (.unnamed u) v_p).get? (.unnamed u) = some v_p :=
      LLBCSharp.State.set_self _ _ _
    rcases evalRvalEnv_containsLoan_sub_ag hev (hL_ext_dom0 ℓ ℓ_pl hLe) with hS₁_c | hv_c
    · rcases hS₁_c with ⟨id', val', hg', hval_c⟩ | ⟨A, hA, hAs⟩
      · by_cases hvar : id' = .var p.rootVar
        · subst hvar; rw [hroot] at hg'; cases hg'
          rcases val_containsLoan_lookup_or_update hv_look hv_upd_sharp hval_c with hw_c | hvp_c
          · exact Or.inl ⟨.var p.rootVar, w_root, hget_w, hw_c⟩
          · exact Or.inl ⟨.unnamed u, v_p, hget_u, hvp_c⟩
        · have hne_u : id' ≠ .unnamed u := fun hh => by
            subst hh; have h' := hu_none
            rw [hΩ'', LLBCSharp.State.set_ne _ _ hne_ur.symm] at h'; rw [h'] at hg'; cases hg'
          exact Or.inl ⟨id', val', (state_get?_move_of_ne_ag hne_u hvar).trans hg', hval_c⟩
      · exact Or.inr ⟨A, hA, hAs⟩
    · exact Or.inl ⟨.var p.rootVar, w_root, hget_w, val_containsLoan_of_update_rhs hv_upd_sharp hv_c⟩
  ihave #Hinv := OwnIntermWith.llbcInv $$ Hint1
  have hu_S₁ : S₁.Ω.get? (.unnamed u) = none := by
    have h' := hu_none; rw [hΩ'', LLBCSharp.State.set_ne _ _ (fun h => by cases h)] at h'; exact h'
  icases OwnIntermWith.move_root_to_unnamed_ag hroot hu_S₁ $$ Hint1 with ⟨Hx, Hclose⟩
  ihave Hx' : (∃ bi v_llbc hv_root,
      ⌜bMap p.rootVar = some bi ∧ (v_root.isBot = false → S₁.ρ.lookup? (LLBCSharp.progVar p.rootVar) = some hv_root)⌝ ∗
      (LLBC.Iris.RtLoc.block bi ↦llbc{Iris.DFrac.own 1} v_llbc) ∗
      OwnValLoanFrac L' S' S₁.ρ (fracsEnv_rv (.var p.rootVar)) (loanFracsEnv_rv (.var p.rootVar)) v_root v_llbc hv_root) $$ [Hx]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexact Hx
  icases Hx' with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hv
  let ρ_pre_fn : HLLC.Val → LLBCSharp.HLLCEnv := fun hv_p =>
    if v_p.isBot = true then S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
    else (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv
  ihave Hbr : (∃ hv_p hv_upd : HLLC.Val,
      ⌜hllcValUpdate? hv_root (holeToValHole h) hv_rv = some hv_upd ∧
        (v_p.isBot = false → hllcValLookup? hv_root (holeToValHole h) = some hv_p) ∧
        (rvalBindsSyms rv = true →
          (∀ σ, σ ∈ v.allSyms → (LLBCSharp.bindValSymsEnv v hv_rv (ρ_pre_fn hv_p)).lookup? (LLBCSharp.symVar σ) = S₁.ρ.lookup? (LLBCSharp.symVar σ)) ∧
          (∀ y, (∀ σ, σ ∈ v.allSyms → y ≠ LLBCSharp.symVar σ) → (LLBCSharp.bindValSymsEnv v hv_rv (ρ_pre_fn hv_p)).lookup? y = (ρ_pre_fn hv_p).lookup? y)) ∧
        (∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
          HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
            HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).set (LLBCSharp.progVar p.rootVar) hv_upd)) Ψ)⌝ ∗
      OwnValFrac L' S' S₁.ρ f_res v v_llbc_rv hv_rv) $$ [Hvf_rv]
  · by_cases hbot : v_p.isBot = true
    · have hpre_eq : ρ_pre_fn hv_root = S₀.ρ.set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv := ite_eq_left hbot
      ihave ⟨%hbind, Hvf_rv⟩ := ownValFrac_bindValSymsEnv_agree v f_res v_llbc_rv hv_rv (ρ_pre_fn hv_root) $$ Hvf_rv
      by_cases hrbot : v_root.isBot = true
      · have hh_here : holeToValHole h = .here := by
          cases hvh : holeToValHole h with | here => rfl | step vh' δ =>
            cases v_root with | bot τr => rw [hvh, val_lookup_bot_step] at hv_look; cases hv_look | _ => cases hrbot
        obtain ⟨τp, hp_var, _⟩ := resolvePlace_mut_here_eq_var hr hh_here
        have htmp : (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root)).lookup? (LLBCSharp.tmpAssnVar tmpIdx) = some hv_rv := by
          rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun _ => hbind.2) (tmpAssnVar_ne_symVar tmpIdx), hpre_eq, LLBCSharp.HLLCEnv.lookup?_set]; simp
        have hwp_upd : ∀ Ψ : HLLC.Iris.Post GF, HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translatePlaceUpdate S₀.Ω p (.var (LLBCSharp.tmpAssnVar tmpIdx))).substMany (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root))) Ψ = iprop(|={E}=> Ψ (.val hv_rv)) := fun Ψ => by
          rw [hp_var]; dsimp only [LLBCSharp.translatePlaceUpdate]; dsimp only [HLLC.Iris.wpM]; rw [substMany_var_of_lookup?_some htmp, HLLC.Iris.wpWith_val]
        have hwp_f : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root)).set (LLBCSharp.progVar p.rootVar) hv_rv)) Ψ :=
          fun k Ψ => by rw [hpre_eq]; exact wp_substMany_applyAssignHLLC_isBot (u := u) (k := k) hbot hwp_rv (fun _ => hv_la) (by rw [← hpre_eq]; exact hwp_upd) Ψ
        iexists hv_root, hv_rv; isplitl []
        · ipureintro; refine ⟨by rw [hh_here]; rfl, ?_, fun _ => hbind, hwp_f⟩
          intro hf; rw [hbot] at hf; cases hf
        · iexact Hvf_rv
      · have hρ_r := hρ_root (Bool.eq_false_iff.mpr hrbot)
        obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := assign_translate_upd_ag (GF := GF) (E := E) (prog_hllc := prog_hllc)
          hm_root (ρ_pre := ρ_pre_fn hv_root) hrel hρ_ne hρ_sym hr hroot hρ_r
          (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_progVar tmpIdx p.rootVar).symm])
          (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_left rfl])
          (fun σ => by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_symVar tmpIdx σ).symm]) (fun _ => hbind)
        have hwp_f : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
            HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
              HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_root)).set (LLBCSharp.progVar p.rootVar) hv_upd)) Ψ :=
          fun k Ψ => by rw [hpre_eq]; exact wp_substMany_applyAssignHLLC_isBot (u := u) (k := k) hbot hwp_rv (fun _ => hv_la) (by rw [← hpre_eq]; exact hwp_upd) Ψ
        iexists hv_root, hv_upd; isplitl []
        · ipureintro; refine ⟨hhu_upd, ?_, fun _ => hbind, hwp_f⟩
          intro hf; rw [hbot] at hf; cases hf
        · iexact Hvf_rv
    · have hv_p_nb : v_p.isBot = false := Bool.eq_false_iff.mpr hbot
      have hρ_r := hρ_root (val_isBot_false_of_lookup hv_look hv_p_nb)
      have hv_strip : v_p.stripLoans = v_p := by cases v_p with | loanShr _ _ => simp [LLBCSharp.Val.canOverwriteInAssign, LLBCSharp.Val.hasOuterLoan] at hv_p_ow | _ => rfl
      have hv_no_lm : ∀ ℓ τ, v_p.stripLoans ≠ .loanMut ℓ τ := fun ℓ τ heq => by rw [hv_strip] at heq; subst heq; cases hv_p_ow
      obtain ⟨hv_p, hhu_p, hwp_p⟩ := ValMatchesLLBC.translatePlace_of_envStepRel (GF := GF) E prog_hllc hm_root
        hrel hr (by decide) hroot hlook (by rw [hv_strip]; exact hv_p_nb) hv_no_lm
        (by rw [← hρ_ne _ (LLBCSharp.progVar_ne_symVar p.rootVar)]; exact hρ_r) hρ_r
        (fun σ hs => (hρ_sym σ hs).symm)
      have hpre_eq : ρ_pre_fn hv_p = (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv := ite_eq_right hbot
      ihave ⟨%hbind, Hvf_rv⟩ := ownValFrac_bindValSymsEnv_agree v f_res v_llbc_rv hv_rv (ρ_pre_fn hv_p) $$ Hvf_rv
      obtain ⟨hv_upd, hhu_upd, hwp_upd⟩ := assign_translate_upd_ag (GF := GF) (E := E) (prog_hllc := prog_hllc)
        hm_root (ρ_pre := ρ_pre_fn hv_p) hrel hρ_ne hρ_sym hr hroot hρ_r
        (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_progVar tmpIdx p.rootVar).symm, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (LLBCSharp.progVar_ne_anonVar p.rootVar u)])
        (by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_left rfl])
        (fun σ => by rw [hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_symVar tmpIdx σ).symm, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (symVar_ne_anonVar σ u)]) (fun _ => hbind)
      have hwp_rv' : ∀ Ψ : HLLC.Iris.Post GF, HLLC.Iris.wpM E prog_hllc ((LLBCSharp.translateRval S₀.Ω rv).substMany (S₀.ρ.set (LLBCSharp.anonVar u) hv_p)) Ψ = iprop(|={E}=> Ψ (.val hv_rv)) := fun Ψ => by
        rw [substMany_set_of_hasVar_false (hasVar_anonVar_translateRval S₀.Ω rv u)]; exact hwp_rv Ψ
      have hwp_f : ∀ (k : HLLC.Expr) (Ψ : HLLC.Iris.Post GF),
          HLLC.Iris.wpM E prog_hllc ((applyAssignHLLC S₀.Ω p rv v v_p u k tmpIdx).substMany S₀.ρ) Ψ =
            HLLC.Iris.wpM E prog_hllc (k.substMany ((applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).set (LLBCSharp.progVar p.rootVar) hv_upd)) Ψ :=
        fun k Ψ => by rw [hpre_eq]; exact wp_substMany_applyAssignHLLC_notBot (k := k) hv_p_nb hwp_p hwp_rv' (fun _ => hv_la) (by rw [← hpre_eq]; exact hwp_upd) Ψ
      iexists hv_p, hv_upd; isplitl []; · ipureintro; refine ⟨hhu_upd, fun _ => hhu_p, fun _ => hbind, hwp_f⟩
      · iexact Hvf_rv
  icases Hbr with ⟨%hv_p, %hv_upd, ⟨%hhu_upd, %hhu_p, %hbind, %hwp_final⟩, Hvf_rv⟩
  obtain ⟨_, _, hno_tmp, hρ_sym_all, hρ_id, hρ_back, hwf_final⟩ :=
    assign_rho_final_props_ag hρ_ne hρ_sym hρ_eq hwf₁ hroot hv_look hv_upd_sharp hΩ'' hu_none hv_sym hbind (hv_upd := hv_upd)
  let ρ_final := (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).set (LLBCSharp.progVar p.rootVar) hv_upd
  have hρ_anon : v_p.isBot = false → ρ_final.lookup? (LLBCSharp.anonVar u) = some hv_p := fun hnb => by
    have hpre_eq : ρ_pre_fn hv_p = (S₀.ρ.set (LLBCSharp.anonVar u) hv_p).set (LLBCSharp.tmpAssnVar tmpIdx) hv_rv := by simp [ρ_pre_fn, hnb]
    rw [show ρ_final.lookup? (LLBCSharp.anonVar u) = (applyAssignHLLCSymEnv rv v hv_rv (ρ_pre_fn hv_p)).lookup? (LLBCSharp.anonVar u) from by
      simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set, (LLBCSharp.progVar_ne_anonVar p.rootVar u).symm]]
    rw [applyAssignHLLCSymEnv_lookup?_of_ne_sym (fun hrv => (hbind hrv).2) (fun σ => (symVar_ne_anonVar σ u).symm),
      hpre_eq, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_right (tmpAssnVar_ne_anonVar tmpIdx u).symm, LLBCSharp.HLLCEnv.lookup?_set, ite_eq_left rfl]
  subst hΩ''
  iapply (stmt_assign_finish_ag hsub hr hlook hupd huniq₁ hroot hv_look hns_vh hv_p_ow hv_nosh hv_lmut hv_upd_sharp hu_none
    hv_p_sz hv_sz hb (henv.lookup hb) hhu_upd hhu_p hρ_anon
    (by simp [ρ_final, LLBCSharp.HLLCEnv.lookup?_set]) hno_tmp
    (fun σ hnfr => hρ_sym_all σ (Or.inl (Classical.not_not.mp hnfr))) (fun σ hc => hρ_sym_all σ (Or.inr hc))
    hρ_id hρ_back hL_ext_dom_final) $$ [HΦ] Hinv Hvc_rv Hanon Hvf_rv Hpt Hv Hclose
  iintro %uMap' %fracsEnv' %loanFracsEnv' Hst_out
  iapply HΦ $$ %L' %S' %uMap' %fracsEnv' %loanFracsEnv' %fracsAbsReq' %fracsAbsOut' %f_pool' %ls_pool' %ρ_final [] Hst_out
  ipureintro; exact ⟨hL', hwf_final, hwp_final⟩

end GeneralAssign

/-! ## Section 12c: `evalRval_shrBorrow_sound` (shared / reserved borrows) -/

section GeneralShrBorrowMain

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HLLC.Iris.HasMagicSpecs GF]

private theorem evalVal_of_canTakeImmBor_match {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {qTargets : FracMap} {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    (hagree : ShrCtxLocalEvalAgree qTargets Ω ρ S) :
    ∀ {v : LLBCSharp.Val} {u_pl : LLBC.Val} {hu : HLLC.Val},
      v.canTakeImmBor = Bool.true →
      (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none) →
      ValMatchesLLBC L S ρ v u_pl hu → LLBCSharp.EvalVal Ω ρ v (some hu)
  | .lit l, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .lit l
  | .rawPtr bi off τ, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .rawPtr bi off τ
  | .sym σ τ, _, _, _, _, hm => by rw [← hm.1]; exact .sym σ τ
  | .left v₀ τ₁, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .left τ₁ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm₀)
  | .right v₁ τ₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₁⟩
    exact .right τ₀ (evalVal_of_canTakeImmBor_match (v := v₁) hagree hcan hqv hm₁)
  | .pair v₀ v₁, _, _, hcan, hqv, hm => by
    simp only [LLBCSharp.Val.canTakeImmBor, Bool.and_eq_true] at hcan
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    exact .pair (evalVal_of_canTakeImmBor_match hagree hcan.1
        (fun ℓ' hc => hqv ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, hc])) hm₀)
      (evalVal_of_canTakeImmBor_match hagree hcan.2
        (fun ℓ' hc => hqv ℓ' (by simp [LLBCSharp.Val.containsBorrowShrRes, hc])) hm₁)
  | .borrowShr ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [LLBCSharp.Val.containsBorrowShrRes])) hs
    exact .borrowShr τ₀ hfw hew
  | .borrowRes ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [LLBCSharp.Val.containsBorrowShrRes])) hs
    exact .borrowRes τ₀ hfw hew
  | .borrowMut ℓ₀ v₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, hm₀⟩
    exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm₀)
  | .loanShr ℓ₀ v₀, _, _, hcan, hqv, hm =>
    .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match (v := v₀) hagree hcan hqv hm.2)
  | .bot _, _, _, hcan, _, _ | .loanMut _ _, _, _, hcan, _, _ | .ignored _, _, _, hcan, _, _ => by
    simp [LLBCSharp.Val.canTakeImmBor] at hcan

omit [HLLC.Iris.HasMagicSpecs GF] in
private theorem shrTokBag_deposit_fresh_single {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {f_pool : FracMap} {ls_pool : List LLBCSharp.Loan} (ℓ : LLBCSharp.Loan) {ℓ_pl : LLBC.Loan}
    {a : PL.Addr} {u_pl : LLBC.Val} {hu : HLLC.Val} {q : ShrFrac}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL_ℓ : L' ℓ = ℓ_pl) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_pl, hu)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ') :
    let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    shrTokBag (GF := GF) L S f_pool ls_pool -∗
      shrLoanTokFrac ℓ_pl q u_pl -∗ (ℓ_pl ↦addr a) -∗
      shrTokBag L' S' ((FracMap.single ℓ q).add f_pool')
        (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool) := by
  intro f_pool'
  iintro Hpool Hshr Haddr
  icases shrTokBag_extract_opt L S ℓ hls hcov $$ Hpool with ⟨_, Hpool₀⟩
  ihave Hpool₁ : shrTokBag (GF := GF) L' S f_pool' ls_pool $$ [Hpool₀]
  · iapply (shrTokBag_congr_loanMap fun ℓ' _ his =>
      (hL_ne ℓ' (by
        rintro rfl
        change (if (ℓ' == ℓ') = Bool.true then (none : Option ShrFrac) else f_pool ℓ').isSome = Bool.true at his
        simp at his)).symm) $$ Hpool₀
  ihave Hpool₂ : shrTokBag (GF := GF) L' S' f_pool' ls_pool $$ [Hpool₁]
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ his =>
      (hS_ne ℓ' (by
        rintro rfl
        change (if (ℓ' == ℓ') = Bool.true then (none : Option ShrFrac) else f_pool ℓ').isSome = Bool.true at his
        simp at his)).symm) $$ Hpool₁
  ihave Hopt : optShrTok (GF := GF) L' S' ℓ (some q) $$ [Hshr Haddr]
  · dsimp only [optShrTok]; iexists a, u_pl, hu
    isplitl []; · ipureintro; exact hS_ℓ
    · rw [hL_ℓ]; iframe Hshr Haddr
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' his =>
    hcov ℓ' (by by_cases he : ℓ' = ℓ <;> simp_all [f_pool'])
  iapply (shrTokBag_deposit_single L' S' ℓ q hls hcov') $$ [Hopt Hpool₂]
  iframe Hopt Hpool₂

private theorem evalVal_update_sub {Ω : LLBCSharp.State} {ρ : HLLCEnv} :
    ∀ {vh : LLBCSharp.ValHole} {z z' p p' : LLBCSharp.Val} {hv? : Option HLLC.Val},
      z.lookup vh = some p → z.update vh p' = some z' →
      (∀ hv_p?, LLBCSharp.EvalVal Ω ρ p hv_p? → LLBCSharp.EvalVal Ω ρ p' hv_p?) →
      LLBCSharp.EvalVal Ω ρ z hv? → LLBCSharp.EvalVal Ω ρ z' hv?
  | .here, _, _, _, _, _, hlk, hup, hp, hev => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hup
    subst hlk; subst hup; exact hp _ hev
  | .step vh₀ δ, z, _, _, p', _, hlk, hup, hp, hev => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> simp only [LLBCSharp.Val.update] at hup
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      exact evalVal_update_sub hq hup (fun _ h => by cases h; exact .pair (hp _ ‹_›) ‹_›) hev
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      exact evalVal_update_sub hq hup (fun _ h => by cases h; exact .pair ‹_› (hp _ ‹_›)) hev
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      exact evalVal_update_sub hq hup (fun _ h => by cases h; exact .left _ (hp _ ‹_›)) hev
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      exact evalVal_update_sub hq hup (fun _ h => by cases h; exact .right _ (hp _ ‹_›)) hev
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      exact evalVal_update_sub hq hup (fun _ h => by cases h; exact .borrowMut _ (hp _ ‹_›)) hev
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      exact evalVal_update_sub hq hup (fun _ h => by cases h; exact .loanShr _ (hp _ ‹_›)) hev

private theorem evalVal_congr_wrapLoanShr {Ω Ω' : LLBCSharp.State} {ρ : HLLCEnv}
    {v : LLBCSharp.Val} {ℓ : LLBCSharp.Loan}
    (hfresh : Ω.FreshLoan ℓ) (_hu : Ω.UniqueLoanShr)
    (hne_find : ∀ ℓ', ℓ' ≠ ℓ → ∀ w, Ω.findSharedLoanVal? ℓ' = some w →
      ∃ w', Ω'.findSharedLoanVal? ℓ' = some w' ∧
        (w' = w ∨ ∃ vh_w, w.lookup vh_w = some v ∧ w.update vh_w (.loanShr ℓ v) = some w'))
    {z : LLBCSharp.Val} {hv? : Option HLLC.Val}
    (hc : z.containsBorrowShrRes ℓ = Bool.false) (hev : LLBCSharp.EvalVal Ω ρ z hv?) :
    LLBCSharp.EvalVal Ω' ρ z hv? := by
  have hws_not_of : ∀ {ℓ' w_s}, Ω.findSharedLoanVal? ℓ' = some w_s → w_s.containsBorrowShrRes ℓ = Bool.false := by
    intro ℓ' w_s hfind
    cases hcw : w_s.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      exact False.elim (hfresh (containsLoan_of_containsBorrowShrRes_state
        (containsBorrowShrRes_of_findSharedLoanVal? hfind hcw)))
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ' τ => exact .loanMut ℓ' τ
  | ignored τ => exact .ignored τ
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hc
    exact .pair (ih₀ hc.1) (ih₁ hc.2)
  | left τ _ ih => exact .left τ (ih hc)
  | right τ _ ih => exact .right τ (ih hc)
  | borrowMut ℓ' _ ih => exact .borrowMut ℓ' (ih hc)
  | loanShr ℓ' _ ih => exact .loanShr ℓ' (ih hc)
  | @borrowShr ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [LLBCSharp.Val.containsBorrowShrRes] at hc
    obtain ⟨w', hf', hcase⟩ := hne_find ℓ' hne w_s hfind
    have ih' := ih (hws_not_of hfind)
    exact .borrowShr τ hf' (hcase.elim (fun he => he ▸ ih')
      fun ⟨_, hlk, hup⟩ => evalVal_update_sub hlk hup (fun _ h => .loanShr ℓ h) ih')
  | @borrowRes ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [LLBCSharp.Val.containsBorrowShrRes] at hc
    obtain ⟨w', hf', hcase⟩ := hne_find ℓ' hne w_s hfind
    have ih' := ih (hws_not_of hfind)
    exact .borrowRes τ hf' (hcase.elim (fun he => he ▸ ih')
      fun ⟨_, hlk, hup⟩ => evalVal_update_sub hlk hup (fun _ h => .loanShr ℓ h) ih')

private theorem valMatchesLLBC_update_same {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {ρ : HLLCEnv}
    {z : LLBCSharp.Val} {u_z : LLBC.Val} {hv_z : HLLC.Val} (hm : ValMatchesLLBC L S ρ z u_z hv_z) :
    ∀ {vh : LLBCSharp.ValHole} {p p' z' : LLBCSharp.Val},
      z.lookup vh = some p → z.update vh p' = some z' →
      (∀ u_p hv_p, u_z.lookup (stripShrValHole vh) = some u_p → hllcValLookup? hv_z vh = some hv_p →
        ValMatchesLLBC L S ρ p u_p hv_p → ValMatchesLLBC L S ρ p' u_p hv_p) →
      ValMatchesLLBC L S ρ z' u_z hv_z
  | .here, _, _, _, hlk, hup, hp => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hup
    subst hlk; subst hup; exact hp u_z hv_z rfl rfl hm
  | .step vh₀ δ, _, p', _, hlk, hup, hp => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> simp only [LLBCSharp.Val.update] at hup
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine valMatchesLLBC_update_same hm hq hup fun _ _ hql hqh hqm => ?_
      rcases hqm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
      exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hp u₀ hv₀
        (by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hql]) (by simp [hllcValLookup?, hqh]) hm₀, hm₁⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine valMatchesLLBC_update_same hm hq hup fun _ _ hql hqh hqm => ?_
      rcases hqm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
      exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hp u₁ hv₁
        (by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hql]) (by simp [hllcValLookup?, hqh]) hm₁⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine valMatchesLLBC_update_same hm hq hup fun _ _ hql hqh hqm => ?_
      rcases hqm with ⟨u₀, τ₁, hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₁, hv₀, rfl, hsz, rfl, hp u₀ hv₀
        (by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hql]) (by simp [hllcValLookup?, hqh]) hm₀⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine valMatchesLLBC_update_same hm hq hup fun _ _ hql hqh hqm => ?_
      rcases hqm with ⟨u₀, τ₀, hv₀, rfl, hsz, rfl, hm₀⟩
      exact ⟨u₀, τ₀, hv₀, rfl, hsz, rfl, hp u₀ hv₀
        (by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hql]) (by simp [hllcValLookup?, hqh]) hm₀⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine valMatchesLLBC_update_same hm hq hup fun _ hv_p hql hqh hqm => ?_
      rcases hqm with ⟨u₀, rfl, hm₀⟩
      exact ⟨u₀, rfl, hp u₀ hv_p
        (by simp [stripShrValHole, LLBC.Val.lookup, toLLBCValStep, hql]) (by simp [hllcValLookup?, hqh]) hm₀⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine valMatchesLLBC_update_same hm hq hup fun u_p hv_p hql hqh hqm => ?_
      exact ⟨hqm.1, hp u_p hv_p (by simpa [stripShrValHole] using hql) (by simp [hllcValLookup?, hqh]) hqm.2⟩

private def WrapLoanShrFindRel (ℓ ℓ' : LLBCSharp.Loan) (v z z' : LLBCSharp.Val)
    (vh : LLBCSharp.ValHole) : Prop :=
  z'.findSharedLoan? ℓ' = z.findSharedLoan? ℓ' ∨
    ∃ w w' vh_anc vh_w,
      vh = (vh_anc.step .loanShr).append vh_w ∧
      z.lookup vh_anc = some (.loanShr ℓ' w) ∧
      z.findSharedLoan? ℓ' = some w ∧
      z'.findSharedLoan? ℓ' = some w' ∧
      w.lookup vh_w = some v ∧
      w.update vh_w (.loanShr ℓ v) = some w'

private theorem valHole_append_assoc_local (a b : LLBCSharp.ValHole) :
    ∀ c : LLBCSharp.ValHole, (a.append b).append c = a.append (b.append c)
  | .here => rfl
  | .step c δ => by simp [LLBCSharp.ValHole.append, valHole_append_assoc_local a b c]

private theorem val_findSharedLoan?_wrap_step {ℓ ℓ' : LLBCSharp.Loan} {v : LLBCSharp.Val} :
    ∀ {vh : LLBCSharp.ValHole} {z z' p p' : LLBCSharp.Val} {vh_p : LLBCSharp.ValHole},
      z.lookup vh = some p → z.update vh p' = some z' →
      p.lookup vh_p = some v → p.update vh_p (.loanShr ℓ v) = some p' →
      WrapLoanShrFindRel ℓ ℓ' v p p' vh_p →
      WrapLoanShrFindRel ℓ ℓ' v z z' (vh.append vh_p)
  | .here, _, _, _, _, _, hlk, hup, _, _, hrel => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hup
    subst hlk; subst hup
    have hhere : ∀ c : LLBCSharp.ValHole, LLBCSharp.ValHole.here.append c = c := by
      intro c; induction c <;> simp [LLBCSharp.ValHole.append, *]
    rwa [hhere]
  | .step vh₀ δ, z, _, p, p', vh_p, hlk, hup, hplk, hpup, hrel => by
    have hassoc : (vh₀.step δ).append vh_p = vh₀.append ((LLBCSharp.ValHole.here.step δ).append vh_p) :=
      valHole_append_assoc_local vh₀ (.step .here δ) vh_p
    rw [hassoc]
    have hstep_lk : ∀ {q₀ : LLBCSharp.Val}, q₀.lookup (.step .here δ) = some p →
        q₀.lookup ((LLBCSharp.ValHole.here.step δ).append vh_p) = some v :=
      fun hs => by rw [val_lookup_append hs, hplk]
    have hstep_up : ∀ {q₀ q₀' : LLBCSharp.Val}, q₀.lookup (.step .here δ) = some p →
        q₀.update (.step .here δ) p' = some q₀' →
        q₀.update ((LLBCSharp.ValHole.here.step δ).append vh_p) (.loanShr ℓ v) = some q₀' :=
      fun hs hu => by rw [val_update_append hs hpup]; exact hu
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> simp only [LLBCSharp.Val.update] at hup
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, heq])
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .fst).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_local]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla],
          by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hfp],
          by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hfp'], hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      rename_i v₀
      refine val_findSharedLoan?_wrap_step hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      cases hf₀ : v₀.findSharedLoan? ℓ' with
      | some w₀ => exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀])
      | none =>
        rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
        · exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, heq])
        · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .snd).append vh_a, vh_w,
            by rw [hvh, ← valHole_append_assoc_local]; rfl,
            by rw [val_lookup_append (u := p) rfl, hla],
            by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, hfp],
            by simp [LLBCSharp.Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, Option.orElse, hf₀, hfp'], hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simpa [LLBCSharp.Val.findSharedLoan?] using heq)
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .left).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_local]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla], hfp, hfp', hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simpa [LLBCSharp.Val.findSharedLoan?] using heq)
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .right).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_local]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla], hfp, hfp', hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      refine val_findSharedLoan?_wrap_step hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
      · exact .inl (by simpa [LLBCSharp.Val.findSharedLoan?] using heq)
      · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .borrowMut).append vh_a, vh_w,
          by rw [hvh, ← valHole_append_assoc_local]; rfl,
          by rw [val_lookup_append (u := p) rfl, hla], hfp, hfp', hwl, hwu⟩
    · rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup; · cases hlk
      cases q <;> cases hlk
      rename_i ℓ₀
      refine val_findSharedLoan?_wrap_step hq hup (hstep_lk rfl) (hstep_up rfl rfl) ?_
      by_cases he : ℓ₀ = ℓ'
      · subst he
        exact .inr ⟨p, p', .here, vh_p, rfl, rfl,
          by simp [LLBCSharp.Val.findSharedLoan?], by simp [LLBCSharp.Val.findSharedLoan?], hplk, hpup⟩
      · rcases hrel with heq | ⟨w, w', vh_a, vh_w, hvh, hla, hfp, hfp', hwl, hwu⟩
        · exact .inl (by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne he, heq])
        · exact .inr ⟨w, w', (LLBCSharp.ValHole.here.step .loanShr).append vh_a, vh_w,
            by rw [hvh, ← valHole_append_assoc_local]; rfl,
            by rw [val_lookup_append (u := p) rfl, hla],
            by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne he, hfp],
            by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne he, hfp'], hwl, hwu⟩

private theorem val_findSharedLoan?_wrapLoanShr {ℓ ℓ' : LLBCSharp.Loan} {z z' v : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} (hne : ℓ' ≠ ℓ)
    (hlk : z.lookup vh = some v) (hup : z.update vh (.loanShr ℓ v) = some z') :
    WrapLoanShrFindRel ℓ ℓ' v z z' vh := by
  simpa [LLBCSharp.ValHole.append] using
    val_findSharedLoan?_wrap_step (vh_p := .here) hlk hup rfl rfl
      (.inl (by simp [LLBCSharp.Val.findSharedLoan?, beq_false_of_ne hne.symm]))

private theorem valHole_loanShr_prefix_cmp {vh₁ vh₂ : LLBCSharp.ValHole} :
    ∀ {r₁ r₂ : LLBCSharp.ValHole},
      (vh₁.step .loanShr).append r₁ = (vh₂.step .loanShr).append r₂ →
      (vh₁ = vh₂ ∧ r₁ = r₂) ∨
        (∃ mid, vh₁ = (vh₂.step .loanShr).append mid ∧ r₂ = (mid.step .loanShr).append r₁) ∨
        (∃ mid, vh₂ = (vh₁.step .loanShr).append mid ∧ r₁ = (mid.step .loanShr).append r₂)
  | .here, .here, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    exact .inl ⟨h.1, rfl⟩
  | .here, .step r₂ δ₂, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .inr (.inl ⟨r₂, rfl, rfl⟩)
  | .step r₁ δ₁, .here, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨h₁, rfl⟩; exact .inr (.inr ⟨r₁, h₁.symm, rfl⟩)
  | .step r₁ δ₁, .step r₂ δ₂, h => by
    simp only [LLBCSharp.ValHole.append, LLBCSharp.ValHole.step.injEq] at h
    rcases h with ⟨h₁₂, rfl⟩
    rcases valHole_loanShr_prefix_cmp h₁₂ with ⟨rfl, rfl⟩ | ⟨mid, h₁, rfl⟩ | ⟨mid, h₂, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨mid, h₁, rfl⟩)
    · exact .inr (.inr ⟨mid, h₂, rfl⟩)

private theorem OwnIntermWith.peek_nested_loanShr_addr {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap} {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {h_loan : LLBCSharp.Hole} {vh_sub : LLBCSharp.ValHole} {ℓ_s ℓ : LLBCSharp.Loan}
    {w_s w : LLBCSharp.Val} {u_pl : LLBC.Val} {hv_s : HLLC.Val} {a_r a : PL.Addr}
    (hl_loan : Ω.lookup h_loan = some (.loanShr ℓ_s w_s))
    (hl_w : w_s.lookup vh_sub = some (.loanShr ℓ w))
    (hS_s : S ℓ_s = some (u_pl, hv_s)) :
    AbsNestedShrAddrAgree (GF := GF) L S Ω -∗
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr a_r u_pl (stripShrValHole vh_sub) a -∗
    OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ -∗
    OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ∗ (L ℓ ↦addr a) := by
  iintro #Habs_addr #Haddr_s #Hsha Hst
  cases hr_eq : h_loan.root with
  | abs absId idx =>
    have hl' := hl_loan; rw [State.lookup_eq_root_valLookup, hr_eq] at hl'
    dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl'
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hl'; cases hl'
    | some A =>
      rw [hA] at hl'; dsimp only [Option.bind] at hl'
      cases hz : A.vals[idx]? with
      | none => rw [hz] at hl'; cases hl'
      | some z =>
        rw [hz] at hl'; dsimp only [Option.bind] at hl'
        isplitl [Hst]; · iexact Hst
        unfold AbsNestedShrAddrAgree
        iapply Habs_addr $$ %A %z %w_s %w %(holeToValHole h_loan) %vh_sub %ℓ_s %ℓ %a_r %a %u_pl %hv_s
          [] Haddr_s Hsha
        ipureintro; exact ⟨List.mem_of_find?_eq_some hA, List.mem_of_getElem? hz, hl', hl_w, hS_s⟩
  | id id_r =>
    have hl' := hl_loan; rw [State.lookup_eq_root_valLookup, hr_eq] at hl'
    dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl'
    cases hg : Ω.get? id_r with
    | none => rw [hg] at hl'; cases hl'
    | some v_r =>
      rw [hg] at hl'; dsimp only [Option.bind] at hl'
      have hsuff : OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool f_held qTargets ls_pool L_ext S_ext Ω ρ ⊢
            ∃ a_s w_s_llbc hw_s a_u, ⌜S ℓ_s = some (LLBC.Val.stripShrLoans w_s_llbc, hw_s)⌝ ∗ (L ℓ_s ↦addr a_s) ∗
              LLBC.Iris.HasShrHoleAddr (GF := GF) a_s (LLBC.Val.stripShrLoans w_s_llbc) (stripShrValHole vh_sub) a_u ∗
              (L ℓ ↦addr a_u) := by
        unfold OwnIntermWith
        iintro ⟨_, _, Henv, _, _⟩
        icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hg).1 $$ Henv with ⟨Hid_r, _⟩
        icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, _, _, Hvf_r⟩
        icases (OwnValLoanFrac.lookup_loanShr_sub_acc hl' hl_w) $$ Hvf_r with
          ⟨%a_s, %w_s_llbc, %hw_s, %u_llbc, %hu_u, %q_u, %a_u, %fb_u, %fb_ctx, %fl_u, %fl_ctx,
           ⟨%hS_s', _, _, _, _, _, _⟩, #Haddr_s', #Hha_u, Hu, _⟩
        dsimp only [OwnShrPayload]
        icases Hu with ⟨%qk, %qo, %vin, %flin, _, #Haddr_ℓ, _⟩
        iexists a_s, w_s_llbc, hw_s, a_u
        isplitl []; · ipureintro; exact hS_s'
        iframe Haddr_s' Hha_u Haddr_ℓ
      icases ((BI.and_intro .rfl hsuff).trans BI.persistent_and_sep_mp) $$ Hst with
        ⟨Hst, %a_s, %w_s_llbc, %hw_s, %a_u, %hS_s', #Haddr_s', #Hha_u, #Haddr_ℓ⟩
      rw [hS_s] at hS_s'; injection hS_s' with hp; injection hp with hu_eq _
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_s Haddr_s' with %har_eq; subst har_eq
      ihave #Hha_u' : LLBC.Iris.HasShrHoleAddr (GF := GF) a_r u_pl (stripShrValHole vh_sub) a_u $$ []
      · rw [← hu_eq]; iexact Hha_u
      icases (LLBC.Iris.hasShrHoleAddr_agree (GF := GF)) $$ Hsha Hha_u' with %ha_eq; subst ha_eq
      iframe Hst Haddr_ℓ

private theorem state_set_wrapLoanShr_find_ne {Ω : LLBCSharp.State} {id_r : LLBCSharp.Ident}
    {v_r v_r' v : LLBCSharp.Val} {vh_r : LLBCSharp.ValHole} {ℓ ℓ' : LLBCSharp.Loan}
    (hg_eq : Ω.get? id_r = some v_r) (hlk : v_r.lookup vh_r = some v)
    (hvu : v_r.update vh_r (.loanShr ℓ v) = some v_r')
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id_r v_r').UniqueLoanShr) (hne : ℓ' ≠ ℓ)
    {w : LLBCSharp.Val} (hfind : Ω.findSharedLoanVal? ℓ' = some w) :
    ∃ w', (Ω.set id_r v_r').findSharedLoanVal? ℓ' = some w' ∧
      (w' = w ∨ ∃ vh_w, w.lookup vh_w = some v ∧ w.update vh_w (.loanShr ℓ v) = some w') := by
  rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
    ⟨id₀, z₀, hg₀, hfz₀⟩ | ⟨B, hB, z₀, hz₀, hfz₀⟩
  · by_cases hid : id₀ = id_r
    · subst hid; rw [hg_eq] at hg₀; cases hg₀
      rcases val_findSharedLoan?_wrapLoanShr hne hlk hvu with
        heq | ⟨w₀, w', _, vh_w, _, _, hfw₀, hfw', hwl, hwu⟩
      · exact ⟨w, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', LLBCSharp.State.set_self .., heq.trans hfz₀⟩), .inl rfl⟩
      · rw [hfz₀] at hfw₀; cases hfw₀
        exact ⟨w', (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inl ⟨id₀, v_r', LLBCSharp.State.set_self .., hfw'⟩), .inr ⟨vh_w, hwl, hwu⟩⟩
    · exact ⟨w, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
        (.inl ⟨id₀, z₀, by rwa [LLBCSharp.State.set_ne _ _ hid], hfz₀⟩), .inl rfl⟩
  · exact ⟨w, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
      (.inr ⟨B, hB, z₀, hz₀, hfz₀⟩), .inl rfl⟩

private theorem state_updateAbs_wrapLoanShr_find_ne {Ω : LLBCSharp.State} {A : RegionAbs}
    {idx : Nat} {z_r z_r' v : LLBCSharp.Val} {vh_r : LLBCSharp.ValHole} {ℓ ℓ' : LLBCSharp.Loan}
    (hall : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hlk : z_r.lookup vh_r = some v) (hvu : z_r.update vh_r (.loanShr ℓ v) = some z_r')
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hne : ℓ' ≠ ℓ) :
    let Ω' := Ω.updateAbsVals A.absId (A.vals.set idx z_r')
    (∀ w, Ω.findSharedLoanVal? ℓ' = some w →
      ∃ w', Ω'.findSharedLoanVal? ℓ' = some w' ∧
        (w' = w ∨ ∃ vh_w, w.lookup vh_w = some v ∧ w.update vh_w (.loanShr ℓ v) = some w')) ∧
    (∀ w', Ω'.findSharedLoanVal? ℓ' = some w' →
      Ω.findSharedLoanVal? ℓ' = some w' ∨
        ∃ w vh_anc vh_w,
          vh_r = (vh_anc.step .loanShr).append vh_w ∧
          z_r.lookup vh_anc = some (.loanShr ℓ' w) ∧
          Ω.findSharedLoanVal? ℓ' = some w ∧
          w.lookup vh_w = some v ∧ w.update vh_w (.loanShr ℓ v) = some w') := by
  intro Ω'
  obtain ⟨hlt, hget_zr⟩ := List.getElem?_eq_some_iff.mp hidx
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hmemA' : { A with vals := A.vals.set idx z_r' } ∈ Ω'.abs :=
    List.mem_map.mpr ⟨A, hmemA, by simp⟩
  have hmem_zr' : z_r' ∈ A.vals.set idx z_r' := by
    have hlt' : idx < (A.vals.set idx z_r').length := by simp [hlt]
    have h1 := List.getElem_mem hlt'; rwa [List.getElem_set_self] at h1
  constructor
  · intro w hfind
    rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
      hE | ⟨B, hB, z₀, hz₀, hfz₀⟩
    · exact ⟨w, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr (.inl hE), .inl rfl⟩
    · by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB he; subst hBA
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
        by_cases hi_eq : i = idx
        · subst hi_eq; subst hget_zr
          rcases val_findSharedLoan?_wrapLoanShr hne hlk hvu with
            heq | ⟨w₀, w', _, vh_w, _, _, hfw₀, hfw', hwl, hwu⟩
          · exact ⟨w, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
              (.inr ⟨_, hmemA', _, hmem_zr', heq.trans hfz₀⟩), .inl rfl⟩
          · rw [hfz₀] at hfw₀; cases hfw₀
            exact ⟨w', (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
              (.inr ⟨_, hmemA', _, hmem_zr', hfw'⟩), .inr ⟨vh_w, hwl, hwu⟩⟩
        · have hi' : i < (B.vals.set idx z_r').length := by simp [hi]
          have hmem_i : B.vals[i] ∈ B.vals.set idx z_r' := by
            have h1 := List.getElem_mem hi'; rwa [List.getElem_set_ne (Ne.symm hi_eq)] at h1
          exact ⟨w, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
            (.inr ⟨_, hmemA', B.vals[i], hmem_i, hfz₀⟩), .inl rfl⟩
      · exact ⟨w, (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mpr
          (.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, z₀, hz₀, hfz₀⟩), .inl rfl⟩
  · intro w' hfind'
    rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hfind' with
      hE | ⟨B', hB', z₀, hz₀, hfz₀⟩
    · exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl hE))
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB he; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hz₀
        rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
        · exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B, hB, z₀, hm, hfz₀⟩))
        · rcases val_findSharedLoan?_wrapLoanShr hne hlk hvu with
            heq | ⟨w₀, w₁, vh_anc, vh_w, hvh, hla, hfw₀, hfw₁, hwl, hwu⟩
          · exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
              (.inr ⟨B, hB, z_r, List.mem_of_getElem? hidx, heq.symm.trans hfz₀⟩))
          · rw [hfz₀] at hfw₁; cases hfw₁
            exact .inr ⟨w₀, vh_anc, vh_w, hvh, hla,
              (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr
                (.inr ⟨B, hB, z_r, List.mem_of_getElem? hidx, hfw₀⟩), hwl, hwu⟩
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz₀
        exact .inl ((LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B, hB, z₀, hz₀, hfz₀⟩))

private theorem val_countLoanShr_eq_of_update_eq {ℓ' : LLBCSharp.Loan} {vh : LLBCSharp.ValHole}
    {z u w z' : LLBCSharp.Val} (hl : z.lookup vh = some u) (hu : z.update vh w = some z')
    (heq : w.countLoanShr ℓ' = u.countLoanShr ℓ') : z'.countLoanShr ℓ' = z.countLoanShr ℓ' := by
  have h := val_countLoanShr_update_add_ag hl hu ℓ'
  omega

private theorem not_containsBorrowShrRes_of_freshLoan {Ω : LLBCSharp.State} {ℓ : LLBCSharp.Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ :=
  fun hb => hfresh (containsLoan_of_containsBorrowShrRes_state hb)

private theorem val_lookup_containsLoanShr {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → u.containsLoanShr ℓ = Bool.true → v.containsLoanShr ℓ = Bool.true
  | .here, _, _, hl, hc => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
  | .step vh δ, v, _, hl, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl
    all_goals
      rcases hm : v.lookup vh with _ | w <;> rw [hm] at hl
      · cases hl
      · cases w <;> cases hl
        exact val_lookup_containsLoanShr hm (by simp_all [LLBCSharp.Val.containsLoanShr])

private theorem val_containsBorrowShrRes_of_update_imp {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {v u w v' : LLBCSharp.Val},
      v.lookup vh = some u → v.update vh w = some v' →
      (u.containsBorrowShrRes ℓ = Bool.true → w.containsBorrowShrRes ℓ = Bool.true) →
      v.containsBorrowShrRes ℓ = Bool.true → v'.containsBorrowShrRes ℓ = Bool.true
  | .here, _, _, _, _, hl, hu, hw, hc => by cases hl; cases hu; exact hw hc
  | .step vh δ, v, _, _, _, hl, hu, hw, hc => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hl <;> simp only [LLBCSharp.Val.update] at hu
    all_goals
      rcases hm : v.lookup vh with _ | p <;> rw [hm] at hl hu
      · cases hl
      · cases p <;> try cases hl
        all_goals
          refine val_containsBorrowShrRes_of_update_imp hm hu ?_ hc
          simp only [LLBCSharp.Val.containsBorrowShrRes, Bool.or_eq_true]
          first | exact Or.imp_left hw | exact Or.imp_right hw | exact hw

private theorem list_mem_set_self_local {α : Type _} {xs : List α} {idx : Nat} {x : α}
    (hi : idx < (xs.set idx x).length) : x ∈ xs.set idx x := by
  have h1 := List.getElem_mem hi; rwa [List.getElem_set_self] at h1

private theorem list_mem_set_ne_local {α : Type _} {xs : List α} {idx i : Nat} {x : α}
    (hie : idx ≠ i) (hi₀ : i < xs.length) (hi : i < (xs.set idx x).length) : xs[i] ∈ xs.set idx x := by
  have h1 := List.getElem_mem hi; rwa [List.getElem_set_ne hie] at h1

private theorem state_freshSharedLoan_containsLoanShr_env
    {Ω : LLBCSharp.State} {id_r : LLBCSharp.Ident} {v_r v_r' v : LLBCSharp.Val}
    {vh : LLBCSharp.ValHole} {ℓ ℓ' : LLBCSharp.Loan}
    (hget : Ω.get? id_r = some v_r) (hvl : v_r.lookup vh = some v)
    (hvu : v_r.update vh (.loanShr ℓ v) = some v_r') (hne : ℓ' ≠ ℓ) :
    (∃ id' w', (Ω.set id_r v_r').get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true) →
      ∃ id' w', Ω.get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
  rintro ⟨id', w', hg', hc'⟩
  by_cases hid : id' = id_r
  · subst hid; rw [LLBCSharp.State.set_self] at hg'; cases hg'
    have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hvl hvu
      (by simp [LLBCSharp.Val.countLoanShr, hne])
    exact ⟨id', v_r, hget, LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr
      (hcnt ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hc')⟩
  · rw [LLBCSharp.State.set_ne _ _ hid] at hg'
    exact ⟨id', w', hg', hc'⟩

private def OwnIntermPureEmpty (L : LLBCSharp.Loan → LLBC.Loan) (S : ShrCtx)
    (fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap)
    (fracsAbsReq fracsAbsOut : AbsId → FracMap)
    (f_pool qTargets : FracMap) (ls_pool : List LLBCSharp.Loan)
    (L_ext : LLBCSharp.Loan → Option LLBC.Loan) (S_ext : ShrCtx)
    (Ω : LLBCSharp.State) (ρ : HLLCEnv) : Prop :=
  let f_total := FracMap.add FracMap.empty
    (FracMap.add f_pool
      (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut)))
  ρ.NoTmpVars ∧
  (Ω.abs.map RegionAbs.absId).Nodup ∧
  ls_pool.Nodup ∧
  (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
  (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
  (∀ ℓ, (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ = Bool.true) →
    f_total ℓ = foldEnvFrac Ω.env loanFracsEnv ℓ) ∧
  (∀ ℓ, ∀ A ∈ Ω.abs, A.containsLoanShr ℓ = Bool.true →
    optQpLe (fracsAbsReq A.absId ℓ) (f_total ℓ)) ∧
  (∀ ℓ q, qTargets ℓ = some q →
    (Ω.containsBorrowShrRes ℓ ∨ (FracMap.empty ℓ).isSome = Bool.true) ∧
    ¬ Ω.containsLoanShr ℓ ∧ f_total ℓ = some q) ∧
  (∀ ℓ, (f_total ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true) ∧
  (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
    ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
      ValMatchesLLBC L S ρ v_shr u_pl hv_s) ∧
  ShrCtxLocalEvalAgree qTargets Ω ρ S ∧
  (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl →
    ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ L ℓ = ℓ_pl) ∧
  (∀ ℓ us, S_ext ℓ = some us →
    (qTargets ℓ).isSome = Bool.true ∧ S ℓ = some us)

private theorem ownIntermPureEmpty_mint_env
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {id_r : LLBCSharp.Ident} {v_r v_r' v : LLBCSharp.Val} {vh_r : LLBCSharp.ValHole}
    {ℓ : LLBCSharp.Loan} {δ : Qp} {u_sub u_vr' : LLBC.Val} {hu_v hv_r : HLLC.Val}
    (hpure : OwnIntermPureEmpty L S fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ)
    (hg_eq : Ω.get? id_r = some v_r) (hlk : v_r.lookup vh_r = some v)
    (hvu : v_r.update vh_r (.loanShr ℓ v) = some v_r')
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id_r v_r').UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hfe_ℓ : foldEnvFrac Ω.env fracsEnv ℓ = none)
    (hfl_ℓ : foldEnvFrac Ω.env loanFracsEnv ℓ = none)
    (hfa_ℓ : foldAbsFrac Ω.abs fracsAbsOut ℓ = none)
    (hfind_self : (Ω.set id_r v_r').findSharedLoanVal? ℓ = some v)
    (hm_v : ValMatchesLLBC L S ρ v u_sub hu_v)
    (hm_vr' : ValMatchesLLBC L' S' ρ v_r' u_vr' hv_r) :
    let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    let f_pool'' : FracMap := (FracMap.single ℓ (ShrFrac.const δ)).add f_pool'
    let ls_pool' : List LLBCSharp.Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
    let loanFracsEnv' : LLBCSharp.Ident → FracMap := fun id' =>
      if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'
    OwnIntermPureEmpty L' S' fracsEnv loanFracsEnv' fracsAbsReq fracsAbsOut
      f_pool'' qTargets ls_pool' L_ext S_ext (Ω.set id_r v_r') ρ := by
  intro f_pool' f_pool'' ls_pool' loanFracsEnv'
  rcases hpure with ⟨hno, hnd, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfresh
  have hq_ℓ : qTargets ℓ = none := by
    cases hq : qTargets ℓ with
    | none => rfl
    | some q =>
      rcases (hqt ℓ q hq).1 with hb | hf
      · exact False.elim (hno_br_st hb)
      · simp [FracMap.empty] at hf
  have hqv_none : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none := fun ℓ' hc => by
    rcases hq_v ℓ' hc with hq0 | hcl
    · exact hq0
    · cases hq : qTargets ℓ' with
      | none => rfl
      | some q => exact False.elim ((hqt ℓ' q hq).2.1 hcl)
  have hev_v : LLBCSharp.EvalVal Ω ρ v (some hu_v) := evalVal_of_canTakeImmBor_match hagree hcan hqv_none hm_v
  have hnot_br_v : v.containsBorrowShrRes ℓ = Bool.false := by
    cases hcb : v.containsBorrowShrRes ℓ with
    | false => rfl
    | true =>
      exact False.elim (hfresh (.inl ⟨id_r, v_r, hg_eq,
        val_lookup_containsLoan hlk (valContainsLoan_of_containsBorrowShrRes (by rwa [valContainsBorrowShrRes_eq]))⟩))
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hfold_eq : foldEnvFrac (Ω.set id_r v_r').env fracsEnv = foldEnvFrac Ω.env fracsEnv := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some fracsEnv (fracsEnv id_r) hg_eq (w := v_r')
    rw [show (fun id' => if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id') = fracsEnv from
      funext fun id' => by by_cases he : id' = id_r <;> simp [he]] at hfe
    exact hfe.trans (foldEnvFrac_delete fracsEnv hg_eq).symm
  have hfl_eq : foldEnvFrac (Ω.set id_r v_r').env loanFracsEnv' =
      FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (foldEnvFrac Ω.env loanFracsEnv) := by
    dsimp only [LLBCSharp.State.set]
    have hfe := foldEnvFrac_set_of_some loanFracsEnv (FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r)) hg_eq (w := v_r')
    simp only [loanFracsEnv']; rw [hfe, foldEnvFrac_delete loanFracsEnv hg_eq, FracMap.add_assoc]
  have hft_ℓ : FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac (Ω.set id_r v_r').env fracsEnv).add
      (foldAbsFrac (Ω.set id_r v_r').abs fracsAbsOut))) ℓ = some (ShrFrac.const δ) := by
    rw [FracMap.empty_add, hfold_eq]; dsimp only [LLBCSharp.State.set, FracMap.add, f_pool'']
    rw [hfe_ℓ, hfa_ℓ]; simp [f_pool', FracMap.single, optQpAdd]
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
      FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac (Ω.set id_r v_r').env fracsEnv).add
        (foldAbsFrac (Ω.set id_r v_r').abs fracsAbsOut))) ℓ' =
      FracMap.add FracMap.empty (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut))) ℓ' :=
    fun ℓ' hne => by
      rw [FracMap.empty_add, FracMap.empty_add, hfold_eq]
      dsimp only [LLBCSharp.State.set, FracMap.add, f_pool'']
      simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, f_pool']
      cases f_pool ℓ' <;> simp [optQpAdd]
  have hcl_r_imp : ∀ ℓ', ℓ' ≠ ℓ → (Ω.set id_r v_r').containsLoanShr ℓ' → Ω.containsLoanShr ℓ' :=
    fun ℓ' hne hcl' => hcl'.elim (fun hex => .inl (state_freshSharedLoan_containsLoanShr_env hg_eq hlk hvu hne hex)) .inr
  have hclm_r_imp : ∀ ℓ', (Ω.set id_r v_r').containsLoanMut ℓ' → Ω.containsLoanMut ℓ' := fun ℓ' hc => by
    rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | hB
    · by_cases hid : id₀ = id_r
      · subst hid; rw [LLBCSharp.State.set_self] at hg₀; cases hg₀
        exact .inl ⟨id₀, v_r, hg_eq, val_containsLoanMut_update_le hlk hvu id hcz⟩
      · exact .inl ⟨id₀, z₀, by rwa [LLBCSharp.State.set_ne _ _ hid] at hg₀, hcz⟩
    · exact .inr hB
  refine ⟨hno, hnd, by dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hls], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ' hs
    by_cases he : ℓ' = ℓ
    · subst he; dsimp only [ls_pool']; by_cases hm : ℓ' ∈ ls_pool <;> simp [hm]
    · dsimp only [f_pool'', FracMap.add, FracMap.single] at hs
      simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, f_pool'] at hs
      have hm' : ℓ' ∈ ls_pool := hcov ℓ' (by cases hf : f_pool ℓ' <;> simp [hf, optQpAdd] at hs <;> simp)
      dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hm']
  · intro ℓ' hcl'
    by_cases he : ℓ' = ℓ
    · subst he; simp only [f_pool'', f_pool', FracMap.add, FracMap.single, beq_self_eq_true, ↓reduceIte, optQpAdd]
      exact optFracIsPos_some_toShrFrac (PosFrac.const δ)
    · have hps := hpool_res ℓ' (hcl_r_imp ℓ' he hcl')
      cases hf : f_pool ℓ' <;> (simp [f_pool'', f_pool', he, hf, FracMap.single, optQpAdd] at hps ⊢; exact hps)
  · intro ℓ' hex
    by_cases he : ℓ' = ℓ
    · subst he; rw [hft_ℓ, hfl_eq]; dsimp only [FracMap.add]; rw [hfl_ℓ]; simp [FracMap.single, optQpAdd]
    · rw [hft_ne ℓ' he, hfl_eq]
      have hfl_ne : FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (foldEnvFrac Ω.env loanFracsEnv) ℓ' = foldEnvFrac Ω.env loanFracsEnv ℓ' := by
        dsimp only [FracMap.add]; simp only [FracMap.single, beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte]
        cases foldEnvFrac Ω.env loanFracsEnv ℓ' <;> simp [optQpAdd]
      rw [hfl_ne]; exact hshr_e ℓ' (state_freshSharedLoan_containsLoanShr_env hg_eq hlk hvu he hex)
  · intro ℓ' B hB hc'
    have hne : ℓ' ≠ ℓ := fun he => by subst he; exact hfresh (.inr ⟨B, hB, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
    rw [hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc'
  · intro ℓ' q hq
    have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
    rw [hft_ne ℓ' hne]; obtain ⟨hbor0, hnoc, hft⟩ := hqt ℓ' q hq
    have hbor : Ω.containsBorrowShrRes ℓ' := hbor0.elim id (by simp [FracMap.empty])
    refine ⟨.inl ?_, fun hc => hnoc (hcl_r_imp ℓ' hne hc), hft⟩
    rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | hB
    · by_cases hid : id₀ = id_r
      · subst hid; rw [hg_eq] at hg₀; cases hg₀
        exact .inl ⟨id₀, v_r', LLBCSharp.State.set_self ..,
          val_containsBorrowShrRes_of_update_imp hlk hvu (fun hc => by simp [LLBCSharp.Val.containsBorrowShrRes, hc]) hcz⟩
      · exact .inl ⟨id₀, z₀, by rwa [LLBCSharp.State.set_ne _ _ hid], hcz⟩
    · exact .inr hB
  · intro ℓ' hs
    by_cases he : ℓ' = ℓ
    · subst he; rw [hS_ℓ]; rfl
    · rw [hft_ne ℓ' he] at hs; rw [hS_ne ℓ' he]; exact hS ℓ' hs
  · intro ℓ' v_shr hf
    rcases (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu' ℓ')).mp hf with
      ⟨id₀, z₀, hg₀, hfz⟩ | ⟨B, hB, z₀, hz₀, hfz⟩
    · by_cases hid : id₀ = id_r
      · subst hid; rw [LLBCSharp.State.set_self] at hg₀; cases hg₀
        exact hm_vr'.findSharedLoan? hfz
      · rw [LLBCSharp.State.set_ne _ _ hid] at hg₀
        have hf₀ := (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inl ⟨id₀, z₀, hg₀, hfz⟩)
        obtain ⟨u_pl, hv_s, hs0, hns0, hvm0⟩ := hval ℓ' v_shr hf₀
        exact ⟨u_pl, hv_s, (hS'_fresh ℓ' (containsLoan_of_findSharedLoanVal? hf₀ (.inl rfl))).trans hs0, hns0,
          (hvm0.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
            fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm⟩
    · have hf₀ := (LLBCSharp.State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mpr (.inr ⟨B, hB, z₀, hz₀, hfz⟩)
      obtain ⟨u_pl, hv_s, hs0, hns0, hvm0⟩ := hval ℓ' v_shr hf₀
      exact ⟨u_pl, hv_s, (hS'_fresh ℓ' (containsLoan_of_findSharedLoanVal? hf₀ (.inl rfl))).trans hs0, hns0,
        (hvm0.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
          fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm⟩
  · intro ℓ' u_pl hv_s hq hs
    have hwrap := fun ℓ₁ (hne₁ : ℓ₁ ≠ ℓ) (w₁ : LLBCSharp.Val) (hfw₁ : Ω.findSharedLoanVal? ℓ₁ = some w₁) =>
      state_set_wrapLoanShr_find_ne hg_eq hlk hvu hu hu' hne₁ hfw₁
    by_cases he : ℓ' = ℓ
    · subst he; rw [hS_ℓ] at hs; injection hs with hp; injection hp with _ hhv; subst hhv
      exact ⟨v, hfind_self, evalVal_congr_wrapLoanShr hfresh hu hwrap hnot_br_v hev_v⟩
    · rw [hS_ne ℓ' he] at hs
      obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
      have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
        cases hcb : w_s.containsBorrowShrRes ℓ with
        | false => rfl
        | true =>
          exact False.elim (hfresh (containsLoan_of_containsBorrowShrRes_state
            (containsBorrowShrRes_of_findSharedLoanVal? hfw hcb)))
      obtain ⟨w', hfw', hcase⟩ := hwrap ℓ' he w_s hfw
      have hew' := evalVal_congr_wrapLoanShr hfresh hu hwrap hws_not hew
      exact ⟨w', hfw', hcase.elim (fun h0 => h0 ▸ hew') fun ⟨_, hwl, hwu⟩ =>
        evalVal_update_sub hwl hwu (fun _ h0 => .loanShr ℓ h0) hew'⟩
  · intro ℓ' ℓ_pl' hLe
    obtain ⟨hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl' hLe
    have hne : ℓ' ≠ ℓ := fun he => hfresh (he ▸ hL_ext_dom ℓ' ℓ_pl' hLe)
    exact ⟨fun hc => hnshr (hcl_r_imp ℓ' hne hc), fun hc => hnmut (hclm_r_imp ℓ' hc), (hL_ne ℓ' hne).trans hLeq⟩
  · intro ℓ' us hs
    obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ' us hs
    have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq_some; cases hq_some
    exact ⟨hq_some, (hS_ne ℓ' hne).trans hSℓ⟩

private theorem OwnIntermWith.reassemble_mint_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv}
    {id_r : LLBCSharp.Ident} {v_r v_r' v : LLBCSharp.Val} {vh_r : LLBCSharp.ValHole}
    {ℓ : LLBCSharp.Loan} {ℓ_pl : LLBC.Loan} {δ : Qp} {a : PL.Addr}
    {u_sub v_llbc' : LLBC.Val} {hu_v hv_r : HLLC.Val}
    (hpure : OwnIntermPureEmpty L S fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ)
    (hg_eq : Ω.get? id_r = some v_r) (hlk : v_r.lookup vh_r = some v)
    (hvu : v_r.update vh_r (.loanShr ℓ v) = some v_r')
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id_r v_r').UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hL_ℓ : L' ℓ = ℓ_pl) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hfr_r : fracsEnv id_r ℓ = none) (hfl_r : loanFracsEnv id_r ℓ = none)
    (hfind_self : (Ω.set id_r v_r').findSharedLoanVal? ℓ = some v)
    (hm_v : ValMatchesLLBC L S ρ v u_sub hu_v)
    (hvar_ok : ∀ x, id_r = .var x → (idRtLoc? uMap bMap id_r).isSome = Bool.true)
    (hno_r : idRtLoc? uMap bMap id_r = none → valHasNoBorrowMutAndLoans v_r' = Bool.true)
    (hρ_r : v_r'.isBot = Bool.false → ρ.lookup? (identToHLLC id_r) = some hv_r) :
    let f_pool' : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    let f_pool'' : FracMap := (FracMap.single ℓ (ShrFrac.const δ)).add f_pool'
    let ls_pool' : List LLBCSharp.Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
    let loanFracsEnv' : LLBCSharp.Ident → FracMap := fun id' =>
      if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'
    LLBC.Iris.LLBCInv -∗
    (ℓ_pl ↦addr a) -∗
    (ℓ_pl ↦shr{δ} u_sub) -∗
    optPointsToLoc (idRtLoc? uMap bMap id_r) v_llbc' -∗
    OwnValLoanFrac (GF := GF) L' S' ρ (fracsEnv id_r)
      (FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r)) v_r' v_llbc' hv_r -∗
    ([∗map] id ↦ w ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r,
      OwnIdEntry L S ρ uMap bMap fracsEnv loanFracsEnv id w) -∗
    OwnAbsList E prog_hllc L S ρ fracsAbsReq fracsAbsOut Ω.abs -∗
    shrTokBag L S f_pool ls_pool -∗
    OwnIntermWith E prog_hllc L' S' uMap bMap fracsEnv loanFracsEnv' fracsAbsReq fracsAbsOut
      f_pool'' FracMap.empty qTargets ls_pool' L_ext S_ext (Ω.set id_r v_r') ρ := by
  intro f_pool' f_pool'' ls_pool' loanFracsEnv'
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfresh
  have hdel_sub : ∀ id w, Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r) id = some w → Ω.get? id = some w := fun id w hd => by
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hd; split at hd; · cases hd
    · exact hd
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  iintro #Hinv #Haddr Hshr Hopt Hvf_r' Hdel Habs Hpool
  icases ownValLoanFrac_valMatchesLLBC_peek $$ Hvf_r' with ⟨Hvf_r', %hm_vr'⟩
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inl ⟨id, w, hdel_sub id w hd, h⟩))) $$ Hdel with ⟨Hdel, %hfe_del⟩
  icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsLoanShr ℓ; · rfl
    · exact False.elim (hfresh (.inl ⟨id, w, hdel_sub id w hd, LLBCSharp.Val.containsLoan_of_containsLoanShr h⟩))) $$ Hdel with ⟨Hdel, %hfl_del⟩
  icases (bigSepL_OwnAbsEntry_frac_none (ℓ := ℓ) fun B hB => by
    cases h : B.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inr ⟨B, hB, h⟩))) $$ Habs with ⟨Habs, %hfa_ℓ⟩
  have hfe_ℓ : foldEnvFrac Ω.env fracsEnv ℓ = none := by
    rw [foldEnvFrac_delete fracsEnv hg_eq]; simp [FracMap.add, hfr_r, hfe_del, optQpAdd]
  have hfl_ℓ : foldEnvFrac Ω.env loanFracsEnv ℓ = none := by
    rw [foldEnvFrac_delete loanFracsEnv hg_eq]; simp [FracMap.add, hfl_r, hfl_del, optQpAdd]
  ihave Hshr_frac := (shrLoanTokFrac_const_equiv ℓ_pl δ u_sub).mpr $$ Hshr
  ihave Hpool' := (shrTokBag_deposit_fresh_single (q := ShrFrac.const δ) (a := a) ℓ hpure.2.2.1 hpure.2.2.2.1 hL_ℓ hL_ne hS_ℓ hS_ne) $$
    Hpool Hshr_frac Haddr
  ihave Hid' : OwnIdEntry (GF := GF) L' S' ρ uMap bMap fracsEnv loanFracsEnv' id_r v_r' $$ [Hopt Hvf_r']
  · iapply (OwnIdEntry_equiv id_r v_r').mpr
    iexists v_llbc', hv_r
    isplitl []
    · ipureintro
      exact ⟨by cases h : id_r with | var x => dsimp only; rw [← h]; exact hvar_ok x h | unnamed _ => trivial, hno_r, hρ_r⟩
    simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte]
    iframe Hopt Hvf_r'
  unfold OwnIntermWith
  isplitl []
  · ipureintro
    exact ownIntermPureEmpty_mint_env hpure hg_eq hlk hvu hfresh hcan hu hu' hq_v hL_ext_dom
      hL_ne hS_ℓ hS_ne hfe_ℓ hfl_ℓ hfa_ℓ hfind_self hm_v hm_vr'
  isplitl []; · iexact Hinv
  isplitl [Hid' Hdel]
  · dsimp only [LLBCSharp.State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid']; · iexact Hid'
    iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hd => ?_) $$ Hdel
    have hne_id : id' ≠ id_r := by
      intro he; subst he; rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hd; simp at hd
    have hg' := hdel_sub id' w' hd
    have hlfe : loanFracsEnv' id' = loanFracsEnv id' := by simp [loanFracsEnv', hne_id]
    refine (OwnIdEntry.congr_loanMap fun ℓ₀ hc => hL'_fresh ℓ₀ (.inl ⟨id', w', hg', hc⟩)).trans ?_
    refine (OwnIdEntry.congr_shrCtx fun ℓ₀ hc => hS'_fresh ℓ₀ (.inl ⟨id', w', hg', hc⟩)).trans ?_
    exact OwnIdEntry.congr_frac rfl hlfe
  isplitl [Habs]
  · dsimp only [LLBCSharp.State.set]
    iapply (OwnAbsList.congr_shrCtx fun B hB ℓ₀ hc => hS'_fresh ℓ₀ (.inr ⟨B, hB, hc⟩))
    iapply (OwnAbsList.congr_loanMap fun B hB ℓ₀ hc => hL'_fresh ℓ₀ (.inr ⟨B, hB, hc⟩)) $$ Habs
  · iexact Hpool'

private theorem val_update_preserves_mut_and_bor :
    ∀ {vh : LLBCSharp.ValHole} {z z' u w : LLBCSharp.Val},
      z.lookup vh = some u → z.update vh w = some z' →
      (w.ty = u.ty ∧ activeLoanMutTys w = activeLoanMutTys u ∧
        activeBorrowMutTys w = activeBorrowMutTys u ∧
        ∀ ℓ', w.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ') →
      z'.ty = z.ty ∧ activeLoanMutTys z' = activeLoanMutTys z ∧
        activeBorrowMutTys z' = activeBorrowMutTys z ∧
        ∀ ℓ', z'.containsBorrowShrRes ℓ' = z.containsBorrowShrRes ℓ'
  | .here, _, _, _, _, hlk, hup, hw => by
    simp only [LLBCSharp.Val.lookup, LLBCSharp.Val.update, Option.some.injEq] at hlk hup
    subst hlk; subst hup; exact hw
  | .step vh₀ δ, z, _, _, _, hlk, hup, ⟨hw_ty, hw_lm, hw_bm, hw_bs⟩ => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk <;> simp only [LLBCSharp.Val.update] at hup
    all_goals
      rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk hup
      · cases hlk
      · cases q <;> cases hlk
        exact val_update_preserves_mut_and_bor hq hup
          ⟨by simp [LLBCSharp.Val.ty, hw_ty],
           by simp [activeLoanMutTys, hw_lm],
           by simp [activeBorrowMutTys, hw_bm, hw_ty],
           fun ℓ' => by simp [LLBCSharp.Val.containsBorrowShrRes, hw_bs ℓ']⟩

private theorem val_wrapLoanShr_preserves_mut_and_bor {ℓ : LLBCSharp.Loan}
    {vh : LLBCSharp.ValHole} {z z' v : LLBCSharp.Val}
    (hlk : z.lookup vh = some v) (hup : z.update vh (.loanShr ℓ v) = some z') :
    z'.ty = z.ty ∧ activeLoanMutTys z' = activeLoanMutTys z ∧
      activeBorrowMutTys z' = activeBorrowMutTys z ∧
      ∀ ℓ', z'.containsBorrowShrRes ℓ' = z.containsBorrowShrRes ℓ' :=
  val_update_preserves_mut_and_bor hlk hup ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem list_flatMap_set_eq_of_eq {α β : Type _} (f : α → List β) :
    ∀ {xs : List α} {idx : Nat} {y y' : α},
      xs[idx]? = some y → f y' = f y → (xs.set idx y').flatMap f = xs.flatMap f
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, _, _, h, hf => by simp at h; subst h; simp [hf]
  | x :: xs, idx + 1, _, _, h, hf => by
    simp only [List.getElem?_cons_succ] at h
    simp [List.set, list_flatMap_set_eq_of_eq f h hf]

private theorem abs_containsLoanShr_excl_of_unique {Ω : LLBCSharp.State} {A : RegionAbs}
    {ℓ_s : LLBCSharp.Loan} (hnd : (Ω.abs.map RegionAbs.absId).Nodup)
    (hu : Ω.UniqueLoanShr) (hA : A ∈ Ω.abs) (hA_ls : A.containsLoanShr ℓ_s = Bool.true) :
    (∀ id w, Ω id = some w → w.containsLoanShr ℓ_s = Bool.false) ∧
    (∀ B ∈ Ω.abs, B.absId ≠ A.absId → B.containsLoanShr ℓ_s = Bool.false) := by
  obtain ⟨zA, hzA, hczA⟩ := List.any_eq_true.mp hA_ls
  have hzA_pos : 1 ≤ zA.countLoanShr ℓ_s := LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hczA
  have hA_pos : 1 ≤ (A.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum :=
    Nat.le_trans hzA_pos (list_elem_le_sum (List.mem_map_of_mem hzA))
  have habs_le : (Ω.abs.map (fun C => (C.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum)).sum ≤ 1 :=
    (hu ℓ_s).2.2.1
  have habs_pos : 1 ≤ (Ω.abs.map (fun C => (C.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum)).sum :=
    Nat.le_trans hA_pos (list_elem_le_sum (List.mem_map_of_mem hA))
  constructor
  · intro id w hid
    cases hc : w.containsLoanShr ℓ_s with
    | false => rfl
    | true =>
      exact False.elim ((hu ℓ_s).2.2.2 ⟨⟨id, w, hid,
        LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hc⟩, habs_pos⟩)
  · intro B hB hne
    cases hc : B.containsLoanShr ℓ_s with
    | false => rfl
    | true =>
      obtain ⟨zB, hzB, hczB⟩ := List.any_eq_true.mp hc
      have hB_pos : 1 ≤ (B.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum :=
        Nat.le_trans (LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hczB)
          (list_elem_le_sum (List.mem_map_of_mem hzB))
      have htwo : ∀ {cs : List RegionAbs}, (cs.map RegionAbs.absId).Nodup → A ∈ cs → B ∈ cs →
          (A.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum +
            (B.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum ≤
            (cs.map (fun C => (C.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum)).sum := by
        intro cs; induction cs with
        | nil => intro _ hm; cases hm
        | cons C rest ih =>
          rw [List.map_cons, List.nodup_cons]
          rintro ⟨hnot, hnd_r⟩ hmA hmB
          rcases List.mem_cons.mp hmA with rfl | hrA
          · rcases List.mem_cons.mp hmB with rfl | hrB
            · exact False.elim (hne rfl)
            · have := list_elem_le_sum (List.mem_map_of_mem (f := fun D : RegionAbs => (D.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum) hrB)
              simp; omega
          · rcases List.mem_cons.mp hmB with rfl | hrB
            · have := list_elem_le_sum (List.mem_map_of_mem (f := fun D : RegionAbs => (D.vals.map (LLBCSharp.Val.countLoanShr ℓ_s)).sum) hrA)
              simp; omega
            · have := ih hnd_r hrA hrB; simp; omega
      have := htwo hnd hA hB; omega

private theorem hval_mint_abs
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {A : RegionAbs} {idx : Nat}
    {z_r z_r' w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {u_pl u_sub : LLBC.Val} {hv_s hu_v : HLLC.Val}
    (hall : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hfresh : Ω.FreshLoan ℓ)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ')
    (hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ')
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBC L S ρ w_s u_pl hv_s)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hhl_sub : hllcValLookup? hv_s vh_sub = some hu_v)
    (hm_v : ValMatchesLLBC L S ρ v u_sub hu_v)
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hfind_self : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ = some v)
    (hval : ∀ ℓ' v_shr, Ω.findSharedLoanVal? ℓ' = some v_shr →
      ∃ u₀ hv₀, S ℓ' = some (u₀, hv₀) ∧ u₀.hasNoLoanShr = Bool.true ∧ ValMatchesLLBC L S ρ v_shr u₀ hv₀) :
    ∀ ℓ' v_shr, (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ' = some v_shr →
      ∃ u₀ hv₀, S' ℓ' = some (u₀, hv₀) ∧ u₀.hasNoLoanShr = Bool.true ∧ ValMatchesLLBC L' S' ρ v_shr u₀ hv₀ := by
  have hm_v' : ValMatchesLLBC L' S' ρ v u_sub hu_v :=
    (hm_v.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨z_r, List.mem_of_getElem? hidx, val_lookup_containsLoan hlk hc⟩⟩)).symm).congr_shrCtx
      fun ℓ₀ hc => (hS'_fresh ℓ₀ (.inr ⟨A, List.mem_of_find?_eq_some hA,
        List.any_eq_true.mpr ⟨z_r, List.mem_of_getElem? hidx, val_lookup_containsLoan hlk hc⟩⟩)).symm
  intro ℓ' v_shr hf'
  by_cases he : ℓ' = ℓ
  · subst he; rw [hfind_self] at hf'; cases hf'
    exact ⟨u_sub, hu_v, hS_ℓ, hm_v.hasNoLoanShr, hm_v'⟩
  · rcases (state_updateAbs_wrapLoanShr_find_ne hall hA hidx hlk hvu hu hu' he).2 v_shr hf' with
      hf₀ | ⟨w, vh_anc, vh_w, hvh_eq, hl_anc, hf₀, hwl, hwu⟩
    · obtain ⟨u₀, hv₀, hs₀, hns₀, hvm₀⟩ := hval ℓ' v_shr hf₀
      exact ⟨u₀, hv₀, (hS_ne ℓ' he).trans hs₀, hns₀,
        (hvm₀.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
          fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm⟩
    · obtain ⟨u_w, hv_w, hs_w, hns_w, hm_w⟩ := hval ℓ' w hf₀
      have hm_w' : ValMatchesLLBC L' S' ρ w u_w hv_w :=
        (hm_w.congr_loanMap fun ℓ₀ hc => (hL'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm).congr_shrCtx
          fun ℓ₀ hc => (hS'_fresh ℓ₀ (containsLoan_of_findSharedLoanVal? hf₀ (.inr hc))).symm
      refine ⟨u_w, hv_w, (hS_ne ℓ' he).trans hs_w, hns_w,
        valMatchesLLBC_update_same hm_w' hwl hwu fun u_p hv_p huw_lk hhw_lk hmv_p => ⟨?_, hmv_p⟩⟩
      rcases valHole_loanShr_prefix_cmp hvh_eq with
        ⟨rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · rw [hl_loan] at hl_anc; cases hl_anc; rw [hS_s] at hs_w; cases hs_w
        rw [hul_sub] at huw_lk; cases huw_lk; rw [hhl_sub] at hhw_lk; cases hhw_lk; exact hS_ℓ
      · have hs_anc : z_r.lookup (vh_anc.step .loanShr) = some w := by simp [LLBCSharp.Val.lookup, hl_anc]
        have hl_mid : w.lookup mid = some (.loanShr ℓ_s w_s) := by rw [← val_lookup_append hs_anc]; exact hl_loan
        obtain ⟨u_m, hv_m, huw_m, hhw_m, hm_m⟩ := ValMatchesLLBC.lookup hl_mid hm_w
        have hs_m := hm_m.1; rw [hS_s] at hs_m; cases hs_m
        have huw_step : u_w.lookup (stripShrValHole (mid.step .loanShr)) = some u_pl := by simpa using huw_m
        have hhw_step : hllcValLookup? hv_w (mid.step .loanShr) = some hv_s := by simp [hllcValLookup?, hhw_m]
        rw [stripShrValHole_append, llbc_lookup_append huw_step, hul_sub] at huw_lk; cases huw_lk
        rw [hllcValLookup?_append hhw_step, hhl_sub] at hhw_lk; cases hhw_lk; exact hS_ℓ
      · have hs_ln : z_r.lookup (vh_loan.step .loanShr) = some w_s := by simp [LLBCSharp.Val.lookup, hl_loan]
        have hl_mid : w_s.lookup mid = some (.loanShr ℓ' w) := by rw [← val_lookup_append hs_ln]; exact hl_anc
        obtain ⟨u_m, hv_m, hus_m, hhs_m, hm_m⟩ := ValMatchesLLBC.lookup hl_mid hmw
        have hs_m := hm_m.1; rw [hs_w] at hs_m; cases hs_m
        have hus_step : u_pl.lookup (stripShrValHole (mid.step .loanShr)) = some u_w := by simpa using hus_m
        have hhs_step : hllcValLookup? hv_s (mid.step .loanShr) = some hv_w := by simp [hllcValLookup?, hhs_m]
        have hsub_u := hul_sub; rw [stripShrValHole_append, llbc_lookup_append hus_step, huw_lk] at hsub_u; cases hsub_u
        have hsub_h := hhl_sub; rw [hllcValLookup?_append hhs_step, hhw_lk] at hsub_h; cases hsub_h; exact hS_ℓ

private theorem ownIntermPureEmpty_mint_abs
    {L L' : LLBCSharp.Loan → LLBC.Loan} {S S' : ShrCtx}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {A : RegionAbs} {idx : Nat}
    {z_r z_r' w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {q_p : PosFrac} {q_use_out q_use_new : Option ShrFrac}
    {u_pl u_sub : LLBC.Val} {hv_s hu_v : HLLC.Val}
    (hpure : OwnIntermPureEmpty L S fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut f_pool qTargets ls_pool L_ext S_ext Ω ρ)
    (hall : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_sub, hu_v)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ')
    (hfe_ℓ : foldEnvFrac Ω.env fracsEnv ℓ = none) (hfa_ℓ : foldAbsFrac Ω.abs fracsAbsOut ℓ = none)
    (hqr_ℓ : fracsAbsReq A.absId ℓ = none) (hfp_s : f_pool ℓ_s = some q_p.toShrFrac)
    (hq_use_new : optQpLe q_use_new (some (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac))
    (hq_use_rem : optQpLe (optQpSub (fracsAbsReq A.absId ℓ_s) q_use_out)
      (optQpAdd (some q_p.half.toShrFrac) (optQpAdd (foldEnvFrac Ω.env fracsEnv ℓ_s) (foldAbsFrac Ω.abs fracsAbsOut ℓ_s))))
    (hfind_self : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ = some v)
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBC L S ρ w_s u_pl hv_s)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hhl_sub : hllcValLookup? hv_s vh_sub = some hu_v) (hm_v : ValMatchesLLBC L S ρ v u_sub hu_v) :
    let Ω' := Ω.updateAbsVals A.absId (A.vals.set idx z_r')
    let f_pool_c : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
    let f_pool_h : FracMap := fun ℓ' => if ℓ' == ℓ_s then some q_p.half.toShrFrac else f_pool_c ℓ'
    let f_pool'' : FracMap := (FracMap.single ℓ (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac).add
      (fun ℓ' => if ℓ' == ℓ then none else f_pool_h ℓ')
    let ls_pool' : List LLBCSharp.Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
    let q_req_A' : FracMap := FracMap.add (fun ℓ' => if ℓ' == ℓ then q_use_new else none)
      (FracMap.sub (fracsAbsReq A.absId) (fun ℓ' => if ℓ' == ℓ_s then q_use_out else none))
    let fracsAbsReq' : AbsId → FracMap := fun aid => if aid == A.absId then q_req_A' else fracsAbsReq aid
    OwnIntermPureEmpty L' S' fracsEnv loanFracsEnv fracsAbsReq' fracsAbsOut f_pool'' qTargets ls_pool' L_ext S_ext Ω' ρ := by
  intro Ω' f_pool_c f_pool_h f_pool'' ls_pool' q_req_A' fracsAbsReq'
  rcases hpure with ⟨hno, hnd, hls, hcov, hpool_res, hshr_e, hshr_a, hqt, hS, hval, hagree, hL_ext, hS_ext⟩
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hmem_zr : z_r ∈ A.vals := List.mem_of_getElem? hidx
  have hzr_ls : z_r.containsLoanShr ℓ_s = Bool.true :=
    val_lookup_containsLoanShr hl_loan (by simp [LLBCSharp.Val.containsLoanShr])
  have hA_ls : A.containsLoanShr ℓ_s = Bool.true := List.any_eq_true.mpr ⟨z_r, hmem_zr, hzr_ls⟩
  have hcl_s : Ω.containsLoanShr ℓ_s := .inr ⟨A, hmemA, hA_ls⟩
  have hne_ℓs : ℓ ≠ ℓ_s := fun he => hfresh (he ▸ .inr ⟨A, hmemA, List.any_eq_true.mpr
    ⟨z_r, hmem_zr, LLBCSharp.Val.containsLoan_of_containsLoanShr hzr_ls⟩⟩)
  obtain ⟨hexcl_env, hexcl_abs⟩ := abs_containsLoanShr_excl_of_unique hnd hu hmemA hA_ls
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfresh
  have hq_ℓ : qTargets ℓ = none := by
    cases hq : qTargets ℓ with | none => rfl | some q =>
      rcases (hqt ℓ q hq).1 with hb | hf; · exact False.elim (hno_br_st hb)
      · simp [FracMap.empty] at hf
  have hqv_none : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none := fun ℓ' hc => by
    cases hq : qTargets ℓ' with | none => rfl | some q => exact False.elim ((hqt ℓ' q hq).2.1 (hq_v ℓ' hc))
  have hev_v : LLBCSharp.EvalVal Ω ρ v (some hu_v) := evalVal_of_canTakeImmBor_match hagree hcan hqv_none hm_v
  have hnot_br_v : v.containsBorrowShrRes ℓ = Bool.false := by
    cases hcb : v.containsBorrowShrRes ℓ with | false => rfl | true =>
      exact False.elim (hfresh (.inr ⟨A, hmemA, List.any_eq_true.mpr
        ⟨z_r, hmem_zr, val_lookup_containsLoan hlk (valContainsLoan_of_containsBorrowShrRes (by rwa [valContainsBorrowShrRes_eq]))⟩⟩))
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hfa_eq : foldAbsFrac Ω'.abs fracsAbsOut = foldAbsFrac Ω.abs fracsAbsOut :=
    foldAbsFrac_updateAbsVals fracsAbsOut A.absId _
  have hft_ℓ : FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsAbsOut))) ℓ =
      some (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac := by
    rw [FracMap.empty_add, hfa_eq]; dsimp only [Ω', LLBCSharp.State.updateAbsVals, FracMap.add, f_pool'']
    rw [hfe_ℓ, hfa_ℓ]; simp [FracMap.single, optQpAdd]
  have hft_s : FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsAbsOut))) ℓ_s =
      optQpAdd (some q_p.half.toShrFrac) (optQpAdd (foldEnvFrac Ω.env fracsEnv ℓ_s) (foldAbsFrac Ω.abs fracsAbsOut ℓ_s)) := by
    rw [FracMap.empty_add, hfa_eq]; dsimp only [Ω', LLBCSharp.State.updateAbsVals, FracMap.add, f_pool'', f_pool_h]
    simp [FracMap.single, hne_ℓs.symm, optQpAdd]
  have hft_ne : ∀ ℓ', ℓ' ≠ ℓ → ℓ' ≠ ℓ_s →
      FracMap.add FracMap.empty (f_pool''.add ((foldEnvFrac Ω'.env fracsEnv).add (foldAbsFrac Ω'.abs fracsAbsOut))) ℓ' =
      FracMap.add FracMap.empty (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut))) ℓ' := fun ℓ' h₁ h₂ => by
    rw [FracMap.empty_add, FracMap.empty_add, hfa_eq]
    dsimp only [Ω', LLBCSharp.State.updateAbsVals, FracMap.add, f_pool'', f_pool_h, f_pool_c]
    simp only [FracMap.single, beq_false_of_ne h₁, beq_false_of_ne h₂, Bool.false_eq_true, ↓reduceIte]
    cases f_pool ℓ' <;> simp [optQpAdd]
  have hcl_imp : ∀ ℓ', ℓ' ≠ ℓ → Ω'.containsLoanShr ℓ' → Ω.containsLoanShr ℓ' := fun ℓ' hne hc => by
    rcases hc with hE | ⟨B', hB', hBls⟩
    · exact .inl hE
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases hb : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hBls
        obtain ⟨z₀, hz₀, hcz₀⟩ := List.any_eq_true.mp hBls
        rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hm, hcz₀⟩⟩
        · have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hlk hvu (by simp [LLBCSharp.Val.countLoanShr, hne])
          exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z_r, hmem_zr,
            LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr (hcnt ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hcz₀)⟩⟩
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hBls
        exact .inr ⟨B, hB, hBls⟩
  have hnd' : (Ω'.abs.map RegionAbs.absId).Nodup := by
    have hmap_id : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
      dsimp only [Ω', LLBCSharp.State.updateAbsVals]; rw [List.map_map]
      exact List.map_congr_left fun B _ => by dsimp only [Function.comp]; split <;> rfl
    rwa [hmap_id]
  refine ⟨hno, hnd', by dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hls],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ' hs
    dsimp only [f_pool'', ls_pool', FracMap.add] at hs ⊢
    by_cases he : ℓ' = ℓ
    · subst he; by_cases hm : ℓ' ∈ ls_pool <;> simp [hm]
    · have hs' : (f_pool ℓ').isSome = Bool.true := by
        by_cases hs2 : ℓ' = ℓ_s
        · subst hs2; simp [hfp_s]
        · simpa [FracMap.single, he, f_pool_h, hs2, f_pool_c, optQpAdd] using hs
      by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hcov ℓ' hs']
  · intro ℓ' hc
    by_cases he : ℓ' = ℓ
    · subst he; simp only [f_pool'', FracMap.add, FracMap.single, beq_self_eq_true, ↓reduceIte, optQpAdd]
      exact optFracIsPos_some_toShrFrac (q_p.half.atHole (stripShrValHole vh_sub))
    · by_cases hs2 : ℓ' = ℓ_s
      · subst hs2; simp only [f_pool'', FracMap.add, FracMap.single, beq_false_of_ne he, Bool.false_eq_true,
          ↓reduceIte, f_pool_h, beq_self_eq_true, optQpAdd]
        exact optFracIsPos_some_toShrFrac q_p.half
      · have hp := hpool_res ℓ' (hcl_imp ℓ' he hc)
        simpa [f_pool'', FracMap.add, FracMap.single, he, f_pool_h, hs2, f_pool_c, optQpAdd] using hp
  · rintro ℓ' ⟨id', w', hg', hc'⟩
    have hg₀ : Ω id' = some w' := hg'
    have hne : ℓ' ≠ ℓ := fun he => hfresh (he ▸ .inl ⟨id', w', hg₀, LLBCSharp.Val.containsLoan_of_containsLoanShr hc'⟩)
    have hne_s : ℓ' ≠ ℓ_s := fun he => by subst he; rw [hexcl_env id' w' hg₀] at hc'; cases hc'
    rw [hft_ne ℓ' hne hne_s]; exact hshr_e ℓ' ⟨id', w', hg₀, hc'⟩
  · intro ℓ' B' hB' hBls'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hb : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
      simp only [beq_self_eq_true, ↓reduceIte, fracsAbsReq'] at hBls' ⊢
      by_cases h₁ : ℓ' = ℓ
      · subst h₁; rw [hft_ℓ]
        have hq1 : q_req_A' ℓ' = q_use_new := by simp [q_req_A', hqr_ℓ, hne_ℓs, optQpSub, optQpAdd_none_right]
        rwa [hq1]
      · by_cases h₂ : ℓ' = ℓ_s
        · subst h₂; rw [hft_s]
          have hq2 : q_req_A' ℓ' = optQpSub (fracsAbsReq B.absId ℓ') q_use_out := by simp [q_req_A', hne_ℓs.symm]
          rwa [hq2]
        · rw [hft_ne ℓ' h₁ h₂]
          have hq3 : q_req_A' ℓ' = fracsAbsReq B.absId ℓ' := by simp [q_req_A', h₁, h₂, optQpSub]
          rw [hq3]
          obtain ⟨z₀, hz₀, hcz₀⟩ := List.any_eq_true.mp hBls'
          rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
          · exact hshr_a ℓ' B hB (List.any_eq_true.mpr ⟨z₀, hm, hcz₀⟩)
          · have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hlk hvu (by simp [LLBCSharp.Val.countLoanShr, h₁])
            exact hshr_a ℓ' B hB (List.any_eq_true.mpr ⟨z_r, hmem_zr,
              LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr (hcnt ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hcz₀)⟩)
    · have hne_id : B.absId ≠ A.absId := fun he => hb (beq_iff_eq.mpr he)
      simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, fracsAbsReq'] at hBls' ⊢
      have h₁ : ℓ' ≠ ℓ := fun he => hfresh (he ▸ .inr ⟨B, hB, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr hBls'⟩)
      have h₂ : ℓ' ≠ ℓ_s := fun he => by subst he; rw [hexcl_abs B hB hne_id] at hBls'; cases hBls'
      rw [hft_ne ℓ' h₁ h₂]; exact hshr_a ℓ' B hB hBls'
  · intro ℓ' q hq
    obtain ⟨hbr, hncl, hft0⟩ := hqt ℓ' q hq
    have h₁ : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
    have h₂ : ℓ' ≠ ℓ_s := fun he => by subst he; exact hncl hcl_s
    refine ⟨?_, fun hc => hncl (hcl_imp ℓ' h₁ hc), (hft_ne ℓ' h₁ h₂).trans hft0⟩
    rcases hbr with (hE | ⟨B, hB, hBbr⟩) | hf
    · exact .inl (.inl hE)
    · by_cases hb : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
        obtain ⟨z₀, hz₀, hbz₀⟩ := List.any_eq_true.mp hBbr
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
        have hi' : i < (B.vals.set idx z_r').length := by simp [hi]
        refine .inl (.inr ⟨{ B with vals := B.vals.set idx z_r' }, List.mem_map.mpr ⟨B, hB, by simp⟩, ?_⟩)
        by_cases hie : i = idx
        · subst hie; have hgz : B.vals[i]? = some z_r := hidx; rw [List.getElem?_eq_getElem hi] at hgz; cases hgz
          exact List.any_eq_true.mpr ⟨z_r', list_mem_set_self_local hi',
            (val_wrapLoanShr_preserves_mut_and_bor hlk hvu).2.2.2 ℓ' ▸ hbz₀⟩
        · exact List.any_eq_true.mpr ⟨B.vals[i], list_mem_set_ne_local (Ne.symm hie) hi hi', hbz₀⟩
      · exact .inl (.inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr hb]⟩, hBbr⟩)
    · exact .inr hf
  · intro ℓ' hs
    by_cases h₁ : ℓ' = ℓ
    · subst h₁; simp [hS_ℓ]
    · rw [hS_ne ℓ' h₁]
      by_cases h₂ : ℓ' = ℓ_s
      · subst h₂; simp [hS_s]
      · rw [hft_ne ℓ' h₁ h₂] at hs; exact hS ℓ' hs
  · exact hval_mint_abs hall hA hidx hl_loan hl_sub hlk hvu hfresh hu hu' hL'_fresh hS'_fresh
      hS_s hmw hul_sub hhl_sub hm_v hS_ℓ hS_ne hfind_self hval
  · intro ℓ' u₀ hv₀ hq hs
    have hwrap := fun ℓ₁ (hne₁ : ℓ₁ ≠ ℓ) w₁ hfw₁ =>
      (state_updateAbs_wrapLoanShr_find_ne hall hA hidx hlk hvu hu hu' hne₁).1 w₁ hfw₁
    by_cases he : ℓ' = ℓ
    · subst he; rw [hS_ℓ] at hs; injection hs with hp; injection hp with _ hhv; subst hhv
      exact ⟨v, hfind_self, evalVal_congr_wrapLoanShr hfresh hu hwrap hnot_br_v hev_v⟩
    · rw [hS_ne ℓ' he] at hs
      obtain ⟨w_s₀, hfw, hew⟩ := hagree ℓ' u₀ hv₀ hq hs
      have hws_not : w_s₀.containsBorrowShrRes ℓ = Bool.false := by
        cases hcb : w_s₀.containsBorrowShrRes ℓ with | false => rfl | true =>
          exact False.elim (hfresh (containsLoan_of_containsBorrowShrRes_state
            (containsBorrowShrRes_of_findSharedLoanVal? hfw hcb)))
      obtain ⟨w', hfw', hcase⟩ := hwrap ℓ' he w_s₀ hfw
      have hew' := evalVal_congr_wrapLoanShr hfresh hu hwrap hws_not hew
      exact ⟨w', hfw', hcase.elim (fun h0 => h0 ▸ hew') fun ⟨_, hwl, hwu⟩ =>
        evalVal_update_sub hwl hwu (fun _ h0 => .loanShr ℓ h0) hew'⟩
  · intro ℓ' ℓ_pl' hLe
    obtain ⟨hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl' hLe
    have hne : ℓ' ≠ ℓ := fun he => hfresh (he ▸ hL_ext_dom ℓ' ℓ_pl' hLe)
    refine ⟨fun hc => hnshr (hcl_imp ℓ' hne hc), fun hc => hnmut ?_, (hL_ne ℓ' hne).trans hLeq⟩
    rcases hc with hE | ⟨B', hB', hBm⟩
    · exact .inl hE
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases hb : (B.absId == A.absId) = Bool.true
      · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB hb; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hBm
        obtain ⟨z₀, hz₀, hmz₀⟩ := List.any_eq_true.mp hBm
        rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z₀, hm, hmz₀⟩⟩
        · exact .inr ⟨B, hB, List.any_eq_true.mpr ⟨z_r, hmem_zr, val_containsLoanMut_update_le hlk hvu id hmz₀⟩⟩
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at hBm
        exact .inr ⟨B, hB, hBm⟩
  · intro ℓ' us hs
    obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ' us hs
    have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq_some; cases hq_some
    exact ⟨hq_some, (hS_ne ℓ' hne).trans hSℓ⟩

private theorem nfrac_sub_le_self (a b : NFrac) : NFrac.le (NFrac.sub a b) a :=
  NFrac.le_sub (NFrac.le_add_left a b)

private theorem nfrac_sub_sub_le (a b : NFrac) : NFrac.le (NFrac.sub a (NFrac.sub a b)) b := by
  intro p
  have ha := (a.fn p).property
  have hb := (b.fn p).property
  simp only [NFrac.sub_fn, Qnn.sub]
  split <;> split <;> simp only [Qnn.zero_val] <;> grind

private theorem OwnIntermWith.mint_loanShr_abs {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {A : RegionAbs} {idx : Nat}
    {z_r z_r' w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {a_r a : PL.Addr}
    {u_pl u_sub : LLBC.Val} {hv_s hu_v : HLLC.Val}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (hall : Ω.AllUniqueAbs)
    (hA : Ω.findAbs? A.absId = some A) (hidx : A.vals[idx]? = some z_r)
    (hl_loan : z_r.lookup vh_loan = some (.loanShr ℓ_s w_s)) (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : z_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : z_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some z_r')
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hfind_self : (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).findSharedLoanVal? ℓ = some v)
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBC L S ρ w_s u_pl hv_s)
    (hul_sub : u_pl.lookup (stripShrValHole vh_sub) = some u_sub)
    (hhl_sub : hllcValLookup? hv_s vh_sub = some hu_v) (hm_v : ValMatchesLLBC L S ρ v u_sub hu_v) :
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr (GF := GF) a_r u_pl (stripShrValHole vh_sub) a -∗
    OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ ={E}=∗
    ∃ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (fracsAbsReq' : AbsId → FracMap)
      (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan),
      ⌜(∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ') ∧ S' ℓ = some (u_sub, hu_v)⌝ ∗
      (L' ℓ ↦addr a) ∗
      OwnIntermWith E prog_hllc L' S' uMap bMap fracsEnv loanFracsEnv fracsAbsReq' fracsAbsOut
        f_pool' FracMap.empty qTargets ls_pool' L_ext S_ext
        (Ω.updateAbsVals A.absId (A.vals.set idx z_r')) ρ := by
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hmem_zr : z_r ∈ A.vals := List.mem_of_getElem? hidx
  have hA_ls : A.containsLoanShr ℓ_s = Bool.true := List.any_eq_true.mpr
    ⟨z_r, hmem_zr, val_lookup_containsLoanShr hl_loan (by simp [LLBCSharp.Val.containsLoanShr])⟩
  have hne_ℓs : ℓ ≠ ℓ_s := fun he => hfresh (he ▸ .inr ⟨A, hmemA, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr hA_ls⟩)
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfresh
  iintro #Haddr_s #Hsha Hst
  unfold OwnIntermWith
  icases Hst with ⟨%hpure, #Hinv, Henv, Habs, Hpool⟩
  have ⟨_, hnd, hls, hcov, hpool_res, _, hshr_a, _, _, hval0, _, _, _⟩ := hpure
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inl ⟨id, w, hd, h⟩))) $$ Henv with ⟨Henv, %hfe_ℓ⟩
  icases (bigSepL_OwnAbsEntry_frac_none (ℓ := ℓ) fun B hB => by
    cases h : B.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inr ⟨B, hB, h⟩))) $$ Habs with ⟨Habs, %hfa_ℓ⟩
  icases (OwnAbsList.focus_abs hnd hmemA).mp $$ Habs with ⟨HA, Habs_rest⟩
  icases OwnAbsEntry.extract_dom $$ HA with ⟨HA, ⟨%hq_dom, _⟩⟩
  have hqr_ℓ : fracsAbsReq A.absId ℓ = none := by
    cases h : fracsAbsReq A.absId ℓ with | none => rfl | some _ =>
      have := hq_dom ℓ (by simp [h])
      exact False.elim (hfresh (.inr ⟨A, hmemA, LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr this⟩))
  let f_pool_c : FracMap := fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ'
  have hcov_c : ∀ ℓ', (f_pool_c ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs =>
    hcov ℓ' (by by_cases he : ℓ' = ℓ <;> simp_all [f_pool_c])
  have hpos_s : optFracIsPos (f_pool_c ℓ_s) := by
    simpa [f_pool_c, hne_ℓs.symm] using hpool_res ℓ_s (.inr ⟨A, hmemA, hA_ls⟩)
  icases shrTokBag_extract_opt L S ℓ hls hcov $$ Hpool with ⟨_, Hpool_c⟩
  icases shrTokBag_split_half_pos L S hpos_s hls hcov_c $$ Hpool_c with ⟨%q_p, %hfp_c, Htok_s, Hpool_h⟩
  have hfp_s : f_pool ℓ_s = some q_p.toShrFrac := by simpa [f_pool_c, hne_ℓs.symm] using hfp_c
  ihave Htok_s' : (∃ a_s' u_pl' hv_s', ⌜S ℓ_s = some (u_pl', hv_s')⌝ ∗
      shrLoanTokFrac (L ℓ_s) q_p.half.toShrFrac u_pl' ∗ (L ℓ_s ↦addr a_s')) $$ [Htok_s]
  · dsimp only [optShrTok]; iexact Htok_s
  icases Htok_s' with ⟨%a_s', %u_pl', %hv_s', %hS_s', Hshr_s, #Haddr_s'⟩
  rw [hS_s] at hS_s'; cases hS_s'
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_s Haddr_s' with %har_eq; subst har_eq
  imod (LLBC.Iris.llbcInv_mint_loanAddr hsub a) $$ Hinv with ⟨%ℓ_pl, #Haddr_pl⟩
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ (some (u_sub, hu_v))
  have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
  have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
  have hS_ℓ : S' ℓ = some (u_sub, hu_v) := ShrCtx.put_self ..
  have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  have hS'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc => hS_ne ℓ' (fun he => hfresh (he ▸ hc))
  let y_rem := optQpAdd (some q_p.half.toShrFrac) (optQpAdd (foldEnvFrac Ω.env fracsEnv ℓ_s) (foldAbsFrac Ω.abs fracsAbsOut ℓ_s))
  let q_use_out : Option ShrFrac := optQpSub (fracsAbsReq A.absId ℓ_s) y_rem
  let q_use_new : Option ShrFrac := optFracAtHole (stripShrValHole vh_sub) q_use_out
  have hft_s_eq : FracMap.add FracMap.empty (f_pool.add ((foldEnvFrac Ω.env fracsEnv).add (foldAbsFrac Ω.abs fracsAbsOut))) ℓ_s =
      optQpAdd (some q_p.half.toShrFrac) y_rem := by
    rw [FracMap.empty_add]; dsimp only [FracMap.add, y_rem]
    rw [hfp_s, show (some q_p.toShrFrac : Option ShrFrac) = optQpAdd (some q_p.half.toShrFrac) (some q_p.half.toShrFrac) from by
      simp [optQpAdd]]
    exact optQpAdd_assoc ..
  have hq_use_out_le_pool : optQpLe q_use_out (some q_p.half.toShrFrac) :=
    optQpLe_optQpSub (hft_s_eq ▸ hshr_a ℓ_s A hmemA hA_ls)
  have hq_use_new : optQpLe q_use_new (some (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac) := by
    rw [optQpLe_iff_nfrac, optToNFrac_some, PosFrac.toShrFrac_val, PosFrac.atHole_val, optToNFrac_atHole]
    have hle_out := (optQpLe_iff_nfrac _ _).mp hq_use_out_le_pool
    rw [optToNFrac_some, PosFrac.toShrFrac_val] at hle_out
    have h_at : ∀ {F₁ F₂ : NFrac} (vh : LLBC.ValHole), NFrac.le F₁ F₂ → NFrac.le (F₁.atHole vh) (F₂.atHole vh) := by
      intro F₁ F₂ vh hle
      induction vh with
      | here => exact hle
      | step vh δ ih => intro p; exact ih (δ :: p)
    exact h_at (stripShrValHole vh_sub) hle_out
  have hq_use_req : optQpLe q_use_out (fracsAbsReq A.absId ℓ_s) := by
    rw [optQpLe_iff_nfrac, optToNFrac_sub]
    exact nfrac_sub_le_self _ _
  have hq_use_rem : optQpLe (optQpSub (fracsAbsReq A.absId ℓ_s) q_use_out) y_rem := by
    rw [optQpLe_iff_nfrac, optToNFrac_sub, optToNFrac_sub]
    exact nfrac_sub_sub_le _ _
  ihave #Haddr_L' : (L' ℓ ↦addr a) $$ []
  · rw [hL_ℓ]; iexact Haddr_pl
  icases (shrLoanTok_carve_optQpLe L L' S S' q_p.half q_use_out hul_sub
    (stripShrValHole_insideSharedValue_false vh_sub) hS_s hS_ℓ hq_use_out_le_pool) $$
    Haddr_s Haddr_L' Hsha Hshr_s with ⟨Hshr_new, Hwand⟩
  let A' : RegionAbs := { A with vals := A.vals.set idx z_r' }
  obtain ⟨_, hlm_z, hbm_z, hbs_z⟩ := val_wrapLoanShr_preserves_mut_and_bor hlk hvu
  have hmut_A : regionAbsLoanMutTys A' = regionAbsLoanMutTys A :=
    list_flatMap_set_eq_of_eq activeLoanMutTys hidx hlm_z
  have hbor_A : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A :=
    list_flatMap_set_eq_of_eq activeBorrowMutTys hidx hbm_z
  have hbshr_A : ∀ ℓ', A'.containsBorrowShrRes ℓ' = A.containsBorrowShrRes ℓ' := fun ℓ' => by
    apply Bool.eq_iff_iff.mpr; simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true]
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hidx
    constructor
    · rintro ⟨z₀, hz₀, hbz⟩
      rcases List.mem_or_eq_of_mem_set hz₀ with hm | rfl
      · exact ⟨z₀, hm, hbz⟩
      · exact ⟨z_r, hmem_zr, (hbs_z ℓ').symm.trans hbz⟩
    · rintro ⟨z₀, hz₀, hbz⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
      have hi' : i < (A.vals.set idx z_r').length := by simp [hi]
      by_cases hie : i = idx
      · subst hie; subst hget
        exact ⟨z_r', list_mem_set_self_local hi', (hbs_z ℓ').trans hbz⟩
      · exact ⟨A.vals[i], list_mem_set_ne_local (Ne.symm hie) hi hi', hbz⟩
  have hlshr_other : ∀ ℓ', ℓ' ≠ ℓ → A.containsLoanShr ℓ' = Bool.true → A'.containsLoanShr ℓ' = Bool.true := by
    intro ℓ' hne hc
    obtain ⟨z₀, hz₀, hcz⟩ := List.any_eq_true.mp hc
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hidx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz₀
    have hi' : i < (A.vals.set idx z_r').length := by simp [hi]
    by_cases hie : i = idx
    · subst hie; subst hget
      have hcnt := val_countLoanShr_eq_of_update_eq (ℓ' := ℓ') hlk hvu (by simp [LLBCSharp.Val.countLoanShr, hne])
      exact List.any_eq_true.mpr ⟨z_r', list_mem_set_self_local hi',
        LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mpr (hcnt.symm ▸ LLBCSharp.Val.containsLoanShr_iff_countLoanShr_pos.mp hcz)⟩
    · exact List.any_eq_true.mpr ⟨A.vals[i], list_mem_set_ne_local (Ne.symm hie) hi hi', hcz⟩
  have hlshr_new : A'.containsLoanShr ℓ = Bool.true := by
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hidx
    have hi' : idx < (A.vals.set idx z_r').length := by simp [hlt]
    exact List.any_eq_true.mpr ⟨z_r', list_mem_set_self_local hi',
      val_lookup_containsLoanShr (LLBCSharp.Val.lookup_of_update hvu) (by simp [LLBCSharp.Val.containsLoanShr])⟩
  have hanc : ∀ vh_a anc w_a, z_r.lookup vh_a = some (.loanShr anc w_a) →
      ∃ u_a hv_a, S anc = some (u_a, hv_a) ∧ ValMatchesLLBC L S ρ w_a u_a hv_a := by
    intro vh_a anc w_a ha
    have hroot_lk : Ω.lookup (.abs A.absId idx) = some z_r := by
      simp [LLBCSharp.State.lookup, hA, hidx]
    have hl_st : Ω.lookup ((LLBCSharp.Hole.abs A.absId idx).append vh_a) = some (.loanShr anc w_a) := by
      rw [LLBCSharp.State.lookup_append hroot_lk]; exact ha
    have hfind_a : Ω.findSharedLoanVal? anc = some w_a :=
      LLBCSharp.State.findSharedLoanVal?_of_lookup_loanShr (hu anc) hl_st (hall.uniqueAbsIn _)
    obtain ⟨u_a, hv_a, hSa, _, hma⟩ := hval0 anc w_a hfind_a
    exact ⟨u_a, hv_a, hSa, hma⟩
  ihave Hag_tr : (TriplesAddrAgree (GF := GF) L S (NestedShrTriple A.vals) -∗
      TriplesAddrAgree L' S' (NestedShrTriple A'.vals)) $$ []
  · iapply (TriplesAddrAgree.mint_transfer hidx hl_loan hl_sub hlk hvu
      (fun ℓ₀ ⟨z, hz, hc⟩ => hL'_fresh ℓ₀ (.inr ⟨A, hmemA,
        LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (List.any_eq_true.mpr ⟨z, hz, hc⟩)⟩))
      (fun ℓ₀ ⟨z, hz, hc⟩ => hS'_fresh ℓ₀ (.inr ⟨A, hmemA,
        LLBCSharp.RegionAbs.containsLoan_of_containsLoanShr (List.any_eq_true.mpr ⟨z, hz, hc⟩)⟩))
      hS_s hmw hul_sub hS_ℓ hanc) $$ Haddr_s Hsha Haddr_L'
  ihave HA' := (OwnAbsEntry.carve_subloan_from_pool (A := A) (A' := A') q_use_out q_use_new hne_ℓs hqr_ℓ hq_use_req rfl
    hmut_A hbor_A hbshr_A hlshr_other (fun _ => hlshr_new)
    (fun ℓ₀ hc => hL'_fresh ℓ₀ (.inr ⟨A, hmemA, hc⟩))
    (fun ℓ₀ hc => hS'_fresh ℓ₀ (.inr ⟨A, hmemA, hc⟩))) $$ Hwand Hag_tr HA
  let q_req_A' : FracMap := FracMap.add (fun ℓ' => if ℓ' == ℓ then q_use_new else none)
    (FracMap.sub (fracsAbsReq A.absId) (fun ℓ' => if ℓ' == ℓ_s then q_use_out else none))
  let fracsAbsReq' : AbsId → FracMap := fun aid => if aid == A.absId then q_req_A' else fracsAbsReq aid
  let f_pool_h : FracMap := fun ℓ' => if ℓ' == ℓ_s then some q_p.half.toShrFrac else f_pool_c ℓ'
  have hcov_h : ∀ ℓ', (f_pool_h ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' hs => by
    by_cases hs2 : ℓ' = ℓ_s
    · subst hs2; exact hcov_c _ hpos_s.isSome
    · exact hcov_c ℓ' (by simpa [f_pool_h, hs2] using hs)
  ihave Hshr_pl0 : shrLoanTokFrac ℓ_pl (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac u_sub $$ [Hshr_new]
  · rw [← hL_ℓ]; iexact Hshr_new
  ihave Hpool' := (shrTokBag_deposit_fresh_single (f_pool := f_pool_h) (a := a) ℓ hls hcov_h
    hL_ℓ hL_ne hS_ℓ hS_ne) $$ Hpool_h Hshr_pl0 Haddr_pl
  ihave Habs_rest' : OwnAbsList E prog_hllc L' S' ρ fracsAbsReq' fracsAbsOut
      (Ω.abs.filter fun B => B.absId != A.absId) $$ [Habs_rest]
  · iapply (OwnAbsList.congr_fracs (fracsReq := fracsAbsReq) (fracsReq' := fracsAbsReq')
      (fracsOut := fracsAbsOut) (fracsOut' := fracsAbsOut)
      (fun B hB => by have := (List.mem_filter.mp hB).2; simp [fracsAbsReq', bne_iff_ne.mp this])
      (fun _ _ => rfl))
    iapply (OwnAbsList.congr_shrCtx fun B hB ℓ₀ hc => hS'_fresh ℓ₀ (.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩))
    iapply (OwnAbsList.congr_loanMap fun B hB ℓ₀ hc => hL'_fresh ℓ₀ (.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)) $$ Habs_rest
  ihave Habs' : OwnAbsList E prog_hllc L' S' ρ fracsAbsReq' fracsAbsOut
      (Ω.updateAbsVals A.absId (A.vals.set idx z_r')).abs $$ [HA' Habs_rest']
  · dsimp only [LLBCSharp.State.updateAbsVals]
    iapply (OwnAbsList.updateAbsVals hnd hmemA).mpr
    isplitl [HA']; · simp only [fracsAbsReq', beq_self_eq_true, ↓reduceIte]; iexact HA'
    · iexact Habs_rest'
  imodintro
  iexists L', S', fracsAbsReq',
    ((FracMap.single ℓ (q_p.half.atHole (stripShrValHole vh_sub)).toShrFrac).add
      (fun ℓ' => if ℓ' == ℓ then none else f_pool_h ℓ')),
    (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool)
  isplitl []; · ipureintro; exact ⟨hL'_fresh, hS_ℓ⟩
  isplitl []; · rw [hL_ℓ]; iexact Haddr_pl
  isplitl []
  · ipureintro
    exact ownIntermPureEmpty_mint_abs hpure hall hA hidx hl_loan hl_sub hlk hvu hfresh hcan hu hu'
      hq_v hL_ext_dom hL_ne hS_ℓ hS_ne hfe_ℓ hfa_ℓ hqr_ℓ hfp_s hq_use_new hq_use_rem
      hfind_self hS_s hmw hul_sub hhl_sub hm_v
  isplitl []; · iexact Hinv
  isplitl [Henv]
  · dsimp only [LLBCSharp.State.updateAbsVals]
    iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hd => ?_) $$ Henv
    exact (OwnIdEntry.congr_loanMap fun ℓ₀ hc => hL'_fresh ℓ₀ (.inl ⟨id', w', hd, hc⟩)).trans
      (OwnIdEntry.congr_shrCtx fun ℓ₀ hc => hS'_fresh ℓ₀ (.inl ⟨id', w', hd, hc⟩))
  · iframe Habs' Hpool'

private theorem OwnIntermWith.mint_loanShr_env {E : CoPset} {prog_hllc : HLLC.Prog}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : HLLCEnv} {id_r : LLBCSharp.Ident}
    {v_r v_r' w_s v : LLBCSharp.Val} {vh_loan vh_sub : LLBCSharp.ValHole}
    {ℓ_s ℓ : LLBCSharp.Loan} {a_r a : PL.Addr} {u_pl : LLBC.Val} {hv_s : HLLC.Val}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hg_eq : Ω.get? id_r = some v_r)
    (hl_loan : v_r.lookup vh_loan = some (.loanShr ℓ_s w_s))
    (hl_sub : w_s.lookup vh_sub = some v)
    (hlk : v_r.lookup ((vh_loan.step .loanShr).append vh_sub) = some v)
    (hvu : v_r.update ((vh_loan.step .loanShr).append vh_sub) (.loanShr ℓ v) = some v_r')
    (hfresh : Ω.FreshLoan ℓ) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.set id_r v_r').UniqueLoanShr)
    (hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → Ω.containsLoan ℓ')
    (hfind_self : (Ω.set id_r v_r').findSharedLoanVal? ℓ = some v)
    (hS_s : S ℓ_s = some (u_pl, hv_s)) (hmw : ValMatchesLLBC L S ρ w_s u_pl hv_s) :
    (L ℓ_s ↦addr a_r) -∗
    LLBC.Iris.HasShrHoleAddr (GF := GF) a_r u_pl (stripShrValHole vh_sub) a -∗
    OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool FracMap.empty qTargets ls_pool L_ext S_ext Ω ρ ={E}=∗
    ∃ (L' : LLBCSharp.Loan → LLBC.Loan) (S' : ShrCtx) (loanFracsEnv' : LLBCSharp.Ident → FracMap)
      (f_pool' : FracMap) (ls_pool' : List LLBCSharp.Loan) (u_sub : LLBC.Val) (hu_v : HLLC.Val),
      ⌜(∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ') ∧
        u_pl.lookup (stripShrValHole vh_sub) = some u_sub ∧
        hllcValLookup? hv_s vh_sub = some hu_v ∧
        S' ℓ = some (u_sub, hu_v)⌝ ∗
      (L' ℓ ↦addr a) ∗
      OwnIntermWith E prog_hllc L' S' uMap bMap fracsEnv loanFracsEnv' fracsAbsReq fracsAbsOut
        f_pool' FracMap.empty qTargets ls_pool' L_ext S_ext (Ω.set id_r v_r') ρ := by
  have hno_br_st : ¬ Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfresh
  have hnot_vr : v_r.containsLoan ℓ = Bool.false := by
    cases hc : v_r.containsLoan ℓ with | false => rfl | true => exact False.elim (hfresh (.inl ⟨id_r, v_r, hg_eq, hc⟩))
  have hin_shr : (toLLBCValHole ((vh_loan.step .loanShr).append vh_sub)).insideSharedValue = Bool.true := by
    rw [toLLBCValHole_insideSharedValue]
    have haux : ∀ r : LLBCSharp.ValHole, ((vh_loan.step .loanShr).append r).insideSharedValue = Bool.true := by
      intro r; induction r with
      | here => rfl
      | step r₀ δ ih => simp [LLBCSharp.ValHole.append, LLBCSharp.ValHole.insideSharedValue, ih]
    exact haux vh_sub
  have hvr_has_loan : valHasNoBorrowMutAndLoans v_r = Bool.false := by
    have hcl : v_r.containsLoanShr ℓ_s = Bool.true :=
      val_lookup_containsLoanShr hl_loan (by simp [LLBCSharp.Val.containsLoanShr])
    cases hno : valHasNoBorrowMutAndLoans v_r with
    | false => rfl
    | true =>
      have hnls := valHasNoLoanShr_of_valHasNoBorrowMutAndLoans hno
      have hfalse : ∀ z : LLBCSharp.Val, valHasNoLoanShr z = Bool.true → z.containsLoanShr ℓ_s = Bool.false := by
        intro z; induction z <;> simp_all [valHasNoLoanShr, LLBCSharp.Val.containsLoanShr]
      rw [hfalse v_r hnls] at hcl; cases hcl
  iintro #Haddr_s #Hsha Hst
  unfold OwnIntermWith
  icases Hst with ⟨%hpure, #Hinv, Henv, Habs, Hpool⟩
  icases (bigSepM_OwnIdEntry_frac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsBorrowShrRes ℓ; · rfl
    · exact False.elim (hno_br_st (.inl ⟨id, w, hd, h⟩))) $$ Henv with ⟨Henv, %hfe_ℓ⟩
  icases (bigSepM_OwnIdEntry_loanFrac_none (ℓ := ℓ) fun id w hd => by
    cases h : w.containsLoanShr ℓ; · rfl
    · exact False.elim (hfresh (.inl ⟨id, w, hd, LLBCSharp.Val.containsLoan_of_containsLoanShr h⟩))) $$ Henv with ⟨Henv, %hfl_ℓ⟩
  have hfr_r : fracsEnv id_r ℓ = none := by
    rw [foldEnvFrac_delete fracsEnv hg_eq] at hfe_ℓ
    dsimp only [FracMap.add] at hfe_ℓ
    cases h1 : fracsEnv id_r ℓ <;>
      cases h2 : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r) fracsEnv ℓ <;>
      simp [h1, h2, optQpAdd] at hfe_ℓ ⊢
  have hfl_r : loanFracsEnv id_r ℓ = none := by
    rw [foldEnvFrac_delete loanFracsEnv hg_eq] at hfl_ℓ
    dsimp only [FracMap.add] at hfl_ℓ
    cases h1 : loanFracsEnv id_r ℓ <;>
      cases h2 : foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω.env id_r) loanFracsEnv ℓ <;>
      simp [h1, h2, optQpAdd] at hfl_ℓ ⊢
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hdel⟩
  icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hopt, Hvf_r⟩
  imod (OwnValLoanFrac.carve_subloan_at_loanShr_sub hsub hl_loan hl_sub hvu hS_s hnot_vr) $$
    Hinv Haddr_s Hsha Hvf_r with
    ⟨%ℓ_pl, %δ, %u_llbc, %v_llbc', %hu_v,
      ⟨%hvl_u, %hupl_lk, %hvl_upd, _, _, %hu_llbc, _⟩, #Haddr_pl, Hshr_pl, Hvf_r'⟩
  obtain ⟨u_sub, hu_s, hul_s, hhl_s, hm_v⟩ := ValMatchesLLBC.lookup hl_sub hmw
  rw [hupl_lk] at hul_s; cases hul_s
  have hloc_some : ∃ loc, idRtLoc? uMap bMap id_r = some loc := by
    cases hloc : idRtLoc? uMap bMap id_r with
    | none => have := hno_r hloc; rw [hvr_has_loan] at this; cases this
    | some loc => exact ⟨loc, rfl⟩
  obtain ⟨loc, hloc⟩ := hloc_some
  ihave Hloc_pt : (loc ↦llbc{Iris.DFrac.own 1} v_llbc) $$ [Hopt]
  · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hopt
  imod (LLBC.Iris.llbcInv_update_inside_sharedValue hsub hvl_u hvl_upd
    (by simpa [LLBC.Val.isLLBC] using hu_llbc) (by simp [LLBC.Val.sizeof]) hin_shr) $$ Hinv Hloc_pt with Hopt'
  let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
  let S' : ShrCtx := S.put ℓ (some (u_llbc.stripShrLoans, hu_v))
  have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
  have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
  have hS_ℓ : S' ℓ = some (u_llbc.stripShrLoans, hu_v) := ShrCtx.put_self ..
  have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
  have hL'_fresh : ∀ ℓ', Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh (he ▸ hc))
  icases ownValLoanFrac_valMatchesLLBC_peek $$ Hvf_r' with ⟨Hvf_r', %hm_vr'⟩
  have hhu_eq : hu_s = hu_v := by
    have hs_step : v_r.lookup (vh_loan.step .loanShr) = some w_s := by simp [LLBCSharp.Val.lookup, hl_loan]
    obtain ⟨w_s', hws_upd, hvr_step_upd⟩ := val_update_append_inv hs_step hvu
    simp only [LLBCSharp.Val.update, hl_loan] at hvr_step_upd
    have hvr'_loan : v_r'.lookup vh_loan = some (.loanShr ℓ_s w_s') := LLBCSharp.Val.lookup_of_update hvr_step_upd
    obtain ⟨_, _, _, _, hm_ws'⟩ := ValMatchesLLBC.lookup hvr'_loan hm_vr'
    have hs_s' := hm_ws'.1
    change S' ℓ_s = _ at hs_s'
    have hne_s : ℓ_s ≠ ℓ := fun he => by subst he; exact False.elim (hfresh (.inl ⟨id_r, v_r, hg_eq,
      val_lookup_containsLoan hl_loan (by simp [LLBCSharp.Val.containsLoan])⟩))
    rw [hS_ne ℓ_s hne_s, hS_s] at hs_s'; cases hs_s'
    have hws'_lk : w_s'.lookup vh_sub = some (.loanShr ℓ v) := LLBCSharp.Val.lookup_of_update hws_upd
    obtain ⟨_, _, _, hhl_ws', hm_lv2⟩ := ValMatchesLLBC.lookup hws'_lk hm_ws'.2
    rw [hhl_s] at hhl_ws'; cases hhl_ws'
    have hs_lv2 := hm_lv2.1
    change S' ℓ = _ at hs_lv2
    rw [hS_ℓ] at hs_lv2; injection hs_lv2 with hp; exact (Prod.mk.inj hp).2.symm
  subst hhu_eq
  have hno_r' : idRtLoc? uMap bMap id_r = none → valHasNoBorrowMutAndLoans v_r' = Bool.true := by
    rw [hloc]; intro h; cases h
  have hρ_r' : v_r'.isBot = Bool.false → ρ.lookup? (identToHLLC id_r) = some hv_r := by
    intro _; refine hρ_r ?_
    cases hv : v_r with
    | bot τ =>
      subst hv
      have hbot : ∀ vh : LLBCSharp.ValHole,
          (LLBCSharp.Val.bot τ).lookup vh = some (.bot τ) ∨ (LLBCSharp.Val.bot τ).lookup vh = none := by
        intro vh; induction vh with
        | here => exact .inl rfl
        | step vh₀ δ ih => refine .inr ?_; rcases ih with h | h <;> cases δ <;> simp [LLBCSharp.Val.lookup, h]
      rcases hbot vh_loan with h | h <;> rw [h] at hl_loan <;> cases hl_loan
    | _ => rfl
  ihave Hopt_full : optPointsToLoc (idRtLoc? uMap bMap id_r) v_llbc' $$ [Hopt']
  · rw [hloc]; dsimp only [optPointsToLoc]; iexact Hopt'
  ihave Hst' := (OwnIntermWith.reassemble_mint_env hpure hg_eq hlk hvu hfresh hcan hu hu' hq_v hL_ext_dom
    hL_ℓ hL_ne hS_ℓ hS_ne hfr_r hfl_r hfind_self hm_v
    (fun x hx => by subst hx; exact hvar_ok) hno_r' hρ_r') $$
    Hinv Haddr_pl Hshr_pl Hopt_full Hvf_r' Hdel Habs Hpool
  imodintro
  iexists L', S',
    (fun id' => if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'),
    ((FracMap.single ℓ (ShrFrac.const δ)).add (fun ℓ' => if ℓ' == ℓ then none else f_pool ℓ')),
    (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool), u_llbc.stripShrLoans, hu_s
  isplitl []; · ipureintro; exact ⟨hL'_fresh, hupl_lk, hhl_s, hS_ℓ⟩
  isplitl []; · rw [hL_ℓ]; iexact Haddr_pl
  · unfold OwnIntermWith; iexact Hst'

private theorem valMatchesLLBC_hllc_unique_of_canTakeImmBor {L : LLBCSharp.Loan → LLBC.Loan}
    {S : ShrCtx} {ρ : HLLCEnv} :
    ∀ {v : LLBCSharp.Val} {u₁ u₂ : LLBC.Val} {hv₁ hv₂ : HLLC.Val},
      v.canTakeImmBor = Bool.true →
      ValMatchesLLBC L S ρ v u₁ hv₁ →
      ValMatchesLLBC L S ρ v u₂ hv₂ →
      hv₁ = hv₂
  | .lit _, _, _, _, _, _, h₁, h₂ | .rawPtr _ _ _, _, _, _, _, _, h₁, h₂ => h₁.2.trans h₂.2.symm
  | .sym _ _, _, _, _, _, _, h₁, h₂ => Option.some.inj (h₁.1.symm.trans h₂.1)
  | .left v₀ _, _, _, _, _, hcan, h₁, h₂ => by
    rcases h₁ with ⟨_, _, _, _, _, rfl, hm₁⟩; rcases h₂ with ⟨_, _, _, _, _, rfl, hm₂⟩
    exact congrArg HLLC.Val.inl (valMatchesLLBC_hllc_unique_of_canTakeImmBor (v := v₀) hcan hm₁ hm₂)
  | .right v₁ _, _, _, _, _, hcan, h₁, h₂ => by
    rcases h₁ with ⟨_, _, _, _, _, rfl, hm₁⟩; rcases h₂ with ⟨_, _, _, _, _, rfl, hm₂⟩
    exact congrArg HLLC.Val.inr (valMatchesLLBC_hllc_unique_of_canTakeImmBor (v := v₁) hcan hm₁ hm₂)
  | .pair v₀ v₁, _, _, _, _, hcan, h₁, h₂ => by
    simp only [LLBCSharp.Val.canTakeImmBor, Bool.and_eq_true] at hcan
    rcases h₁ with ⟨_, _, _, _, _, rfl, hm₁₀, hm₁₁⟩; rcases h₂ with ⟨_, _, _, _, _, rfl, hm₂₀, hm₂₁⟩
    rw [valMatchesLLBC_hllc_unique_of_canTakeImmBor hcan.1 hm₁₀ hm₂₀,
        valMatchesLLBC_hllc_unique_of_canTakeImmBor hcan.2 hm₁₁ hm₂₁]
  | .borrowShr _ _, _, _, _, _, _, h₁, h₂ | .borrowRes _ _, _, _, _, _, _, h₁, h₂ => by
    rcases h₁ with ⟨_, _, hs₁⟩; rcases h₂ with ⟨_, _, hs₂⟩
    rw [hs₁] at hs₂; exact (Prod.mk.inj (Option.some.inj hs₂)).2
  | .borrowMut _ v₀, _, _, _, _, hcan, h₁, h₂ => by
    rcases h₁ with ⟨_, _, hm₁⟩; rcases h₂ with ⟨_, _, hm₂⟩
    exact valMatchesLLBC_hllc_unique_of_canTakeImmBor (v := v₀) hcan hm₁ hm₂
  | .loanShr _ v₀, _, _, _, _, hcan, h₁, h₂ =>
    valMatchesLLBC_hllc_unique_of_canTakeImmBor (v := v₀) hcan h₁.2 h₂.2
  | .bot _, _, _, _, _, hcan, _, _ | .loanMut _ _, _, _, _, _, hcan, _, _
  | .ignored _, _, _, _, _, hcan, _, _ => by simp [LLBCSharp.Val.canTakeImmBor] at hcan

private theorem val_lookup_containsBorrowShrRes {ℓ : LLBCSharp.Loan} :
    ∀ {vh : LLBCSharp.ValHole} {z v : LLBCSharp.Val},
      z.lookup vh = some v → v.containsBorrowShrRes ℓ = Bool.true → z.containsBorrowShrRes ℓ = Bool.true
  | .here, _, _, hlk, hv => by simp only [LLBCSharp.Val.lookup, Option.some.injEq] at hlk; rwa [hlk]
  | .step vh₀ δ, z, _, hlk, hv => by
    cases δ <;> simp only [LLBCSharp.Val.lookup] at hlk
    all_goals
      rcases hq : z.lookup vh₀ with _ | q <;> rw [hq] at hlk
      · cases hlk
      · cases q <;> cases hlk
        exact val_lookup_containsBorrowShrRes hq (by simp_all [LLBCSharp.Val.containsBorrowShrRes])

theorem evalRval_shrBorrow_sound {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {S₀ : LLBCSharp.EnvState} {Ω' : LLBCSharp.State} {p : LLBCSharp.Place} {h : LLBCSharp.Hole}
    {v v' : LLBCSharp.Val} {ℓ : LLBCSharp.Loan} {isRes : Bool} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hres : LLBCSharp.ResolvePlace S₀.Ω (if isRes then .mut else .imm) p h)
    (hlook : S₀.Ω.lookup h = some v) (hvalid : v.canTakeImmBor = Bool.true)
    (hloan : LLBCSharp.SharedLoanStepEnv S₀ v v' ℓ) (hupd : S₀.Ω.update h v' = some Ω')
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω)
    (henv : EnvMatchesBMap bMap env)
    (hq_env : ∀ id w ℓ', S₀.Ω id = some w → w.containsBorrowShrRes ℓ' = Bool.true →
      qTargets ℓ' = none ∨ S₀.Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ' ℓ_pl', L_ext ℓ' = some ℓ_pl' → S₀.Ω.containsLoan ℓ') :
    ⊢ AbsNestedShrAddrAgree (GF := GF) L S S₀.Ω -∗
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      EvalRvalCont E prog_hllc uMap bMap qTargets L_ext S_ext L S S₀.Ω S₀.Ω S₀.ρ
        (if isRes then .reservedBorrow p else .sharedBorrow p)
        (if isRes then .borrowRes ℓ v.ty else .borrowShr ℓ v.ty) Ω' S₀.ρ Φ -∗
      WP (LLBC.Iris.toRuntimeRval env (ofSymbolicRval (if isRes then .reservedBorrow p else .sharedBorrow p)))
        @ s; E [{ Φ }] := by
  obtain ⟨v_root, hid⟩ := ResolvePlace.rootVar_lookup_isSome hres
  have hstrip := canTakeImmBor_stripLoans hvalid
  have hv_root_nb := ResolvePlace.root_isBot_false hres hlook hstrip.1 hid
  have hcl_of : ∀ {Ω₀ : LLBCSharp.State} {h₀ : LLBCSharp.Hole} {ℓ₀ w₀},
      Ω₀.lookup h₀ = some (.loanShr ℓ₀ w₀) → Ω₀.containsLoanShr ℓ₀ := fun hl =>
    (LLBCSharp.State.containsLoanShr_iff_anyValTree _ _).mpr
      (LLBCSharp.State.AnyValTree.of_lookup hl (by simp [LLBCSharp.Val.treeSum, LLBCSharp.fLoanShr]))
  have hΩ'_of : v' = v → Ω' = S₀.Ω := fun hv' => by
    subst hv'
    have := LLBCSharp.State.update_self_of_lookup_uniqueAbsIn (hall.uniqueAbsIn h) hlook
    rw [hupd] at this; exact Option.some.inj this
  unfold OwnIntermWith
  iintro #Habs_addr ⟨%hpure, #Hinv, Henv, Habs, Hpool⟩ HΦ
  have ⟨_, _, hls, hcov, hres_p, _, _, _, _, hval0, _, _, _⟩ := hpure
  have hval : ∀ ℓ₀ v_shr, S₀.Ω.findSharedLoanVal? ℓ₀ = some v_shr →
      ∃ u_pl hv_s, S ℓ₀ = some (u_pl, hv_s) ∧ ValMatchesLLBC L S S₀.ρ v_shr u_pl hv_s :=
    fun ℓ₀ v_shr hf => let ⟨u₀, hv₀, hs₀, _, hm₀⟩ := hval0 ℓ₀ v_shr hf; ⟨u₀, hv₀, hs₀, hm₀⟩
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hid).1 $$ Henv with ⟨Hx, Hdel⟩
  ihave Hx' : (∃ bi v_llbc hv_root,
      ⌜bMap p.rootVar = some bi ∧ (v_root.isBot = Bool.false → S₀.ρ.lookup? (progVar p.rootVar) = some hv_root)⌝ ∗
      ((LLBC.Iris.RtLoc.block bi) ↦llbc{Iris.DFrac.own 1} v_llbc) ∗
      OwnValLoanFrac L S S₀.ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root) $$ [Hx]
  · dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]; iexact Hx
  icases Hx' with ⟨%bi, %v_llbc, %hv_root, ⟨%hb, %hρ_root⟩, Hpt, Hv⟩
  icases ownValLoanFrac_valMatchesLLBC_peek $$ Hv with ⟨Hv, %hm_root⟩
  have he_bi := henv.lookup hb
  obtain ⟨u_tr, hu, hm_v, hwp_v⟩ := translatePlace_of_valMatches (GF := GF) E prog_hllc
    (EnvStepRel.refl S₀.Ω) (fun _ => rfl) hall huniq hall huniq (fun _ _ => rfl) hval hres hlook
    hstrip.1 hstrip.2 hid (hρ_root hv_root_nb) hm_root
  have hwp : ∀ Ψ : HLLC.Iris.Post GF, HLLC.Iris.wpM E prog_hllc
      ((translateRval S₀.Ω (if isRes then .reservedBorrow p else .sharedBorrow p)).substMany S₀.ρ) Ψ =
      iprop(|={E}=> Ψ (.val hu)) := fun Ψ => by cases isRes <;> exact hwp_v Ψ
  have hacc := hasShrLoanAccM_of_pool (GF := GF) (bi := bi) (v_root := v_root) (dq := Iris.DFrac.own 1)
    (v_loc := v_llbc) (hv_root := hv_root) (f_root := fracsEnv (.var p.rootVar))
    (fl_root := loanFracsEnv (.var p.rootVar)) (P_extra := iprop(True))
    hall huniq hls hcov hres_p hval
  ihave Hfin : ((LLBC.Iris.RtLoc.block bi) ↦llbc{Iris.DFrac.own 1} v_llbc) -∗
      OwnValLoanFrac L S S₀.ρ (fracsEnv (.var p.rootVar)) (loanFracsEnv (.var p.rootVar)) v_root v_llbc hv_root -∗
      ([∗map] id ↦ w ∈ Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) S₀.Ω.env (.var p.rootVar),
        OwnIdEntry L S S₀.ρ uMap bMap fracsEnv loanFracsEnv id w) -∗
      OwnAbsList E prog_hllc L S S₀.ρ fracsAbsReq fracsAbsOut S₀.Ω.abs -∗
      shrTokBag L S f_pool ls_pool -∗
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ $$ []
  · iintro Hpt Hv Hdel Habs Hpool
    ihave Hx : OwnIdEntry L S S₀.ρ uMap bMap fracsEnv loanFracsEnv (.var p.rootVar) v_root $$ [Hpt Hv]
    · dsimp only [OwnIdEntry, OwnVarEntry, LLBC.Iris.pointsToVar]
      iexists bi, v_llbc, hv_root; isplit; · ipureintro; exact ⟨hb, hρ_root⟩
      iframe Hpt Hv
    ihave Henv := (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hid).2 $$ [Hx Hdel]
    · iframe Hx Hdel
    unfold OwnIntermWith
    isplitl []; · ipureintro; exact hpure
    iframe Hinv Henv Habs Hpool
  rw [toRuntimeRval_shrRes]
  iapply twp_place_proj_zero_fupd_cps
  iapply (twp_resolvePlaceM_cps hsub hres hacc hid he_bi) $$ Hinv Hpt Hv [Hpool]
  · iframe Hpool
  iintro %a Hfocus
  iexists a; isplit; · ipureintro; rfl
  dsimp only [PlaceFocusM]
  icases Hfocus with (⟨⟨%hr_root, %hns_vh⟩, #Hha, Hpt, Hv, Hpool, _⟩ |
    ⟨%ℓ_s, %q_s, %a_r, %u_pl, %hv_s, %h_loan, %w_s, %atLoan, %vh_sub,
      ⟨%hl_loan, %hS_s, %hmw, %hh_eq⟩, #Haddr_s, Hshr_s, #Hsha, Hclose_foc⟩)
  · have hv_lk : v_root.lookup (holeToValHole h) = some v := by
      have hl' := hlook; rw [State.lookup_eq_root_valLookup, hr_root] at hl'
      simpa [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hid] using hl'
    have hns_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
      rw [toLLBCValHole_insideSharedValue]; exact hns_vh
    rcases hloan with ⟨w, rfl, rfl⟩ | ⟨hnotloan, hfresh, rfl⟩
    · icases (OwnValLoanFrac.lookup_peek hv_lk hns_vh) $$ Hv with
        ⟨%u_llbc, %_, %_, %_, ⟨%hlu, _⟩, Hu, Hrestore_v⟩
      ihave Hpeek_l : (∃ w_llbc, ⌜u_llbc = .loanShr (L ℓ) w_llbc⌝ ∗ OwnValLoanFrac L S S₀.ρ _ _ (.loanShr ℓ w) u_llbc _) $$ [Hu]
      · dsimp only [OwnValLoanFrac]
        icases Hu with ⟨%qk, %qo, %al, %vin, %flin, %hp, #Had, Hpay⟩
        iexists vin; isplitl []; · ipureintro; exact hp.2.1
        iexists qk, qo, al, vin, flin; iframe Had Hpay; ipureintro; exact hp
      icases Hpeek_l with ⟨%w_llbc, %hu_eq, Hu⟩; subst hu_eq
      ihave Hv := Hrestore_v $$ Hu
      imod (LLBC.Iris.llbcInv_sharedReservedBorrow_reuse isRes hsub hlu hns_llbc) $$ Hinv [Hpt]
        with ⟨%u_anon, Hpt, Hanon, _, #Hvc⟩
      · iframe Hha Hpt
      ihave Hst := Hfin $$ Hpt Hv Hdel Habs Hpool
      rw [hΩ'_of rfl]
      imodintro
      iapply (evalRval_shrBorrow_reuse_finish (hcl_of hlook) hm_v.1 hwp) $$ Hst Hanon Hvc HΦ
    · have hfresh_Ω : S₀.Ω.FreshLoan ℓ := hfresh
      have hrel := LLBCSharp.StateRelCore.freshSharedLoan hlook hfresh_Ω hupd
        (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl) (hall.uniqueAbsIn h)
        (fun h' heq => LLBCSharp.ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl)) hvalid
      have huniq' : Ω'.UniqueLoanShr := hrel.preserves_uniqueLoanShr hall huniq
      have hfind_self : Ω'.findSharedLoanVal? ℓ = some v :=
        LLBCSharp.State.findSharedLoanVal?_of_lookup_loanShr (huniq' ℓ)
          (LLBCSharp.State.lookup_of_update hupd)
          (LLBCSharp.Hole.uniqueAbsIn_of_update hupd (hall.uniqueAbsIn h))
      have hroot_hole : S₀.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some v_root := by
        rw [hr_root]; exact hid
      obtain ⟨v_r', hv_upd, hΩ'_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_hole).mp hupd
      have hΩ'_eq : Ω' = S₀.Ω.set (.var p.rootVar) v_r' := by
        rw [hr_root] at hΩ'_pre
        change some (S₀.Ω.set (.var p.rootVar) v_r') = some Ω' at hΩ'_pre
        exact Option.some.inj hΩ'_pre.symm
      subst hΩ'_eq
      have hnot_vr : v_root.containsLoan ℓ = Bool.false := by
        cases hc : v_root.containsLoan ℓ with | false => rfl | true =>
          exact False.elim (hfresh_Ω (.inl ⟨.var p.rootVar, v_root, hid, hc⟩))
      have hno_br_st : ¬ S₀.Ω.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan hfresh_Ω
      icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_bor_eq_none_of_not_containsBorrowShrRes (by
        rw [valContainsBorrowShrRes_eq]
        cases hcb : v_root.containsBorrowShrRes ℓ with | false => rfl | true =>
          exact False.elim (hno_br_st (.inl ⟨.var p.rootVar, v_root, hid, hcb⟩))))).trans
        BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfr_r⟩
      icases ((BI.and_intro .rfl (OwnValLoanFrac.frac_loan_eq_none_of_not_containsLoanShr (by
        cases hcl : v_root.containsLoanShr ℓ with | false => rfl | true =>
          exact False.elim (hfresh_Ω (.inl ⟨.var p.rootVar, v_root, hid,
            LLBCSharp.Val.containsLoan_of_containsLoanShr hcl⟩))))).trans
        BI.persistent_and_sep_mp) $$ Hv with ⟨Hv, %hfl_r⟩
      icases (OwnValLoanFrac.lookup_peek hv_lk hns_vh) $$ Hv with
        ⟨%u_llbc, %hu_lk, %_, %_, ⟨%hlu, %hhl_lk⟩, Hu, Hrestore_v⟩
      icases ownValLoanFrac_valMatchesLLBC_peek $$ Hu with ⟨Hu, %hm_v_lk⟩
      have hhu_eq := valMatchesLLBC_hllc_unique_of_canTakeImmBor hvalid hm_v_lk hm_v
      subst hhu_eq
      ihave Hv := Hrestore_v $$ Hu
      imod (LLBC.Iris.llbcInv_sharedReservedBorrow isRes hsub hlu hns_llbc) $$ Hinv [Hpt]
        with ⟨%ℓ_pl, %u_anon, %v_llbc', %hllbc_upd, Hpt', Hshr1, Hanon, #Haddr_pl, #Hvc⟩
      · iframe Hha Hpt
      icases (OwnValLoanFrac.create_top_loanShr_at_hole hv_lk hv_upd hns_vh hlu hllbc_upd hnot_vr) $$
        Haddr_pl Hshr1 Hv with ⟨%δ, %hu_v, %hhl_v, Hshr_δ, Hv'⟩
      rw [hhl_lk] at hhl_v; cases hhl_v
      let L' : LLBCSharp.Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_llbc.stripShrLoans, hu_lk))
      have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
      have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
      have hS_ℓ : S' ℓ = some (u_llbc.stripShrLoans, hu_lk) := ShrCtx.put_self ..
      have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
      have hL'_fresh : ∀ ℓ', S₀.Ω.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => hL_ne ℓ' (fun he => hfresh_Ω (he ▸ hc))
      have hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none ∨ S₀.Ω.containsLoanShr ℓ' :=
        fun ℓ' hc => hq_env (.var p.rootVar) v_root ℓ' hid (val_lookup_containsBorrowShrRes hv_lk hc)
      have hloc_var : idRtLoc? uMap bMap (.var p.rootVar) = some (.block bi) := by simp [idRtLoc?, hb]
      ihave Hopt' : optPointsToLoc (idRtLoc? uMap bMap (.var p.rootVar)) v_llbc' $$ [Hpt']
      · rw [hloc_var]; dsimp only [optPointsToLoc]; iexact Hpt'
      ihave Hst' := (OwnIntermWith.reassemble_mint_env hpure hid hv_lk hv_upd hfresh_Ω hvalid huniq huniq'
        hq_v hL_ext_dom hL_ℓ hL_ne hS_ℓ hS_ne hfr_r hfl_r hfind_self hm_v_lk
        (fun _ _ => by simp [hloc_var]) (by rw [hloc_var]; intro hh; cases hh)
        (fun _ => hρ_root hv_root_nb)) $$
        Hinv Haddr_pl Hshr_δ Hopt' Hv' Hdel Habs Hpool
      have hcl' : (S₀.Ω.set (.var p.rootVar) v_r').containsLoanShr ℓ :=
        hcl_of (LLBCSharp.State.lookup_of_update hupd)
      imodintro
      iapply (evalRval_shrBorrow_reuse_finish hcl' hS_ℓ hwp hL'_fresh) $$ Hst' [Hanon] [] HΦ
      · rw [hL_ℓ]; iexact Hanon
      · rw [hL_ℓ]; iexact Hvc
  · cases atLoan with
    | true =>
      obtain ⟨rfl, rfl⟩ := hh_eq
      rw [hl_loan] at hlook; cases hlook
      rcases hloan with ⟨w, heq, rfl⟩ | ⟨hnotloan, _, _⟩
      · cases heq
        icases (LLBC.Iris.hasShrHoleAddr_agree (GF := GF)) $$ Hsha [] with %ha
        · dsimp only [stripShrValHole]; iapply LLBC.Iris.HasShrHoleAddr.here
        subst ha
        icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool, _⟩
        imod (LLBC.Iris.llbcInv_alloc_borrowShrRes isRes hsub) $$ Hinv Haddr_s with ⟨%u_anon, Hanon, #Hvc⟩
        ihave Hst := Hfin $$ Hpt Hv Hdel Habs Hpool
        rw [hΩ'_of rfl]
        imodintro
        iapply (evalRval_shrBorrow_reuse_finish (hcl_of hl_loan) hm_v.1 hwp) $$ Hst Hanon Hvc HΦ
      · exact absurd rfl (hnotloan ℓ_s w_s)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hh_eq
      have hl_w : w_s.lookup vh_sub = some v := by
        rw [← lookup_step_loanShr_appendM hl_loan, ← hh_eq]; exact hlook
      icases Hclose_foc $$ Hshr_s with ⟨Hpt, Hv, Hpool, _⟩
      ihave Hst := Hfin $$ Hpt Hv Hdel Habs Hpool
      rcases hloan with ⟨w, rfl, rfl⟩ | ⟨hnotloan, hfresh, rfl⟩
      · icases OwnIntermWith.peek_nested_loanShr_addr hl_loan hl_w hS_s $$
          Habs_addr Haddr_s Hsha Hst with ⟨Hst, #Haddr⟩
        imod (LLBC.Iris.llbcInv_alloc_borrowShrRes isRes hsub) $$ Hinv Haddr with ⟨%u_anon, Hanon, #Hvc⟩
        rw [hΩ'_of rfl]
        imodintro
        iapply (evalRval_shrBorrow_reuse_finish (hcl_of hlook) hm_v.1 hwp) $$ Hst Hanon Hvc HΦ
      · have hfresh_Ω : S₀.Ω.FreshLoan ℓ := hfresh
        have hrel := LLBCSharp.StateRelCore.freshSharedLoan hlook hfresh_Ω hupd
          (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl) (hall.uniqueAbsIn h)
          (fun h' heq => LLBCSharp.ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
            (by rintro ℓ₀ w₀ rfl; exact hnotloan ℓ₀ w₀ rfl)) hvalid
        have huniq' : Ω'.UniqueLoanShr := hrel.preserves_uniqueLoanShr hall huniq
        have hfind_self : Ω'.findSharedLoanVal? ℓ = some v :=
          LLBCSharp.State.findSharedLoanVal?_of_lookup_loanShr (huniq' ℓ)
            (LLBCSharp.State.lookup_of_update hupd)
            (LLBCSharp.Hole.uniqueAbsIn_of_update hupd (hall.uniqueAbsIn h))
        have hfind_s : S₀.Ω.findSharedLoanVal? ℓ_s = some w_s :=
          State.findSharedLoanVal?_of_lookup (huniq ℓ_s) hl_loan (hall.uniqueAbsIn h_loan)
            (by simp [LLBCSharp.Val.findSharedLoan?])
        have hq_v_shr : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → S₀.Ω.containsLoanShr ℓ' :=
          fun ℓ' hc => hshr_bor ℓ_s w_s ℓ' hfind_s (val_lookup_containsBorrowShrRes hl_w hc)
        have hcl' : Ω'.containsLoanShr ℓ := hcl_of (LLBCSharp.State.lookup_of_update hupd)
        have hh_root : h.root = h_loan.root := by
          have haux : ∀ r : LLBCSharp.ValHole, ((h_loan.step .loanShr).append r).root = h_loan.root := by
            intro r; induction r <;> simp [LLBCSharp.Hole.append, LLBCSharp.Hole.root, *]
          rw [hh_eq, haux]
        have hh_vh : holeToValHole h = ((holeToValHole h_loan).step .loanShr).append vh_sub := by
          have haux : ∀ r : LLBCSharp.ValHole,
              holeToValHole ((h_loan.step .loanShr).append r) =
                ((holeToValHole h_loan).step .loanShr).append r := by
            intro r; induction r <;> simp [LLBCSharp.Hole.append, holeToValHole, LLBCSharp.ValHole.append, *]
          rw [hh_eq, haux]
        cases hr_loan : h_loan.root with
        | id id_r =>
          have hl_ln := hl_loan; rw [State.lookup_eq_root_valLookup, hr_loan] at hl_ln
          dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl_ln
          cases hg_r : S₀.Ω.get? id_r with
          | none => rw [hg_r] at hl_ln; cases hl_ln
          | some v_r =>
            rw [hg_r] at hl_ln; dsimp only [Option.bind] at hl_ln
            have hlk_vr : v_r.lookup (((holeToValHole h_loan).step .loanShr).append vh_sub) = some v := by
              rw [val_lookup_append (u := w_s) (by simp [LLBCSharp.Val.lookup, hl_ln]), hl_w]
            have hroot_h : S₀.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some v_r := by
              rw [hh_root, hr_loan]; exact hg_r
            obtain ⟨v_r', hvu_vr, hΩ'_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_h).mp hupd
            rw [hh_vh] at hvu_vr
            have hΩ'_eq : Ω' = S₀.Ω.set id_r v_r' := by
              rw [hh_root, hr_loan] at hΩ'_pre
              change some (S₀.Ω.set id_r v_r') = some Ω' at hΩ'_pre
              exact Option.some.inj hΩ'_pre.symm
            subst hΩ'_eq
            imod (OwnIntermWith.mint_loanShr_env hsub hg_r hl_ln hl_w hlk_vr hvu_vr hfresh_Ω hvalid
              huniq huniq' (fun ℓ' hc => .inr (hq_v_shr ℓ' hc)) hL_ext_dom hfind_self hS_s hmw) $$
              Haddr_s Hsha Hst with
              ⟨%L', %S', %loanFracsEnv', %f_pool', %ls_pool', %u_sub, %hu_v,
                ⟨%hL'_fresh, %hul_sub, %hhl_sub, %hS_ℓ⟩, #Haddr_pl, Hst'⟩
            obtain ⟨u_sub', hu_s, hul_s, hhl_s, hm_v_sub⟩ := ValMatchesLLBC.lookup hl_w hmw
            rw [hul_sub] at hul_s; cases hul_s; rw [hhl_sub] at hhl_s; cases hhl_s
            have hhu_eq := valMatchesLLBC_hllc_unique_of_canTakeImmBor hvalid hm_v_sub hm_v
            subst hhu_eq
            imod (LLBC.Iris.llbcInv_alloc_borrowShrRes isRes hsub) $$ Hinv Haddr_pl with ⟨%u_anon, Hanon, #Hvc⟩
            imodintro
            iapply (evalRval_shrBorrow_reuse_finish hcl' hS_ℓ hwp hL'_fresh) $$ Hst' Hanon Hvc HΦ
        | abs absId idx =>
          have hl_ln := hl_loan; rw [State.lookup_eq_root_valLookup, hr_loan] at hl_ln
          dsimp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup] at hl_ln
          cases hA : S₀.Ω.findAbs? absId with
          | none => rw [hA] at hl_ln; cases hl_ln
          | some A =>
            rw [hA] at hl_ln; dsimp only [Option.bind] at hl_ln
            cases hidx : A.vals[idx]? with
            | none => rw [hidx] at hl_ln; cases hl_ln
            | some z_r =>
              rw [hidx] at hl_ln; dsimp only [Option.bind] at hl_ln
              have hA_find : S₀.Ω.abs.find? (fun B => B.absId == absId) = some A := by
                simpa [LLBCSharp.State.findAbs?] using hA
              have hA_beq := List.find?_some hA_find
              have hA_id : A.absId = absId := beq_iff_eq.mp hA_beq
              subst hA_id
              have hlk_zr : z_r.lookup (((holeToValHole h_loan).step .loanShr).append vh_sub) = some v := by
                rw [val_lookup_append (u := w_s) (by simp [LLBCSharp.Val.lookup, hl_ln]), hl_w]
              have hroot_h : S₀.Ω.lookup (LLBCSharp.Hole.ofRoot h.root) = some z_r := by
                rw [hh_root, hr_loan]; simp [LLBCSharp.Hole.ofRoot, LLBCSharp.State.lookup, hA, hidx]
              obtain ⟨z_r', hvu_zr, hΩ'_pre⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_h).mp hupd
              rw [hh_vh] at hvu_zr
              obtain ⟨hlt_idx, _⟩ := List.getElem?_eq_some_iff.mp hidx
              have hΩ'_eq : Ω' = S₀.Ω.updateAbsVals A.absId (A.vals.set idx z_r') := by
                rw [hh_root, hr_loan] at hΩ'_pre
                simp only [LLBCSharp.Hole.ofRoot, LLBCSharp.State.update, hA, hlt_idx, ↓reduceIte] at hΩ'_pre
                exact Option.some.inj hΩ'_pre.symm
              subst hΩ'_eq
              obtain ⟨u_sub, hu_s, hul_sub, hhl_sub, hm_v_sub⟩ := ValMatchesLLBC.lookup hl_w hmw
              have hhu_eq := valMatchesLLBC_hllc_unique_of_canTakeImmBor hvalid hm_v_sub hm_v
              subst hhu_eq
              imod (OwnIntermWith.mint_loanShr_abs hsub hall hA hidx hl_ln hl_w hlk_zr hvu_zr hfresh_Ω hvalid
                huniq huniq' hq_v_shr hL_ext_dom hfind_self hS_s hmw hul_sub hhl_sub hm_v_sub) $$
                Haddr_s Hsha Hst with
                ⟨%L', %S', %fracsAbsReq', %f_pool', %ls_pool', ⟨%hL'_fresh, %hS_ℓ⟩, #Haddr_pl, Hst'⟩
              imod (LLBC.Iris.llbcInv_alloc_borrowShrRes isRes hsub) $$ Hinv Haddr_pl with ⟨%u_anon, Hanon, #Hvc⟩
              imodintro
              iapply (evalRval_shrBorrow_reuse_finish hcl' hS_ℓ hwp hL'_fresh) $$ Hst' Hanon Hvc HΦ

/-- Combined Option A soundness theorem for all `EvalRvalEnv` forms (delegating non-shared-borrow
    rvalues to `evalRval_ops_sound` and shared/reserved borrows to `evalRval_shrBorrow_sound`). -/
theorem evalRval_sound {s : Iris.Stuckness} {E : CoPset} {prog_hllc : HLLC.Prog}
    {env : PL.Iris.VarEnv} {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed} {bMap : LLBCSharp.Var → Option PL.BlockId}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {m : LLBCSharp.SymMode} {S₀ S₁ : LLBCSharp.EnvState}
    {rv : LLBCSharp.Rval} {v : LLBCSharp.Val} {Φ : PL.Iris.RtVal → IProp GF}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) (heval : LLBCSharp.EvalRvalEnv m S₀ rv v S₁)
    (hall : S₀.Ω.AllUniqueAbs) (huniq : S₀.Ω.UniqueLoanShr) (hclean : S₀.Ω.LoanShrClean)
    (hshr_bor : State.SharedLoansBorrowsHaveLoan S₀.Ω) (hwf : S₀.RhoWF)
    (henv : EnvMatchesBMap bMap env)
    (hq_bor : ∀ ℓ q, qTargets ℓ = some q → S₀.Ω.containsBorrowShrRes ℓ)
    (hq_env : ∀ id w ℓ', S₀.Ω id = some w → w.containsBorrowShrRes ℓ' = Bool.true →
      qTargets ℓ' = none ∨ S₀.Ω.containsLoanShr ℓ')
    (hL_ext_dom : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → S₀.Ω.containsLoan ℓ) :
    ⊢ AbsNestedShrAddrAgree (GF := GF) L S S₀.Ω -∗
      OwnIntermWith E prog_hllc L S uMap bMap fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool FracMap.empty qTargets ls_pool L_ext S_ext S₀.Ω S₀.ρ -∗
      EvalRvalCont E prog_hllc uMap bMap qTargets L_ext S_ext L S S₀.Ω S₀.Ω S₀.ρ rv v S₁.Ω S₁.ρ Φ -∗
      WP (LLBC.Iris.toRuntimeRval env (ofSymbolicRval rv)) @ s; E [{ Φ }] := by
  by_cases hshr : ∃ p, rv = .sharedBorrow p ∨ rv = .reservedBorrow p
  · cases heval with
    | sharedBorrow hr hl hval hloan hup =>
      exact evalRval_shrBorrow_sound (GF := GF) (isRes := Bool.false) hsub hr hl hval hloan hup hall huniq
        hshr_bor henv hq_env hL_ext_dom
    | reservedBorrow hr hl hval hloan hup =>
      exact evalRval_shrBorrow_sound (GF := GF) (isRes := Bool.true) hsub hr hl hval hloan hup hall huniq
        hshr_bor henv hq_env hL_ext_dom
    | _ => exfalso; rcases hshr with ⟨_, h | h⟩ <;> cases h
  · have hnot : ∀ p, rv ≠ .sharedBorrow p ∧ rv ≠ .reservedBorrow p :=
      fun p => ⟨fun h => hshr ⟨p, .inl h⟩, fun h => hshr ⟨p, .inr h⟩⟩
    iintro _ Hst HΦ
    iapply (evalRval_ops_sound (GF := GF) hsub heval hnot hall huniq hclean hshr_bor hwf henv hq_bor hL_ext_dom) $$ Hst HΦ

end GeneralShrBorrowMain

end LeanDev.LLBCSharp.IrisWP
