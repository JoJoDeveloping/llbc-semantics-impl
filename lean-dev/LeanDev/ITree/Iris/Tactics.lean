/-
  Iris-Style Notations, Simplification Sets, and Stepping Tactics for `ITree` Weakest Preconditions
  (`LeanDev/ITree/Iris/Tactics.lean`).

  Provides:
  - Scoped `ITREE_WP` notations (`ITREE_WP[MSpecs; Φ_panic] t @ M {{ r, Q }}`,
    `ITREE_WP[MSpecs] t @ M {{ r, Q }}`, `ITREE_WP t @ M {{ r, Q }}`) and lightweight unexpander.
  - `wp_simp` / `wp_pures` / `wp_val` / `wp_bind` / `wp_later` / `wp_mrec` tactics.
-/
import Lean
import LeanDev.ITree.Iris.WeakestPre

namespace LeanDev.ITree.Iris

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanDev.ITree
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Scoped `ITREE_WP` Notations & Lightweight Pretty-Printer -/

declare_syntax_cat itreeWpPostcondInner
syntax ident ", " term : itreeWpPostcondInner
syntax term : itreeWpPostcondInner

declare_syntax_cat itreeWpPostcond
syntax "{" noWs "{ " itreeWpPostcondInner " }" noWs "}" : itreeWpPostcond

scoped syntax "ITREE_WP[" term "; " term "] " term:max " @ " term ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP[" term "; " term "] " term:max ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP[" term "] " term:max " @ " term ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP[" term "] " term:max ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP " term:max " @ " term ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP " term:max ppSpace itreeWpPostcond : term

private def parseItreePost (stx : TSyntax `itreeWpPostcond) : MacroM (TSyntax `term) := do
  match stx with
  | `(itreeWpPostcond| {{ $inner:itreeWpPostcondInner }}) =>
    match inner with
    | `(itreeWpPostcondInner| $r:ident, $Q:term) => `(fun $r => iprop($Q))
    | `(itreeWpPostcondInner| $Φ:term) => return Φ
    | _ => Macro.throwUnsupported
  | _ => Macro.throwUnsupported

macro_rules
  | `(ITREE_WP[$ms; $fp] $t @ $M $post:itreeWpPostcond) => do
    ``(wpWith $ms $M $fp $t $(← parseItreePost post))
  | `(ITREE_WP[$ms; $fp] $t $post:itreeWpPostcond) => do
    ``(wpWith $ms ⊤ $fp $t $(← parseItreePost post))
  | `(ITREE_WP[$ms] $t @ $M $post:itreeWpPostcond) => do
    ``(wp $ms $M $t $(← parseItreePost post))
  | `(ITREE_WP[$ms] $t $post:itreeWpPostcond) => do
    ``(wp $ms ⊤ $t $(← parseItreePost post))
  | `(ITREE_WP $t @ $M $post:itreeWpPostcond) => do
    ``(wpPure $M $t $(← parseItreePost post))
  | `(ITREE_WP $t $post:itreeWpPostcond) => do
    ``(wpPure ⊤ $t $(← parseItreePost post))

@[app_unexpander wpWith]
meta def unexpandWpWith : PrettyPrinter.Unexpander
  | `($_ $ms $M $fp $t $Φ) => do
    let inner : TSyntax `itreeWpPostcondInner ← match Φ with
      | `(fun $r:ident => iprop($Q)) => `(itreeWpPostcondInner| $r:ident, $Q:term)
      | `(fun $r:ident => $Q) => `(itreeWpPostcondInner| $r:ident, $Q:term)
      | _ => `(itreeWpPostcondInner| $Φ:term)
    let post : TSyntax `itreeWpPostcond ← `(itreeWpPostcond| {{ $inner }})
    let isFalsePanic := match fp with
      | `(iprop(False)) | `(False) => true
      | _ => false
    let isEmptyMs := match ms with
      | `(MagicSpecs.empty) => true
      | _ => false
    let isTop := match M with
      | `(⊤) => true
      | _ => false
    match isEmptyMs, isFalsePanic, isTop with
    | true, true, true => `(ITREE_WP $t $post:itreeWpPostcond)
    | true, true, false => `(ITREE_WP $t @ $M $post:itreeWpPostcond)
    | false, true, true => `(ITREE_WP[$ms] $t $post:itreeWpPostcond)
    | false, true, false => `(ITREE_WP[$ms] $t @ $M $post:itreeWpPostcond)
    | _, false, true => `(ITREE_WP[$ms; $fp] $t $post:itreeWpPostcond)
    | _, false, false => `(ITREE_WP[$ms; $fp] $t @ $M $post:itreeWpPostcond)
  | _ => throw ()

/-! ## 2. `ITree` WP Simplification Attribute and Tactics -/

section AbbrevLemmas

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
  {E : Effect.{0}} {M : CoPset} {R S : Type}

theorem wpPure_ret (r : R) (Φ : R → IProp GF) :
    wpPure M (.ret r) Φ = iprop(|={M}=> Φ r) := wpWith_ret r Φ

theorem wpPure_later (t' : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPure M (.later t') Φ = iprop(|={M}=> ▷ wpPure M t' Φ) := wpWith_later t' Φ

theorem wpPure_bind_eq (t : ITree (BaseE ⊕ₑ EmptyE) R) (k : R → ITree (BaseE ⊕ₑ EmptyE) S)
    (Φ : S → IProp GF) :
    wpPure M (ITree.bind t k) Φ = wpPure M t (fun r => wpPure M (k r) Φ) :=
  wpWith_bind_eq t k Φ

theorem wpPure_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ EmptyE)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpPure M (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpPure M (ITree.mrec D (D fn x)) Φ) :=
  wpWith_mrec_call D fn x Φ

theorem wpM_ret [HasMagicSpecs GF E] (r : R) (Φ : R → IProp GF) :
    wpM (E := E) M (.ret r) Φ = iprop(|={M}=> Φ r) := wpWith_ret r Φ

theorem wpM_later [HasMagicSpecs GF E] (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpM M (.later t') Φ = iprop(|={M}=> ▷ wpM M t' Φ) := wpWith_later t' Φ

theorem wpM_bind_eq [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R)
    (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpM M (ITree.bind t k) Φ = wpM M t (fun r => wpM M (k r) Φ) :=
  wpWith_bind_eq t k Φ

theorem wpM_mrec_call [HasMagicSpecs GF E] {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpM M (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpM M (ITree.mrec D (D fn x)) Φ) :=
  wpWith_mrec_call D fn x Φ

end AbbrevLemmas

/-- Simp attribute for pure `ITree` reductions and `wp` normalization rules. -/
register_simp_attr itree_wp_simp

/-- Normalize pure monadic `ITree` and `mrec` combinators in the goal without stepping `▷` or `wp`. -/
macro "wp_simp" : tactic =>
  `(tactic|
    simp only [itree_wp_simp, pure_eq_ret, bind_eq_bind, bind_ret, bind_later, bind_vis,
      bind_ret_right, bind_assoc, bind_panic, bind_ub,
      mrec_ret, mrec_vis_inr, mrec_bind, SumE_O_inl, SumE_O_inr])

/-- Discharge `… ⊢ |={M}=> ⌜φ⌝` purely at the syntactic level (`FUpd.fupd ... (BIBase.pure ...)`)
    without ever invoking `isDefEq` / `FromPure` on arbitrary spatial or `▷` `IProp GF` goals. -/
private def wpFinishPureCore : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let (isPM, concl) ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let fn := tgt.getAppFn
    let n := tgt.getAppNumArgs
    if fn.isConstOf ``_root_.Iris.ProofMode.Entails' && n == 4 then
      return (true, tgt.appArg!.consumeMData)
    else if fn.isConstOf ``_root_.Iris.BI.BIBase.Entails && n == 4 then
      return (false, tgt.appArg!.consumeMData)
    else if fn.isConstOf ``_root_.Iris.BI.BIBase.EmpValid && n == 3 then
      return (false, tgt.appArg!.consumeMData)
    else
      return (false, tgt)
  unless concl.isAppOfArity ``_root_.Iris.FUpd.fupd 5 do return
  let inner := (concl.getArg! 4).consumeMData
  unless inner.isAppOfArity ``_root_.Iris.BI.BIBase.pure 3 do return
  if isPM then
    evalTactic (← `(tactic|
      try (imodintro; ipureintro; first | done | rfl | trivial | decide | omega)))
  else
    evalTactic (← `(tactic|
      try (refine (_root_.Iris.BI.pure_intro ?_).trans _root_.Iris.fupd_intro;
           first | done | rfl | trivial | decide | omega)))

elab "wp_finish_pure" : tactic => wpFinishPureCore

/-- Reduce a `wpWith`/`wp`/`wpM`/`wpPure` leaf (`.ret`, `.panic`, `.ub`) and discharge trivial pure
    postconditions `|={M}=> ⌜φ⌝` while leaving spatial/ghost goals intact. -/
macro "wp_val" : tactic =>
  `(tactic|
    (try simp only [wpWith_ret, wp_ret, wpPure_ret, wpM_ret,
      wpWith_panic, wp_panic, wpWith_vis_panic, wp_vis_panic,
      wpWith_ub, wp_ub, wpWith_vis_ub, wp_vis_ub, fupd_wpWith, fupd_wp, fupd_idem_eq];
     wp_finish_pure))

/-- Simplify pure monadic `ITree` steps (`pure`, `bind`, `panic`, `ub`, `mrec` pure steps) and
    `wp` leaf/absorption rules, automatically discharging trivial pure postconditions. -/
macro "wp_pures" : tactic =>
  `(tactic|
    (try simp only [itree_wp_simp, pure_eq_ret, bind_eq_bind, bind_ret, bind_later, bind_vis,
      bind_ret_right, bind_assoc, bind_panic, bind_ub,
      mrec_ret, mrec_vis_inr, mrec_bind, SumE_O_inl, SumE_O_inr,
      wpWith_ret, wp_ret, wpPure_ret, wpM_ret,
      wpWith_panic, wp_panic, wpWith_vis_panic, wp_vis_panic,
      wpWith_ub, wp_ub, wpWith_vis_ub, wp_vis_ub,
      fupd_wpWith, fupd_wp, wpWith_fupd, wp_fupd, fupd_idem_eq];
     wp_finish_pure))

/-- Apply `WP-bind` to the outermost `ITree.bind` in the WP goal (after associating nested binds). -/
macro "wp_bind" : tactic =>
  `(tactic|
    (try simp only [pure_eq_ret, bind_eq_bind, bind_assoc, bind_ret, bind_ret_right];
     first
       | rw [wp_bind_eq] | erw [wp_bind_eq]
       | rw [wpPure_bind_eq] | erw [wpPure_bind_eq]
       | rw [wpM_bind_eq] | erw [wpM_bind_eq]
       | erw [wpWith_bind_eq]))

/-- Unfold one `.later` constructor in the WP goal to `|={M}=> ▷ wpWith ...`. -/
macro "wp_later" : tactic =>
  `(tactic|
    (first
       | rw [wp_later] | erw [wp_later]
       | rw [wpPure_later] | erw [wpPure_later]
       | rw [wpM_later] | erw [wpM_later]
       | erw [wpWith_later]))

/-- Unfold one `.later` constructor and step into the `|={M}=> ▷` modalities (`imodintro; inext`). -/
macro "wp_step_later" : tactic =>
  `(tactic| (wp_later; imodintro; inext))

/-- Unfold `ITree.mrec D (ITree.call fn x)` in a WP goal to `|={M}=> ▷ wpWith ... (ITree.mrec D (D fn x))`. -/
macro "wp_mrec" : tactic =>
  `(tactic|
    (first
       | rw [wp_mrec_call] | erw [wp_mrec_call]
       | rw [wpPure_mrec_call] | erw [wpPure_mrec_call]
       | rw [wpM_mrec_call] | erw [wpM_mrec_call]
       | erw [wpWith_mrec_call]))

end LeanDev.ITree.Iris
