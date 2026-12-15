/-
  Iris-Style Notations, Simplification Sets, and Stepping Tactics for `ITree` Weakest Preconditions
  (`LeanDev/ITree/Iris/Tactics.lean`).

  Provides:
  - Scoped `ITREE_WP` notations (`ITREE_WP[MSpecs; Φ_unwind; Φ_abort] t @ M {{ r, Q }}`,
    `ITREE_WP[MSpecs; Φ_panic] t @ M {{ r, Q }}`,
    `ITREE_WP[MSpecs] t @ M {{ r, Q }}`, `ITREE_WP t @ M {{ r, Q }}`) and lightweight unexpanders.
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

scoped syntax "ITREE_WP[" term "; " term "; " term "] " term:max " @ " term ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP[" term "; " term "; " term "] " term:max ppSpace itreeWpPostcond : term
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
  | `(ITREE_WP[$ms; $fu; $fa] $t @ $M $post:itreeWpPostcond) => do
    ``(wpWithAbort $ms $M $fu $fa $t $(← parseItreePost post))
  | `(ITREE_WP[$ms; $fu; $fa] $t $post:itreeWpPostcond) => do
    ``(wpWithAbort $ms ⊤ $fu $fa $t $(← parseItreePost post))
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

@[app_unexpander wpWithAbort]
meta def unexpandWpWithAbort : PrettyPrinter.Unexpander
  | `($_ $ms $M $fu $fa $t $Φ) => do
    let inner : TSyntax `itreeWpPostcondInner ← match Φ with
      | `(fun $r:ident => iprop($Q)) => `(itreeWpPostcondInner| $r:ident, $Q:term)
      | `(fun $r:ident => $Q) => `(itreeWpPostcondInner| $r:ident, $Q:term)
      | _ => `(itreeWpPostcondInner| $Φ:term)
    let post : TSyntax `itreeWpPostcond ← `(itreeWpPostcond| {{ $inner }})
    let isFalseUnwind := match fu with
      | `(iprop(False)) | `(False) => true
      | _ => false
    let isFalseAbort := match fa with
      | `(iprop(False)) | `(False) => true
      | _ => false
    let isEmptyMs := match ms with
      | `(MagicSpecs.empty) => true
      | _ => false
    let isTop := match M with
      | `(⊤) => true
      | _ => false
    if isFalseAbort then
      match isEmptyMs, isFalseUnwind, isTop with
      | true, true, true => `(ITREE_WP $t $post:itreeWpPostcond)
      | true, true, false => `(ITREE_WP $t @ $M $post:itreeWpPostcond)
      | false, true, true => `(ITREE_WP[$ms] $t $post:itreeWpPostcond)
      | false, true, false => `(ITREE_WP[$ms] $t @ $M $post:itreeWpPostcond)
      | _, false, true => `(ITREE_WP[$ms; $fu] $t $post:itreeWpPostcond)
      | _, false, false => `(ITREE_WP[$ms; $fu] $t @ $M $post:itreeWpPostcond)
    else if isTop then
      `(ITREE_WP[$ms; $fu; $fa] $t $post:itreeWpPostcond)
    else
      `(ITREE_WP[$ms; $fu; $fa] $t @ $M $post:itreeWpPostcond)
  | _ => throw ()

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
  {E : Effect.{0}} {M : CoPset} {Φ_unwind Φ_abort Φ_panic : IProp GF}
  {Φ_fail : FailPost GF} {R S : Type}

-- `wpPure`
theorem wpPure_ret (r : R) (Φ : R → IProp GF) :
    wpPure M (.ret r) Φ = iprop(|={M}=> Φ r) := wpWithAbort_ret r Φ

theorem wpPure_later (t' : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPure M (.later t') Φ = iprop(|={M}=> ▷ wpPure M t' Φ) := wpWithAbort_later t' Φ

theorem wpPure_unwind (Φ : R → IProp GF) :
    wpPure M (ITree.unwind : ITree (BaseE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_unwind Φ

theorem wpPure_abort (Φ : R → IProp GF) :
    wpPure M (ITree.abort : ITree (BaseE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_abort Φ

theorem wpPure_ub (Φ : R → IProp GF) :
    wpPure M (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

theorem fupd_wpPure (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpPure M t Φ) = wpPure M t Φ := fupd_wpWithAbort t Φ

theorem wpPure_fupd (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPure M t (fun r => iprop(|={M}=> Φ r)) = wpPure M t Φ := wpWithAbort_fupd t Φ

theorem wpPure_bind_eq (t : ITree (BaseE ⊕ₑ EmptyE) R) (k : R → ITree (BaseE ⊕ₑ EmptyE) S)
    (Φ : S → IProp GF) :
    wpPure M (ITree.bind t k) Φ = wpPure M t (fun r => wpPure M (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpPure_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ EmptyE)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpPure M (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpPure M (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

-- `wpPureWith`
theorem wpPureWith_ret (r : R) (Φ : R → IProp GF) :
    wpPureWith M Φ_panic (.ret r) Φ = iprop(|={M}=> Φ r) := wpWithAbort_ret r Φ

theorem wpPureWith_later (t' : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPureWith M Φ_panic (.later t') Φ = iprop(|={M}=> ▷ wpPureWith M Φ_panic t' Φ) :=
  wpWithAbort_later t' Φ

theorem wpPureWith_unwind (Φ : R → IProp GF) :
    wpPureWith M Φ_panic (ITree.unwind : ITree (BaseE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> Φ_panic) :=
  wpWithAbort_unwind Φ

theorem wpPureWith_abort (Φ : R → IProp GF) :
    wpPureWith M Φ_panic (ITree.abort : ITree (BaseE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_abort Φ

theorem wpPureWith_ub (Φ : R → IProp GF) :
    wpPureWith M Φ_panic (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

theorem fupd_wpPureWith (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpPureWith M Φ_panic t Φ) = wpPureWith M Φ_panic t Φ := fupd_wpWithAbort t Φ

theorem wpPureWith_fupd (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPureWith M Φ_panic t (fun r => iprop(|={M}=> Φ r)) = wpPureWith M Φ_panic t Φ :=
  wpWithAbort_fupd t Φ

theorem wpPureWith_bind_eq (t : ITree (BaseE ⊕ₑ EmptyE) R) (k : R → ITree (BaseE ⊕ₑ EmptyE) S)
    (Φ : S → IProp GF) :
    wpPureWith M Φ_panic (ITree.bind t k) Φ =
      wpPureWith M Φ_panic t (fun r => wpPureWith M Φ_panic (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpPureWith_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ EmptyE)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpPureWith M Φ_panic (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpPureWith M Φ_panic (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

-- `wpPureWithFail`
theorem wpPureWithFail_ret (r : R) (Φ : R → IProp GF) :
    wpPureWithFail M Φ_fail (.ret r) Φ = iprop(|={M}=> Φ r) := wpWithAbort_ret r Φ

theorem wpPureWithFail_later (t' : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPureWithFail M Φ_fail (.later t') Φ = iprop(|={M}=> ▷ wpPureWithFail M Φ_fail t' Φ) :=
  wpWithAbort_later t' Φ

theorem wpPureWithFail_unwind (Φ : R → IProp GF) :
    wpPureWithFail M Φ_fail (ITree.unwind : ITree (BaseE ⊕ₑ EmptyE) R) Φ =
      iprop(|={M}=> Φ_fail.onUnwind) :=
  wpWithAbort_unwind Φ

theorem wpPureWithFail_abort (Φ : R → IProp GF) :
    wpPureWithFail M Φ_fail (ITree.abort : ITree (BaseE ⊕ₑ EmptyE) R) Φ =
      iprop(|={M}=> Φ_fail.onAbort) :=
  wpWithAbort_abort Φ

theorem wpPureWithFail_ub (Φ : R → IProp GF) :
    wpPureWithFail M Φ_fail (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

theorem fupd_wpPureWithFail (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpPureWithFail M Φ_fail t Φ) = wpPureWithFail M Φ_fail t Φ := fupd_wpWithAbort t Φ

theorem wpPureWithFail_fupd (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPureWithFail M Φ_fail t (fun r => iprop(|={M}=> Φ r)) = wpPureWithFail M Φ_fail t Φ :=
  wpWithAbort_fupd t Φ

theorem wpPureWithFail_bind_eq (t : ITree (BaseE ⊕ₑ EmptyE) R)
    (k : R → ITree (BaseE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPureWithFail M Φ_fail (ITree.bind t k) Φ =
      wpPureWithFail M Φ_fail t (fun r => wpPureWithFail M Φ_fail (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpPureWithFail_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ EmptyE)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpPureWithFail M Φ_fail (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpPureWithFail M Φ_fail (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

-- `wpPureWithAbort`
theorem wpPureWithAbort_ret (r : R) (Φ : R → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort (.ret r) Φ = iprop(|={M}=> Φ r) := wpWithAbort_ret r Φ

theorem wpPureWithAbort_later (t' : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort (.later t') Φ =
      iprop(|={M}=> ▷ wpPureWithAbort M Φ_unwind Φ_abort t' Φ) :=
  wpWithAbort_later t' Φ

theorem wpPureWithAbort_unwind (Φ : R → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort (ITree.unwind : ITree (BaseE ⊕ₑ EmptyE) R) Φ =
      iprop(|={M}=> Φ_unwind) :=
  wpWithAbort_unwind Φ

theorem wpPureWithAbort_abort (Φ : R → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort (ITree.abort : ITree (BaseE ⊕ₑ EmptyE) R) Φ =
      iprop(|={M}=> Φ_abort) :=
  wpWithAbort_abort Φ

theorem wpPureWithAbort_ub (Φ : R → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) R) Φ =
      iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

theorem fupd_wpPureWithAbort (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpPureWithAbort M Φ_unwind Φ_abort t Φ) =
      wpPureWithAbort M Φ_unwind Φ_abort t Φ := fupd_wpWithAbort t Φ

theorem wpPureWithAbort_fupd (t : ITree (BaseE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort t (fun r => iprop(|={M}=> Φ r)) =
      wpPureWithAbort M Φ_unwind Φ_abort t Φ :=
  wpWithAbort_fupd t Φ

theorem wpPureWithAbort_bind_eq (t : ITree (BaseE ⊕ₑ EmptyE) R)
    (k : R → ITree (BaseE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort (ITree.bind t k) Φ =
      wpPureWithAbort M Φ_unwind Φ_abort t
        (fun r => wpPureWithAbort M Φ_unwind Φ_abort (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpPureWithAbort_mrec_call {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ EmptyE)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpPureWithAbort M Φ_unwind Φ_abort (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpPureWithAbort M Φ_unwind Φ_abort (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

-- `wpM`
theorem wpM_ret [HasMagicSpecs GF E] (r : R) (Φ : R → IProp GF) :
    wpM (E := E) M (.ret r) Φ = iprop(|={M}=> Φ r) := wpWithAbort_ret r Φ

theorem wpM_later [HasMagicSpecs GF E] (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpM M (.later t') Φ = iprop(|={M}=> ▷ wpM M t' Φ) := wpWithAbort_later t' Φ

theorem wpM_unwind [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpM (E := E) M (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_unwind Φ

theorem wpM_abort [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpM (E := E) M (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_abort Φ

theorem wpM_ub [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpM (E := E) M (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

theorem fupd_wpM [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpM M t Φ) = wpM M t Φ := fupd_wpWithAbort t Φ

theorem wpM_fupd [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpM M t (fun r => iprop(|={M}=> Φ r)) = wpM M t Φ := wpWithAbort_fupd t Φ

theorem wpM_bind_eq [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R)
    (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpM M (ITree.bind t k) Φ = wpM M t (fun r => wpM M (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpM_mrec_call [HasMagicSpecs GF E] {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpM M (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpM M (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

-- `wpMWith`
theorem wpMWith_ret [HasMagicSpecs GF E] (r : R) (Φ : R → IProp GF) :
    wpMWith (E := E) M Φ_panic (.ret r) Φ = iprop(|={M}=> Φ r) := wpWithAbort_ret r Φ

theorem wpMWith_later [HasMagicSpecs GF E] (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpMWith M Φ_panic (.later t') Φ = iprop(|={M}=> ▷ wpMWith M Φ_panic t' Φ) :=
  wpWithAbort_later t' Φ

theorem wpMWith_unwind [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWith (E := E) M Φ_panic (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> Φ_panic) :=
  wpWithAbort_unwind Φ

theorem wpMWith_abort [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWith (E := E) M Φ_panic (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_abort Φ

theorem wpMWith_ub [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWith (E := E) M Φ_panic (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

theorem fupd_wpMWith [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpMWith M Φ_panic t Φ) = wpMWith M Φ_panic t Φ := fupd_wpWithAbort t Φ

theorem wpMWith_fupd [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpMWith M Φ_panic t (fun r => iprop(|={M}=> Φ r)) = wpMWith M Φ_panic t Φ :=
  wpWithAbort_fupd t Φ

theorem wpMWith_bind_eq [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R)
    (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpMWith M Φ_panic (ITree.bind t k) Φ =
      wpMWith M Φ_panic t (fun r => wpMWith M Φ_panic (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpMWith_mrec_call [HasMagicSpecs GF E] {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpMWith M Φ_panic (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpMWith M Φ_panic (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

-- `wpMWithFail`
theorem wpMWithFail_ret [HasMagicSpecs GF E] (r : R) (Φ : R → IProp GF) :
    wpMWithFail (E := E) M Φ_fail (.ret r) Φ = iprop(|={M}=> Φ r) := wpWithAbort_ret r Φ

theorem wpMWithFail_later [HasMagicSpecs GF E] (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpMWithFail M Φ_fail (.later t') Φ = iprop(|={M}=> ▷ wpMWithFail M Φ_fail t' Φ) :=
  wpWithAbort_later t' Φ

theorem wpMWithFail_unwind [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWithFail (E := E) M Φ_fail (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_fail.onUnwind) :=
  wpWithAbort_unwind Φ

theorem wpMWithFail_abort [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWithFail (E := E) M Φ_fail (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_fail.onAbort) :=
  wpWithAbort_abort Φ

theorem wpMWithFail_ub [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWithFail (E := E) M Φ_fail (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ = iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

-- `wpMWithAbort`
theorem wpMWithAbort_ret [HasMagicSpecs GF E] (r : R) (Φ : R → IProp GF) :
    wpMWithAbort (E := E) M Φ_unwind Φ_abort (.ret r) Φ = iprop(|={M}=> Φ r) :=
  wpWithAbort_ret r Φ

theorem wpMWithAbort_later [HasMagicSpecs GF E] (t' : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpMWithAbort M Φ_unwind Φ_abort (.later t') Φ =
      iprop(|={M}=> ▷ wpMWithAbort M Φ_unwind Φ_abort t' Φ) :=
  wpWithAbort_later t' Φ

theorem wpMWithAbort_unwind [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWithAbort (E := E) M Φ_unwind Φ_abort (ITree.unwind : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_unwind) :=
  wpWithAbort_unwind Φ

theorem wpMWithAbort_abort [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWithAbort (E := E) M Φ_unwind Φ_abort (ITree.abort : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> Φ_abort) :=
  wpWithAbort_abort Φ

theorem wpMWithAbort_ub [HasMagicSpecs GF E] (Φ : R → IProp GF) :
    wpMWithAbort (E := E) M Φ_unwind Φ_abort (ITree.ub : ITree (BaseE ⊕ₑ E) R) Φ =
      iprop(|={M}=> False) :=
  wpWithAbort_ub Φ

theorem fupd_wpMWithAbort [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpMWithAbort M Φ_unwind Φ_abort t Φ) = wpMWithAbort M Φ_unwind Φ_abort t Φ :=
  fupd_wpWithAbort t Φ

theorem wpMWithAbort_fupd [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpMWithAbort M Φ_unwind Φ_abort t (fun r => iprop(|={M}=> Φ r)) =
      wpMWithAbort M Φ_unwind Φ_abort t Φ :=
  wpWithAbort_fupd t Φ

theorem wpMWithAbort_bind_eq [HasMagicSpecs GF E] (t : ITree (BaseE ⊕ₑ E) R)
    (k : R → ITree (BaseE ⊕ₑ E) S) (Φ : S → IProp GF) :
    wpMWithAbort M Φ_unwind Φ_abort (ITree.bind t k) Φ =
      wpMWithAbort M Φ_unwind Φ_abort t (fun r => wpMWithAbort M Φ_unwind Φ_abort (k r) Φ) :=
  wpWithAbort_bind_eq t k Φ

theorem wpMWithAbort_mrec_call [HasMagicSpecs GF E] {F : Type} {Args Ret : F → Type}
    (D : (fn : F) → Args fn → ITree (CallE F Args Ret ⊕ₑ (BaseE ⊕ₑ E)) (Ret fn))
    (fn : F) (x : Args fn) (Φ : Ret fn → IProp GF) :
    wpMWithAbort M Φ_unwind Φ_abort (ITree.mrec D (ITree.call fn x)) Φ =
      iprop(|={M}=> ▷ wpMWithAbort M Φ_unwind Φ_abort (ITree.mrec D (D fn x)) Φ) :=
  wpWithAbort_mrec_call D fn x Φ

end AbbrevLemmas

/-- Simp attribute for pure `ITree` reductions and `wp` normalization rules. -/
register_simp_attr itree_wp_simp

/-- Normalize pure monadic `ITree`, `mrec`, and `catchUnwind` combinators in the goal without
    stepping `▷` or `wp`. -/
macro "wp_simp" : tactic =>
  `(tactic|
    simp only [itree_wp_simp, pure_eq_ret, bind_eq_bind, bind_ret, bind_later, bind_vis,
      bind_ret_right, bind_assoc, bind_unwind, bind_abort, bind_ub,
      mrec_ret, mrec_vis_inr, mrec_bind, mrec_unwind, mrec_abort, mrec_ub,
      translate_ret, translate_later, translate_bind,
      translate_unwind, translate_abort, translate_ub,
      translate_unwind_base, translate_abort_base, translate_ub_base,
      translate_unwind_refl, translate_abort_refl, translate_ub_refl,
      translate_unwind_inl, translate_abort_inl, translate_ub_inl,
      translate_unwind_inr, translate_abort_inr, translate_ub_inr,
      catchUnwind_ret, catchUnwind_later, catchUnwind_vis_unwind, catchUnwind_unwind,
      catchUnwind_vis_abort, catchUnwind_abort, catchUnwind_vis_ub, catchUnwind_ub,
      catchUnwind_vis_inr, SumE_O_inl, SumE_O_inr])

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

/-- Reduce a `wp*` leaf (`.ret`, `.unwind`, `.abort`, `.ub`) and discharge trivial pure
    postconditions `|={M}=> ⌜φ⌝` while leaving spatial/ghost goals intact. -/
macro "wp_val" : tactic =>
  `(tactic|
    (try simp only [
      wpPure_ret, wpPureWith_ret, wpPureWithFail_ret, wpPureWithAbort_ret,
      wpM_ret, wpMWith_ret, wpMWithFail_ret, wpMWithAbort_ret,
      wp_ret, wpWith_ret, wpWithFail_ret, wpWithAbort_ret,
      wpPure_unwind, wpPureWith_unwind, wpPureWithFail_unwind, wpPureWithAbort_unwind,
      wpM_unwind, wpMWith_unwind, wpMWithFail_unwind, wpMWithAbort_unwind,
      wp_unwind, wpWith_unwind, wpWithFail_unwind, wpWithAbort_unwind,
      wp_vis_unwind, wpWith_vis_unwind, wpWithFail_vis_unwind, wpWithAbort_vis_unwind,
      wp_panic, wpWith_panic, wp_vis_panic, wpWith_vis_panic,
      wpPure_abort, wpPureWith_abort, wpPureWithFail_abort, wpPureWithAbort_abort,
      wpM_abort, wpMWith_abort, wpMWithFail_abort, wpMWithAbort_abort,
      wp_abort, wpWith_abort, wpWithFail_abort, wpWithAbort_abort,
      wp_vis_abort, wpWith_vis_abort, wpWithFail_vis_abort, wpWithAbort_vis_abort,
      wpPure_ub, wpPureWith_ub, wpPureWithFail_ub, wpPureWithAbort_ub,
      wpM_ub, wpMWith_ub, wpMWithFail_ub, wpMWithAbort_ub,
      wp_ub, wpWith_ub, wpWithFail_ub, wpWithAbort_ub,
      wp_vis_ub, wpWith_vis_ub, wpWithFail_vis_ub, wpWithAbort_vis_ub,
      FailPost.none_onUnwind, FailPost.none_onAbort,
      FailPost.unwindOnly_onUnwind, FailPost.unwindOnly_onAbort,
      FailPost.allowAbort_onUnwind, FailPost.allowAbort_onAbort,
      FailPost.allowAll_onUnwind, FailPost.allowAll_onAbort,
      fupd_wpPure, fupd_wpPureWith, fupd_wpPureWithFail, fupd_wpPureWithAbort,
      fupd_wpM, fupd_wpMWith, fupd_wpMWithFail, fupd_wpMWithAbort,
      fupd_wp, fupd_wpWith, fupd_wpWithFail, fupd_wpWithAbort, fupd_idem_eq];
     wp_finish_pure))

/-- Simplify pure monadic `ITree` steps (`pure`, `bind`, `unwind`, `abort`, `ub`, `mrec`,
    `catchUnwind`) and `wp*` leaf/absorption rules, automatically discharging trivial pure
    postconditions. -/
macro "wp_pures" : tactic =>
  `(tactic|
    (try simp only [itree_wp_simp, pure_eq_ret, bind_eq_bind, bind_ret, bind_later, bind_vis,
      bind_ret_right, bind_assoc, bind_unwind, bind_abort, bind_ub,
      mrec_ret, mrec_vis_inr, mrec_bind, mrec_unwind, mrec_abort, mrec_ub,
      translate_ret, translate_later, translate_bind,
      translate_unwind, translate_abort, translate_ub,
      translate_unwind_base, translate_abort_base, translate_ub_base,
      translate_unwind_refl, translate_abort_refl, translate_ub_refl,
      translate_unwind_inl, translate_abort_inl, translate_ub_inl,
      translate_unwind_inr, translate_abort_inr, translate_ub_inr,
      catchUnwind_ret, catchUnwind_later, catchUnwind_vis_unwind, catchUnwind_unwind,
      catchUnwind_vis_abort, catchUnwind_abort, catchUnwind_vis_ub, catchUnwind_ub,
      catchUnwind_vis_inr, SumE_O_inl, SumE_O_inr,
      wpPure_ret, wpPureWith_ret, wpPureWithFail_ret, wpPureWithAbort_ret,
      wpM_ret, wpMWith_ret, wpMWithFail_ret, wpMWithAbort_ret,
      wp_ret, wpWith_ret, wpWithFail_ret, wpWithAbort_ret,
      wpPure_unwind, wpPureWith_unwind, wpPureWithFail_unwind, wpPureWithAbort_unwind,
      wpM_unwind, wpMWith_unwind, wpMWithFail_unwind, wpMWithAbort_unwind,
      wp_unwind, wpWith_unwind, wpWithFail_unwind, wpWithAbort_unwind,
      wp_vis_unwind, wpWith_vis_unwind, wpWithFail_vis_unwind, wpWithAbort_vis_unwind,
      wp_panic, wpWith_panic, wp_vis_panic, wpWith_vis_panic,
      wpPure_abort, wpPureWith_abort, wpPureWithFail_abort, wpPureWithAbort_abort,
      wpM_abort, wpMWith_abort, wpMWithFail_abort, wpMWithAbort_abort,
      wp_abort, wpWith_abort, wpWithFail_abort, wpWithAbort_abort,
      wp_vis_abort, wpWith_vis_abort, wpWithFail_vis_abort, wpWithAbort_vis_abort,
      wpPure_ub, wpPureWith_ub, wpPureWithFail_ub, wpPureWithAbort_ub,
      wpM_ub, wpMWith_ub, wpMWithFail_ub, wpMWithAbort_ub,
      wp_ub, wpWith_ub, wpWithFail_ub, wpWithAbort_ub,
      wp_vis_ub, wpWith_vis_ub, wpWithFail_vis_ub, wpWithAbort_vis_ub,
      FailPost.none_onUnwind, FailPost.none_onAbort,
      FailPost.unwindOnly_onUnwind, FailPost.unwindOnly_onAbort,
      FailPost.allowAbort_onUnwind, FailPost.allowAbort_onAbort,
      FailPost.allowAll_onUnwind, FailPost.allowAll_onAbort,
      fupd_wpPure, fupd_wpPureWith, fupd_wpPureWithFail, fupd_wpPureWithAbort,
      fupd_wpM, fupd_wpMWith, fupd_wpMWithFail, fupd_wpMWithAbort,
      fupd_wp, fupd_wpWith, fupd_wpWithFail, fupd_wpWithAbort,
      wpPure_fupd, wpPureWith_fupd, wpPureWithFail_fupd, wpPureWithAbort_fupd,
      wpM_fupd, wpMWith_fupd, wpMWithFail_fupd, wpMWithAbort_fupd,
      wp_fupd, wpWith_fupd, wpWithFail_fupd, wpWithAbort_fupd, fupd_idem_eq];
     wp_finish_pure))

/-- Apply `WP-bind` to the outermost `ITree.bind` in the WP goal (after associating nested binds). -/
macro "wp_bind" : tactic =>
  `(tactic|
    (try simp only [pure_eq_ret, bind_eq_bind, bind_assoc, bind_ret, bind_ret_right];
     first
       | rw [wpPure_bind_eq] | rw [wpPureWith_bind_eq]
       | rw [wpPureWithFail_bind_eq] | rw [wpPureWithAbort_bind_eq]
       | rw [wpM_bind_eq] | rw [wpMWith_bind_eq]
       | rw [wpMWithFail_bind_eq] | rw [wpMWithAbort_bind_eq]
       | rw [wp_bind_eq] | rw [wpWith_bind_eq]
       | rw [wpWithFail_bind_eq] | rw [wpWithAbort_bind_eq]
       | erw [wpPure_bind_eq] | erw [wpPureWith_bind_eq]
       | erw [wpPureWithFail_bind_eq] | erw [wpPureWithAbort_bind_eq]
       | erw [wpM_bind_eq] | erw [wpMWith_bind_eq]
       | erw [wpMWithFail_bind_eq] | erw [wpMWithAbort_bind_eq]
       | erw [wp_bind_eq] | erw [wpWith_bind_eq]
       | erw [wpWithFail_bind_eq] | erw [wpWithAbort_bind_eq]))

/-- Unfold one `.later` constructor in the WP goal to `|={M}=> ▷ wp* ...`. -/
macro "wp_later" : tactic =>
  `(tactic|
    (first
       | rw [wpPure_later] | rw [wpPureWith_later]
       | rw [wpPureWithFail_later] | rw [wpPureWithAbort_later]
       | rw [wpM_later] | rw [wpMWith_later]
       | rw [wpMWithFail_later] | rw [wpMWithAbort_later]
       | rw [wp_later] | rw [wpWith_later]
       | rw [wpWithFail_later] | rw [wpWithAbort_later]
       | erw [wpPure_later] | erw [wpPureWith_later]
       | erw [wpPureWithFail_later] | erw [wpPureWithAbort_later]
       | erw [wpM_later] | erw [wpMWith_later]
       | erw [wpMWithFail_later] | erw [wpMWithAbort_later]
       | erw [wp_later] | erw [wpWith_later]
       | erw [wpWithFail_later] | erw [wpWithAbort_later]))

/-- Unfold one `.later` constructor and step into the `|={M}=> ▷` modalities (`imodintro; inext`). -/
macro "wp_step_later" : tactic =>
  `(tactic| (wp_later; imodintro; inext))

/-- Unfold `ITree.mrec D (ITree.call fn x)` in a WP goal to `|={M}=> ▷ wp* ... (ITree.mrec D (D fn x))`. -/
macro "wp_mrec" : tactic =>
  `(tactic|
    (first
       | rw [wpPure_mrec_call] | rw [wpPureWith_mrec_call]
       | rw [wpPureWithFail_mrec_call] | rw [wpPureWithAbort_mrec_call]
       | rw [wpM_mrec_call] | rw [wpMWith_mrec_call]
       | rw [wpMWithFail_mrec_call] | rw [wpMWithAbort_mrec_call]
       | rw [wp_mrec_call] | rw [wpWith_mrec_call]
       | rw [wpWithFail_mrec_call] | rw [wpWithAbort_mrec_call]
       | erw [wpPure_mrec_call] | erw [wpPureWith_mrec_call]
       | erw [wpPureWithFail_mrec_call] | erw [wpPureWithAbort_mrec_call]
       | erw [wpM_mrec_call] | erw [wpMWith_mrec_call]
       | erw [wpMWithFail_mrec_call] | erw [wpMWithAbort_mrec_call]
       | erw [wp_mrec_call] | erw [wpWith_mrec_call]
       | erw [wpWithFail_mrec_call] | erw [wpWithAbort_mrec_call]))

end LeanDev.ITree.Iris
