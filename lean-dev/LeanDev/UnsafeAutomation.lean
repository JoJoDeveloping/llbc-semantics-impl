/-
  Comprehensive Iris Proof Automation for Unsafe Examples (`LeanDev/UnsafeAutomation.lean`).

  Provides:
  1. Pure list, tuple, and `ModelVal` / `DataVal` unpacking (`unpack_len_lists`, `decode_model_val`,
     `ModelValHasTy.inv_*`, `DataValHasTy.inv_*`).
  2. Automated `PL.Iris` / `LWP` symbolic execution (`pl_bind`, `pl_step`, `pl_steps`),
     automatically synthesizing `EctxItem` binds, matching `↦cell` / `↦slice` / `↦sz` in the
     Iris ProofMode spatial context, and re-bundling `ownBlocks` on `callWrap` return.
  3. High-level `ExternFnBodySound` entry & exit combinators (`externFnBodySound_nullary`,
     `externFnBodySound_unary_plain`, `externFnBodySound_unary_mut`, `externFnBodySound_unary_shr`,
     `externFnBodySound_binary_plain_plain`, `externFnBodySound_binary_mut_plain`,
     `externFnBodySound_binary_shr_plain`, `extern_unpack`, `extern_post_plain`,
     `extern_post_mut_0`, `extern_post_shr_0`, `extern_post`, `concreteAbsInterpG_*`).
  4. `ITree` / `SpecE` client stepping (`wp_spec`, `itree_step`, `itree_steps`, `ofDomains` /
     `ofDomainsFix` / `ofHoareAll` / `ofAtomic` lemmas).
-/
import Lean
import LeanDev.LinkedProg
import LeanDev.ITree.Iris.Tactics
import LeanDev.LLBCSharp.SpecE

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic Qq
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode _root_.Iris.ProgramLogic
open LeanDev.ITree LeanDev.ITree.Iris

namespace LeanDev.UnsafeAutomation

/-! ## 1. Pure List, Tuple, and `ModelVal` / `DataVal` Unpacking Automation -/

section PureUnpacking

theorem list_eq_nil_of_len_eq_zero {α : Type _} {xs : List α} (h : xs.length = 0) : xs = [] :=
  List.eq_nil_of_length_eq_zero h

theorem list_exists_1_of_len_eq {α : Type _} {xs : List α} (h : xs.length = 1) :
    ∃ x₀, xs = [x₀] := by
  rcases xs with _ | ⟨x₀, _ | _⟩ <;> simp_all

theorem list_exists_2_of_len_eq {α : Type _} {xs : List α} (h : xs.length = 2) :
    ∃ x₀ x₁, xs = [x₀, x₁] := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | _⟩⟩ <;> simp_all

theorem list_exists_3_of_len_eq {α : Type _} {xs : List α} (h : xs.length = 3) :
    ∃ x₀ x₁ x₂, xs = [x₀, x₁, x₂] := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;> simp_all

theorem list_exists_4_of_len_eq {α : Type _} {xs : List α} (h : xs.length = 4) :
    ∃ x₀ x₁ x₂ x₃, xs = [x₀, x₁, x₂, x₃] := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;> simp_all

@[simp]
theorem shrTokMatch_nil_iff
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)} :
    LLBCSharp.IrisWP.ShrTokMatch xs [] ↔ xs = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil

theorem shrTokMatch_singleton_inv
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {p : LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.Ty × LLBCSharp.DataVal}
    (h : LLBCSharp.IrisWP.ShrTokMatch xs [p]) :
    ∃ x, xs = [x] ∧
      x.1 = p.1 ∧ x.2.1 = p.2.1 ∧
      LLBCSharp.IrisWP.ShrPlainValTy p.2.2.1 x.2.2.2 p.2.2.2 ∧
      x.2.2.2.sizeof = p.2.2.1.sizeof := by
  cases h with
  | cons hx hrest =>
    cases hrest
    exact ⟨_, rfl, hx⟩

private def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  let e ← whnf e
  return e.nat?

private def unpackOneLenHyp : TacticM Bool := do
  let g ← getMainGoal
  let lctx ← g.withContext getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← g.withContext do instantiateMVars decl.type
    let ty := ty.consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    -- Check if lhs is `List.length xs` (or rhs is `List.length xs` and lhs is nat literal)
    let lhs' := lhs.consumeMData
    let rhs' := rhs.consumeMData
    let (_hId, xs, nOpt) ← g.withContext do
      if lhs'.isAppOfArity ``List.length 2 then
        let xs := lhs'.appArg!
        let nOpt ← evalNatLit? rhs'
        pure (decl.fvarId, xs, nOpt)
      else if rhs'.isAppOfArity ``List.length 2 then
        let xs := rhs'.appArg!
        let nOpt ← evalNatLit? lhs'
        pure (decl.fvarId, xs, nOpt)
      else
        pure (decl.fvarId, lhs', none)
    let some n := nOpt | continue
    if n > 4 then continue
    let hIdent := mkIdent decl.userName
    -- Flip if needed so h : xs.length = n
    let isFlipped := rhs'.isAppOfArity ``List.length 2 && !(lhs'.isAppOfArity ``List.length 2)
    let xsIsFVar := xs.consumeMData.isFVar
    match n with
    | 0 =>
      if isFlipped then
        evalTactic (← `(tactic| have h_nil_tmp := LeanDev.UnsafeAutomation.list_eq_nil_of_len_eq_zero ($hIdent).symm))
      else
        evalTactic (← `(tactic| have h_nil_tmp := LeanDev.UnsafeAutomation.list_eq_nil_of_len_eq_zero $hIdent))
      evalTactic (← `(tactic| try clear $hIdent))
      if xsIsFVar then
        evalTactic (← `(tactic| try subst h_nil_tmp))
      return true
    | 1 =>
      if isFlipped then
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_1_of_len_eq ($hIdent).symm))
      else
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_1_of_len_eq $hIdent))
      evalTactic (← `(tactic| try clear $hIdent))
      if xsIsFVar then
        try evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, rfl⟩))
        catch _ => evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _⟩))
      else
        evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _⟩))
      return true
    | 2 =>
      if isFlipped then
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_2_of_len_eq ($hIdent).symm))
      else
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_2_of_len_eq $hIdent))
      evalTactic (← `(tactic| try clear $hIdent))
      if xsIsFVar then
        try evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, rfl⟩))
        catch _ => evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _⟩))
      else
        evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _⟩))
      return true
    | 3 =>
      if isFlipped then
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_3_of_len_eq ($hIdent).symm))
      else
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_3_of_len_eq $hIdent))
      evalTactic (← `(tactic| try clear $hIdent))
      if xsIsFVar then
        try evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _, rfl⟩))
        catch _ => evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _, _⟩))
      else
        evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _, _⟩))
      return true
    | 4 =>
      if isFlipped then
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_4_of_len_eq ($hIdent).symm))
      else
        evalTactic (← `(tactic| have h_ex_tmp := LeanDev.UnsafeAutomation.list_exists_4_of_len_eq $hIdent))
      evalTactic (← `(tactic| try clear $hIdent))
      if xsIsFVar then
        try evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _, _, rfl⟩))
        catch _ => evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _, _, _⟩))
      else
        evalTactic (← `(tactic| rcases h_ex_tmp with ⟨_, _, _, _, _⟩))
      return true
    | _ => continue
  return false

/-- Automatically destruct all hypotheses of shape `xs.length = k` (for `k ∈ {0, 1, 2, 3, 4}`)
    into `xs = []`, `xs = [x₀]`, ..., substituting `xs` when it is a free variable. -/
elab "unpack_len_lists" : tactic => do
  for _ in [:16] do
    let changed ← unpackOneLenHyp
    if !changed then break

/-! ### `ModelValHasTy` & `DataValHasTy` Inversion Lemmas -/

theorem ModelValHasTy.inv_nat {mv : LLBC.ModelVal} (h : LLBC.ModelValHasTy mv .nat) :
    ∃ n : Nat, mv = .nat n := by
  cases h with | nat n => exact ⟨n, rfl⟩

theorem ModelValHasTy.inv_int {mv : LLBC.ModelVal} (h : LLBC.ModelValHasTy mv .int) :
    ∃ i : Int, mv = .int i := by
  cases h with | int i => exact ⟨i, rfl⟩

theorem ModelValHasTy.inv_bool {mv : LLBC.ModelVal} (h : LLBC.ModelValHasTy mv .bool) :
    ∃ b : Bool, mv = .bool b := by
  cases h with | bool b => exact ⟨b, rfl⟩

theorem ModelValHasTy.inv_unit {mv : LLBC.ModelVal} (h : LLBC.ModelValHasTy mv .unit) :
    mv = .unit := by
  cases h; rfl

theorem ModelValHasTy.inv_prod {mv : LLBC.ModelVal} {ma mb : LLBC.ModelTy}
    (h : LLBC.ModelValHasTy mv (.prod ma mb)) :
    ∃ a b, mv = .prod a b ∧ LLBC.ModelValHasTy a ma ∧ LLBC.ModelValHasTy b mb := by
  cases h with | prod ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem ModelValHasTy.inv_sum {mv : LLBC.ModelVal} {ma mb : LLBC.ModelTy}
    (h : LLBC.ModelValHasTy mv (.sum ma mb)) :
    (∃ a, mv = .inl a ∧ LLBC.ModelValHasTy a ma) ∨
    (∃ b, mv = .inr b ∧ LLBC.ModelValHasTy b mb) := by
  cases h with
  | inl ha => exact .inl ⟨_, rfl, ha⟩
  | inr hb => exact .inr ⟨_, rfl, hb⟩

theorem ModelValHasTy.inv_list {mv : LLBC.ModelVal} {ma : LLBC.ModelTy}
    (h : LLBC.ModelValHasTy mv (.list ma)) :
    mv = .listNil ∨
    (∃ hd tl, mv = .listCons hd tl ∧ LLBC.ModelValHasTy hd ma ∧ LLBC.ModelValHasTy tl (.list ma)) := by
  cases h with
  | listNil => exact .inl rfl
  | listCons hhd htl => exact .inr ⟨_, _, rfl, hhd, htl⟩

theorem DataValHasTy.inv_bool {dv : LLBCSharp.DataVal} (h : LLBCSharp.DataValHasTy dv .bool) :
    ∃ b : Bool, dv = .lit (.bool b) := by
  cases h with | litBool b => exact ⟨b, rfl⟩

theorem DataValHasTy.inv_int {dv : LLBCSharp.DataVal} (h : LLBCSharp.DataValHasTy dv .int) :
    ∃ i : Int, dv = .lit (.int i) := by
  cases h with | litInt i => exact ⟨i, rfl⟩

theorem DataValHasTy.inv_unit {dv : LLBCSharp.DataVal} (h : LLBCSharp.DataValHasTy dv .unit) :
    dv = .lit .unit := by
  cases h; rfl

theorem DataValHasTy.inv_pair {dv : LLBCSharp.DataVal} {τ₀ τ₁ : LLBCSharp.DataTy}
    (h : LLBCSharp.DataValHasTy dv (.pair τ₀ τ₁)) :
    ∃ v₀ v₁, dv = .pair v₀ v₁ ∧ LLBCSharp.DataValHasTy v₀ τ₀ ∧ LLBCSharp.DataValHasTy v₁ τ₁ := by
  cases h with | pair h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

theorem DataValHasTy.inv_sum {dv : LLBCSharp.DataVal} {τ₀ τ₁ : LLBCSharp.DataTy}
    (h : LLBCSharp.DataValHasTy dv (.sum τ₀ τ₁)) :
    (∃ v₀, dv = .inl v₀ ∧ LLBCSharp.DataValHasTy v₀ τ₀) ∨
    (∃ v₁, dv = .inr v₁ ∧ LLBCSharp.DataValHasTy v₁ τ₁) := by
  cases h with
  | inl h₀ => exact .inl ⟨_, rfl, h₀⟩
  | inr h₁ => exact .inr ⟨_, rfl, h₁⟩

theorem DataValHasTy.inv_ptr {dv : LLBCSharp.DataVal} (h : LLBCSharp.DataValHasTy dv .ptr) :
    ∃ bi off, dv = .rawPtr bi off := by
  cases h with | rawPtr bi off => exact ⟨bi, off, rfl⟩

theorem DataValHasTy.inv_cellId {dv : LLBCSharp.DataVal} (h : LLBCSharp.DataValHasTy dv .cellId) :
    ∃ cid, dv = .cellId cid := by
  cases h with | cellId cid => exact ⟨cid, rfl⟩

theorem DataValHasTy.inv_adt {dv : LLBCSharp.DataVal} {n : LLBC.AdtName} {m : LLBC.ModelTy}
    (h : LLBCSharp.DataValHasTy dv (.adt n m)) :
    ∃ mv, dv = .adt n mv ∧ LLBC.ModelValHasTy mv m := by
  cases h with | adt hn hm => subst hn; exact ⟨_, rfl, hm⟩

private def invertOneTypedValHyp : TacticM Bool := do
  let g ← getMainGoal
  let lctx ← g.withContext getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← g.withContext do instantiateMVars decl.type
    let ty := ty.consumeMData
    let hId := mkIdent decl.userName
    if ty.isAppOfArity ``LLBC.ModelValHasTy 2 then
      let mv := ty.getArg! 0
      let m := (← g.withContext do whnf (ty.getArg! 1)).consumeMData
      let mvFVar := mv.consumeMData.isFVar
      if m.isConstOf ``LLBC.ModelTy.nat then
        evalTactic (← `(tactic| have h_inv_tmp := ModelValHasTy.inv_nat $hId))
        evalTactic (← `(tactic| try clear $hId))
        if mvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, rfl⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        return true
      else if m.isConstOf ``LLBC.ModelTy.int then
        evalTactic (← `(tactic| have h_inv_tmp := ModelValHasTy.inv_int $hId))
        evalTactic (← `(tactic| try clear $hId))
        if mvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, rfl⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        return true
      else if m.isConstOf ``LLBC.ModelTy.bool then
        evalTactic (← `(tactic| have h_inv_tmp := ModelValHasTy.inv_bool $hId))
        evalTactic (← `(tactic| try clear $hId))
        if mvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, rfl⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        return true
      else if m.isConstOf ``LLBC.ModelTy.unit then
        evalTactic (← `(tactic| have h_inv_tmp := ModelValHasTy.inv_unit $hId))
        evalTactic (← `(tactic| try clear $hId))
        if mvFVar then evalTactic (← `(tactic| try subst h_inv_tmp))
        return true
      else if m.isAppOfArity ``LLBC.ModelTy.prod 2 then
        evalTactic (← `(tactic| have h_inv_tmp := ModelValHasTy.inv_prod $hId))
        evalTactic (← `(tactic| try clear $hId))
        if mvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, rfl, _, _⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _, _, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _, _, _⟩))
        return true
    else if ty.isAppOfArity ``LLBCSharp.DataValHasTy 2 then
      let dv := ty.getArg! 0
      let τ := (← g.withContext do whnf (ty.getArg! 1)).consumeMData
      let dvFVar := dv.consumeMData.isFVar
      if τ.isConstOf ``LLBC.DataTy.bool then
        evalTactic (← `(tactic| have h_inv_tmp := DataValHasTy.inv_bool $hId))
        evalTactic (← `(tactic| try clear $hId))
        if dvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, rfl⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        return true
      else if τ.isConstOf ``LLBC.DataTy.int then
        evalTactic (← `(tactic| have h_inv_tmp := DataValHasTy.inv_int $hId))
        evalTactic (← `(tactic| try clear $hId))
        if dvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, rfl⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        return true
      else if τ.isConstOf ``LLBC.DataTy.unit then
        evalTactic (← `(tactic| have h_inv_tmp := DataValHasTy.inv_unit $hId))
        evalTactic (← `(tactic| try clear $hId))
        if dvFVar then evalTactic (← `(tactic| try subst h_inv_tmp))
        return true
      else if τ.isAppOfArity ``LLBC.DataTy.pair 2 then
        evalTactic (← `(tactic| have h_inv_tmp := DataValHasTy.inv_pair $hId))
        evalTactic (← `(tactic| try clear $hId))
        if dvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, rfl, _, _⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _, _, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _, _, _⟩))
        return true
      else if τ.isConstOf ``LLBC.DataTy.ptr then
        evalTactic (← `(tactic| have h_inv_tmp := DataValHasTy.inv_ptr $hId))
        evalTactic (← `(tactic| try clear $hId))
        if dvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, rfl⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _⟩))
        return true
      else if τ.isConstOf ``LLBC.DataTy.cellId then
        evalTactic (← `(tactic| have h_inv_tmp := DataValHasTy.inv_cellId $hId))
        evalTactic (← `(tactic| try clear $hId))
        if dvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, rfl⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _⟩))
        return true
      else if τ.isAppOfArity ``LLBC.DataTy.adt 2 then
        evalTactic (← `(tactic| have h_inv_tmp := DataValHasTy.inv_adt $hId))
        evalTactic (← `(tactic| try clear $hId))
        if dvFVar then
          try evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, rfl, _⟩))
          catch _ => evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _⟩))
        else evalTactic (← `(tactic| rcases h_inv_tmp with ⟨_, _, _⟩))
        return true
  return false

private partial def decodeModelValFVar (depth : Nat) (xFVar : FVarId)
    (defs : Array Ident) : TacticM Unit := do
  if depth == 0 then return
  let g ← getMainGoal
  let ty ← g.withContext do instantiateMVars (← xFVar.getType)
  unless ty.consumeMData.isConstOf ``LLBC.ModelVal do return
  let lctxBefore ← g.withContext getLCtx
  let existingFVars : Std.HashSet FVarId :=
    lctxBefore.foldl (init := ∅) fun s d => s.insert d.fvarId
  let xName ← g.withContext xFVar.getUserName
  let xIdent := mkIdent xName
  let xElim ← liftMacroM `(Lean.Parser.Tactic.elimTarget| $xIdent:ident)
  -- Perform cases on `x` and try discharging contradictory / False branches
  if defs.isEmpty then
    evalTactic (← `(tactic|
      cases $xElim <;>
        try (first
          | done
          | contradiction
          | (iintro Hbad_dec; iexfalso; iexact Hbad_dec)
          | (iexfalso; iassumption)
          | (iintro Hbad_dec; cases Hbad_dec))))
  else
    let defLemmas ← liftMacroM <| defs.mapM fun d => `(Lean.Parser.Tactic.simpLemma| $d:ident)
    evalTactic (← `(tactic|
      cases $xElim <;>
        try (dsimp only [$defLemmas,*];
              first
              | done
              | contradiction
              | (iintro Hbad_dec; iexfalso; iexact Hbad_dec)
              | (iexfalso; iassumption)
              | (iintro Hbad_dec; cases Hbad_dec))))
  let remGoals ← getGoals
  if remGoals.length == 1 then
    let g' := remGoals[0]!
    let newModelValFVars ← g'.withContext do
      let lctxAfter ← getLCtx
      let mut res : Array FVarId := #[]
      for d in lctxAfter do
        if d.isImplementationDetail then continue
        if existingFVars.contains d.fvarId then continue
        let dty ← instantiateMVars d.type
        if dty.consumeMData.isConstOf ``LLBC.ModelVal then
          res := res.push d.fvarId
      pure res
    for fv in newModelValFVars do
      if !(← getGoals).isEmpty then
        decodeModelValFVar (depth - 1) fv defs

/-- Invert all `ModelValHasTy` / `DataValHasTy` tuple/scalar hypotheses in context. -/
elab "decode_model_val" : tactic => do
  for _ in [:24] do
    let changed ← invertOneTypedValHyp
    if !changed then break

/-- Decode a `ModelVal` variable `x` representing a nested tuple (closing `False` / `iexfalso`
    branches automatically). -/
elab "decode_model_val " x:ident : tactic => do
  let g ← getMainGoal
  let fv ← g.withContext do
    let some d := (← getLCtx).findFromUserName? x.getId
      | throwError "decode_model_val: unknown variable {x}"
    pure d.fvarId
  decodeModelValFVar 16 fv #[]

/-- Decode a `ModelVal` variable `x` after unfolding `defs` via `dsimp only [defs,*]`. -/
elab "decode_model_val " x:ident " using " "[" defs:ident,* "]" : tactic => do
  let g ← getMainGoal
  let fv ← g.withContext do
    let some d := (← getLCtx).findFromUserName? x.getId
      | throwError "decode_model_val: unknown variable {x}"
    pure d.fvarId
  decodeModelValFVar 16 fv defs.getElems

end PureUnpacking

/-! ## 2. `PL.Iris` / `LWP` Automated Symbolic Execution Tactics (`pl_bind`, `pl_step`, `pl_steps`) -/

section PLSymbolicExec

private inductive PLWpKind where
  | wp
  | twp
  | lwp
  | ltwp
  deriving BEq

private def parsePLWpGoal? (goal : Expr) : MetaM (Option (PLWpKind × Expr)) := do
  let goal := (← instantiateMVars goal).consumeMData
  let fn := goal.getAppFn
  let args := goal.getAppArgs
  if fn.isConstOf ``_root_.Iris.Wp.wp && args.size == 9 then
    return some (.wp, args[7]!)
  else if fn.isConstOf ``_root_.Iris.TotalWp.totalWp && args.size == 9 then
    return some (.twp, args[7]!)
  else if fn.isConstOf ``LeanDev.LLBC.Iris.LWP && args.size == 8 then
    return some (.lwp, args[4]!)
  else if fn.isConstOf ``LeanDev.LLBC.Iris.LTWP && args.size == 8 then
    return some (.ltwp, args[4]!)
  else
    return none

private def replaceExprInPLWpGoal (kind : PLWpKind) (goal newE : Expr) : Expr :=
  let goal := goal.consumeMData
  let fn := goal.getAppFn
  let args := goal.getAppArgs
  match kind with
  | .wp | .twp => mkAppN fn (args.set! 7 newE)
  | .lwp | .ltwp => mkAppN fn (args.set! 4 newE)

private def isPLValExpr (e : Expr) : MetaM Bool := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then return true
  if e.isAppOfArity ``LeanDev.PL.Iris.Expr.ofVal 1 then return true
  if e.isAppOfArity ``_root_.Iris.ProgramLogic.ToVal.ofVal 4 then return true
  return false

private def extractPLNormalVal? (e : Expr) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
    let rv := e.appArg!.consumeMData
    if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.val 1 then
      return some rv.appArg!
    else if rv.isConstOf ``LeanDev.PL.Iris.RtVal.unit then
      return some (mkConst ``LeanDev.PL.PLVal.unit)
    else
      return none
  else
    return none

private def mkPLValListExpr (vs : List Expr) : Expr :=
  let plValTy := mkConst ``LeanDev.PL.PLVal
  vs.foldr (fun hd tl => mkApp3 (mkConst ``List.cons [Level.zero]) plValTy hd tl)
    (mkApp (mkConst ``List.nil [Level.zero]) plValTy)

private def mkPLExprListExpr (es : List Expr) : Expr :=
  let plExprTy := mkConst ``LeanDev.PL.Iris.Expr
  es.foldr (fun hd tl => mkApp3 (mkConst ``List.cons [Level.zero]) plExprTy hd tl)
    (mkApp (mkConst ``List.nil [Level.zero]) plExprTy)

private partial def splitArgListForBind (args : Expr) (accRev : List Expr := []) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let args := (← instantiateMVars args).consumeMData
  if args.isAppOfArity ``List.cons 3 then
    let hd := args.getArg! 1
    let tl := args.getArg! 2
    if let some v ← extractPLNormalVal? hd then
      splitArgListForBind tl (v :: accRev)
    else if !(← isPLValExpr hd) then
      return some (mkPLValListExpr accRev.reverse, hd, tl)
    else
      return none
  else
    return none

/-- Decompose a non-redex `PL.Iris.Expr` `e` into `(Ki, sub)` such that
    `Ki.fillItem sub` is definitionally equal to `e`. -/
private def decomposePLExpr? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``LeanDev.PL.Iris.Expr.proj 2 then
    let e0 := e.getArg! 0
    let off := e.getArg! 1
    if !(← isPLValExpr e0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.proj) off, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.load 2 then
    let e0 := e.getArg! 0
    let sz := e.getArg! 1
    if !(← isPLValExpr e0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.load) sz, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.splat 2 then
    let e0 := e.getArg! 0
    let e1 := e.getArg! 1
    if !(← isPLValExpr e0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.splatL) e1, e0)
    else if let some v0 ← extractPLNormalVal? e0 then
      if !(← isPLValExpr e1) then
        return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.splatR) v0, e1)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.unop 2 then
    let op := e.getArg! 0
    let e0 := e.getArg! 1
    if !(← isPLValExpr e0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.unop) op, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.binop 3 then
    let op := e.getArg! 0
    let e0 := e.getArg! 1
    let e1 := e.getArg! 2
    if !(← isPLValExpr e0) then
      return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.binopL) op e1, e0)
    else if let some v0 ← extractPLNormalVal? e0 then
      if !(← isPLValExpr e1) then
        return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.binopR) op v0, e1)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.store 2 then
    let e_place := e.getArg! 0
    let e_val := e.getArg! 1
    if !(← isPLValExpr e_val) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.storeR) e_place, e_val)
    else if let some v_val ← extractPLNormalVal? e_val then
      if !(← isPLValExpr e_place) then
        return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.storeL) v_val, e_place)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.allocDyn 1 then
    let e0 := e.getArg! 0
    if !(← isPLValExpr e0) then
      return some (mkConst ``LeanDev.PL.Iris.EctxItem.allocDyn, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.free 1 then
    let e0 := e.getArg! 0
    if !(← isPLValExpr e0) then
      return some (mkConst ``LeanDev.PL.Iris.EctxItem.free, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.output 1 then
    let e0 := e.getArg! 0
    if !(← isPLValExpr e0) then
      return some (mkConst ``LeanDev.PL.Iris.EctxItem.output, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.seq 2 then
    let e0 := e.getArg! 0
    let e1 := e.getArg! 1
    if !(← isPLValExpr e0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.seq) e1, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.ite 3 then
    let cond := e.getArg! 0
    let e0 := e.getArg! 1
    let e1 := e.getArg! 2
    if !(← isPLValExpr cond) then
      return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.ite) e0 e1, cond)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.loop 2 then
    let cur := e.getArg! 0
    let body := e.getArg! 1
    if !(← isPLValExpr cur) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.loop) body, cur)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.call 2 then
    let fnName := e.getArg! 0
    let args := e.getArg! 1
    if let some (before, arg, after) ← splitArgListForBind args then
      return some (mkApp3 (mkConst ``LeanDev.PL.Iris.EctxItem.callArg) fnName before after, arg)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.callWrap 4 then
    let lbs := e.getArg! 0
    let rb := e.getArg! 1
    let rsz := e.getArg! 2
    let e0 := e.getArg! 3
    if !(← isPLValExpr e0) then
      return some (mkApp3 (mkConst ``LeanDev.PL.Iris.EctxItem.callWrap) lbs rb rsz, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.atomicLoad 1 then
    let e0 := e.getArg! 0
    if !(← isPLValExpr e0) then
      return some (mkConst ``LeanDev.PL.Iris.EctxItem.atomicLoadCtx, e0)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.atomicStore 2 then
    let e_ptr := e.getArg! 0
    let e_val := e.getArg! 1
    if !(← isPLValExpr e_ptr) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.atomicStorePtrCtx) e_val, e_ptr)
    else if let some v_ptr ← extractPLNormalVal? e_ptr then
      if !(← isPLValExpr e_val) then
        return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.atomicStoreValCtx) v_ptr, e_val)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.cas 3 then
    let e_ptr := e.getArg! 0
    let e_exp := e.getArg! 1
    let e_des := e.getArg! 2
    if !(← isPLValExpr e_ptr) then
      return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.casPtrCtx) e_exp e_des, e_ptr)
    else if let some v_ptr ← extractPLNormalVal? e_ptr then
      if !(← isPLValExpr e_exp) then
        return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.casExpCtx) v_ptr e_des, e_exp)
      else if let some v_exp ← extractPLNormalVal? e_exp then
        if !(← isPLValExpr e_des) then
          return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.casDesCtx) v_ptr v_exp, e_des)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.forkDetached 2 then
    let fnName := e.getArg! 0
    let args := e.getArg! 1
    if let some (before, arg, after) ← splitArgListForBind args then
      return some (mkApp3 (mkConst ``LeanDev.PL.Iris.EctxItem.forkDetachedCtx) fnName before after, arg)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.forkChan 3 then
    let e_chan := e.getArg! 0
    let fnName := e.getArg! 1
    let args := e.getArg! 2
    if !(← isPLValExpr e_chan) then
      return some (mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.forkChanChanCtx) fnName args, e_chan)
    else if let some v_chan ← extractPLNormalVal? e_chan then
      if let some (before, arg, after) ← splitArgListForBind args then
        return some (mkApp4 (mkConst ``LeanDev.PL.Iris.EctxItem.forkChanArgCtx) v_chan fnName before after, arg)
  else if e.isAppOfArity ``LeanDev.PL.Iris.Expr.threadRoot 2 then
    let a_chan := e.getArg! 0
    let e0 := e.getArg! 1
    if !(← isPLValExpr e0) then
      return some (mkApp (mkConst ``LeanDev.PL.Iris.EctxItem.threadRootCtx) a_chan, e0)
  return none

private partial def plExprContainsCallOrFork (e : Expr) : Bool :=
  let e := e.consumeMData
  let fn := e.getAppFn
  if fn.isConstOf ``LeanDev.PL.Iris.Expr.call ||
     fn.isConstOf ``LeanDev.PL.Iris.Expr.forkDetached ||
     fn.isConstOf ``LeanDev.PL.Iris.Expr.forkChan then
    true
  else
    e.getAppArgs.any plExprContainsCallOrFork

/-- Automatically decompose the head `PL.Iris.Expr` in a `WP` / `TWP` / `LWP` / `LTWP` goal
    into `Ki.fillItem sub` and apply `wp_bind_fillItem` / `twp_bind_fillItem` / `lwp_bind_fillItem`
    / `ltwp_bind_fillItem`, with zero manual `EctxItem` annotations. -/
elab "pl_bind" : tactic => do
  let goals ← getGoals
  if goals.isEmpty then return
  let g ← getMainGoal
  let (kind, plExpr) ← g.withContext do
    let gType ← instantiateMVars (← g.getType)
    let some irisGoal := parseIrisGoal? gType | throwError "pl_bind: not an Iris goal"
    let some parsed ← parsePLWpGoal? irisGoal.goal | throwError "pl_bind: goal is not WP / TWP / LWP / LTWP"
    pure parsed
  let some (ki, sub) ← g.withContext (decomposePLExpr? plExpr)
    | throwError "pl_bind: no non-value subexpression to bind in {plExpr}"
  let filled := mkApp2 (mkConst ``LeanDev.PL.Iris.EctxItem.fillItem) ki sub
  let gType ← g.withContext do instantiateMVars (← g.getType)
  let some irisGoal := parseIrisGoal? gType | throwError "pl_bind: internal"
  let newGoal := replaceExprInPLWpGoal kind irisGoal.goal filled
  let newTarget := IrisGoal.toExpr { irisGoal with goal := newGoal }
  let g' ← g.replaceTargetDefEq newTarget
  replaceMainGoal [g']
  let kiStx ← g'.withContext (Term.exprToSyntax ki)
  match kind with
  | .wp => evalTactic (← `(tactic| iapply (LeanDev.PL.Iris.wp_bind_fillItem $kiStx)))
  | .twp => evalTactic (← `(tactic| iapply (LeanDev.PL.Iris.twp_bind_fillItem $kiStx)))
  | .lwp => evalTactic (← `(tactic| iapply (LeanDev.LLBC.Iris.lwp_bind_fillItem $kiStx)))
  | .ltwp => evalTactic (← `(tactic| iapply (LeanDev.LLBC.Iris.ltwp_bind_fillItem $kiStx)))

private def mkSpecPat (nm : Name) : MacroM (TSyntax `specPat) := do
  let id := mkIdent nm
  `(specPat| $id:ident)

private def mkIntroPat (nm : Name) : MacroM (TSyntax `introPat) := do
  let id := mkIdent nm
  `(introPat| $id:ident)

private def mkSelPat (nm : Name) : MacroM (TSyntax `selPat) := do
  let id := mkIdent nm
  `(selPat| $id:ident)

private def mkFrameIdent (nm : Name) : MacroM (TSyntax `frameIdent) := do
  let id := mkIdent nm
  `(frameIdent| $id:ident)

private def mkRwRule (nm : Name) : MacroM (TSyntax `Lean.Parser.Tactic.rwRule) := do
  let id := mkIdent nm
  `(Lean.Parser.Tactic.rwRule| $id:term)

/-- Find `H : a' ↦cell{dq} c` in Iris ProofMode spatial/intuitionistic context matching `addr`. -/
private def findCellHyp? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) (addr : Expr) : MetaM (Option (Name × Expr)) := do
  let res ← hyps.findM? fun _ _ _ ty => do
    let ty := ty.consumeMData
    if ty.isAppOfArity ``LeanDev.PL.Iris.pointsToCell 6 then
      let a' := ty.getArg! 3
      withNewMCtxDepth (isDefEq a' addr)
    else
      return false
  return res.map fun (nm, _, _, ty) => (nm, ty)

/-- Find `H : a' ↦slice{dq} vs` in Iris ProofMode context matching `addr`. -/
private def findSliceHyp? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) (addr : Expr) : MetaM (Option (Name × Expr × Expr)) := do
  let res ← hyps.findM? fun _ _ _ ty => do
    let ty := ty.consumeMData
    if ty.isAppOfArity ``LeanDev.PL.Iris.pointsToSlice 6 then
      let a' := ty.getArg! 3
      withNewMCtxDepth (isDefEq a' addr)
    else
      return false
  return res.map fun (nm, _, _, ty) => (nm, ty.consumeMData.getArg! 5, ty)

/-- Find `H : bi' ↦sz{dq} sz` in Iris ProofMode context matching `bi`. -/
private def findBlockSizeHyp? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) (blockId : Expr) : MetaM (Option (Name × Expr)) := do
  let res ← hyps.findM? fun _ _ _ ty => do
    let ty := ty.consumeMData
    if ty.isAppOfArity ``LeanDev.PL.Iris.blockSize 6 then
      let bi' := ty.getArg! 3
      withNewMCtxDepth (isDefEq bi' blockId)
    else
      return false
  return res.map fun (nm, _, _, ty) => (nm, ty)

private def findOwnBlocksHyp? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) : MetaM (Option (Name × Expr)) := do
  let res ← hyps.findM? fun _ _ _ ty => do
    let ty := ty.consumeMData
    return ty.isAppOfArity ``LeanDev.PL.Iris.ownBlocks 4
  return res.map fun (nm, _, _, ty) => (nm, ty.consumeMData.getArg! 3)

private def findLLBCThreadHyp? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e}
    (hyps : Hyps bi e) : MetaM (Option Name) := do
  let res ← hyps.findM? fun _ _ _ ty => do
    let ty := ty.consumeMData
    return ty.isAppOf ``LeanDev.LLBC.Iris.LLBCThread
  return res.map fun (nm, _, _, _) => nm

private partial def collectExprList (e : Expr) : MetaM (Option (List Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``List.nil 1 then
    return some []
  else if e.isAppOfArity ``List.cons 3 then
    let hd := e.getArg! 1
    let tl ← collectExprList (e.getArg! 2)
    return tl.map (hd :: ·)
  else
    return none

private def unwrapExprToRuntime : TacticM Unit := do
  let g ← getMainGoal
  let lctx ← g.withContext getLCtx
  -- Rewrite any `calleeEnv "..." = some ...` hypotheses
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← g.withContext do instantiateMVars decl.type
    let ty := ty.consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    let rhs := rhs.consumeMData
    if rhs.isAppOfArity ``Option.some 2 then
      if lhs.consumeMData.isApp then
        let rwr ← liftMacroM (mkRwRule decl.userName)
        evalTactic (← `(tactic| try rw [$rwr]))
  evalTactic (← `(tactic|
    try dsimp only [LeanDev.PL.Iris.toRuntimeStmt, LeanDev.PL.Iris.toRuntimeRval,
      LeanDev.PL.Iris.toRuntimeOperand, LeanDev.PL.Iris.toRuntimePlace,
      LeanDev.PL.Iris.EctxItem.fillItem]))

/-- Discharge `ownBlocks bvs` from individual `b_i ↦sz ...` and `⟨b_i, 0⟩ ↦slice ...` / `↦cell ...`
    hypotheses in context. -/
private def buildOwnBlocksFromHyps (bvsEntries : List (Expr × Name × Name × Bool)) : TacticM Unit := do
  match bvsEntries with
  | [] =>
    evalTactic (← `(tactic|
      (rw [LeanDev.PL.Iris.ownBlocks_nil]; ipureintro; trivial)))
  | (bi, hszName, hcellOrSliceName, isCell) :: rest =>
    let hszSel ← liftMacroM (mkSelPat hszName)
    let hcsId := mkIdent hcellOrSliceName
    let hcsSp ← liftMacroM (mkSpecPat hcellOrSliceName)
    evalTactic (← `(tactic| rw [LeanDev.PL.Iris.ownBlocks_cons]))
    evalTactic (← `(tactic| iframe $hszSel))
    evalTactic (← `(tactic| isplitl [$hcsId]))
    if isCell then
      let biStx ← (← getMainGoal).withContext (Term.exprToSyntax bi)
      evalTactic (← `(tactic|
        iapply (LeanDev.PL.Iris.pointsToSlice_singleton ⟨$biStx, 0⟩ (.own 1) _).mpr $$ $hcsSp))
    else
      evalTactic (← `(tactic| iexact $hcsId))
    buildOwnBlocksFromHyps rest

private def onFirstGoal (tac : TacticM Unit) : TacticM Unit := do
  let gs ← getGoals
  match gs with
  | [] => throwError "no goals"
  | g :: rest =>
    setGoals [g]
    tac
    let gs' ← getGoals
    setGoals (gs' ++ rest)

private def stepCallWrapRet (kind : PLWpKind) (localBlocks retBlock _retSz : Expr) : TacticM Bool := do
  let g ← getMainGoal
  let some irisGoal := parseIrisGoal? (← g.withContext do instantiateMVars (← g.getType))
    | return false
  let hyps := irisGoal.hyps
  let lbsStx ← g.withContext (Term.exprToSyntax localBlocks)
  -- Case 1: there is already an `ownBlocks bvs` hypothesis whose keys match `localBlocks`
  if let some (hblocksName, bvs) ← g.withContext (findOwnBlocksHyp? hyps) then
    let bvsKeysEq ← g.withContext do
      let some lbs ← collectExprList localBlocks | return false
      let some bvsL ← collectExprList bvs | return false
      if bvsL.length != lbs.length then return false
      let mut ok := true
      for (kv, bi) in bvsL.zip lbs do
        let kv := kv.consumeMData
        if kv.isAppOfArity ``Prod.mk 4 then
          let k := kv.getArg! 2
          if !(← withNewMCtxDepth (isDefEq k bi)) then ok := false
        else
          ok := false
      return ok
    if bvsKeysEq then
     if let some (hretSzName, _) ← g.withContext (findBlockSizeHyp? hyps retBlock) then
      let retAddr := mkApp2 (mkConst ``LeanDev.PL.Addr.mk) retBlock (mkNatLit 0)
      let hblocksSp ← liftMacroM (mkSpecPat hblocksName)
      let hretSzSp ← liftMacroM (mkSpecPat hretSzName)
      if let some (hretSlName, vsRet, _) ← g.withContext (findSliceHyp? hyps retAddr) then
        let hretSlSp ← liftMacroM (mkSpecPat hretSlName)
        let bvsStx ← g.withContext (Term.exprToSyntax bvs)
        let vsRetStx ← g.withContext (Term.exprToSyntax vsRet)
        let lem ← match kind with
          | .wp => `(LeanDev.PL.Iris.wp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | simp_all))
          | .twp => `(LeanDev.PL.Iris.twp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | simp_all))
          | _ => return false
        evalTactic (← `(tactic| iapply ($lem) $$ $hblocksSp $hretSzSp $hretSlSp))
        return true
      else if let some (hretCellName, cellTy) ← g.withContext (findCellHyp? hyps retAddr) then
        let hretCellFi ← liftMacroM (mkFrameIdent hretCellName)
        let hretCellSub ← liftMacroM `(specPat| [$hretCellFi])
        let hretCellSp ← liftMacroM (mkSpecPat hretCellName)
        let bvsStx ← g.withContext (Term.exprToSyntax bvs)
        let retBlockStx ← g.withContext (Term.exprToSyntax retBlock)
        let retCellStx ← g.withContext (Term.exprToSyntax (cellTy.consumeMData.getArg! 5))
        let lem ← match kind with
          | .wp => `(LeanDev.PL.Iris.wp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := [$retCellStx]) (by rfl) (by first | rfl | simp_all))
          | .twp => `(LeanDev.PL.Iris.twp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := [$retCellStx]) (by rfl) (by first | rfl | simp_all))
          | _ => return false
        evalTactic (← `(tactic| iapply ($lem) $$ $hblocksSp $hretSzSp $hretCellSub))
        onFirstGoal do
          evalTactic (← `(tactic|
            iapply (LeanDev.PL.Iris.pointsToSlice_singleton ⟨$retBlockStx, 0⟩ (.own 1) _).mpr $$ $hretCellSp))
        return true
  -- Case 2: reconstruct `ownBlocks` from individual `bi ↦sz` and `⟨bi, 0⟩ ↦slice/cell`
  let some blocksList ← g.withContext (collectExprList localBlocks) | return false
  let mut entries : List (Expr × Name × Name × Bool) := []
  let mut bvsPairs : List Expr := []
  let mut usedNames : Array Name := #[]
  for bi in blocksList do
    let some (hszName, _) ← g.withContext (findBlockSizeHyp? hyps bi) | return false
    let addr := mkApp2 (mkConst ``LeanDev.PL.Addr.mk) bi (mkNatLit 0)
    if let some (hslName, vs, _) ← g.withContext (findSliceHyp? hyps addr) then
      entries := entries ++ [(bi, hszName, hslName, false)]
      bvsPairs := bvsPairs ++ [mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkConst ``LeanDev.PL.BlockId) (mkConst ``LeanDev.PL.PLVal) bi vs]
      usedNames := usedNames.push hszName |>.push hslName
    else if let some (hcellName, ty) ← g.withContext (findCellHyp? hyps addr) then
      let c := ty.consumeMData.getArg! 5
      let vs := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``LeanDev.PL.Cell) c
        (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``LeanDev.PL.Cell))
      entries := entries ++ [(bi, hszName, hcellName, true)]
      bvsPairs := bvsPairs ++ [mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        (mkConst ``LeanDev.PL.BlockId) (mkConst ``LeanDev.PL.PLVal) bi vs]
      usedNames := usedNames.push hszName |>.push hcellName
    else
      return false
  let some (hretSzName, _) ← g.withContext (findBlockSizeHyp? hyps retBlock) | return false
  let retAddr := mkApp2 (mkConst ``LeanDev.PL.Addr.mk) retBlock (mkNatLit 0)
  let hretSzSp ← liftMacroM (mkSpecPat hretSzName)
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
    (mkConst ``LeanDev.PL.BlockId) (mkConst ``LeanDev.PL.PLVal)
  let bvsExpr := bvsPairs.foldr (fun hd tl => mkApp3 (mkConst ``List.cons [Level.zero]) pairTy hd tl)
    (mkApp (mkConst ``List.nil [Level.zero]) pairTy)
  let bvsStx ← g.withContext (Term.exprToSyntax bvsExpr)
  let frameFis ← liftMacroM (usedNames.mapM mkFrameIdent)
  let frameSub ← liftMacroM `(specPat| [$frameFis*])
  if let some (hretSlName, vsRet, _) ← g.withContext (findSliceHyp? hyps retAddr) then
    let hretSlSp ← liftMacroM (mkSpecPat hretSlName)
    let vsRetStx ← g.withContext (Term.exprToSyntax vsRet)
    let lem ← match kind with
      | .wp => `(LeanDev.PL.Iris.wp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | simp_all))
      | .twp => `(LeanDev.PL.Iris.twp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := $vsRetStx) (by rfl) (by first | rfl | simp_all))
      | _ => return false
    evalTactic (← `(tactic| iapply ($lem) $$ $frameSub $hretSzSp $hretSlSp))
    onFirstGoal (buildOwnBlocksFromHyps entries)
    return true
  else if let some (hretCellName, cellTy) ← g.withContext (findCellHyp? hyps retAddr) then
    let hretCellFi ← liftMacroM (mkFrameIdent hretCellName)
    let hretCellSub ← liftMacroM `(specPat| [$hretCellFi])
    let hretCellSp ← liftMacroM (mkSpecPat hretCellName)
    let retBlockStx ← g.withContext (Term.exprToSyntax retBlock)
    let retCellStx ← g.withContext (Term.exprToSyntax (cellTy.consumeMData.getArg! 5))
    let lem ← match kind with
      | .wp => `(LeanDev.PL.Iris.wp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := [$retCellStx]) (by rfl) (by first | rfl | simp_all))
      | .twp => `(LeanDev.PL.Iris.twp_callWrap_ret $bvsStx (localBlocks := $lbsStx) (v_ret := [$retCellStx]) (by rfl) (by first | rfl | simp_all))
      | _ => return false
    evalTactic (← `(tactic| iapply ($lem) $$ $frameSub $hretSzSp $hretCellSub))
    onFirstGoal (buildOwnBlocksFromHyps entries)
    onFirstGoal do
      evalTactic (← `(tactic|
        iapply (LeanDev.PL.Iris.pointsToSlice_singleton ⟨$retBlockStx, 0⟩ (.own 1) _).mpr $$ $hretCellSp))
    return true
  else
    return false

/-- Split any `PL.Iris.ownBlocks` hypothesis in the Iris ProofMode context into individual
    `bi ↦sz ...` and `⟨bi, 0⟩ ↦slice ...` hypotheses. -/
private def splitAllOwnBlocks : TacticM Bool := do
  let g ← getMainGoal
  let some irisGoal := parseIrisGoal? (← g.withContext do instantiateMVars (← g.getType))
    | return false
  let some (hName, _) ← g.withContext (findOwnBlocksHyp? irisGoal.hyps) | return false
  let hSel ← liftMacroM (mkSelPat hName)
  evalTactic (← `(tactic|
    (irevert $hSel;
     try simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
       List.append_nil, List.nil_append, List.map_cons, List.map_nil,
       LeanDev.PL.Iris.ownBlocks_cons, LeanDev.PL.Iris.ownBlocks_nil])))
  evalTactic (← `(tactic| iintro Hblk_tmp))
  for _ in [:8] do
    let curG ← getMainGoal
    let some curIris := parseIrisGoal? (← curG.withContext do instantiateMVars (← curG.getType))
      | break
    let hasPair := curIris.hyps.find? `Hblk_tmp
    match hasPair with
    | some (_, ty) =>
      let ty := ty.consumeMData
      if ty.isAppOfArity ``_root_.Iris.BI.BIBase.sep 3 then
        evalTactic (← `(tactic|
          icases Hblk_tmp with ⟨_, _, Hblk_tmp⟩))
      else
        evalTactic (← `(tactic| iclear Hblk_tmp))
        break
    | none => break
  return true

/-- Perform one automated symbolic execution step on a `WP` / `TWP` / `LWP` / `LTWP` goal
    over `PL.Iris.Expr`. -/
private def plStepCore : TacticM Unit := do
  -- First ensure we are in ProofMode
  let goals ← getGoals
  if goals.isEmpty then return
  let g0 ← getMainGoal
  let g0Type ← g0.withContext do instantiateMVars (← g0.getType)
  if (parseIrisGoal? g0Type).isNone then
    evalTactic (← `(tactic| istart))
  let g ← getMainGoal
  let some irisGoal := parseIrisGoal? (← g.withContext do instantiateMVars (← g.getType))
    | throwError "pl_step: not an Iris ProofMode goal"
  let concl := irisGoal.goal.consumeMData
  -- Handle `▷ ...` cleanly without dropping hypotheses
  if concl.isAppOfArity ``_root_.Iris.BI.BIBase.later 2 then
    evalTactic (← `(tactic| iapply _root_.Iris.BI.later_intro))
    return
  let some (kind, plExpr) ← g.withContext (parsePLWpGoal? concl)
    | throwError "pl_step: goal is not WP / TWP / LWP / LTWP"
  -- If `plExpr` mentions `toRuntimeStmt` etc., unfold first
  let plExprFlat := plExpr.consumeMData
  if plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimeStmt ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimeRval ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimeOperand ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimePlace ||
     plExprFlat.getAppFn.isConstOf ``LeanDev.PL.Iris.EctxItem.fillItem ||
     (plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.callWrap 4 &&
       (plExprFlat.getArg! 3).consumeMData.getAppFn.isConstOf ``LeanDev.PL.Iris.toRuntimeStmt) then
    unwrapExprToRuntime
    return
  -- If `LWP` or `LTWP` without `LLBCThread` in context, drop to `WP`/`TWP`
  if kind == .lwp || kind == .ltwp then
    if (← g.withContext (findLLBCThreadHyp? irisGoal.hyps)).isNone then
      match kind with
      | .lwp => evalTactic (← `(tactic| iapply LeanDev.LLBC.Iris.lwp_of_wp))
      | .ltwp => evalTactic (← `(tactic| iapply LeanDev.LLBC.Iris.ltwp_of_twp))
      | _ => pure ()
      return
    else
      -- Still allow `ltwp_value'` / `lwp_value'` / `pl_bind`
      if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
        match kind with
        | .lwp => evalTactic (← `(tactic| (iapply LeanDev.LLBC.Iris.lwp_value'; try dsimp only)))
        | .ltwp => evalTactic (← `(tactic| (iapply LeanDev.LLBC.Iris.ltwp_value'; try dsimp only)))
        | _ => pure ()
        return
      if (← g.withContext (decomposePLExpr? plExprFlat)).isSome then
        evalTactic (← `(tactic| pl_bind))
        return
      throwError "pl_step: cannot step LWP/LTWP expression {plExprFlat}"
  -- Now `kind` is `.wp` or `.twp`
  let isTWP := kind == .twp
  -- 1. Value leaf
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
    if isTWP then
      evalTactic (← `(tactic| (iapply LeanDev.PL.Iris.twp_val; try dsimp only)))
    else
      evalTactic (← `(tactic| (iapply LeanDev.PL.Iris.wp_val; try dsimp only)))
    return
  -- 2. Sequential composition
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.seq 2 then
    let e0 := plExprFlat.getArg! 0 |>.consumeMData
    if e0.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
      let rv := e0.appArg!.consumeMData
      if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 then
        if isTWP then
          evalTactic (← `(tactic| iapply (LeanDev.PL.Iris.twp_bubble_eff (Ki := .seq _) rfl)))
        else
          evalTactic (← `(tactic| (iapply (LeanDev.PL.Iris.wp_bubble_eff (Ki := .seq _) rfl); iapply _root_.Iris.BI.later_intro)))
        return
      else
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_seq_val))
        else
          evalTactic (← `(tactic| (iapply LeanDev.PL.Iris.wp_seq_val; iapply _root_.Iris.BI.later_intro)))
        return
    else
      if isTWP then
        evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_seq))
      else
        evalTactic (← `(tactic| iapply LeanDev.PL.Iris.wp_seq))
      return
  -- 3. `proj`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.proj 2 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if isTWP then
        evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_proj))
      else
        evalTactic (← `(tactic| (iapply LeanDev.PL.Iris.wp_proj; iapply _root_.Iris.BI.later_intro)))
      return
  -- 4. `splat`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.splat 2 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
        if isTWP then
          evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_splat))
        else
          evalTactic (← `(tactic| (iapply LeanDev.PL.Iris.wp_splat; iapply _root_.Iris.BI.later_intro)))
        return
  -- 5. `unop`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.unop 2 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
      if isTWP then
        evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_unop))
      else
        evalTactic (← `(tactic| (iapply LeanDev.PL.Iris.wp_unop; iapply _root_.Iris.BI.later_intro)))
      return
  -- 6. `binop`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.binop 3 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
      if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 2)) then
        if isTWP then
          evalTactic (← `(tactic|
            first
            | iapply LeanDev.PL.Iris.twp_binop
            | iapply (LeanDev.PL.Iris.twp_ptr_add (by first | omega | decide))))
        else
          evalTactic (← `(tactic|
            (first
             | iapply LeanDev.PL.Iris.wp_binop
             | iapply (LeanDev.PL.Iris.wp_ptr_add (by first | omega | decide));
             iapply _root_.Iris.BI.later_intro)))
        return
  -- 7. `ite`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.ite 3 then
    if let some v0 ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      let v0 := v0.consumeMData
      if isTWP then
        evalTactic (← `(tactic|
          first
          | iapply LeanDev.PL.Iris.twp_ite_false
          | iapply (LeanDev.PL.Iris.twp_ite_true (by first | decide | omega))))
      else
        evalTactic (← `(tactic|
          (first
           | iapply LeanDev.PL.Iris.wp_ite_false
           | iapply (LeanDev.PL.Iris.wp_ite_true (by first | decide | omega));
           iapply _root_.Iris.BI.later_intro)))
      let _ := v0
      return
  -- 8. `load`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.load 2 then
    if let some vPtr ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      let vPtr := vPtr.consumeMData
      if vPtr.isAppOfArity ``List.cons 3 then
        let c := vPtr.getArg! 1 |>.consumeMData
        if c.isAppOfArity ``LeanDev.PL.Cell.ptr 1 then
          let addr := c.appArg!
          if let some (hcellName, _) ← g.withContext (findCellHyp? irisGoal.hyps addr) then
            let hSp ← liftMacroM (mkSpecPat hcellName)
            let hIp ← liftMacroM (mkIntroPat hcellName)
            if isTWP then
              evalTactic (← `(tactic|
                (iapply LeanDev.PL.Iris.twp_load_cell $$ $hSp; iintro $hIp; try dsimp only)))
            else
              evalTactic (← `(tactic|
                (iapply LeanDev.PL.Iris.wp_load_cell $$ $hSp; iapply _root_.Iris.BI.later_intro; iintro $hIp; try dsimp only)))
            return
          else if let some (hslName, vs, _) ← g.withContext (findSliceHyp? irisGoal.hyps addr) then
            let hSp ← liftMacroM (mkSpecPat hslName)
            let hIp ← liftMacroM (mkIntroPat hslName)
            let vsStx ← g.withContext (Term.exprToSyntax vs)
            if isTWP then
              evalTactic (← `(tactic|
                (iapply (LeanDev.PL.Iris.twp_load (vs := $vsStx) (by first | rfl | simp_all) (by first | nofun | simp_all)) $$ $hSp;
                 iintro $hIp; try dsimp only)))
            else
              evalTactic (← `(tactic|
                (iapply (LeanDev.PL.Iris.wp_load (vs := $vsStx) (by first | rfl | simp_all) (by first | nofun | simp_all)) $$ $hSp;
                 iapply _root_.Iris.BI.later_intro; iintro $hIp; try dsimp only)))
            return
  -- 9. `store`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.store 2 then
    if let some vPtr ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if let some vStore ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
        let vPtr := vPtr.consumeMData
        if vPtr.isAppOfArity ``List.cons 3 then
          let c := vPtr.getArg! 1 |>.consumeMData
          if c.isAppOfArity ``LeanDev.PL.Cell.ptr 1 then
            let addr := c.appArg!
            if let some (hcellName, _) ← g.withContext (findCellHyp? irisGoal.hyps addr) then
              let hSp ← liftMacroM (mkSpecPat hcellName)
              let hIp ← liftMacroM (mkIntroPat hcellName)
              if isTWP then
                evalTactic (← `(tactic|
                  (iapply LeanDev.PL.Iris.twp_store_cell $$ $hSp; iintro $hIp; try dsimp only)))
              else
                evalTactic (← `(tactic|
                  (iapply LeanDev.PL.Iris.wp_store_cell $$ $hSp; iapply _root_.Iris.BI.later_intro; iintro $hIp; try dsimp only)))
              return
            else if let some (hslName, oldVs, _) ← g.withContext (findSliceHyp? irisGoal.hyps addr) then
              let hSp ← liftMacroM (mkSpecPat hslName)
              let hIp ← liftMacroM (mkIntroPat hslName)
              let oldVsStx ← g.withContext (Term.exprToSyntax oldVs)
              let vStoreStx ← g.withContext (Term.exprToSyntax vStore)
              if isTWP then
                evalTactic (← `(tactic|
                  (iapply (LeanDev.PL.Iris.twp_store (old_vs := $oldVsStx) (v := $vStoreStx) (by first | nofun | simp_all) (by first | rfl | simp_all)) $$ $hSp;
                   iintro $hIp; try dsimp only)))
              else
                evalTactic (← `(tactic|
                  (iapply (LeanDev.PL.Iris.wp_store (old_vs := $oldVsStx) (v := $vStoreStx) (by first | nofun | simp_all) (by first | rfl | simp_all)) $$ $hSp;
                   iapply _root_.Iris.BI.later_intro; iintro $hIp; try dsimp only)))
              return
  -- 10. `atomicLoad`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.atomicLoad 1 then
    if let some vPtr ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      let vPtr := vPtr.consumeMData
      if vPtr.isAppOfArity ``List.cons 3 then
        let c := vPtr.getArg! 1 |>.consumeMData
        if c.isAppOfArity ``LeanDev.PL.Cell.ptr 1 then
          let addr := c.appArg!
          if let some (hcellName, _) ← g.withContext (findCellHyp? irisGoal.hyps addr) then
            let hSp ← liftMacroM (mkSpecPat hcellName)
            let hIp ← liftMacroM (mkIntroPat hcellName)
            if isTWP then
              evalTactic (← `(tactic|
                (iapply LeanDev.PL.Iris.twp_atomic_load $$ $hSp; iintro $hIp; try dsimp only)))
            else
              evalTactic (← `(tactic|
                (iapply LeanDev.PL.Iris.wp_atomic_load $$ $hSp; iapply _root_.Iris.BI.later_intro; iintro $hIp; try dsimp only)))
            return
  -- 11. `atomicStore`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.atomicStore 2 then
    if let some vPtr ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
        let vPtr := vPtr.consumeMData
        if vPtr.isAppOfArity ``List.cons 3 then
          let c := vPtr.getArg! 1 |>.consumeMData
          if c.isAppOfArity ``LeanDev.PL.Cell.ptr 1 then
            let addr := c.appArg!
            if let some (hcellName, _) ← g.withContext (findCellHyp? irisGoal.hyps addr) then
              let hSp ← liftMacroM (mkSpecPat hcellName)
              let hIp ← liftMacroM (mkIntroPat hcellName)
              if isTWP then
                evalTactic (← `(tactic|
                  (iapply LeanDev.PL.Iris.twp_atomic_store $$ $hSp; iintro $hIp; try dsimp only)))
              else
                evalTactic (← `(tactic|
                  (iapply LeanDev.PL.Iris.wp_atomic_store $$ $hSp; iapply _root_.Iris.BI.later_intro; iintro $hIp; try dsimp only)))
              return
  -- 12. `cas`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.cas 3 then
    if let some vPtr ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 1)) then
        if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 2)) then
          let vPtr := vPtr.consumeMData
          if vPtr.isAppOfArity ``List.cons 3 then
            let c := vPtr.getArg! 1 |>.consumeMData
            if c.isAppOfArity ``LeanDev.PL.Cell.ptr 1 then
              let addr := c.appArg!
              if let some (hcellName, _) ← g.withContext (findCellHyp? irisGoal.hyps addr) then
                let hSp ← liftMacroM (mkSpecPat hcellName)
                let hIp ← liftMacroM (mkIntroPat hcellName)
                if isTWP then
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.twp_cas $$ $hSp; iintro $hIp; try dsimp only)))
                else
                  evalTactic (← `(tactic|
                    (iapply LeanDev.PL.Iris.wp_cas $$ $hSp; iapply _root_.Iris.BI.later_intro; iintro $hIp; try dsimp only)))
                return
  -- 13. `alloc` / `allocDyn` / `free`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.alloc 1 then
    if isTWP then
      evalTactic (← `(tactic| iapply LeanDev.PL.Iris.twp_alloc))
    else
      evalTactic (← `(tactic| (iapply LeanDev.PL.Iris.wp_alloc; iapply _root_.Iris.BI.later_intro)))
    return
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.allocDyn 1 then
    if let some _ ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      if isTWP then
        evalTactic (← `(tactic| iapply (LeanDev.PL.Iris.twp_allocDyn (by first | omega | decide))))
      else
        evalTactic (← `(tactic|
          (iapply (LeanDev.PL.Iris.wp_allocDyn (by first | omega | decide));
           iapply _root_.Iris.BI.later_intro)))
      return
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.free 1 then
    if let some vPtr ← g.withContext (extractPLNormalVal? (plExprFlat.getArg! 0)) then
      let vPtr := vPtr.consumeMData
      if vPtr.isAppOfArity ``List.cons 3 then
        let c := vPtr.getArg! 1 |>.consumeMData
        if c.isAppOfArity ``LeanDev.PL.Cell.ptr 1 then
          let addr := c.appArg!.consumeMData
          if addr.isAppOfArity ``LeanDev.PL.Addr.mk 2 then
            let bi := addr.getArg! 0
            if let some (hszName, _) ← g.withContext (findBlockSizeHyp? irisGoal.hyps bi) then
              if let some (hslName, vs, _) ← g.withContext (findSliceHyp? irisGoal.hyps addr) then
                let hszSp ← liftMacroM (mkSpecPat hszName)
                let hslSp ← liftMacroM (mkSpecPat hslName)
                let vsStx ← g.withContext (Term.exprToSyntax vs)
                if isTWP then
                  evalTactic (← `(tactic|
                    iapply (LeanDev.PL.Iris.twp_free (vs := $vsStx) (by first | rfl | simp_all)) $$ $hszSp $hslSp))
                else
                  evalTactic (← `(tactic|
                    (iapply (LeanDev.PL.Iris.wp_free (vs := $vsStx) (by first | rfl | simp_all)) $$ $hszSp $hslSp;
                     iapply _root_.Iris.BI.later_intro)))
                return
  -- 14. `callWrap` at `.val (.eff .ret)`
  if plExprFlat.isAppOfArity ``LeanDev.PL.Iris.Expr.callWrap 4 then
    let lbs := plExprFlat.getArg! 0
    let rb := plExprFlat.getArg! 1
    let rsz := plExprFlat.getArg! 2
    let inner := plExprFlat.getArg! 3 |>.consumeMData
    if inner.isAppOfArity ``LeanDev.PL.Iris.Expr.val 1 then
      let rv := inner.appArg!.consumeMData
      if rv.isAppOfArity ``LeanDev.PL.Iris.RtVal.eff 1 then
        if (rv.appArg!.consumeMData).isConstOf ``LeanDev.PL.Iris.Effect.ret then
          if ← stepCallWrapRet kind lbs rb rsz then
            return
      else if rv.isConstOf ``LeanDev.PL.Iris.RtVal.ret then
        if ← stepCallWrapRet kind lbs rb rsz then
          return
    else
      -- Bind `.callWrap`; if body has no `call`/`fork`, convert inner `WP` to `TWP`!
      evalTactic (← `(tactic| pl_bind))
      if !isTWP && !plExprContainsCallOrFork inner then
        evalTactic (← `(tactic| iapply _root_.Iris.twp.to_wp))
      return
  -- 15. General `pl_bind` fallback
  if (← g.withContext (decomposePLExpr? plExprFlat)).isSome then
    evalTactic (← `(tactic| pl_bind))
    return
  throwError "pl_step: cannot step expression {plExprFlat}"

/-- Perform one symbolic execution step on a `WP` / `TWP` / `LWP` / `LTWP` goal over `PL.Iris.Expr`. -/
elab "pl_step" : tactic => plStepCore

/-- Repeatedly step `PL.Iris.Expr` in `WP` / `TWP` / `LWP` / `LTWP` until reaching the return
    postcondition or a call/unknown redex. -/
macro "pl_steps" : tactic => `(tactic| repeat pl_step)

end PLSymbolicExec

/-! ## 3. High-Level `ExternFnBodySound` Entry & Exit Combinators and Tactics -/

section ExternCombinators

section OwnValHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem ownVal_borrowMut_elim (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (v : LLBC.Val) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ v) vs ⊢
      ∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝ ∗ LLBC.Iris.ownValCells γt a v := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro ⟨⟨%a, #Haddr, %hvs⟩, ⟨%a', #Haddr', Hcells⟩⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  iexists a
  iframe Haddr Hcells
  ipureintro; exact hvs

theorem ownVal_borrowMut_intro (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a : PL.Addr) (v : LLBC.Val) :
    (ℓ ↦addr a) -∗
    LLBC.Iris.ownValCells (GF := GF) γt a v -∗
    LLBC.Iris.ownVal γt (.borrowMut ℓ v) [.ptr a] := by
  iintro #Haddr Hcells
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  isplitl []
  · iexists a; iframe Haddr; ipureintro; rfl
  · iexists a; iframe Haddr Hcells

theorem ownVal_borrowShr_elim (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.borrowShr ℓ) vs ⊢
      ∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝ := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro ⟨⟨%a, #Haddr, %hvs⟩, _⟩
  iexists a; iframe Haddr; ipureintro; exact hvs

theorem ownVal_rawPtr_elim (γt : LLBC.ThreadId) (bi off : Nat) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.rawPtr bi off) vs ⊢
      ⌜vs = [.ptr ⟨bi, off⟩]⌝ := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes
  iintro ⟨%h, _⟩
  ipureintro; exact h

theorem ownVal_rawPtr_intro (γt : LLBC.ThreadId) (bi off : Nat) :
    ⊢@{IProp GF} LLBC.Iris.ownVal γt (.rawPtr bi off) [.ptr ⟨bi, off⟩] := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  isplitl []; ipureintro; rfl; ipureintro; trivial

theorem ownVal_lit_elim (γt : LLBC.ThreadId) (l : LLBC.Lit) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.lit l) vs ⊢
      ⌜vs = [.lit (PL.compileLit l)]⌝ := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes
  iintro ⟨%h, _⟩
  ipureintro; exact h

theorem ownVal_lit_intro (γt : LLBC.ThreadId) (l : LLBC.Lit) :
    ⊢@{IProp GF} LLBC.Iris.ownVal γt (.lit l) [.lit (PL.compileLit l)] := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  isplitl []; ipureintro; rfl; ipureintro; trivial

theorem ownValCells_extract_slice (γt : LLBC.ThreadId) (a : PL.Addr) (v : LLBC.Val)
    (hno : v.hasOuterLoan = Bool.false) :
    LLBC.Iris.ownValCells (GF := GF) γt a v ⊢
      ∃ vs : PL.PLVal, ⌜vs.length = v.sizeof⌝ ∗ (a ↦slice vs) ∗ LLBC.Iris.ownVal γt v vs := by
  iintro Hcells
  icases (LLBC.Iris.ownValCells_iff_ownVal hno).mp $$ Hcells with ⟨%vs, Hsl, Hown⟩
  irevert Hown
  unfold LLBC.Iris.ownVal
  iintro ⟨#Hconcr, Hrest⟩
  icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
  iexists vs
  isplitl []
  · ipureintro; exact hlen
  isplitl [Hsl]
  · iexact Hsl
  isplitl []
  · iexact Hconcr
  · iexact Hrest

end OwnValHelpers

/-! ### `ConcreteAbsInterpG` Helpers -/

section ConcreteAbsHelpers

/-- Trivial `ConcreteAbsInterpG` for regions with no mutable loans/borrows and preserved shared tokens
    (`unitBackITree`). -/
theorem concreteAbsInterpG_shr_trivial {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (shrToks : List (LLBC.Loan × LLBCSharp.IrisWP.ShrFrac × LLBC.Val)) :
    ⊢@{IProp GF}
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E [] [] shrToks shrToks
        (LLBCSharp.IrisWP.unitBackITree (Eff := Eff)) Bool.true := by
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  · iintro %loanHVs %Φ_panic %Ψ %hlen Hwp _ Hraw
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith, LLBCSharp.IrisWP.unitBackITree]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro Hfupd
    imod Hfupd with HΨ
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe HΨ Hraw
    dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
    ipureintro; trivial

/-- `ConcreteAbsInterpG` for a single mutable borrow input `(ℓ_in, τ_in)` and single mutable
    borrow output `(ℓ_out, τ_out)` (zero shared tokens). -/
theorem concreteAbsInterpG_mut_single {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (ℓ_in : LLBC.Loan) (τ_in : LLBCSharp.Ty) (a_in : PL.Addr)
    (ℓ_out : LLBC.Loan) (τ_out : LLBCSharp.Ty) (a_out : PL.Addr)
    (v_back : LLBCSharp.BackClosure Eff)
    (hstep : ∀ (hv_in : LLBCSharp.DataVal) (v_in : LLBC.Val)
        (Φ_panic : IProp GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      LLBCSharp.IrisWP.OwnPlainValTy τ_in v_in hv_in →
      ⊢@{IProp GF}
        (ℓ_in ↦addr a_in) -∗
        (ℓ_out ↦addr a_out) -∗
        LLBC.Iris.ownValCells γt a_in v_in -∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back [hv_in]) Ψ ={E}=∗
        ∃ (hv_out : LLBCSharp.DataVal) (v_out : LLBC.Val),
          ⌜LLBCSharp.IrisWP.OwnPlainValTy τ_out v_out hv_out⌝ ∗
          Ψ [hv_out] ∗
          LLBC.Iris.ownValCells γt a_out v_out) :
    ⊢@{IProp GF}
      (ℓ_in ↦addr a_in) -∗
      (ℓ_out ↦addr a_out) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [(ℓ_in, τ_in)] [(ℓ_out, τ_out)] [] [] v_back Bool.true := by
  iintro #Haddr_in #Haddr_out
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hmut Hraw
  obtain ⟨hv_in, rfl⟩ := list_exists_1_of_len_eq hlen_l
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq, LLBC.Iris.mutLoanTok]
  icases Hmut with ⟨⟨%v_in, ⟨%a_in', #Haddr_in', Hcells⟩, %hplain_in⟩, _⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_in Haddr_in' with %ha_eq
  subst ha_eq
  imod (hstep hv_in v_in Φ_panic Ψ hplain_in) $$ Haddr_in Haddr_out Hcells Hwp
    with ⟨%hv_out, %v_out, %hplain_out, HΨ, Hcells_out⟩
  imodintro
  iexists [hv_out]
  isplitl []; · ipureintro; rfl
  iframe HΨ Hraw
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
  isplitl [Hcells_out]
  · iexists v_out
    isplitl [Hcells_out]
    · unfold LLBC.Iris.mutLoanTok; iexists a_out; iframe Haddr_out Hcells_out
    · ipureintro; exact hplain_out
  · ipureintro; trivial

/-- `ConcreteAbsInterpG` for an output-only mutable borrow region (`loansIn = []`,
    `borrowsOut = [(ℓ_out, τ_out)]`). -/
theorem concreteAbsInterpG_mut_out_only {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (ℓ_out : LLBC.Loan) (τ_out : LLBCSharp.Ty) (a_out : PL.Addr)
    (v_back : LLBCSharp.BackClosure Eff)
    (hstep : ∀ (Φ_panic : IProp GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      ⊢@{IProp GF}
        (ℓ_out ↦addr a_out) -∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back []) Ψ ={E}=∗
        ∃ (hv_out : LLBCSharp.DataVal) (v_out : LLBC.Val),
          ⌜LLBCSharp.IrisWP.OwnPlainValTy τ_out v_out hv_out⌝ ∗
          Ψ [hv_out] ∗
          LLBC.Iris.ownValCells γt a_out v_out) :
    ⊢@{IProp GF}
      (ℓ_out ↦addr a_out) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [] [(ℓ_out, τ_out)] [] [] v_back Bool.true := by
  iintro #Haddr_out
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ Hraw
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  imod (hstep Φ_panic Ψ) $$ Haddr_out Hwp with ⟨%hv_out, %v_out, %hplain_out, HΨ, Hcells_out⟩
  imodintro
  iexists [hv_out]
  isplitl []; · ipureintro; rfl
  iframe HΨ Hraw
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
  isplitl [Hcells_out]
  · iexists v_out
    isplitl [Hcells_out]
    · unfold LLBC.Iris.mutLoanTok; iexists a_out; iframe Haddr_out Hcells_out
    · ipureintro; exact hplain_out
  · ipureintro; trivial

/-- `ConcreteAbsInterpG` for an input-only mutable borrow region (`loansIn = [(ℓ_in, τ_in)]`,
    `borrowsOut = []`). -/
theorem concreteAbsInterpG_mut_in_only {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (ℓ_in : LLBC.Loan) (τ_in : LLBCSharp.Ty) (a_in : PL.Addr)
    (v_back : LLBCSharp.BackClosure Eff)
    (hstep : ∀ (hv_in : LLBCSharp.DataVal) (v_in : LLBC.Val)
        (Φ_panic : IProp GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      LLBCSharp.IrisWP.OwnPlainValTy τ_in v_in hv_in →
      ⊢@{IProp GF}
        (ℓ_in ↦addr a_in) -∗
        LLBC.Iris.ownValCells γt a_in v_in -∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back [hv_in]) Ψ ={E}=∗
        Ψ []) :
    ⊢@{IProp GF}
      (ℓ_in ↦addr a_in) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [(ℓ_in, τ_in)] [] [] [] v_back Bool.true := by
  iintro #Haddr_in
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hmut Hraw
  obtain ⟨hv_in, rfl⟩ := list_exists_1_of_len_eq hlen_l
  dsimp only [LLBCSharp.IrisWP.absMutLoanInputs, id_eq, LLBC.Iris.mutLoanTok]
  icases Hmut with ⟨⟨%v_in, ⟨%a_in', #Haddr_in', Hcells⟩, %hplain_in⟩, _⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_in Haddr_in' with %ha_eq
  subst ha_eq
  imod (hstep hv_in v_in Φ_panic Ψ hplain_in) $$ Haddr_in Hcells Hwp with HΨ
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ Hraw
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs]
  ipureintro; trivial

/-- `ConcreteAbsInterpG` (`pureShr = false`) for releasing a single shared-loan token
    `(ℓ_out, F_out, v_shr)`. -/
theorem concreteAbsInterpG_shr_release {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    (ℓ_out : LLBC.Loan) (F_out : LLBCSharp.IrisWP.PosFrac) (q : Qp)
    (a_out : PL.Addr) (v_shr : LLBC.Val) (v_back : LLBCSharp.BackClosure Eff)
    (hstep : ∀ (Φ_panic : IProp GF) (Ψ : List LLBCSharp.DataVal → IProp GF),
      ⊢@{IProp GF}
        LeanDev.ITree.Iris.wpMWith E Φ_panic (v_back []) Ψ ={E}=∗
        Ψ [] ∗ LLBC.Iris.shrValCells γt q a_out v_shr) :
    ⊢@{IProp GF}
      (ℓ_out ↦addr a_out) -∗
      ((ℓ_out ↦shr[γt]{q} v_shr) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_out F_out.toShrFrac v_shr) -∗
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        [] [] [] [(ℓ_out, F_out.toShrFrac, v_shr)] v_back Bool.false := by
  iintro #Haddr Hrem
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro %hpure; cases hpure
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  imod (hstep Φ_panic Ψ) $$ Hwp with ⟨HΨ, Hcells⟩
  imodintro
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, LLBCSharp.IrisWP.rawShrTokBag,
    LLBCSharp.IrisWP.rawShrTok]
  isplitl []; · ipureintro; trivial
  isplitr []
  · iexists a_out
    iframe Haddr
    iapply Hrem
    unfold LLBC.Iris.shrLoanTok
    iexists a_out
    iframe Haddr Hcells
  · ipureintro; trivial

end ConcreteAbsHelpers

/-! ### High-Level `ExternFnBodySound` Entry Combinators -/

section EntryCombinators

private theorem shrTokMatch_nil_eq
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    (hsm : LLBCSharp.IrisWP.ShrTokMatch xs []) :
    xs = [] := by
  cases hsm; rfl

private theorem shrTokMatch_of_hasBorrows_false
    {xs : List (LLBCSharp.RegionVar × LLBC.Loan × LLBCSharp.IrisWP.PosFrac × LLBC.Val)}
    {τ : LLBCSharp.Ty} (hnb : τ.hasBorrows = Bool.false) {v_llbc : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hsm : LLBCSharp.IrisWP.ShrTokMatch xs (LLBCSharp.IrisWP.llbcShrLeaves τ v_llbc hv)) :
    xs = [] := by
  rw [LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false' hnb] at hsm
  cases hsm; rfl

private theorem cast_symm_eq {α β : Type} (h : α = β) (a : α) :
    a = cast h.symm (cast h a) := by
  subst h; rfl

private theorem eraseTuple_eq_unit_arg {τs : List LLBCSharp.Ty} (h : τs = [])
    (args : LLBCSharp.EraseTuple τs) :
    args = cast (congrArg LLBCSharp.EraseTuple h).symm () := by
  subst h; rfl

private theorem toDataTuple_eq_nil_of_eq {τs : List LLBCSharp.Ty} (h : τs = [])
    (args : LLBCSharp.EraseTuple τs) :
    LLBCSharp.toDataTuple τs args = [] := by
  subst h; rfl

private theorem toDataTuple_eq_singleton_of_eq {τs : List LLBCSharp.Ty} {τ₀ : LLBCSharp.Ty}
    (h : τs = [τ₀]) (args : LLBCSharp.EraseTuple τs) :
    LLBCSharp.toDataTuple τs args =
      [LLBCSharp.toDataVal τ₀ (cast (congrArg LLBCSharp.EraseTuple h) args)] := by
  subst h; rfl

private theorem toDataTuple_eq_pair_of_eq {τs : List LLBCSharp.Ty} {τ₀ τ₁ : LLBCSharp.Ty}
    (h : τs = [τ₀, τ₁]) (args : LLBCSharp.EraseTuple τs) :
    LLBCSharp.toDataTuple τs args =
      [LLBCSharp.toDataVal τ₀ (cast (congrArg LLBCSharp.EraseTuple h) args).1,
       LLBCSharp.toDataVal τ₁ (cast (congrArg LLBCSharp.EraseTuple h) args).2] := by
  subst h; rfl

/-- Nullary `ExternFnBodySound` entry combinator (0 parameters). -/
theorem externFnBodySound_nullary {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [] := by rfl)
    (hpl_params : ef.plDecl.params = [] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          i.arg_pls = [] →
          i.arg_llbcs = [] →
          i.arg_hvs = [] →
          i.shrArgs = [] →
          ∀ (calleeEnv : PL.Iris.VarEnv) (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            localBlocks'.length = ef.plDecl.locals.length →
            (∀ x, calleeEnv x = PL.lookupVarBlock
              ((ef.plDecl.retVar, retBlock) :: (ef.plDecl.locals.map Prod.fst).zip localBlocks') x) →
            ⊢@{IProp GF}
              LLBC.Iris.ownPLProg lp.toPLProg -∗
              □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                  @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                    lp.toSymbolicProg lp.fnEnv) -∗
              LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()))
                (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
              (retBlock ↦sz ef.plDecl.retSz) -∗
              (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
              PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap localBlocks' retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                  lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 0 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  have hpls_nil : i.arg_pls = [] := List.eq_nil_of_length_eq_zero hlen_pls
  have hllbc_nil : i.arg_llbcs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_llbc)
  have hhvs_nil : i.arg_hvs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_hvs)
  have hshr_nil : i.shrArgs = [] := by
    rw [hllbc_nil, hhvs_nil] at hshr
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using hshr
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd = [] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  have hargs_u : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm () :=
    eraseTuple_eq_unit_arg h_tys args
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  iintro #Hprog #Hall _ _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  rw [hpls_nil] at hlen_pb
  have hpb_nil : paramBlocks = [] := List.eq_nil_of_length_eq_zero hlen_pb
  subst hpb_nil
  have henv' : ∀ x, calleeEnv x = PL.lookupVarBlock
      ((ef.plDecl.retVar, retBlock) :: (ef.plDecl.locals.map Prod.fst).zip localBlocks') x := by
    intro x; simpa [hpl_params] using henv x
  irevert Hblocks
  rw [List.zip_nil_left, List.nil_append]
  iintro Hblocks
  dsimp only [List.nil_append]
  irevert Hwp
  have hwp_rw : fLean args = fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()) := by
    rw [hargs_u]
  rw [hwp_rw]
  iintro Hwp
  have hbody' :
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          i.arg_pls = [] →
          i.arg_llbcs = [] →
          i.arg_hvs = [] →
          i.shrArgs = [] →
          ∀ (calleeEnv : PL.Iris.VarEnv) (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            localBlocks'.length = ef.plDecl.locals.length →
            (∀ x, calleeEnv x = PL.lookupVarBlock
              ((ef.plDecl.retVar, retBlock) :: (ef.plDecl.locals.map Prod.fst).zip localBlocks') x) →
            ⊢@{IProp GF}
              LLBC.Iris.ownPLProg lp.toPLProg -∗
              □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                  @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                    lp.toSymbolicProg lp.fnEnv) -∗
              LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()))
                (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
              (retBlock ↦sz ef.plDecl.retSz) -∗
              (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
              PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap localBlocks' retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                  lp.toSymbolicProg i) := hbody
  iapply (hbody' γt E hsub i hi_fn hi_fd hpls_nil hllbc_nil hhvs_nil hshr_nil
    calleeEnv localBlocks' retBlock hlen_lb henv') $$
    Hprog Hall Hwp Hret_sz Hret_sl Hblocks

/-- Unary plain-argument `ExternFnBodySound` entry combinator
    (parameter `(p_name, τ_in)` with `τ_in.hasBorrows = Bool.false`). -/
theorem externFnBodySound_unary_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, τ_in)] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy τ_in).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
            (vs_in : PL.PLVal) (v_in_llbc : LLBC.Val),
            i.arg_pls = [vs_in] →
            i.arg_llbcs = [v_in_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
            i.shrArgs = [] →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                LLBC.Iris.ownVal γt v_in_llbc vs_in -∗
                LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x))
                  (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz vs_in.length) -∗
                (⟨b_p, 0⟩ ↦slice vs_in) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd = [LLBCSharp.toSymbolicTy τ_in] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_symm_eq (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] := by
    rw [hargs_eq]; exact toDataTuple_eq_singleton_of_eq h_tys args
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have hplain := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb htm₀
    have hshr_nil : i.shrArgs = [] := shrTokMatch_of_hasBorrows_false hnb hshr
    letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
    iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    rw [hvs_in] at hlen_pb
    obtain ⟨b_p, rfl⟩ := list_exists_1_of_len_eq hlen_pb
    have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
        ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
          (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
      intro y; simpa [hpl_params] using henv y
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iintro Hargs
    icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
    irevert Hblocks
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons]
    iintro ⟨Hbp_sz, Hbp_sl, Hloc⟩
    irevert Hwp
    have hwp_rw : fLean args = fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x) := by
      rw [hargs_cast]
    rw [hwp_rw]
    iintro Hwp
    have hbody' :
        ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
          ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
            i.fnName = ef.sig.name →
            i.fd = ef.sig.toSymbolicStub →
            ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
              (vs_in : PL.PLVal) (v_in_llbc : LLBC.Val),
              i.arg_pls = [vs_in] →
              i.arg_llbcs = [v_in_llbc] →
              i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
              i.shrArgs = [] →
              LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
              ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
                (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
                localBlocks'.length = ef.plDecl.locals.length →
                (∀ y, calleeEnv y = PL.lookupVarBlock
                  ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                    (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
                ⊢@{IProp GF}
                  LLBC.Iris.ownPLProg lp.toPLProg -∗
                  □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                      @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                        lp.toSymbolicProg lp.fnEnv) -∗
                  LLBC.Iris.ownVal γt v_in_llbc vs_in -∗
                  LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                    (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x))
                    (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                  (retBlock ↦sz ef.plDecl.retSz) -∗
                  (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                  (b_p ↦sz vs_in.length) -∗
                  (⟨b_p, 0⟩ ↦slice vs_in) -∗
                  PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                  LLBC.Iris.LWP γt
                    (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                      (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                    st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                      lp.toSymbolicProg i) := hbody
    iapply (hbody' γt E hsub i hi_fn hi_fd x vs_in v_in_llbc hvs_in hv_in_llbc hhvs_eq hshr_nil
      hplain calleeEnv b_p localBlocks' retBlock hlen_lb henv') $$
      Hprog Hall Hown0 Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl Hloc

/-- Unary `&'ρ mut τ_in` `ExternFnBodySound` entry combinator: automatically unpacks
    `ℓ_pl ↦addr a`, `ownValCells γt a v_in`, `OwnPlainValTy`, `b_p ↦sz 1`,
    `⟨b_p, 0⟩ ↦slice [.ptr a]`, and `localBlocks'`. -/
theorem externFnBodySound_unary_mut {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {ρ : LLBC.RegionVar} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, .refMut ρ τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
            (ℓ_pl : LLBC.Loan) (v_in : LLBC.Val) (a : PL.Addr),
            i.arg_pls = [[.ptr a]] →
            i.arg_llbcs = [.borrowMut ℓ_pl v_in] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
            i.shrArgs = [] →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (ℓ_pl ↦addr a) -∗
                LLBC.Iris.ownValCells γt a v_in -∗
                LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                  (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [.refMut ρ (LLBCSharp.toSymbolicTy τ_in)] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_symm_eq (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] := by
    rw [hargs_eq]; exact toDataTuple_eq_singleton_of_eq h_tys args
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ℓ_pl, v_in, rfl, _, hplain_in⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut htm₀
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    have hshr_nil : i.shrArgs = [] := shrTokMatch_nil_eq hshr
    letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
    iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    rw [hvs_in] at hlen_pb
    obtain ⟨b_p, rfl⟩ := list_exists_1_of_len_eq hlen_pb
    have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
        ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
          (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
      intro y; simpa [hpl_params] using henv y
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iintro Hargs
    icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
    icases (ownVal_borrowMut_elim γt ℓ_pl v_in vs_in) $$ Hown0 with ⟨%a, #Haddr, %hvs_eq, Hcells⟩
    subst hvs_eq
    irevert Hblocks
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons]
    iintro ⟨Hbp_sz, Hbp_sl, Hloc⟩
    irevert Hwp
    have hwp_rw : fLean args =
        fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x) := by
      rw [hargs_cast]
    rw [hwp_rw]
    iintro Hwp
    have hbody' :
        ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
          ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
            i.fnName = ef.sig.name →
            i.fd = ef.sig.toSymbolicStub →
            ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
              (ℓ_pl : LLBC.Loan) (v_in : LLBC.Val) (a : PL.Addr),
              i.arg_pls = [[.ptr a]] →
              i.arg_llbcs = [.borrowMut ℓ_pl v_in] →
              i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
              i.shrArgs = [] →
              LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
              ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
                (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
                localBlocks'.length = ef.plDecl.locals.length →
                (∀ y, calleeEnv y = PL.lookupVarBlock
                  ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                    (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
                ⊢@{IProp GF}
                  LLBC.Iris.ownPLProg lp.toPLProg -∗
                  □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                      @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                        lp.toSymbolicProg lp.fnEnv) -∗
                  (ℓ_pl ↦addr a) -∗
                  LLBC.Iris.ownValCells γt a v_in -∗
                  LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                    (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                    (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                  (retBlock ↦sz ef.plDecl.retSz) -∗
                  (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                  (b_p ↦sz 1) -∗
                  (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                  PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                  LLBC.Iris.LWP γt
                    (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                      (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                    st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                      lp.toSymbolicProg i) := hbody
    iapply (hbody' γt E hsub i hi_fn hi_fd x ℓ_pl v_in a hvs_in hv_in_llbc hhvs_eq hshr_nil
      hplain_in calleeEnv b_p localBlocks' retBlock hlen_lb henv') $$
      Hprog Hall Haddr Hcells Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl Hloc

/-- Unary `&'ρ τ_in` shared-borrow `ExternFnBodySound` entry combinator: automatically unpacks
    `ℓ_pl ↦addr a`, `q`, `shrValCells γt q a v_in`, remainder wand
    `(ℓ_pl ↦shr[γt]{q} v_in) -∗ shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v_in`, `ShrPlainValTy`,
    `b_p ↦sz 1`, `⟨b_p, 0⟩ ↦slice [.ptr a]`, and `localBlocks'`. -/
theorem externFnBodySound_unary_shr {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {ρ : LLBC.RegionVar} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, .ref ρ τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
            (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
            (q : Qp) (v_in : LLBC.Val) (a : PL.Addr),
            i.arg_pls = [[.ptr a]] →
            i.arg_llbcs = [.borrowShr ℓ_pl] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
            i.shrArgs = [(ρ, ℓ_pl, F_in, v_in)] →
            LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
            v_in.sizeof = (LLBCSharp.toSymbolicTy τ_in).sizeof →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (ℓ_pl ↦addr a) -∗
                LLBC.Iris.shrValCells γt q a v_in -∗
                ((ℓ_pl ↦shr[γt]{q} v_in) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v_in) -∗
                LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                  (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz 1) -∗
                (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [.ref ρ (LLBCSharp.toSymbolicTy τ_in)] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_symm_eq (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] := by
    rw [hargs_eq]; exact toDataTuple_eq_singleton_of_eq h_tys args
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ℓ_pl, rfl, _⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr htm₀
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    obtain ⟨⟨ρ_s, ℓ_s, F_in, v_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv_sz⟩ :=
      shrTokMatch_singleton_inv hshr
    dsimp only at hr_eq hℓ_eq hshr_plain hv_sz
    subst ρ_s; subst ℓ_s
    letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
    iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    rw [hvs_in] at hlen_pb
    obtain ⟨b_p, rfl⟩ := list_exists_1_of_len_eq hlen_pb
    have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
        ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
          (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
      intro y; simpa [hpl_params] using henv y
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    simp only [List.zip_cons_cons, List.zip_nil_left]
    iintro Hargs
    icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, _⟩
    icases (ownVal_borrowShr_elim γt ℓ_pl vs_in) $$ Hown0 with ⟨%a, #Haddr, %hvs_eq⟩
    subst hvs_eq
    irevert Htoks
    rw [hx_shr]
    dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok, List.map]
    iintro ⟨⟨%a', Hshr_f, #Haddr'⟩, _⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
    subst ha_eq
    icases LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform γt ℓ_pl F_in v_in $$ Hshr_f with
      ⟨%q, Hshr_tok, Hrem⟩
    irevert Hshr_tok
    unfold LLBC.Iris.shrLoanTok
    iintro ⟨%a'', #Haddr'', Hshr_cells⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr'' with %ha_eq'
    subst ha_eq'
    irevert Hblocks
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons]
    iintro ⟨Hbp_sz, Hbp_sl, Hloc⟩
    irevert Hwp
    have hwp_rw : fLean args =
        fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x) := by
      rw [hargs_cast]
    rw [hwp_rw]
    iintro Hwp
    have hbody' :
        ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
          ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
            i.fnName = ef.sig.name →
            i.fd = ef.sig.toSymbolicStub →
            ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
              (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
              (q : Qp) (v_in : LLBC.Val) (a : PL.Addr),
              i.arg_pls = [[.ptr a]] →
              i.arg_llbcs = [.borrowShr ℓ_pl] →
              i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
              i.shrArgs = [(ρ, ℓ_pl, F_in, v_in)] →
              LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ_in) v_in
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
              v_in.sizeof = (LLBCSharp.toSymbolicTy τ_in).sizeof →
              ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
                (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
                localBlocks'.length = ef.plDecl.locals.length →
                (∀ y, calleeEnv y = PL.lookupVarBlock
                  ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                    (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
                ⊢@{IProp GF}
                  LLBC.Iris.ownPLProg lp.toPLProg -∗
                  □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                      @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                        lp.toSymbolicProg lp.fnEnv) -∗
                  (ℓ_pl ↦addr a) -∗
                  LLBC.Iris.shrValCells γt q a v_in -∗
                  ((ℓ_pl ↦shr[γt]{q} v_in) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v_in) -∗
                  LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                    (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) x))
                    (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                  (retBlock ↦sz ef.plDecl.retSz) -∗
                  (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                  (b_p ↦sz 1) -∗
                  (⟨b_p, 0⟩ ↦slice [.ptr a]) -∗
                  PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                  LLBC.Iris.LWP γt
                    (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                      (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                    st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                      lp.toSymbolicProg i) := hbody
    iapply (hbody' γt E hsub i hi_fn hi_fd x ℓ_pl F_in q v_in a hvs_in hv_in_llbc hhvs_eq hx_shr
      hshr_plain hv_sz calleeEnv b_p localBlocks' retBlock hlen_lb henv') $$
      Hprog Hall Haddr Hshr_cells [Hrem] Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl Hloc
    iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok

/-- Binary plain × plain `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_binary_plain_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ : LLBC.Var} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, τ₀), (p₁, τ₁)] := by rfl)
    (hnb₀ : (LLBCSharp.toSymbolicTy τ₀).hasBorrows = Bool.false := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (vs₀ vs₁ : PL.PLVal) (v₀_llbc v₁_llbc : LLBC.Val),
            i.arg_pls = [vs₀, vs₁] →
            i.arg_llbcs = [v₀_llbc, v₁_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
            i.shrArgs = [] →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                LLBC.Iris.ownVal γt v₀_llbc vs₀ -∗
                LLBC.Iris.ownVal γt v₁_llbc vs₁ -∗
                LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz vs₀.length) -∗
                (⟨b₀, 0⟩ ↦slice vs₀) -∗
                (b₁ ↦sz vs₁.length) -∗
                (⟨b₁, 0⟩ ↦slice vs₁) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, hv_in_llbc⟩ :=
    list_exists_2_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [LLBCSharp.toSymbolicTy τ₀, LLBCSharp.toSymbolicTy τ₁] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let xs : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm (xs.1, xs.2) :=
    cast_symm_eq (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) xs.1,
      LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) xs.2] := by
    rw [hargs_eq]; exact toDataTuple_eq_pair_of_eq h_tys args
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      have hplain₀ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₀ htm₀
      have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
      obtain ⟨xs₀, xs₁, hshr_eq, hsm₀, hsm₁⟩ := LLBCSharp.IrisWP.ShrTokMatch.split_append hshr
      have hxs₀ : xs₀ = [] := shrTokMatch_of_hasBorrows_false hnb₀ hsm₀
      have hxs₁ : xs₁ = [] := shrTokMatch_of_hasBorrows_false hnb₁ hsm₁
      have hshr_nil : i.shrArgs = [] := by rw [hshr_eq, hxs₀, hxs₁]; rfl
      letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
      iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      rw [hvs_in] at hlen_pb
      obtain ⟨b₀, b₁, rfl⟩ := list_exists_2_of_len_eq hlen_pb
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
            (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
        intro y; simpa [hpl_params] using henv y
      irevert Hargs
      rw [hvs_in, hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iintro Hargs
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, Hargs⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown1⟩, _⟩
      irevert Hblocks
      simp only [List.cons_append, List.nil_append]
      rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
      iintro ⟨Hb₀_sz, Hb₀_sl, Hb₁_sz, Hb₁_sl, Hloc⟩
      irevert Hwp
      have hwp_rw : fLean args =
          fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (xs.1, xs.2)) := by
        rw [hargs_cast]
      rw [hwp_rw]
      iintro Hwp
      have hbody' :
          ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
            ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
              i.fnName = ef.sig.name →
              i.fd = ef.sig.toSymbolicStub →
              ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
                (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
                (vs₀ vs₁ : PL.PLVal) (v₀_llbc v₁_llbc : LLBC.Val),
                i.arg_pls = [vs₀, vs₁] →
                i.arg_llbcs = [v₀_llbc, v₁_llbc] →
                i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
                  LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
                i.shrArgs = [] →
                LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
                LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
                ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
                  (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
                  localBlocks'.length = ef.plDecl.locals.length →
                  (∀ y, calleeEnv y = PL.lookupVarBlock
                    ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                      (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
                  ⊢@{IProp GF}
                    LLBC.Iris.ownPLProg lp.toPLProg -∗
                    □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                          lp.toSymbolicProg lp.fnEnv) -∗
                    LLBC.Iris.ownVal γt v₀_llbc vs₀ -∗
                    LLBC.Iris.ownVal γt v₁_llbc vs₁ -∗
                    LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                      (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁)))
                      (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                    (retBlock ↦sz ef.plDecl.retSz) -∗
                    (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                    (b₀ ↦sz vs₀.length) -∗
                    (⟨b₀, 0⟩ ↦slice vs₀) -∗
                    (b₁ ↦sz vs₁.length) -∗
                    (⟨b₁, 0⟩ ↦slice vs₁) -∗
                    PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                    LLBC.Iris.LWP γt
                      (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                        (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                      st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                        lp.toSymbolicProg i) := hbody
      iapply (hbody' γt E hsub i hi_fn hi_fd xs.1 xs.2 vs₀ vs₁ v₀_llbc v₁_llbc
        hvs_in hv_in_llbc hhvs_eq hshr_nil hplain₀ hplain₁
        calleeEnv b₀ b₁ localBlocks' retBlock hlen_lb henv') $$
        Hprog Hall Hown0 Hown1 Hwp Hret_sz Hret_sl Hb₀_sz Hb₀_sl Hb₁_sz Hb₁_sl Hloc

/-- Binary `(&'ρ mut τ₀) × τ₁` `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_binary_mut_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, .refMut ρ τ₀), (p₁, τ₁)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (ℓ_pl : LLBC.Loan) (v₀_in : LLBC.Val) (a : PL.Addr)
            (vs₁ : PL.PLVal) (v₁_llbc : LLBC.Val),
            i.arg_pls = [[.ptr a], vs₁] →
            i.arg_llbcs = [.borrowMut ℓ_pl v₀_in, v₁_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
            i.shrArgs = [] →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (ℓ_pl ↦addr a) -∗
                LLBC.Iris.ownValCells γt a v₀_in -∗
                LLBC.Iris.ownVal γt v₁_llbc vs₁ -∗
                LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz 1) -∗
                (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                (b₁ ↦sz vs₁.length) -∗
                (⟨b₁, 0⟩ ↦slice vs₁) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, hv_in_llbc⟩ :=
    list_exists_2_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [.refMut ρ (LLBCSharp.toSymbolicTy τ₀), LLBCSharp.toSymbolicTy τ₁] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]
  let xs : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm (xs.1, xs.2) :=
    cast_symm_eq (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) xs.1,
      LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) xs.2] := by
    rw [hargs_eq]; exact toDataTuple_eq_pair_of_eq h_tys args
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      obtain ⟨ℓ_pl, v₀_in, rfl, _, hplain₀⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_mut htm₀
      have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
      simp only [LLBCSharp.IrisWP.llbcShrLeaves, List.nil_append] at hshr
      have hshr_nil : i.shrArgs = [] := shrTokMatch_of_hasBorrows_false hnb₁ hshr
      letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
      iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      rw [hvs_in] at hlen_pb
      obtain ⟨b₀, b₁, rfl⟩ := list_exists_2_of_len_eq hlen_pb
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
            (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
        intro y; simpa [hpl_params] using henv y
      irevert Hargs
      rw [hvs_in, hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iintro Hargs
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, Hargs⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown1⟩, _⟩
      icases (ownVal_borrowMut_elim γt ℓ_pl v₀_in vs₀) $$ Hown0 with ⟨%a, #Haddr, %hvs_eq, Hcells⟩
      subst hvs_eq
      irevert Hblocks
      simp only [List.cons_append, List.nil_append]
      rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
      iintro ⟨Hb₀_sz, Hb₀_sl, Hb₁_sz, Hb₁_sl, Hloc⟩
      irevert Hwp
      have hwp_rw : fLean args =
          fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (xs.1, xs.2)) := by
        rw [hargs_cast]
      rw [hwp_rw]
      iintro Hwp
      have hbody' :
          ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
            ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
              i.fnName = ef.sig.name →
              i.fd = ef.sig.toSymbolicStub →
              ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
                (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
                (ℓ_pl : LLBC.Loan) (v₀_in : LLBC.Val) (a : PL.Addr)
                (vs₁ : PL.PLVal) (v₁_llbc : LLBC.Val),
                i.arg_pls = [[.ptr a], vs₁] →
                i.arg_llbcs = [.borrowMut ℓ_pl v₀_in, v₁_llbc] →
                i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
                  LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
                i.shrArgs = [] →
                LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
                LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
                ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
                  (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
                  localBlocks'.length = ef.plDecl.locals.length →
                  (∀ y, calleeEnv y = PL.lookupVarBlock
                    ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                      (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
                  ⊢@{IProp GF}
                    LLBC.Iris.ownPLProg lp.toPLProg -∗
                    □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                          lp.toSymbolicProg lp.fnEnv) -∗
                    (ℓ_pl ↦addr a) -∗
                    LLBC.Iris.ownValCells γt a v₀_in -∗
                    LLBC.Iris.ownVal γt v₁_llbc vs₁ -∗
                    LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                      (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                      (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                    (retBlock ↦sz ef.plDecl.retSz) -∗
                    (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                    (b₀ ↦sz 1) -∗
                    (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                    (b₁ ↦sz vs₁.length) -∗
                    (⟨b₁, 0⟩ ↦slice vs₁) -∗
                    PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                    LLBC.Iris.LWP γt
                      (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                        (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                      st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                        lp.toSymbolicProg i) := hbody
      iapply (hbody' γt E hsub i hi_fn hi_fd xs.1 xs.2 ℓ_pl v₀_in a vs₁ v₁_llbc
        hvs_in hv_in_llbc hhvs_eq hshr_nil hplain₀ hplain₁
        calleeEnv b₀ b₁ localBlocks' retBlock hlen_lb henv') $$
        Hprog Hall Haddr Hcells Hown1 Hwp Hret_sz Hret_sl Hb₀_sz Hb₀_sl Hb₁_sz Hb₁_sl Hloc

/-- Binary `(&'ρ τ₀) × τ₁` `ExternFnBodySound` entry combinator. -/
theorem externFnBodySound_binary_shr_plain {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ : LLBC.Var} {ρ : LLBC.RegionVar} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, .ref ρ τ₀), (p₁, τ₁)] := by rfl)
    (hnb₁ : (LLBCSharp.toSymbolicTy τ₁).hasBorrows = Bool.false := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
            (q : Qp) (v₀_in : LLBC.Val) (a : PL.Addr)
            (vs₁ : PL.PLVal) (v₁_llbc : LLBC.Val),
            i.arg_pls = [[.ptr a], vs₁] →
            i.arg_llbcs = [.borrowShr ℓ_pl, v₁_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
            i.shrArgs = [(ρ, ℓ_pl, F_in, v₀_in)] →
            LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            v₀_in.sizeof = (LLBCSharp.toSymbolicTy τ₀).sizeof →
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (ℓ_pl ↦addr a) -∗
                LLBC.Iris.shrValCells γt q a v₀_in -∗
                ((ℓ_pl ↦shr[γt]{q} v₀_in) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v₀_in) -∗
                LLBC.Iris.ownVal γt v₁_llbc vs₁ -∗
                LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz 1) -∗
                (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                (b₁ ↦sz vs₁.length) -∗
                (⟨b₁, 0⟩ ↦slice vs₁) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean (ef := ef) (fLean := fLean) hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, hv_in_llbc⟩ :=
    list_exists_2_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [.ref ρ (LLBCSharp.toSymbolicTy τ₀), LLBCSharp.toSymbolicTy τ₁] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]
  let xs : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm (xs.1, xs.2) :=
    cast_symm_eq (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) xs.1,
      LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) xs.2] := by
    rw [hargs_eq]; exact toDataTuple_eq_pair_of_eq h_tys args
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy, List.map,
    List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
    List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      obtain ⟨ℓ_pl, rfl, _⟩ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_shr htm₀
      have hplain₁ := LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb₁ htm₁
      simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
      rw [LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false' hnb₁, List.append_nil] at hshr
      obtain ⟨⟨ρ_s, ℓ_s, F_in, v₀_in⟩, hx_shr, hr_eq, hℓ_eq, hshr_plain, hv₀_sz⟩ :=
        shrTokMatch_singleton_inv hshr
      dsimp only at hr_eq hℓ_eq hshr_plain hv₀_sz
      subst ρ_s; subst ℓ_s
      letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
      iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
        %hframe Hret_sz Hret_sl Hblocks
      rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
      rw [hvs_in] at hlen_pb
      obtain ⟨b₀, b₁, rfl⟩ := list_exists_2_of_len_eq hlen_pb
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
            (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
        intro y; simpa [hpl_params] using henv y
      irevert Hargs
      rw [hvs_in, hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left]
      iintro Hargs
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown0⟩, Hargs⟩
      icases BI.BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown1⟩, _⟩
      icases (ownVal_borrowShr_elim γt ℓ_pl vs₀) $$ Hown0 with ⟨%a, #Haddr, %hvs_eq⟩
      subst hvs_eq
      irevert Htoks
      rw [hx_shr]
      dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok, List.map]
      iintro ⟨⟨%a', Hshr_f, #Haddr'⟩, _⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
      subst ha_eq
      icases LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform γt ℓ_pl F_in v₀_in $$ Hshr_f with
        ⟨%q, Hshr_tok, Hrem⟩
      irevert Hshr_tok
      unfold LLBC.Iris.shrLoanTok
      iintro ⟨%a'', #Haddr'', Hshr_cells⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr'' with %ha_eq'
      subst ha_eq'
      irevert Hblocks
      simp only [List.cons_append, List.nil_append]
      rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
      iintro ⟨Hb₀_sz, Hb₀_sl, Hb₁_sz, Hb₁_sl, Hloc⟩
      irevert Hwp
      have hwp_rw : fLean args =
          fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (xs.1, xs.2)) := by
        rw [hargs_cast]
      rw [hwp_rw]
      iintro Hwp
      have hbody' :
          ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
            ∀ (i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
              i.fnName = ef.sig.name →
              i.fd = ef.sig.toSymbolicStub →
              ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
                (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
                (ℓ_pl : LLBC.Loan) (F_in : LLBCSharp.IrisWP.PosFrac)
                (q : Qp) (v₀_in : LLBC.Val) (a : PL.Addr)
                (vs₁ : PL.PLVal) (v₁_llbc : LLBC.Val),
                i.arg_pls = [[.ptr a], vs₁] →
                i.arg_llbcs = [.borrowShr ℓ_pl, v₁_llbc] →
                i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
                  LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
                i.shrArgs = [(ρ, ℓ_pl, F_in, v₀_in)] →
                LLBCSharp.IrisWP.ShrPlainValTy (LLBCSharp.toSymbolicTy τ₀) v₀_in
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
                v₀_in.sizeof = (LLBCSharp.toSymbolicTy τ₀).sizeof →
                LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
                ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
                  (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
                  localBlocks'.length = ef.plDecl.locals.length →
                  (∀ y, calleeEnv y = PL.lookupVarBlock
                    ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                      (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
                  ⊢@{IProp GF}
                    LLBC.Iris.ownPLProg lp.toPLProg -∗
                    □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                        @LLBCSharp.IrisWP.ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                          lp.toSymbolicProg lp.fnEnv) -∗
                    (ℓ_pl ↦addr a) -∗
                    LLBC.Iris.shrValCells γt q a v₀_in -∗
                    ((ℓ_pl ↦shr[γt]{q} v₀_in) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v₀_in) -∗
                    LLBC.Iris.ownVal γt v₁_llbc vs₁ -∗
                    LeanDev.ITree.Iris.wpWith (MSpecs γt) E i.Φ_panic
                      (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam, LLBCSharp.toSymbolicTy]) (x₀, x₁)))
                      (fun res => i.Ψ_itree (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)) -∗
                    (retBlock ↦sz ef.plDecl.retSz) -∗
                    (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                    (b₀ ↦sz 1) -∗
                    (⟨b₀, 0⟩ ↦slice [.ptr a]) -∗
                    (b₁ ↦sz vs₁.length) -∗
                    (⟨b₁, 0⟩ ↦slice vs₁) -∗
                    PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                    LLBC.Iris.LWP γt
                      (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                        (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                      st E (@LLBCSharp.IrisWP.funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                        lp.toSymbolicProg i) := hbody
      iapply (hbody' γt E hsub i hi_fn hi_fd xs.1 xs.2 ℓ_pl F_in q v₀_in a vs₁ v₁_llbc
        hvs_in hv_in_llbc hhvs_eq hx_shr hshr_plain hv₀_sz hplain₁
        calleeEnv b₀ b₁ localBlocks' retBlock hlen_lb henv') $$
        Hprog Hall Haddr Hshr_cells [Hrem] Hown1 Hwp Hret_sz Hret_sl Hb₀_sz Hb₀_sl Hb₁_sz Hb₁_sl Hloc
      iintro Htok; iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexact Htok

/-! ### High-Level `funSpecPost` Exit Lemmas -/

/-- Discharge `funSpecPost γt E i (.val vs_ret)` for plain / borrow-free return types
    (`hasMutSignature = Bool.false`, `shrRets = []`). -/
theorem extern_post_plain {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
    (hno_mut : i.fd.hasMutSignature = Bool.false)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof)
    (his_llbc : v_ret_llbc.isLLBC = Bool.true)
    (hno_loan : v_ret_llbc.hasOuterLoan = Bool.false)
    (hlen_v : v_ret_llbc.sizeof = i.fd.retTy.sizeof)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret)
    (hshr_empty : LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret = [] := by rfl) :
    LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
    (|={E}=> i.Ψ_itree (hv_ret, [])) -∗
    ([∗list] p ∈ i.fd.regions.zip (i.fd.regions.map fun _ => (LLBCSharp.IrisWP.unitBackITree : LLBCSharp.BackClosure Eff)),
      LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
        (LLBCSharp.IrisWP.llbcLoansAt p.1 i.fd.retTy v_ret_llbc)
        ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt p.1 q.1.2 q.2)
        (LLBCSharp.IrisWP.shrTokAt p.1 []) (LLBCSharp.IrisWP.shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) := by
  iintro Hown HΨ Habs
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hno_mut, Bool.false_eq_true, ↓reduceIte]
  iexists v_ret_llbc, hv_ret, [], []
  isplitl []
  · ipureintro
    refine ⟨hlen_vs, his_llbc, hno_loan, hlen_v, htm, rfl, ?_⟩
    rw [hshr_empty]; exact .nil
  iframe Hown HΨ Habs
  dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]
  ipureintro; trivial

/-- Discharge `funSpecPost γt E i (.val vs_ret)` for single-region (`regions = [ρ]`,
    `hasMutSignature = Bool.true`) mutable or pointer-converting functions (`shrRets = []`). -/
theorem extern_post_mut_0 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {ρ : LLBCSharp.RegionVar}
    (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal) (v_back : LLBCSharp.BackClosure Eff)
    (hregs : i.fd.regions = [ρ])
    (hmut : i.fd.hasMutSignature = Bool.true)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof)
    (his_llbc : v_ret_llbc.isLLBC = Bool.true)
    (hno_loan : v_ret_llbc.hasOuterLoan = Bool.false)
    (hlen_v : v_ret_llbc.sizeof = i.fd.retTy.sizeof)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret)
    (hshr_empty : LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret = [] := by rfl) :
    LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
    (|={E}=> i.Ψ_itree (hv_ret, [v_back])) -∗
    LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
      (LLBCSharp.IrisWP.llbcLoansAt ρ i.fd.retTy v_ret_llbc)
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt ρ q.1.2 q.2)
      [] (LLBCSharp.IrisWP.shrTokAt ρ i.shrArgs) v_back (!i.fd.emitBack) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) := by
  iintro Hown HΨ Habs
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hmut, hregs, ↓reduceIte]
  iexists v_ret_llbc, hv_ret, [v_back], []
  isplitl []
  · ipureintro
    refine ⟨hlen_vs, his_llbc, hno_loan, hlen_v, htm, rfl, ?_⟩
    rw [hshr_empty]; exact .nil
  iframe Hown HΨ
  isplitl []
  · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
  · dsimp only [List.zip, List.zipWith_cons_cons, List.zipWith_nil_left]
    isplitl [Habs]
    · have hshr_tok_nil : LLBCSharp.IrisWP.shrTokAt ρ [] = [] := rfl
      rw [hshr_tok_nil]
      iexact Habs
    · istop; exact BI.BigSepL.bigSepL_nil_intro

/-- Discharge `funSpecPost γt E i (.val vs_ret)` for single-region (`regions = [ρ]`,
    `hasMutSignature = Bool.true`) functions returning a shared borrow `&'ρ T` (`shrRets = [(ρ, ℓ_ret, F_ret, u_shr)]`). -/
theorem extern_post_shr_0 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {prog : LLBCSharp.Prog}
    {i : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {ρ : LLBCSharp.RegionVar}
    (ℓ_ret : LLBC.Loan) (F_ret : LLBCSharp.IrisWP.PosFrac) (u_shr : LLBC.Val)
    (hv_ret : LLBCSharp.DataVal) (v_back : LLBCSharp.BackClosure Eff)
    (hregs : i.fd.regions = [ρ])
    (hmut : i.fd.hasMutSignature = Bool.true)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC i.fd.retTy (.borrowShr ℓ_ret) hv_ret)
    (hshr_match : LLBCSharp.IrisWP.ShrTokMatch [(ρ, ℓ_ret, F_ret, u_shr)]
      (LLBCSharp.IrisWP.llbcShrLeaves i.fd.retTy (.borrowShr ℓ_ret) hv_ret)) :
    LLBC.Iris.ownVal γt (.borrowShr ℓ_ret) vs_ret -∗
    LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_ret, F_ret.toShrFrac, u_shr)] -∗
    (|={E}=> i.Ψ_itree (hv_ret, [v_back])) -∗
    LLBCSharp.IrisWP.ConcreteAbsInterpG γt E
      (LLBCSharp.IrisWP.llbcLoansAt ρ i.fd.retTy (.borrowShr ℓ_ret))
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => LLBCSharp.IrisWP.llbcLoansAt ρ q.1.2 q.2)
      [(ℓ_ret, F_ret.toShrFrac, u_shr)] (LLBCSharp.IrisWP.shrTokAt ρ i.shrArgs) v_back (!i.fd.emitBack) -∗
    LLBCSharp.IrisWP.funSpecPost γt E i (.val vs_ret) := by
  iintro Hown Htok HΨ Habs
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hmut, hregs, ↓reduceIte]
  iexists (.borrowShr ℓ_ret), hv_ret, [v_back], [(ρ, ℓ_ret, F_ret, u_shr)]
  have hlen_ret : i.fd.retTy.sizeof = 1 := by
    have := htm.sizeof_eq
    simpa [LLBC.Val.sizeof] using this.symm
  isplitl []
  · ipureintro
    refine ⟨hlen_vs, rfl, rfl, hlen_ret.symm, htm, rfl, hshr_match⟩
  iframe Hown HΨ
  isplitl [Htok]
  · dsimp only [List.map]; iexact Htok
  · dsimp only [List.zip, List.zipWith_cons_cons, List.zipWith_nil_left]
    isplitl [Habs]
    · have hshr_tok_eq : LLBCSharp.IrisWP.shrTokAt ρ [(ρ, ℓ_ret, F_ret, u_shr)] =
          [(ℓ_ret, F_ret.toShrFrac, u_shr)] := by
        simp [LLBCSharp.IrisWP.shrTokAt]
      rw [hshr_tok_eq]
      iexact Habs
    · istop; exact BI.BigSepL.bigSepL_nil_intro

/-! ### General `extern_unpack` and `extern_post` Tactics -/

/-- General entry-unpacking tactic for `externFnBodySound_of_fnLean` / `externFnBodySound_of_fSem`
    supporting arbitrary parameter arity: peels `i.arg_pls`, `i.arg_llbcs`, `i.arg_hvs`, `paramBlocks`,
    `localBlocks'`, splits `ownBlocks`, and extracts `calleeEnv` lookups. -/
syntax "extern_unpack" : tactic

macro_rules
  | `(tactic| extern_unpack) => `(tactic|
    (try (intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr);
     try (have hlen_pls_tmp := i.hlen_pls;
          try rw [hi_fd] at hlen_pls_tmp);
     dsimp only [ExternFun.ofFnLean, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy] at *;
     unpack_len_lists;
     try (iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks);
     try (rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩);
     unpack_len_lists;
     try (simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right,
       List.cons_append, List.nil_append, List.append_nil,
       List.map_cons, List.map_nil] at *)))

/-- General exit tactic for `funSpecPost γt E i (.val vs_ret)`: simplifies `funSpecPost`
    and leaves clean existential/subgoal structure (or delegates to `extern_post_plain` /
    `extern_post_mut_0`). -/
syntax "extern_post" : tactic

macro_rules
  | `(tactic| extern_post) => `(tactic|
    (unfold LLBCSharp.IrisWP.funSpecPost;
     dsimp only [ExternFun.ofFnLean, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
       LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
       LLBCSharp.wrapReturnData, LLBCSharp.wrapBackTuple,
       List.isEmpty_cons, List.isEmpty_nil, List.map, List.length_singleton,
       List.any_cons, List.any_nil];
     simp only [Bool.or_false, Bool.or_true, Bool.true_or, Bool.false_or,
       Bool.not_false, Bool.not_true, ↓reduceIte]))

end EntryCombinators

end ExternCombinators

/-! ## 4. `ITree` `SpecE` Client Stepping Tactics (`wp_spec`, `itree_step`, `itree_steps`) -/

section ITreeSpecTactics

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem wpWith_hoareAll_bind_trigger_eq {E : Effect.{0}} {M : CoPset}
    {Φ_panic : IProp GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
    iprop(|={M}=> ∃ idx : (tbl e).Idx, (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (k o) Φ)) := by
  rw [wpWith_bind_eq, wpWith_trigger_inr]
  rfl

theorem wp_hoareAll_bind_trigger_eq {E : Effect.{0}} {M : CoPset} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    wp (MagicSpecs.ofHoareAll tbl) M
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ =
    iprop(|={M}=> ∃ idx : (tbl e).Idx, (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wp (MagicSpecs.ofHoareAll tbl) M (k o) Φ)) :=
  wpWith_hoareAll_bind_trigger_eq tbl e k Φ

theorem wpWith_hoareAll_bind_trigger {E : Effect.{0}} {M : CoPset}
    {Φ_panic : IProp GF} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I) (idx : (tbl e).Idx)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic (k o) Φ) ⊢
    wpWith (MagicSpecs.ofHoareAll tbl) M Φ_panic
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ := by
  rw [wpWith_bind_eq]
  exact wpWith_hoareAll_trigger tbl e idx _

theorem wp_hoareAll_bind_trigger {E : Effect.{0}} {M : CoPset} {R : Type}
    (tbl : ∀ i : E.I, HoareMagicSpec GF E i) (e : E.I) (idx : (tbl e).Idx)
    (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (tbl e).Pre idx ∗
      (∀ o, (tbl e).Post idx o ={M}=∗ wp (MagicSpecs.ofHoareAll tbl) M (k o) Φ) ⊢
    wp (MagicSpecs.ofHoareAll tbl) M
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ :=
  wpWith_hoareAll_bind_trigger tbl e idx k Φ

theorem wpWith_specE_call_bind (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (Φ_panic : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    MSpecs.run { domain, op, args, extra, ret } M
      (fun o => wpWith MSpecs M Φ_panic (k o) Φ) := by
  rw [wpWith_bind_eq, MagicSpecs.wpWith_specE_call (extra := extra)]

theorem wp_specE_call_bind (MSpecs : MagicSpecs GF LLBCSharp.SpecE) (M : CoPset)
    (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wp MSpecs M
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    MSpecs.run { domain, op, args, extra, ret } M
      (fun o => wp MSpecs M (k o) Φ) :=
  wpWith_specE_call_bind MSpecs M iprop(False) domain op args ret extra k Φ

theorem wpWith_ofDomains_specE_call (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_panic : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF) :
    wpWith (MagicSpecs.ofDomains specs) M Φ_panic
      (LLBCSharp.SpecE.call domain op args ret extra) Φ =
    (specs domain).run { domain, op, args, extra, ret } M Φ := by
  rw [MagicSpecs.wpWith_specE_call (extra := extra), MagicSpecs.ofDomains_run]

theorem wpWith_ofDomains_specE_call_bind (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (Φ_panic : IProp GF) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wpWith (MagicSpecs.ofDomains specs) M Φ_panic
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    (specs domain).run { domain, op, args, extra, ret } M
      (fun o => wpWith (MagicSpecs.ofDomains specs) M Φ_panic (k o) Φ) := by
  rw [wpWith_specE_call_bind (extra := extra), MagicSpecs.ofDomains_run]

theorem wp_ofDomains_specE_call (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF) :
    wp (MagicSpecs.ofDomains specs) M
      (LLBCSharp.SpecE.call domain op args ret extra) Φ =
    (specs domain).run { domain, op, args, extra, ret } M Φ :=
  wpWith_ofDomains_specE_call specs M iprop(False) domain op args ret extra Φ

theorem wp_ofDomains_specE_call_bind (specs : String → MagicSpecs GF LLBCSharp.SpecE)
    (M : CoPset) (domain op : String) (args : List LLBCSharp.DataVal)
    (ret : LLBCSharp.SpecRetShape) (extra : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    wp (MagicSpecs.ofDomains specs) M
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret extra) k) Φ =
    (specs domain).run { domain, op, args, extra, ret } M
      (fun o => wp (MagicSpecs.ofDomains specs) M (k o) Φ) :=
  wpWith_ofDomains_specE_call_bind specs M iprop(False) domain op args ret extra k Φ

theorem wpWith_ofDomainsFix_base_call
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset) (Φ_panic : IProp GF)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none) (Φ : ret.TypeOf → IProp GF) :
    (base γt domain).run { domain, op, args, extra := ex, ret } M Φ ⊢
    wpWith (MagicSpecs.ofDomainsFix base extra γt) M Φ_panic
      (LLBCSharp.SpecE.call domain op args ret ex) Φ := by
  rw [MagicSpecs.wpWith_specE_call (extra := ex)]
  exact MagicSpecs.ofDomainsFix_base base extra γt { domain, op, args, extra := ex, ret } M Φ

theorem wpWith_ofDomainsFix_base_call_bind
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset) (Φ_panic : IProp GF)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    (base γt domain).run { domain, op, args, extra := ex, ret } M
      (fun o => wpWith (MagicSpecs.ofDomainsFix base extra γt) M Φ_panic (k o) Φ) ⊢
    wpWith (MagicSpecs.ofDomainsFix base extra γt) M Φ_panic
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret ex) k) Φ := by
  rw [wpWith_specE_call_bind (extra := ex)]
  exact MagicSpecs.ofDomainsFix_base base extra γt { domain, op, args, extra := ex, ret } M _

theorem wp_ofDomainsFix_base_call
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none) (Φ : ret.TypeOf → IProp GF) :
    (base γt domain).run { domain, op, args, extra := ex, ret } M Φ ⊢
    wp (MagicSpecs.ofDomainsFix base extra γt) M
      (LLBCSharp.SpecE.call domain op args ret ex) Φ :=
  wpWith_ofDomainsFix_base_call base extra γt M iprop(False) domain op args ret ex Φ

theorem wp_ofDomainsFix_base_call_bind
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    (base γt domain).run { domain, op, args, extra := ex, ret } M
      (fun o => wp (MagicSpecs.ofDomainsFix base extra γt) M (k o) Φ) ⊢
    wp (MagicSpecs.ofDomainsFix base extra γt) M
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret ex) k) Φ :=
  wpWith_ofDomainsFix_base_call_bind base extra γt M iprop(False) domain op args ret ex k Φ

theorem wpWith_ofDomainsFix_extra_call
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset) (Φ_panic : IProp GF)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none) (Φ : ret.TypeOf → IProp GF) :
    (extra (MagicSpecs.ofDomainsFix base extra) γt domain).run
      { domain, op, args, extra := ex, ret } M Φ ⊢
    wpWith (MagicSpecs.ofDomainsFix base extra γt) M Φ_panic
      (LLBCSharp.SpecE.call domain op args ret ex) Φ := by
  rw [MagicSpecs.wpWith_specE_call (extra := ex)]
  exact MagicSpecs.ofDomainsFix_extra base extra γt { domain, op, args, extra := ex, ret } M Φ

theorem wpWith_ofDomainsFix_extra_call_bind
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset) (Φ_panic : IProp GF)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    (extra (MagicSpecs.ofDomainsFix base extra) γt domain).run
      { domain, op, args, extra := ex, ret } M
      (fun o => wpWith (MagicSpecs.ofDomainsFix base extra γt) M Φ_panic (k o) Φ) ⊢
    wpWith (MagicSpecs.ofDomainsFix base extra γt) M Φ_panic
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret ex) k) Φ := by
  rw [wpWith_specE_call_bind (extra := ex)]
  exact MagicSpecs.ofDomainsFix_extra base extra γt { domain, op, args, extra := ex, ret } M _

theorem wp_ofDomainsFix_extra_call
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none) (Φ : ret.TypeOf → IProp GF) :
    (extra (MagicSpecs.ofDomainsFix base extra) γt domain).run
      { domain, op, args, extra := ex, ret } M Φ ⊢
    wp (MagicSpecs.ofDomainsFix base extra γt) M
      (LLBCSharp.SpecE.call domain op args ret ex) Φ :=
  wpWith_ofDomainsFix_extra_call base extra γt M iprop(False) domain op args ret ex Φ

theorem wp_ofDomainsFix_extra_call_bind
    (base : LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    (extra : ThreadMagicSpecs GF LLBCSharp.SpecE → LLBC.ThreadId → String → MagicSpecs GF LLBCSharp.SpecE)
    [OFE.Contractive extra] (γt : LLBC.ThreadId) (M : CoPset)
    (domain op : String) (args : List LLBCSharp.DataVal) (ret : LLBCSharp.SpecRetShape)
    (ex : Option (Qp × LLBC.Val) := none)
    {R : Type} (k : ret.TypeOf → ITree (BaseE ⊕ₑ LLBCSharp.SpecE) R) (Φ : R → IProp GF) :
    (extra (MagicSpecs.ofDomainsFix base extra) γt domain).run
      { domain, op, args, extra := ex, ret } M
      (fun o => wp (MagicSpecs.ofDomainsFix base extra γt) M (k o) Φ) ⊢
    wp (MagicSpecs.ofDomainsFix base extra γt) M
      (ITree.bind (LLBCSharp.SpecE.call domain op args ret ex) k) Φ :=
  wpWith_ofDomainsFix_extra_call_bind base extra γt M iprop(False) domain op args ret ex k Φ

theorem wpWith_ofAtomic_trigger {E : Effect.{0}} (N : E.I → Namespace)
    (s : ∀ i : E.I, AtomicMagicSpec GF E i) (M : CoPset) (Φ_panic : IProp GF)
    (e : E.I) (Φ : E.O e → IProp GF) :
    (|={M}=> |={M \ ↑(N e), ∅}=> ∃ idx : (s e).Idx,
      (s e).Pre idx ∗ (∀ o, (s e).Post idx o ={∅, M \ ↑(N e)}=∗ |={M}=> Φ o)) ⊢
    wpWith (MagicSpecs.ofAtomic N s) M Φ_panic
      (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ := by
  rw [wpWith_trigger_inr]
  rfl

theorem wpWith_ofAtomic_bind_trigger {E : Effect.{0}} (N : E.I → Namespace)
    (s : ∀ i : E.I, AtomicMagicSpec GF E i) (M : CoPset) (Φ_panic : IProp GF)
    (e : E.I) {R : Type} (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (|={M}=> |={M \ ↑(N e), ∅}=> ∃ idx : (s e).Idx,
      (s e).Pre idx ∗
      (∀ o, (s e).Post idx o ={∅, M \ ↑(N e)}=∗ |={M}=>
        wpWith (MagicSpecs.ofAtomic N s) M Φ_panic (k o) Φ)) ⊢
    wpWith (MagicSpecs.ofAtomic N s) M Φ_panic
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ := by
  rw [wpWith_bind_eq, wpWith_trigger_inr]
  rfl

theorem wp_ofAtomic_trigger {E : Effect.{0}} (N : E.I → Namespace)
    (s : ∀ i : E.I, AtomicMagicSpec GF E i) (M : CoPset)
    (e : E.I) (Φ : E.O e → IProp GF) :
    (|={M}=> |={M \ ↑(N e), ∅}=> ∃ idx : (s e).Idx,
      (s e).Pre idx ∗ (∀ o, (s e).Post idx o ={∅, M \ ↑(N e)}=∗ |={M}=> Φ o)) ⊢
    wp (MagicSpecs.ofAtomic N s) M
      (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) Φ :=
  wpWith_ofAtomic_trigger N s M iprop(False) e Φ

theorem wp_ofAtomic_bind_trigger {E : Effect.{0}} (N : E.I → Namespace)
    (s : ∀ i : E.I, AtomicMagicSpec GF E i) (M : CoPset)
    (e : E.I) {R : Type} (k : E.O e → ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) :
    (|={M}=> |={M \ ↑(N e), ∅}=> ∃ idx : (s e).Idx,
      (s e).Pre idx ∗
      (∀ o, (s e).Post idx o ={∅, M \ ↑(N e)}=∗ |={M}=>
        wp (MagicSpecs.ofAtomic N s) M (k o) Φ)) ⊢
    wp (MagicSpecs.ofAtomic N s) M
      (ITree.bind (ITree.trigger (E₁ := E) (E₂ := BaseE ⊕ₑ E) e) k) Φ :=
  wpWith_ofAtomic_bind_trigger N s M iprop(False) e k Φ

/-- Reduce a `SpecE.call` / `ITree.trigger` (optionally inside `ITree.bind`) in a `wpWith` / `wp`
    goal over `ofHoareAll`, `ofDomains`, `ofDomainsFix`, or `ofAtomic`. -/
macro "wp_spec" : tactic =>
  `(tactic|
    (try simp only [LeanDev.ITree.bind_assoc, LeanDev.ITree.bind_ret, LeanDev.ITree.bind_ret_right];
     try simp only [
       wpWith_specE_call_bind, wp_specE_call_bind,
       MagicSpecs.wpWith_specE_call, MagicSpecs.wp_specE_call,
       wpWith_ofDomains_specE_call_bind, wp_ofDomains_specE_call_bind,
       wpWith_ofDomains_specE_call, wp_ofDomains_specE_call,
       wpWith_hoareAll_bind_trigger_eq, wp_hoareAll_bind_trigger_eq,
       wpWith_bind_trigger_inr, wp_bind_trigger_inr,
       wpWith_trigger_inr, wp_trigger_inr];
     try simp only [MagicSpecs.ofDomains_run, MagicSpecs.ofHoareAll, MagicSpecs.ofHoare];
     try dsimp only [MagicSpecs.ofAtomic]))

private def runIfChanged (tac : TSyntax `tactic) : TacticM Bool := do
  let gsBefore ← getGoals
  let s ← saveState
  let targetBefore ← gsBefore[0]?.mapM fun g => g.withContext do instantiateMVars (← g.getType)
  try
    evalTactic tac
    let gsAfter ← getGoals
    if gsAfter.length != gsBefore.length then
      return true
    match gsAfter[0]?, targetBefore with
    | some g', some tb =>
      let ta ← g'.withContext do instantiateMVars (← g'.getType)
      if ta == tb then
        restoreState s
        return false
      return true
    | _, _ => return true
  catch _ =>
    restoreState s
    return false

private def itreeStepPureOrMod : TacticM Bool := do
  if ← runIfChanged (← `(tactic| wp_pures)) then return true
  if ← runIfChanged (← `(tactic| (dsimp only [LeanDev.ITree.Iris.wpPure, LeanDev.ITree.Iris.wp]; wp_pures))) then return true
  if ← runIfChanged (← `(tactic| (wp_later; imodintro; first | iapply _root_.Iris.BI.later_intro | inext))) then return true
  if ← runIfChanged (← `(tactic| (dsimp only [LeanDev.ITree.Iris.wpPure, LeanDev.ITree.Iris.wp]; wp_later; imodintro; first | iapply _root_.Iris.BI.later_intro | inext))) then return true
  if ← runIfChanged (← `(tactic| (wp_mrec; imodintro; first | iapply _root_.Iris.BI.later_intro | inext))) then return true
  if ← runIfChanged (← `(tactic|
      ((first
        | erw [LeanDev.ITree.Iris.wpWith_ret]
        | erw [LeanDev.ITree.Iris.wp_ret]
        | erw [LeanDev.ITree.Iris.wpPure_ret]);
       try imodintro))) then return true
  return false

/-- Perform one `ITree` WP step: pure reductions, `.later` (preserving all spatial hypotheses),
    `ITree.mrec` unfolding, or `ITree.bind` + `wp_spec`. -/
elab "itree_step" : tactic => do
  if ← itreeStepPureOrMod then return
  if ← runIfChanged (← `(tactic| (wp_bind; try wp_spec))) then return
  let _ ← runIfChanged (← `(tactic| wp_spec))

/-- Repeatedly step pure `ITree` reductions and `.later` / `mrec` modalities cleanly,
    stopping at effect triggers or finishing pure postconditions. -/
elab "itree_steps" : tactic => do
  for _ in [:64] do
    if (← getGoals).isEmpty then break
    let ok ← itreeStepPureOrMod
    if !ok then break

end ITreeSpecTactics

end LeanDev.UnsafeAutomation
